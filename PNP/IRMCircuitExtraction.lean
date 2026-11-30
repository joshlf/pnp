import PNP.IRMRoundInv

/-!
# `IR(M)-calc` Existential Restriction and Universal Cell Helpers

Constructive causal restriction step machinery for Beyersdorff–Chew–Janota `IR(M)-calc`:
- `restrictIRMRound_exist`: existential variable restriction preserves `irmRoundInv`.
- `irmUnivCellProp` and step-level universal restriction lemmas (`irmUniv_axiom`,
  `irmUniv_inst`, `irmUniv_resolve_locked`, `irmUnivUnlockedStep`,
  `irmUniv_resolve_unlocked`), consumed by `PNP.IRMStrategySoundness` for
  `restrictIRMRound_univ`, winning strategy extraction, and soundness.
-/

namespace PNP.IRMCircuitExtraction

open PNP.OracleCircuit
open PNP.PigeonholeTreeResolution hiding Word Clause CNF
open PNP.DAGResolutionWidthSize
open PNP.QBFProofComplexityCore
open PNP.LongDistanceQResCore
open PNP.IRCalcCore
open PNP.IRMCalcCore
open PNP.IRMStrategyExtraction
open PNP.IRMRoundInv

/-! ## Section 1: Existential Round Restriction Invariant -/

private theorem irmResolveDomainsOK_cans {P : Prefix} {piv : Nat} {τ : List (Nat × Bool)}
    {ξ σ : List (Nat × LDPol)} (hdom : irmResolveDomainsOK P piv τ ξ σ = true) :
    ξ = irmCanonAnnot P piv ξ ∧ σ = irmCanonAnnot P piv σ := by
  dsimp only [irmResolveDomainsOK] at hdom
  simp only [Bool.and_eq_true] at hdom
  exact ⟨of_decide_eq_true hdom.1.1.1.2, of_decide_eq_true hdom.1.1.2⟩

private theorem irmResolve_exist_lock {Φ : PCNF} {t v₀ piv : Nat}
    (hv₀_mem : v₀ ∈ prefixVars Φ.qprefix) (hlev : levelOf Φ.qprefix v₀ = t)
    (hnuv : isUnivVar Φ.qprefix v₀ = false)
    {a : QAssign} {b : Bool} {sgn : Bool} {τP ext : List (Nat × LDPol)}
    {d_old d_new c_tgt c : IRMClause}
    (hext_can : ext = irmCanonAnnot Φ.qprefix piv ext)
    (hva_new : irmVarsAbove Φ.qprefix (t + 1) d_new)
    (hmatch_new : ∀ l ∈ d_new, irmLitMatchesAssign Φ.qprefix (t + 1) (updateAssign a v₀ b) l = true)
    (hhom_new : irmUnivHomog Φ.qprefix (t + 1) d_new)
    (href_filt : irmClauseRefines d_new (c_tgt.filter (· != ⟨piv, sgn, τP⟩)))
    (hwf_tgt : irmClauseWF Φ.qprefix c_tgt = true)
    (hd_sub : ∀ l ∈ d_new, l ∈ d_old ∧ l.var ≠ v₀)
    (hc_map : ∀ lc ∈ c_tgt.filter (· != ⟨piv, sgn, τP⟩), irmInstLitLD Φ.qprefix ext lc ∈ c)
    {dPrev : IRMClause}
    (hprev_ok : ∀ l ∈ d_old,
      irmLitMatchesAssign Φ.qprefix t a
        (irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ext) l) = true ∧
      irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ext) l ∈ dPrev) :
    let a' := updateAssign a v₀ b
    ∃ dRes, irmApplyLockClause Φ.qprefix (t + 1) a' ext d_new = some dRes ∧
      irmVarsAbove Φ.qprefix (t + 1) dRes ∧
      (∀ l ∈ dRes, irmLitMatchesAssign Φ.qprefix (t + 1) a' l = true) ∧
      irmUnivHomog Φ.qprefix (t + 1) dRes ∧
      irmClauseRefines dRes c ∧
      (∀ l ∈ dRes, l ∈ dPrev ∧ l.var ≠ v₀) := by
  let a' := updateAssign a v₀ b
  have hext_eq : irmRestrictExt Φ.qprefix (t + 1) a' ext = irmRestrictExt Φ.qprefix t a ext :=
    irmRestrictExt_exist_eq Φ.wf_prefix hv₀_mem hlev hnuv a b hext_can
  have hmatch_inst : ∀ l ∈ d_new,
      irmLitMatchesAssign Φ.qprefix (t + 1) a'
        (irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix (t + 1) a' ext) l) = true := by
    intro l hl
    have hp := (hprev_ok l (hd_sub l hl).1).1
    have hcan_i : (irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix (t + 1) a' ext) l).annot =
        irmCanonAnnot Φ.qprefix l.var _ := (irmCanonAnnot_idem' Φ.wf_prefix l.var _).symm
    rw [irmLitMatchesAssign_exist Φ.wf_prefix hv₀_mem hlev hnuv hcan_i]
    simpa [hext_eq] using hp
  have happ : ∃ dRes, irmApplyLockClause Φ.qprefix (t + 1) a' ext d_new = some dRes := by
    dsimp only [irmApplyLockClause]
    by_cases he : d_new.isEmpty
    · exact ⟨[], by simp [he]⟩
    · have hef : d_new.isEmpty = false := Bool.eq_false_iff.mpr he
      obtain ⟨l₀, hl₀⟩ := List.exists_mem_of_ne_nil d_new (fun h => by simp [h] at hef)
      have hfilt : (irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix (t + 1) a' ext) d_new).filter
          (irmLitMatchesAssign Φ.qprefix (t + 1) a') =
          irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix (t + 1) a' ext) d_new := by
        rw [List.filter_eq_self]
        intro l hl; rcases List.mem_map.mp hl with ⟨l₁, hl₁, rfl⟩; exact hmatch_inst l₁ hl₁
      have hne : (irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix (t + 1) a' ext) d_new).isEmpty =
          false := by
        rw [List.isEmpty_eq_false_iff_exists_mem]
        exact ⟨irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix (t + 1) a' ext) l₀,
          List.mem_map.mpr ⟨l₀, hl₀, rfl⟩⟩
      simp only [hef, Bool.false_eq_true, ↓reduceIte]
      rw [hfilt]; simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩
  obtain ⟨dRes, hdRes⟩ := happ
  have hprops := irmApplyLockClause_props Φ.wf_prefix hva_new hmatch_new hhom_new href_filt hwf_tgt
    (irmAnnotRefines_irmRestrictExt Φ.wf_prefix (t + 1) a' hext_can).2 hc_map hdRes
  refine ⟨dRes, hdRes, hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2, ?_⟩
  dsimp only [irmApplyLockClause] at hdRes
  by_cases he : d_new.isEmpty
  · simp only [he, ↓reduceIte, Option.some.injEq] at hdRes; subst hdRes
    intro l hl; cases hl
  · have hef : d_new.isEmpty = false := Bool.eq_false_iff.mpr he
    simp only [hef, Bool.false_eq_true, ↓reduceIte] at hdRes
    by_cases hdf : ((irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix (t + 1) a' ext) d_new).filter
        (irmLitMatchesAssign Φ.qprefix (t + 1) a')).isEmpty
    · simp only [hdf, ↓reduceIte] at hdRes; cases hdRes
    · have hdff : ((irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix (t + 1) a' ext) d_new).filter
          (irmLitMatchesAssign Φ.qprefix (t + 1) a')).isEmpty = false := Bool.eq_false_iff.mpr hdf
      simp only [hdff, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdRes
      subst hdRes
      intro l hl
      obtain ⟨hl_m, _⟩ := List.mem_filter.mp hl
      rcases List.mem_map.mp hl_m with ⟨l₀, hl₀, rfl⟩
      have hl₀_old := hd_sub l₀ hl₀
      have hmem := (hprev_ok l₀ hl₀_old.1).2
      rw [hext_eq]
      exact ⟨hmem, by simpa [irmInstLitLD] using hl₀_old.2⟩

private theorem irmExist_inst_all_match {P : Prefix} (hnd : (prefixVars P).Nodup)
    {t v₀ : Nat} (hv₀_mem : v₀ ∈ prefixVars P) (hlev : levelOf P v₀ = t)
    (hnuv : isUnivVar P v₀ = false)
    {a : QAssign} {b : Bool} {ξ : List (Nat × Bool)} {d₀ d₀' dPrev : IRMClause}
    (hva₀ : irmVarsAbove P t d₀) (hmatch₀ : ∀ l ∈ d₀, irmLitMatchesAssign P t a l = true)
    (hhom₀ : irmUnivHomog P t d₀)
    (hd_sub : ∀ l ∈ d₀', l ∈ d₀ ∧ l.var ≠ v₀)
    (hprev : dPrev = (irmInstClause P ξ d₀).filter (irmLitMatchesAssign P t a))
    (hne : dPrev.isEmpty = false) :
    (∀ l ∈ d₀, irmLitMatchesAssign P t a (irmInstLit P ξ l) = true) ∧
    (∀ l ∈ d₀', irmLitMatchesAssign P (t + 1) (updateAssign a v₀ b) (irmInstLit P ξ l) = true ∧
      irmInstLit P ξ l ∈ dPrev ∧ l.var ≠ v₀) := by
  have hall := irmInstClause_all_match hnd hva₀ hmatch₀ hhom₀ (hprev ▸ hne)
  refine ⟨hall, fun l hl => ?_⟩
  have hl₀ := hd_sub l hl
  have hcan_i : (irmInstLit P ξ l).annot = irmCanonAnnot P l.var _ :=
    (irmCanonAnnot_idem' hnd l.var _).symm
  have hm_i : irmLitMatchesAssign P (t + 1) (updateAssign a v₀ b) (irmInstLit P ξ l) = true := by
    rw [irmLitMatchesAssign_exist hnd hv₀_mem hlev hnuv hcan_i]
    exact hall l hl₀.1
  have hmem_prev : irmInstLit P ξ l ∈ dPrev := by
    rw [hprev]
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨l, hl₀.1, rfl⟩, hall l hl₀.1⟩
  exact ⟨hm_i, hmem_prev, hl₀.2⟩

private theorem irmExist_resolve_locked {Φ : PCNF} {t v₀ piv : Nat}
    (hv₀_mem : v₀ ∈ prefixVars Φ.qprefix) (hlev : levelOf Φ.qprefix v₀ = t)
    (hnuv : isUnivVar Φ.qprefix v₀ = false)
    {a : QAssign} {b : Bool} {sgn : Bool} {τP ext : List (Nat × LDPol)}
    {c_tgt c : IRMClause} {d_old dPrev : IRMClause} {r_opt : Option IRMClause}
    (hext_can : ext = irmCanonAnnot Φ.qprefix piv ext)
    (hwf_tgt : irmClauseWF Φ.qprefix c_tgt = true)
    (hc_map : ∀ lc ∈ c_tgt.filter (· != ⟨piv, sgn, τP⟩), irmInstLitLD Φ.qprefix ext lc ∈ c)
    (hva_old : irmVarsAbove Φ.qprefix t d_old) (hm_old : ∀ l ∈ d_old, irmLitMatchesAssign Φ.qprefix t a l = true)
    (hhom_old : irmUnivHomog Φ.qprefix t d_old)
    (href_filt : irmClauseRefines d_old (c_tgt.filter (· != ⟨piv, sgn, τP⟩)))
    (hp_def : irmApplyLockClause Φ.qprefix t a ext d_old = some dPrev)
    (hr_sub : ∀ d_new, r_opt = some d_new → ∀ l ∈ d_new, l ∈ d_old ∧ l.var ≠ v₀)
    (hr_ok : ∀ d_new, r_opt = some d_new →
      irmVarsAbove Φ.qprefix (t + 1) d_new ∧
      (∀ l ∈ d_new, irmLitMatchesAssign Φ.qprefix (t + 1) (updateAssign a v₀ b) l = true) ∧
      irmUnivHomog Φ.qprefix (t + 1) d_new ∧ irmClauseRefines d_new c_tgt)
    (hr_live : (¬∃ l ∈ d_old, l.var = v₀ ∧ l.sign = b) → r_opt.isSome = true) :
    let a' := updateAssign a v₀ b
    let res := r_opt.bind fun d_new => irmApplyLockClause Φ.qprefix (t + 1) a' ext d_new
    (∀ dK, res = some dK →
      irmVarsAbove Φ.qprefix (t + 1) dK ∧
      (∀ l ∈ dK, irmLitMatchesAssign Φ.qprefix (t + 1) a' l = true) ∧
      irmUnivHomog Φ.qprefix (t + 1) dK ∧
      irmClauseRefines dK c ∧
      ∀ l ∈ dK, l ∈ dPrev ∧ l.var ≠ v₀) ∧
    (res.isSome = true →
      ∃ d_new, r_opt = some d_new ∧
        irmClauseRefines d_new (c_tgt.filter (· != ⟨piv, sgn, τP⟩)) ∧
        res = irmApplyLockClause Φ.qprefix (t + 1) a' ext d_new) ∧
    ((¬∃ l ∈ dPrev, l.var = v₀ ∧ l.sign = b) → res.isSome = true) := by
  intro a' res
  have hprev_ok : ∀ l ∈ d_old,
      irmLitMatchesAssign Φ.qprefix t a (irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ext) l) = true ∧
      irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ext) l ∈ dPrev := by
    intro l hl
    have hne_old : d_old.isEmpty = false := by
      rw [List.isEmpty_eq_false_iff_exists_mem]; exact ⟨l, hl⟩
    have hp_d' := hp_def
    dsimp only [irmApplyLockClause] at hp_d'
    simp only [hne_old, Bool.false_eq_true, ↓reduceIte] at hp_d'
    have hfe : ((irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ext) d_old).filter
        (irmLitMatchesAssign Φ.qprefix t a)).isEmpty = false := by
      cases hf : ((irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ext) d_old).filter
          (irmLitMatchesAssign Φ.qprefix t a)).isEmpty
      · rfl
      · simp [hf] at hp_d'
    have hdPrev_eq : dPrev = (irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ext) d_old).filter
        (irmLitMatchesAssign Φ.qprefix t a) := by
      simp only [hfe, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hp_d'
      exact hp_d'.symm
    have hall := irmInstClauseLD_all_match Φ.wf_prefix hva_old hm_old hhom_old hfe l hl
    refine ⟨hall, ?_⟩
    rw [hdPrev_eq]
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨l, hl, rfl⟩, hall⟩
  have hlive_imp : (¬∃ l ∈ dPrev, l.var = v₀ ∧ l.sign = b) → r_opt.isSome = true := by
    intro hno
    apply hr_live
    rintro ⟨l, hl, hlv, hls⟩
    exact hno ⟨irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ext) l,
      (hprev_ok l hl).2, by simpa [irmInstLitLD] using hlv,
      by simpa [irmInstLitLD] using hls⟩
  cases hr : r_opt with
  | none =>
      have hres_none : res = none := by simp [res, hr]
      refine ⟨(fun _ h => (by rw [hres_none] at h; cases h)),
        (fun h => (by rw [hres_none] at h; cases h)),
        (fun hno => (by have := hlive_imp hno; rw [hr] at this; cases this))⟩
  | some d_new =>
      have hsub := hr_sub d_new hr
      obtain ⟨hvaN, hmN, hhomN, _⟩ := hr_ok d_new hr
      have hrefN : irmClauseRefines d_new (c_tgt.filter (· != ⟨piv, sgn, τP⟩)) := fun l hl =>
        href_filt l (hsub l hl).1
      obtain ⟨dRes, hdRes, h1, h2, h3, h4, h5⟩ := irmResolve_exist_lock hv₀_mem hlev hnuv
        hext_can hvaN hmN hhomN hrefN hwf_tgt hsub hc_map hprev_ok (b := b)
      have hres_some : res = some dRes := by dsimp only [res]; rw [hr, Option.bind_some, hdRes]
      refine ⟨(fun dK hdK => ?_), (fun _ => ⟨d_new, rfl, hrefN, by rw [hres_some, hdRes]⟩),
        (fun _ => (by rw [hres_some]; rfl))⟩
      rw [hres_some] at hdK; injection hdK with heq; subst heq
      exact ⟨h1, h2, h3, h4, h5⟩

private def irmExistResolveOut (P : Prefix) (tNext v₀ piv : Nat) (a' : QAssign) (b : Bool)
    (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol)) (rL rR : Option IRMClause) :
    Option IRMClause × Option Bool :=
  let τL := irmCanonAnnot P piv (irmBoolAnnot τ ++ ξ)
  let τR := irmCanonAnnot P piv (irmBoolAnnot τ ++ σ)
  if piv = v₀ then
    let tgt := if b then rR else rL
    let ext := if b then ξ else σ
    match tgt with
    | none => (none, none)
    | some d => (irmApplyLockClause P tNext a' ext d, some b)
  else
    match rL, rR with
    | some dLn, some dRn =>
        if !(dLn.any (irmIsPivotMatch piv true τL)) then
          (irmApplyLockClause P tNext a' σ dLn, some false)
        else if !(dRn.any (irmIsPivotMatch piv false τR)) then
          (irmApplyLockClause P tNext a' ξ dRn, some true)
        else
          let dL' := irmInstClauseLD P (irmRestrictExt P tNext a' σ)
            (dLn.filter (fun l => !irmIsPivotMatch piv true τL l))
          let dR' := irmInstClauseLD P (irmRestrictExt P tNext a' ξ)
            (dRn.filter (fun l => !irmIsPivotMatch piv false τR l))
          if dL'.isEmpty && dR'.isEmpty then (some [], none)
          else
            let d' := (dL' ++ dR').filter (irmLitMatchesAssign P tNext a')
            if d'.isEmpty then (none, none) else (some d', none)
    | some dLn, none =>
        if !(dLn.any (irmIsPivotMatch piv true τL)) then
          (irmApplyLockClause P tNext a' σ dLn, some false)
        else (none, none)
    | none, some dRn =>
        if !(dRn.any (irmIsPivotMatch piv false τR)) then
          (irmApplyLockClause P tNext a' ξ dRn, some true)
        else (none, none)
    | none, none => (none, none)

private theorem irmExist_resolve_step {Φ : PCNF} {t v₀ piv : Nat}
    (hv₀_mem : v₀ ∈ prefixVars Φ.qprefix) (hlev : levelOf Φ.qprefix v₀ = t)
    (hnuv : isUnivVar Φ.qprefix v₀ = false)
    {a : QAssign} {b : Bool} {τ : List (Nat × Bool)} {ξ σ : List (Nat × LDPol)}
    {cL cR c : IRMClause} {dL dR : IRMClause}
    (hex_piv : isExistVar Φ.qprefix piv = true)
    (hdom_ok : irmResolveDomainsOK Φ.qprefix piv τ ξ σ = true)
    (hwfL : irmClauseWF Φ.qprefix cL = true)
    (hwfR : irmClauseWF Φ.qprefix cR = true)
    (hc_map : irmClauseEq c
      (irmInstClauseLD Φ.qprefix σ
         (cL.filter (· != ⟨piv, true, irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ ξ)⟩)) ++
       irmInstClauseLD Φ.qprefix ξ
         (cR.filter (· != ⟨piv, false, irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ σ)⟩))) = true)
    (hvaL : irmVarsAbove Φ.qprefix t dL) (hmL : ∀ l ∈ dL, irmLitMatchesAssign Φ.qprefix t a l = true)
    (_hhomL : irmUnivHomog Φ.qprefix t dL) (_hrefL : irmClauseRefines dL cL)
    (hvaR : irmVarsAbove Φ.qprefix t dR) (hmR : ∀ l ∈ dR, irmLitMatchesAssign Φ.qprefix t a l = true)
    (_hhomR : irmUnivHomog Φ.qprefix t dR) (_hrefR : irmClauseRefines dR cR)
    (ht_le : t ≤ levelOf Φ.qprefix piv)
    (hpiv_L : dL.any (irmIsPivotMatch piv true (irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ ξ))) = true)
    (hpiv_R : dR.any (irmIsPivotMatch piv false (irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ σ))) = true)
    {dPrev : IRMClause}
    (hdPrev : dPrev =
      (let dL' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix t a σ)
        (dL.filter (fun l => !irmIsPivotMatch piv true (irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ ξ)) l))
       let dR' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ξ)
        (dR.filter (fun l => !irmIsPivotMatch piv false (irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ σ)) l))
       if dL'.isEmpty && dR'.isEmpty then [] else dL' ++ dR'))
    {rL rR : Option IRMClause}
    (hrL : ∀ dL', rL = some dL' → ∀ l ∈ dL', l ∈ dL ∧ l.var ≠ v₀)
    (hrL_ok : ∀ dL', rL = some dL' → irmVarsAbove Φ.qprefix (t + 1) dL' ∧
      (∀ l ∈ dL', irmLitMatchesAssign Φ.qprefix (t + 1) (updateAssign a v₀ b) l = true) ∧
      irmUnivHomog Φ.qprefix (t + 1) dL' ∧ irmClauseRefines dL' cL)
    (hrL_live : (¬∃ l ∈ dL, l.var = v₀ ∧ l.sign = b) → rL.isSome = true)
    (hrR : ∀ dR', rR = some dR' → ∀ l ∈ dR', l ∈ dR ∧ l.var ≠ v₀)
    (hrR_ok : ∀ dR', rR = some dR' → irmVarsAbove Φ.qprefix (t + 1) dR' ∧
      (∀ l ∈ dR', irmLitMatchesAssign Φ.qprefix (t + 1) (updateAssign a v₀ b) l = true) ∧
      irmUnivHomog Φ.qprefix (t + 1) dR' ∧ irmClauseRefines dR' cR)
    (hrR_live : (¬∃ l ∈ dR, l.var = v₀ ∧ l.sign = b) → rR.isSome = true) :
    let a' := updateAssign a v₀ b
    let τL := irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ ξ)
    let τR := irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ σ)
    let out := irmExistResolveOut Φ.qprefix (t + 1) v₀ piv a' b τ ξ σ rL rR
    (∀ dK, out.1 = some dK →
      irmVarsAbove Φ.qprefix (t + 1) dK ∧
      (∀ l ∈ dK, irmLitMatchesAssign Φ.qprefix (t + 1) a' l = true) ∧
      irmUnivHomog Φ.qprefix (t + 1) dK ∧
      irmClauseRefines dK c ∧
      ∀ l ∈ dK, l ∈ dPrev ∧ l.var ≠ v₀) ∧
    (out.2 = none → out.1.isSome = true →
      t + 1 ≤ levelOf Φ.qprefix piv ∧
      ∃ dLn dRn, rL = some dLn ∧ rR = some dRn ∧
        dLn.any (irmIsPivotMatch piv true τL) = true ∧
        dRn.any (irmIsPivotMatch piv false τR) = true ∧
        let dL' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix (t + 1) a' σ)
          (dLn.filter (fun l => !irmIsPivotMatch piv true τL l))
        let dR' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix (t + 1) a' ξ)
          (dRn.filter (fun l => !irmIsPivotMatch piv false τR l))
        out.1 = some (if dL'.isEmpty && dR'.isEmpty then [] else dL' ++ dR')) ∧
    (out.2 = some false → out.1.isSome = true →
      ∃ dLn, rL = some dLn ∧ irmClauseRefines dLn (cL.filter (· != ⟨piv, true, τL⟩)) ∧
        out.1 = irmApplyLockClause Φ.qprefix (t + 1) a' σ dLn) ∧
    (out.2 = some true → out.1.isSome = true →
      ∃ dRn, rR = some dRn ∧ irmClauseRefines dRn (cR.filter (· != ⟨piv, false, τR⟩)) ∧
        out.1 = irmApplyLockClause Φ.qprefix (t + 1) a' ξ dRn) ∧
    ((¬∃ l ∈ dPrev, l.var = v₀ ∧ l.sign = b) → out.1.isSome = true) := by
  intro a' τL τR out
  have hce := irmClauseEq_mem hc_map
  obtain ⟨hξ_can, hσ_can⟩ := irmResolveDomainsOK_cans hdom_ok
  have hσ_eq : irmRestrictExt Φ.qprefix (t + 1) a' σ = irmRestrictExt Φ.qprefix t a σ :=
    irmRestrictExt_exist_eq Φ.wf_prefix hv₀_mem hlev hnuv a b hσ_can
  have hξ_eq : irmRestrictExt Φ.qprefix (t + 1) a' ξ = irmRestrictExt Φ.qprefix t a ξ :=
    irmRestrictExt_exist_eq Φ.wf_prefix hv₀_mem hlev hnuv a b hξ_can
  obtain ⟨pL_d, hpL_d, hmL_d⟩ := List.any_eq_true.mp hpiv_L
  obtain ⟨pR_d, hpR_d, hmR_d⟩ := List.any_eq_true.mp hpiv_R
  obtain ⟨hext_σ, hext_ξ⟩ := irmExt_all_ok_from_pivot Φ.wf_prefix hdom_ok
  have hσ_ok := hext_σ pR_d dR hmR_d (hmR pR_d hpR_d) hpR_d
  have hξ_ok := hext_ξ pL_d dL hmL_d (hmL pL_d hpL_d) hpL_d
  have hc_mapL : ∀ lc ∈ cL.filter (· != ⟨piv, true, τL⟩), irmInstLitLD Φ.qprefix σ lc ∈ c :=
    fun lc hlc => hce.2 _ (List.mem_append_left _ (List.mem_map.mpr ⟨lc, hlc, rfl⟩))
  have hc_mapR : ∀ lc ∈ cR.filter (· != ⟨piv, false, τR⟩), irmInstLitLD Φ.qprefix ξ lc ∈ c :=
    fun lc hlc => hce.2 _ (List.mem_append_right _ (List.mem_map.mpr ⟨lc, hlc, rfl⟩))
  have hdL_sub : ∀ l ∈ dL, (!irmIsPivotMatch piv true τL l) = true →
      irmLitMatchesAssign Φ.qprefix t a (irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a σ) l) = true ∧
      irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a σ) l ∈ dPrev := by
    intro l hl hnm
    have hmatch_i := irmInstLitLD_litMatchesAssign Φ.wf_prefix (hvaL l hl).2.2.1 (hmL l hl) hσ_ok
    refine ⟨hmatch_i, ?_⟩
    rw [hdPrev]
    have hin : irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a σ) l ∈
        irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix t a σ)
          (dL.filter (fun l => !irmIsPivotMatch piv true τL l)) :=
      List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl, hnm⟩, rfl⟩
    have hneL : (irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix t a σ)
        (dL.filter (fun l => !irmIsPivotMatch piv true τL l))).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff_exists_mem]; exact ⟨_, hin⟩
    change irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a σ) l ∈
      (let dL' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix t a σ)
        (dL.filter (fun l => !irmIsPivotMatch piv true τL l))
       let dR' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ξ)
        (dR.filter (fun l => !irmIsPivotMatch piv false τR l))
       if dL'.isEmpty && dR'.isEmpty then [] else dL' ++ dR')
    dsimp; rw [hneL]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact List.mem_append_left _ hin
  have hdR_sub : ∀ l ∈ dR, (!irmIsPivotMatch piv false τR l) = true →
      irmLitMatchesAssign Φ.qprefix t a (irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ξ) l) = true ∧
      irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ξ) l ∈ dPrev := by
    intro l hl hnm
    have hmatch_i := irmInstLitLD_litMatchesAssign Φ.wf_prefix (hvaR l hl).2.2.1 (hmR l hl) hξ_ok
    refine ⟨hmatch_i, ?_⟩
    rw [hdPrev]
    have hin : irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ξ) l ∈
        irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ξ)
          (dR.filter (fun l => !irmIsPivotMatch piv false τR l)) :=
      List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl, hnm⟩, rfl⟩
    have hneR : (irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ξ)
        (dR.filter (fun l => !irmIsPivotMatch piv false τR l))).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff_exists_mem]; exact ⟨_, hin⟩
    change irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ξ) l ∈
      (let dL' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix t a σ)
        (dL.filter (fun l => !irmIsPivotMatch piv true τL l))
       let dR' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ξ)
        (dR.filter (fun l => !irmIsPivotMatch piv false τR l))
       if dL'.isEmpty && dR'.isEmpty then [] else dL' ++ dR')
    dsimp; rw [hneR]; simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact List.mem_append_right _ hin
  have hdL_filt_ok : ∀ l ∈ dL.filter (fun l => !irmIsPivotMatch piv true τL l),
      irmLitMatchesAssign Φ.qprefix t a (irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a σ) l) = true ∧
      irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a σ) l ∈ dPrev :=
    fun l hl => hdL_sub l (List.mem_filter.mp hl).1 (List.mem_filter.mp hl).2
  have hdR_filt_ok : ∀ l ∈ dR.filter (fun l => !irmIsPivotMatch piv false τR l),
      irmLitMatchesAssign Φ.qprefix t a (irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ξ) l) = true ∧
      irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ξ) l ∈ dPrev :=
    fun l hl => hdR_sub l (List.mem_filter.mp hl).1 (List.mem_filter.mp hl).2
  have hlock_L : ∀ dLn, rL = some dLn → dLn.any (irmIsPivotMatch piv true τL) = false →
      ∃ dRes, irmApplyLockClause Φ.qprefix (t + 1) a' σ dLn = some dRes ∧
        irmVarsAbove Φ.qprefix (t + 1) dRes ∧
        (∀ l ∈ dRes, irmLitMatchesAssign Φ.qprefix (t + 1) a' l = true) ∧
        irmUnivHomog Φ.qprefix (t + 1) dRes ∧ irmClauseRefines dRes c ∧
        irmClauseRefines dLn (cL.filter (· != ⟨piv, true, τL⟩)) ∧
        ∀ l ∈ dRes, l ∈ dPrev ∧ l.var ≠ v₀ := by
    intro dLn hdLn hnom
    obtain ⟨hvaLn, hmLn, hhomLn, hrefLn⟩ := hrL_ok dLn hdLn
    have hrefLn' := irmClauseRefines_filter_ne_of_noMatch hrefLn hnom
    have hprev_L : ∀ l ∈ dL, (!irmIsPivotMatch piv true τL l) = true → _ := hdL_sub
    have hprev_L' : ∀ l ∈ dLn,
        irmLitMatchesAssign Φ.qprefix t a
          (irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a σ) l) = true ∧
        irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a σ) l ∈ dPrev := by
      intro l hl
      have hl_old := (hrL dLn hdLn l hl).1
      have hnm_l : (!irmIsPivotMatch piv true τL l) = true := by
        cases h : irmIsPivotMatch piv true τL l
        · rfl
        · exfalso; have ha := List.any_eq_true.mpr ⟨l, hl, h⟩; rw [ha] at hnom; cases hnom
      exact hprev_L l hl_old hnm_l
    obtain ⟨dRes, hdRes, h1, h2, h3, h4, h5⟩ := irmResolve_exist_lock hv₀_mem hlev hnuv
      hσ_can hvaLn hmLn hhomLn hrefLn' hwfL (fun l hl => ⟨hl, (hrL dLn hdLn l hl).2⟩) hc_mapL hprev_L'
    exact ⟨dRes, hdRes, h1, h2, h3, h4, hrefLn', h5⟩
  have hlock_R : ∀ dRn, rR = some dRn → dRn.any (irmIsPivotMatch piv false τR) = false →
      ∃ dRes, irmApplyLockClause Φ.qprefix (t + 1) a' ξ dRn = some dRes ∧
        irmVarsAbove Φ.qprefix (t + 1) dRes ∧
        (∀ l ∈ dRes, irmLitMatchesAssign Φ.qprefix (t + 1) a' l = true) ∧
        irmUnivHomog Φ.qprefix (t + 1) dRes ∧ irmClauseRefines dRes c ∧
        irmClauseRefines dRn (cR.filter (· != ⟨piv, false, τR⟩)) ∧
        ∀ l ∈ dRes, l ∈ dPrev ∧ l.var ≠ v₀ := by
    intro dRn hdRn hnom
    obtain ⟨hvaRn, hmRn, hhomRn, hrefRn⟩ := hrR_ok dRn hdRn
    have hrefRn' := irmClauseRefines_filter_ne_of_noMatch hrefRn hnom
    have hprev_R' : ∀ l ∈ dRn,
        irmLitMatchesAssign Φ.qprefix t a
          (irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ξ) l) = true ∧
        irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ξ) l ∈ dPrev := by
      intro l hl
      have hl_old := (hrR dRn hdRn l hl).1
      have hnm_l : (!irmIsPivotMatch piv false τR l) = true := by
        cases h : irmIsPivotMatch piv false τR l
        · rfl
        · exfalso; have ha := List.any_eq_true.mpr ⟨l, hl, h⟩; rw [ha] at hnom; cases hnom
      exact hdR_sub l hl_old hnm_l
    obtain ⟨dRes, hdRes, h1, h2, h3, h4, h5⟩ := irmResolve_exist_lock hv₀_mem hlev hnuv
      hξ_can hvaRn hmRn hhomRn hrefRn' hwfR (fun l hl => ⟨hl, (hrR dRn hdRn l hl).2⟩) hc_mapR hprev_R'
    exact ⟨dRes, hdRes, h1, h2, h3, h4, hrefRn', h5⟩
  by_cases hpv : piv = v₀
  · have hout_eq : out =
        (let tgt := if b then rR else rL
         let ext := if b then ξ else σ
         match tgt with
         | none => (none, none)
         | some d => (irmApplyLockClause Φ.qprefix (t + 1) a' ext d, some b)) := by
      dsimp only [out, irmExistResolveOut]; simp only [hpv, ↓reduceIte]
    cases hb : b
    · have hout' : out =
          match rL with
          | none => (none, none)
          | some d => (irmApplyLockClause Φ.qprefix (t + 1) a' σ d, some false) := by
        simpa [hb] using hout_eq
      have hlive_imp : (¬∃ l ∈ dPrev, l.var = v₀ ∧ l.sign = false) → rL.isSome = true := by
        intro hno
        apply hrL_live
        rintro ⟨l, hl, hlv, hls⟩
        rw [hb] at hls
        have hnm : (!irmIsPivotMatch piv true τL l) = true := by
          have hm : irmIsPivotMatch piv true τL l = false := by
            simp [irmIsPivotMatch, hls]
          simp [hm]
        exact hno ⟨irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a σ) l,
          (hdL_sub l hl hnm).2, by simpa [irmInstLitLD] using hlv,
          by simpa [irmInstLitLD] using hls⟩
      cases hrL_e : rL with
      | none =>
          rw [hrL_e] at hout'
          refine ⟨(fun _ h => (by rw [hout'] at h; cases h)),
            (fun _ h => (by rw [hout'] at h; cases h)),
            (fun _ h => (by rw [hout'] at h; cases h)),
            (fun _ h => (by rw [hout'] at h; cases h)),
            (fun hno => (by have := hlive_imp (by simpa [hb] using hno); rw [hrL_e] at this; cases this))⟩
      | some dLn =>
          have hnom : dLn.any (irmIsPivotMatch piv true τL) = false := by
            cases ha : dLn.any (irmIsPivotMatch piv true τL) with
            | false => rfl
            | true =>
                exfalso
                obtain ⟨l, hl, hm⟩ := List.any_eq_true.mp ha
                have hvar : l.var = piv := by
                  dsimp only [irmIsPivotMatch] at hm
                  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hm).1).1
                exact (hrL dLn hrL_e l hl).2 (hvar.trans hpv)
          obtain ⟨dRes, hdRes, h1, h2, h3, h4, hrefF, h5⟩ := hlock_L dLn hrL_e hnom
          rw [hrL_e] at hout'; dsimp only at hout'; rw [hdRes] at hout'
          refine ⟨(fun dK hdK => ?_), (fun h _ => (by rw [hout'] at h; cases h)),
            (fun _ _ => ⟨dLn, rfl, hrefF, by rw [hout', hdRes]⟩),
            (fun h _ => (by rw [hout'] at h; cases h)),
            (fun _ => (by rw [hout']; rfl))⟩
          rw [hout'] at hdK; injection hdK with heq; subst heq
          exact ⟨h1, h2, h3, h4, h5⟩
    · have hout' : out =
          match rR with
          | none => (none, none)
          | some d => (irmApplyLockClause Φ.qprefix (t + 1) a' ξ d, some true) := by
        simpa [hb] using hout_eq
      have hlive_imp : (¬∃ l ∈ dPrev, l.var = v₀ ∧ l.sign = true) → rR.isSome = true := by
        intro hno
        apply hrR_live
        rintro ⟨l, hl, hlv, hls⟩
        rw [hb] at hls
        have hnm : (!irmIsPivotMatch piv false τR l) = true := by
          have hm : irmIsPivotMatch piv false τR l = false := by
            simp [irmIsPivotMatch, hls]
          simp [hm]
        exact hno ⟨irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ξ) l,
          (hdR_sub l hl hnm).2, by simpa [irmInstLitLD] using hlv,
          by simpa [irmInstLitLD] using hls⟩
      cases hrR_e : rR with
      | none =>
          rw [hrR_e] at hout'
          refine ⟨(fun _ h => (by rw [hout'] at h; cases h)),
            (fun _ h => (by rw [hout'] at h; cases h)),
            (fun _ h => (by rw [hout'] at h; cases h)),
            (fun _ h => (by rw [hout'] at h; cases h)),
            (fun hno => (by have := hlive_imp (by simpa [hb] using hno); rw [hrR_e] at this; cases this))⟩
      | some dRn =>
          have hnom : dRn.any (irmIsPivotMatch piv false τR) = false := by
            cases ha : dRn.any (irmIsPivotMatch piv false τR) with
            | false => rfl
            | true =>
                exfalso
                obtain ⟨l, hl, hm⟩ := List.any_eq_true.mp ha
                have hvar : l.var = piv := by
                  dsimp only [irmIsPivotMatch] at hm
                  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hm).1).1
                exact (hrR dRn hrR_e l hl).2 (hvar.trans hpv)
          obtain ⟨dRes, hdRes, h1, h2, h3, h4, hrefT, h5⟩ := hlock_R dRn hrR_e hnom
          rw [hrR_e] at hout'; dsimp only at hout'; rw [hdRes] at hout'
          refine ⟨(fun dK hdK => ?_), (fun h _ => (by rw [hout'] at h; cases h)),
            (fun h _ => (by rw [hout'] at h; cases h)),
            (fun _ _ => ⟨dRn, rfl, hrefT, by rw [hout', hdRes]⟩),
            (fun _ => (by rw [hout']; rfl))⟩
          rw [hout'] at hdK; injection hdK with heq; subst heq
          exact ⟨h1, h2, h3, h4, h5⟩
  · have ht1_le : t + 1 ≤ levelOf Φ.qprefix piv := by
      have hne_t : levelOf Φ.qprefix piv ≠ t := fun heq =>
        hpv (levelOf_inj_of_nodup Φ.wf_prefix (mem_vars_of_isExistVar hex_piv) hv₀_mem
          (heq.trans hlev.symm))
      omega
    have hlive_L : (¬∃ l ∈ dPrev, l.var = v₀ ∧ l.sign = b) → rL.isSome = true := by
      intro hno; apply hrL_live; rintro ⟨l, hl, hlv, hls⟩
      have hnm : (!irmIsPivotMatch piv true τL l) = true := by
        have hm : irmIsPivotMatch piv true τL l = false := by
          simp [irmIsPivotMatch, show l.var ≠ piv from hlv.symm ▸ (Ne.symm hpv)]
        simp [hm]
      exact hno ⟨irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a σ) l,
        (hdL_sub l hl hnm).2, by simpa [irmInstLitLD] using hlv,
        by simpa [irmInstLitLD] using hls⟩
    have hlive_R : (¬∃ l ∈ dPrev, l.var = v₀ ∧ l.sign = b) → rR.isSome = true := by
      intro hno; apply hrR_live; rintro ⟨l, hl, hlv, hls⟩
      have hnm : (!irmIsPivotMatch piv false τR l) = true := by
        have hm : irmIsPivotMatch piv false τR l = false := by
          simp [irmIsPivotMatch, show l.var ≠ piv from hlv.symm ▸ (Ne.symm hpv)]
        simp [hm]
      exact hno ⟨irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ξ) l,
        (hdR_sub l hl hnm).2, by simpa [irmInstLitLD] using hlv,
        by simpa [irmInstLitLD] using hls⟩
    cases hrL_e : rL with
    | none =>
        cases hrR_e : rR with
        | none =>
            have hout' : out = (none, none) := by
              dsimp only [out, irmExistResolveOut]; simp only [hpv, ↓reduceIte, hrL_e, hrR_e]
            refine ⟨(fun _ h => (by rw [hout'] at h; cases h)),
              (fun _ h => (by rw [hout'] at h; cases h)),
              (fun h _ => (by rw [hout'] at h; cases h)),
              (fun h _ => (by rw [hout'] at h; cases h)),
              (fun hno => (by have := hlive_L hno; rw [hrL_e] at this; cases this))⟩
        | some dRn =>
            have hout' : out =
                (if !(dRn.any (irmIsPivotMatch piv false τR)) then
                   (irmApplyLockClause Φ.qprefix (t + 1) a' ξ dRn, some true)
                 else (none, none)) := by
              dsimp only [out, irmExistResolveOut]; simp only [hpv, ↓reduceIte, hrL_e, hrR_e]; rfl
            by_cases hnomR : (!(dRn.any (irmIsPivotMatch piv false τR))) = true
            · simp only [hnomR, ↓reduceIte] at hout'
              have hnomRf : dRn.any (irmIsPivotMatch piv false τR) = false := by
                cases h : dRn.any (irmIsPivotMatch piv false τR)
                · rfl
                · rw [h] at hnomR; cases hnomR
              obtain ⟨dRes, hdRes, h1, h2, h3, h4, hrefT, h5⟩ := hlock_R dRn hrR_e hnomRf
              rw [hdRes] at hout'
              refine ⟨(fun dK hdK => ?_), (fun h _ => (by rw [hout'] at h; cases h)),
                (fun h _ => (by rw [hout'] at h; cases h)),
                (fun _ _ => ⟨dRn, rfl, hrefT, by rw [hout', hdRes]⟩),
                (fun _ => (by rw [hout']; rfl))⟩
              rw [hout'] at hdK; injection hdK with heq; subst heq; exact ⟨h1, h2, h3, h4, h5⟩
            · have hnomR' : (!(dRn.any (irmIsPivotMatch piv false τR))) = false :=
                Bool.eq_false_iff.mpr hnomR
              simp only [hnomR', Bool.false_eq_true, ↓reduceIte] at hout'
              refine ⟨(fun _ h => (by rw [hout'] at h; cases h)),
                (fun _ h => (by rw [hout'] at h; cases h)),
                (fun h _ => (by rw [hout'] at h; cases h)),
                (fun h _ => (by rw [hout'] at h; cases h)),
                (fun hno => (by have := hlive_L hno; rw [hrL_e] at this; cases this))⟩
    | some dLn =>
        cases hrR_e : rR with
        | none =>
            have hout' : out =
                (if !(dLn.any (irmIsPivotMatch piv true τL)) then
                   (irmApplyLockClause Φ.qprefix (t + 1) a' σ dLn, some false)
                 else (none, none)) := by
              dsimp only [out, irmExistResolveOut]; simp only [hpv, ↓reduceIte, hrL_e, hrR_e]; rfl
            by_cases hnomL : (!(dLn.any (irmIsPivotMatch piv true τL))) = true
            · simp only [hnomL, ↓reduceIte] at hout'
              have hnomLf : dLn.any (irmIsPivotMatch piv true τL) = false := by
                cases h : dLn.any (irmIsPivotMatch piv true τL)
                · rfl
                · rw [h] at hnomL; cases hnomL
              obtain ⟨dRes, hdRes, h1, h2, h3, h4, hrefF, h5⟩ := hlock_L dLn hrL_e hnomLf
              rw [hdRes] at hout'
              refine ⟨(fun dK hdK => ?_), (fun h _ => (by rw [hout'] at h; cases h)),
                (fun _ _ => ⟨dLn, rfl, hrefF, by rw [hout', hdRes]⟩),
                (fun h _ => (by rw [hout'] at h; cases h)),
                (fun _ => (by rw [hout']; rfl))⟩
              rw [hout'] at hdK; injection hdK with heq; subst heq; exact ⟨h1, h2, h3, h4, h5⟩
            · have hnomL' : (!(dLn.any (irmIsPivotMatch piv true τL))) = false :=
                Bool.eq_false_iff.mpr hnomL
              simp only [hnomL', Bool.false_eq_true, ↓reduceIte] at hout'
              refine ⟨(fun _ h => (by rw [hout'] at h; cases h)),
                (fun _ h => (by rw [hout'] at h; cases h)),
                (fun h _ => (by rw [hout'] at h; cases h)),
                (fun h _ => (by rw [hout'] at h; cases h)),
                (fun hno => (by have := hlive_R hno; rw [hrR_e] at this; cases this))⟩
        | some dRn =>
            have hout' : out =
                (if !(dLn.any (irmIsPivotMatch piv true τL)) then
                   (irmApplyLockClause Φ.qprefix (t + 1) a' σ dLn, some false)
                 else if !(dRn.any (irmIsPivotMatch piv false τR)) then
                   (irmApplyLockClause Φ.qprefix (t + 1) a' ξ dRn, some true)
                 else
                   let dL' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix (t + 1) a' σ)
                     (dLn.filter (fun l => !irmIsPivotMatch piv true τL l))
                   let dR' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix (t + 1) a' ξ)
                     (dRn.filter (fun l => !irmIsPivotMatch piv false τR l))
                   if dL'.isEmpty && dR'.isEmpty then (some [], none)
                   else
                     let d' := (dL' ++ dR').filter (irmLitMatchesAssign Φ.qprefix (t + 1) a')
                     if d'.isEmpty then (none, none) else (some d', none)) := by
              dsimp only [out, irmExistResolveOut]; simp only [hpv, ↓reduceIte, hrL_e, hrR_e]; rfl
            by_cases hnomL : (!(dLn.any (irmIsPivotMatch piv true τL))) = true
            · simp only [hnomL, ↓reduceIte] at hout'
              have hnomLf : dLn.any (irmIsPivotMatch piv true τL) = false := by
                cases h : dLn.any (irmIsPivotMatch piv true τL)
                · rfl
                · rw [h] at hnomL; cases hnomL
              obtain ⟨dRes, hdRes, h1, h2, h3, h4, hrefF, h5⟩ := hlock_L dLn hrL_e hnomLf
              rw [hdRes] at hout'
              refine ⟨(fun dK hdK => ?_), (fun h _ => (by rw [hout'] at h; cases h)),
                (fun _ _ => ⟨dLn, rfl, hrefF, by rw [hout', hdRes]⟩),
                (fun h _ => (by rw [hout'] at h; cases h)),
                (fun _ => (by rw [hout']; rfl))⟩
              rw [hout'] at hdK; injection hdK with heq; subst heq; exact ⟨h1, h2, h3, h4, h5⟩
            · have hnomL' : (!(dLn.any (irmIsPivotMatch piv true τL))) = false :=
                Bool.eq_false_iff.mpr hnomL
              have hmLn : dLn.any (irmIsPivotMatch piv true τL) = true := by
                cases h : dLn.any (irmIsPivotMatch piv true τL)
                · exfalso; apply hnomL; rw [h]; rfl
                · rfl
              simp only [hnomL', Bool.false_eq_true, ↓reduceIte] at hout'
              by_cases hnomR : (!(dRn.any (irmIsPivotMatch piv false τR))) = true
              · simp only [hnomR, ↓reduceIte] at hout'
                have hnomRf : dRn.any (irmIsPivotMatch piv false τR) = false := by
                  cases h : dRn.any (irmIsPivotMatch piv false τR)
                  · rfl
                  · rw [h] at hnomR; cases hnomR
                obtain ⟨dRes, hdRes, h1, h2, h3, h4, hrefT, h5⟩ := hlock_R dRn hrR_e hnomRf
                rw [hdRes] at hout'
                refine ⟨(fun dK hdK => ?_), (fun h _ => (by rw [hout'] at h; cases h)),
                  (fun h _ => (by rw [hout'] at h; cases h)),
                  (fun _ _ => ⟨dRn, rfl, hrefT, by rw [hout', hdRes]⟩),
                  (fun _ => (by rw [hout']; rfl))⟩
                rw [hout'] at hdK; injection hdK with heq; subst heq; exact ⟨h1, h2, h3, h4, h5⟩
              · have hnomR' : (!(dRn.any (irmIsPivotMatch piv false τR))) = false :=
                  Bool.eq_false_iff.mpr hnomR
                have hmRn : dRn.any (irmIsPivotMatch piv false τR) = true := by
                  cases h : dRn.any (irmIsPivotMatch piv false τR)
                  · exfalso; apply hnomR; rw [h]; rfl
                  · rfl
                simp only [hnomR', Bool.false_eq_true, ↓reduceIte] at hout'
                obtain ⟨hvaLn, hmLn_a, hhomLn, hrefLn⟩ := hrL_ok dLn hrL_e
                obtain ⟨hvaRn, hmRn_a, hhomRn, hrefRn⟩ := hrR_ok dRn hrR_e
                let dL' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix (t + 1) a' σ)
                  (dLn.filter (fun l => !irmIsPivotMatch piv true τL l))
                let dR' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix (t + 1) a' ξ)
                  (dRn.filter (fun l => !irmIsPivotMatch piv false τR l))
                have hmatch_dL' : ∀ l ∈ dL', irmLitMatchesAssign Φ.qprefix (t + 1) a' l = true := by
                  intro l hl
                  rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
                  obtain ⟨hl₀_mem, hnm₀⟩ := List.mem_filter.mp hl₀
                  have hcan_i : (irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix (t + 1) a' σ) l₀).annot =
                      irmCanonAnnot Φ.qprefix l₀.var _ := (irmCanonAnnot_idem' Φ.wf_prefix l₀.var _).symm
                  rw [irmLitMatchesAssign_exist Φ.wf_prefix hv₀_mem hlev hnuv hcan_i, hσ_eq]
                  exact (hdL_sub l₀ (hrL dLn hrL_e l₀ hl₀_mem).1 hnm₀).1
                have hmatch_dR' : ∀ l ∈ dR', irmLitMatchesAssign Φ.qprefix (t + 1) a' l = true := by
                  intro l hl
                  rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
                  obtain ⟨hl₀_mem, hnm₀⟩ := List.mem_filter.mp hl₀
                  have hcan_i : (irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix (t + 1) a' ξ) l₀).annot =
                      irmCanonAnnot Φ.qprefix l₀.var _ := (irmCanonAnnot_idem' Φ.wf_prefix l₀.var _).symm
                  rw [irmLitMatchesAssign_exist Φ.wf_prefix hv₀_mem hlev hnuv hcan_i, hξ_eq]
                  exact (hdR_sub l₀ (hrR dRn hrR_e l₀ hl₀_mem).1 hnm₀).1
                have hfilt_eq : (dL' ++ dR').filter (irmLitMatchesAssign Φ.qprefix (t + 1) a') = dL' ++ dR' := by
                  rw [List.filter_eq_self]; intro l hl
                  exact (List.mem_append.mp hl).elim (hmatch_dL' l) (hmatch_dR' l)
                have hsub_d' : ∀ l ∈ dL' ++ dR', l ∈ dPrev ∧ l.var ≠ v₀ := by
                  intro l hl
                  rcases List.mem_append.mp hl with hlL | hlR
                  · rcases List.mem_map.mp hlL with ⟨l₀, hl₀, rfl⟩
                    obtain ⟨hl₀_mem, hnm₀⟩ := List.mem_filter.mp hl₀
                    have hl₀_old := hrL dLn hrL_e l₀ hl₀_mem
                    rw [hσ_eq]
                    exact ⟨(hdL_sub l₀ hl₀_old.1 hnm₀).2, by simpa [irmInstLitLD] using hl₀_old.2⟩
                  · rcases List.mem_map.mp hlR with ⟨l₀, hl₀, rfl⟩
                    obtain ⟨hl₀_mem, hnm₀⟩ := List.mem_filter.mp hl₀
                    have hl₀_old := hrR dRn hrR_e l₀ hl₀_mem
                    rw [hξ_eq]
                    exact ⟨(hdR_sub l₀ hl₀_old.1 hnm₀).2, by simpa [irmInstLitLD] using hl₀_old.2⟩
                have hva_subL : irmVarsAbove Φ.qprefix (t + 1)
                    (dLn.filter (fun l => !irmIsPivotMatch piv true τL l)) :=
                  fun l hl => hvaLn l (List.mem_filter.mp hl).1
                have hva_subR : irmVarsAbove Φ.qprefix (t + 1)
                    (dRn.filter (fun l => !irmIsPivotMatch piv false τR l)) :=
                  fun l hl => hvaRn l (List.mem_filter.mp hl).1
                have hva_app : irmVarsAbove Φ.qprefix (t + 1) (dL' ++ dR') := fun l hl =>
                  (List.mem_append.mp hl).elim
                    (irmVarsAbove_instClauseLD Φ.wf_prefix hva_subL l)
                    (irmVarsAbove_instClauseLD Φ.wf_prefix hva_subR l)
                obtain ⟨pLn_m, hpLn_m, hpmLn⟩ := List.any_eq_true.mp hmLn
                obtain ⟨pRn_m, hpRn_m, hpmRn⟩ := List.any_eq_true.mp hmRn
                have hhom_app : irmUnivHomog Φ.qprefix (t + 1) (dL' ++ dR') :=
                  irmUnivHomog_resolve_append Φ.wf_prefix
                    (fun l hl => (List.mem_filter.mp hl).1) (fun l hl => (List.mem_filter.mp hl).1)
                    hvaLn hvaRn hhomLn hhomRn ⟨pLn_m, hpLn_m, hpmLn⟩ ⟨pRn_m, hpRn_m, hpmRn⟩
                    (fun u => irmAnnotRefines_dom_iff Φ.wf_prefix
                      (irmAnnotRefines_irmRestrictExt Φ.wf_prefix (t + 1) a' hσ_can).2
                      (irmAnnotRefines_irmRestrictExt Φ.wf_prefix (t + 1) a' hσ_can).1 hσ_can u)
                    (fun u => irmAnnotRefines_dom_iff Φ.wf_prefix
                      (irmAnnotRefines_irmRestrictExt Φ.wf_prefix (t + 1) a' hξ_can).2
                      (irmAnnotRefines_irmRestrictExt Φ.wf_prefix (t + 1) a' hξ_can).1 hξ_can u)
                    ht1_le
                have href_app : irmClauseRefines (dL' ++ dR') c := by
                  intro l hl
                  rcases List.mem_append.mp hl with hlL | hlR
                  · rcases List.mem_map.mp hlL with ⟨l₀, hl₀, rfl⟩
                    obtain ⟨hl₀_m, hnm₀⟩ := List.mem_filter.mp hl₀
                    obtain ⟨lc, hlc, hv, hs, ha⟩ := hrefLn l₀ hl₀_m
                    have hne_p : (lc != ⟨piv, true, τL⟩) = true := by
                      cases hc_eq : (lc == ⟨piv, true, τL⟩)
                      · exact bne_iff_ne.mpr fun h => by rw [h, beq_self_eq_true] at hc_eq; cases hc_eq
                      · exfalso
                        have heq := beq_iff_eq.mp hc_eq; subst heq
                        have hmt : irmIsPivotMatch piv true τL l₀ = true := by
                          dsimp only [irmIsPivotMatch]; simp only [Bool.and_eq_true]
                          exact ⟨⟨beq_iff_eq.mpr hv.symm, beq_iff_eq.mpr hs.symm⟩, ha⟩
                        rw [hmt] at hnm₀; cases hnm₀
                    have hm_lc := hc_mapL lc (List.mem_filter.mpr ⟨hlc, hne_p⟩)
                    refine ⟨irmInstLitLD Φ.qprefix σ lc, hm_lc, hv, hs, ?_⟩
                    dsimp only [irmInstLitLD]; rw [hv]
                    exact irmAnnotRefines_irmInstAnnotLD_both Φ.wf_prefix ha
                      (irmAnnotRefines_irmRestrictExt Φ.wf_prefix (t + 1) a' hσ_can).2
                      (hvaLn l₀ hl₀_m).2.2.1 (hv ▸ (irmClauseWF_props hwfL lc hlc).2)
                  · rcases List.mem_map.mp hlR with ⟨l₀, hl₀, rfl⟩
                    obtain ⟨hl₀_m, hnm₀⟩ := List.mem_filter.mp hl₀
                    obtain ⟨lc, hlc, hv, hs, ha⟩ := hrefRn l₀ hl₀_m
                    have hne_p : (lc != ⟨piv, false, τR⟩) = true := by
                      cases hc_eq : (lc == ⟨piv, false, τR⟩)
                      · exact bne_iff_ne.mpr fun h => by rw [h, beq_self_eq_true] at hc_eq; cases hc_eq
                      · exfalso
                        have heq := beq_iff_eq.mp hc_eq; subst heq
                        have hmt : irmIsPivotMatch piv false τR l₀ = true := by
                          dsimp only [irmIsPivotMatch]; simp only [Bool.and_eq_true]
                          exact ⟨⟨beq_iff_eq.mpr hv.symm, beq_iff_eq.mpr hs.symm⟩, ha⟩
                        rw [hmt] at hnm₀; cases hnm₀
                    have hm_lc := hc_mapR lc (List.mem_filter.mpr ⟨hlc, hne_p⟩)
                    refine ⟨irmInstLitLD Φ.qprefix ξ lc, hm_lc, hv, hs, ?_⟩
                    dsimp only [irmInstLitLD]; rw [hv]
                    exact irmAnnotRefines_irmInstAnnotLD_both Φ.wf_prefix ha
                      (irmAnnotRefines_irmRestrictExt Φ.wf_prefix (t + 1) a' hξ_can).2
                      (hvaRn l₀ hl₀_m).2.2.1 (hv ▸ (irmClauseWF_props hwfR lc hlc).2)
                change out =
                    (if dL'.isEmpty && dR'.isEmpty then (some [], none)
                     else
                       let d' := (dL' ++ dR').filter (irmLitMatchesAssign Φ.qprefix (t + 1) a')
                       if d'.isEmpty then (none, none) else (some d', none)) at hout'
                by_cases hempty : dL'.isEmpty && dR'.isEmpty
                · simp only [hempty, ↓reduceIte] at hout'
                  refine ⟨(fun dK hdK => ?_), (fun _ _ => ?_),
                    (fun h _ => (by rw [hout'] at h; cases h)),
                    (fun h _ => (by rw [hout'] at h; cases h)),
                    (fun _ => (by rw [hout']; rfl))⟩
                  · rw [hout'] at hdK; injection hdK with heq; subst heq
                    exact ⟨(fun _ h => (by cases h)), (fun _ h => (by cases h)),
                      (fun _ _ _ => Or.inr (fun _ h => (by cases h))),
                      (fun _ h => (by cases h)), (fun _ h => (by cases h))⟩
                  · refine ⟨ht1_le, dLn, dRn, rfl, rfl, hmLn, hmRn, ?_⟩
                    rw [hout']
                    change some [] = some (if dL'.isEmpty && dR'.isEmpty then [] else dL' ++ dR')
                    rw [hempty]; rfl
                · have hempty_f : (dL'.isEmpty && dR'.isEmpty) = false := Bool.eq_false_iff.mpr hempty
                  have hne_app : (dL' ++ dR').isEmpty = false := by
                    rw [List.isEmpty_eq_false_iff_exists_mem]
                    cases h1 : dL'.isEmpty
                    · obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil dL' (fun h => by simp [h] at h1)
                      exact ⟨l, List.mem_append_left _ hl⟩
                    · have h2 : dR'.isEmpty = false := by
                        cases h : dR'.isEmpty
                        · rfl
                        · exfalso; apply hempty; rw [h1, h]; rfl
                      obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil dR' (fun h => by simp [h] at h2)
                      exact ⟨l, List.mem_append_right _ hl⟩
                  simp only [hempty_f, Bool.false_eq_true, ↓reduceIte, hfilt_eq, hne_app] at hout'
                  refine ⟨(fun dK hdK => ?_), (fun _ _ => ?_),
                    (fun h _ => (by rw [hout'] at h; cases h)),
                    (fun h _ => (by rw [hout'] at h; cases h)),
                    (fun _ => (by rw [hout']; rfl))⟩
                  · rw [hout'] at hdK; injection hdK with heq; subst heq
                    exact ⟨hva_app,
                      fun l hl => (List.mem_append.mp hl).elim (hmatch_dL' l) (hmatch_dR' l),
                      hhom_app, href_app, hsub_d'⟩
                  · refine ⟨ht1_le, dLn, dRn, rfl, rfl, hmLn, hmRn, ?_⟩
                    rw [hout']
                    change some (dL' ++ dR') = some (if dL'.isEmpty && dR'.isEmpty then [] else dL' ++ dR')
                    rw [hempty_f]; rfl

/-- Existential restriction preserves `irmRoundInv`, keeps surviving residuals elementwise inside
`dK` excluding `v₀`, and preserves liveness whenever `(v₀, b)` does not occur in `dK`. -/
theorem restrictIRMRound_exist {Φ : PCNF} {t v₀ : Nat}
    (hv₀_mem : v₀ ∈ prefixVars Φ.qprefix) (hlev : levelOf Φ.qprefix v₀ = t)
    (hnuv : isUnivVar Φ.qprefix v₀ = false)
    {a : QAssign} {b : Bool} {steps : List IRMStep} {prev : List IRMStepState}
    (hinv : irmRoundInv Φ t a steps prev) :
    let a' := updateAssign a v₀ b
    let rs := restrictIRMRound Φ.qprefix (t + 1) a' v₀ b steps prev
    irmRoundInv Φ (t + 1) a' steps rs ∧
    ∀ (k : Nat) (_hk : k < steps.length) (hk1 : k < prev.length) (hk2 : k < rs.length),
      ∀ dK, (prev[k]'hk1).core = some dK →
        (∀ dK', (rs[k]'hk2).core = some dK' → ∀ l ∈ dK', l ∈ dK ∧ l.var ≠ v₀) ∧
        ((¬∃ l ∈ dK, l.var = v₀ ∧ l.sign = b) → (rs[k]'hk2).core.isSome = true) := by
  have hex_v₀ : isExistVar Φ.qprefix v₀ = true := isExistVar_of_not_isUniv hv₀_mem hnuv
  induction steps using List.reverseRecOn generalizing prev with
  | nil =>
      obtain ⟨hlen, _⟩ := hinv
      have hnil : prev = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      subst hnil
      exact ⟨⟨rfl, fun _ hk => False.elim (Nat.not_lt_zero _ hk),
        fun _ hk => False.elim (Nat.not_lt_zero _ hk)⟩,
        fun _ hk => False.elim (Nat.not_lt_zero _ hk)⟩
  | append_singleton xs x ih =>
      cases prev using List.reverseRecOn with
      | nil => obtain ⟨hlen, _⟩ := hinv; simp at hlen
      | append_singleton ps p =>
          have hinv_xs := irmRoundInv_prefix hinv
          have ih_xs := ih hinv_xs
          have hps_len : ps.length = xs.length := hinv_xs.1
          let a' := updateAssign a v₀ b
          have hr_app := restrictIRMRound_append Φ.qprefix (t + 1) a' v₀ b xs ps x p hps_len
          have hrlen := restrictIRMRound_length (P := Φ.qprefix) (tNext := t + 1)
            (a' := a') (v₀ := v₀) (b := b) hps_len
          let rs_xs := restrictIRMRound Φ.qprefix (t + 1) a' v₀ b xs ps
          let rn := stepRestrictIRMState Φ.qprefix (t + 1) a' v₀ b rs_xs x p
          let xsa := xs ++ [x]
          let psa := ps ++ [p]
          have hxs_lt : xs.length < xsa.length := by simp [xsa]
          have hps_lt : xs.length < psa.length := hinv.1 ▸ hxs_lt
          have hprev_raw := hinv.2.2 xs.length hxs_lt
          have hx_get : xsa[xs.length]'hxs_lt = x := by simp [xsa]
          have hp_get : psa[xs.length]'hps_lt = p := by
            dsimp only [psa]; rw [List.getElem_append_right (by omega)]; simp [hps_len]
          dsimp only at hprev_raw
          rw [List.getElem_append_right (Nat.le_refl xs.length)] at hprev_raw
          rw [List.getElem_append_right (Nat.le_of_eq hps_len)] at hprev_raw
          simp only [hps_len, Nat.sub_self, List.getElem_cons_zero] at hprev_raw
          obtain ⟨hwf_x, hcore_p, hax_p, hinst_p, hmerge_p, hres_p⟩ := hprev_raw
          have hparent_lt : ∀ {i : Nat} (hi : i < xs.length),
              psa[i]'(hinv.1 ▸ Nat.lt_trans hi hxs_lt) = ps[i]'(hps_len ▸ hi) := fun hi =>
            List.getElem_append_left (hps_len ▸ hi)
          have hs_lt : ∀ {i : Nat} (hi : i < xs.length),
              xsa[i]'(Nat.lt_trans hi hxs_lt) = xs[i]'hi := fun hi =>
            List.getElem_append_left hi
          have hpar_live : rn.core.isSome = true →
              (∃ raw c, x = .axiomClause raw c) ∨
              ∃ (i : Nat) (hi : i < xs.length), (rs_xs[i]'(hrlen ▸ hi)).core.isSome = true :=
            stepRestrictIRMState_parent_live hrlen
              (fun idx ξ c hx => ⟨(hinst_p idx ξ c hx).1, (hinst_p idx ξ c hx).2.1, trivial⟩)
              (fun idx v sgn τ₁ τ₂ c hx => ⟨(hmerge_p idx v sgn τ₁ τ₂ c hx).1, trivial⟩)
              (fun piv τ ξ σ iL iR c hx =>
                ⟨(hres_p piv τ ξ σ iL iR c hx).1, (hres_p piv τ ξ σ iL iR c hx).2.1, trivial⟩)
          have hstep_ok :
              (∀ dK, rn.core = some dK →
                irmVarsAbove Φ.qprefix (t + 1) dK ∧
                (∀ l ∈ dK, irmLitMatchesAssign Φ.qprefix (t + 1) a' l = true) ∧
                irmUnivHomog Φ.qprefix (t + 1) dK ∧
                irmClauseRefines dK x.clause) ∧
              (∀ raw c, x = .axiomClause raw c →
                raw ∈ Φ.matrix ∧ rn.lock = none ∧
                (∃ ξ, univLitsFalsifying Φ.qprefix raw = some ξ ∧
                  irmClauseEq c (irmAxiomClause Φ.qprefix raw ξ) = true) ∧
                (rn.core.isSome = true →
                  (∀ ql ∈ raw, levelOf Φ.qprefix ql.var < t + 1 → ql.eval a' = false) ∧
                  ∃ dK, rn.core = some dK ∧ irmSameLitSetAbove Φ.qprefix (t + 1) dK c)) ∧
              (∀ idx ξ c, x = .inst idx ξ c →
                ∃ hidx : idx < xs.length, rn.lock = none ∧
                irmClauseEq c (irmInstClause Φ.qprefix ξ (xs[idx]'hidx).clause) = true ∧
                (rn.core.isSome = true →
                  ∃ d₀, (rs_xs[idx]'(hrlen ▸ hidx)).core = some d₀ ∧
                    rn.core =
                      (if d₀.isEmpty then some []
                       else
                         let d' := (irmInstClause Φ.qprefix ξ d₀).filter
                           (irmLitMatchesAssign Φ.qprefix (t + 1) a')
                         if d'.isEmpty then none else some d'))) ∧
              (∀ idx v sgn τ₁ τ₂ c, x = .merge idx v sgn τ₁ τ₂ c →
                ∃ hidx : idx < xs.length, rn.lock = none ∧
                irmClauseRefines (xs[idx]'hidx).clause c ∧
                rn.core = (rs_xs[idx]'(hrlen ▸ hidx)).core) ∧
              (∀ piv τ ξ σ iL iR c, x = .resolve piv τ ξ σ iL iR c →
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
                (rn.lock = none → rn.core.isSome = true →
                  t + 1 ≤ levelOf Φ.qprefix piv ∧
                  ∃ dL dR,
                    (rs_xs[iL]'(hrlen ▸ hiL)).core = some dL ∧
                    (rs_xs[iR]'(hrlen ▸ hiR)).core = some dR ∧
                    dL.any (irmIsPivotMatch piv true τL) = true ∧
                    dR.any (irmIsPivotMatch piv false τR) = true ∧
                    let dL' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix (t + 1) a' σ)
                      (dL.filter (fun l => !irmIsPivotMatch piv true τL l))
                    let dR' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix (t + 1) a' ξ)
                      (dR.filter (fun l => !irmIsPivotMatch piv false τR l))
                    rn.core = some (if dL'.isEmpty && dR'.isEmpty then [] else dL' ++ dR')) ∧
                (rn.lock = some false →
                  rn.core.isSome = true →
                  ∃ dL, (rs_xs[iL]'(hrlen ▸ hiL)).core = some dL ∧
                    irmClauseRefines dL ((xs[iL]'hiL).clause.filter (· != ⟨piv, true, τL⟩)) ∧
                    rn.core = irmApplyLockClause Φ.qprefix (t + 1) a' σ dL) ∧
                (rn.lock = some true →
                  rn.core.isSome = true →
                  ∃ dR, (rs_xs[iR]'(hrlen ▸ hiR)).core = some dR ∧
                    irmClauseRefines dR ((xs[iR]'hiR).clause.filter (· != ⟨piv, false, τR⟩)) ∧
                    rn.core = irmApplyLockClause Φ.qprefix (t + 1) a' ξ dR)) ∧
              (∀ dK, p.core = some dK →
                (∀ dK', rn.core = some dK' → ∀ l ∈ dK', l ∈ dK ∧ l.var ≠ v₀) ∧
                ((¬∃ l ∈ dK, l.var = v₀ ∧ l.sign = b) → rn.core.isSome = true)) := by
            cases hx : x with
            | axiomClause raw c =>
                obtain ⟨hraw, hplock, ⟨ξ, huf, hceq⟩, hp_imp⟩ := hax_p raw c hx
                have hce := irmClauseEq_mem hceq
                dsimp only [rn]; rw [hx]; dsimp only [stepRestrictIRMState]
                cases hp0 : p.core with
                | none =>
                    refine ⟨(fun _ h => (by cases h)), (fun raw' c' heq => ?_),
                      (fun _ _ _ h => (by cases h)), (fun _ _ _ _ _ _ h => (by cases h)),
                      (fun _ _ _ _ _ _ _ h => (by cases h)), (fun _ h => (by cases h))⟩
                    injection heq with hr hc; subst hr hc
                    exact ⟨hraw, rfl, ⟨ξ, huf, hceq⟩, fun h => by cases h⟩
                | some dPrev =>
                    obtain ⟨hvaP, hmatchP, hhomP, hrefP⟩ := hcore_p dPrev hp0
                    obtain ⟨hltsP, dPrev', hdP', hsameP⟩ := hp_imp (by rw [hp0]; rfl)
                    have hdeq : dPrev = dPrev' := Option.some.inj (hp0.symm.trans hdP')
                    rw [← hdeq] at hsameP
                    by_cases hmem : ⟨v₀, b⟩ ∈ raw
                    · have hm_ax : ⟨v₀, b, irmCanonAnnot Φ.qprefix v₀ (irmBoolAnnot ξ)⟩ ∈ c := by
                        apply hce.2
                        dsimp only [irmAxiomClause]
                        exact List.mem_map.mpr ⟨⟨v₀, b⟩, List.mem_filter.mpr ⟨hmem, hex_v₀⟩, rfl⟩
                      obtain ⟨l₀, hl₀, hv₀, hs₀⟩ := hsameP.2 _ hm_ax (le_of_eq hlev.symm)
                      simp only [hmem, ↓reduceIte]
                      refine ⟨(fun _ h => (by cases h)), (fun raw' c' heq => ?_),
                        (fun _ _ _ h => (by cases h)), (fun _ _ _ _ _ _ h => (by cases h)),
                        (fun _ _ _ _ _ _ _ h => (by cases h)), (fun dK hdK => ?_)⟩
                      · injection heq with hr hc; subst hr hc
                        exact ⟨hraw, trivial, ⟨ξ, huf, hceq⟩, (fun h => (by cases h))⟩
                      · injection hdK with heq; subst heq
                        exact ⟨(fun _ h => (by cases h)), fun hno => absurd ⟨l₀, hl₀, hv₀, hs₀⟩ hno⟩
                    · simp only [hmem, ↓reduceIte, hnuv, Bool.false_eq_true]
                      by_cases hany : dPrev.any (fun l => l.var == v₀ && l.sign == b)
                      · simp only [hany, ↓reduceIte]
                        obtain ⟨l₀, hl₀, hm₀⟩ := List.any_eq_true.mp hany
                        obtain ⟨hv₀, hs₀⟩ := Bool.and_eq_true_iff.mp hm₀
                        refine ⟨(fun _ h => (by cases h)), (fun raw' c' heq => ?_),
                          (fun _ _ _ h => (by cases h)), (fun _ _ _ _ _ _ h => (by cases h)),
                          (fun _ _ _ _ _ _ _ h => (by cases h)), (fun dK hdK => ?_)⟩
                        · injection heq with hr hc; subst hr hc
                          exact ⟨hraw, trivial, ⟨ξ, huf, hceq⟩, (fun h => (by cases h))⟩
                        · injection hdK with heq; subst heq
                          exact ⟨(fun _ h => (by cases h)),
                            fun hno => absurd ⟨l₀, hl₀, beq_iff_eq.mp hv₀, beq_iff_eq.mp hs₀⟩ hno⟩
                      · have hanyf : dPrev.any (fun l => l.var == v₀ && l.sign == b) = false :=
                          Bool.eq_false_iff.mpr hany
                        simp only [hanyf, Bool.false_eq_true, ↓reduceIte]
                        let dNew := dPrev.filter (fun l => l.var != v₀)
                        have hvaN : irmVarsAbove Φ.qprefix (t + 1) dNew :=
                          irmVarsAbove_dropExist Φ.wf_prefix hv₀_mem hlev hvaP
                        have hmatchN : ∀ l ∈ dNew, irmLitMatchesAssign Φ.qprefix (t + 1) a' l = true := by
                          intro l hl
                          have hlP := (List.mem_filter.mp hl).1
                          rw [irmLitMatchesAssign_exist Φ.wf_prefix hv₀_mem hlev hnuv (hvaP l hlP).2.2.1]
                          exact hmatchP l hlP
                        have hhomN : irmUnivHomog Φ.qprefix (t + 1) dNew :=
                          irmUnivHomog_mono_exist Φ.wf_prefix hv₀_mem hlev hnuv
                            (irmUnivHomog_sub (fun l hl => (List.mem_filter.mp hl).1) hhomP)
                        have hrefN : irmClauseRefines dNew c :=
                          irmClauseRefines_of_subset (by rw [hx] at hrefP; exact hrefP)
                            (fun l hl => (List.mem_filter.mp hl).1)
                        have hevalN : ∀ ql ∈ raw, levelOf Φ.qprefix ql.var < t + 1 → ql.eval a' = false := by
                          intro ql hql hlt1
                          by_cases hlt : levelOf Φ.qprefix ql.var < t
                          · have hne : ql.var ≠ v₀ := fun h => by rw [h, hlev] at hlt; exact Nat.lt_irrefl _ hlt
                            dsimp only [QLit.eval, a', updateAssign]
                            simp only [hne, ↓reduceIte]
                            exact hltsP ql hql hlt
                          · have hleq : levelOf Φ.qprefix ql.var = t := by omega
                            have hvar_eq : ql.var = v₀ :=
                              levelOf_inj_of_nodup Φ.wf_prefix (Φ.wf_matrix raw hraw ql hql)
                                hv₀_mem (hleq.trans hlev.symm)
                            have hs_ne : ql.sign ≠ b := by
                              intro hs_eq
                              apply hmem
                              rcases ql with ⟨qv, qs⟩
                              dsimp only at hvar_eq hs_eq; subst hvar_eq hs_eq; exact hql
                            dsimp only [QLit.eval, a', updateAssign]
                            rw [hvar_eq]; simp only [↓reduceIte]
                            cases hs : ql.sign <;> cases hb : b <;>
                              first | rfl | (rw [hs, hb] at hs_ne; exact False.elim (hs_ne rfl))
                        have hsameN : irmSameLitSetAbove Φ.qprefix (t + 1) dNew c := by
                          constructor
                          · intro l hl; exact hsameP.1 l (List.mem_filter.mp hl).1
                          · intro lc hlc hge1
                            have hne : lc.var ≠ v₀ := fun h => by rw [h, hlev] at hge1; omega
                            obtain ⟨l, hl, hv, hs⟩ := hsameP.2 lc hlc (Nat.le_trans (Nat.le_succ t) hge1)
                            exact ⟨l, List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr (hv.symm ▸ hne)⟩, hv, hs⟩
                        refine ⟨(fun dK hdK => ?_), (fun raw' c' heq => ?_),
                          (fun _ _ _ h => (by cases h)), (fun _ _ _ _ _ _ h => (by cases h)),
                          (fun _ _ _ _ _ _ _ h => (by cases h)), (fun dK hdK => ?_)⟩
                        · injection hdK with heq; subst heq; dsimp only [IRMStep.clause]
                          exact ⟨hvaN, hmatchN, hhomN, hrefN⟩
                        · injection heq with hr hc; subst hr hc
                          exact ⟨hraw, trivial, ⟨ξ, huf, hceq⟩, fun _ => ⟨hevalN, dNew, rfl, hsameN⟩⟩
                        · injection hdK with heq; subst heq
                          refine ⟨fun dK' hdK' l hl => ?_, fun _ => rfl⟩
                          injection hdK' with heq2; subst heq2
                          have hf := List.mem_filter.mp hl
                          exact ⟨hf.1, bne_iff_ne.mp hf.2⟩
            | inst idx ξ c =>
                obtain ⟨hidx, hplock, hceq, hp_imp⟩ := hinst_p idx ξ c hx
                have hceq' : irmClauseEq c (irmInstClause Φ.qprefix ξ (xs[idx]'hidx).clause) = true := by
                  rw [hs_lt hidx] at hceq; exact hceq
                have hce := irmClauseEq_mem hceq'
                have hidx_r : idx < rs_xs.length := hrlen ▸ hidx
                have hg_r : rs_xs[idx]? = some (rs_xs[idx]'hidx_r) := List.getElem?_eq_getElem hidx_r
                have hidx_ps : idx < ps.length := hps_len ▸ hidx
                have hprev_props := hinv_xs.2.2 idx hidx
                have hr_props := ih_xs.1.2.2 idx hidx
                dsimp only [rn]; rw [hx]; dsimp only [stepRestrictIRMState]
                rw [hg_r]; dsimp only [Option.bind]
                cases hp0 : p.core with
                | none =>
                    refine ⟨(fun _ h => (by cases h)), (fun _ _ h => (by cases h)),
                      (fun idx' ξ' c' heq => ?_), (fun _ _ _ _ _ _ h => (by cases h)),
                      (fun _ _ _ _ _ _ _ h => (by cases h)), (fun _ h => (by cases h))⟩
                    injection heq with hi hξ hc; subst hi hξ hc
                    exact ⟨hidx, rfl, hceq', (fun h => (by cases h))⟩
                | some dPrev =>
                    obtain ⟨d₀, hd₀, hp_eq⟩ := hp_imp (by rw [hp0]; rfl)
                    rw [hparent_lt hidx] at hd₀
                    obtain ⟨hva₀, hm₀, hhom₀, _⟩ := hprev_props.2.1 d₀ hd₀
                    obtain ⟨ih_sub, ih_live⟩ := ih_xs.2 idx hidx hidx_ps hidx_r d₀ hd₀
                    have hp_dPrev : p.core = some dPrev := hp0
                    rw [hp_eq] at hp_dPrev
                    cases hd₀_e : d₀.isEmpty
                    · have hd₀_ne : d₀.isEmpty = false := hd₀_e
                      simp only [hd₀_ne, Bool.false_eq_true, ↓reduceIte] at hp_dPrev
                      have hprev_ne : ((irmInstClause Φ.qprefix ξ d₀).filter
                          (irmLitMatchesAssign Φ.qprefix t a)).isEmpty = false := by
                        cases h : ((irmInstClause Φ.qprefix ξ d₀).filter
                            (irmLitMatchesAssign Φ.qprefix t a)).isEmpty
                        · rfl
                        · rw [h] at hp_dPrev; cases hp_dPrev
                      have hdPrev_def : dPrev = (irmInstClause Φ.qprefix ξ d₀).filter
                          (irmLitMatchesAssign Φ.qprefix t a) := by
                        simp only [hprev_ne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hp_dPrev
                        exact hp_dPrev.symm
                      have hdPrev_ne : dPrev.isEmpty = false := by rw [hdPrev_def]; exact hprev_ne
                      have hlive_imp : (¬∃ l ∈ dPrev, l.var = v₀ ∧ l.sign = b) →
                          (rs_xs[idx]'hidx_r).core.isSome = true := by
                        intro hno
                        apply ih_live
                        rintro ⟨l, hl, hlv, hls⟩
                        have hall := (irmExist_inst_all_match Φ.wf_prefix hv₀_mem hlev hnuv hva₀ hm₀
                          hhom₀ (d₀' := []) (fun _ h => (by cases h)) hdPrev_def hdPrev_ne (b := b)).1
                        have hmem_p : irmInstLit Φ.qprefix ξ l ∈ dPrev := by
                          rw [hdPrev_def]
                          exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨l, hl, rfl⟩, hall l hl⟩
                        exact hno ⟨irmInstLit Φ.qprefix ξ l, hmem_p,
                          by simpa [irmInstLit] using hlv, by simpa [irmInstLit] using hls⟩
                      cases hr0 : (rs_xs[idx]'hidx_r).core with
                      | none =>
                          refine ⟨(fun _ h => (by cases h)), (fun _ _ h => (by cases h)),
                            (fun idx' ξ' c' heq => ?_), (fun _ _ _ _ _ _ h => (by cases h)),
                            (fun _ _ _ _ _ _ _ h => (by cases h)), (fun dK hdK => ?_)⟩
                          · injection heq with hi hξ hc; subst hi hξ hc
                            exact ⟨hidx, rfl, hceq', (fun h => (by cases h))⟩
                          · injection hdK with heq; subst heq
                            exact ⟨(fun _ h => (by cases h)),
                              (fun hno => (by have := hlive_imp hno; rw [hr0] at this; cases this))⟩
                      | some d₀' =>
                          obtain ⟨hva₀', hm₀', hhom₀', href₀'⟩ := hr_props.2.1 d₀' hr0
                          have hd₀'_sub : ∀ l ∈ d₀', l ∈ d₀ ∧ l.var ≠ v₀ := ih_sub d₀' hr0
                          have hin := (irmExist_inst_all_match Φ.wf_prefix hv₀_mem hlev hnuv hva₀ hm₀ hhom₀
                            hd₀'_sub hdPrev_def hdPrev_ne (b := b)).2
                          cases hd₀'_e : d₀'.isEmpty
                          · have hd₀'_ne : d₀'.isEmpty = false := hd₀'_e
                            obtain ⟨l₀', hl₀'⟩ := List.exists_mem_of_ne_nil d₀' (fun h => by simp [h] at hd₀'_ne)
                            have hfilt_eq : (irmInstClause Φ.qprefix ξ d₀').filter
                                (irmLitMatchesAssign Φ.qprefix (t + 1) a') = irmInstClause Φ.qprefix ξ d₀' := by
                              rw [List.filter_eq_self]
                              intro l hl; rcases List.mem_map.mp hl with ⟨l₁, hl₁, rfl⟩; exact (hin l₁ hl₁).1
                            have hne_i : (irmInstClause Φ.qprefix ξ d₀').isEmpty = false := by
                              rw [List.isEmpty_eq_false_iff_exists_mem]
                              exact ⟨irmInstLit Φ.qprefix ξ l₀', List.mem_map.mpr ⟨l₀', hl₀', rfl⟩⟩
                            simp only [hd₀'_ne, Bool.false_eq_true, ↓reduceIte, hfilt_eq, hne_i]
                            refine ⟨(fun dK hdK => ?_), (fun _ _ h => (by cases h)),
                              (fun idx' ξ' c' heq => ?_), (fun _ _ _ _ _ _ h => (by cases h)),
                              (fun _ _ _ _ _ _ _ h => (by cases h)), (fun dK hdK => ?_)⟩
                            · injection hdK with heq; subst heq; dsimp only [IRMStep.clause]
                              have href_inst := irmClauseRefines_inst Φ.wf_prefix (ξ := ξ)
                                (fun l hl => let h := hva₀' l hl; ⟨h.1, Nat.zero_le _, h.2.2.1, h.2.2.2⟩)
                                (fun lc hlc => let h := irmClauseWF_props hprev_props.1 lc hlc
                                  ⟨h.1, Nat.zero_le _, h.2, irmCanonAnnot_of_canon Φ.wf_prefix h.2⟩) href₀'
                              refine ⟨irmVarsAbove_instClause Φ.wf_prefix hva₀',
                                fun l hl => by rcases List.mem_map.mp hl with ⟨l₁, hl₁, rfl⟩; exact (hin l₁ hl₁).1,
                                irmUnivHomog_instClause Φ.wf_prefix hva₀' hhom₀', fun l hl => ?_⟩
                              obtain ⟨lc, hlc, hv, hs, ha⟩ := href_inst l hl
                              exact ⟨lc, hce.2 _ hlc, hv, hs, ha⟩
                            · injection heq with hi hξ hc; subst hi hξ hc
                              refine ⟨hidx, trivial, hceq', (fun _ => ⟨d₀', hr0, ?_⟩)⟩
                              simp only [hd₀'_ne, Bool.false_eq_true, ↓reduceIte, hfilt_eq, hne_i]
                            · injection hdK with heq; subst heq
                              refine ⟨fun dK' hdK' l hl => ?_, fun _ => rfl⟩
                              injection hdK' with heq2; subst heq2
                              rcases List.mem_map.mp hl with ⟨l₁, hl₁, rfl⟩
                              exact ⟨(hin l₁ hl₁).2.1, by simpa [irmInstLit] using (hin l₁ hl₁).2.2⟩
                          · have hd₀'_nil : d₀' = [] := List.isEmpty_iff.mp hd₀'_e
                            simp only [hd₀'_e, ↓reduceIte]
                            refine ⟨(fun dK hdK => ?_), (fun _ _ h => (by cases h)),
                              (fun idx' ξ' c' heq => ?_), (fun _ _ _ _ _ _ h => (by cases h)),
                              (fun _ _ _ _ _ _ _ h => (by cases h)), (fun dK hdK => ?_)⟩
                            · injection hdK with heq; subst heq
                              exact ⟨(fun _ h => (by cases h)), (fun _ h => (by cases h)),
                                (fun _ _ _ => Or.inr (fun _ h => (by cases h))), (fun _ h => (by cases h))⟩
                            · injection heq with hi hξ hc; subst hi hξ hc
                              refine ⟨hidx, trivial, hceq', (fun _ => ⟨[], by rw [hr0, hd₀'_nil], ?_⟩)⟩
                              simp
                            · injection hdK with heq; subst heq
                              exact ⟨(fun _ hdK' _ hl => by injection hdK' with heq2; subst heq2; cases hl),
                                (fun _ => rfl)⟩
                    · have hd₀_nil : d₀ = [] := List.isEmpty_iff.mp hd₀_e
                      simp only [hd₀_e, ↓reduceIte, Option.some.injEq] at hp_dPrev
                      subst hp_dPrev
                      have hlive_r : (rs_xs[idx]'hidx_r).core.isSome = true := by
                        apply ih_live; intro ⟨l, hl, _⟩; rw [hd₀_nil] at hl; cases hl
                      obtain ⟨d₀', hd₀'⟩ := Option.isSome_iff_exists.mp hlive_r
                      have hd₀'_nil : d₀' = [] := by
                        cases d₀' with
                        | nil => rfl
                        | cons l _ =>
                            exfalso; have h := (ih_sub _ hd₀' l List.mem_cons_self).1
                            rw [hd₀_nil] at h; cases h
                      rw [hd₀', hd₀'_nil]; simp only [List.isEmpty_nil, ↓reduceIte]
                      refine ⟨(fun dK hdK => ?_), (fun _ _ h => (by cases h)),
                        (fun idx' ξ' c' heq => ?_), (fun _ _ _ _ _ _ h => (by cases h)),
                        (fun _ _ _ _ _ _ _ h => (by cases h)), (fun dK hdK => ?_)⟩
                      · injection hdK with heq; subst heq
                        exact ⟨(fun _ h => (by cases h)), (fun _ h => (by cases h)),
                          (fun _ _ _ => Or.inr (fun _ h => (by cases h))), (fun _ h => (by cases h))⟩
                      · injection heq with hi hξ hc; subst hi hξ hc
                        exact ⟨hidx, trivial, hceq', (fun _ => ⟨[], by rw [hd₀', hd₀'_nil], by simp⟩)⟩
                      · injection hdK with heq; subst heq
                        exact ⟨(fun _ hdK' _ hl => by injection hdK' with heq2; subst heq2; cases hl),
                          (fun _ => rfl)⟩
            | merge idx v sgn τ₁ τ₂ c =>
                obtain ⟨hidx, hplock, href_c0_c, hp_core⟩ := hmerge_p idx v sgn τ₁ τ₂ c hx
                have href_c0_c' : irmClauseRefines (xs[idx]'hidx).clause c := by
                  rw [hs_lt hidx] at href_c0_c; exact href_c0_c
                have hidx_r : idx < rs_xs.length := hrlen ▸ hidx
                have hg_r : rs_xs[idx]? = some (rs_xs[idx]'hidx_r) := List.getElem?_eq_getElem hidx_r
                have hidx_ps : idx < ps.length := hps_len ▸ hidx
                have hr_props := ih_xs.1.2.2 idx hidx
                rw [hparent_lt hidx] at hp_core
                dsimp only [rn]; rw [hx]; dsimp only [stepRestrictIRMState]
                rw [hg_r]
                cases hp0 : p.core with
                | none =>
                    have hps_none : (ps[idx]'hidx_ps).core = none := hp_core.symm.trans hp0
                    have hrs_none : (rs_xs[idx]'hidx_r).core = none :=
                      restrictIRMRound_none_of_none hps_len idx hidx hidx_ps hidx_r hps_none
                    refine ⟨(fun _ h => (by cases h)), (fun _ _ h => (by cases h)),
                      (fun _ _ _ h => (by cases h)), (fun idx' v' s' t1 t2 c' heq => ?_),
                      (fun _ _ _ _ _ _ _ h => (by cases h)), (fun _ h => (by cases h))⟩
                    injection heq with hi _ _ _ _ hc; subst hi hc
                    exact ⟨hidx, rfl, href_c0_c', hrs_none.symm⟩
                | some dPrev =>
                    have hps_idx : (ps[idx]'hidx_ps).core = some dPrev := hp_core.symm.trans hp0
                    obtain ⟨ih_sub, ih_live⟩ := ih_xs.2 idx hidx hidx_ps hidx_r dPrev hps_idx
                    refine ⟨(fun dK hdK => ?_), (fun _ _ h => (by cases h)),
                      (fun _ _ _ h => (by cases h)), (fun idx' v' s' t1 t2 c' heq => ?_),
                      (fun _ _ _ _ _ _ _ h => (by cases h)), (fun dK hdK => ?_)⟩
                    · obtain ⟨hva, hm, hhom, href⟩ := hr_props.2.1 dK hdK
                      dsimp only [IRMStep.clause]
                      exact ⟨hva, hm, hhom, irmClauseRefines_trans href href_c0_c'⟩
                    · injection heq with hi _ _ _ _ hc; subst hi hc
                      exact ⟨hidx, rfl, href_c0_c', rfl⟩
                    · injection hdK with heq; subst heq
                      exact ⟨ih_sub, ih_live⟩
            | resolve piv τ ξ σ iL iR c =>
                obtain ⟨hiL, hiR, hex_piv, hdom_ok, hpL, hpR, hceq, hunlock, hlockF, hlockT⟩ :=
                  hres_p piv τ ξ σ iL iR c hx
                let τL := irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ ξ)
                let τR := irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ σ)
                have hpL' : ⟨piv, true, τL⟩ ∈ (xs[iL]'hiL).clause := by rw [hs_lt hiL] at hpL; exact hpL
                have hpR' : ⟨piv, false, τR⟩ ∈ (xs[iR]'hiR).clause := by rw [hs_lt hiR] at hpR; exact hpR
                have hceq' : irmClauseEq c
                    (irmInstClauseLD Φ.qprefix σ ((xs[iL]'hiL).clause.filter (· != ⟨piv, true, τL⟩)) ++
                     irmInstClauseLD Φ.qprefix ξ ((xs[iR]'hiR).clause.filter (· != ⟨piv, false, τR⟩))) = true := by
                  rw [hs_lt hiL, hs_lt hiR] at hceq; exact hceq
                have hce := irmClauseEq_mem hceq'
                obtain ⟨hξ_can, hσ_can⟩ := irmResolveDomainsOK_cans hdom_ok
                have hiL_r : iL < rs_xs.length := hrlen ▸ hiL
                have hiR_r : iR < rs_xs.length := hrlen ▸ hiR
                have hiL_ps : iL < ps.length := hps_len ▸ hiL
                have hiR_ps : iR < ps.length := hps_len ▸ hiR
                have hgL_r : rs_xs[iL]? = some (rs_xs[iL]'hiL_r) := List.getElem?_eq_getElem hiL_r
                have hgR_r : rs_xs[iR]? = some (rs_xs[iR]'hiR_r) := List.getElem?_eq_getElem hiR_r
                have hprevL := hinv_xs.2.2 iL hiL
                have hprevR := hinv_xs.2.2 iR hiR
                have hrL_props := ih_xs.1.2.2 iL hiL
                have hrR_props := ih_xs.1.2.2 iR hiR
                dsimp only [rn]; rw [hx]; dsimp only [stepRestrictIRMState]
                cases hp0 : p.core with
                | none =>
                    refine ⟨(fun _ h => (by cases h)), (fun _ _ h => (by cases h)),
                      (fun _ _ _ h => (by cases h)), (fun _ _ _ _ _ _ h => (by cases h)),
                      (fun piv' τ' ξ' σ' iL' iR' c' heq => ?_), (fun _ h => (by cases h))⟩
                    injection heq with h1 h2 h3 h4 h5 h6 hc; subst h1 h2 h3 h4 h5 h6 hc
                    exact ⟨hiL, hiR, hex_piv, hdom_ok, hpL', hpR', hceq',
                      (fun _ h => (by cases h)), (fun _ h => (by cases h)), (fun _ h => (by cases h))⟩
                | some dPrev =>
                    cases hpl : p.lock with
                    | some dir =>
                        cases dir
                        · simp only [Bool.false_eq_true, ↓reduceIte, hgL_r, Option.bind]
                          obtain ⟨dL, hdL, href_filtL, hp_def⟩ := hlockF hpl (by rw [hp0]; rfl)
                          rw [hparent_lt hiL] at hdL
                          obtain ⟨hvaL, hmL, hhomL, _⟩ := hprevL.2.1 dL hdL
                          obtain ⟨ihL_sub, ihL_live⟩ := ih_xs.2 iL hiL hiL_ps hiL_r dL hdL
                          have hp_dPrev : irmApplyLockClause Φ.qprefix t a σ dL = some dPrev :=
                            hp_def.symm.trans hp0
                          have hc_mapL : ∀ lc ∈ (xs[iL]'hiL).clause.filter (· != ⟨piv, true, τL⟩),
                              irmInstLitLD Φ.qprefix σ lc ∈ c := fun lc hlc =>
                            hce.2 _ (List.mem_append_left _ (List.mem_map.mpr ⟨lc, hlc, rfl⟩))
                          have hlck := irmExist_resolve_locked hv₀_mem hlev hnuv hσ_can hprevL.1 hc_mapL
                            hvaL hmL hhomL (by rw [hs_lt hiL] at href_filtL; exact href_filtL) hp_dPrev
                            ihL_sub (fun d_new hd => hrL_props.2.1 d_new hd) ihL_live (b := b)
                          have hcore_eq :
                              (match (rs_xs[iL]'hiL_r).core with
                               | none => (⟨none, none⟩ : IRMStepState)
                               | some d => ⟨irmApplyLockClause Φ.qprefix (t + 1) a' σ d, some false⟩).core =
                              ((rs_xs[iL]'hiL_r).core.bind fun d_new =>
                                irmApplyLockClause Φ.qprefix (t + 1) a' σ d_new) := by
                            cases (rs_xs[iL]'hiL_r).core <;> rfl
                          have hlock_none_imp :
                              (match (rs_xs[iL]'hiL_r).core with
                               | none => (⟨none, none⟩ : IRMStepState)
                               | some d => ⟨irmApplyLockClause Φ.qprefix (t + 1) a' σ d, some false⟩).lock = none →
                              (match (rs_xs[iL]'hiL_r).core with
                               | none => (⟨none, none⟩ : IRMStepState)
                               | some d => ⟨irmApplyLockClause Φ.qprefix (t + 1) a' σ d, some false⟩).core.isSome =
                                  true → False := by
                            cases (rs_xs[iL]'hiL_r).core with
                            | none => intro _ h2; cases h2
                            | some _ => intro h1 _; cases h1
                          have hlock_true_imp :
                              (match (rs_xs[iL]'hiL_r).core with
                               | none => (⟨none, none⟩ : IRMStepState)
                               | some d => ⟨irmApplyLockClause Φ.qprefix (t + 1) a' σ d, some false⟩).lock =
                                  some true → False := by
                            cases (rs_xs[iL]'hiL_r).core <;> intro h <;> cases h
                          refine ⟨(fun dK hdK => ?_), (fun _ _ h => (by cases h)),
                            (fun _ _ _ h => (by cases h)), (fun _ _ _ _ _ _ h => (by cases h)),
                            (fun piv' τ' ξ' σ' iL' iR' c' heq => ?_), (fun dK hdK => ?_)⟩
                          · obtain ⟨h1, h2, h3, h4, _⟩ := hlck.1 dK (hcore_eq ▸ hdK)
                            dsimp only [IRMStep.clause]; exact ⟨h1, h2, h3, h4⟩
                          · injection heq with h1 h2 h3 h4 h5 h6 hc; subst h1 h2 h3 h4 h5 h6 hc
                            refine ⟨hiL, hiR, hex_piv, hdom_ok, hpL', hpR', hceq',
                              (fun h hl => False.elim (hlock_none_imp h hl)),
                              (fun _ hlive => by
                                obtain ⟨d_new, hd_new, href_new, hres_new⟩ := hlck.2.1 (hcore_eq ▸ hlive)
                                exact ⟨d_new, hd_new, href_new, hcore_eq.trans hres_new⟩),
                              (fun h _ => False.elim (hlock_true_imp h))⟩
                          · injection hdK with heq; subst heq
                            exact ⟨fun dK' hdK' => (hlck.1 dK' (hcore_eq ▸ hdK')).2.2.2.2,
                              fun hno => hcore_eq ▸ hlck.2.2 hno⟩
                        · simp only [↓reduceIte, hgR_r, Option.bind]
                          obtain ⟨dR, hdR, href_filtR, hp_def⟩ := hlockT hpl (by rw [hp0]; rfl)
                          rw [hparent_lt hiR] at hdR
                          obtain ⟨hvaR, hmR, hhomR, _⟩ := hprevR.2.1 dR hdR
                          obtain ⟨ihR_sub, ihR_live⟩ := ih_xs.2 iR hiR hiR_ps hiR_r dR hdR
                          have hp_dPrev : irmApplyLockClause Φ.qprefix t a ξ dR = some dPrev :=
                            hp_def.symm.trans hp0
                          have hc_mapR : ∀ lc ∈ (xs[iR]'hiR).clause.filter (· != ⟨piv, false, τR⟩),
                              irmInstLitLD Φ.qprefix ξ lc ∈ c := fun lc hlc =>
                            hce.2 _ (List.mem_append_right _ (List.mem_map.mpr ⟨lc, hlc, rfl⟩))
                          have hlck := irmExist_resolve_locked hv₀_mem hlev hnuv hξ_can hprevR.1 hc_mapR
                            hvaR hmR hhomR (by rw [hs_lt hiR] at href_filtR; exact href_filtR) hp_dPrev
                            ihR_sub (fun d_new hd => hrR_props.2.1 d_new hd) ihR_live (b := b)
                          have hcore_eq :
                              (match (rs_xs[iR]'hiR_r).core with
                               | none => (⟨none, none⟩ : IRMStepState)
                               | some d => ⟨irmApplyLockClause Φ.qprefix (t + 1) a' ξ d, some true⟩).core =
                              ((rs_xs[iR]'hiR_r).core.bind fun d_new =>
                                irmApplyLockClause Φ.qprefix (t + 1) a' ξ d_new) := by
                            cases (rs_xs[iR]'hiR_r).core <;> rfl
                          have hlock_none_imp :
                              (match (rs_xs[iR]'hiR_r).core with
                               | none => (⟨none, none⟩ : IRMStepState)
                               | some d => ⟨irmApplyLockClause Φ.qprefix (t + 1) a' ξ d, some true⟩).lock = none →
                              (match (rs_xs[iR]'hiR_r).core with
                               | none => (⟨none, none⟩ : IRMStepState)
                               | some d => ⟨irmApplyLockClause Φ.qprefix (t + 1) a' ξ d, some true⟩).core.isSome =
                                  true → False := by
                            cases (rs_xs[iR]'hiR_r).core with
                            | none => intro _ h2; cases h2
                            | some _ => intro h1 _; cases h1
                          have hlock_false_imp :
                              (match (rs_xs[iR]'hiR_r).core with
                               | none => (⟨none, none⟩ : IRMStepState)
                               | some d => ⟨irmApplyLockClause Φ.qprefix (t + 1) a' ξ d, some true⟩).lock =
                                  some false → False := by
                            cases (rs_xs[iR]'hiR_r).core <;> intro h <;> cases h
                          refine ⟨(fun dK hdK => ?_), (fun _ _ h => (by cases h)),
                            (fun _ _ _ h => (by cases h)), (fun _ _ _ _ _ _ h => (by cases h)),
                            (fun piv' τ' ξ' σ' iL' iR' c' heq => ?_), (fun dK hdK => ?_)⟩
                          · obtain ⟨h1, h2, h3, h4, _⟩ := hlck.1 dK (hcore_eq ▸ hdK)
                            dsimp only [IRMStep.clause]; exact ⟨h1, h2, h3, h4⟩
                          · injection heq with h1 h2 h3 h4 h5 h6 hc; subst h1 h2 h3 h4 h5 h6 hc
                            refine ⟨hiL, hiR, hex_piv, hdom_ok, hpL', hpR', hceq',
                              (fun h hl => False.elim (hlock_none_imp h hl)),
                              (fun h _ => False.elim (hlock_false_imp h)),
                              (fun _ hlive => by
                                obtain ⟨d_new, hd_new, href_new, hres_new⟩ := hlck.2.1 (hcore_eq ▸ hlive)
                                exact ⟨d_new, hd_new, href_new, hcore_eq.trans hres_new⟩)⟩
                          · injection hdK with heq; subst heq
                            exact ⟨fun dK' hdK' => (hlck.1 dK' (hcore_eq ▸ hdK')).2.2.2.2,
                              fun hno => hcore_eq ▸ hlck.2.2 hno⟩
                    | none =>
                        obtain ⟨hva_u, dL, dR, hdL, hdR, hpivL, hpivR, hp_def⟩ :=
                          hunlock hpl (by rw [hp0]; rfl)
                        rw [hparent_lt hiL] at hdL
                        rw [hparent_lt hiR] at hdR
                        obtain ⟨hvaL, hmL, hhomL, hrefL⟩ := hprevL.2.1 dL hdL
                        obtain ⟨hvaR, hmR, hhomR, hrefR⟩ := hprevR.2.1 dR hdR
                        obtain ⟨ihL_sub, ihL_live⟩ := ih_xs.2 iL hiL hiL_ps hiL_r dL hdL
                        obtain ⟨ihR_sub, ihR_live⟩ := ih_xs.2 iR hiR hiR_ps hiR_r dR hdR
                        have hdPrev_eq : dPrev = _ := Option.some.inj (hp0.symm.trans hp_def)
                        have hres_s := irmExist_resolve_step hv₀_mem hlev hnuv hex_piv hdom_ok
                          hprevL.1 hprevR.1 hceq' hvaL hmL hhomL hrefL hvaR hmR hhomR hrefR
                          hva_u hpivL hpivR hdPrev_eq ihL_sub (fun d_new hd => hrL_props.2.1 d_new hd)
                          ihL_live ihR_sub (fun d_new hd => hrR_props.2.1 d_new hd) ihR_live
                        have hrn_out :
                            (stepRestrictIRMState Φ.qprefix (t + 1) a' v₀ b rs_xs (.resolve piv τ ξ σ iL iR c)
                              ⟨some dPrev, none⟩).core =
                              (irmExistResolveOut Φ.qprefix (t + 1) v₀ piv a' b τ ξ σ
                                (rs_xs[iL]'hiL_r).core (rs_xs[iR]'hiR_r).core).1 ∧
                            (stepRestrictIRMState Φ.qprefix (t + 1) a' v₀ b rs_xs (.resolve piv τ ξ σ iL iR c)
                              ⟨some dPrev, none⟩).lock =
                              (irmExistResolveOut Φ.qprefix (t + 1) v₀ piv a' b τ ξ σ
                                (rs_xs[iL]'hiL_r).core (rs_xs[iR]'hiR_r).core).2 := by
                          dsimp only [stepRestrictIRMState, irmExistResolveOut]
                          by_cases hpv : piv = v₀
                          · simp only [hpv, ↓reduceIte]
                            cases b
                            · simp only [Bool.false_eq_true, ↓reduceIte, hgL_r, Option.bind]
                              cases (rs_xs[iL]'hiL_r).core <;> exact ⟨rfl, rfl⟩
                            · simp only [↓reduceIte, hgR_r, Option.bind]
                              cases (rs_xs[iR]'hiR_r).core <;> exact ⟨rfl, rfl⟩
                          · simp only [hpv, ↓reduceIte, hgL_r, hgR_r, Option.bind]
                            cases (rs_xs[iL]'hiL_r).core with
                            | none =>
                                cases (rs_xs[iR]'hiR_r).core with
                                | none => exact ⟨rfl, rfl⟩
                                | some dR =>
                                    by_cases hR : (!(dR.any (irmIsPivotMatch piv false
                                        (irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ σ))))) = true
                                    · simp only [hR, ↓reduceIte]; exact ⟨trivial, trivial⟩
                                    · have hRf := Bool.eq_false_iff.mpr hR
                                      simp only [hRf, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, trivial⟩
                            | some dL =>
                                cases (rs_xs[iR]'hiR_r).core with
                                | none =>
                                    by_cases hL : (!(dL.any (irmIsPivotMatch piv true
                                        (irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ ξ))))) = true
                                    · simp only [hL, ↓reduceIte]; exact ⟨trivial, trivial⟩
                                    · have hLf := Bool.eq_false_iff.mpr hL
                                      simp only [hLf, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, trivial⟩
                                | some dR =>
                                    by_cases hL : (!(dL.any (irmIsPivotMatch piv true
                                        (irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ ξ))))) = true
                                    · simp only [hL, ↓reduceIte]; exact ⟨trivial, trivial⟩
                                    · have hLf := Bool.eq_false_iff.mpr hL
                                      simp only [hLf, Bool.false_eq_true, ↓reduceIte]
                                      by_cases hR : (!(dR.any (irmIsPivotMatch piv false
                                          (irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ σ))))) = true
                                      · simp only [hR, ↓reduceIte]; exact ⟨trivial, trivial⟩
                                      · have hRf := Bool.eq_false_iff.mpr hR
                                        simp only [hRf, Bool.false_eq_true, ↓reduceIte]
                                        let dL' := irmInstClauseLD Φ.qprefix
                                          (irmRestrictExt Φ.qprefix (t + 1) a' σ)
                                          (dL.filter (fun l => !irmIsPivotMatch piv true
                                            (irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ ξ)) l))
                                        let dR' := irmInstClauseLD Φ.qprefix
                                          (irmRestrictExt Φ.qprefix (t + 1) a' ξ)
                                          (dR.filter (fun l => !irmIsPivotMatch piv false
                                            (irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ σ)) l))
                                        by_cases he : (dL'.isEmpty && dR'.isEmpty) = true
                                        · have he' : (dL'.isEmpty && dR'.isEmpty) = true := he
                                          dsimp only [dL', dR'] at he'
                                          simp only [he', ↓reduceIte]; exact ⟨trivial, trivial⟩
                                        · have hef : (dL'.isEmpty && dR'.isEmpty) = false :=
                                            Bool.eq_false_iff.mpr he
                                          dsimp only [dL', dR'] at hef
                                          simp only [hef, Bool.false_eq_true, ↓reduceIte]
                                          by_cases hdf : ((dL' ++ dR').filter
                                              (irmLitMatchesAssign Φ.qprefix (t + 1) a')).isEmpty = true
                                          · have hdf' := hdf; dsimp only [dL', dR'] at hdf'
                                            simp only [hdf', ↓reduceIte]; exact ⟨trivial, trivial⟩
                                          · have hdff := Bool.eq_false_iff.mpr hdf
                                            dsimp only [dL', dR'] at hdff
                                            simp only [hdff, Bool.false_eq_true, ↓reduceIte]
                                            exact ⟨trivial, trivial⟩
                        dsimp only [stepRestrictIRMState] at hrn_out
                        rw [hrn_out.1, hrn_out.2]
                        refine ⟨(fun dK hdK => ?_), (fun _ _ h => (by cases h)),
                          (fun _ _ _ h => (by cases h)), (fun _ _ _ _ _ _ h => (by cases h)),
                          (fun piv' τ' ξ' σ' iL' iR' c' heq => ?_), (fun dK hdK => ?_)⟩
                        · obtain ⟨h1, h2, h3, h4, _⟩ := hres_s.1 dK hdK
                          dsimp only [IRMStep.clause]; exact ⟨h1, h2, h3, h4⟩
                        · injection heq with h1 h2 h3 h4 h5 h6 hc; subst h1 h2 h3 h4 h5 h6 hc
                          exact ⟨hiL, hiR, hex_piv, hdom_ok, hpL', hpR', hceq',
                            hres_s.2.1, hres_s.2.2.1, hres_s.2.2.2.1⟩
                        · injection hdK with heq; subst heq
                          exact ⟨fun dK' hdK' => (hres_s.1 dK' hdK').2.2.2.2, hres_s.2.2.2.2⟩
          dsimp only [a']; rw [hr_app]
          refine ⟨irmRoundInv_step_append ih_xs.1 hpar_live hwf_x hstep_ok.1 hstep_ok.2.1
            hstep_ok.2.2.1 hstep_ok.2.2.2.1 hstep_ok.2.2.2.2.1, fun k hk hk1 hk2 dK hdK => ?_⟩
          by_cases hlt : k < xs.length
          · rw [List.getElem_append_left (hps_len ▸ hlt)] at hdK
            have hk_r : k < rs_xs.length := hrlen ▸ hlt
            rw [List.getElem_append_left hk_r]
            exact ih_xs.2 k hlt (hps_len ▸ hlt) hk_r dK hdK
          · have hk_eq : k = xs.length := by
              simp only [List.length_append, List.length_singleton] at hk; omega
            subst hk_eq
            let rsa := rs_xs ++ [rn]
            have hp_eq : psa[xs.length]'hk1 = p := by
              dsimp only [psa]; rw [List.getElem_append_right (Nat.le_of_eq hps_len)]; simp [hps_len]
            have hr_eq : rsa[xs.length]'hk2 = rn := by
              dsimp only [rsa]; rw [List.getElem_append_right (Nat.le_of_eq hrlen)]; simp [hrlen]
            change (psa[xs.length]'hk1).core = some dK at hdK
            rw [hp_eq] at hdK
            change (∀ dK', (rsa[xs.length]'hk2).core = some dK' → ∀ l ∈ dK', l ∈ dK ∧ l.var ≠ v₀) ∧
              ((¬∃ l ∈ dK, l.var = v₀ ∧ l.sign = b) → (rsa[xs.length]'hk2).core.isSome = true)
            rw [hr_eq]
            exact hstep_ok.2.2.2.2.2 dK hdK

/-! ## Section 2: Universal Round Restriction Invariant -/

/-- Universal cell liveness and branching invariant for residual `dK` across `v₀ ∈ {false, true}`. -/
def irmUnivCellProp (v₀ : Nat) (dK : IRMClause) (rF rT : Option IRMClause) : Prop :=
  ((∀ l ∈ dK, irmLookup l.annot v₀ = none) ∧
    ∀ b : Bool, ∃ d', (if b then rT else rF) = some d' ∧ irmClauseRefines d' dK) ∨
  ((∀ l ∈ dK, (irmLookup l.annot v₀).isSome = true) ∧
    ∃ b₀ : Bool, (∀ l ∈ dK, irmLitMatchesUniv v₀ b₀ l = true) ∧
      ∃ d', (if b₀ then rT else rF) = some d' ∧ irmClauseRefines d' dK)

/-- Homogeneity inheritance from universal cell property across round `t → t + 1`. -/
theorem irmUnivCellProp_homog {P : Prefix} (hnd : (prefixVars P).Nodup)
    {t v₀ : Nat} (hv₀_mem : v₀ ∈ prefixVars P) (hlev : levelOf P v₀ = t)
    {dK : IRMClause} {rF rT : Option IRMClause}
    (hhom : irmUnivHomog P t dK) (hcell : irmUnivCellProp v₀ dK rF rT) :
    irmUnivHomog P (t + 1) dK := by
  intro u huv hlt1
  by_cases hlt : levelOf P u < t
  · exact hhom u huv hlt
  · have hleq : levelOf P u = t := by omega
    have hueq : u = v₀ := levelOf_inj_of_nodup hnd (mem_vars_of_isUnivVar huv) hv₀_mem (hleq.trans hlev.symm)
    subst hueq
    rcases hcell with ⟨hn, _⟩ | ⟨hs, _⟩
    · exact Or.inr hn
    · exact Or.inl hs

/-- Empty residual characterization under universal cell property. -/
theorem irmUnivCellProp_empty_iff {v₀ : Nat} {rF rT : Option IRMClause} :
    irmUnivCellProp v₀ [] rF rT ↔ rF = some [] ∨ rT = some [] := by
  constructor
  · rintro (⟨_, h⟩ | ⟨_, b₀, _, d', hd', href⟩)
    · left; obtain ⟨d', hd', href⟩ := h false
      have hd_nil : d' = [] := by
        cases d' with
        | nil => rfl
        | cons l _ => exfalso; obtain ⟨_, hm, _⟩ := href l List.mem_cons_self; cases hm
      simpa [hd_nil] using hd'
    · have hd_nil : d' = [] := by
        cases d' with
        | nil => rfl
        | cons l _ => exfalso; obtain ⟨_, hm, _⟩ := href l List.mem_cons_self; cases hm
      cases b₀ <;> [left; right] <;> simpa [hd_nil] using hd'
  · intro h
    right; refine ⟨(fun _ h0 => (by cases h0)), ?_⟩
    rcases h with hF | hT
    · exact ⟨false, (fun _ h0 => (by cases h0)), [], hF, (fun _ h0 => (by cases h0))⟩
    · exact ⟨true, (fun _ h0 => (by cases h0)), [], hT, (fun _ h0 => (by cases h0))⟩

private theorem irmLitMatchesAssign_step_intro {P : Prefix} (hnd : (prefixVars P).Nodup)
    {t v₀ : Nat} (hv₀_mem : v₀ ∈ prefixVars P) (hlev : levelOf P v₀ = t)
    {a : QAssign} {b : Bool} {l : IRMLit} (hcan : l.annot = irmCanonAnnot P l.var l.annot)
    (ht : irmLitMatchesAssign P t a l = true)
    (hu : irmLookup l.annot v₀ = none ∨ irmLitMatchesUniv v₀ b l = true) :
    irmLitMatchesAssign P (t + 1) (updateAssign a v₀ b) l = true := by
  rw [irmLitMatchesAssign_step hnd hv₀_mem hlev hcan, ht, Bool.true_and]
  rcases hu with hn | hm
  · simp [irmLitMatchesUniv, hn]
  · exact hm

private theorem irmInstLit_match_univ {P : Prefix} (hnd : (prefixVars P).Nodup)
    {t v₀ : Nat} (hv₀_mem : v₀ ∈ prefixVars P) (hlev : levelOf P v₀ = t)
    {a : QAssign} {b : Bool} {ξ : List (Nat × Bool)} {l' l : IRMLit}
    (hcan' : l'.annot = irmCanonAnnot P l'.var l'.annot) (hcan : l.annot = irmCanonAnnot P l.var l.annot)
    (hm' : irmLitMatchesAssign P (t + 1) (updateAssign a v₀ b) l' = true)
    (href : irmAnnotRefines l'.annot l.annot = true) (hv : l'.var = l.var)
    (hm_inst : irmLitMatchesAssign P t a (irmInstLit P ξ l) = true)
    (hξ_v₀ : irmLookup l'.annot v₀ = none → irLookup ξ v₀ = none ∨ irLookup ξ v₀ = some b) :
    irmLitMatchesAssign P (t + 1) (updateAssign a v₀ b) (irmInstLit P ξ l') = true := by
  have hm_eq := (irmLitMatchesAssign_step hnd hv₀_mem hlev hcan' (a := a) (b := b)).symm ▸ hm'
  rw [Bool.and_eq_true] at hm_eq
  have ht' : irmLitMatchesAssign P t a l' = true := hm_eq.1
  have hu' : irmLitMatchesUniv v₀ b l' = true := hm_eq.2
  have ht_inst : irmLitMatchesAssign P t a (irmInstLit P ξ l') = true :=
    irmInstLit_match_of_refines hnd hcan' hcan ht' href hv hm_inst
  have hcan_i : (irmInstLit P ξ l').annot = irmCanonAnnot P l'.var _ :=
    (irmCanonAnnot_idem' hnd l'.var _).symm
  apply irmLitMatchesAssign_step_intro hnd hv₀_mem hlev hcan_i ht_inst
  cases hl' : irmLookup l'.annot v₀ with
  | some p' =>
      right
      cases hlt : isUnivVar P v₀ && decide (levelOf P v₀ < levelOf P l'.var)
      · exfalso
        have hlt_u := irmCanonAnnot_of_canon hnd hcan' v₀ p' (mem_of_irmLookup_eq_some hl')
        have hc : (isUnivVar P v₀ && decide (levelOf P v₀ < levelOf P l'.var)) = true :=
          Bool.and_eq_true_iff.mpr ⟨hlt_u.1, decide_eq_true hlt_u.2⟩
        rw [hc] at hlt; cases hlt
      · dsimp only [irmLitMatchesUniv, irmInstLit, irmInstAnnot]
        rw [irmLookup_irmCanonAnnot' hnd]
        simp only [hlt, ↓reduceIte, irmLookup_append', hl']
        simpa [irmLitMatchesUniv, hl'] using hu'
  | none =>
      cases hcond : isUnivVar P v₀ && decide (levelOf P v₀ < levelOf P l'.var)
      · left; dsimp only [irmInstLit, irmInstAnnot]
        rw [irmLookup_irmCanonAnnot' hnd]; simp [hcond]
      · dsimp only [irmLitMatchesUniv, irmInstLit, irmInstAnnot]
        rw [irmLookup_irmCanonAnnot' hnd]
        simp only [hcond, ↓reduceIte, irmLookup_append', hl']
        rcases hξ_v₀ hl' with hξn | hξb
        · left; simp [irmLookup_irmBoolAnnot_eq_none hξn]
        · right; rw [(irmLookup_irmBoolAnnot_iff ξ v₀ b).mpr hξb]
          cases b <;> rfl

private theorem irmInstLitLD_match_univ {P : Prefix} (hnd : (prefixVars P).Nodup)
    {t v₀ : Nat} (hv₀_mem : v₀ ∈ prefixVars P) (hlev : levelOf P v₀ = t)
    {a : QAssign} {b : Bool} {ext : List (Nat × LDPol)} {l' l : IRMLit}
    (hcan' : l'.annot = irmCanonAnnot P l'.var l'.annot) (hcan : l.annot = irmCanonAnnot P l.var l.annot)
    (hm' : irmLitMatchesAssign P (t + 1) (updateAssign a v₀ b) l' = true)
    (href : irmAnnotRefines l'.annot l.annot = true) (hv : l'.var = l.var)
    (hm_inst : irmLitMatchesAssign P t a (irmInstLitLD P (irmRestrictExt P t a ext) l) = true)
    (hext_v₀ : irmLookup l'.annot v₀ = none → ∀ p, irmLookup ext v₀ = some p → irmMatchPol p b = true) :
    irmLitMatchesAssign P (t + 1) (updateAssign a v₀ b)
      (irmInstLitLD P (irmRestrictExt P (t + 1) (updateAssign a v₀ b) ext) l') = true := by
  let a' := updateAssign a v₀ b
  have hcan_i : (irmInstLitLD P (irmRestrictExt P (t + 1) a' ext) l').annot =
      irmCanonAnnot P l'.var _ := (irmCanonAnnot_idem' hnd l'.var _).symm
  rw [irmLitMatchesAssign, List.all_eq_true]
  intro ⟨u, p⟩ hp
  by_cases hlt1 : levelOf P u < t + 1
  · simp only [decide_eq_true hlt1, ↓reduceIte]
    have hlt_u := irmCanonAnnot_of_canon hnd hcan_i u p hp
    have hlkp := (irmLookup_eq_some_of_canon hnd hcan_i hp).1
    dsimp only [irmInstLitLD] at hlkp
    rw [irmLookup_irmInstAnnotLD_eq hnd] at hlkp
    have hcond : (isUnivVar P u && decide (levelOf P u < levelOf P l'.var)) = true :=
      Bool.and_eq_true_iff.mpr ⟨hlt_u.1, decide_eq_true hlt_u.2⟩
    simp only [hcond, ↓reduceIte] at hlkp
    cases hl' : irmLookup l'.annot u with
    | some p' =>
        rw [hl'] at hlkp; dsimp only at hlkp; injection hlkp with heq; subst heq
        have hml := List.all_eq_true.mp (by dsimp only [irmLitMatchesAssign] at hm'; exact hm')
          (u, p') (mem_of_irmLookup_eq_some hl')
        simpa [hlt1] using hml
    | none =>
        rw [hl'] at hlkp; dsimp only at hlkp
        have hnone_l : irmLookup l.annot u = none := by
          cases h : irmLookup l.annot u with
          | none => rfl
          | some _ =>
              have hs := (irmAnnotRefines_dom_iff hnd href hcan' hcan u).mpr (by rw [h]; rfl)
              rw [hl'] at hs; cases hs
        rw [irmLookup_irmRestrictExt] at hlkp
        cases hext_u : irmLookup ext u with
        | none => rw [hext_u] at hlkp; cases hlkp
        | some q =>
            rw [hext_u, Option.map_some] at hlkp
            simp only [hlt1, ↓reduceIte] at hlkp
            by_cases hlt : levelOf P u < t
            · have hne : u ≠ v₀ := fun h => by rw [h, hlev] at hlt; exact Nat.lt_irrefl _ hlt
              have ha'u : a' u = a u := by simp [a', hne]
              cases q with
              | star =>
                  injection hlkp with heq; subst heq
                  rw [ha'u]
                  have ha'u' : updateAssign a v₀ b u = a u := ha'u
                  rw [ha'u']
                  cases ha : a u <;> simp [irmMatchPol]
              | pos =>
                  injection hlkp with heq; subst heq
                  have hlkp_l : irmLookup (irmInstAnnotLD P l.var l.annot
                      (irmRestrictExt P t a ext)) u = some .pos := by
                    rw [irmLookup_irmInstAnnotLD_eq hnd]
                    simp only [hv ▸ hcond, ↓reduceIte, hnone_l, irmLookup_irmRestrictExt, hext_u, hlt]
                    rfl
                  have hm := List.all_eq_true.mp
                    (by dsimp only [irmLitMatchesAssign] at hm_inst; exact hm_inst)
                    (u, .pos) (mem_of_irmLookup_eq_some hlkp_l)
                  have ha'u' : updateAssign a v₀ b u = a u := ha'u
                  simpa [hlt, ha'u'] using hm
              | neg =>
                  injection hlkp with heq; subst heq
                  have hlkp_l : irmLookup (irmInstAnnotLD P l.var l.annot
                      (irmRestrictExt P t a ext)) u = some .neg := by
                    rw [irmLookup_irmInstAnnotLD_eq hnd]
                    simp only [hv ▸ hcond, ↓reduceIte, hnone_l, irmLookup_irmRestrictExt, hext_u, hlt]
                    rfl
                  have hm := List.all_eq_true.mp
                    (by dsimp only [irmLitMatchesAssign] at hm_inst; exact hm_inst)
                    (u, .neg) (mem_of_irmLookup_eq_some hlkp_l)
                  have ha'u' : updateAssign a v₀ b u = a u := ha'u
                  simpa [hlt, ha'u'] using hm
            · have hleq : levelOf P u = t := by omega
              have hueq : u = v₀ :=
                levelOf_inj_of_nodup hnd (mem_vars_of_isUnivVar hlt_u.1) hv₀_mem (hleq.trans hlev.symm)
              rw [hueq] at hl' hlkp hext_u ⊢
              have ha'v : a' v₀ = b := by simp [a']
              cases q with
              | star =>
                  injection hlkp with heq; subst heq
                  rw [ha'v]; cases b <;> simp [irmMatchPol]
              | pos =>
                  injection hlkp with heq; subst heq
                  simpa [ha'v] using hext_v₀ hl' .pos hext_u
              | neg =>
                  injection hlkp with heq; subst heq
                  simpa [ha'v] using hext_v₀ hl' .neg hext_u
  · simp [hlt1]

/-- Universal round restriction lemma for `.axiomClause` steps. -/
theorem irmUniv_axiom {Φ : PCNF} {t v₀ : Nat}
    (hv₀_mem : v₀ ∈ prefixVars Φ.qprefix) (hlev : levelOf Φ.qprefix v₀ = t)
    (huv : isUnivVar Φ.qprefix v₀ = true) {a : QAssign} {raw : QClause} {c : IRMClause}
    {p : IRMStepState} (hraw : raw ∈ Φ.matrix)
    (hex_uf : ∃ ξ, univLitsFalsifying Φ.qprefix raw = some ξ ∧
      irmClauseEq c (irmAxiomClause Φ.qprefix raw ξ) = true)
    (hp_core : ∀ dK, p.core = some dK →
      irmVarsAbove Φ.qprefix t dK ∧ (∀ l ∈ dK, irmLitMatchesAssign Φ.qprefix t a l = true) ∧
      irmUnivHomog Φ.qprefix t dK ∧ irmClauseRefines dK c)
    (hp_imp : p.core.isSome = true →
      (∀ ql ∈ raw, levelOf Φ.qprefix ql.var < t → ql.eval a = false) ∧
      ∃ dK, p.core = some dK ∧ irmSameLitSetAbove Φ.qprefix t dK c) :
    (∀ b : Bool,
      let a' := updateAssign a v₀ b
      let rn := stepRestrictIRMState Φ.qprefix (t + 1) a' v₀ b [] (.axiomClause raw c) p
      (∀ dK, rn.core = some dK →
        irmVarsAbove Φ.qprefix (t + 1) dK ∧
        (∀ l ∈ dK, irmLitMatchesAssign Φ.qprefix (t + 1) a' l = true) ∧
        irmUnivHomog Φ.qprefix (t + 1) dK ∧ irmClauseRefines dK c) ∧
      rn.lock = none ∧
      (rn.core.isSome = true →
        (∀ ql ∈ raw, levelOf Φ.qprefix ql.var < t + 1 → ql.eval a' = false) ∧
        ∃ dK, rn.core = some dK ∧ irmSameLitSetAbove Φ.qprefix (t + 1) dK c)) ∧
    (∀ dK, p.core = some dK →
      irmUnivCellProp v₀ dK
        (stepRestrictIRMState Φ.qprefix (t + 1) (updateAssign a v₀ false) v₀ false []
          (.axiomClause raw c) p).core
        (stepRestrictIRMState Φ.qprefix (t + 1) (updateAssign a v₀ true) v₀ true []
          (.axiomClause raw c) p).core ∧
      ∀ b : Bool, ∀ dK',
        (stepRestrictIRMState Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b []
          (.axiomClause raw c) p).core = some dK' →
        irmClauseRefines dK' dK) := by
  obtain ⟨ξ, huf, hceq⟩ := hex_uf
  have hce := irmClauseEq_mem hceq
  cases hp0 : p.core with
  | none =>
      refine ⟨fun b => ⟨fun _ h => by simp [stepRestrictIRMState, hp0] at h,
        by simp [stepRestrictIRMState, hp0],
        fun h => by simp [stepRestrictIRMState, hp0] at h⟩, fun _ h => by cases h⟩
  | some dPrev =>
      obtain ⟨hvaP, hmP, hhomP, hrefP⟩ := hp_core dPrev hp0
      obtain ⟨hltsP, dPrev', hdP', hsameP⟩ := hp_imp (by rw [hp0]; rfl)
      have hdeq : dPrev = dPrev' := Option.some.inj (hp0.symm.trans hdP')
      rw [← hdeq] at hsameP
      have hvaP1 : irmVarsAbove Φ.qprefix (t + 1) dPrev := fun l hl => by
        obtain ⟨hex, hge, hcan, hsub⟩ := hvaP l hl
        have hne : l.var ≠ v₀ := fun h => by
          rw [h] at hex
          cases hq : quantOf Φ.qprefix v₀ with
          | none => simp [isExistVar, hq] at hex
          | some q =>
              cases q with
              | exist => have := huv; simp [isUnivVar, hq] at this
              | univ => simp [isExistVar, hq] at hex
        have hne_t : levelOf Φ.qprefix l.var ≠ t := fun h =>
          hne (levelOf_inj_of_nodup Φ.wf_prefix (mem_vars_of_isExistVar hex) hv₀_mem (h.trans hlev.symm))
        exact ⟨hex, by omega, hcan, hsub⟩
      have hsame1 : irmSameLitSetAbove Φ.qprefix (t + 1) dPrev c :=
        ⟨hsameP.1, fun lc hlc hge => hsameP.2 lc hlc (Nat.le_trans (Nat.le_succ t) hge)⟩
      have hdom_v₀ : ∀ l ∈ dPrev, isUnivVar Φ.qprefix v₀ = true ∧ levelOf Φ.qprefix v₀ < levelOf Φ.qprefix l.var :=
        fun l hl => ⟨huv, hlev.symm ▸ (hvaP1 l hl).2.1⟩
      have hax_v₀ : ∀ (l : IRMLit), l ∈ dPrev →
          irmLookup l.annot v₀ = (irLookup ξ v₀).map ldPolOfBool := by
        intro l hl
        obtain ⟨lc, hlc, hv, _, ha⟩ := hrefP l hl
        obtain ⟨raw_l, hraw_l, hl_eq⟩ := List.mem_map.mp (hce.1 lc hlc)
        have hcan_lc : lc.annot = irmCanonAnnot Φ.qprefix lc.var (irmBoolAnnot ξ) := by
          rw [← hl_eq]
        have hlt_lc : levelOf Φ.qprefix v₀ < levelOf Φ.qprefix lc.var := hv ▸ (hdom_v₀ l hl).2
        have hlkp_lc : irmLookup lc.annot v₀ = (irLookup ξ v₀).map ldPolOfBool := by
          rw [hcan_lc, irmLookup_irmCanonAnnot' Φ.wf_prefix]
          simp only [huv, decide_eq_true hlt_lc, Bool.and_self, ↓reduceIte]
          cases hir : irLookup ξ v₀ with
          | none => simp [irmLookup_irmBoolAnnot_eq_none hir]
          | some b => simp [(irmLookup_irmBoolAnnot_iff ξ v₀ b).mpr hir]
        cases hir : irLookup ξ v₀ with
        | none =>
            simp only [hir, Option.map_none] at hlkp_lc ⊢
            cases hl_v : irmLookup l.annot v₀ with
            | none => rfl
            | some _ =>
                have hcan_c : irmCanonAnnot Φ.qprefix lc.var (irmBoolAnnot ξ) =
                    irmCanonAnnot Φ.qprefix lc.var (irmCanonAnnot Φ.qprefix lc.var (irmBoolAnnot ξ)) :=
                  (irmCanonAnnot_idem' Φ.wf_prefix lc.var _).symm
                have hs := (irmAnnotRefines_dom_iff Φ.wf_prefix ha (hvaP l hl).2.2.1
                  (hcan_lc ▸ hcan_c) v₀).mp (by rw [hl_v]; rfl)
                rw [hlkp_lc] at hs; cases hs
        | some b =>
            simp only [hir, Option.map_some] at hlkp_lc ⊢
            have ha' := ha
            dsimp only [irmAnnotRefines] at ha'
            have hd_b := (irmAnnotRefines_dom_iff Φ.wf_prefix ha (hvaP l hl).2.2.1
              (hcan_lc ▸ (irmCanonAnnot_idem' Φ.wf_prefix lc.var _).symm) v₀).mpr (by rw [hlkp_lc]; rfl)
            obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hd_b
            have hal := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ha').2 (v₀, q) (mem_of_irmLookup_eq_some hq)
            rw [hlkp_lc] at hal
            simp only [Bool.or_eq_true, beq_iff_eq] at hal
            rcases hal with hstar | hq_eq
            · exfalso; cases b <;> simp [ldPolOfBool] at hstar
            · rw [hq, hq_eq]
      cases hir : irLookup ξ v₀ with
      | none =>
          have hnin : ∀ b : Bool, ⟨v₀, b⟩ ∉ raw := by
            intro b hm
            have h := (irLookup_univLitsFalsifying huf v₀ (!b)).mpr ⟨huv, by simpa using hm⟩
            rw [hir] at h; cases h
          have hl_none : ∀ l ∈ dPrev, irmLookup l.annot v₀ = none := by
            intro l hl; simpa [hir] using hax_v₀ l hl
          have hres : ∀ b : Bool,
              stepRestrictIRMState Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b [] (.axiomClause raw c) p =
                ⟨some dPrev, none⟩ := by
            intro b
            dsimp only [stepRestrictIRMState]
            rw [hp0]
            simp only [hnin b, ↓reduceIte, huv]
            by_cases he : dPrev.isEmpty
            · simp [List.isEmpty_iff.mp he]
            · have hef : dPrev.isEmpty = false := Bool.eq_false_iff.mpr he
              have hfilt : dPrev.filter (irmLitMatchesAssign Φ.qprefix (t + 1) (updateAssign a v₀ b)) = dPrev := by
                rw [List.filter_eq_self]; intro l hl
                exact irmLitMatchesAssign_step_intro Φ.wf_prefix hv₀_mem hlev (hvaP l hl).2.2.1
                  (hmP l hl) (Or.inl (hl_none l hl))
              simp only [hef, Bool.false_eq_true, ↓reduceIte, hfilt]
          have heval : ∀ b ql, ql ∈ raw → levelOf Φ.qprefix ql.var < t + 1 →
              ql.eval (updateAssign a v₀ b) = false := by
            intro b ql hql hlt1
            by_cases hlt : levelOf Φ.qprefix ql.var < t
            · have hne : ql.var ≠ v₀ := fun h => by rw [h, hlev] at hlt; exact Nat.lt_irrefl _ hlt
              simpa [QLit.eval, updateAssign, hne] using hltsP ql hql hlt
            · exfalso
              have hleq : levelOf Φ.qprefix ql.var = t := by omega
              have hvar_eq : ql.var = v₀ :=
                levelOf_inj_of_nodup Φ.wf_prefix (Φ.wf_matrix raw hraw ql hql) hv₀_mem (hleq.trans hlev.symm)
              rcases ql with ⟨qv, qs⟩; dsimp only at hvar_eq; subst hvar_eq
              exact hnin qs hql
          refine ⟨fun b => ?_, fun dK hdK => ?_⟩
          · dsimp only; rw [hres b]
            refine ⟨(fun dK hdK => ?_), rfl, (fun _ => ⟨heval b, dPrev, rfl, hsame1⟩)⟩
            injection hdK with heq; subst heq
            exact ⟨hvaP1, fun l hl => irmLitMatchesAssign_step_intro Φ.wf_prefix hv₀_mem hlev
              (hvaP l hl).2.2.1 (hmP l hl) (Or.inl (hl_none l hl)),
              irmUnivHomog_sub (fun _ h => h) (fun u huv' hlt1 => by
                by_cases hlt : levelOf Φ.qprefix u < t
                · exact hhomP u huv' hlt
                · have hleq : levelOf Φ.qprefix u = t := by omega
                  have hueq : u = v₀ := levelOf_inj_of_nodup Φ.wf_prefix
                    (mem_vars_of_isUnivVar huv') hv₀_mem (hleq.trans hlev.symm)
                  exact hueq ▸ Or.inr hl_none), hrefP⟩
          · injection hdK with heq; subst heq
            have hres_cond : ∀ b : Bool, (if b then
                (stepRestrictIRMState Φ.qprefix (t + 1) (updateAssign a v₀ true) v₀ true []
                  (.axiomClause raw c) p).core
              else
                (stepRestrictIRMState Φ.qprefix (t + 1) (updateAssign a v₀ false) v₀ false []
                  (.axiomClause raw c) p).core) = some dPrev := fun b => by
              cases b <;> simp [hres]
            refine ⟨Or.inl ⟨hl_none, fun b => ⟨dPrev, hres_cond b, fun l hl => ?_⟩⟩, fun b dK' hdK' => ?_⟩
            · exact ⟨l, hl, rfl, rfl, irmAnnotRefines_refl Φ.wf_prefix (hvaP l hl).2.2.1⟩
            · rw [hres b] at hdK'; injection hdK' with heq2; subst heq2
              exact fun l hl => ⟨l, hl, rfl, rfl, irmAnnotRefines_refl Φ.wf_prefix (hvaP l hl).2.2.1⟩
      | some b₀ =>
          have hmem_neg : ⟨v₀, !b₀⟩ ∈ raw := ((irLookup_univLitsFalsifying huf v₀ b₀).mp hir).2
          have hnin_pos : ⟨v₀, b₀⟩ ∉ raw := by
            intro hm
            have h := (irLookup_univLitsFalsifying huf v₀ (!b₀)).mpr ⟨huv, by simpa using hm⟩
            rw [hir] at h; injection h with hb; cases b₀ <;> cases hb
          have hl_b₀ : ∀ l ∈ dPrev, irmLookup l.annot v₀ = some (ldPolOfBool b₀) := by
            intro l hl; simpa [hir] using hax_v₀ l hl
          have hm_b₀ : ∀ l ∈ dPrev, irmLitMatchesUniv v₀ b₀ l = true := by
            intro l hl
            dsimp only [irmLitMatchesUniv]; rw [hl_b₀ l hl]
            cases b₀ <;> rfl
          have hres_b₀ :
              stepRestrictIRMState Φ.qprefix (t + 1) (updateAssign a v₀ b₀) v₀ b₀ [] (.axiomClause raw c) p =
                ⟨some dPrev, none⟩ := by
            dsimp only [stepRestrictIRMState]; rw [hp0]
            simp only [hnin_pos, ↓reduceIte, huv]
            by_cases he : dPrev.isEmpty
            · simp [List.isEmpty_iff.mp he]
            · have hef : dPrev.isEmpty = false := Bool.eq_false_iff.mpr he
              have hfilt : dPrev.filter (irmLitMatchesAssign Φ.qprefix (t + 1) (updateAssign a v₀ b₀)) =
                  dPrev := by
                rw [List.filter_eq_self]; intro l hl
                exact irmLitMatchesAssign_step_intro Φ.wf_prefix hv₀_mem hlev (hvaP l hl).2.2.1
                  (hmP l hl) (Or.inr (hm_b₀ l hl))
              simp only [hef, Bool.false_eq_true, ↓reduceIte, hfilt]
          have hres_opp :
              stepRestrictIRMState Φ.qprefix (t + 1) (updateAssign a v₀ (!b₀)) v₀ (!b₀) []
                (.axiomClause raw c) p = ⟨none, none⟩ := by
            dsimp only [stepRestrictIRMState]; rw [hp0]
            simp only [hmem_neg, ↓reduceIte]
          have heval_b₀ : ∀ ql ∈ raw, levelOf Φ.qprefix ql.var < t + 1 →
              ql.eval (updateAssign a v₀ b₀) = false := by
            intro ql hql hlt1
            by_cases hlt : levelOf Φ.qprefix ql.var < t
            · have hne : ql.var ≠ v₀ := fun h => by rw [h, hlev] at hlt; exact Nat.lt_irrefl _ hlt
              simpa [QLit.eval, updateAssign, hne] using hltsP ql hql hlt
            · have hleq : levelOf Φ.qprefix ql.var = t := by omega
              have hvar_eq : ql.var = v₀ :=
                levelOf_inj_of_nodup Φ.wf_prefix (Φ.wf_matrix raw hraw ql hql) hv₀_mem (hleq.trans hlev.symm)
              have hs_eq : ql.sign = !b₀ := by
                by_contra hne
                apply hnin_pos
                rcases ql with ⟨qv, qs⟩; dsimp only at hvar_eq hne
                have hqs : qs = b₀ := by cases qs <;> cases b₀ <;> simp_all
                subst hvar_eq hqs; exact hql
              dsimp only [QLit.eval, updateAssign]; rw [hvar_eq, hs_eq]
              cases b₀ <;> simp
          refine ⟨fun b => ?_, fun dK hdK => ?_⟩
          · cases hb : Bool.eq_or_eq_not b b₀ with
            | inl heq =>
                subst heq; dsimp only; rw [hres_b₀]
                refine ⟨(fun dK hdK => ?_), rfl, (fun _ => ⟨heval_b₀, dPrev, rfl, hsame1⟩)⟩
                injection hdK with heq; subst heq
                exact ⟨hvaP1, fun l hl => irmLitMatchesAssign_step_intro Φ.wf_prefix hv₀_mem hlev
                  (hvaP l hl).2.2.1 (hmP l hl) (Or.inr (hm_b₀ l hl)),
                  fun u huv' hlt1 => by
                    by_cases hlt : levelOf Φ.qprefix u < t
                    · exact hhomP u huv' hlt
                    · have hleq : levelOf Φ.qprefix u = t := by omega
                      have hueq : u = v₀ := levelOf_inj_of_nodup Φ.wf_prefix
                        (mem_vars_of_isUnivVar huv') hv₀_mem (hleq.trans hlev.symm)
                      subst hueq; left; intro l hl; rw [hl_b₀ l hl]; rfl,
                  hrefP⟩
            | inr heq =>
                subst heq; dsimp only; rw [hres_opp]
                exact ⟨(fun _ h => (by cases h)), rfl, (fun h => (by cases h))⟩
          · injection hdK with heq; subst heq
            have hres_cond : (if b₀ then
                (stepRestrictIRMState Φ.qprefix (t + 1) (updateAssign a v₀ true) v₀ true []
                  (.axiomClause raw c) p).core
              else
                (stepRestrictIRMState Φ.qprefix (t + 1) (updateAssign a v₀ false) v₀ false []
                  (.axiomClause raw c) p).core) = some dPrev := by
              have hsw : (if b₀ then
                  (stepRestrictIRMState Φ.qprefix (t + 1) (updateAssign a v₀ true) v₀ true []
                    (.axiomClause raw c) p).core
                else
                  (stepRestrictIRMState Φ.qprefix (t + 1) (updateAssign a v₀ false) v₀ false []
                    (.axiomClause raw c) p).core) =
                  (stepRestrictIRMState Φ.qprefix (t + 1) (updateAssign a v₀ b₀) v₀ b₀ []
                    (.axiomClause raw c) p).core := by
                cases b₀ <;> rfl
              rw [hsw, hres_b₀]
            refine ⟨Or.inr ⟨(fun l hl => by rw [hl_b₀ l hl]; rfl), b₀, hm_b₀, dPrev, hres_cond, (fun l hl => ?_)⟩,
              fun b dK' hdK' => ?_⟩
            · exact ⟨l, hl, rfl, rfl, irmAnnotRefines_refl Φ.wf_prefix (hvaP l hl).2.2.1⟩
            · cases hb : Bool.eq_or_eq_not b b₀ with
              | inl heq =>
                  subst heq; rw [hres_b₀] at hdK'; injection hdK' with heq2; subst heq2
                  exact fun l hl => ⟨l, hl, rfl, rfl, irmAnnotRefines_refl Φ.wf_prefix (hvaP l hl).2.2.1⟩
              | inr heq => subst heq; rw [hres_opp] at hdK'; cases hdK'

/-- Universal round restriction lemma for `.inst` steps. -/
theorem irmUniv_inst {Φ : PCNF} {t v₀ _idx : Nat}
    (hv₀_mem : v₀ ∈ prefixVars Φ.qprefix) (hlev : levelOf Φ.qprefix v₀ = t)
    (huv : isUnivVar Φ.qprefix v₀ = true)
    {a : QAssign} {ξ : List (Nat × Bool)} {c₀ c : IRMClause}
    {p : IRMStepState} {d₀ : IRMClause} {rF rT : Option IRMClause}
    (hwf₀ : irmClauseWF Φ.qprefix c₀ = true)
    (hce_eq : irmClauseEq c (irmInstClause Φ.qprefix ξ c₀) = true)
    (hva₀ : irmVarsAbove Φ.qprefix t d₀) (hm₀ : ∀ l ∈ d₀, irmLitMatchesAssign Φ.qprefix t a l = true)
    (hhom₀ : irmUnivHomog Φ.qprefix t d₀) (_href₀ : irmClauseRefines d₀ c₀)
    (hp_core : p.core =
      (if d₀.isEmpty then some []
       else
         let d' := (irmInstClause Φ.qprefix ξ d₀).filter (irmLitMatchesAssign Φ.qprefix t a)
         if d'.isEmpty then none else some d'))
    (hr_props : ∀ b : Bool, ∀ d₀', (if b then rT else rF) = some d₀' →
      irmVarsAbove Φ.qprefix (t + 1) d₀' ∧
      (∀ l ∈ d₀', irmLitMatchesAssign Φ.qprefix (t + 1) (updateAssign a v₀ b) l = true) ∧
      irmUnivHomog Φ.qprefix (t + 1) d₀' ∧ irmClauseRefines d₀' c₀)
    (href_parent : ∀ b : Bool, ∀ d₀', (if b then rT else rF) = some d₀' → irmClauseRefines d₀' d₀)
    (hcell₀ : irmUnivCellProp v₀ d₀ rF rT) :
    let stepFn := fun (b : Bool) (r_opt : Option IRMClause) =>
      match p.core, r_opt with
      | none, _ => (⟨none, none⟩ : IRMStepState)
      | _, none => ⟨none, none⟩
      | some _, some d₀' =>
          if d₀'.isEmpty then ⟨some [], none⟩
          else
            let d' := (irmInstClause Φ.qprefix ξ d₀').filter
              (irmLitMatchesAssign Φ.qprefix (t + 1) (updateAssign a v₀ b))
            if d'.isEmpty then ⟨none, none⟩ else ⟨some d', none⟩
    (∀ b : Bool,
      let a' := updateAssign a v₀ b
      let rn := stepFn b (if b then rT else rF)
      (∀ dK, rn.core = some dK →
        irmVarsAbove Φ.qprefix (t + 1) dK ∧
        (∀ l ∈ dK, irmLitMatchesAssign Φ.qprefix (t + 1) a' l = true) ∧
        irmUnivHomog Φ.qprefix (t + 1) dK ∧ irmClauseRefines dK c) ∧
      rn.lock = none ∧
      (rn.core.isSome = true →
        ∃ d₀', (if b then rT else rF) = some d₀' ∧
          rn.core =
            (if d₀'.isEmpty then some []
             else
               let d' := (irmInstClause Φ.qprefix ξ d₀').filter (irmLitMatchesAssign Φ.qprefix (t + 1) a')
               if d'.isEmpty then none else some d'))) ∧
    (∀ dK, p.core = some dK →
      irmUnivCellProp v₀ dK (stepFn false rF).core (stepFn true rT).core ∧
      ∀ b : Bool, ∀ dK', (stepFn b (if b then rT else rF)).core = some dK' →
        irmClauseRefines dK' dK) := by
  intro stepFn
  have hce := irmClauseEq_mem hce_eq
  have hstep_b : ∀ (b : Bool) (r_opt : Option IRMClause),
      (∀ d₀', r_opt = some d₀' → irmVarsAbove Φ.qprefix (t + 1) d₀' ∧
        (∀ l ∈ d₀', irmLitMatchesAssign Φ.qprefix (t + 1) (updateAssign a v₀ b) l = true) ∧
        irmUnivHomog Φ.qprefix (t + 1) d₀' ∧ irmClauseRefines d₀' c₀) →
      (∀ dK, (stepFn b r_opt).core = some dK →
        irmVarsAbove Φ.qprefix (t + 1) dK ∧
        (∀ l ∈ dK, irmLitMatchesAssign Φ.qprefix (t + 1) (updateAssign a v₀ b) l = true) ∧
        irmUnivHomog Φ.qprefix (t + 1) dK ∧ irmClauseRefines dK c) ∧
      (stepFn b r_opt).lock = none ∧
      ((stepFn b r_opt).core.isSome = true →
        ∃ d₀', r_opt = some d₀' ∧
          (stepFn b r_opt).core =
            (if d₀'.isEmpty then some []
             else
               let d' := (irmInstClause Φ.qprefix ξ d₀').filter
                 (irmLitMatchesAssign Φ.qprefix (t + 1) (updateAssign a v₀ b))
               if d'.isEmpty then none else some d')) := by
    intro b r_opt hro
    dsimp only [stepFn]
    cases hp_c : p.core with
    | none =>
        refine ⟨(fun _ h => (by cases h)), rfl, (fun h => (by cases h))⟩
    | some dPrev =>
        cases hr : r_opt with
        | none =>
            refine ⟨(fun _ h => (by cases h)), rfl, (fun h => (by cases h))⟩
        | some d₀' =>
            obtain ⟨hva', hm', hhom', href'⟩ := hro d₀' hr
            by_cases he : d₀'.isEmpty
            · simp only [he, ↓reduceIte]
              refine ⟨(fun dK hdK => ?_), trivial, (fun _ => ⟨d₀', rfl, by simp [he]⟩)⟩
              injection hdK with heq; subst heq
              exact ⟨(fun _ h => (by cases h)), (fun _ h => (by cases h)),
                (fun _ _ _ => Or.inr (fun _ h => (by cases h))), (fun _ h => (by cases h))⟩
            · have hef : d₀'.isEmpty = false := Bool.eq_false_iff.mpr he
              simp only [hef, Bool.false_eq_true, ↓reduceIte]
              by_cases hdf : ((irmInstClause Φ.qprefix ξ d₀').filter
                  (irmLitMatchesAssign Φ.qprefix (t + 1) (updateAssign a v₀ b))).isEmpty
              · simp only [hdf, ↓reduceIte]
                exact ⟨(fun _ h => (by cases h)), trivial, (fun h => (by cases h))⟩
              · have hdff : ((irmInstClause Φ.qprefix ξ d₀').filter
                    (irmLitMatchesAssign Φ.qprefix (t + 1) (updateAssign a v₀ b))).isEmpty = false :=
                  Bool.eq_false_iff.mpr hdf
                simp only [hdff, Bool.false_eq_true, ↓reduceIte]
                have hall := irmInstClause_all_match Φ.wf_prefix hva' hm' hhom' hdff
                have hfilt : (irmInstClause Φ.qprefix ξ d₀').filter
                    (irmLitMatchesAssign Φ.qprefix (t + 1) (updateAssign a v₀ b)) =
                    irmInstClause Φ.qprefix ξ d₀' := by
                  rw [List.filter_eq_self]
                  intro l hl; rcases List.mem_map.mp hl with ⟨l₁, hl₁, rfl⟩; exact hall l₁ hl₁
                refine ⟨(fun dK hdK => ?_), trivial, (fun _ => ⟨d₀', rfl, by simp [hef, hdff]⟩)⟩
                injection hdK with heq; subst heq; rw [hfilt]
                have href_inst := @irmClauseRefines_inst Φ.qprefix Φ.wf_prefix d₀' c₀ ξ
                  (fun l hl => let h := hva' l hl; ⟨h.1, Nat.zero_le _, h.2.2.1, h.2.2.2⟩)
                  (fun lc hlc => let h := irmClauseWF_props hwf₀ lc hlc
                    ⟨h.1, Nat.zero_le _, h.2, irmCanonAnnot_of_canon Φ.wf_prefix h.2⟩) href'
                refine ⟨irmVarsAbove_instClause Φ.wf_prefix hva',
                  fun l hl => by rcases List.mem_map.mp hl with ⟨l₁, hl₁, rfl⟩; exact hall l₁ hl₁,
                  irmUnivHomog_instClause Φ.wf_prefix hva' hhom', ?_⟩
                exact fun l hl => by
                  obtain ⟨lc, hlc, hv, hs, ha⟩ := href_inst l hl
                  exact ⟨lc, hce.2 lc hlc, hv, hs, ha⟩
  refine ⟨fun b => hstep_b b (if b then rT else rF) (hr_props b), fun dK hdK => ?_⟩
  have hcell_sub : ∀ (b : Bool) (d₀' : IRMClause), (if b then rT else rF) = some d₀' →
      irmClauseRefines d₀' d₀ →
      (∀ l ∈ d₀, irmLitMatchesAssign Φ.qprefix t a (irmInstLit Φ.qprefix ξ l) = true) →
      (∀ l ∈ d₀, irmLookup l.annot v₀ = none ∨ irmLitMatchesUniv v₀ b l = true) →
      (∀ l' ∈ d₀', irmLookup l'.annot v₀ = none → irLookup ξ v₀ = none ∨ irLookup ξ v₀ = some b) →
      ∀ (hdPrev : dK = irmInstClause Φ.qprefix ξ d₀),
      ∃ d', (stepFn b (if b then rT else rF)).core = some d' ∧ irmClauseRefines d' dK := by
    intro b d₀' hd₀' href' hm_prev hl_v₀ hξ_v₀ hdPrev
    dsimp only [stepFn]; rw [hdK, hd₀']
    by_cases he' : d₀'.isEmpty
    · exact ⟨[], by simp [he'], fun _ h => by cases h⟩
    · have hef' : d₀'.isEmpty = false := Bool.eq_false_iff.mpr he'
      obtain ⟨hva', hm', hhom', _⟩ := hr_props b d₀' hd₀'
      have hall' : ∀ l ∈ d₀', irmLitMatchesAssign Φ.qprefix (t + 1) (updateAssign a v₀ b)
          (irmInstLit Φ.qprefix ξ l) = true := by
        intro l hl
        obtain ⟨l₀, hl₀, hv, _, ha⟩ := href' l hl
        exact irmInstLit_match_univ Φ.wf_prefix hv₀_mem hlev (hva' l hl).2.2.1 (hva₀ l₀ hl₀).2.2.1
          (hm' l hl) ha hv.symm (hm_prev l₀ hl₀) (hξ_v₀ l hl)
      have hfilt' : (irmInstClause Φ.qprefix ξ d₀').filter
          (irmLitMatchesAssign Φ.qprefix (t + 1) (updateAssign a v₀ b)) =
          irmInstClause Φ.qprefix ξ d₀' := by
        rw [List.filter_eq_self]; intro l hl
        rcases List.mem_map.mp hl with ⟨l₁, hl₁, rfl⟩; exact hall' l₁ hl₁
      obtain ⟨l₀', hl₀'⟩ := List.exists_mem_of_ne_nil d₀' (fun h => by simp [h] at hef')
      have hne' : (irmInstClause Φ.qprefix ξ d₀').isEmpty = false := by
        rw [List.isEmpty_eq_false_iff_exists_mem]; exact ⟨_, List.mem_map.mpr ⟨l₀', hl₀', rfl⟩⟩
      refine ⟨irmInstClause Φ.qprefix ξ d₀', by simp [hef', hfilt', hne'], ?_⟩
      rw [hdPrev]
      exact irmClauseRefines_inst Φ.wf_prefix
        (fun l hl => let h := hva' l hl; ⟨h.1, Nat.zero_le _, h.2.2.1, h.2.2.2⟩)
        (fun l hl => let h := hva₀ l hl; ⟨h.1, Nat.zero_le _, h.2.2.1, h.2.2.2⟩) href'
  cases hd₀_e : d₀.isEmpty
  · have hd₀_ne : d₀.isEmpty = false := hd₀_e
    have hp_c := hp_core
    simp only [hd₀_ne, Bool.false_eq_true, ↓reduceIte] at hp_c
    rw [hdK] at hp_c
    have hprev_ne : ((irmInstClause Φ.qprefix ξ d₀).filter
        (irmLitMatchesAssign Φ.qprefix t a)).isEmpty = false := by
      cases h : ((irmInstClause Φ.qprefix ξ d₀).filter (irmLitMatchesAssign Φ.qprefix t a)).isEmpty
      · rfl
      · simp [h] at hp_c
    have hall_old := irmInstClause_all_match Φ.wf_prefix hva₀ hm₀ hhom₀ hprev_ne
    have hfilt_old : (irmInstClause Φ.qprefix ξ d₀).filter (irmLitMatchesAssign Φ.qprefix t a) =
        irmInstClause Φ.qprefix ξ d₀ := by
      rw [List.filter_eq_self]; intro l hl
      rcases List.mem_map.mp hl with ⟨l₁, hl₁, rfl⟩; exact hall_old l₁ hl₁
    have hdK_eq : dK = irmInstClause Φ.qprefix ξ d₀ := by
      simp only [hprev_ne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hp_c
      exact hp_c.trans hfilt_old
    have hlt_d₀ : ∀ l ∈ d₀, levelOf Φ.qprefix v₀ < levelOf Φ.qprefix l.var := fun l hl => by
      have hex := (hva₀ l hl).1
      have hge := (hva₀ l hl).2.1
      have hne : l.var ≠ v₀ := fun h => by
        rw [h] at hex
        cases hq : quantOf Φ.qprefix v₀ with
        | none => simp [isExistVar, hq] at hex
        | some q =>
            cases q with
            | exist => have := huv; simp [isUnivVar, hq] at this
            | univ => simp [isExistVar, hq] at hex
      have hne_t : levelOf Φ.qprefix l.var ≠ t := fun h =>
        hne (levelOf_inj_of_nodup Φ.wf_prefix (mem_vars_of_isExistVar hex) hv₀_mem (h.trans hlev.symm))
      omega
    have href_step : ∀ (b : Bool) (dK' : IRMClause) (hdPrev : dK = irmInstClause Φ.qprefix ξ d₀),
        (stepFn b (if b then rT else rF)).core = some dK' → irmClauseRefines dK' dK := by
      intro b dK' hdPrev hdK'
      dsimp only [stepFn] at hdK'; rw [hdK] at hdK'
      cases hr_b : (if b then rT else rF) with
      | none => rw [hr_b] at hdK'; cases hdK'
      | some d₀' =>
          rw [hr_b] at hdK'
          by_cases he' : d₀'.isEmpty
          · simp only [he', ↓reduceIte, Option.some.injEq] at hdK'
            subst hdK'; intro _ h; cases h
          · have hef' : d₀'.isEmpty = false := Bool.eq_false_iff.mpr he'
            simp only [hef', Bool.false_eq_true, ↓reduceIte] at hdK'
            by_cases hdf' : ((irmInstClause Φ.qprefix ξ d₀').filter
                (irmLitMatchesAssign Φ.qprefix (t + 1) (updateAssign a v₀ b))).isEmpty
            · simp only [hdf', ↓reduceIte] at hdK'; cases hdK'
            · have hdff' : ((irmInstClause Φ.qprefix ξ d₀').filter
                  (irmLitMatchesAssign Φ.qprefix (t + 1) (updateAssign a v₀ b))).isEmpty = false :=
                Bool.eq_false_iff.mpr hdf'
              simp only [hdff', Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdK'
              subst hdK'
              obtain ⟨hva', _⟩ := hr_props b d₀' hr_b
              have href_i := @irmClauseRefines_inst Φ.qprefix Φ.wf_prefix d₀' d₀ ξ
                (fun l hl => let h := hva' l hl; ⟨h.1, Nat.zero_le _, h.2.2.1, h.2.2.2⟩)
                (fun l hl => let h := hva₀ l hl; ⟨h.1, Nat.zero_le _, h.2.2.1, h.2.2.2⟩)
                (href_parent b d₀' hr_b)
              rw [hdPrev]
              exact irmClauseRefines_of_subset href_i (fun l hl => (List.mem_filter.mp hl).1)
    rcases hcell₀ with ⟨hn₀, hb₀_all⟩ | ⟨hs₀, b₀, hm_b₀, d₀', hd₀', href'⟩
    · cases hir : irLookup ξ v₀ with
      | none =>
          refine ⟨Or.inl ⟨fun l hl => ?_, fun b => ?_⟩, fun b dK' => href_step b dK' hdK_eq⟩
          · rw [hdK_eq] at hl; rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
            dsimp only [irmInstLit, irmInstAnnot]
            rw [irmLookup_irmCanonAnnot' Φ.wf_prefix]
            simp only [huv, decide_eq_true (hlt_d₀ l₀ hl₀), Bool.and_self, ↓reduceIte,
              irmLookup_append', hn₀ l₀ hl₀, irmLookup_irmBoolAnnot_eq_none hir]
          · obtain ⟨d₀', hd₀', href'⟩ := hb₀_all b
            obtain ⟨d', hd', href''⟩ := hcell_sub b d₀' hd₀' href' hall_old
              (fun l hl => Or.inl (hn₀ l hl)) (fun _ _ _ => Or.inl hir) hdK_eq
            exact ⟨d', by cases b <;> exact hd', href''⟩
      | some bξ =>
          refine ⟨Or.inr ⟨fun l hl => ?_, bξ, fun l hl => ?_, ?_⟩, fun b dK' => href_step b dK' hdK_eq⟩
          · rw [hdK_eq] at hl; rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
            dsimp only [irmInstLit, irmInstAnnot]
            rw [irmLookup_irmCanonAnnot' Φ.wf_prefix]
            simp only [huv, decide_eq_true (hlt_d₀ l₀ hl₀), Bool.and_self, ↓reduceIte,
              irmLookup_append', hn₀ l₀ hl₀, (irmLookup_irmBoolAnnot_iff ξ v₀ bξ).mpr hir]
            rfl
          · rw [hdK_eq] at hl; rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
            dsimp only [irmLitMatchesUniv, irmInstLit, irmInstAnnot]
            rw [irmLookup_irmCanonAnnot' Φ.wf_prefix]
            simp only [huv, decide_eq_true (hlt_d₀ l₀ hl₀), Bool.and_self, ↓reduceIte,
              irmLookup_append', hn₀ l₀ hl₀, (irmLookup_irmBoolAnnot_iff ξ v₀ bξ).mpr hir]
            cases bξ <;> rfl
          · obtain ⟨d₀', hd₀', href'⟩ := hb₀_all bξ
            obtain ⟨d', hd', href''⟩ := hcell_sub bξ d₀' hd₀' href' hall_old
              (fun l hl => Or.inl (hn₀ l hl)) (fun _ _ _ => Or.inr hir) hdK_eq
            exact ⟨d', by cases bξ <;> exact hd', href''⟩
    · refine ⟨Or.inr ⟨fun l hl => ?_, b₀, fun l hl => ?_, ?_⟩, fun b dK' => href_step b dK' hdK_eq⟩
      · rw [hdK_eq] at hl; rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
        dsimp only [irmInstLit, irmInstAnnot]
        rw [irmLookup_irmCanonAnnot' Φ.wf_prefix]
        simp only [huv, decide_eq_true (hlt_d₀ l₀ hl₀), Bool.and_self, ↓reduceIte, irmLookup_append']
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (hs₀ l₀ hl₀)
        rw [hq]; rfl
      · rw [hdK_eq] at hl; rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
        dsimp only [irmLitMatchesUniv, irmInstLit, irmInstAnnot]
        rw [irmLookup_irmCanonAnnot' Φ.wf_prefix]
        simp only [huv, decide_eq_true (hlt_d₀ l₀ hl₀), Bool.and_self, ↓reduceIte, irmLookup_append']
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (hs₀ l₀ hl₀)
        rw [hq]; simpa [irmLitMatchesUniv, hq] using hm_b₀ l₀ hl₀
      · have hd' := hcell_sub b₀ d₀' hd₀' href' hall_old (fun l hl => Or.inr (hm_b₀ l hl))
        have hnone_abs : ∀ l' ∈ d₀', irmLookup l'.annot v₀ = none →
            irLookup ξ v₀ = none ∨ irLookup ξ v₀ = some b₀ := by
          intro l' hl' hnone
          exfalso
          obtain ⟨l₀, hl₀, _, _, ha⟩ := href' l' hl'
          obtain ⟨hva', _⟩ := hr_props b₀ d₀' hd₀'
          have hds := (irmAnnotRefines_dom_iff Φ.wf_prefix ha (hva' l' hl').2.2.1
            (hva₀ l₀ hl₀).2.2.1 v₀).mpr (hs₀ l₀ hl₀)
          rw [hnone] at hds; cases hds
        obtain ⟨d', hd'', href''⟩ := hd' hnone_abs hdK_eq
        exact ⟨d', by cases b₀ <;> exact hd'', href''⟩
  · have hd₀_nil : d₀ = [] := List.isEmpty_iff.mp hd₀_e
    have hp_c := hp_core
    simp only [hd₀_e, ↓reduceIte] at hp_c
    rw [hdK] at hp_c; injection hp_c with heq; subst heq
    refine ⟨?_, fun b dK' hdK' => ?_⟩
    · rw [irmUnivCellProp_empty_iff]
      rcases irmUnivCellProp_empty_iff.mp (hd₀_nil ▸ hcell₀) with hF | hT
      · left; dsimp only [stepFn]; rw [hdK, hF]; simp
      · right; dsimp only [stepFn]; rw [hdK, hT]; simp
    · dsimp only [stepFn] at hdK'; rw [hdK] at hdK'
      cases hr_b : (if b then rT else rF) with
      | none => rw [hr_b] at hdK'; cases hdK'
      | some d₀' =>
          have hd₀'_nil : d₀' = [] := by
            cases d₀' with
            | nil => rfl
            | cons l _ =>
                exfalso
                obtain ⟨l₀, hl₀, _⟩ := href_parent b _ hr_b l List.mem_cons_self
                rw [hd₀_nil] at hl₀; cases hl₀
          rw [hr_b, hd₀'_nil] at hdK'; simp only [List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at hdK'
          subst hdK'; intro _ h; cases h

private theorem irmApplyLockClause_eq {P : Prefix} (hnd : (prefixVars P).Nodup)
    {t : Nat} {a : QAssign} {ext : List (Nat × LDPol)} {d dPrev : IRMClause}
    (hva : irmVarsAbove P t d) (hm : ∀ l ∈ d, irmLitMatchesAssign P t a l = true)
    (hhom : irmUnivHomog P t d)
    (happ : irmApplyLockClause P t a ext d = some dPrev) :
    dPrev = irmInstClauseLD P (irmRestrictExt P t a ext) d ∧
    ∀ l ∈ d, irmLitMatchesAssign P t a (irmInstLitLD P (irmRestrictExt P t a ext) l) = true := by
  dsimp only [irmApplyLockClause] at happ
  by_cases he : d.isEmpty
  · have hdn : d = [] := List.isEmpty_iff.mp he
    simp only [he, ↓reduceIte, Option.some.injEq] at happ
    subst happ; rw [hdn]; exact ⟨rfl, fun _ h => by cases h⟩
  · have hef : d.isEmpty = false := Bool.eq_false_iff.mpr he
    simp only [hef, Bool.false_eq_true, ↓reduceIte] at happ
    by_cases hdf : ((irmInstClauseLD P (irmRestrictExt P t a ext) d).filter
        (irmLitMatchesAssign P t a)).isEmpty
    · simp only [hdf, ↓reduceIte] at happ; cases happ
    · have hdff : ((irmInstClauseLD P (irmRestrictExt P t a ext) d).filter
          (irmLitMatchesAssign P t a)).isEmpty = false := Bool.eq_false_iff.mpr hdf
      simp only [hdff, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at happ
      have hall := irmInstClauseLD_all_match hnd hva hm hhom hdff
      have hfilt : (irmInstClauseLD P (irmRestrictExt P t a ext) d).filter
          (irmLitMatchesAssign P t a) = irmInstClauseLD P (irmRestrictExt P t a ext) d := by
        rw [List.filter_eq_self]
        intro l hl; rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩; exact hall l₀ hl₀
      exact ⟨happ.symm.trans hfilt, hall⟩

private theorem irmApplyLockClause_refines_prev {P : Prefix} (hnd : (prefixVars P).Nodup)
    {t v₀ piv : Nat} (hlev : levelOf P v₀ = t)
    {a : QAssign} {b : Bool} {ext : List (Nat × LDPol)}
    {d dPrev d' dK : IRMClause}
    (hext_can : ext = irmCanonAnnot P piv ext)
    (hva : irmVarsAbove P t d) (hva' : irmVarsAbove P (t + 1) d')
    (href' : irmClauseRefines d' d)
    (hdPrev : dPrev = irmInstClauseLD P (irmRestrictExt P t a ext) d)
    (happ : irmApplyLockClause P (t + 1) (updateAssign a v₀ b) ext d' = some dK) :
    irmClauseRefines dK dPrev := by
  dsimp only [irmApplyLockClause] at happ
  by_cases he : d'.isEmpty
  · simp only [he, ↓reduceIte, Option.some.injEq] at happ
    subst happ; intro _ h; cases h
  · have hef : d'.isEmpty = false := Bool.eq_false_iff.mpr he
    simp only [hef, Bool.false_eq_true, ↓reduceIte] at happ
    by_cases hdf : ((irmInstClauseLD P (irmRestrictExt P (t + 1) (updateAssign a v₀ b) ext) d').filter
        (irmLitMatchesAssign P (t + 1) (updateAssign a v₀ b))).isEmpty
    · simp only [hdf, ↓reduceIte] at happ; cases happ
    · have hdff : ((irmInstClauseLD P (irmRestrictExt P (t + 1) (updateAssign a v₀ b) ext) d').filter
          (irmLitMatchesAssign P (t + 1) (updateAssign a v₀ b))).isEmpty = false := Bool.eq_false_iff.mpr hdf
      simp only [hdff, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at happ
      subst happ
      have href_i := irmClauseRefines_instLD hnd
        (fun l hl => let h := hva' l hl; ⟨h.1, Nat.zero_le _, h.2.2.1, h.2.2.2⟩)
        (fun l hl => let h := hva l hl; ⟨h.1, Nat.zero_le _, h.2.2.1, h.2.2.2⟩)
        href' (irmAnnotRefines_irmRestrictExt_step hlev hnd a b hext_can)
      rw [hdPrev]
      exact irmClauseRefines_of_subset href_i (fun l hl => (List.mem_filter.mp hl).1)

private theorem irmApplyLockClause_some_of_ok {P : Prefix} (hnd : (prefixVars P).Nodup)
    {t v₀ : Nat} (hv₀_mem : v₀ ∈ prefixVars P) (hlev : levelOf P v₀ = t)
    {a : QAssign} {b : Bool} {ext : List (Nat × LDPol)} {d₀ d' : IRMClause}
    (hva₀ : irmVarsAbove P t d₀) (hva' : irmVarsAbove P (t + 1) d')
    (hm' : ∀ l ∈ d', irmLitMatchesAssign P (t + 1) (updateAssign a v₀ b) l = true)
    (href' : irmClauseRefines d' d₀)
    (hm_prev : ∀ l ∈ d₀, irmLitMatchesAssign P t a (irmInstLitLD P (irmRestrictExt P t a ext) l) = true)
    (hext_v₀ : ∀ l' ∈ d', irmLookup l'.annot v₀ = none →
      ∀ p, irmLookup ext v₀ = some p → irmMatchPol p b = true) :
    ∃ dK, irmApplyLockClause P (t + 1) (updateAssign a v₀ b) ext d' = some dK ∧
      dK = irmInstClauseLD P (irmRestrictExt P (t + 1) (updateAssign a v₀ b) ext) d' := by
  dsimp only [irmApplyLockClause]
  by_cases he : d'.isEmpty
  · have hdn : d' = [] := List.isEmpty_iff.mp he
    simp only [he, ↓reduceIte]; rw [hdn]; exact ⟨[], rfl, rfl⟩
  · have hef : d'.isEmpty = false := Bool.eq_false_iff.mpr he
    have hall : ∀ l ∈ d', irmLitMatchesAssign P (t + 1) (updateAssign a v₀ b)
        (irmInstLitLD P (irmRestrictExt P (t + 1) (updateAssign a v₀ b) ext) l) = true := by
      intro l hl
      obtain ⟨l₀, hl₀, hv, _, ha⟩ := href' l hl
      exact irmInstLitLD_match_univ hnd hv₀_mem hlev (hva' l hl).2.2.1 (hva₀ l₀ hl₀).2.2.1
        (hm' l hl) ha hv.symm (hm_prev l₀ hl₀) (hext_v₀ l hl)
    have hfilt : (irmInstClauseLD P (irmRestrictExt P (t + 1) (updateAssign a v₀ b) ext) d').filter
        (irmLitMatchesAssign P (t + 1) (updateAssign a v₀ b)) =
        irmInstClauseLD P (irmRestrictExt P (t + 1) (updateAssign a v₀ b) ext) d' := by
      rw [List.filter_eq_self]; intro l hl
      rcases List.mem_map.mp hl with ⟨l₁, hl₁, rfl⟩; exact hall l₁ hl₁
    obtain ⟨l₀, hl₀⟩ := List.exists_mem_of_ne_nil d' (fun h => by simp [h] at hef)
    have hne : (irmInstClauseLD P (irmRestrictExt P (t + 1) (updateAssign a v₀ b) ext) d').isEmpty = false := by
      rw [List.isEmpty_eq_false_iff_exists_mem]; exact ⟨_, List.mem_map.mpr ⟨l₀, hl₀, rfl⟩⟩
    simp only [hef, Bool.false_eq_true, ↓reduceIte, hfilt, hne]
    exact ⟨_, rfl, rfl⟩

private theorem irmResolveDomainsOK_disj {P : Prefix} {piv : Nat}
    {τ : List (Nat × Bool)} {ξ σ : List (Nat × LDPol)}
    (hdom : irmResolveDomainsOK P piv τ ξ σ = true) :
    (∀ u b, irLookup τ u = some b → irmLookup ξ u = none ∧ irmLookup σ u = none) ∧
    (∀ u q, irmLookup ξ u = some q → irmLookup σ u = none) := by
  dsimp only [irmResolveDomainsOK] at hdom
  simp only [Bool.and_eq_true] at hdom
  rcases hdom with ⟨⟨_, hτ⟩, hξ⟩
  refine ⟨fun u b hb => ?_, fun u q hq => ?_⟩
  · dsimp only [irLookup] at hb
    cases hfd : τ.find? (fun p => p.1 == u) with
    | none => rw [hfd] at hb; cases hb
    | some pair =>
        rw [hfd] at hb; injection hb with hpeq
        have hpair_mem := List.mem_of_find?_eq_some hfd
        have hpair_eq : pair.1 = u :=
          beq_iff_eq.mp (List.find?_some (p := fun p : Nat × Bool => p.1 == u) hfd)
        have hp_eq : pair = (u, b) := Prod.ext hpair_eq hpeq
        rw [hp_eq] at hpair_mem
        have ha := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hτ (u, b) hpair_mem)
        cases h1 : irmLookup ξ u <;> cases h2 : irmLookup σ u <;> simp [h1, h2] at ha ⊢
  · have hmem := mem_of_irmLookup_eq_some hq
    have ha := List.all_eq_true.mp hξ (u, q) hmem
    cases h2 : irmLookup σ u <;> simp [h2] at ha ⊢

private theorem irmVar_lt_of_varsAbove {P : Prefix} (hnd : (prefixVars P).Nodup)
    {t v₀ : Nat} (hv₀_mem : v₀ ∈ prefixVars P) (hlev : levelOf P v₀ = t)
    (huv : isUnivVar P v₀ = true) {d : IRMClause} (hva : irmVarsAbove P t d) :
    ∀ l ∈ d, levelOf P v₀ < levelOf P l.var := fun l hl => by
  have hex := (hva l hl).1
  have hge := (hva l hl).2.1
  have hne : l.var ≠ v₀ := fun h => by
    rw [h] at hex
    cases hq : quantOf P v₀ with
    | none => simp [isExistVar, hq] at hex
    | some q => cases q with | exist => simp [isUnivVar, hq] at huv | univ => simp [isExistVar, hq] at hex
  have hne_t : levelOf P l.var ≠ t := fun h =>
    hne (levelOf_inj_of_nodup hnd (mem_vars_of_isExistVar hex) hv₀_mem (h.trans hlev.symm))
  omega

/-- Universal round restriction lemma for already-locked `.resolve` steps. -/
theorem irmUniv_resolve_locked {Φ : PCNF} {t v₀ piv : Nat}
    (hv₀_mem : v₀ ∈ prefixVars Φ.qprefix) (hlev : levelOf Φ.qprefix v₀ = t)
    (huv : isUnivVar Φ.qprefix v₀ = true)
    {a : QAssign} {sgn : Bool} {τP ext : List (Nat × LDPol)}
    {c_tgt c : IRMClause} {p : IRMStepState} {d₀ : IRMClause} {rF rT : Option IRMClause}
    (hext_can : ext = irmCanonAnnot Φ.qprefix piv ext)
    (hwf_tgt : irmClauseWF Φ.qprefix c_tgt = true)
    (hc_map : ∀ lc ∈ c_tgt.filter (· != ⟨piv, sgn, τP⟩), irmInstLitLD Φ.qprefix ext lc ∈ c)
    (hva₀ : irmVarsAbove Φ.qprefix t d₀) (hm₀ : ∀ l ∈ d₀, irmLitMatchesAssign Φ.qprefix t a l = true)
    (hhom₀ : irmUnivHomog Φ.qprefix t d₀)
    (href_filt : irmClauseRefines d₀ (c_tgt.filter (· != ⟨piv, sgn, τP⟩)))
    (hp_core : p.core = irmApplyLockClause Φ.qprefix t a ext d₀)
    (hr_props : ∀ b : Bool, ∀ d₀', (if b then rT else rF) = some d₀' →
      irmVarsAbove Φ.qprefix (t + 1) d₀' ∧
      (∀ l ∈ d₀', irmLitMatchesAssign Φ.qprefix (t + 1) (updateAssign a v₀ b) l = true) ∧
      irmUnivHomog Φ.qprefix (t + 1) d₀' ∧ irmClauseRefines d₀' c_tgt)
    (href_parent : ∀ b : Bool, ∀ d₀', (if b then rT else rF) = some d₀' → irmClauseRefines d₀' d₀)
    (hcell₀ : irmUnivCellProp v₀ d₀ rF rT) :
    let stepFn := fun (b : Bool) (r_opt : Option IRMClause) =>
      match p.core, r_opt with
      | none, _ => (⟨none, none⟩ : IRMStepState)
      | _, none => ⟨none, none⟩
      | some _, some d' => ⟨irmApplyLockClause Φ.qprefix (t + 1) (updateAssign a v₀ b) ext d', some sgn⟩
    (∀ b : Bool,
      let a' := updateAssign a v₀ b
      let rn := stepFn b (if b then rT else rF)
      (∀ dK, rn.core = some dK →
        irmVarsAbove Φ.qprefix (t + 1) dK ∧
        (∀ l ∈ dK, irmLitMatchesAssign Φ.qprefix (t + 1) a' l = true) ∧
        irmUnivHomog Φ.qprefix (t + 1) dK ∧ irmClauseRefines dK c) ∧
      (rn.core.isSome = true →
        rn.lock = some sgn ∧
        ∃ d', (if b then rT else rF) = some d' ∧
          irmClauseRefines d' (c_tgt.filter (· != ⟨piv, sgn, τP⟩)) ∧
          rn.core = irmApplyLockClause Φ.qprefix (t + 1) a' ext d')) ∧
    (∀ dK, p.core = some dK →
      irmUnivCellProp v₀ dK (stepFn false rF).core (stepFn true rT).core ∧
      ∀ b : Bool, ∀ dK', (stepFn b (if b then rT else rF)).core = some dK' →
        irmClauseRefines dK' dK) := by
  intro stepFn
  have hstep_b : ∀ (b : Bool) (r_opt : Option IRMClause),
      (∀ d', r_opt = some d' → irmVarsAbove Φ.qprefix (t + 1) d' ∧
        (∀ l ∈ d', irmLitMatchesAssign Φ.qprefix (t + 1) (updateAssign a v₀ b) l = true) ∧
        irmUnivHomog Φ.qprefix (t + 1) d' ∧ irmClauseRefines d' c_tgt) →
      (∀ d', r_opt = some d' → irmClauseRefines d' d₀) →
      (∀ dK, (stepFn b r_opt).core = some dK →
        irmVarsAbove Φ.qprefix (t + 1) dK ∧
        (∀ l ∈ dK, irmLitMatchesAssign Φ.qprefix (t + 1) (updateAssign a v₀ b) l = true) ∧
        irmUnivHomog Φ.qprefix (t + 1) dK ∧ irmClauseRefines dK c) ∧
      ((stepFn b r_opt).core.isSome = true →
        (stepFn b r_opt).lock = some sgn ∧
        ∃ d', r_opt = some d' ∧
          irmClauseRefines d' (c_tgt.filter (· != ⟨piv, sgn, τP⟩)) ∧
          (stepFn b r_opt).core = irmApplyLockClause Φ.qprefix (t + 1) (updateAssign a v₀ b) ext d') := by
    intro b r_opt hro href_r
    dsimp only [stepFn]
    cases hp_c : p.core with
    | none => refine ⟨(fun _ h => (by cases h)), (fun h => (by cases h))⟩
    | some _ =>
        cases hr : r_opt with
        | none => refine ⟨(fun _ h => (by cases h)), (fun h => (by cases h))⟩
        | some d' =>
            dsimp only
            obtain ⟨hva', hm', hhom', _⟩ := hro d' hr
            have href'_f : irmClauseRefines d' (c_tgt.filter (· != ⟨piv, sgn, τP⟩)) :=
              irmClauseRefines_trans (href_r d' hr) href_filt
            cases hres : irmApplyLockClause Φ.qprefix (t + 1) (updateAssign a v₀ b) ext d' with
            | none => refine ⟨(fun _ h => (by cases h)), (fun h => (by cases h))⟩
            | some dK =>
                have hprops := irmApplyLockClause_props Φ.wf_prefix hva' hm' hhom' href'_f hwf_tgt
                  (irmAnnotRefines_irmRestrictExt Φ.wf_prefix (t + 1) (updateAssign a v₀ b) hext_can).2
                  hc_map hres
                refine ⟨(fun dK' hdK' => ?_), (fun _ => ⟨rfl, d', rfl, href'_f, hres.symm⟩)⟩
                injection hdK' with heq; subst heq; exact hprops
  refine ⟨fun b => hstep_b b (if b then rT else rF) (hr_props b) (href_parent b), fun dK hdK => ?_⟩
  obtain ⟨hdK_eq, hm_prev⟩ := irmApplyLockClause_eq Φ.wf_prefix hva₀ hm₀ hhom₀ (hp_core.symm.trans hdK)
  have href_out : ∀ b dK', (stepFn b (if b then rT else rF)).core = some dK' →
      irmClauseRefines dK' dK := by
    intro b dK' hdK'
    dsimp only [stepFn] at hdK'; rw [hdK] at hdK'
    cases hr_b : (if b then rT else rF) with
    | none => rw [hr_b] at hdK'; cases hdK'
    | some d' =>
        rw [hr_b] at hdK'
        obtain ⟨hva', _⟩ := hr_props b d' hr_b
        exact irmApplyLockClause_refines_prev Φ.wf_prefix hlev hext_can hva₀ hva'
          (href_parent b d' hr_b) hdK_eq hdK'
  by_cases he₀ : d₀.isEmpty
  · have hd₀_nil : d₀ = [] := List.isEmpty_iff.mp he₀
    have hdK_nil : dK = [] := by rw [hdK_eq, hd₀_nil]; rfl
    rw [hdK_nil]; refine ⟨?_, fun b dK' h => hdK_nil ▸ href_out b dK' h⟩
    rw [irmUnivCellProp_empty_iff]
    rcases irmUnivCellProp_empty_iff.mp (hd₀_nil ▸ hcell₀) with hF | hT
    · left; dsimp only [stepFn]; rw [hdK, hF]; rfl
    · right; dsimp only [stepFn]; rw [hdK, hT]; rfl
  · have hlt_d₀ := irmVar_lt_of_varsAbove Φ.wf_prefix hv₀_mem hlev huv hva₀
    have hlkp_dPrev : ∀ l₀ ∈ d₀, irmLookup (irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ext) l₀).annot v₀ =
        match irmLookup l₀.annot v₀ with | some p => some p | none => irmLookup ext v₀ := by
      intro l₀ hl₀
      dsimp only [irmInstLitLD]
      rw [irmLookup_irmInstAnnotLD_eq Φ.wf_prefix]
      have hcond : (isUnivVar Φ.qprefix v₀ && decide (levelOf Φ.qprefix v₀ < levelOf Φ.qprefix l₀.var)) = true :=
        Bool.and_eq_true_iff.mpr ⟨huv, decide_eq_true (hlt_d₀ l₀ hl₀)⟩
      simp only [hcond, ↓reduceIte, irmLookup_irmRestrictExt, show ¬(levelOf Φ.qprefix v₀ < t) from by omega]
      cases irmLookup l₀.annot v₀ with
      | some _ => rfl
      | none =>
          cases irmLookup ext v₀ with
          | none => rfl
          | some q => cases q <;> rfl
    refine ⟨?_, href_out⟩
    rcases hcell₀ with ⟨hn₀, hb₀_all⟩ | ⟨hs₀, b₀, hm_b₀, d', hd', href'⟩
    · cases hext_v : irmLookup ext v₀ with
      | none =>
          left
          refine ⟨fun l hl => ?_, fun b => ?_⟩
          · rw [hdK_eq] at hl; rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
            rw [hlkp_dPrev l₀ hl₀, hn₀ l₀ hl₀, hext_v]
          · obtain ⟨d', hd', href'⟩ := hb₀_all b
            obtain ⟨hva', hm', _⟩ := hr_props b d' hd'
            obtain ⟨dRes, hdRes, hdRes_eq⟩ := irmApplyLockClause_some_of_ok Φ.wf_prefix hv₀_mem hlev
              hva₀ hva' hm' href' hm_prev (fun _ _ _ p hp => by rw [hext_v] at hp; cases hp)
            have href_res : irmClauseRefines dRes dK := by
              rw [hdK_eq, hdRes_eq]
              exact irmClauseRefines_instLD Φ.wf_prefix
                (fun l hl => let h := hva' l hl; ⟨h.1, Nat.zero_le _, h.2.2.1, h.2.2.2⟩)
                (fun l hl => let h := hva₀ l hl; ⟨h.1, Nat.zero_le _, h.2.2.1, h.2.2.2⟩)
                href' (irmAnnotRefines_irmRestrictExt_step hlev Φ.wf_prefix a b hext_can)
            have hstep_c : (if b then (stepFn true rT).core else (stepFn false rF).core) = some dRes := by
              cases b
              · have hdF : rF = some d' := by simpa using hd'
                simp only [Bool.false_eq_true, ↓reduceIte, stepFn, hdK, hdF, hdRes]
              · have hdT : rT = some d' := by simpa using hd'
                simp only [↓reduceIte, stepFn, hdK, hdT, hdRes]
            exact ⟨dRes, hstep_c, href_res⟩
      | some q =>
          let b₀ : Bool := if q == .neg then false else true
          have hq_m : irmMatchPol q b₀ = true := by cases q <;> simp [b₀, irmMatchPol]
          right
          refine ⟨fun l hl => ?_, b₀, fun l hl => ?_, ?_⟩
          · rw [hdK_eq] at hl; rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
            rw [hlkp_dPrev l₀ hl₀, hn₀ l₀ hl₀, hext_v]; rfl
          · rw [hdK_eq] at hl; rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
            dsimp only [irmLitMatchesUniv]; rw [hlkp_dPrev l₀ hl₀, hn₀ l₀ hl₀, hext_v]; exact hq_m
          · obtain ⟨d', hd', href'⟩ := hb₀_all b₀
            obtain ⟨hva', hm', _⟩ := hr_props b₀ d' hd'
            obtain ⟨dRes, hdRes, hdRes_eq⟩ := irmApplyLockClause_some_of_ok Φ.wf_prefix hv₀_mem hlev
              hva₀ hva' hm' href' hm_prev (fun _ _ _ p hp => by rw [hext_v] at hp; cases hp; exact hq_m)
            have href_res : irmClauseRefines dRes dK := by
              rw [hdK_eq, hdRes_eq]
              exact irmClauseRefines_instLD Φ.wf_prefix
                (fun l hl => let h := hva' l hl; ⟨h.1, Nat.zero_le _, h.2.2.1, h.2.2.2⟩)
                (fun l hl => let h := hva₀ l hl; ⟨h.1, Nat.zero_le _, h.2.2.1, h.2.2.2⟩)
                href' (irmAnnotRefines_irmRestrictExt_step hlev Φ.wf_prefix a b₀ hext_can)
            have hstep_c : (if b₀ then (stepFn true rT).core else (stepFn false rF).core) = some dRes := by
              cases hb₀ : b₀
              · rw [hb₀] at hd' hdRes
                have hdF : rF = some d' := by simpa using hd'
                simp only [Bool.false_eq_true, ↓reduceIte, stepFn, hdK, hdF, hdRes]
              · rw [hb₀] at hd' hdRes
                have hdT : rT = some d' := by simpa using hd'
                simp only [↓reduceIte, stepFn, hdK, hdT, hdRes]
            exact ⟨dRes, hstep_c, href_res⟩
    · right
      refine ⟨fun l hl => ?_, b₀, fun l hl => ?_, ?_⟩
      · rw [hdK_eq] at hl; rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
        rw [hlkp_dPrev l₀ hl₀]
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (hs₀ l₀ hl₀); rw [hq]; rfl
      · rw [hdK_eq] at hl; rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
        dsimp only [irmLitMatchesUniv]; rw [hlkp_dPrev l₀ hl₀]
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (hs₀ l₀ hl₀); rw [hq]
        simpa [irmLitMatchesUniv, hq] using hm_b₀ l₀ hl₀
      · obtain ⟨hva', hm', _⟩ := hr_props b₀ d' hd'
        have hno_none : ∀ l' ∈ d', irmLookup l'.annot v₀ = none →
            ∀ p, irmLookup ext v₀ = some p → irmMatchPol p b₀ = true := by
          intro l' hl' hn
          exfalso
          obtain ⟨l₀, hl₀, _, _, ha⟩ := href' l' hl'
          have hds := (irmAnnotRefines_dom_iff Φ.wf_prefix ha (hva' l' hl').2.2.1
            (hva₀ l₀ hl₀).2.2.1 v₀).mpr (hs₀ l₀ hl₀)
          rw [hn] at hds; cases hds
        obtain ⟨dRes, hdRes, hdRes_eq⟩ := irmApplyLockClause_some_of_ok Φ.wf_prefix hv₀_mem hlev
          hva₀ hva' hm' href' hm_prev hno_none
        have href_res : irmClauseRefines dRes dK := by
          rw [hdK_eq, hdRes_eq]
          exact irmClauseRefines_instLD Φ.wf_prefix
            (fun l hl => let h := hva' l hl; ⟨h.1, Nat.zero_le _, h.2.2.1, h.2.2.2⟩)
            (fun l hl => let h := hva₀ l hl; ⟨h.1, Nat.zero_le _, h.2.2.1, h.2.2.2⟩)
            href' (irmAnnotRefines_irmRestrictExt_step hlev Φ.wf_prefix a b₀ hext_can)
        have hstep_c : (if b₀ then (stepFn true rT).core else (stepFn false rF).core) = some dRes := by
          cases hb₀ : b₀
          · rw [hb₀] at hd' hdRes
            have hdF : rF = some d' := by simpa using hd'
            simp only [Bool.false_eq_true, ↓reduceIte, stepFn, hdK, hdF, hdRes]
          · rw [hb₀] at hd' hdRes
            have hdT : rT = some d' := by simpa using hd'
            simp only [↓reduceIte, stepFn, hdK, hdT, hdRes]
        exact ⟨dRes, hstep_c, href_res⟩

/-- Single-branch restriction transition for an unlocked `.resolve` step when `piv ≠ v₀`. -/
def irmUnivUnlockedStep (P : Prefix) (tNext : Nat) (a' : QAssign) (piv : Nat)
    (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
    (rL rR : Option IRMClause) : IRMStepState :=
  let τL := irmCanonAnnot P piv (irmBoolAnnot τ ++ ξ)
  let τR := irmCanonAnnot P piv (irmBoolAnnot τ ++ σ)
  match rL, rR with
  | some dLn, some dRn =>
      if !(dLn.any (irmIsPivotMatch piv true τL)) then
        ⟨irmApplyLockClause P tNext a' σ dLn, some false⟩
      else if !(dRn.any (irmIsPivotMatch piv false τR)) then
        ⟨irmApplyLockClause P tNext a' ξ dRn, some true⟩
      else
        let dLn' := irmInstClauseLD P (irmRestrictExt P tNext a' σ)
          (dLn.filter (fun l => !irmIsPivotMatch piv true τL l))
        let dRn' := irmInstClauseLD P (irmRestrictExt P tNext a' ξ)
          (dRn.filter (fun l => !irmIsPivotMatch piv false τR l))
        if dLn'.isEmpty && dRn'.isEmpty then ⟨some [], none⟩
        else
          let d' := (dLn' ++ dRn').filter (irmLitMatchesAssign P tNext a')
          if d'.isEmpty then ⟨none, none⟩ else ⟨some d', none⟩
  | some dLn, none =>
      if !(dLn.any (irmIsPivotMatch piv true τL)) then
        ⟨irmApplyLockClause P tNext a' σ dLn, some false⟩
      else ⟨none, none⟩
  | none, some dRn =>
      if !(dRn.any (irmIsPivotMatch piv false τR)) then
        ⟨irmApplyLockClause P tNext a' ξ dRn, some true⟩
      else ⟨none, none⟩
  | none, none => ⟨none, none⟩

private theorem irmUniv_unlocked_step_b {Φ : PCNF} {t v₀ piv : Nat}
    (hlev : levelOf Φ.qprefix v₀ = t) (_huv : isUnivVar Φ.qprefix v₀ = true)
    (_hex_piv : isExistVar Φ.qprefix piv = true)
    {a : QAssign} {τ : List (Nat × Bool)} {ξ σ : List (Nat × LDPol)}
    {cL cR c : IRMClause} {dL dR dK : IRMClause}
    (hdom_ok : irmResolveDomainsOK Φ.qprefix piv τ ξ σ = true)
    (hwfL : irmClauseWF Φ.qprefix cL = true) (hwfR : irmClauseWF Φ.qprefix cR = true)
    (hce : ∀ l, l ∈ c ↔
      l ∈ (irmInstClauseLD Φ.qprefix σ
             (cL.filter (· != ⟨piv, true, irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ ξ)⟩)) ++
           irmInstClauseLD Φ.qprefix ξ
             (cR.filter (· != ⟨piv, false, irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ σ)⟩))))
    (hvaL : irmVarsAbove Φ.qprefix t dL) (hvaR : irmVarsAbove Φ.qprefix t dR)
    (_hmK : ∀ l ∈ dK, irmLitMatchesAssign Φ.qprefix t a l = true)
    (hdK_def :
      let τL := irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ ξ)
      let τR := irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ σ)
      let dL' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix t a σ)
        (dL.filter (fun l => !irmIsPivotMatch piv true τL l))
      let dR' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ξ)
        (dR.filter (fun l => !irmIsPivotMatch piv false τR l))
      dK = if dL'.isEmpty && dR'.isEmpty then [] else dL' ++ dR')
    {b : Bool} {rL rR : Option IRMClause}
    (hrL_props : ∀ dLn, rL = some dLn →
      irmVarsAbove Φ.qprefix (t + 1) dLn ∧
      (∀ l ∈ dLn, irmLitMatchesAssign Φ.qprefix (t + 1) (updateAssign a v₀ b) l = true) ∧
      irmUnivHomog Φ.qprefix (t + 1) dLn ∧ irmClauseRefines dLn cL)
    (hrR_props : ∀ dRn, rR = some dRn →
      irmVarsAbove Φ.qprefix (t + 1) dRn ∧
      (∀ l ∈ dRn, irmLitMatchesAssign Φ.qprefix (t + 1) (updateAssign a v₀ b) l = true) ∧
      irmUnivHomog Φ.qprefix (t + 1) dRn ∧ irmClauseRefines dRn cR)
    (hrefL_par : ∀ dLn, rL = some dLn → irmClauseRefines dLn dL)
    (hrefR_par : ∀ dRn, rR = some dRn → irmClauseRefines dRn dR) :
    let a' := updateAssign a v₀ b
    let τL := irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ ξ)
    let τR := irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ σ)
    let rn := irmUnivUnlockedStep Φ.qprefix (t + 1) a' piv τ ξ σ rL rR
    (∀ dRes, rn.core = some dRes →
      irmVarsAbove Φ.qprefix (t + 1) dRes ∧
      (∀ l ∈ dRes, irmLitMatchesAssign Φ.qprefix (t + 1) a' l = true) ∧
      irmUnivHomog Φ.qprefix (t + 1) dRes ∧ irmClauseRefines dRes c ∧ irmClauseRefines dRes dK) ∧
    (rn.lock = none → rn.core.isSome = true →
      t + 1 ≤ levelOf Φ.qprefix piv ∧
      ∃ dLn dRn, rL = some dLn ∧ rR = some dRn ∧
        dLn.any (irmIsPivotMatch piv true τL) = true ∧
        dRn.any (irmIsPivotMatch piv false τR) = true ∧
        let dLn' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix (t + 1) a' σ)
          (dLn.filter (fun l => !irmIsPivotMatch piv true τL l))
        let dRn' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix (t + 1) a' ξ)
          (dRn.filter (fun l => !irmIsPivotMatch piv false τR l))
        rn.core = some (if dLn'.isEmpty && dRn'.isEmpty then [] else dLn' ++ dRn')) ∧
    (rn.lock = some false → rn.core.isSome = true →
      ∃ dLn, rL = some dLn ∧
        irmClauseRefines dLn (cL.filter (· != ⟨piv, true, τL⟩)) ∧
        rn.core = irmApplyLockClause Φ.qprefix (t + 1) a' σ dLn) ∧
    (rn.lock = some true → rn.core.isSome = true →
      ∃ dRn, rR = some dRn ∧
        irmClauseRefines dRn (cR.filter (· != ⟨piv, false, τR⟩)) ∧
        rn.core = irmApplyLockClause Φ.qprefix (t + 1) a' ξ dRn) := by
  intro a' τL τR rn
  obtain ⟨hξ_can, hσ_can⟩ := irmResolveDomainsOK_cans hdom_ok
  dsimp only at hdK_def
  let dL' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix t a σ)
    (dL.filter (fun l => !irmIsPivotMatch piv true τL l))
  let dR' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ξ)
    (dR.filter (fun l => !irmIsPivotMatch piv false τR l))
  have href_sub_L : ∀ {dLn : IRMClause}, irmClauseRefines dLn dL →
      irmClauseRefines (dLn.filter (fun l => !irmIsPivotMatch piv true τL l))
        (dL.filter (fun l => !irmIsPivotMatch piv true τL l)) := by
    intro dLn href l' hl'
    obtain ⟨hl'_m, hnm'⟩ := List.mem_filter.mp hl'
    obtain ⟨l₀, hl₀, hv, hs, ha⟩ := href l' hl'_m
    refine ⟨l₀, List.mem_filter.mpr ⟨hl₀, ?_⟩, hv, hs, ha⟩
    cases hm0 : irmIsPivotMatch piv true τL l₀ with
    | false => rfl
    | true =>
        have hmt := irmAnnotRefines_trans_pivot hv.symm hs.symm ha hm0
        rw [hmt] at hnm'; cases hnm'
  have href_sub_R : ∀ {dRn : IRMClause}, irmClauseRefines dRn dR →
      irmClauseRefines (dRn.filter (fun l => !irmIsPivotMatch piv false τR l))
        (dR.filter (fun l => !irmIsPivotMatch piv false τR l)) := by
    intro dRn href l' hl'
    obtain ⟨hl'_m, hnm'⟩ := List.mem_filter.mp hl'
    obtain ⟨l₀, hl₀, hv, hs, ha⟩ := href l' hl'_m
    refine ⟨l₀, List.mem_filter.mpr ⟨hl₀, ?_⟩, hv, hs, ha⟩
    cases hm0 : irmIsPivotMatch piv false τR l₀ with
    | false => rfl
    | true =>
        have hmt := irmAnnotRefines_trans_pivot hv.symm hs.symm ha hm0
        rw [hmt] at hnm'; cases hnm'
  have href_dL'_dK : irmClauseRefines dL' dK := by
    intro l' hl'
    by_cases he : dL'.isEmpty && dR'.isEmpty
    · exfalso; have h1 := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp he).1
      rw [h1] at hl'; cases hl'
    · have hef : (dL'.isEmpty && dR'.isEmpty) = false := Bool.eq_false_iff.mpr he
      dsimp only [dL', dR', τL, τR] at hef
      rw [hdK_def]; simp only [hef, Bool.false_eq_true, ↓reduceIte]
      exact ⟨l', List.mem_append_left _ hl', rfl, rfl,
        irmAnnotRefines_refl Φ.wf_prefix
          (irmVarsAbove_instClauseLD Φ.wf_prefix (fun l hl => hvaL l (List.mem_filter.mp hl).1) l' hl').2.2.1⟩
  have href_dR'_dK : irmClauseRefines dR' dK := by
    intro l' hl'
    by_cases he : dL'.isEmpty && dR'.isEmpty
    · exfalso; have h2 := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp he).2
      rw [h2] at hl'; cases hl'
    · have hef : (dL'.isEmpty && dR'.isEmpty) = false := Bool.eq_false_iff.mpr he
      dsimp only [dL', dR', τL, τR] at hef
      rw [hdK_def]; simp only [hef, Bool.false_eq_true, ↓reduceIte]
      exact ⟨l', List.mem_append_right _ hl', rfl, rfl,
        irmAnnotRefines_refl Φ.wf_prefix
          (irmVarsAbove_instClauseLD Φ.wf_prefix (fun l hl => hvaR l (List.mem_filter.mp hl).1) l' hl').2.2.1⟩
  have href_to_dK_L : ∀ {d₁ d₂ : IRMClause}, irmClauseRefines d₁ d₂ → irmClauseRefines d₂ dL' →
      irmClauseRefines d₁ dK := fun h1 h2 =>
    irmClauseRefines_trans (irmClauseRefines_trans h1 h2) href_dL'_dK
  have href_to_dK_R : ∀ {d₁ d₂ : IRMClause}, irmClauseRefines d₁ d₂ → irmClauseRefines d₂ dR' →
      irmClauseRefines d₁ dK := fun h1 h2 =>
    irmClauseRefines_trans (irmClauseRefines_trans h1 h2) href_dR'_dK
  have hlock_L : ∀ dLn, rL = some dLn → ((!dLn.any (irmIsPivotMatch piv true τL)) : Bool) = true →
      let rn0 : IRMStepState := ⟨irmApplyLockClause Φ.qprefix (t + 1) a' σ dLn, some false⟩
      (∀ dRes, rn0.core = some dRes →
        irmVarsAbove Φ.qprefix (t + 1) dRes ∧
        (∀ l ∈ dRes, irmLitMatchesAssign Φ.qprefix (t + 1) a' l = true) ∧
        irmUnivHomog Φ.qprefix (t + 1) dRes ∧ irmClauseRefines dRes c ∧ irmClauseRefines dRes dK) ∧
      (rn0.lock = none → rn0.core.isSome = true → False) ∧
      (rn0.lock = some false → rn0.core.isSome = true →
        ∃ dLn', rL = some dLn' ∧
          irmClauseRefines dLn' (cL.filter (· != ⟨piv, true, τL⟩)) ∧
          rn0.core = irmApplyLockClause Φ.qprefix (t + 1) a' σ dLn') ∧
      (rn0.lock = some true → rn0.core.isSome = true → False) := by
    intro dLn hrL hnom
    have hnom_f : dLn.any (irmIsPivotMatch piv true τL) = false := by
      cases h : dLn.any (irmIsPivotMatch piv true τL)
      · rfl
      · rw [h] at hnom; cases hnom
    obtain ⟨hvaLn, hmLn, hhomLn, hrefLn⟩ := hrL_props dLn hrL
    have href_filt := irmClauseRefines_filter_ne_of_noMatch hrefLn hnom_f
    refine ⟨(fun dRes hdRes => ?_), (fun h => (by cases h)), ?_, (fun h => (by cases h))⟩
    · have hprops := irmApplyLockClause_props Φ.wf_prefix hvaLn hmLn hhomLn href_filt hwfL
        (irmAnnotRefines_irmRestrictExt Φ.wf_prefix (t + 1) a' hσ_can).2
        (fun lc hlc => (hce _).mpr (List.mem_append_left _ (List.mem_map.mpr ⟨lc, hlc, rfl⟩))) hdRes
      have hfilt_eq : dLn.filter (fun l => !irmIsPivotMatch piv true τL l) = dLn := by
        rw [List.filter_eq_self]
        intro l hl
        have hbad : irmIsPivotMatch piv true τL l = false := by
          cases h : irmIsPivotMatch piv true τL l with
          | false => rfl
          | true => have hany := List.any_eq_true.mpr ⟨l, hl, h⟩; rw [hany] at hnom_f; cases hnom_f
        simp [hbad]
      have href_sub := hfilt_eq ▸ href_sub_L (hrefL_par dLn hrL)
      have href_dK := irmApplyLockClause_refines_prev Φ.wf_prefix hlev hσ_can
        (fun l hl => hvaL l (List.mem_filter.mp hl).1) hvaLn href_sub rfl hdRes
      exact ⟨hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2,
        irmClauseRefines_trans href_dK href_dL'_dK⟩
    · intro _ _; exact ⟨dLn, hrL, href_filt, rfl⟩
  have hlock_R : ∀ dRn, rR = some dRn → ((!dRn.any (irmIsPivotMatch piv false τR)) : Bool) = true →
      let rn0 : IRMStepState := ⟨irmApplyLockClause Φ.qprefix (t + 1) a' ξ dRn, some true⟩
      (∀ dRes, rn0.core = some dRes →
        irmVarsAbove Φ.qprefix (t + 1) dRes ∧
        (∀ l ∈ dRes, irmLitMatchesAssign Φ.qprefix (t + 1) a' l = true) ∧
        irmUnivHomog Φ.qprefix (t + 1) dRes ∧ irmClauseRefines dRes c ∧ irmClauseRefines dRes dK) ∧
      (rn0.lock = none → rn0.core.isSome = true → False) ∧
      (rn0.lock = some false → rn0.core.isSome = true → False) ∧
      (rn0.lock = some true → rn0.core.isSome = true →
        ∃ dRn', rR = some dRn' ∧
          irmClauseRefines dRn' (cR.filter (· != ⟨piv, false, τR⟩)) ∧
          rn0.core = irmApplyLockClause Φ.qprefix (t + 1) a' ξ dRn') := by
    intro dRn hrR hnom
    have hnom_f : dRn.any (irmIsPivotMatch piv false τR) = false := by
      cases h : dRn.any (irmIsPivotMatch piv false τR)
      · rfl
      · rw [h] at hnom; cases hnom
    obtain ⟨hvaRn, hmRn, hhomRn, hrefRn⟩ := hrR_props dRn hrR
    have href_filt := irmClauseRefines_filter_ne_of_noMatch hrefRn hnom_f
    refine ⟨(fun dRes hdRes => ?_), (fun h => (by cases h)), (fun h => (by cases h)), ?_⟩
    · have hprops := irmApplyLockClause_props Φ.wf_prefix hvaRn hmRn hhomRn href_filt hwfR
        (irmAnnotRefines_irmRestrictExt Φ.wf_prefix (t + 1) a' hξ_can).2
        (fun lc hlc => (hce _).mpr (List.mem_append_right _ (List.mem_map.mpr ⟨lc, hlc, rfl⟩))) hdRes
      have hfilt_eq : dRn.filter (fun l => !irmIsPivotMatch piv false τR l) = dRn := by
        rw [List.filter_eq_self]
        intro l hl
        have hbad : irmIsPivotMatch piv false τR l = false := by
          cases h : irmIsPivotMatch piv false τR l with
          | false => rfl
          | true => have hany := List.any_eq_true.mpr ⟨l, hl, h⟩; rw [hany] at hnom_f; cases hnom_f
        simp [hbad]
      have href_sub := hfilt_eq ▸ href_sub_R (hrefR_par dRn hrR)
      have href_dK := irmApplyLockClause_refines_prev Φ.wf_prefix hlev hξ_can
        (fun l hl => hvaR l (List.mem_filter.mp hl).1) hvaRn href_sub rfl hdRes
      exact ⟨hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2,
        irmClauseRefines_trans href_dK href_dR'_dK⟩
    · intro _ _; exact ⟨dRn, hrR, href_filt, rfl⟩
  dsimp only [rn, irmUnivUnlockedStep]
  clear rn
  cases hrL : rL with
  | none =>
      cases hrR : rR with
      | none =>
          refine ⟨(fun _ h => (by cases h)), (fun _ h => (by cases h)),
            (fun h => (by cases h)), (fun h => (by cases h))⟩
      | some dRn =>
          cases hR : !(dRn.any (irmIsPivotMatch piv false τR))
          · have hRf := hR; dsimp only [τR] at hRf
            simp only [hRf, Bool.false_eq_true, ↓reduceIte]
            refine ⟨(fun _ h => (by cases h)), (fun _ h => (by cases h)),
              (fun h => (by cases h)), (fun h => (by cases h))⟩
          · have hR_rw := hR; dsimp only [τR] at hR_rw
            simp only [hR_rw, ↓reduceIte]
            have hl := hlock_R dRn hrR hR
            refine ⟨hl.1, (fun h1 h2 => False.elim (hl.2.1 h1 h2)),
              (fun h1 h2 => False.elim (hl.2.2.1 h1 h2)),
              fun _ h2 => by simpa [hrR] using hl.2.2.2 rfl h2⟩
  | some dLn =>
      cases hrR : rR with
      | none =>
          cases hL : !(dLn.any (irmIsPivotMatch piv true τL))
          · have hLf := hL; dsimp only [τL] at hLf
            simp only [hLf, Bool.false_eq_true, ↓reduceIte]
            refine ⟨(fun _ h => (by cases h)), (fun _ h => (by cases h)),
              (fun h => (by cases h)), (fun h => (by cases h))⟩
          · have hL_rw := hL; dsimp only [τL] at hL_rw
            simp only [hL_rw, ↓reduceIte]
            have hl := hlock_L dLn hrL hL
            refine ⟨hl.1, (fun h1 h2 => False.elim (hl.2.1 h1 h2)),
              (fun _ h2 => by simpa [hrL] using hl.2.2.1 rfl h2),
              (fun h1 h2 => False.elim (hl.2.2.2 h1 h2))⟩
      | some dRn =>
          cases hL : !(dLn.any (irmIsPivotMatch piv true τL))
          · have hLf := hL; dsimp only [τL] at hLf
            simp only [hLf, Bool.false_eq_true, ↓reduceIte]
            cases hR : !(dRn.any (irmIsPivotMatch piv false τR))
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hpL_t : dLn.any (irmIsPivotMatch piv true τL) = true := by
                cases h : dLn.any (irmIsPivotMatch piv true τL)
                · simp [h] at hL
                · rfl
              have hpR_t : dRn.any (irmIsPivotMatch piv false τR) = true := by
                cases h : dRn.any (irmIsPivotMatch piv false τR)
                · simp [h] at hR
                · rfl
              obtain ⟨hvaLn, hmLn, hhomLn, hrefLn⟩ := hrL_props dLn hrL
              obtain ⟨hvaRn, hmRn, hhomRn, hrefRn⟩ := hrR_props dRn hrR
              obtain ⟨pL, hpL_m, hpL_match⟩ := List.any_eq_true.mp hpL_t
              obtain ⟨pR, hpR_m, hpR_match⟩ := List.any_eq_true.mp hpR_t
              have ht_piv : t + 1 ≤ levelOf Φ.qprefix piv := by
                have hge := (hvaLn pL hpL_m).2.1
                have hvar : pL.var = piv := by
                  dsimp only [irmIsPivotMatch] at hpL_match
                  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hpL_match).1).1
                rw [hvar] at hge; exact hge
              let subL := dLn.filter (fun l => !irmIsPivotMatch piv true τL l)
              let subR := dRn.filter (fun l => !irmIsPivotMatch piv false τR l)
              let dLn' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix (t + 1) a' σ) subL
              let dRn' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix (t + 1) a' ξ) subR
              cases he : (dLn'.isEmpty && dRn'.isEmpty)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                obtain ⟨hσ_ok, hξ_ok⟩ := irmExt_all_ok_from_pivot Φ.wf_prefix (t := t + 1) (a := a') hdom_ok
                have hallL := irmInstClauseLD_litMatchesAssign Φ.wf_prefix
                  (fun l hl => let h := hvaLn l (List.mem_filter.mp hl).1; ⟨h.1, Nat.zero_le _, h.2.2.1, h.2.2.2⟩)
                  (fun l hl => hmLn l (List.mem_filter.mp hl).1)
                  (hσ_ok pR dRn hpR_match (hmRn pR hpR_m) hpR_m) (d := subL)
                have hallR := irmInstClauseLD_litMatchesAssign Φ.wf_prefix
                  (fun l hl => let h := hvaRn l (List.mem_filter.mp hl).1; ⟨h.1, Nat.zero_le _, h.2.2.1, h.2.2.2⟩)
                  (fun l hl => hmRn l (List.mem_filter.mp hl).1)
                  (hξ_ok pL dLn hpL_match (hmLn pL hpL_m) hpL_m) (d := subR)
                have hall_app : ∀ l ∈ dLn' ++ dRn', irmLitMatchesAssign Φ.qprefix (t + 1) a' l = true := by
                  intro l hl; rcases List.mem_append.mp hl with hl1 | hl2
                  · exact hallL l hl1
                  · exact hallR l hl2
                have hfilt_app : (dLn' ++ dRn').filter (irmLitMatchesAssign Φ.qprefix (t + 1) a') =
                    dLn' ++ dRn' := List.filter_eq_self.mpr hall_app
                have hne_app : (dLn' ++ dRn').isEmpty = false := by
                  rw [List.isEmpty_eq_false_iff_exists_mem]
                  by_cases he1 : dLn'.isEmpty = false
                  · obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil dLn' (fun h => by simp [h] at he1)
                    exact ⟨l, List.mem_append_left _ hl⟩
                  · have h1t : dLn'.isEmpty = true := by
                      cases h : dLn'.isEmpty
                      · exfalso; exact he1 h
                      · rfl
                    have h2f : dRn'.isEmpty = false := by
                      cases h : dRn'.isEmpty
                      · rfl
                      · simp [h1t, h] at he
                    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil dRn' (fun h => by simp [h] at h2f)
                    exact ⟨l, List.mem_append_right _ hl⟩
                have hfilt_rw := hfilt_app; have hne_rw := hne_app
                dsimp only [dLn', dRn', subL, subR, τL, τR] at hfilt_rw hne_rw
                rw [hfilt_rw, hne_rw]; simp only [Bool.false_eq_true, ↓reduceIte]
                refine ⟨(fun dRes hdRes => ?_), (fun _ _ => ?_), (fun h => (by cases h)), (fun h => (by cases h))⟩
                · injection hdRes with heq; subst heq
                  have hva_app : irmVarsAbove Φ.qprefix (t + 1) (dLn' ++ dRn') := by
                    intro l hl; rcases List.mem_append.mp hl with hl1 | hl2
                    · exact irmVarsAbove_instClauseLD Φ.wf_prefix
                        (fun l0 hl0 => hvaLn l0 (List.mem_filter.mp hl0).1) l hl1
                    · exact irmVarsAbove_instClauseLD Φ.wf_prefix
                        (fun l0 hl0 => hvaRn l0 (List.mem_filter.mp hl0).1) l hl2
                  have hσ_dom : ∀ u, (irmLookup (irmRestrictExt Φ.qprefix (t + 1) a' σ) u).isSome = true ↔
                      (irmLookup σ u).isSome = true := by
                    intro u; rw [irmLookup_irmRestrictExt]; cases irmLookup σ u <;> simp
                  have hξ_dom : ∀ u, (irmLookup (irmRestrictExt Φ.qprefix (t + 1) a' ξ) u).isSome = true ↔
                      (irmLookup ξ u).isSome = true := by
                    intro u; rw [irmLookup_irmRestrictExt]; cases irmLookup ξ u <;> simp
                  have hhom_app := irmUnivHomog_resolve_append Φ.wf_prefix
                    (subL := subL) (subR := subR)
                    (fun l hl => (List.mem_filter.mp hl).1)
                    (fun l hl => (List.mem_filter.mp hl).1)
                    hvaLn hvaRn hhomLn hhomRn ⟨pL, hpL_m, hpL_match⟩ ⟨pR, hpR_m, hpR_match⟩
                    hσ_dom hξ_dom ht_piv
                  have href_c : irmClauseRefines (dLn' ++ dRn') c := by
                    have hfilt_L : irmClauseRefines subL (cL.filter (· != ⟨piv, true, τL⟩)) := by
                      intro l hl; obtain ⟨hl_m, hnm⟩ := List.mem_filter.mp hl
                      obtain ⟨lc, hlc, hv, hs, ha⟩ := hrefLn l hl_m
                      refine ⟨lc, List.mem_filter.mpr ⟨hlc, bne_iff_ne.mpr fun hbad => ?_⟩, hv, hs, ha⟩
                      subst hbad
                      have hpm : irmIsPivotMatch piv true τL l = true := by
                        dsimp only [irmIsPivotMatch]; simp [hv.symm, hs.symm, ha]
                      rw [hpm] at hnm; cases hnm
                    have hfilt_R : irmClauseRefines subR (cR.filter (· != ⟨piv, false, τR⟩)) := by
                      intro l hl; obtain ⟨hl_m, hnm⟩ := List.mem_filter.mp hl
                      obtain ⟨lc, hlc, hv, hs, ha⟩ := hrefRn l hl_m
                      refine ⟨lc, List.mem_filter.mpr ⟨hlc, bne_iff_ne.mpr fun hbad => ?_⟩, hv, hs, ha⟩
                      subst hbad
                      have hpm : irmIsPivotMatch piv false τR l = true := by
                        dsimp only [irmIsPivotMatch]; simp [hv.symm, hs.symm, ha]
                      rw [hpm] at hnm; cases hnm
                    have href_iL := irmClauseRefines_instLD Φ.wf_prefix
                      (fun l hl => let h := hvaLn l (List.mem_filter.mp hl).1; ⟨h.1, Nat.zero_le _, h.2.2.1, h.2.2.2⟩)
                      (fun lc hlc => let h := irmClauseWF_props hwfL lc (List.mem_filter.mp hlc).1
                        ⟨h.1, Nat.zero_le _, h.2, irmCanonAnnot_of_canon Φ.wf_prefix h.2⟩)
                      hfilt_L (irmAnnotRefines_irmRestrictExt Φ.wf_prefix (t + 1) a' hσ_can).2
                    have href_iR := irmClauseRefines_instLD Φ.wf_prefix
                      (fun l hl => let h := hvaRn l (List.mem_filter.mp hl).1; ⟨h.1, Nat.zero_le _, h.2.2.1, h.2.2.2⟩)
                      (fun lc hlc => let h := irmClauseWF_props hwfR lc (List.mem_filter.mp hlc).1
                        ⟨h.1, Nat.zero_le _, h.2, irmCanonAnnot_of_canon Φ.wf_prefix h.2⟩)
                      hfilt_R (irmAnnotRefines_irmRestrictExt Φ.wf_prefix (t + 1) a' hξ_can).2
                    intro l hl; rcases List.mem_append.mp hl with hl1 | hl2
                    · obtain ⟨lc, hlc, hv, hs, ha⟩ := href_iL l hl1
                      exact ⟨lc, (hce lc).mpr (List.mem_append_left _ hlc), hv, hs, ha⟩
                    · obtain ⟨lc, hlc, hv, hs, ha⟩ := href_iR l hl2
                      exact ⟨lc, (hce lc).mpr (List.mem_append_right _ hlc), hv, hs, ha⟩
                  have href_prev_L := irmClauseRefines_instLD Φ.wf_prefix
                    (fun l hl => let h := hvaLn l (List.mem_filter.mp hl).1; ⟨h.1, Nat.zero_le _, h.2.2.1, h.2.2.2⟩)
                    (fun l hl => let h := hvaL l (List.mem_filter.mp hl).1; ⟨h.1, Nat.zero_le _, h.2.2.1, h.2.2.2⟩)
                    (href_sub_L (hrefL_par dLn hrL))
                    (irmAnnotRefines_irmRestrictExt_step hlev Φ.wf_prefix a b hσ_can)
                  have href_prev_R := irmClauseRefines_instLD Φ.wf_prefix
                    (fun l hl => let h := hvaRn l (List.mem_filter.mp hl).1; ⟨h.1, Nat.zero_le _, h.2.2.1, h.2.2.2⟩)
                    (fun l hl => let h := hvaR l (List.mem_filter.mp hl).1; ⟨h.1, Nat.zero_le _, h.2.2.1, h.2.2.2⟩)
                    (href_sub_R (hrefR_par dRn hrR))
                    (irmAnnotRefines_irmRestrictExt_step hlev Φ.wf_prefix a b hξ_can)
                  have href_dK : irmClauseRefines (dLn' ++ dRn') dK := by
                    intro l hl; rcases List.mem_append.mp hl with hl1 | hl2
                    · exact href_to_dK_L (fun _ h => ⟨_, h, rfl, rfl, irmAnnotRefines_refl Φ.wf_prefix
                        (hva_app _ (List.mem_append_left _ h)).2.2.1⟩) href_prev_L l hl1
                    · exact href_to_dK_R (fun _ h => ⟨_, h, rfl, rfl, irmAnnotRefines_refl Φ.wf_prefix
                        (hva_app _ (List.mem_append_right _ h)).2.2.1⟩) href_prev_R l hl2
                  exact ⟨hva_app, hall_app, hhom_app, href_c, href_dK⟩
                · have he_f : (dLn'.isEmpty && dRn'.isEmpty) = false := he
                  dsimp only [dLn', dRn', subL, subR, τL, τR] at he_f
                  exact ⟨ht_piv, dLn, dRn, rfl, rfl, hpL_t, hpR_t, by rw [he_f]; rfl⟩
              · simp only [↓reduceIte]
                refine ⟨(fun dRes hdRes => ?_), (fun _ _ => ?_), (fun h => (by cases h)), (fun h => (by cases h))⟩
                · injection hdRes with heq; subst heq
                  exact ⟨(fun _ h => (by cases h)), (fun _ h => (by cases h)),
                    (fun _ _ _ => Or.inr (fun _ h => (by cases h))),
                    (fun _ h => (by cases h)), (fun _ h => (by cases h))⟩
                · have he_t : (dLn'.isEmpty && dRn'.isEmpty) = true := he
                  dsimp only [dLn', dRn', subL, subR, τL, τR] at he_t
                  exact ⟨ht_piv, dLn, dRn, rfl, rfl, hpL_t, hpR_t, by rw [he_t]; rfl⟩
            · simp only [↓reduceIte]
              have hl := hlock_R dRn hrR hR
              refine ⟨hl.1, (fun h1 h2 => False.elim (hl.2.1 h1 h2)),
                (fun h1 h2 => False.elim (hl.2.2.1 h1 h2)),
                fun _ h2 => by simpa [hrR] using hl.2.2.2 rfl h2⟩
          · have hL_rw := hL; dsimp only [τL] at hL_rw
            simp only [hL_rw, ↓reduceIte]
            have hl := hlock_L dLn hrL hL
            refine ⟨hl.1, (fun h1 h2 => False.elim (hl.2.1 h1 h2)),
              (fun _ h2 => by simpa [hrL] using hl.2.2.1 rfl h2),
              (fun h1 h2 => False.elim (hl.2.2.2 h1 h2))⟩

/-- Universal round restriction lemma for unlocked `.resolve` steps (`piv ≠ v₀`). -/
theorem irmUniv_resolve_unlocked {Φ : PCNF} {t v₀ piv : Nat}
    (hv₀_mem : v₀ ∈ prefixVars Φ.qprefix) (hlev : levelOf Φ.qprefix v₀ = t)
    (huv : isUnivVar Φ.qprefix v₀ = true) (hex_piv : isExistVar Φ.qprefix piv = true)
    {a : QAssign} {τ : List (Nat × Bool)} {ξ σ : List (Nat × LDPol)}
    {cL cR c : IRMClause} {p : IRMStepState} {dL dR dK : IRMClause}
    {rLF rLT rRF rRT : Option IRMClause}
    (hdom_ok : irmResolveDomainsOK Φ.qprefix piv τ ξ σ = true)
    (hwfL : irmClauseWF Φ.qprefix cL = true) (hwfR : irmClauseWF Φ.qprefix cR = true)
    (hce : ∀ l, l ∈ c ↔
      l ∈ (irmInstClauseLD Φ.qprefix σ
             (cL.filter (· != ⟨piv, true, irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ ξ)⟩)) ++
           irmInstClauseLD Φ.qprefix ξ
             (cR.filter (· != ⟨piv, false, irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ σ)⟩))))
    (hvaL : irmVarsAbove Φ.qprefix t dL) (_hmL : ∀ l ∈ dL, irmLitMatchesAssign Φ.qprefix t a l = true)
    (_hhomL : irmUnivHomog Φ.qprefix t dL) (_hrefL : irmClauseRefines dL cL)
    (hvaR : irmVarsAbove Φ.qprefix t dR) (_hmR : ∀ l ∈ dR, irmLitMatchesAssign Φ.qprefix t a l = true)
    (_hhomR : irmUnivHomog Φ.qprefix t dR) (_hrefR : irmClauseRefines dR cR)
    (hpiv_L : dL.any (irmIsPivotMatch piv true (irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ ξ))) = true)
    (hpiv_R : dR.any (irmIsPivotMatch piv false (irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ σ))) = true)
    (hmK : ∀ l ∈ dK, irmLitMatchesAssign Φ.qprefix t a l = true)
    (hdK_def :
      let τL := irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ ξ)
      let τR := irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ σ)
      let dL' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix t a σ)
        (dL.filter (fun l => !irmIsPivotMatch piv true τL l))
      let dR' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ξ)
        (dR.filter (fun l => !irmIsPivotMatch piv false τR l))
      dK = if dL'.isEmpty && dR'.isEmpty then [] else dL' ++ dR')
    (_hp_core : p.core = some dK) (_hp_lock : p.lock = none)
    (hrL_props : ∀ b : Bool, ∀ dLn, (if b then rLT else rLF) = some dLn →
      irmVarsAbove Φ.qprefix (t + 1) dLn ∧
      (∀ l ∈ dLn, irmLitMatchesAssign Φ.qprefix (t + 1) (updateAssign a v₀ b) l = true) ∧
      irmUnivHomog Φ.qprefix (t + 1) dLn ∧ irmClauseRefines dLn cL)
    (hrR_props : ∀ b : Bool, ∀ dRn, (if b then rRT else rRF) = some dRn →
      irmVarsAbove Φ.qprefix (t + 1) dRn ∧
      (∀ l ∈ dRn, irmLitMatchesAssign Φ.qprefix (t + 1) (updateAssign a v₀ b) l = true) ∧
      irmUnivHomog Φ.qprefix (t + 1) dRn ∧ irmClauseRefines dRn cR)
    (hrefL_par : ∀ b : Bool, ∀ dLn, (if b then rLT else rLF) = some dLn → irmClauseRefines dLn dL)
    (hrefR_par : ∀ b : Bool, ∀ dRn, (if b then rRT else rRF) = some dRn → irmClauseRefines dRn dR)
    (hcellL : irmUnivCellProp v₀ dL rLF rLT) (hcellR : irmUnivCellProp v₀ dR rRF rRT) :
    let τL := irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ ξ)
    let τR := irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ σ)
    let stepFn := fun (b : Bool) (rL rR : Option IRMClause) =>
      irmUnivUnlockedStep Φ.qprefix (t + 1) (updateAssign a v₀ b) piv τ ξ σ rL rR
    (∀ b : Bool,
      let a' := updateAssign a v₀ b
      let rn := stepFn b (if b then rLT else rLF) (if b then rRT else rRF)
      (∀ dRes, rn.core = some dRes →
        irmVarsAbove Φ.qprefix (t + 1) dRes ∧
        (∀ l ∈ dRes, irmLitMatchesAssign Φ.qprefix (t + 1) a' l = true) ∧
        irmUnivHomog Φ.qprefix (t + 1) dRes ∧ irmClauseRefines dRes c ∧ irmClauseRefines dRes dK) ∧
      (rn.lock = none → rn.core.isSome = true →
        t + 1 ≤ levelOf Φ.qprefix piv ∧
        ∃ dLn dRn, (if b then rLT else rLF) = some dLn ∧ (if b then rRT else rRF) = some dRn ∧
          dLn.any (irmIsPivotMatch piv true τL) = true ∧
          dRn.any (irmIsPivotMatch piv false τR) = true ∧
          let dLn' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix (t + 1) a' σ)
            (dLn.filter (fun l => !irmIsPivotMatch piv true τL l))
          let dRn' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix (t + 1) a' ξ)
            (dRn.filter (fun l => !irmIsPivotMatch piv false τR l))
          rn.core = some (if dLn'.isEmpty && dRn'.isEmpty then [] else dLn' ++ dRn')) ∧
      (rn.lock = some false → rn.core.isSome = true →
        ∃ dLn, (if b then rLT else rLF) = some dLn ∧
          irmClauseRefines dLn (cL.filter (· != ⟨piv, true, τL⟩)) ∧
          rn.core = irmApplyLockClause Φ.qprefix (t + 1) a' σ dLn) ∧
      (rn.lock = some true → rn.core.isSome = true →
        ∃ dRn, (if b then rRT else rRF) = some dRn ∧
          irmClauseRefines dRn (cR.filter (· != ⟨piv, false, τR⟩)) ∧
          rn.core = irmApplyLockClause Φ.qprefix (t + 1) a' ξ dRn)) ∧
    irmUnivCellProp v₀ dK (stepFn false rLF rRF).core (stepFn true rLT rRT).core := by
  intro τL τR stepFn
  have hb := fun b : Bool => irmUniv_unlocked_step_b hlev huv hex_piv hdom_ok hwfL hwfR hce
    hvaL hvaR hmK hdK_def (hrL_props b) (hrR_props b) (hrefL_par b) (hrefR_par b)
  refine ⟨hb, ?_⟩
  obtain ⟨hξ_can, hσ_can⟩ := irmResolveDomainsOK_cans hdom_ok
  obtain ⟨hdisj_τ, hdisj_ξ⟩ := irmResolveDomainsOK_disj hdom_ok
  obtain ⟨pL, hpL_m, hpL_match⟩ := List.any_eq_true.mp hpiv_L
  obtain ⟨pR, hpR_m, hpR_match⟩ := List.any_eq_true.mp hpiv_R
  have hlt_piv_v₀ : levelOf Φ.qprefix v₀ < levelOf Φ.qprefix piv := by
    have hge := (hvaL pL hpL_m).2.1
    have hvp : pL.var = piv := by
      dsimp only [irmIsPivotMatch] at hpL_match
      exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hpL_match).1).1
    have hne : piv ≠ v₀ := fun h => by
      rw [h] at hex_piv; cases hq : quantOf Φ.qprefix v₀ with
      | none => simp [isExistVar, hq] at hex_piv
      | some q => cases q <;> simp [isUnivVar, isExistVar, hq] at huv hex_piv
    have hnet : levelOf Φ.qprefix piv ≠ t := fun h =>
      hne (levelOf_inj_of_nodup Φ.wf_prefix (mem_vars_of_isExistVar hex_piv) hv₀_mem (h.trans hlev.symm))
    rw [hvp] at hge; omega
  have hpL_ref : irmAnnotRefines pL.annot τL = true :=
    (Bool.and_eq_true_iff.mp (by dsimp only [irmIsPivotMatch] at hpL_match; exact hpL_match)).2
  have hpR_ref : irmAnnotRefines pR.annot τR = true :=
    (Bool.and_eq_true_iff.mp (by dsimp only [irmIsPivotMatch] at hpR_match; exact hpR_match)).2
  have hcan_τL : τL = irmCanonAnnot Φ.qprefix piv τL := (irmCanonAnnot_idem' Φ.wf_prefix piv _).symm
  have hcan_τR : τR = irmCanonAnnot Φ.qprefix piv τR := (irmCanonAnnot_idem' Φ.wf_prefix piv _).symm
  have hlkp_τL : irmLookup τL v₀ = irmLookup (irmBoolAnnot τ ++ ξ) v₀ := by
    dsimp only [τL]; rw [irmLookup_irmCanonAnnot' Φ.wf_prefix]
    simp [huv, hlt_piv_v₀]
  have hlkp_τR : irmLookup τR v₀ = irmLookup (irmBoolAnnot τ ++ σ) v₀ := by
    dsimp only [τR]; rw [irmLookup_irmCanonAnnot' Φ.wf_prefix]
    simp [huv, hlt_piv_v₀]
  have hdom_pL : (irmLookup pL.annot v₀).isSome = true ↔ (irmLookup τL v₀).isSome = true :=
    irmAnnotRefines_dom_iff Φ.wf_prefix hpL_ref (hvaL pL hpL_m).2.2.1 hcan_τL v₀
  have hdom_pR : (irmLookup pR.annot v₀).isSome = true ↔ (irmLookup τR v₀).isSome = true :=
    irmAnnotRefines_dom_iff Φ.wf_prefix hpR_ref (hvaR pR hpR_m).2.2.1 hcan_τR v₀
  have hlkp_inst : ∀ (ext : List (Nat × LDPol)) (l₀ : IRMLit),
      isExistVar Φ.qprefix l₀.var = true → t ≤ levelOf Φ.qprefix l₀.var →
      irmLookup (irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ext) l₀).annot v₀ =
        match irmLookup l₀.annot v₀ with | some q => some q | none => irmLookup ext v₀ := by
    intro ext l₀ hex0 hge0
    have hne : l₀.var ≠ v₀ := fun h => by
      rw [h] at hex0; cases hq : quantOf Φ.qprefix v₀ with
      | none => simp [isExistVar, hq] at hex0
      | some q => cases q <;> simp [isUnivVar, isExistVar, hq] at huv hex0
    have hnet : levelOf Φ.qprefix l₀.var ≠ t := fun h =>
      hne (levelOf_inj_of_nodup Φ.wf_prefix (mem_vars_of_isExistVar hex0) hv₀_mem (h.trans hlev.symm))
    dsimp only [irmInstLitLD]
    rw [irmLookup_irmInstAnnotLD_eq Φ.wf_prefix]
    simp only [huv, decide_eq_true (show levelOf Φ.qprefix v₀ < levelOf Φ.qprefix l₀.var by omega),
      Bool.and_self, ↓reduceIte, irmLookup_irmRestrictExt, show ¬(levelOf Φ.qprefix v₀ < t) by omega]
    cases irmLookup l₀.annot v₀ <;> cases irmLookup ext v₀ <;> rfl
  dsimp only at hdK_def
  let dL' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix t a σ)
    (dL.filter (fun l => !irmIsPivotMatch piv true τL l))
  let dR' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ξ)
    (dR.filter (fun l => !irmIsPivotMatch piv false τR l))
  have hm_prev_L : ∀ l₀ ∈ dL.filter (fun l => !irmIsPivotMatch piv true τL l),
      irmLitMatchesAssign Φ.qprefix t a
        (irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a σ) l₀) = true := by
    intro l₀ hl₀
    have hl_in : irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a σ) l₀ ∈ dL' :=
      List.mem_map.mpr ⟨l₀, hl₀, rfl⟩
    have hne_em : (dL'.isEmpty && dR'.isEmpty) = false := by
      have hne1 : dL'.isEmpty = false := List.isEmpty_eq_false_iff_exists_mem.mpr ⟨_, hl_in⟩
      simp [hne1]
    dsimp only [dL', dR', τL, τR] at hne_em
    apply hmK
    rw [hdK_def]; simp only [hne_em, Bool.false_eq_true, ↓reduceIte]
    exact List.mem_append_left _ hl_in
  have hm_prev_R : ∀ l₀ ∈ dR.filter (fun l => !irmIsPivotMatch piv false τR l),
      irmLitMatchesAssign Φ.qprefix t a
        (irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ξ) l₀) = true := by
    intro l₀ hl₀
    have hl_in : irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ξ) l₀ ∈ dR' :=
      List.mem_map.mpr ⟨l₀, hl₀, rfl⟩
    have hne_em : (dL'.isEmpty && dR'.isEmpty) = false := by
      have hne2 : dR'.isEmpty = false := List.isEmpty_eq_false_iff_exists_mem.mpr ⟨_, hl_in⟩
      simp [hne2]
    dsimp only [dL', dR', τL, τR] at hne_em
    apply hmK
    rw [hdK_def]; simp only [hne_em, Bool.false_eq_true, ↓reduceIte]
    exact List.mem_append_right _ hl_in
  have hboth_some : ∀ (b : Bool) (dLn dRn : IRMClause),
      (if b then rLT else rLF) = some dLn → (if b then rRT else rRF) = some dRn →
      (∀ l' ∈ dLn, irmLookup l'.annot v₀ = none → ∀ q, irmLookup σ v₀ = some q → irmMatchPol q b = true) →
      (∀ l' ∈ dRn, irmLookup l'.annot v₀ = none → ∀ q, irmLookup ξ v₀ = some q → irmMatchPol q b = true) →
      ∃ dRes, (if b then (stepFn true rLT rRT).core else (stepFn false rLF rRF).core) = some dRes ∧
        irmClauseRefines dRes dK := by
    intro b dLn dRn hrLn hrRn hnoneL hnoneR
    obtain ⟨hvaLn, hmLn, _⟩ := hrL_props b dLn hrLn
    obtain ⟨hvaRn, hmRn, _⟩ := hrR_props b dRn hrRn
    have hrefLn_p := hrefL_par b dLn hrLn
    have hrefRn_p := hrefR_par b dRn hrRn
    have href_subL : irmClauseRefines (dLn.filter (fun l => !irmIsPivotMatch piv true τL l))
        (dL.filter (fun l => !irmIsPivotMatch piv true τL l)) := by
      intro l' hl'; obtain ⟨hl'_m, hnm'⟩ := List.mem_filter.mp hl'
      obtain ⟨l₀, hl₀, hv, hs, ha⟩ := hrefLn_p l' hl'_m
      refine ⟨l₀, List.mem_filter.mpr ⟨hl₀, ?_⟩, hv, hs, ha⟩
      cases hm0 : irmIsPivotMatch piv true τL l₀ with
      | false => rfl
      | true => rw [irmAnnotRefines_trans_pivot hv.symm hs.symm ha hm0] at hnm'; cases hnm'
    have href_subR : irmClauseRefines (dRn.filter (fun l => !irmIsPivotMatch piv false τR l))
        (dR.filter (fun l => !irmIsPivotMatch piv false τR l)) := by
      intro l' hl'; obtain ⟨hl'_m, hnm'⟩ := List.mem_filter.mp hl'
      obtain ⟨l₀, hl₀, hv, hs, ha⟩ := hrefRn_p l' hl'_m
      refine ⟨l₀, List.mem_filter.mpr ⟨hl₀, ?_⟩, hv, hs, ha⟩
      cases hm0 : irmIsPivotMatch piv false τR l₀ with
      | false => rfl
      | true => rw [irmAnnotRefines_trans_pivot hv.symm hs.symm ha hm0] at hnm'; cases hnm'
    by_cases hL : (!(dLn.any (irmIsPivotMatch piv true τL))) = true
    · have hnom_f : dLn.any (irmIsPivotMatch piv true τL) = false := by
        cases h : dLn.any (irmIsPivotMatch piv true τL)
        · rfl
        · rw [h] at hL; cases hL
      have hfilt_eq : dLn.filter (fun l => !irmIsPivotMatch piv true τL l) = dLn := by
        rw [List.filter_eq_self]; intro l hl
        cases h : irmIsPivotMatch piv true τL l with
        | false => simp
        | true => rw [List.any_eq_true.mpr ⟨l, hl, h⟩] at hnom_f; cases hnom_f
      obtain ⟨dRes, hdRes, _⟩ := irmApplyLockClause_some_of_ok Φ.wf_prefix hv₀_mem hlev
        (fun l hl => hvaL l (List.mem_filter.mp hl).1) hvaLn hmLn
        (hfilt_eq ▸ href_subL) hm_prev_L hnoneL
      have hL_rw := hL; dsimp only [τL] at hL_rw
      have hsc : (if b then (stepFn true rLT rRT).core else (stepFn false rLF rRF).core) = some dRes := by
        cases hb₀ : b
        · rw [hb₀] at hrLn hrRn hdRes
          have hLF : rLF = some dLn := by simpa using hrLn
          have hRF : rRF = some dRn := by simpa using hrRn
          simp only [Bool.false_eq_true, stepFn, irmUnivUnlockedStep, hLF, hRF, hL_rw, ↓reduceIte, hdRes]
        · rw [hb₀] at hrLn hrRn hdRes
          have hLT : rLT = some dLn := by simpa using hrLn
          have hRT : rRT = some dRn := by simpa using hrRn
          simp only [stepFn, irmUnivUnlockedStep, hLT, hRT, hL_rw, ↓reduceIte, hdRes]
      refine ⟨dRes, hsc, ((hb b).1 dRes ?_).2.2.2.2⟩
      cases hb₀ : b <;> simpa [hb₀, stepFn] using hsc
    · have hLf : (!(dLn.any (irmIsPivotMatch piv true τL))) = false := Bool.eq_false_iff.mpr hL
      by_cases hR : (!(dRn.any (irmIsPivotMatch piv false τR))) = true
      · have hnom_f : dRn.any (irmIsPivotMatch piv false τR) = false := by
          cases h : dRn.any (irmIsPivotMatch piv false τR)
          · rfl
          · rw [h] at hR; cases hR
        have hfilt_eq : dRn.filter (fun l => !irmIsPivotMatch piv false τR l) = dRn := by
          rw [List.filter_eq_self]; intro l hl
          cases h : irmIsPivotMatch piv false τR l with
          | false => simp
          | true => rw [List.any_eq_true.mpr ⟨l, hl, h⟩] at hnom_f; cases hnom_f
        obtain ⟨dRes, hdRes, _⟩ := irmApplyLockClause_some_of_ok Φ.wf_prefix hv₀_mem hlev
          (fun l hl => hvaR l (List.mem_filter.mp hl).1) hvaRn hmRn
          (hfilt_eq ▸ href_subR) hm_prev_R hnoneR
        have hLf_rw := hLf; have hR_rw := hR; dsimp only [τL, τR] at hLf_rw hR_rw
        have hsc : (if b then (stepFn true rLT rRT).core else (stepFn false rLF rRF).core) = some dRes := by
          cases hb₀ : b
          · rw [hb₀] at hrLn hrRn hdRes
            have hLF : rLF = some dLn := by simpa using hrLn
            have hRF : rRF = some dRn := by simpa using hrRn
            simp only [stepFn, irmUnivUnlockedStep, hLF, hRF, hLf_rw, hR_rw, Bool.false_eq_true, ↓reduceIte, hdRes]
          · rw [hb₀] at hrLn hrRn hdRes
            have hLT : rLT = some dLn := by simpa using hrLn
            have hRT : rRT = some dRn := by simpa using hrRn
            simp only [stepFn, irmUnivUnlockedStep, hLT, hRT, hLf_rw, hR_rw, Bool.false_eq_true, ↓reduceIte, hdRes]
        refine ⟨dRes, hsc, ((hb b).1 dRes ?_).2.2.2.2⟩
        cases hb₀ : b <;> simpa [hb₀, stepFn] using hsc
      · have hRf : (!(dRn.any (irmIsPivotMatch piv false τR))) = false := Bool.eq_false_iff.mpr hR
        have hLf_rw := hLf; have hRf_rw := hRf; dsimp only [τL, τR] at hLf_rw hRf_rw
        have hpL_t : dLn.any (irmIsPivotMatch piv true τL) = true := by
          cases h : dLn.any (irmIsPivotMatch piv true τL)
          · simp [h] at hLf
          · rfl
        have hpR_t : dRn.any (irmIsPivotMatch piv false τR) = true := by
          cases h : dRn.any (irmIsPivotMatch piv false τR)
          · simp [h] at hRf
          · rfl
        obtain ⟨pL', hpL'_m, hpL'_match⟩ := List.any_eq_true.mp hpL_t
        obtain ⟨pR', hpR'_m, hpR'_match⟩ := List.any_eq_true.mp hpR_t
        let dLn' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix (t + 1) (updateAssign a v₀ b) σ)
          (dLn.filter (fun l => !irmIsPivotMatch piv true τL l))
        let dRn' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix (t + 1) (updateAssign a v₀ b) ξ)
          (dRn.filter (fun l => !irmIsPivotMatch piv false τR l))
        by_cases he : dLn'.isEmpty && dRn'.isEmpty
        · have hsc : (if b then (stepFn true rLT rRT).core else (stepFn false rLF rRF).core) = some [] := by
            cases hb₀ : b
            · rw [hb₀] at hrLn hrRn
              have hLF : rLF = some dLn := by simpa using hrLn
              have hRF : rRF = some dRn := by simpa using hrRn
              simp only [Bool.false_eq_true, ↓reduceIte, stepFn, irmUnivUnlockedStep, hLF, hRF, hLf_rw, hRf_rw]
              have he0 : _ := he; dsimp only [dLn', dRn', τL, τR] at he0; rw [hb₀] at he0; simp [he0]
            · rw [hb₀] at hrLn hrRn
              have hLT : rLT = some dLn := by simpa using hrLn
              have hRT : rRT = some dRn := by simpa using hrRn
              simp only [↓reduceIte, stepFn, irmUnivUnlockedStep, hLT, hRT, hLf_rw, hRf_rw]
              have he0 : _ := he; dsimp only [dLn', dRn', τL, τR] at he0; rw [hb₀] at he0; simp [he0]
          exact ⟨[], hsc, fun _ h => (by cases h)⟩
        · have hef : (dLn'.isEmpty && dRn'.isEmpty) = false := Bool.eq_false_iff.mpr he
          obtain ⟨hσ_ok, hξ_ok⟩ := irmExt_all_ok_from_pivot Φ.wf_prefix (t := t + 1)
            (a := updateAssign a v₀ b) hdom_ok
          have hallL := irmInstClauseLD_litMatchesAssign Φ.wf_prefix
            (fun l hl => let h := hvaLn l (List.mem_filter.mp hl).1; ⟨h.1, Nat.zero_le _, h.2.2.1, h.2.2.2⟩)
            (fun l hl => hmLn l (List.mem_filter.mp hl).1)
            (hσ_ok pR' dRn hpR'_match (hmRn pR' hpR'_m) hpR'_m)
            (d := dLn.filter (fun l => !irmIsPivotMatch piv true τL l))
          have hallR := irmInstClauseLD_litMatchesAssign Φ.wf_prefix
            (fun l hl => let h := hvaRn l (List.mem_filter.mp hl).1; ⟨h.1, Nat.zero_le _, h.2.2.1, h.2.2.2⟩)
            (fun l hl => hmRn l (List.mem_filter.mp hl).1)
            (hξ_ok pL' dLn hpL'_match (hmLn pL' hpL'_m) hpL'_m)
            (d := dRn.filter (fun l => !irmIsPivotMatch piv false τR l))
          have hfilt_app : (dLn' ++ dRn').filter (irmLitMatchesAssign Φ.qprefix (t + 1) (updateAssign a v₀ b)) =
              dLn' ++ dRn' := by
            rw [List.filter_eq_self]; intro l hl
            rcases List.mem_append.mp hl with hl1 | hl2 <;> [exact hallL l hl1; exact hallR l hl2]
          have hne_app : (dLn' ++ dRn').isEmpty = false := by
            rw [List.isEmpty_eq_false_iff_exists_mem]
            by_cases he1 : dLn'.isEmpty = false
            · obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil dLn' (fun h => by simp [h] at he1)
              exact ⟨l, List.mem_append_left _ hl⟩
            · have h1t : dLn'.isEmpty = true := by
                cases h : dLn'.isEmpty
                · exfalso; exact he1 h
                · rfl
              have h2f : dRn'.isEmpty = false := by
                cases h : dRn'.isEmpty
                · rfl
                · simp [h1t, h] at hef
              obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil dRn' (fun h => by simp [h] at h2f)
              exact ⟨l, List.mem_append_right _ hl⟩
          have hsc : (if b then (stepFn true rLT rRT).core else (stepFn false rLF rRF).core) =
              some (dLn' ++ dRn') := by
            cases hb₀ : b
            · rw [hb₀] at hrLn hrRn
              have hLF : rLF = some dLn := by simpa using hrLn
              have hRF : rRF = some dRn := by simpa using hrRn
              simp only [stepFn, irmUnivUnlockedStep, hLF, hRF, hLf_rw, hRf_rw, Bool.false_eq_true, ↓reduceIte]
              have hef0 := hef; have hfa0 := hfilt_app; have hne0 := hne_app
              dsimp only [dLn', dRn', τL, τR] at hef0 hfa0 hne0
              rw [hb₀] at hef0 hfa0 hne0
              simp only [hef0, hfa0, hne0, Bool.false_eq_true, ↓reduceIte]
              dsimp only [dLn', dRn']; rw [hb₀]
            · rw [hb₀] at hrLn hrRn
              have hLT : rLT = some dLn := by simpa using hrLn
              have hRT : rRT = some dRn := by simpa using hrRn
              simp only [stepFn, irmUnivUnlockedStep, hLT, hRT, hLf_rw, hRf_rw, Bool.false_eq_true, ↓reduceIte]
              have hef0 := hef; have hfa0 := hfilt_app; have hne0 := hne_app
              dsimp only [dLn', dRn', τL, τR] at hef0 hfa0 hne0
              rw [hb₀] at hef0 hfa0 hne0
              simp only [hef0, hfa0, hne0, Bool.false_eq_true, ↓reduceIte]
              dsimp only [dLn', dRn']; rw [hb₀]
          refine ⟨dLn' ++ dRn', hsc, ((hb b).1 (dLn' ++ dRn') ?_).2.2.2.2⟩
          cases hb₀ : b <;> simpa [hb₀, stepFn] using hsc
  have hp_match_pol : ∀ {pP : IRMLit} {τP : List (Nat × LDPol)} {q : LDPol} {b₀ : Bool},
      pP.annot = irmCanonAnnot Φ.qprefix pP.var pP.annot →
      τP = irmCanonAnnot Φ.qprefix piv τP →
      irmAnnotRefines pP.annot τP = true → irmLookup τP v₀ = some q →
      irmLitMatchesUniv v₀ b₀ pP = true → irmMatchPol q b₀ = true := by
    intro pP τP q b₀ hcanP hcanτ href hτ hmu
    have hsτ : (irmLookup τP v₀).isSome = true := by rw [hτ]; rfl
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp
      ((irmAnnotRefines_dom_iff Φ.wf_prefix href hcanP hcanτ v₀).mpr hsτ)
    have href_all := List.all_eq_true.mp (Bool.and_eq_true_iff.mp
      (by dsimp only [irmAnnotRefines] at href; exact href)).2 (v₀, m) (mem_of_irmLookup_eq_some hm)
    dsimp only at href_all; rw [hτ] at href_all
    have hmu' : irmMatchPol m b₀ = true := by simpa [irmLitMatchesUniv, hm] using hmu
    rcases Bool.or_eq_true_iff.mp href_all with hst | heq
    · have hqs : q = .star := beq_iff_eq.mp hst
      subst hqs; rfl
    · have hmq : m = q := beq_iff_eq.mp heq
      subst hmq; exact hmu'
  have hlkp_dK_L : ∀ l₀ ∈ dL.filter (fun l => !irmIsPivotMatch piv true τL l),
      let l' := irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a σ) l₀
      irmLookup l'.annot v₀ = match irmLookup l₀.annot v₀ with | some q => some q | none => irmLookup σ v₀ :=
    fun l₀ hl₀ => hlkp_inst σ l₀ (hvaL l₀ (List.mem_filter.mp hl₀).1).1
      (hvaL l₀ (List.mem_filter.mp hl₀).1).2.1
  have hlkp_dK_R : ∀ l₀ ∈ dR.filter (fun l => !irmIsPivotMatch piv false τR l),
      let l' := irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ξ) l₀
      irmLookup l'.annot v₀ = match irmLookup l₀.annot v₀ with | some q => some q | none => irmLookup ξ v₀ :=
    fun l₀ hl₀ => hlkp_inst ξ l₀ (hvaR l₀ (List.mem_filter.mp hl₀).1).1
      (hvaR l₀ (List.mem_filter.mp hl₀).1).2.1
  have hdK_cases : ∀ (P : IRMLit → Prop),
      (∀ l₀ ∈ dL.filter (fun l => !irmIsPivotMatch piv true τL l),
        P (irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a σ) l₀)) →
      (∀ l₀ ∈ dR.filter (fun l => !irmIsPivotMatch piv false τR l),
        P (irmInstLitLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ξ) l₀)) →
      ∀ l ∈ dK, P l := by
    intro P hPL hPR l hl
    rw [hdK_def] at hl
    by_cases he : dL'.isEmpty && dR'.isEmpty
    · dsimp only [dL', dR', τL, τR] at he
      simp only [he, ↓reduceIte] at hl; cases hl
    · have hef : (dL'.isEmpty && dR'.isEmpty) = false := Bool.eq_false_iff.mpr he
      dsimp only [dL', dR', τL, τR] at hef
      simp only [hef, Bool.false_eq_true, ↓reduceIte] at hl
      rcases List.mem_append.mp hl with hl1 | hl2
      · rcases List.mem_map.mp hl1 with ⟨l₀, hl₀, rfl⟩; exact hPL l₀ hl₀
      · rcases List.mem_map.mp hl2 with ⟨l₀, hl₀, rfl⟩; exact hPR l₀ hl₀
  rcases hcellL with ⟨hnL, hbL⟩ | ⟨hsL, bL, hmL_bL, dLn, hdLn, hrefLn_p⟩ <;>
  rcases hcellR with ⟨hnR, hbR⟩ | ⟨hsR, bR, hmR_bR, dRn, hdRn, hrefRn_p⟩
  · have hτL_none : irmLookup τL v₀ = none := by
      cases h : irmLookup τL v₀ with
      | none => rfl
      | some _ =>
          have hs := hdom_pL.mpr (by rw [h]; rfl)
          rw [hnL pL hpL_m] at hs; cases hs
    have hτR_none : irmLookup τR v₀ = none := by
      cases h : irmLookup τR v₀ with
      | none => rfl
      | some _ =>
          have hs := hdom_pR.mpr (by rw [h]; rfl)
          rw [hnR pR hpR_m] at hs; cases hs
    rw [hlkp_τL, irmLookup_append', irmLookup_irmBoolAnnot'] at hτL_none
    rw [hlkp_τR, irmLookup_append', irmLookup_irmBoolAnnot'] at hτR_none
    have hξ_none : irmLookup ξ v₀ = none := by
      cases h : irLookup τ v₀ <;> simp [h] at hτL_none; exact hτL_none
    have hσ_none : irmLookup σ v₀ = none := by
      cases h : irLookup τ v₀ <;> simp [h] at hτR_none; exact hτR_none
    refine Or.inl ⟨hdK_cases _ (fun l₀ hl₀ => ?_) (fun l₀ hl₀ => ?_), fun b => ?_⟩
    · rw [hlkp_dK_L l₀ hl₀, hnL l₀ (List.mem_filter.mp hl₀).1, hσ_none]
    · rw [hlkp_dK_R l₀ hl₀, hnR l₀ (List.mem_filter.mp hl₀).1, hξ_none]
    · obtain ⟨dLn, hdLn, _⟩ := hbL b
      obtain ⟨dRn, hdRn, _⟩ := hbR b
      exact hboth_some b dLn dRn hdLn hdRn
        (fun _ _ _ q hq => by rw [hσ_none] at hq; cases hq)
        (fun _ _ _ q hq => by rw [hξ_none] at hq; cases hq)
  · have hτL_none : irmLookup τL v₀ = none := by
      cases h : irmLookup τL v₀ with
      | none => rfl
      | some _ =>
          have hs := hdom_pL.mpr (by rw [h]; rfl)
          rw [hnL pL hpL_m] at hs; cases hs
    rw [hlkp_τL, irmLookup_append', irmLookup_irmBoolAnnot'] at hτL_none
    have hτ_none : irLookup τ v₀ = none := by
      cases h : irLookup τ v₀ <;> simp [h] at hτL_none ⊢
    have hξ_none : irmLookup ξ v₀ = none := by simpa [hτ_none] using hτL_none
    obtain ⟨qσ, hqσ⟩ := Option.isSome_iff_exists.mp (by
      have hs := hdom_pR.mp (hsR pR hpR_m)
      rw [hlkp_τR, irmLookup_append', irmLookup_irmBoolAnnot', hτ_none] at hs
      simpa using hs)
    have hτR_val : irmLookup τR v₀ = some qσ := by
      rw [hlkp_τR, irmLookup_append', irmLookup_irmBoolAnnot', hτ_none]; exact hqσ
    have hmqσ : irmMatchPol qσ bR = true :=
      hp_match_pol (hvaR pR hpR_m).2.2.1 hcan_τR hpR_ref hτR_val (hmR_bR pR hpR_m)
    refine Or.inr ⟨hdK_cases _ (fun l₀ hl₀ => ?_) (fun l₀ hl₀ => ?_), bR,
        hdK_cases _ (fun l₀ hl₀ => ?_) (fun l₀ hl₀ => ?_), ?_⟩
    · rw [hlkp_dK_L l₀ hl₀, hnL l₀ (List.mem_filter.mp hl₀).1, hqσ]; rfl
    · rw [hlkp_dK_R l₀ hl₀]
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (hsR l₀ (List.mem_filter.mp hl₀).1)
      rw [hq]; rfl
    · dsimp only [irmLitMatchesUniv]; rw [hlkp_dK_L l₀ hl₀, hnL l₀ (List.mem_filter.mp hl₀).1, hqσ]
      exact hmqσ
    · dsimp only [irmLitMatchesUniv]; rw [hlkp_dK_R l₀ hl₀]
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (hsR l₀ (List.mem_filter.mp hl₀).1)
      simpa [irmLitMatchesUniv, hq] using hmR_bR l₀ (List.mem_filter.mp hl₀).1
    · obtain ⟨dLn, hdLn, _⟩ := hbL bR
      exact hboth_some bR dLn dRn hdLn hdRn
        (fun _ _ _ q hq => by rw [hqσ] at hq; injection hq with heq; subst heq; exact hmqσ)
        (fun _ _ _ q hq => by rw [hξ_none] at hq; cases hq)
  · have hτR_none : irmLookup τR v₀ = none := by
      cases h : irmLookup τR v₀ with
      | none => rfl
      | some _ =>
          have hs := hdom_pR.mpr (by rw [h]; rfl)
          rw [hnR pR hpR_m] at hs; cases hs
    rw [hlkp_τR, irmLookup_append', irmLookup_irmBoolAnnot'] at hτR_none
    have hτ_none : irLookup τ v₀ = none := by
      cases h : irLookup τ v₀ <;> simp [h] at hτR_none ⊢
    have hσ_none : irmLookup σ v₀ = none := by simpa [hτ_none] using hτR_none
    obtain ⟨qξ, hqξ⟩ := Option.isSome_iff_exists.mp (by
      have hs := hdom_pL.mp (hsL pL hpL_m)
      rw [hlkp_τL, irmLookup_append', irmLookup_irmBoolAnnot', hτ_none] at hs
      simpa using hs)
    have hτL_val : irmLookup τL v₀ = some qξ := by
      rw [hlkp_τL, irmLookup_append', irmLookup_irmBoolAnnot', hτ_none]; exact hqξ
    have hmqξ : irmMatchPol qξ bL = true :=
      hp_match_pol (hvaL pL hpL_m).2.2.1 hcan_τL hpL_ref hτL_val (hmL_bL pL hpL_m)
    refine Or.inr ⟨hdK_cases _ (fun l₀ hl₀ => ?_) (fun l₀ hl₀ => ?_), bL,
        hdK_cases _ (fun l₀ hl₀ => ?_) (fun l₀ hl₀ => ?_), ?_⟩
    · rw [hlkp_dK_L l₀ hl₀]
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (hsL l₀ (List.mem_filter.mp hl₀).1)
      rw [hq]; rfl
    · rw [hlkp_dK_R l₀ hl₀, hnR l₀ (List.mem_filter.mp hl₀).1, hqξ]; rfl
    · dsimp only [irmLitMatchesUniv]; rw [hlkp_dK_L l₀ hl₀]
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (hsL l₀ (List.mem_filter.mp hl₀).1)
      simpa [irmLitMatchesUniv, hq] using hmL_bL l₀ (List.mem_filter.mp hl₀).1
    · dsimp only [irmLitMatchesUniv]; rw [hlkp_dK_R l₀ hl₀, hnR l₀ (List.mem_filter.mp hl₀).1, hqξ]
      exact hmqξ
    · obtain ⟨dRn, hdRn, _⟩ := hbR bL
      exact hboth_some bL dLn dRn hdLn hdRn
        (fun _ _ _ q hq => by rw [hσ_none] at hq; cases hq)
        (fun _ _ _ q hq => by rw [hqξ] at hq; injection hq with heq; subst heq; exact hmqξ)
  · have hs_τL := hdom_pL.mp (hsL pL hpL_m)
    have hs_τR := hdom_pR.mp (hsR pR hpR_m)
    rw [hlkp_τL, irmLookup_append', irmLookup_irmBoolAnnot'] at hs_τL
    rw [hlkp_τR, irmLookup_append', irmLookup_irmBoolAnnot'] at hs_τR
    have hex_τ : ∃ bτ, irLookup τ v₀ = some bτ := by
      cases hτ : irLookup τ v₀ with
      | some bτ => exact ⟨bτ, rfl⟩
      | none =>
          exfalso
          simp only [hτ, Option.map_none] at hs_τL hs_τR
          obtain ⟨qξ, hqξ⟩ := Option.isSome_iff_exists.mp (by simpa using hs_τL)
          have hσ_n := hdisj_ξ v₀ qξ hqξ
          simp [hσ_n] at hs_τR
    obtain ⟨bτ, hbτ⟩ := hex_τ
    have hτL_val : irmLookup τL v₀ = some (ldPolOfBool bτ) := by
      rw [hlkp_τL, irmLookup_append', irmLookup_irmBoolAnnot', hbτ]; rfl
    have hτR_val : irmLookup τR v₀ = some (ldPolOfBool bτ) := by
      rw [hlkp_τR, irmLookup_append', irmLookup_irmBoolAnnot', hbτ]; rfl
    have hmbL : irmMatchPol (ldPolOfBool bτ) bL = true :=
      hp_match_pol (hvaL pL hpL_m).2.2.1 hcan_τL hpL_ref hτL_val (hmL_bL pL hpL_m)
    have hmbR : irmMatchPol (ldPolOfBool bτ) bR = true :=
      hp_match_pol (hvaR pR hpR_m).2.2.1 hcan_τR hpR_ref hτR_val (hmR_bR pR hpR_m)
    have hbeq : bL = bR := by
      cases bτ <;> cases bL <;> cases bR <;> first | rfl | simp [irmMatchPol, ldPolOfBool] at hmbL hmbR
    subst hbeq
    obtain ⟨hvaLn, _⟩ := hrL_props bL dLn hdLn
    obtain ⟨hvaRn, _⟩ := hrR_props bL dRn hdRn
    refine Or.inr ⟨hdK_cases _ (fun l₀ hl₀ => ?_) (fun l₀ hl₀ => ?_), bL,
        hdK_cases _ (fun l₀ hl₀ => ?_) (fun l₀ hl₀ => ?_), ?_⟩
    · rw [hlkp_dK_L l₀ hl₀]
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (hsL l₀ (List.mem_filter.mp hl₀).1)
      rw [hq]; rfl
    · rw [hlkp_dK_R l₀ hl₀]
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (hsR l₀ (List.mem_filter.mp hl₀).1)
      rw [hq]; rfl
    · dsimp only [irmLitMatchesUniv]; rw [hlkp_dK_L l₀ hl₀]
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (hsL l₀ (List.mem_filter.mp hl₀).1)
      simpa [irmLitMatchesUniv, hq] using hmL_bL l₀ (List.mem_filter.mp hl₀).1
    · dsimp only [irmLitMatchesUniv]; rw [hlkp_dK_R l₀ hl₀]
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (hsR l₀ (List.mem_filter.mp hl₀).1)
      simpa [irmLitMatchesUniv, hq] using hmR_bR l₀ (List.mem_filter.mp hl₀).1
    · refine hboth_some bL dLn dRn hdLn hdRn (fun l' hl' hn => ?_) (fun l' hl' hn => ?_)
      · exfalso
        obtain ⟨l₀, hl₀, _, _, ha⟩ := hrefLn_p l' hl'
        have hs := (irmAnnotRefines_dom_iff Φ.wf_prefix ha (hvaLn l' hl').2.2.1
          (hvaL l₀ hl₀).2.2.1 v₀).mpr (hsL l₀ hl₀)
        rw [hn] at hs; cases hs
      · exfalso
        obtain ⟨l₀, hl₀, _, _, ha⟩ := hrefRn_p l' hl'
        have hs := (irmAnnotRefines_dom_iff Φ.wf_prefix ha (hvaRn l' hl').2.2.1
          (hvaR l₀ hl₀).2.2.1 v₀).mpr (hsR l₀ hl₀)
        rw [hn] at hs; cases hs

end PNP.IRMCircuitExtraction
