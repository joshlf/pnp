import PNP.IRMCircuitExtraction

/-!
# `IR(M)-calc` and `IR-calc` Soundness and Winning Strategy Extraction

Completes the constructive soundness and countermodel strategy extraction pipeline for
Beyersdorff–Chew–Janota `IR(M)-calc` (`IRMCalcProof`) and `IR-calc` (`IRCalcProof`):
- `restrictIRMRound_univ`: universal round restriction preserves `irmRoundInv` across both
  Boolean branches while maintaining `irmUnivCellProp` and upward clause refinement.
- `irmCalc_strategy_aux_sound` & `irmCalc_extracts_winning_strategy`: proves that
  `extractIRMCalcStrategy π` is a winning countermodel strategy falsifying `Φ`.
- `irmCalc_sound`: every valid `IRMCalcProof Φ` certifies `evalPCNF Φ = false`.
- `extractIRCalcStrategy`, `irCalc_extracts_winning_strategy`, & `irCalc_sound`: transfers
  winning strategy extraction and unconditional soundness to `IRCalcProof` via
  `irmCalc_p_simulates_irCalc`.
-/

namespace PNP.IRMStrategySoundness

open PNP.OracleCircuit
open PNP.PigeonholeTreeResolution hiding Word Clause CNF
open PNP.DAGResolutionWidthSize
open PNP.QBFProofComplexityCore
open PNP.LongDistanceQResCore
open PNP.IRCalcCore
open PNP.IRMCalcCore
open PNP.IRMStrategyExtraction
open PNP.IRMRoundInv
open PNP.IRMCircuitExtraction

/-- Universal round restriction preserves `irmRoundInv` for both Boolean choices `b ∈ {false, true}`,
maintains `irmUnivCellProp` cellwise for all live residual clauses, and ensures every surviving
residual refines its pre-restriction residual clause. -/
theorem restrictIRMRound_univ {Φ : PCNF} {t v₀ : Nat}
    (hv₀_mem : v₀ ∈ prefixVars Φ.qprefix) (hlev : levelOf Φ.qprefix v₀ = t)
    (huv : isUnivVar Φ.qprefix v₀ = true)
    {a : QAssign} {steps : List IRMStep} {prev : List IRMStepState}
    (hinv : irmRoundInv Φ t a steps prev) :
    (∀ b : Bool,
      let a' := updateAssign a v₀ b
      irmRoundInv Φ (t + 1) a' steps (restrictIRMRound Φ.qprefix (t + 1) a' v₀ b steps prev)) ∧
    let rsF := restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ false) v₀ false steps prev
    let rsT := restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ true) v₀ true steps prev
    ∀ (k : Nat) (_hk : k < steps.length) (hk1 : k < prev.length)
      (hkF : k < rsF.length) (hkT : k < rsT.length),
      ∀ dK, (prev[k]'hk1).core = some dK →
        irmUnivCellProp v₀ dK (rsF[k]'hkF).core (rsT[k]'hkT).core ∧
        ∀ b : Bool, ∀ dK',
          (if b then (rsT[k]'hkT).core else (rsF[k]'hkF).core) = some dK' →
          irmClauseRefines dK' dK := by
  induction steps using List.reverseRecOn generalizing prev with
  | nil =>
      obtain ⟨hlen, _⟩ := hinv
      have hnil : prev = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      subst hnil
      refine ⟨fun b => ⟨rfl, fun _ hk => False.elim (Nat.not_lt_zero _ hk),
        fun _ hk => False.elim (Nat.not_lt_zero _ hk)⟩,
        fun _ hk => False.elim (Nat.not_lt_zero _ hk)⟩
  | append_singleton xs x ih =>
      cases prev using List.reverseRecOn with
      | nil => obtain ⟨hlen, _⟩ := hinv; simp at hlen
      | append_singleton ps p =>
          have hinv_xs := irmRoundInv_prefix hinv
          obtain ⟨ih_inv, ih_cell⟩ := ih hinv_xs
          have hps_len : ps.length = xs.length := hinv_xs.1
          let aF := updateAssign a v₀ false
          let aT := updateAssign a v₀ true
          let rsF_xs := restrictIRMRound Φ.qprefix (t + 1) aF v₀ false xs ps
          let rsT_xs := restrictIRMRound Φ.qprefix (t + 1) aT v₀ true xs ps
          let rnF := stepRestrictIRMState Φ.qprefix (t + 1) aF v₀ false rsF_xs x p
          let rnT := stepRestrictIRMState Φ.qprefix (t + 1) aT v₀ true rsT_xs x p
          have hr_app : ∀ b : Bool,
              restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b (xs ++ [x]) (ps ++ [p]) =
                restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps ++
                  [stepRestrictIRMState Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b
                    (restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps) x p] :=
            fun b => restrictIRMRound_append Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps x p hps_len
          have hrlen : ∀ b : Bool,
              (restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps).length = xs.length :=
            fun b => restrictIRMRound_length (P := Φ.qprefix) (tNext := t + 1)
              (a' := updateAssign a v₀ b) (v₀ := v₀) (b := b) hps_len
          have hlenF : rsF_xs.length = xs.length := hrlen false
          have hlenT : rsT_xs.length = xs.length := hrlen true
          let xsa := xs ++ [x]
          let psa := ps ++ [p]
          have hxs_lt : xs.length < xsa.length := by simp [xsa]
          have hps_lt : xs.length < psa.length := hinv.1 ▸ hxs_lt
          have hprev_raw := hinv.2.2 xs.length hxs_lt
          have hx_get : xsa[xs.length]'hxs_lt = x := by simp [xsa]
          have hp_get : psa[xs.length]'hps_lt = p := by
            dsimp only [psa]; rw [List.getElem_append_right (by omega)]; simp [hps_len]
          dsimp only at hprev_raw
          rw [hx_get, hp_get] at hprev_raw
          obtain ⟨hwf_x, hp_core, hp_ax, hp_inst, hp_merge, hp_res⟩ := hprev_raw
          have hget_lt : ∀ (i : Nat) (hi : i < xs.length),
              (xsa[i]'(Nat.lt_trans hi hxs_lt) = xs[i]'hi) ∧
              (psa[i]'(hinv.1 ▸ Nat.lt_trans hi hxs_lt) = ps[i]'(hps_len ▸ hi)) := fun i hi =>
            ⟨by simp [xsa, hi], by simp [psa, hps_len ▸ hi]⟩
          have hinst_p : ∀ idx ξ c, x = .inst idx ξ c → ∃ _ : idx < xs.length, p.lock = none ∧ True := by
            intro idx ξ c hx
            obtain ⟨hidx, hlk, _⟩ := hp_inst idx ξ c hx
            exact ⟨Nat.lt_of_lt_of_eq hidx (by simp), hlk, trivial⟩
          have hmerge_p : ∀ idx v sgn τ₁ τ₂ c, x = .merge idx v sgn τ₁ τ₂ c → ∃ _ : idx < xs.length, True := by
            intro idx v sgn τ₁ τ₂ c hx
            obtain ⟨hidx, _⟩ := hp_merge idx v sgn τ₁ τ₂ c hx
            exact ⟨Nat.lt_of_lt_of_eq hidx (by simp), trivial⟩
          have hres_p : ∀ piv τ ξ σ iL iR c, x = .resolve piv τ ξ σ iL iR c →
              ∃ _ : iL < xs.length, ∃ _ : iR < xs.length, True := by
            intro piv τ ξ σ iL iR c hx
            obtain ⟨hiL, hiR, _⟩ := hp_res piv τ ξ σ iL iR c hx
            exact ⟨Nat.lt_of_lt_of_eq hiL (by simp), Nat.lt_of_lt_of_eq hiR (by simp), trivial⟩
          have hpar_live : ∀ b : Bool,
              let rs_xs := restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps
              let rn := stepRestrictIRMState Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b rs_xs x p
              rn.core.isSome = true →
              (∃ raw c, x = .axiomClause raw c) ∨
              ∃ (i : Nat) (hi : i < xs.length), (rs_xs[i]'(hrlen b ▸ hi)).core.isSome = true :=
            fun b hlive => stepRestrictIRMState_parent_live (hrlen b) hinst_p hmerge_p hres_p hlive
          let GoalProp (rnFn : Bool → IRMStepState) : Prop :=
            (∀ b : Bool,
              let a' := updateAssign a v₀ b
              let rn := rnFn b
              let rs := restrictIRMRound Φ.qprefix (t + 1) a' v₀ b xs ps
              (∀ dK, rn.core = some dK →
                irmVarsAbove Φ.qprefix (t + 1) dK ∧
                (∀ l ∈ dK, irmLitMatchesAssign Φ.qprefix (t + 1) a' l = true) ∧
                irmUnivHomog Φ.qprefix (t + 1) dK ∧ irmClauseRefines dK x.clause) ∧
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
                  ∃ d₀, (rs[idx]'(hrlen b ▸ hidx)).core = some d₀ ∧
                    rn.core =
                      (if d₀.isEmpty then some []
                       else
                         let d' := (irmInstClause Φ.qprefix ξ d₀).filter
                           (irmLitMatchesAssign Φ.qprefix (t + 1) a')
                         if d'.isEmpty then none else some d'))) ∧
              (∀ idx v sgn τ₁ τ₂ c, x = .merge idx v sgn τ₁ τ₂ c →
                ∃ hidx : idx < xs.length, rn.lock = none ∧
                irmClauseRefines (xs[idx]'hidx).clause c ∧
                rn.core = (rs[idx]'(hrlen b ▸ hidx)).core) ∧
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
                    (rs[iL]'(hrlen b ▸ hiL)).core = some dL ∧
                    (rs[iR]'(hrlen b ▸ hiR)).core = some dR ∧
                    dL.any (irmIsPivotMatch piv true τL) = true ∧
                    dR.any (irmIsPivotMatch piv false τR) = true ∧
                    let dL' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix (t + 1) a' σ)
                      (dL.filter (fun l => !irmIsPivotMatch piv true τL l))
                    let dR' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix (t + 1) a' ξ)
                      (dR.filter (fun l => !irmIsPivotMatch piv false τR l))
                    rn.core = some (if dL'.isEmpty && dR'.isEmpty then [] else dL' ++ dR')) ∧
                (rn.lock = some false → rn.core.isSome = true →
                  ∃ dL, (rs[iL]'(hrlen b ▸ hiL)).core = some dL ∧
                    irmClauseRefines dL ((xs[iL]'hiL).clause.filter (· != ⟨piv, true, τL⟩)) ∧
                    rn.core = irmApplyLockClause Φ.qprefix (t + 1) a' σ dL) ∧
                (rn.lock = some true → rn.core.isSome = true →
                  ∃ dR, (rs[iR]'(hrlen b ▸ hiR)).core = some dR ∧
                    irmClauseRefines dR ((xs[iR]'hiR).clause.filter (· != ⟨piv, false, τR⟩)) ∧
                    rn.core = irmApplyLockClause Φ.qprefix (t + 1) a' ξ dR))) ∧
            (∀ dK, p.core = some dK →
              irmUnivCellProp v₀ dK (rnFn false).core (rnFn true).core ∧
              ∀ b : Bool, ∀ dK', (rnFn b).core = some dK' → irmClauseRefines dK' dK)
          have hstep_ok : GoalProp (fun b =>
              stepRestrictIRMState Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b
                (restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps) x p) := by
            cases x with
            | axiomClause raw c =>
                obtain ⟨hraw, hplk, hex_uf, hp_imp⟩ := hp_ax raw c rfl
                have hax_res := irmUniv_axiom hv₀_mem hlev huv hraw hex_uf
                  hp_core hp_imp
                refine ⟨fun b => ?_, hax_res.2⟩
                have hb := hax_res.1 b
                refine ⟨hb.1, (fun raw' c' heq => ?_),
                  (fun _ _ _ h => (by cases h)), (fun _ _ _ _ _ _ h => (by cases h)),
                  (fun _ _ _ _ _ _ _ h => (by cases h))⟩
                injection heq with hrw hc; subst hrw hc
                exact ⟨hraw, hb.2.1, hex_uf, hb.2.2⟩
            | inst idx ξ c =>
                obtain ⟨hidx_raw, hplk, hce_raw, hp_imp⟩ := hp_inst idx ξ c rfl
                have hidx : idx < xs.length := Nat.lt_of_lt_of_eq hidx_raw (by simp)
                have hget := hget_lt idx hidx
                rw [hget.1] at hce_raw
                have hwf₀ : irmClauseWF Φ.qprefix (xs[idx]'hidx).clause = true := (hinv_xs.2.2 idx hidx).1
                have hi_ps : idx < ps.length := hps_len ▸ hidx
                have hiF : idx < rsF_xs.length := hlenF ▸ hidx
                have hiT : idx < rsT_xs.length := hlenT ▸ hidx
                have hg_par : ∀ b : Bool,
                    let rs := restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps
                    (rs[idx]?).bind IRMStepState.core = (rs[idx]'(hrlen b ▸ hidx)).core :=
                  fun b => by dsimp only; rw [List.getElem?_eq_getElem (hrlen b ▸ hidx)]; rfl
                have hr_props : ∀ b : Bool, ∀ d₀',
                    (if b then (rsT_xs[idx]'hiT).core else (rsF_xs[idx]'hiF).core) = some d₀' →
                    irmVarsAbove Φ.qprefix (t + 1) d₀' ∧
                    (∀ l ∈ d₀', irmLitMatchesAssign Φ.qprefix (t + 1) (updateAssign a v₀ b) l = true) ∧
                    irmUnivHomog Φ.qprefix (t + 1) d₀' ∧ irmClauseRefines d₀' (xs[idx]'hidx).clause := by
                  intro b d₀' hd₀'
                  have hinv_b := (ih_inv b).2.2 idx hidx
                  have hd₀'_b :
                      let rs := restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps
                      (rs[idx]'(hrlen b ▸ hidx)).core = some d₀' := by
                    cases b <;> simpa [rsF_xs, rsT_xs, aF, aT] using hd₀'
                  exact hinv_b.2.1 d₀' hd₀'_b
                cases hp_c : p.core with
                | none =>
                    have hstep_none : ∀ b : Bool,
                        (stepRestrictIRMState Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b
                          (restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps)
                          (.inst idx ξ c) p) = ⟨none, none⟩ := fun b => by
                      dsimp only [stepRestrictIRMState]; rw [hp_c]
                    refine ⟨fun b => ?_, fun _ h => (by rw [hp_c] at h; cases h)⟩
                    dsimp only; rw [hstep_none b]
                    exact ⟨(fun _ h => (by cases h)), (fun _ _ h => (by cases h)),
                      (fun idx' ξ' c' heq => by
                        injection heq with hi hξ hc; subst hi hξ hc
                        exact ⟨hidx, rfl, hce_raw, fun h => (by cases h)⟩),
                      (fun _ _ _ _ _ _ h => (by cases h)), (fun _ _ _ _ _ _ _ h => (by cases h))⟩
                | some dPrev =>
                    obtain ⟨d₀, hd₀_raw, hp_eq⟩ := hp_imp (by rw [hp_c]; rfl)
                    have hd₀ : (ps[idx]'hi_ps).core = some d₀ := by
                      simpa only [psa, List.getElem_append_left hi_ps] using hd₀_raw
                    have hp_core_eq : p.core =
                        (if d₀.isEmpty then some []
                         else
                           let d' := (irmInstClause Φ.qprefix ξ d₀).filter
                             (irmLitMatchesAssign Φ.qprefix t a)
                           if d'.isEmpty then none else some d') := by
                      simpa only [psa, List.getElem_append_left hi_ps] using hp_eq
                    obtain ⟨hva₀, hm₀, hhom₀, href₀⟩ := (hinv_xs.2.2 idx hidx).2.1 d₀ hd₀
                    obtain ⟨hcell₀, href_par⟩ := ih_cell idx hidx hi_ps hiF hiT d₀ hd₀
                    have href_par' : ∀ b : Bool, ∀ d₀',
                        (if b then (rsT_xs[idx]'hiT).core else (rsF_xs[idx]'hiF).core) = some d₀' →
                        irmClauseRefines d₀' d₀ := fun b d₀' h => href_par b d₀' h
                    have hi_res := irmUniv_inst (_idx := idx) hv₀_mem hlev huv hwf₀ hce_raw hva₀ hm₀ hhom₀ href₀
                      hp_core_eq hr_props href_par' hcell₀
                    have hstep_eq : ∀ b : Bool,
                        stepRestrictIRMState Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b
                          (restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps)
                          (.inst idx ξ c) p =
                        (match p.core, (if b then (rsT_xs[idx]'hiT).core else (rsF_xs[idx]'hiF).core) with
                         | none, _ => ⟨none, none⟩
                         | _, none => ⟨none, none⟩
                         | some _, some d₀' =>
                             if d₀'.isEmpty then ⟨some [], none⟩
                             else
                               let d' := (irmInstClause Φ.qprefix ξ d₀').filter
                                 (irmLitMatchesAssign Φ.qprefix (t + 1) (updateAssign a v₀ b))
                               if d'.isEmpty then ⟨none, none⟩ else ⟨some d', none⟩) := fun b => by
                      dsimp only [stepRestrictIRMState]; rw [hg_par b]
                      cases b <;> rfl
                    refine ⟨fun b => ?_, fun dK hdK => ?_⟩
                    · have hb := hi_res.1 b
                      dsimp only; rw [hstep_eq b]
                      refine ⟨(fun dK hdK => ?_), (fun _ _ h => (by cases h)),
                        (fun idx' ξ' c' heq => ?_), (fun _ _ _ _ _ _ h => (by cases h)),
                        (fun _ _ _ _ _ _ _ h => (by cases h))⟩
                      · simpa [IRMStep.clause] using hb.1 dK hdK
                      · injection heq with hi hξ hc; subst hi hξ hc
                        refine ⟨hidx, hb.2.1, hce_raw, fun hlive => ?_⟩
                        obtain ⟨d₀', hd₀', hc'⟩ := hb.2.2 hlive
                        have hd₀'_b :
                            let rs := restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps
                            (rs[idx]'(hrlen b ▸ hidx)).core = some d₀' := by
                          cases b <;> simpa [rsF_xs, rsT_xs, aF, aT] using hd₀'
                        exact ⟨d₀', hd₀'_b, hc'⟩
                    · obtain ⟨hcell_dK, href⟩ := hi_res.2 dK hdK
                      dsimp only; rw [hstep_eq false, hstep_eq true]
                      exact ⟨hcell_dK, fun b dK' hdK' => by
                        cases b
                        · rw [hstep_eq false] at hdK'; exact href false dK' hdK'
                        · rw [hstep_eq true] at hdK'; exact href true dK' hdK'⟩
            | merge idx v sgn τ₁ τ₂ c =>
                obtain ⟨hidx_raw, hplk, href_c, hp_eq⟩ := hp_merge idx v sgn τ₁ τ₂ c rfl
                have hidx : idx < xs.length := Nat.lt_of_lt_of_eq hidx_raw (by simp)
                have hget := hget_lt idx hidx
                rw [hget.1] at href_c
                rw [hget.2] at hp_eq
                have hi_ps : idx < ps.length := hps_len ▸ hidx
                have hiF : idx < rsF_xs.length := hlenF ▸ hidx
                have hiT : idx < rsT_xs.length := hlenT ▸ hidx
                have hg_par : ∀ b : Bool,
                    let rs := restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps
                    (rs[idx]?).bind IRMStepState.core = (rs[idx]'(hrlen b ▸ hidx)).core :=
                  fun b => by dsimp only; rw [List.getElem?_eq_getElem (hrlen b ▸ hidx)]; rfl
                cases hp_c : p.core with
                | none =>
                    have hps_none : (ps[idx]'hi_ps).core = none := hp_eq.symm.trans hp_c
                    have hr_none : ∀ b : Bool,
                        let rs := restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps
                        (rs[idx]'(hrlen b ▸ hidx)).core = none :=
                      fun b => restrictIRMRound_none_of_none hps_len idx hidx hi_ps (hrlen b ▸ hidx) hps_none
                    have hstep_none : ∀ b : Bool,
                        stepRestrictIRMState Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b
                          (restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps)
                          (.merge idx v sgn τ₁ τ₂ c) p = ⟨none, none⟩ := fun b => by
                      dsimp only [stepRestrictIRMState]; rw [hp_c]
                    refine ⟨fun b => ?_, fun _ h => (by rw [hp_c] at h; cases h)⟩
                    dsimp only; rw [hstep_none b]
                    exact ⟨(fun _ h => (by cases h)), (fun _ _ h => (by cases h)), (fun _ _ _ h => (by cases h)),
                      (fun idx' v' sgn' τ₁' τ₂' c' heq => by
                        injection heq with h1 h2 h3 h4 h5 hc; subst h1 h2 h3 h4 h5 hc
                        exact ⟨hidx, rfl, href_c, (hr_none b).symm⟩),
                      (fun _ _ _ _ _ _ _ h => (by cases h))⟩
                | some dPrev =>
                    have hps_some : (ps[idx]'hi_ps).core = some dPrev := hp_eq.symm.trans hp_c
                    have hstep_some : ∀ b : Bool,
                        stepRestrictIRMState Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b
                          (restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps)
                          (.merge idx v sgn τ₁ τ₂ c) p =
                        ⟨let rs := restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps
                         (rs[idx]'(hrlen b ▸ hidx)).core,
                         none⟩ := fun b => by
                      dsimp only [stepRestrictIRMState]; rw [hp_c, hg_par b]
                    obtain ⟨hcell_idx, href_idx⟩ := ih_cell idx hidx hi_ps hiF hiT dPrev hps_some
                    refine ⟨fun b => ?_, fun dK hdK => ?_⟩
                    · dsimp only; rw [hstep_some b]
                      have hinv_b := (ih_inv b).2.2 idx hidx
                      refine ⟨(fun dK hdK => ?_), (fun _ _ h => (by cases h)), (fun _ _ _ h => (by cases h)),
                        (fun idx' v' sgn' τ₁' τ₂' c' heq => ?_), (fun _ _ _ _ _ _ _ h => (by cases h))⟩
                      · obtain ⟨h1, h2, h3, h4⟩ := hinv_b.2.1 dK hdK
                        simpa using ⟨h1, h2, h3, irmClauseRefines_trans h4 href_c⟩
                      · injection heq with h1 h2 h3 h4 h5 hc; subst h1 h2 h3 h4 h5 hc
                        exact ⟨hidx, rfl, href_c, rfl⟩
                    · have hdeq : dK = dPrev := Option.some.inj (hdK.symm.trans hp_c)
                      subst hdeq
                      dsimp only; rw [hstep_some false, hstep_some true]
                      exact ⟨hcell_idx, fun b dK' hdK' => by
                        apply href_idx b dK'
                        cases b
                        · rw [hstep_some false] at hdK'; simpa [rsF_xs, aF] using hdK'
                        · rw [hstep_some true] at hdK'; simpa [rsT_xs, aT] using hdK'⟩
            | resolve piv τ ξ σ iL iR c =>
                obtain ⟨hiL_raw, hiR_raw, hex_piv, hdom_ok, hpL_in, hpR_in, hceq_raw,
                  hp_unlk, hp_lockF, hp_lockT⟩ := hp_res piv τ ξ σ iL iR c rfl
                have hiL : iL < xs.length := Nat.lt_of_lt_of_eq hiL_raw (by simp)
                have hiR : iR < xs.length := Nat.lt_of_lt_of_eq hiR_raw (by simp)
                have hgetL := hget_lt iL hiL
                have hgetR := hget_lt iR hiR
                rw [hgetL.1] at hpL_in hceq_raw
                rw [hgetR.1] at hpR_in hceq_raw
                have hiL_ps : iL < ps.length := hps_len ▸ hiL
                have hiR_ps : iR < ps.length := hps_len ▸ hiR
                have hiL_F : iL < rsF_xs.length := hlenF ▸ hiL
                have hiL_T : iL < rsT_xs.length := hlenT ▸ hiL
                have hiR_F : iR < rsF_xs.length := hlenF ▸ hiR
                have hiR_T : iR < rsT_xs.length := hlenT ▸ hiR
                let cL := (xs[iL]'hiL).clause
                let cR := (xs[iR]'hiR).clause
                have hwfL : irmClauseWF Φ.qprefix cL = true := (hinv_xs.2.2 iL hiL).1
                have hwfR : irmClauseWF Φ.qprefix cR = true := (hinv_xs.2.2 iR hiR).1
                have hce := irmClauseEq_mem hceq_raw
                have hpiv_ne : piv ≠ v₀ := fun h => by
                  rw [h] at hex_piv
                  cases hq : quantOf Φ.qprefix v₀ with
                  | none => simp [isExistVar, hq] at hex_piv
                  | some q => cases q <;> simp [isUnivVar, isExistVar, hq] at huv hex_piv
                have hg_parL : ∀ b : Bool,
                    let rs := restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps
                    (rs[iL]?).bind IRMStepState.core = (rs[iL]'(hrlen b ▸ hiL)).core :=
                  fun b => by dsimp only; rw [List.getElem?_eq_getElem (hrlen b ▸ hiL)]; rfl
                have hg_parR : ∀ b : Bool,
                    let rs := restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps
                    (rs[iR]?).bind IRMStepState.core = (rs[iR]'(hrlen b ▸ hiR)).core :=
                  fun b => by dsimp only; rw [List.getElem?_eq_getElem (hrlen b ▸ hiR)]; rfl
                have hrL_props : ∀ b : Bool, ∀ dLn,
                    (if b then (rsT_xs[iL]'hiL_T).core else (rsF_xs[iL]'hiL_F).core) = some dLn →
                    irmVarsAbove Φ.qprefix (t + 1) dLn ∧
                    (∀ l ∈ dLn, irmLitMatchesAssign Φ.qprefix (t + 1) (updateAssign a v₀ b) l = true) ∧
                    irmUnivHomog Φ.qprefix (t + 1) dLn ∧ irmClauseRefines dLn cL := by
                  intro b dLn h
                  have hd :
                      let rs := restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps
                      (rs[iL]'(hrlen b ▸ hiL)).core = some dLn := by
                    cases b <;> simpa [rsF_xs, rsT_xs, aF, aT] using h
                  exact ((ih_inv b).2.2 iL hiL).2.1 dLn hd
                have hrR_props : ∀ b : Bool, ∀ dRn,
                    (if b then (rsT_xs[iR]'hiR_T).core else (rsF_xs[iR]'hiR_F).core) = some dRn →
                    irmVarsAbove Φ.qprefix (t + 1) dRn ∧
                    (∀ l ∈ dRn, irmLitMatchesAssign Φ.qprefix (t + 1) (updateAssign a v₀ b) l = true) ∧
                    irmUnivHomog Φ.qprefix (t + 1) dRn ∧ irmClauseRefines dRn cR := by
                  intro b dRn h
                  have hd :
                      let rs := restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps
                      (rs[iR]'(hrlen b ▸ hiR)).core = some dRn := by
                    cases b <;> simpa [rsF_xs, rsT_xs, aF, aT] using h
                  exact ((ih_inv b).2.2 iR hiR).2.1 dRn hd
                obtain ⟨hξ_can, hσ_can⟩ :
                    ξ = irmCanonAnnot Φ.qprefix piv ξ ∧ σ = irmCanonAnnot Φ.qprefix piv σ := by
                  have h := hdom_ok
                  dsimp only [irmResolveDomainsOK] at h
                  simp only [Bool.and_eq_true] at h
                  exact ⟨of_decide_eq_true h.1.1.1.2, of_decide_eq_true h.1.1.2⟩
                cases hp_c : p.core with
                | none =>
                    have hstep_none : ∀ b : Bool,
                        stepRestrictIRMState Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b
                          (restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps)
                          (.resolve piv τ ξ σ iL iR c) p = ⟨none, none⟩ := fun b => by
                      dsimp only [stepRestrictIRMState]; rw [hp_c]
                    refine ⟨fun b => ?_, fun _ h => (by rw [hp_c] at h; cases h)⟩
                    dsimp only; rw [hstep_none b]
                    exact ⟨(fun _ h => (by cases h)), (fun _ _ h => (by cases h)),
                      (fun _ _ _ h => (by cases h)), (fun _ _ _ _ _ _ h => (by cases h)),
                      fun piv' τ' ξ' σ' iL' iR' c' heq => by
                        injection heq with h1 h2 h3 h4 h5 h6 hc; subst h1 h2 h3 h4 h5 h6 hc
                        exact ⟨hiL, hiR, hex_piv, hdom_ok, hpL_in, hpR_in, hceq_raw,
                          (fun _ h => (by cases h)), (fun h => (by cases h)), (fun h => (by cases h))⟩⟩
                | some dPrev =>
                    cases hp_l : p.lock with
                    | some dir =>
                        cases dir
                        · obtain ⟨d₀, hd₀_raw, href_filt, hp_lock_eq⟩ := hp_lockF hp_l (by rw [hp_c]; rfl)
                          have hd₀ : (ps[iL]'hiL_ps).core = some d₀ := by
                            simpa only [psa, List.getElem_append_left hiL_ps] using hd₀_raw
                          have hp_core_eq : p.core = irmApplyLockClause Φ.qprefix t a σ d₀ := by
                            simpa only [psa, List.getElem_append_left hiL_ps] using hp_lock_eq
                          obtain ⟨hva₀, hm₀, hhom₀, _⟩ := (hinv_xs.2.2 iL hiL).2.1 d₀ hd₀
                          obtain ⟨hcell₀, href_par⟩ := ih_cell iL hiL hiL_ps hiL_F hiL_T d₀ hd₀
                          have href_par' : ∀ b : Bool, ∀ d₀',
                              (if b then (rsT_xs[iL]'hiL_T).core else (rsF_xs[iL]'hiL_F).core) = some d₀' →
                              irmClauseRefines d₀' d₀ := fun b d₀' h => href_par b d₀' h
                          have hl_res := irmUniv_resolve_locked hv₀_mem hlev huv hσ_can hwfL
                            (fun lc hlc => hce.2 _ (List.mem_append_left _ (List.mem_map.mpr ⟨lc, hlc, rfl⟩)))
                            hva₀ hm₀ hhom₀
                            (by simpa only [xsa, List.getElem_append_left hiL] using href_filt)
                            hp_core_eq hrL_props href_par' hcell₀
                          let sgnFnL : Bool → Option IRMClause → IRMStepState := fun b r_opt =>
                            match p.core, r_opt with
                            | none, _ => ⟨none, none⟩
                            | _, none => ⟨none, none⟩
                            | some _, some d' =>
                                ⟨irmApplyLockClause Φ.qprefix (t + 1) (updateAssign a v₀ b) σ d', some true⟩
                          have hstep_core : ∀ b : Bool,
                              (stepRestrictIRMState Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b
                                (restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps)
                                (.resolve piv τ ξ σ iL iR c) p).core =
                              (sgnFnL b (if b then (rsT_xs[iL]'hiL_T).core else (rsF_xs[iL]'hiL_F).core)).core := by
                            intro b; cases b <;> dsimp only [stepRestrictIRMState, sgnFnL] <;>
                              rw [hp_c, hp_l] <;> simp only [Bool.false_eq_true, ↓reduceIte]
                            · rw [hg_parL false]; cases (rsF_xs[iL]'hiL_F).core <;> rfl
                            · rw [hg_parL true]; cases (rsT_xs[iL]'hiL_T).core <;> rfl
                          have hstep_lock : ∀ b : Bool, ∀ d',
                              (if b then (rsT_xs[iL]'hiL_T).core else (rsF_xs[iL]'hiL_F).core) = some d' →
                              (stepRestrictIRMState Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b
                                (restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps)
                                (.resolve piv τ ξ σ iL iR c) p).lock = some false := by
                            intro b d' hd'
                            cases b <;> dsimp only [stepRestrictIRMState] <;> rw [hp_c, hp_l] <;>
                              simp only [Bool.false_eq_true, ↓reduceIte]
                            · rw [hg_parL false, show (rsF_xs[iL]'hiL_F).core = some d' from hd']
                            · rw [hg_parL true, show (rsT_xs[iL]'hiL_T).core = some d' from hd']
                          refine ⟨fun b => ?_, fun dK hdK => ?_⟩
                          · have hb := hl_res.1 b
                            refine ⟨(fun dK hdK => ?_), (fun _ _ h => (by cases h)),
                              (fun _ _ _ h => (by cases h)), (fun _ _ _ _ _ _ h => (by cases h)),
                              fun piv' τ' ξ' σ' iL' iR' c' heq => ?_⟩
                            · rw [hstep_core b] at hdK
                              simpa [IRMStep.clause] using hb.1 dK hdK
                            · injection heq with h1 h2 h3 h4 h5 h6 hc; subst h1 h2 h3 h4 h5 h6 hc
                              refine ⟨hiL, hiR, hex_piv, hdom_ok, hpL_in, hpR_in, hceq_raw,
                                (fun hlk hsome => by
                                  rw [hstep_core b] at hsome
                                  obtain ⟨d', hd', _⟩ := (hb.2 hsome).2
                                  rw [hstep_lock b d' hd'] at hlk; cases hlk),
                                (fun _ hsome => ?_),
                                (fun hlk hsome => by
                                  rw [hstep_core b] at hsome
                                  obtain ⟨d', hd', _⟩ := (hb.2 hsome).2
                                  rw [hstep_lock b d' hd'] at hlk; cases hlk)⟩
                              rw [hstep_core b] at hsome
                              obtain ⟨d', hd', href_d', hc_eq⟩ := (hb.2 hsome).2
                              have hd'_b :
                                  let rs := restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps
                                  (rs[iL]'(hrlen b ▸ hiL)).core = some d' := by
                                cases b <;> simpa [rsF_xs, rsT_xs, aF, aT] using hd'
                              exact ⟨d', hd'_b, href_d', (hstep_core b).trans hc_eq⟩
                          · obtain ⟨hc, href⟩ := hl_res.2 dK hdK
                            dsimp only; rw [hstep_core false, hstep_core true]
                            exact ⟨hc, fun b dK' hdK' => by
                              rw [hstep_core b] at hdK'; exact href b dK' hdK'⟩
                        · obtain ⟨d₀, hd₀_raw, href_filt, hp_lock_eq⟩ := hp_lockT hp_l (by rw [hp_c]; rfl)
                          have hd₀ : (ps[iR]'hiR_ps).core = some d₀ := by
                            simpa only [psa, List.getElem_append_left hiR_ps] using hd₀_raw
                          have hp_core_eq : p.core = irmApplyLockClause Φ.qprefix t a ξ d₀ := by
                            simpa only [psa, List.getElem_append_left hiR_ps] using hp_lock_eq
                          obtain ⟨hva₀, hm₀, hhom₀, _⟩ := (hinv_xs.2.2 iR hiR).2.1 d₀ hd₀
                          obtain ⟨hcell₀, href_par⟩ := ih_cell iR hiR hiR_ps hiR_F hiR_T d₀ hd₀
                          have href_par' : ∀ b : Bool, ∀ d₀',
                              (if b then (rsT_xs[iR]'hiR_T).core else (rsF_xs[iR]'hiR_F).core) = some d₀' →
                              irmClauseRefines d₀' d₀ := fun b d₀' h => href_par b d₀' h
                          have hl_res := irmUniv_resolve_locked hv₀_mem hlev huv hξ_can hwfR
                            (fun lc hlc => hce.2 _ (List.mem_append_right _ (List.mem_map.mpr ⟨lc, hlc, rfl⟩)))
                            hva₀ hm₀ hhom₀
                            (by simpa only [xsa, List.getElem_append_left hiR] using href_filt)
                            hp_core_eq hrR_props href_par' hcell₀
                          let sgnFnR : Bool → Option IRMClause → IRMStepState := fun b r_opt =>
                            match p.core, r_opt with
                            | none, _ => ⟨none, none⟩
                            | _, none => ⟨none, none⟩
                            | some _, some d' =>
                                ⟨irmApplyLockClause Φ.qprefix (t + 1) (updateAssign a v₀ b) ξ d', some false⟩
                          have hstep_core : ∀ b : Bool,
                              (stepRestrictIRMState Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b
                                (restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps)
                                (.resolve piv τ ξ σ iL iR c) p).core =
                              (sgnFnR b (if b then (rsT_xs[iR]'hiR_T).core else (rsF_xs[iR]'hiR_F).core)).core := by
                            intro b; cases b <;> dsimp only [stepRestrictIRMState, sgnFnR] <;>
                              rw [hp_c, hp_l] <;> simp only [↓reduceIte]
                            · rw [hg_parR false]; cases (rsF_xs[iR]'hiR_F).core <;> rfl
                            · rw [hg_parR true]; cases (rsT_xs[iR]'hiR_T).core <;> rfl
                          have hstep_lock : ∀ b : Bool, ∀ d',
                              (if b then (rsT_xs[iR]'hiR_T).core else (rsF_xs[iR]'hiR_F).core) = some d' →
                              (stepRestrictIRMState Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b
                                (restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps)
                                (.resolve piv τ ξ σ iL iR c) p).lock = some true := by
                            intro b d' hd'
                            cases b <;> dsimp only [stepRestrictIRMState] <;> rw [hp_c, hp_l] <;>
                              simp only [↓reduceIte]
                            · rw [hg_parR false, show (rsF_xs[iR]'hiR_F).core = some d' from hd']
                            · rw [hg_parR true, show (rsT_xs[iR]'hiR_T).core = some d' from hd']
                          refine ⟨fun b => ?_, fun dK hdK => ?_⟩
                          · have hb := hl_res.1 b
                            refine ⟨(fun dK hdK => ?_), (fun _ _ h => (by cases h)),
                              (fun _ _ _ h => (by cases h)), (fun _ _ _ _ _ _ h => (by cases h)),
                              fun piv' τ' ξ' σ' iL' iR' c' heq => ?_⟩
                            · rw [hstep_core b] at hdK
                              simpa [IRMStep.clause] using hb.1 dK hdK
                            · injection heq with h1 h2 h3 h4 h5 h6 hc; subst h1 h2 h3 h4 h5 h6 hc
                              refine ⟨hiL, hiR, hex_piv, hdom_ok, hpL_in, hpR_in, hceq_raw,
                                (fun hlk hsome => by
                                  rw [hstep_core b] at hsome
                                  obtain ⟨d', hd', _⟩ := (hb.2 hsome).2
                                  rw [hstep_lock b d' hd'] at hlk; cases hlk),
                                (fun hlk hsome => by
                                  rw [hstep_core b] at hsome
                                  obtain ⟨d', hd', _⟩ := (hb.2 hsome).2
                                  rw [hstep_lock b d' hd'] at hlk; cases hlk),
                                (fun _ hsome => ?_)⟩
                              rw [hstep_core b] at hsome
                              obtain ⟨d', hd', href_d', hc_eq⟩ := (hb.2 hsome).2
                              have hd'_b :
                                  let rs := restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps
                                  (rs[iR]'(hrlen b ▸ hiR)).core = some d' := by
                                cases b <;> simpa [rsF_xs, rsT_xs, aF, aT] using hd'
                              exact ⟨d', hd'_b, href_d', (hstep_core b).trans hc_eq⟩
                          · obtain ⟨hc, href⟩ := hl_res.2 dK hdK
                            dsimp only; rw [hstep_core false, hstep_core true]
                            exact ⟨hc, fun b dK' hdK' => by
                              rw [hstep_core b] at hdK'; exact href b dK' hdK'⟩
                    | none =>
                        obtain ⟨_, dL, dR, hdL_raw, hdR_raw, hpiv_L, hpiv_R, hdPrev_eq⟩ :=
                          hp_unlk hp_l (by rw [hp_c]; rfl)
                        have hdL : (ps[iL]'hiL_ps).core = some dL := by
                          simpa only [psa, List.getElem_append_left hiL_ps] using hdL_raw
                        have hdR : (ps[iR]'hiR_ps).core = some dR := by
                          simpa only [psa, List.getElem_append_left hiR_ps] using hdR_raw
                        have hdK_eq : dPrev =
                            let τL := irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ ξ)
                            let τR := irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ σ)
                            let dL' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix t a σ)
                              (dL.filter (fun l => !irmIsPivotMatch piv true τL l))
                            let dR' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ξ)
                              (dR.filter (fun l => !irmIsPivotMatch piv false τR l))
                            if dL'.isEmpty && dR'.isEmpty then [] else dL' ++ dR' :=
                          Option.some.inj (hp_c.symm.trans (by
                            simpa only [psa, List.getElem_append_left hiL_ps,
                              List.getElem_append_left hiR_ps] using hdPrev_eq))
                        obtain ⟨hvaL, hmL, hhomL, hrefL⟩ := (hinv_xs.2.2 iL hiL).2.1 dL hdL
                        obtain ⟨hvaR, hmR, hhomR, hrefR⟩ := (hinv_xs.2.2 iR hiR).2.1 dR hdR
                        obtain ⟨_, hmPrev, _, _⟩ := hp_core dPrev hp_c
                        obtain ⟨hcellL, href_parL⟩ := ih_cell iL hiL hiL_ps hiL_F hiL_T dL hdL
                        obtain ⟨hcellR, href_parR⟩ := ih_cell iR hiR hiR_ps hiR_F hiR_T dR hdR
                        have hrefL_par' : ∀ b : Bool, ∀ dLn,
                            (if b then (rsT_xs[iL]'hiL_T).core else (rsF_xs[iL]'hiL_F).core) = some dLn →
                            irmClauseRefines dLn dL := fun b dLn h => href_parL b dLn h
                        have hrefR_par' : ∀ b : Bool, ∀ dRn,
                            (if b then (rsT_xs[iR]'hiR_T).core else (rsF_xs[iR]'hiR_F).core) = some dRn →
                            irmClauseRefines dRn dR := fun b dRn h => href_parR b dRn h
                        have hu_res := irmUniv_resolve_unlocked hv₀_mem hlev huv hex_piv hdom_ok
                          hwfL hwfR (fun l => ⟨fun h => hce.1 l h, fun h => hce.2 l h⟩)
                          hvaL hmL hhomL hrefL hvaR hmR hhomR hrefR
                          hpiv_L hpiv_R hmPrev hdK_eq hp_c hp_l hrL_props hrR_props
                          hrefL_par' hrefR_par' hcellL hcellR
                        have hstep_eq : ∀ b : Bool,
                            stepRestrictIRMState Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b
                              (restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps)
                              (.resolve piv τ ξ σ iL iR c) p =
                            irmUnivUnlockedStep Φ.qprefix (t + 1) (updateAssign a v₀ b) piv τ ξ σ
                              (if b then (rsT_xs[iL]'hiL_T).core else (rsF_xs[iL]'hiL_F).core)
                              (if b then (rsT_xs[iR]'hiR_T).core else (rsF_xs[iR]'hiR_F).core) :=
                          fun b => by
                            dsimp only [stepRestrictIRMState]; rw [hp_c, hp_l]
                            simp only [hpiv_ne, ↓reduceIte, hg_parL b, hg_parR b]
                            dsimp only [irmUnivUnlockedStep]
                            cases b <;> rfl
                        refine ⟨fun b => ?_, fun dK hdK => ?_⟩
                        · have hb := hu_res.1 b
                          dsimp only; rw [hstep_eq b]
                          refine ⟨(fun dRes hdRes => ?_), (fun _ _ h => (by cases h)),
                            (fun _ _ _ h => (by cases h)), (fun _ _ _ _ _ _ h => (by cases h)),
                            fun piv' τ' ξ' σ' iL' iR' c' heq => ?_⟩
                          · obtain ⟨h1, h2, h3, h4, _⟩ := hb.1 dRes hdRes
                            simpa using ⟨h1, h2, h3, h4⟩
                          · injection heq with h1 h2 h3 h4 h5 h6 hc; subst h1 h2 h3 h4 h5 h6 hc
                            refine ⟨hiL, hiR, hex_piv, hdom_ok, hpL_in, hpR_in, hceq_raw,
                              (fun hlk hsome => ?_), (fun hlk hsome => ?_), (fun hlk hsome => ?_)⟩
                            · obtain ⟨ht_p, dLn, dRn, hdLn, hdRn, hpL_t, hpR_t, hc_eq⟩ := hb.2.1 hlk hsome
                              have hdLn_b :
                                  let rs := restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps
                                  (rs[iL]'(hrlen b ▸ hiL)).core = some dLn := by
                                cases b <;> simpa [rsF_xs, rsT_xs, aF, aT] using hdLn
                              have hdRn_b :
                                  let rs := restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps
                                  (rs[iR]'(hrlen b ▸ hiR)).core = some dRn := by
                                cases b <;> simpa [rsF_xs, rsT_xs, aF, aT] using hdRn
                              exact ⟨ht_p, dLn, dRn, hdLn_b, hdRn_b, hpL_t, hpR_t, hc_eq⟩
                            · obtain ⟨dLn, hdLn, href_f, hc_eq⟩ := hb.2.2.1 hlk hsome
                              have hdLn_b :
                                  let rs := restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps
                                  (rs[iL]'(hrlen b ▸ hiL)).core = some dLn := by
                                cases b <;> simpa [rsF_xs, rsT_xs, aF, aT] using hdLn
                              exact ⟨dLn, hdLn_b, href_f, hc_eq⟩
                            · obtain ⟨dRn, hdRn, href_f, hc_eq⟩ := hb.2.2.2 hlk hsome
                              have hdRn_b :
                                  let rs := restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ b) v₀ b xs ps
                                  (rs[iR]'(hrlen b ▸ hiR)).core = some dRn := by
                                cases b <;> simpa [rsF_xs, rsT_xs, aF, aT] using hdRn
                              exact ⟨dRn, hdRn_b, href_f, hc_eq⟩
                        · have hdeq : dK = dPrev := Option.some.inj (hdK.symm.trans hp_c)
                          subst hdeq
                          dsimp only; rw [hstep_eq false, hstep_eq true]
                          refine ⟨hu_res.2, fun b dK' hdK' => ?_⟩
                          rw [hstep_eq b] at hdK'
                          exact ((hu_res.1 b).1 dK' hdK').2.2.2.2
          refine ⟨fun b => ?_, fun k hk hk1 hkF hkT dK hdK => ?_⟩
          · dsimp only; rw [hr_app b]
            have hbi := hstep_ok.1 b
            exact irmRoundInv_step_append (ih_inv b) (hpar_live b) hwf_x
              hbi.1 hbi.2.1 hbi.2.2.1 hbi.2.2.2.1 hbi.2.2.2.2
          · by_cases hlt : k < xs.length
            · have hk_ps : k < ps.length := hps_len ▸ hlt
              have hk_F : k < rsF_xs.length := hlenF ▸ hlt
              have hk_T : k < rsT_xs.length := hlenT ▸ hlt
              have hdK' : (ps[k]'hk_ps).core = some dK := by
                simpa [psa, List.getElem_append_left hk_ps] using hdK
              have hres_k := ih_cell k hlt hk_ps hk_F hk_T dK hdK'
              have hrF_rw :
                  let rs := restrictIRMRound Φ.qprefix (t + 1)
                    (updateAssign a v₀ false) v₀ false (xs ++ [x]) (ps ++ [p])
                  rs[k]'hkF = rsF_xs[k]'hk_F := by
                dsimp only; simp only [hr_app false]
                exact List.getElem_append_left hk_F
              have hrT_rw :
                  let rs := restrictIRMRound Φ.qprefix (t + 1)
                    (updateAssign a v₀ true) v₀ true (xs ++ [x]) (ps ++ [p])
                  rs[k]'hkT = rsT_xs[k]'hk_T := by
                dsimp only; simp only [hr_app true]
                exact List.getElem_append_left hk_T
              rw [hrF_rw, hrT_rw]
              exact hres_k
            · have hkeq : k = xs.length := by
                simp only [List.length_append, List.length_singleton] at hk; omega
              subst hkeq
              have hp_eq : psa[xs.length]'hk1 = p := by
                dsimp only [psa]; rw [List.getElem_append_right (Nat.le_of_eq hps_len)]; simp [hps_len]
              have hrF_rw :
                  let rs := restrictIRMRound Φ.qprefix (t + 1)
                    (updateAssign a v₀ false) v₀ false (xs ++ [x]) (ps ++ [p])
                  rs[xs.length]'hkF = rnF := by
                dsimp only; simp only [hr_app false]
                rw [List.getElem_append_right (Nat.le_of_eq hlenF)]; simp [hlenF, rnF, rsF_xs, aF]
              have hrT_rw :
                  let rs := restrictIRMRound Φ.qprefix (t + 1)
                    (updateAssign a v₀ true) v₀ true (xs ++ [x]) (ps ++ [p])
                  rs[xs.length]'hkT = rnT := by
                dsimp only; simp only [hr_app true]
                rw [List.getElem_append_right (Nat.le_of_eq hlenT)]; simp [hlenT, rnT, rsT_xs, aT]
              rw [hp_eq] at hdK
              rw [hrF_rw, hrT_rw]
              have hs := hstep_ok.2 dK hdK
              exact ⟨hs.1, fun b dK' hdK' => hs.2 b dK' (by cases b <;> simpa [rnF, rnT] using hdK')⟩

/-- Prefix induction invariant proving that `extractIRMCalcStrategy π` falsifies `Φ.matrix`
along every existential assignment `e`. -/
theorem irmCalc_strategy_aux_sound {Φ : PCNF} {π : IRMCalcProof Φ} (e : QAssign) :
    ∀ (P_rem : Prefix) (t : Nat) (a : QAssign) (st : List IRMStepState),
      (∀ (i : Nat) (hi : i < P_rem.length),
        ∃ ht : t + i < Φ.qprefix.length, Φ.qprefix[t + i]'ht = P_rem[i]'hi) →
      t + P_rem.length = Φ.qprefix.length →
      irmRoundInv Φ t a π.steps st →
      (∃ (m : Nat) (_hm : m < π.steps.length), ∃ sm, st[m]? = some sm ∧ sm.core = some []) →
      (∀ v ∈ prefixVars Φ.qprefix, levelOf Φ.qprefix v < t →
        a v = (extractIRMCalcStrategy π).playAssign e v) →
      (∀ u, quantOf P_rem u = some .univ →
        (extractIRMCalcStrategy π).resp u e =
          runIRMStrategyAux Φ.qprefix π.steps P_rem t a st u e) →
      evalMatrix Φ.matrix ((extractIRMCalcStrategy π).playAssign e) = false := by
  intro P_rem
  induction P_rem with
  | nil =>
      intro t a st _ hlen hinv hm_ex hagree _
      simp only [List.length_nil, Nat.add_zero] at hlen
      obtain ⟨m, hm, sm, hsm, hsm_core⟩ := hm_ex
      have hm_st : m < st.length := hinv.1 ▸ hm
      have hsm_some : (st[m]'hm_st).core.isSome = true := by
        rw [List.getElem?_eq_getElem hm_st] at hsm
        injection hsm with heq; rw [heq, hsm_core]; rfl
      obtain ⟨j, _, hj', hj'', raw, c, hjc, hjs⟩ := hinv.2.1 m hm hm_st hsm_some
      have hj_ax := (hinv.2.2 j hj').2.2.1 raw c hjc
      have hc_false : QClause.eval raw a = false := by
        rw [QClause.eval_eq_false_iff]
        intro ql hql
        have hql_mem : ql.var ∈ prefixVars Φ.qprefix := Φ.wf_matrix raw hj_ax.1 ql hql
        have hlt : levelOf Φ.qprefix ql.var < t :=
          hlen ▸ levelOf_lt_length_iff_mem_vars.mpr hql_mem
        exact (hj_ax.2.2.2 hjs).1 ql hql hlt
      have heq_eval := evalMatrix_congr (matrix := Φ.matrix)
        (a₁ := (extractIRMCalcStrategy π).playAssign e) (a₂ := a) fun c' hc' l hl => by
          have hmem := Φ.wf_matrix c' hc' l hl
          have hlt := hlen ▸ levelOf_lt_length_iff_mem_vars.mpr hmem
          exact (hagree l.var hmem hlt).symm
      rw [heq_eval, evalMatrix_eq_false_iff]
      exact ⟨raw, hj_ax.1, hc_false⟩
  | cons hd tl ih =>
      intro t a st hmatch hlen hinv hm_ex hagree hresp
      obtain ⟨ht0, hq0⟩ := hmatch 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at ht0 hq0
      have hmatch_tl : ∀ (i : Nat) (hi : i < tl.length),
          ∃ ht : (t + 1) + i < Φ.qprefix.length, Φ.qprefix[(t + 1) + i]'ht = tl[i]'hi := by
        intro i hi
        obtain ⟨ht', hq'⟩ := hmatch (i + 1) (Nat.succ_lt_succ hi)
        exact ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hq'⟩
      have hlen_tl : (t + 1) + tl.length = Φ.qprefix.length := by
        simp only [List.length_cons] at hlen; omega
      let v₀ := (Φ.qprefix[t]'ht0).2
      have hv₀_eq : hd.2 = v₀ := by rw [← hq0]
      have hlev_v₀ : levelOf Φ.qprefix v₀ = t := levelOf_getElem_eq Φ.wf_prefix ht0
      have hv₀_mem : v₀ ∈ prefixVars Φ.qprefix :=
        List.mem_map.mpr ⟨Φ.qprefix[t], List.getElem_mem ht0, rfl⟩
      have hv₀_quant : quantOf Φ.qprefix v₀ = some hd.1 :=
        (quantOf_getElem_eq Φ.wf_prefix ht0).trans (congrArg (fun x => some x.1) hq0)
      have htl_ne_v₀ : ∀ u, quantOf tl u = some .univ → u ≠ hd.2 := by
        intro u hu heq
        have hu_mem : u ∈ prefixVars tl := mem_vars_of_quantOf_eq_some hu
        rcases List.mem_map.mp hu_mem with ⟨⟨_, u'⟩, hmem_tl, rfl⟩
        obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hmem_tl
        obtain ⟨ht_idx, hq_idx⟩ := hmatch_tl idx hidx
        have hlev_idx := levelOf_getElem_eq Φ.wf_prefix ht_idx
        have hvar_eq : (Φ.qprefix[t + 1 + idx]'ht_idx).2 = hd.2 := by rw [hq_idx, hidx_eq]; exact heq
        have hlev_eq := congrArg (levelOf Φ.qprefix) (hvar_eq.trans hv₀_eq)
        rw [hlev_idx, hlev_v₀] at hlev_eq
        omega
      obtain ⟨m, hm, sm, hsm, hsm_core⟩ := hm_ex
      have hm_st : m < st.length := hinv.1 ▸ hm
      have hsm_eq : (st[m]'hm_st).core = some [] := by
        rw [List.getElem?_eq_getElem hm_st] at hsm
        injection hsm with heq; rw [heq, hsm_core]
      cases hq : hd.1 with
      | exist =>
          let b := e v₀
          let a' := updateAssign a v₀ b
          let st' := restrictIRMRound Φ.qprefix (t + 1) a' v₀ b π.steps st
          have hnuv : isUnivVar Φ.qprefix v₀ = false := by
            simp [isUnivVar, hv₀_quant, hq]
          obtain ⟨hinv', hrest_m⟩ := restrictIRMRound_exist hv₀_mem hlev_v₀ hnuv hinv (b := b)
          have hm_st' : m < st'.length := hinv'.1 ▸ hm
          obtain ⟨hsub_m, hlive_m⟩ := hrest_m m hm hm_st hm_st' [] hsm_eq
          obtain ⟨dK', hdK'⟩ := Option.isSome_iff_exists.mp (hlive_m (fun ⟨l, hl, _⟩ => by cases hl))
          have hdK'_nil : dK' = [] := by
            cases hdK'_eq : dK' with
            | nil => rfl
            | cons l _ =>
                exfalso
                have h := (hsub_m _ (hdK'_eq ▸ hdK') l List.mem_cons_self).1
                cases h
          have hm'_ex : ∃ (m' : Nat) (_hm' : m' < π.steps.length), ∃ sm', st'[m']? = some sm' ∧ sm'.core = some [] :=
            ⟨m, hm, st'[m]'hm_st', List.getElem?_eq_getElem hm_st', hdK'.trans (congrArg some hdK'_nil)⟩
          refine ih (t + 1) a' st' hmatch_tl hlen_tl hinv' hm'_ex ?_ ?_
          · intro v hv hlt
            by_cases hvv₀ : v = v₀
            · subst hvv₀
              simp only [a', updateAssign_self, UnivStrategy.playAssign, hv₀_quant, hq, b]
              rfl
            · have hlt_t : levelOf Φ.qprefix v < t := by
                have hne_t : levelOf Φ.qprefix v ≠ t := fun heq =>
                  hvv₀ (levelOf_inj_of_nodup Φ.wf_prefix hv hv₀_mem (heq.trans hlev_v₀.symm))
                omega
              dsimp only [a']
              rw [updateAssign_ne _ hvv₀]
              exact hagree v hv hlt_t
          · intro u hu
            have hne_hd : u ≠ hd.2 := htl_ne_v₀ u hu
            have hu_cons : quantOf (hd :: tl) u = some .univ := by
              rcases hd with ⟨q1, w1⟩
              simp only [quantOf, hne_hd, ↓reduceIte]; exact hu
            have h1 := hresp u hu_cons
            rcases hd with ⟨q1, w1⟩
            dsimp only at hv₀_eq hq
            subst hq
            simpa only [runIRMStrategyAux, ← hv₀_eq, b, a', st'] using h1
      | univ =>
          let b := evalIRMDecision Φ.qprefix (t + 1) a π.steps st v₀
          let a' := updateAssign a v₀ b
          let st' := restrictIRMRound Φ.qprefix (t + 1) a' v₀ b π.steps st
          let rsF := restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ false) v₀ false π.steps st
          let rsT := restrictIRMRound Φ.qprefix (t + 1) (updateAssign a v₀ true) v₀ true π.steps st
          have huv : isUnivVar Φ.qprefix v₀ = true := by
            simp [isUnivVar, hv₀_quant, hq]
          obtain ⟨hinv_b, hcell_k⟩ := restrictIRMRound_univ hv₀_mem hlev_v₀ huv hinv
          have hm_F : m < rsF.length := (hinv_b false).1 ▸ hm
          have hm_T : m < rsT.length := (hinv_b true).1 ▸ hm
          have hcell_m := (hcell_k m hm hm_st hm_F hm_T [] hsm_eq).1
          have hor_m := irmUnivCellProp_empty_iff.mp hcell_m
          have hm'_ex : ∃ (m' : Nat) (_hm' : m' < π.steps.length), ∃ sm', st'[m']? = some sm' ∧ sm'.core = some [] := by
            cases hb : b
            · have hT_ne : (rsT[m]'hm_T).core ≠ some [] := by
                intro hbad
                have hany : evalIRMDecision Φ.qprefix (t + 1) a π.steps st v₀ = true := by
                  dsimp only [evalIRMDecision]
                  exact List.any_eq_true.mpr ⟨_, List.getElem_mem hm_T, decide_eq_true hbad⟩
                dsimp only [b] at hb; rw [hany] at hb; cases hb
              have hstF : st' = rsF := by dsimp only [st', a', rsF]; rw [hb]
              rcases hor_m with hF | hT
              · refine ⟨m, hm, rsF[m]'hm_F, ?_, hF⟩
                rw [hstF]; exact List.getElem?_eq_getElem hm_F
              · exact absurd hT hT_ne
            · have hany : rsT.any (fun sk => decide (sk.core = some [])) = true := by
                dsimp only [b] at hb; exact hb
              have hstT : st' = rsT := by dsimp only [st', a', rsT]; rw [hb]
              obtain ⟨sk, hsk_m, hsk_dec⟩ := List.any_eq_true.mp hany
              obtain ⟨m', hm', hm'_eq⟩ := List.getElem_of_mem hsk_m
              have hm'_len : m' < π.steps.length := (hinv_b true).1 ▸ hm'
              refine ⟨m', hm'_len, sk, ?_, decide_eq_true_eq.mp hsk_dec⟩
              rw [hstT]; exact (List.getElem?_eq_getElem hm').trans (congrArg some hm'_eq)
          refine ih (t + 1) a' st' hmatch_tl hlen_tl (hinv_b b) hm'_ex ?_ ?_
          · intro v hv hlt
            by_cases hvv₀ : v = v₀
            · subst hvv₀
              have hq_cons : quantOf (hd :: tl) v₀ = some .univ := by
                rcases hd with ⟨q1, w1⟩
                dsimp only at hq hv₀_eq
                subst hq; simp [quantOf, hv₀_eq]
              have hr := hresp v₀ hq_cons
              have hb_resp : (extractIRMCalcStrategy π).resp v₀ e = b := by
                rw [hr]
                rcases hd with ⟨q1, w1⟩
                dsimp only at hq hv₀_eq
                subst hq
                simp [runIRMStrategyAux, ← hv₀_eq, b]
              simp only [a', updateAssign_self, UnivStrategy.playAssign, hv₀_quant, hq,
                beq_self_eq_true, ↓reduceIte]
              exact hb_resp.symm
            · have hlt_t : levelOf Φ.qprefix v < t := by
                have hne_t : levelOf Φ.qprefix v ≠ t := fun heq =>
                  hvv₀ (levelOf_inj_of_nodup Φ.wf_prefix hv hv₀_mem (heq.trans hlev_v₀.symm))
                omega
              dsimp only [a']
              rw [updateAssign_ne _ hvv₀]
              exact hagree v hv hlt_t
          · intro u hu
            have hne_hd : u ≠ hd.2 := htl_ne_v₀ u hu
            have hu_cons : quantOf (hd :: tl) u = some .univ := by
              rcases hd with ⟨q1, w1⟩
              simp only [quantOf, hne_hd, ↓reduceIte]; exact hu
            have h1 := hresp u hu_cons
            rcases hd with ⟨q1, w1⟩
            dsimp only at hv₀_eq
            subst hq
            have hneq_u : u ≠ w1 := hne_hd
            dsimp only [st', b, a']
            simpa only [runIRMStrategyAux, ← hv₀_eq, hneq_u, ↓reduceIte] using h1

/-- **Soundness and Constructive Causal Strategy Extraction (`IR(M)-calc`):**
Every valid `IRMCalcProof Φ` constructively yields a causal winning countermodel strategy
`extractIRMCalcStrategy π` falsifying `Φ` against every existential assignment `e`. -/
theorem irmCalc_extracts_winning_strategy {Φ : PCNF} (π : IRMCalcProof Φ) :
    (extractIRMCalcStrategy π).falsifies := by
  intro e
  obtain ⟨hinv0, m, hm, sm, hsm, hcore⟩ := initIRMState_inv π
  exact irmCalc_strategy_aux_sound e Φ.qprefix 0 (fun _ => false) (initIRMState Φ.qprefix π.steps)
    (fun i hi => ⟨by omega, by simp⟩) (by simp) hinv0 ⟨m, hm, sm, hsm, hcore⟩
    (fun _ _ hlt => False.elim (Nat.not_lt_zero _ hlt)) (fun _ _ => rfl)

/-- **Unconditional Soundness of `IR(M)-calc`:**
Every valid `IRMCalcProof Φ` certifies `evalPCNF Φ = false`. -/
theorem irmCalc_sound {Φ : PCNF} (π : IRMCalcProof Φ) : evalPCNF Φ = false :=
  (evalPCNF_eq_false_iff_exists_strategy Φ).mpr
    ⟨extractIRMCalcStrategy π, irmCalc_extracts_winning_strategy π⟩

/-- **Strategy Extraction for `IR-calc`:**
Obtains a causal `UnivStrategy Φ` from any `IRCalcProof Φ` via `irmCalc_p_simulates_irCalc`. -/
noncomputable def extractIRCalcStrategy {Φ : PCNF} (π : IRCalcProof Φ) : UnivStrategy Φ :=
  extractIRMCalcStrategy (Classical.choose (irmCalc_p_simulates_irCalc π))

/-- **Soundness and Causal Strategy Extraction (`IR-calc`):**
Every valid `IRCalcProof Φ` admits a causal winning countermodel strategy falsifying `Φ`. -/
theorem irCalc_extracts_winning_strategy {Φ : PCNF} (π : IRCalcProof Φ) :
    (extractIRCalcStrategy π).falsifies :=
  irmCalc_extracts_winning_strategy (Classical.choose (irmCalc_p_simulates_irCalc π))

/-- **Unconditional Soundness of `IR-calc`:**
Every valid `IRCalcProof Φ` certifies `evalPCNF Φ = false`. -/
theorem irCalc_sound {Φ : PCNF} (π : IRCalcProof Φ) : evalPCNF Φ = false := by
  obtain ⟨π', _⟩ := irmCalc_p_simulates_irCalc π
  exact irmCalc_sound π'

end PNP.IRMStrategySoundness
