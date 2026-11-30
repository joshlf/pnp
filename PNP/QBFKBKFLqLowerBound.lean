import PNP.QBFKBKFLqCore

/-!
# Exponential `LD-Q-Res` Lower Bound for `KBKF-lq` (`kbkflqPCNF`)

This module completes the exponential (`2 ^ n ≤ π.size`) lower bound for long-distance
Q-resolution (`LD-Q-Res`) refutations of the leveled KBKF formula family `kbkflqPCNF n`
(Beyersdorff–Chew–Janota *STACS 2015* / *LMCS 2019*):
- Prunes any `LDQResProof Φ` to the ancestors of its final empty clause, ruling out
  `PermanentDeadLQ` clauses throughout the pruned refutation.
- Applies `restrict_to_f_layer` and `activeAt_struct` to prove `exists_full_clause`:
  every `β : Fin (2 ^ n)` is covered by some clause containing all `n` opposing
  universal literals `oppU n β r` (`r < n`).
- Concludes `ldQRes_kbkflq_exp_lower_bound`: `2 ^ n ≤ π.size`.
-/

namespace PNP.QBFKBKFLqLowerBound

open PNP
open PNP.QBFProofComplexityCore
open PNP.QBFStrategyLowerBounds
open PNP.LongDistanceQResCore
open PNP.QBFKBKFAndIRCalcBounds
open PNP.QBFKBKFLqCore

private def bitAtFin (n : Nat) (β : Fin (2 ^ n)) (r : Nat) : Bool :=
  bitAt β.val r

private def oppU (n : Nat) (β : Fin (2 ^ n)) (r : Nat) : LDLit :=
  ⟨3 * r + 2, if bitAtFin n β r then .neg else .pos⟩

private def satU (n : Nat) (β : Fin (2 ^ n)) (r : Nat) : LDLit :=
  ⟨3 * r + 2, if bitAtFin n β r then .pos else .neg⟩

private def betaAssign (n : Nat) (β : Fin (2 ^ n)) (v : Nat) : Bool :=
  if v < 3 * n ∧ v % 3 = 2 then bitAtFin n β (v / 3)
  else if v < 3 * n ∧ v % 3 = 0 then !bitAtFin n β (v / 3)
  else if v < 3 * n ∧ v % 3 = 1 then bitAtFin n β (v / 3)
  else true

private theorem betaAssign_u {n r : Nat} (β : Fin (2 ^ n)) (hr : r < n) :
    betaAssign n β (3 * r + 2) = bitAtFin n β r := by
  have h1 : 3 * r + 2 < 3 * n := by omega
  have h2 : (3 * r + 2) % 3 = 2 := by omega
  have h3 : (3 * r + 2) / 3 = r := by omega
  simp [betaAssign, h1, h2, h3]

private theorem betaAssign_d {n r : Nat} (β : Fin (2 ^ n)) (hr : r < n) :
    betaAssign n β (3 * r) = !bitAtFin n β r := by
  have h1 : 3 * r < 3 * n := by omega
  have h2 : (3 * r) % 3 = 0 := by omega
  have h3 : (3 * r) / 3 = r := by omega
  simp [betaAssign, h1, h2, h3]

private theorem betaAssign_e {n r : Nat} (β : Fin (2 ^ n)) (hr : r < n) :
    betaAssign n β (3 * r + 1) = bitAtFin n β r := by
  have h1 : 3 * r + 1 < 3 * n := by omega
  have h2 : (3 * r + 1) % 3 = 1 := by omega
  have h3 : (3 * r + 1) / 3 = r := by omega
  simp [betaAssign, h1, h2, h3]

private theorem betaAssign_ge {n v : Nat} (β : Fin (2 ^ n)) (hv : 3 * n ≤ v) :
    betaAssign n β v = true := by
  have h1 : ¬ (v < 3 * n) := by omega
  simp [betaAssign, h1]

private theorem ldLitSat_oppU (n : Nat) (β : Fin (2 ^ n)) (r : Nat) :
    ldLitSat (bitAtFin n β r) (oppU n β r) = false := by
  cases h : bitAtFin n β r <;> simp [oppU, ldLitSat, h]

private def evalStepCoreR (n : Nat) (β : Fin (2 ^ n)) (r : Nat) (l : LDLit) : Bool :=
  decide (l = oppU n β r) ||
    (decide (3 * (r + 1) ≤ l.var) && isExistVar (kbkflqPrefix n) l.var && decide (l.pol = .neg))

private theorem nodup_var_eq {c : LDClause} (hnd : (c.map LDLit.var).Nodup)
    {a b : LDLit} (ha : a ∈ c) (hb : b ∈ c) (hv : a.var = b.var) : a = b := by
  induction c with
  | nil => cases ha
  | cons x xs ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact False.elim (hnd.1 ⟨b, hb', hv.symm⟩)
      · exact False.elim (hnd.1 ⟨a, ha', hv⟩)
      · exact ih hnd.2 ha' hb'

private theorem restrict_to_f_layer_coreR {n r : Nat} (hr : r < n)
    (π : LDQResProof (kbkflqPCNF n)) (β : Fin (2 ^ n)) (st : List LDStepState)
    (hst : ldRoundInv (kbkflqPCNF n) (3 * r + 2)
      (fun v => if v < 3 * r + 2 then betaAssign n β v else false) π.steps st)
    {m : Nat} (_hm : m < π.steps.length)
    (hmin : ∀ j < m, ∀ sj, st[j]? = some sj → sj.core ≠ some []) :
    ∀ k < m, ∀ (_hk : k < π.steps.length) sk dK,
      st[k]? = some sk → sk.core = some dK → ∃ l ∈ dK, evalStepCoreR n β r l = true := by
  intro k hk_lt
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk sk dK hsk hcore
      obtain ⟨hlen, _, hstepsInv⟩ := hst
      have hspec := kbkflq_proof_step_spec π hk
      have hst_k : st[k]'(hlen ▸ hk) = sk := by
        have := List.getElem?_eq_getElem (hlen ▸ hk)
        rw [hsk] at this; exact Option.some.inj this.symm
      have hinv_k := hstepsInv k hk
      have hdk_inv := hinv_k.2.2.2.1 dK (hst_k ▸ hcore)
      cases hs : π.steps[k]'hk with
      | axiomClause raw =>
          have hax := hinv_k.2.2.2.2 raw hs (by rw [hst_k, hcore]; rfl)
          have hvj := hspec.1
          rw [hs] at hvj
          dsimp only [LDStep.isValid, LDStep.clause] at hvj
          obtain ⟨hmem_dec, hnt⟩ := Bool.and_eq_true_iff.mp hvj
          have hc_in : raw ∈ kbkflqMatrix n := of_decide_eq_true hmem_dec
          have hmem_norm := mem_normLDClause_of_nonTaut hnt
          have hkeep_ql : ∀ ql ∈ raw, 3 * r + 2 ≤ ql.var → ql.var < 4 * n + 3 →
              ldLitFromQLit ql ∈ dK := by
            intro ql hql hge hlt
            have hl_in : ldLitFromQLit ql ∈ normLDClause (ldClauseFromQClause raw) :=
              (hmem_norm _).mpr (List.mem_map.mpr ⟨ql, hql, rfl⟩)
            have hlev : 3 * r + 2 ≤ levelOf (kbkflqPrefix n) (ldLitFromQLit ql).var := by
              simpa [ldLitFromQLit, levelOf_kbkflqPrefix hlt] using hge
            obtain ⟨dK', hcore', hl'⟩ := hax.2 (ldLitFromQLit ql) hl_in hlev
            rw [hst_k, hcore] at hcore'
            cases hcore'; exact hl'
          have hdead_ql : ∀ ql ∈ raw, ql.var < 3 * r + 2 → ql.eval
              (fun v => if v < 3 * r + 2 then betaAssign n β v else false) = true → False := by
            intro ql hql hlt hev
            have hlev : levelOf (kbkflqPrefix n) ql.var < 3 * r + 2 := by
              rw [levelOf_kbkflqPrefix (by omega)]; exact hlt
            have hf := hax.1 ql hql hlev
            rw [hf] at hev; cases hev
          rcases kbkflq_matrix_cases hc_in with rfl | ⟨i, hi, hstep⟩ | htail | ⟨i, hi, bU, bZ, rfl⟩
          · cases hb0 : bitAtFin n β 0
            · refine False.elim (hdead_ql ⟨0, true⟩ (by simp) (by dsimp; omega) ?_)
              have hbd := betaAssign_d (r := 0) β (by omega)
              simp only [Nat.mul_zero] at hbd
              simp [QLit.eval, show (0 : Nat) < 3 * r + 2 by omega, hbd, hb0]
            · refine False.elim (hdead_ql ⟨1, true⟩ (by simp) (by dsimp; omega) ?_)
              have hbe := betaAssign_e (r := 0) β (by omega)
              simp only [Nat.mul_zero, Nat.zero_add] at hbe
              simp [QLit.eval, show (1 : Nat) < 3 * r + 2 by omega, hbe, hb0]
          · rcases hstep with rfl | rfl
            · by_cases hir : i < r
              · cases hb_nxt : bitAtFin n β (i + 1)
                · refine False.elim (hdead_ql ⟨3 * (i + 1), true⟩ (by simp; omega) (by dsimp; omega) ?_)
                  simp [QLit.eval, show 3 * (i + 1) < 3 * r + 2 by omega,
                    betaAssign_d β (by omega : i + 1 < n), hb_nxt]
                · refine False.elim (hdead_ql ⟨3 * (i + 1) + 1, true⟩ (by simp; omega) (by dsimp; omega) ?_)
                  simp [QLit.eval, show 3 * (i + 1) + 1 < 3 * r + 2 by omega,
                    betaAssign_e β (by omega : i + 1 < n), hb_nxt]
              · by_cases heq : i = r
                · subst heq
                  cases hbr : bitAtFin n β i
                  · have hl_mem := hkeep_ql ⟨3 * i + 2, true⟩ (by simp) (by dsimp; omega) (by dsimp; omega)
                    refine ⟨⟨3 * i + 2, .pos⟩, hl_mem, ?_⟩
                    simp [evalStepCoreR, oppU, hbr]
                  · refine False.elim (hdead_ql ⟨3 * i, false⟩ (by simp) (by dsimp; omega) ?_)
                    simp [QLit.eval, show 3 * i < 3 * i + 2 by omega, betaAssign_d β hi, hbr]
                · have hl_mem := hkeep_ql ⟨3 * i, false⟩ (by simp) (by dsimp; omega) (by dsimp; omega)
                  have hex := kbkflq_isExist_of_lt (n := n) (v := 3 * i) (by omega)
                    ⟨fun h => by omega, by omega⟩
                  refine ⟨⟨3 * i, .neg⟩, hl_mem, ?_⟩
                  simp [evalStepCoreR, hex, show 3 * (r + 1) ≤ 3 * i by omega]
            · by_cases hir : i < r
              · cases hb_nxt : bitAtFin n β (i + 1)
                · refine False.elim (hdead_ql ⟨3 * (i + 1), true⟩ (by simp; omega) (by dsimp; omega) ?_)
                  simp [QLit.eval, show 3 * (i + 1) < 3 * r + 2 by omega,
                    betaAssign_d β (by omega : i + 1 < n), hb_nxt]
                · refine False.elim (hdead_ql ⟨3 * (i + 1) + 1, true⟩ (by simp; omega) (by dsimp; omega) ?_)
                  simp [QLit.eval, show 3 * (i + 1) + 1 < 3 * r + 2 by omega,
                    betaAssign_e β (by omega : i + 1 < n), hb_nxt]
              · by_cases heq : i = r
                · subst heq
                  cases hbr : bitAtFin n β i
                  · refine False.elim (hdead_ql ⟨3 * i + 1, false⟩ (by simp) (by dsimp; omega) ?_)
                    simp [QLit.eval, show 3 * i + 1 < 3 * i + 2 by omega, betaAssign_e β hi, hbr]
                  · have hl_mem := hkeep_ql ⟨3 * i + 2, false⟩ (by simp) (by dsimp; omega) (by dsimp; omega)
                    refine ⟨⟨3 * i + 2, .neg⟩, hl_mem, ?_⟩
                    simp [evalStepCoreR, oppU, hbr]
                · have hl_mem := hkeep_ql ⟨3 * i + 1, false⟩ (by simp) (by dsimp; omega) (by dsimp; omega)
                  have hex := kbkflq_isExist_of_lt (n := n) (v := 3 * i + 1) (by omega)
                    ⟨fun h => by omega, by omega⟩
                  refine ⟨⟨3 * i + 1, .neg⟩, hl_mem, ?_⟩
                  simp [evalStepCoreR, hex, show 3 * (r + 1) ≤ 3 * i + 1 by omega]
          · rcases htail with rfl | rfl
            · have hl_mem := hkeep_ql ⟨3 * n, false⟩ (by simp) (by dsimp; omega) (by dsimp; omega)
              have hex := kbkflq_isExist_of_lt (n := n) (v := 3 * n) (by omega)
                ⟨fun h => by omega, by omega⟩
              refine ⟨⟨3 * n, .neg⟩, hl_mem, ?_⟩
              simp [evalStepCoreR, hex, show 3 * (r + 1) ≤ 3 * n by omega]
            · have hl_mem := hkeep_ql ⟨3 * n + 1, false⟩ (by simp) (by dsimp; omega) (by dsimp; omega)
              have hex := kbkflq_isExist_of_lt (n := n) (v := 3 * n + 1) (by omega)
                ⟨fun h => by omega, by omega⟩
              refine ⟨⟨3 * n + 1, .neg⟩, hl_mem, ?_⟩
              simp [evalStepCoreR, hex, show 3 * (r + 1) ≤ 3 * n + 1 by omega]
          · have hl_mem := hkeep_ql ⟨3 * n + 3 + i, false⟩ (by simp) (by dsimp; omega) (by dsimp; omega)
            have hex := kbkflq_isExist_of_lt (n := n) (v := 3 * n + 3 + i) (by omega)
              ⟨fun h => by omega, by omega⟩
            refine ⟨⟨3 * n + 3 + i, .neg⟩, hl_mem, ?_⟩
            simp [evalStepCoreR, hex, show 3 * (r + 1) ≤ 3 * n + 3 + i by omega]
      | univRed u₀ idx qc =>
          obtain ⟨hidx, hu_univ, hc_lev, hcore_eq⟩ := hinv_k.2.1 u₀ idx qc hs
          have hst_idx : st[idx]'(hlen ▸ Nat.lt_trans hidx hk) = st[idx]'(hlen ▸ Nat.lt_trans hidx hk) := rfl
          cases hcore_idx : (st[idx]'(hlen ▸ Nat.lt_trans hidx hk)).core with
          | none =>
              rw [hst_k, hcore, hcore_idx] at hcore_eq
              simp at hcore_eq
          | some d0 =>
              have hdK_eq : dK = d0.filter fun l =>
                  !(isUnivVar (kbkflqPrefix n) l.var &&
                    decide (levelOf (kbkflqPrefix n) u₀ ≤ levelOf (kbkflqPrefix n) l.var)) := by
                rw [hst_k, hcore, hcore_idx] at hcore_eq
                exact Option.some.inj hcore_eq
              obtain ⟨l0, hl0_in, hl0_eval⟩ := ih idx hidx (Nat.lt_trans hidx hk_lt)
                (Nat.lt_trans hidx hk) _ d0 (List.getElem?_eq_getElem _) hcore_idx
              have hne_empty : dK ≠ [] := fun he =>
                hmin k hk_lt sk (hst_k ▸ List.getElem?_eq_getElem (hlen ▸ hk)) (hcore.trans (congrArg some he))
              have hu_gt : 3 * r + 2 < levelOf (kbkflqPrefix n) u₀ := by
                by_contra hle
                have hle' : levelOf (kbkflqPCNF n).qprefix u₀ ≤ 3 * r + 2 := Nat.le_of_not_lt hle
                apply hne_empty
                rw [List.eq_nil_iff_forall_not_mem]
                intro l hl_dk
                have hge := (hinv_k.2.2.2.1 dK (hst_k ▸ hcore)).1 l hl_dk
                have hl := hl_dk
                rw [hdK_eq, List.mem_filter] at hl
                by_cases hu : isUnivVar (kbkflqPrefix n) l.var = true
                · have hfilt := hl.2
                  change (!(isUnivVar (kbkflqPrefix n) l.var &&
                    decide (levelOf (kbkflqPrefix n) u₀ ≤ levelOf (kbkflqPrefix n) l.var))) = true at hfilt
                  rw [hu, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not] at hfilt
                  exact hfilt (Nat.le_trans hle' hge)
                · obtain ⟨l', hl'c, hsub⟩ := (hinv_k.2.2.2.1 dK (hst_k ▸ hcore)).2.1 l hl_dk
                  have hl'ex : isExistVar (kbkflqPrefix n) l'.var = true := by
                    have hmem_p : l'.var ∈ prefixVars (kbkflqPrefix n) := hinv_k.1.2.2 l' hl'c
                    rw [kbkflqPrefix_vars_eq, List.mem_range] at hmem_p
                    have hl_ex : isExistVar (kbkflqPrefix n) l.var = true := by
                      apply kbkflq_isExist_of_lt (n := n) (v := l.var) (hsub.1 ▸ hmem_p)
                      constructor
                      · intro ⟨h1, h2⟩
                        have h3 : 3 * (l.var / 3) + 2 = l.var := by omega
                        rw [← h3, kbkflq_isUniv_of_u (n := n) (r := l.var / 3) (by omega)] at hu
                        exact hu rfl
                      · intro heq; rw [heq, kbkflq_isUniv_z] at hu; exact hu rfl
                    exact hsub.1 ▸ hl_ex
                  have hlt_u := hc_lev l' hl'c hl'ex
                  rw [← hsub.1] at hlt_u
                  omega
              refine ⟨l0, hdK_eq ▸ List.mem_filter.mpr ⟨hl0_in, ?_⟩, hl0_eval⟩
              simp only [evalStepCoreR, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hl0_eval
              rcases hl0_eval with rfl | ⟨⟨_, hex⟩, _⟩
              · have hlev_r : levelOf (kbkflqPrefix n) (oppU n β r).var = 3 * r + 2 := by
                  dsimp [oppU]; exact levelOf_kbkflqPrefix (by omega)
                rw [hlev_r]
                simp [show ¬ (levelOf (kbkflqPrefix n) u₀ ≤ 3 * r + 2) by omega]
              · have hnu : isUnivVar (kbkflqPrefix n) l0.var = false := by
                  cases hu0 : isUnivVar (kbkflqPrefix n) l0.var
                  · rfl
                  · rw [kbkflq_not_isExist_of_univ hu0] at hex; cases hex
                rw [hnu, Bool.false_and]; rfl
      | ldResolve piv iL iR qc =>
          obtain ⟨hiL, hiR, hpiv_ex, hnone, hlockF, hlockT⟩ := hinv_k.2.2.1 piv iL iR qc hs
          cases hlk : sk.lock with
          | some b =>
              cases b
              · have hce := hlockF (hst_k ▸ hlk)
                rw [hst_k, hcore] at hce
                exact ih iL hiL (Nat.lt_trans hiL hk_lt) (Nat.lt_trans hiL hk) _ dK
                  (List.getElem?_eq_getElem _) hce.symm
              · have hce := hlockT (hst_k ▸ hlk)
                rw [hst_k, hcore] at hce
                exact ih iR hiR (Nat.lt_trans hiR hk_lt) (Nat.lt_trans hiR hk) _ dK
                  (List.getElem?_eq_getElem _) hce.symm
          | none =>
              have hlk' : (st[k]'(hlen ▸ hk)).lock = none := hst_k ▸ hlk
              obtain ⟨hpiv_ge, dL, dR, hLcore, hRcore, hpivL, hpivR, hmerge⟩ :=
                hnone (by rw [hst_k, hcore]; rfl) hlk'
              have hdK_eq : dK = ldMergeClauses dL dR piv := by
                rw [hst_k, hcore] at hmerge; exact Option.some.inj hmerge
              have hL_inv := (hstepsInv iL (Nat.lt_trans hiL hk)).2.2.2.1 dL hLcore
              have hR_inv := (hstepsInv iR (Nat.lt_trans hiR hk)).2.2.2.1 dR hRcore
              obtain ⟨lL, hlL_in, hlL_eval⟩ := ih iL hiL (Nat.lt_trans hiL hk_lt)
                (Nat.lt_trans hiL hk) _ dL (List.getElem?_eq_getElem _) hLcore
              obtain ⟨lR, hlR_in, hlR_eval⟩ := ih iR hiR (Nat.lt_trans hiR hk_lt)
                (Nat.lt_trans hiR hk) _ dR (List.getElem?_eq_getElem _) hRcore
              have keepExistNeg : ∀ {l : LDLit},
                  (3 * (r + 1) ≤ l.var ∧ isExistVar (kbkflqPrefix n) l.var = true ∧ l.pol = .neg) →
                  l.var ≠ piv → (l ∈ dL ∨ l ∈ dR) →
                  ∃ l' ∈ dK, evalStepCoreR n β r l' = true := by
                intro l ⟨hge, hex, hpol⟩ hne hor
                have hns : ∀ y ∈ dK, y.var = l.var → y.pol ≠ .star := fun y hy hvy =>
                  hdk_inv.2.2.2.2 y hy (hvy ▸ hex)
                have hl_eq : l = ⟨l.var, .neg⟩ := by cases l; cases hpol; rfl
                have hmem_dk : l ∈ dK := by
                  rw [hl_eq] at hor ⊢
                  exact hdK_eq ▸ ldMerge_nonstar_of_no_star hne hor (fun y hy hvy => hns y (hdK_eq ▸ hy) hvy)
                refine ⟨l, hmem_dk, ?_⟩
                simp [evalStepCoreR, hge, hex, hpol]
              have oppU_survives : oppU n β r ∈ dL →
                  ∃ l' ∈ dK, evalStepCoreR n β r l' = true := by
                intro hoppL
                obtain ⟨_, _, hpiv_lt, hpiv_ex', _, _, hcompat, _⟩ := kbkflq_ldResolve_unpack π hk hs
                have hpiv_ge' : 3 * r + 2 ≤ levelOf (kbkflqPrefix n) piv := hpiv_ge
                have hagree : ∀ y ∈ dL ++ dR, y.var = 3 * r + 2 → y.pol = (oppU n β r).pol := by
                  intro y hy hvy
                  rcases List.mem_append.mp hy with hyL | hyR
                  · have hy_eq := nodup_var_eq hL_inv.2.2.2.1 hyL hoppL (by simpa [oppU] using hvy)
                    rw [hy_eq]
                  · obtain ⟨a, ha, hsub_a⟩ := hL_inv.2.1 (oppU n β r) hoppL
                    obtain ⟨b, hb, hsub_b⟩ := hR_inv.2.1 y hyR
                    have ha_v : a.var = 3 * r + 2 := by simpa [oppU] using hsub_a.1.symm
                    have hb_v : b.var = 3 * r + 2 := by rw [← hsub_b.1, hvy]
                    have hne_u : a.var ≠ piv := fun heq => by
                      have h1 : 3 * r + 2 = piv := ha_v ▸ heq
                      rw [← h1, kbkflq_not_isExist_of_univ (kbkflq_isUniv_of_u hr)] at hpiv_ex'
                      cases hpiv_ex'
                    have hpiv_lev : levelOf (kbkflqPrefix n) piv = piv := levelOf_kbkflqPrefix hpiv_lt
                    have hlt_lev : levelOf (kbkflqPrefix n) a.var < levelOf (kbkflqPrefix n) piv := by
                      rw [ha_v, levelOf_kbkflqPrefix (by omega), hpiv_lev]
                      rw [hpiv_lev] at hpiv_ge'
                      have hne3 : (3 * r + 2 : Nat) ≠ piv := ha_v ▸ hne_u
                      omega
                    have hcm := kbkflq_ldResolveCompat_lt_agree hcompat ha hb (by omega) hne_u (Or.inr hlt_lev)
                    have ha_pol : a.pol = (oppU n β r).pol := by
                      rcases hsub_a.2 with hp | hst
                      · exact hp.symm
                      · exact False.elim (hcm.1 hst)
                    rcases hsub_b.2 with hp | hst
                    · rw [hp, ← hcm.2.2, ha_pol]
                    · exact False.elim (hcm.2.1 hst)
                have hopp_pol : (oppU n β r).pol ≠ .star := by
                  cases hbr : bitAtFin n β r <;> simp [oppU, hbr]
                have hne_piv : (3 * r + 2 : Nat) ≠ piv := fun heq => by
                  rw [← heq, kbkflq_not_isExist_of_univ (kbkflq_isUniv_of_u hr)] at hpiv_ex'
                  cases hpiv_ex'
                have hmem_dk : oppU n β r ∈ dK := by
                  have := (ldMerge_only_of_agree (cL := dL) (cR := dR) (piv := piv)
                    (v := 3 * r + 2) hopp_pol hagree).2 hne_piv (Or.inl hoppL)
                  simpa [oppU, hdK_eq] using this
                exact ⟨oppU n β r, hmem_dk, by simp [evalStepCoreR]⟩
              simp only [evalStepCoreR, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hlL_eval hlR_eval
              rcases hlL_eval with rfl | ⟨⟨hgeL, hexL⟩, hpolL⟩
              · exact oppU_survives hlL_in
              · have hneL : lL.var ≠ piv := fun heq => by
                  have heq_lit := nodup_var_eq hL_inv.2.2.2.1 hlL_in hpivL heq
                  rw [heq_lit] at hpolL; cases hpolL
                exact keepExistNeg ⟨hgeL, hexL, hpolL⟩ hneL (Or.inl hlL_in)

private theorem restrict_to_f_layer {n : Nat} (π : LDQResProof (kbkflqPCNF n)) (β : Fin (2 ^ n)) :
    ∃ st : List LDStepState,
      ldRoundInv (kbkflqPCNF n) (3 * n + 2)
        (fun v => if v < 3 * n + 2 then betaAssign n β v else false) π.steps st ∧
      ∃ m < π.steps.length, ∃ sm, st[m]? = some sm ∧ sm.core = some [] := by
  suffices hgen : ∀ t ≤ 3 * n + 2, ∃ st : List LDStepState,
      ldRoundInv (kbkflqPCNF n) t (fun v => if v < t then betaAssign n β v else false) π.steps st ∧
      ∃ m < π.steps.length, ∃ sm, st[m]? = some sm ∧ sm.core = some [] from
    hgen (3 * n + 2) (Nat.le_refl _)
  intro t ht_le
  induction t with
  | zero =>
      obtain ⟨hinv0, hlast⟩ := initLDState_inv π.valid (fun _ => false)
      have ha0 : (fun v => if v < 0 then betaAssign n β v else false) = (fun _ => false) := by
        funext v; simp
      rw [ha0]
      refine ⟨initLDState (kbkflqPrefix n) π.steps, hinv0, ?_⟩
      obtain ⟨stLast, hget, hcore⟩ := hlast π.nonempty π.concludes_empty
      have hlen_pos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      exact ⟨π.steps.length - 1, by omega, stLast, hget, hcore⟩
  | succ t ih =>
      obtain ⟨st, hinv, hex⟩ := ih (by omega)
      obtain ⟨m, ⟨hm_lt, hm_empty⟩, hmin_raw⟩ := exists_min_nat
        (fun j => j < π.steps.length ∧ ∃ sj, st[j]? = some sj ∧ sj.core = some []) hex
      have hmin : ∀ j < m, ∀ sj, st[j]? = some sj → sj.core ≠ some [] := fun j hj sj hsj hco =>
        hmin_raw j hj ⟨Nat.lt_trans hj hm_lt, sj, hsj, hco⟩
      have ht_pref : t < (kbkflqPCNF n).qprefix.length := by
        change t < (kbkflqPrefix n).length; rw [kbkflqPrefix_length]; omega
      have hv₀ : ((kbkflqPCNF n).qprefix[t]'ht_pref).2 = t := kbkflqPrefix_var_at n t ht_pref
      have huniv_m : ∀ (u₀ idx : Nat) (qc : LDClause),
          π.steps[m]'hm_lt = .univRed u₀ idx qc →
          levelOf (kbkflqPrefix n) u₀ ≤ t →
          ∀ st₀ d₀, st[idx]? = some st₀ → st₀.core = some d₀ →
          noSatAt ((kbkflqPCNF n).qprefix[t]'ht_pref).2 (betaAssign n β t) d₀ := by
        intro u₀ idx qc hstep_m _ st₀ d₀ hst₀ hd₀
        rw [hv₀]
        have hinv_saved := hinv
        obtain ⟨hlen, _, hstepsInv⟩ := hinv_saved
        have hm_inv := hstepsInv m hm_lt
        obtain ⟨hidx, _, _, hcore_eq⟩ := hm_inv.2.1 u₀ idx qc hstep_m
        obtain ⟨sm, hsm_get, hsm_core⟩ := hm_empty
        have hst_m : st[m]'(hlen ▸ hm_lt) = sm := by
          have := List.getElem?_eq_getElem (hlen ▸ hm_lt)
          rw [hsm_get] at this; exact Option.some.inj this.symm
        have hst_idx : st[idx]'(hlen ▸ Nat.lt_trans hidx hm_lt) = st₀ := by
          have := List.getElem?_eq_getElem (hlen ▸ Nat.lt_trans hidx hm_lt)
          rw [hst₀] at this; exact Option.some.inj this.symm
        have hd₀_filt : d₀.filter (fun l => !(isUnivVar (kbkflqPrefix n) l.var &&
            decide (levelOf (kbkflqPrefix n) u₀ ≤ levelOf (kbkflqPrefix n) l.var))) = [] := by
          rw [hst_m, hsm_core, hst_idx, hd₀] at hcore_eq
          exact (Option.some.inj hcore_eq).symm
        have hall_univ : ∀ l ∈ d₀, isUnivVar (kbkflqPrefix n) l.var = true := by
          intro l hl
          by_contra hnu
          have hnu' : isUnivVar (kbkflqPrefix n) l.var = false := by
            cases h : isUnivVar (kbkflqPrefix n) l.var <;> [rfl; exact False.elim (hnu h)]
          have : l ∈ [] := hd₀_filt ▸ List.mem_filter.mpr ⟨hl, by simp [hnu']⟩
          simp at this
        by_cases hu_t : t < 3 * n ∧ t % 3 = 2
        · let r := t / 3
          have hr : r < n := by omega
          have ht_eq : 3 * r + 2 = t := by omega
          have hinv_r : ldRoundInv (kbkflqPCNF n) (3 * r + 2)
              (fun v => if v < 3 * r + 2 then betaAssign n β v else false) π.steps st := by
            simpa [ht_eq] using hinv
          obtain ⟨l₀, hl₀_in, hl₀_eval⟩ := restrict_to_f_layer_coreR hr π β st hinv_r hm_lt hmin
            idx hidx (Nat.lt_trans hidx hm_lt) st₀ d₀ hst₀ hd₀
          have hl₀_eq : l₀ = oppU n β r := by
            simp only [evalStepCoreR, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hl₀_eval
            rcases hl₀_eval with rfl | ⟨⟨_, hex⟩, _⟩
            · rfl
            · rw [kbkflq_not_isExist_of_univ (hall_univ l₀ hl₀_in)] at hex; cases hex
          have hd₀_nd := ((hstepsInv idx (Nat.lt_trans hidx hm_lt)).2.2.2.1 d₀ (hst_idx ▸ hd₀)).2.2.2.1
          intro l hl hlv
          have hl_eq : l = oppU n β r := by
            have := nodup_var_eq hd₀_nd hl hl₀_in (by rw [hlv, hl₀_eq]; dsimp [oppU]; omega)
            exact this.trans hl₀_eq
          rw [hl_eq, ← ht_eq, betaAssign_u β hr]
          exact ldLitSat_oppU n β r
        · have hex_t : isExistVar (kbkflqPrefix n) t = true :=
            kbkflq_isExist_of_lt (n := n) (v := t) (by omega) ⟨hu_t, by omega⟩
          intro l hl hlv
          have h1 := hall_univ l hl
          rw [← hlv, kbkflq_not_isExist_of_univ h1] at hex_t
          cases hex_t
      have hstep := restrictLDRound_step π.valid ht_pref
        (fun v => if v < t then betaAssign n β v else false) (betaAssign n β t)
        hinv hm_lt hm_empty hmin huniv_m
      have ha_eq : updateAssign (fun v => if v < t then betaAssign n β v else false)
          ((kbkflqPCNF n).qprefix[t]'ht_pref).2 (betaAssign n β t) =
          (fun v => if v < t + 1 then betaAssign n β v else false) := by
        funext v
        rw [hv₀]
        simp only [updateAssign]
        split_ifs with h1 h2 h3 <;> try rfl
        · subst h1; rfl
        · omega
        · omega
        · have : v = t := by omega
          exact False.elim (h1 this)
      dsimp only at hstep
      rw [ha_eq] at hstep
      exact ⟨_, hstep.1, m, hm_lt, hstep.2⟩

private theorem approx_exist_mem {P : Prefix} {d c : LDClause}
    (happrox : ldClauseApprox d c) (hwf : ldExistWellFormed P c = true)
    {l : LDLit} (hl : l ∈ d) (hex : isExistVar P l.var = true) : l ∈ c := by
  obtain ⟨l', hl'c, hsub⟩ := happrox l hl
  have h1 := List.all_eq_true.mp hwf l' hl'c
  have hex' : isExistVar P l'.var = true := hsub.1 ▸ hex
  simp only [hex', ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at h1
  rcases hsub.2 with hp | hst
  · have hl_eq : l' = l := by cases l; cases l'; cases hsub.1; cases hp; rfl
    exact hl_eq ▸ hl'c
  · exact False.elim (h1.1 hst)

private def hasUStar (n : Nat) (c : LDClause) : Prop :=
  ∃ m < n, ⟨3 * m + 2, .star⟩ ∈ c

private def PermanentDeadLQ (n : Nat) (c : LDClause) : Prop :=
  (⟨3 * n + 2, .star⟩ ∈ c ∧ ∃ m < n, ⟨3 * n + 3 + m, .pos⟩ ∈ c) ∨
  (∃ m < n, ⟨3 * m + 2, .star⟩ ∈ c ∧ ⟨3 * n + 3 + m, .pos⟩ ∈ c) ∨
  (hasUStar n c ∧ (⟨3 * n, .pos⟩ ∈ c ∨ ⟨3 * n + 1, .pos⟩ ∈ c))

private theorem dead_mono_step {n : Nat} (π : LDQResProof (kbkflqPCNF n))
    {j : Nat} (hj : j < π.steps.length) :
    (∀ u idx qc, π.steps[j]'hj = .univRed u idx qc →
      ∃ hi : idx < j,
        PermanentDeadLQ n (π.steps[idx]'(Nat.lt_trans hi hj)).clause →
        PermanentDeadLQ n (π.steps[j]'hj).clause) ∧
    (∀ piv iL iR qc, π.steps[j]'hj = .ldResolve piv iL iR qc →
      ∃ hL : iL < j, ∃ hR : iR < j,
        (PermanentDeadLQ n (π.steps[iL]'(Nat.lt_trans hL hj)).clause ∨
         PermanentDeadLQ n (π.steps[iR]'(Nat.lt_trans hR hj)).clause) →
        PermanentDeadLQ n (π.steps[j]'hj).clause) := by
  constructor
  · intro u idx qc hsj
    obtain ⟨hi, _, _, hu_disj, hcf, hlev⟩ := kbkflq_univRed_unpack π hj hsj
    refine ⟨hi, fun hdead => ?_⟩
    rw [hsj]
    dsimp only [LDStep.clause]
    rw [hcf]
    have hu_le : u ≤ 3 * n + 2 := by
      rcases hu_disj with ⟨hu3, _⟩ | rfl <;> omega
    rcases hdead with ⟨_, m, hm, hfm⟩ | ⟨m, hm, _, hfm⟩ | ⟨⟨m, hm, hum⟩, hde⟩
    · have hex : isExistVar (kbkflqPrefix n) (3 * n + 3 + m) = true :=
        kbkflq_isExist_of_lt (n := n) (v := 3 * n + 3 + m) (by omega) ⟨fun h => by omega, by omega⟩
      have hlt := hlev ⟨3 * n + 3 + m, .pos⟩ hfm hex
      dsimp at hlt; omega
    · have hex : isExistVar (kbkflqPrefix n) (3 * n + 3 + m) = true :=
        kbkflq_isExist_of_lt (n := n) (v := 3 * n + 3 + m) (by omega) ⟨fun h => by omega, by omega⟩
      have hlt := hlev ⟨3 * n + 3 + m, .pos⟩ hfm hex
      dsimp at hlt; omega
    · rcases hde with hd | he
      · have hex : isExistVar (kbkflqPrefix n) (3 * n) = true :=
          kbkflq_isExist_of_lt (n := n) (v := 3 * n) (by omega) ⟨fun h => by omega, by omega⟩
        have hlt := hlev ⟨3 * n, .pos⟩ hd hex
        dsimp at hlt
        have hu_eq : u = 3 * n + 2 := by rcases hu_disj with ⟨_, _⟩ | rfl <;> omega
        subst hu_eq
        refine Or.inr (Or.inr ⟨⟨m, hm, List.mem_filter.mpr ⟨hum, bne_iff_ne.mpr (by dsimp; omega)⟩⟩,
          Or.inl (List.mem_filter.mpr ⟨hd, bne_iff_ne.mpr (by dsimp; omega)⟩)⟩)
      · have hex : isExistVar (kbkflqPrefix n) (3 * n + 1) = true :=
          kbkflq_isExist_of_lt (n := n) (v := 3 * n + 1) (by omega) ⟨fun h => by omega, by omega⟩
        have hlt := hlev ⟨3 * n + 1, .pos⟩ he hex
        dsimp at hlt
        have hu_eq : u = 3 * n + 2 := by rcases hu_disj with ⟨_, _⟩ | rfl <;> omega
        subst hu_eq
        refine Or.inr (Or.inr ⟨⟨m, hm, List.mem_filter.mpr ⟨hum, bne_iff_ne.mpr (by dsimp; omega)⟩⟩,
          Or.inr (List.mem_filter.mpr ⟨he, bne_iff_ne.mpr (by dsimp; omega)⟩)⟩)
  · intro piv iL iR qc hsj
    obtain ⟨hL, hR, _, hpiv_ex, hmL, hmR, hcompat, hcm⟩ := kbkflq_ldResolve_unpack π hj hsj
    have huniqL := (kbkflq_proof_step_spec π (j := iL) (by omega)).2.2.2.2
    have huniqR := (kbkflq_proof_step_spec π (j := iR) (by omega)).2.2.2.2
    refine ⟨hL, hR, fun hdead => ?_⟩
    rw [hsj]
    dsimp only [LDStep.clause]
    rw [hcm]
    let deadSide : ∀ (side : Bool),
        PermanentDeadLQ n (π.steps[if side then iR else iL]'(by cases side <;> dsimp <;> omega)).clause →
        PermanentDeadLQ n (ldMergeClauses (π.steps[iL]'(by omega)).clause
          (π.steps[iR]'(by omega)).clause piv) := by
      intro side hds
      have mkStar : ∀ {v : Nat}, v ≠ piv →
          ⟨v, .star⟩ ∈ (π.steps[if side then iR else iL]'(by cases side <;> dsimp <;> omega)).clause →
          ⟨v, .star⟩ ∈ ldMergeClauses (π.steps[iL]'(by omega)).clause
            (π.steps[iR]'(by omega)).clause piv := by
        intro v hne hv_in
        apply ldMerge_star_keep hne
        cases side
        · exact Or.inl hv_in
        · exact Or.inr hv_in
      have mkSide : ∀ {l : LDLit}, l.var ≠ piv →
          isExistVar (kbkflqPrefix n) l.var = true →
          l ∈ (π.steps[if side then iR else iL]'(by cases side <;> dsimp <;> omega)).clause →
          l ∈ ldMergeClauses (π.steps[iL]'(by omega)).clause
            (π.steps[iR]'(by omega)).clause piv := by
        intro l hne hex hl_in
        refine (kbkflq_ldMerge_lt_mem_iff huniqL huniqR hcompat hne (Or.inl hex)).1.mpr ?_
        cases side
        · exact Or.inl hl_in
        · exact Or.inr hl_in
      have mustLeft : ∀ (hl_pos : ⟨piv, .pos⟩ ∈
          (π.steps[if side then iR else iL]'(by cases side <;> dsimp <;> omega)).clause), side = false := by
        intro hl_pos
        cases side
        · rfl
        · have := congrArg LDLit.pol (huniqR _ hl_pos _ hmR rfl); cases this
      rcases hds with ⟨hzs, m, hm, hfm⟩ | ⟨m, hm, hum, hfm⟩ | ⟨⟨m, hm, hum⟩, hde⟩
      · have hne_z : (3 * n + 2 : Nat) ≠ piv := fun heq => by
          rw [← heq, kbkflq_not_isExist_of_univ (kbkflq_isUniv_z n)] at hpiv_ex; cases hpiv_ex
        have hzs' := mkStar hne_z hzs
        by_cases hpiv_f : piv = 3 * n + 3 + m
        · have hs_eq := mustLeft (hpiv_f ▸ hfm)
          subst hs_eq
          obtain ⟨_, ⟨pZ, hpZ_ns, hzR⟩, _⟩ := kbkflq_neg_f_only_vars π (by omega) hm (hpiv_f ▸ hmR)
          have hlev_z : levelOf (kbkflqPrefix n) (3 * n + 2) < levelOf (kbkflqPrefix n) piv := by
            rw [levelOf_kbkflqPrefix (by omega), hpiv_f, levelOf_kbkflqPrefix (by omega)]; omega
          have hcm_z := kbkflq_ldResolveCompat_lt_agree hcompat hzs hzR rfl hne_z (Or.inr hlev_z)
          exact False.elim (hcm_z.1 rfl)
        · have hfm_ex : isExistVar (kbkflqPrefix n) (3 * n + 3 + m) = true :=
            kbkflq_isExist_of_lt (n := n) (v := 3 * n + 3 + m) (by omega) ⟨fun h => by omega, by omega⟩
          exact Or.inl ⟨hzs', m, hm, mkSide (by dsimp; omega) hfm_ex hfm⟩
      · have hne_u : (3 * m + 2 : Nat) ≠ piv := fun heq => by
          rw [← heq, kbkflq_not_isExist_of_univ (kbkflq_isUniv_of_u hm)] at hpiv_ex; cases hpiv_ex
        have hum' := mkStar hne_u hum
        by_cases hpiv_f : piv = 3 * n + 3 + m
        · have hs_eq := mustLeft (hpiv_f ▸ hfm)
          subst hs_eq
          obtain ⟨⟨pU, _, huR⟩, _⟩ := kbkflq_neg_f_only_vars π (by omega) hm (hpiv_f ▸ hmR)
          have hlev_u : levelOf (kbkflqPrefix n) (3 * m + 2) < levelOf (kbkflqPrefix n) piv := by
            rw [levelOf_kbkflqPrefix (by omega), hpiv_f, levelOf_kbkflqPrefix (by omega)]; omega
          have hcm_u := kbkflq_ldResolveCompat_lt_agree hcompat hum huR rfl hne_u (Or.inr hlev_u)
          exact False.elim (hcm_u.1 rfl)
        · have hfm_ex : isExistVar (kbkflqPrefix n) (3 * n + 3 + m) = true :=
            kbkflq_isExist_of_lt (n := n) (v := 3 * n + 3 + m) (by omega) ⟨fun h => by omega, by omega⟩
          exact Or.inr (Or.inl ⟨m, hm, hum', mkSide (by dsimp; omega) hfm_ex hfm⟩)
      · have hne_u : (3 * m + 2 : Nat) ≠ piv := fun heq => by
          rw [← heq, kbkflq_not_isExist_of_univ (kbkflq_isUniv_of_u hm)] at hpiv_ex; cases hpiv_ex
        have hum' := mkStar hne_u hum
        have hde_case : ∀ (isE : Bool), ⟨lqMainV n isE, .pos⟩ ∈
            (π.steps[if side then iR else iL]'(by cases side <;> dsimp <;> omega)).clause →
            PermanentDeadLQ n (ldMergeClauses (π.steps[iL]'(by omega)).clause
              (π.steps[iR]'(by omega)).clause piv) := by
          intro isE hmem_de
          by_cases hpiv_de : piv = lqMainV n isE
          · have hs_eq := mustLeft (hpiv_de ▸ hmem_de)
            subst hs_eq
            have hmR_de : ⟨3 * n, .neg⟩ ∈ (π.steps[iR]'(by omega)).clause ∨
                ⟨3 * n + 1, .neg⟩ ∈ (π.steps[iR]'(by omega)).clause := by
              cases isE <;> simp only [lqMainV] at hpiv_de
              · exact Or.inl (hpiv_de ▸ hmR)
              · exact Or.inr (hpiv_de ▸ hmR)
            rcases kbkflq_neg_dn_en_cover π iR (by omega) hmR_de m hm with hfmR | ⟨p, huR⟩
            · have hfm_ex : isExistVar (kbkflqPrefix n) (3 * n + 3 + m) = true :=
                kbkflq_isExist_of_lt (n := n) (v := 3 * n + 3 + m) (by omega) ⟨fun h => by omega, by omega⟩
              have hne_fm : (⟨3 * n + 3 + m, .pos⟩ : LDLit).var ≠ piv := by
                dsimp; rw [hpiv_de]; cases isE <;> simp [lqMainV] <;> omega
              have hfm' := (kbkflq_ldMerge_lt_mem_iff huniqL huniqR hcompat hne_fm (Or.inl hfm_ex)).1.mpr
                (Or.inr hfmR)
              exact Or.inr (Or.inl ⟨m, hm, hum', hfm'⟩)
            · have hlev_u : levelOf (kbkflqPrefix n) (3 * m + 2) < levelOf (kbkflqPrefix n) piv := by
                rw [levelOf_kbkflqPrefix (by omega), hpiv_de, levelOf_kbkflqPrefix (by
                  cases isE <;> simp [lqMainV] <;> omega)]
                cases isE <;> simp [lqMainV] <;> omega
              have hcm_u := kbkflq_ldResolveCompat_lt_agree hcompat hum huR rfl hne_u (Or.inr hlev_u)
              exact False.elim (hcm_u.1 rfl)
          · have hde_ex : isExistVar (kbkflqPrefix n) (lqMainV n isE) = true :=
              kbkflq_isExist_of_lt (n := n) (v := lqMainV n isE)
                (by cases isE <;> simp [lqMainV] <;> omega)
                ⟨fun ⟨h1, h2⟩ => by cases isE <;> simp [lqMainV] at h1 h2,
                 by cases isE <;> simp [lqMainV]⟩
            have hde' := mkSide (by dsimp; exact Ne.symm hpiv_de) hde_ex hmem_de
            cases isE <;> simp only [lqMainV] at hde'
            · exact Or.inr (Or.inr ⟨⟨m, hm, hum'⟩, Or.inl hde'⟩)
            · exact Or.inr (Or.inr ⟨⟨m, hm, hum'⟩, Or.inr hde'⟩)
        rcases hde with hd | he
        · exact hde_case false hd
        · exact hde_case true he
    rcases hdead with hL_dead | hR_dead
    · exact deadSide false hL_dead
    · exact deadSide true hR_dead

private inductive ActiveAt (steps : List LDStep) (st : List LDStepState) (root : Nat) : Nat → Prop where
  | root : ActiveAt steps st root root
  | univ {k u₀ idx qc} : ActiveAt steps st root k →
      steps[k]? = some (.univRed u₀ idx qc) → ActiveAt steps st root idx
  | resL {k piv iL iR qc sk} : ActiveAt steps st root k →
      steps[k]? = some (.ldResolve piv iL iR qc) →
      st[k]? = some sk → sk.lock ≠ some true → ActiveAt steps st root iL
  | resR {k piv iL iR qc sk} : ActiveAt steps st root k →
      steps[k]? = some (.ldResolve piv iL iR qc) →
      st[k]? = some sk → sk.lock ≠ some false → ActiveAt steps st root iR

private theorem activeAt_trans {steps : List LDStep} {st : List LDStepState} {a b c : Nat}
    (hab : ActiveAt steps st a b) (hbc : ActiveAt steps st b c) : ActiveAt steps st a c := by
  induction hbc with
  | root => exact hab
  | univ _ hs ih => exact ActiveAt.univ ih hs
  | resL _ hs hsk hlk ih => exact ActiveAt.resL ih hs hsk hlk
  | resR _ hs hsk hlk ih => exact ActiveAt.resR ih hs hsk hlk

private theorem activeAt_lt_and_some {Φ : PCNF} {t : Nat} {a : QAssign}
    {steps : List LDStep} {st : List LDStepState} (hst : ldRoundInv Φ t a steps st)
    {root : Nat} (hroot_lt : root < steps.length)
    (hroot_some : ∃ sr dR, st[root]? = some sr ∧ sr.core = some dR) :
    ∀ {k}, ActiveAt steps st root k →
      k < steps.length ∧ k ≤ root ∧ ∃ sk dK, st[k]? = some sk ∧ sk.core = some dK := by
  intro k hak
  induction hak with
  | root => exact ⟨hroot_lt, Nat.le_refl _, hroot_some⟩
  | @univ k u₀ idx qc _ hstep ih =>
      obtain ⟨hk_lt, hk_le, sk, dK, hsk, hdK⟩ := ih
      obtain ⟨hlen, _, hstepsInv⟩ := hst
      have hs_k : steps[k]'hk_lt = .univRed u₀ idx qc := by
        have := List.getElem?_eq_getElem hk_lt
        rw [hstep] at this; exact Option.some.inj this.symm
      obtain ⟨hidx, _, _, hcore_eq⟩ := (hstepsInv k hk_lt).2.1 u₀ idx qc hs_k
      have hst_k : st[k]'(hlen ▸ hk_lt) = sk := by
        have := List.getElem?_eq_getElem (hlen ▸ hk_lt)
        rw [hsk] at this; exact Option.some.inj this.symm
      cases hci : (st[idx]'(hlen ▸ Nat.lt_trans hidx hk_lt)).core with
      | none => rw [hst_k, hdK, hci] at hcore_eq; simp at hcore_eq
      | some d0 =>
          exact ⟨Nat.lt_trans hidx hk_lt, Nat.le_trans (Nat.le_of_lt hidx) hk_le,
            st[idx]'(hlen ▸ Nat.lt_trans hidx hk_lt), d0, List.getElem?_eq_getElem _, hci⟩
  | @resL k piv iL iR qc sk0 _ hstep hsk0 hnt ih =>
      obtain ⟨hk_lt, hk_le, sk, dK, hsk, hdK⟩ := ih
      obtain ⟨hlen, _, hstepsInv⟩ := hst
      have hsk_eq : sk0 = sk := by rw [hsk0] at hsk; exact Option.some.inj hsk
      have hs_k : steps[k]'hk_lt = .ldResolve piv iL iR qc := by
        have := List.getElem?_eq_getElem hk_lt
        rw [hstep] at this; exact Option.some.inj this.symm
      obtain ⟨hiL, hiR, _, hnone, hlockF, _⟩ := (hstepsInv k hk_lt).2.2.1 piv iL iR qc hs_k
      have hst_k : st[k]'(hlen ▸ hk_lt) = sk := by
        have := List.getElem?_eq_getElem (hlen ▸ hk_lt)
        rw [hsk] at this; exact Option.some.inj this.symm
      cases hlk : sk.lock with
      | some b =>
          cases b
          · have hce := hlockF (hst_k ▸ hlk)
            rw [hst_k, hdK] at hce
            exact ⟨Nat.lt_trans hiL hk_lt, Nat.le_trans (Nat.le_of_lt hiL) hk_le,
              st[iL]'(hlen ▸ Nat.lt_trans hiL hk_lt), dK, List.getElem?_eq_getElem _, hce.symm⟩
          · exact False.elim (hnt (hsk_eq ▸ hlk))
      | none =>
          obtain ⟨_, dL, _, hLcore, _⟩ := hnone (by rw [hst_k, hdK]; rfl) (hst_k ▸ hlk)
          exact ⟨Nat.lt_trans hiL hk_lt, Nat.le_trans (Nat.le_of_lt hiL) hk_le,
            st[iL]'(hlen ▸ Nat.lt_trans hiL hk_lt), dL, List.getElem?_eq_getElem _, hLcore⟩
  | @resR k piv iL iR qc sk0 _ hstep hsk0 hnf ih =>
      obtain ⟨hk_lt, hk_le, sk, dK, hsk, hdK⟩ := ih
      obtain ⟨hlen, _, hstepsInv⟩ := hst
      have hsk_eq : sk0 = sk := by rw [hsk0] at hsk; exact Option.some.inj hsk
      have hs_k : steps[k]'hk_lt = .ldResolve piv iL iR qc := by
        have := List.getElem?_eq_getElem hk_lt
        rw [hstep] at this; exact Option.some.inj this.symm
      obtain ⟨hiL, hiR, _, hnone, _, hlockT⟩ := (hstepsInv k hk_lt).2.2.1 piv iL iR qc hs_k
      have hst_k : st[k]'(hlen ▸ hk_lt) = sk := by
        have := List.getElem?_eq_getElem (hlen ▸ hk_lt)
        rw [hsk] at this; exact Option.some.inj this.symm
      cases hlk : sk.lock with
      | some b =>
          cases b
          · exact False.elim (hnf (hsk_eq ▸ hlk))
          · have hce := hlockT (hst_k ▸ hlk)
            rw [hst_k, hdK] at hce
            exact ⟨Nat.lt_trans hiR hk_lt, Nat.le_trans (Nat.le_of_lt hiR) hk_le,
              st[iR]'(hlen ▸ Nat.lt_trans hiR hk_lt), dK, List.getElem?_eq_getElem _, hce.symm⟩
      | none =>
          obtain ⟨_, _, dR, _, hRcore, _⟩ := hnone (by rw [hst_k, hdK]; rfl) (hst_k ▸ hlk)
          exact ⟨Nat.lt_trans hiR hk_lt, Nat.le_trans (Nat.le_of_lt hiR) hk_le,
            st[iR]'(hlen ▸ Nat.lt_trans hiR hk_lt), dR, List.getElem?_eq_getElem _, hRcore⟩

private theorem activeAt_not_dead {n : Nat} (π : LDQResProof (kbkflqPCNF n))
    {Φ : PCNF} {t : Nat} {a : QAssign} {st : List LDStepState}
    (hinv : ldRoundInv Φ t a π.steps st)
    {m : Nat} (hm : m < π.steps.length)
    (hm_empty : ∃ sm, st[m]? = some sm ∧ sm.core = some [])
    (hm_clause_nd : ¬ PermanentDeadLQ n (π.steps[m]'hm).clause) :
    ∀ {k} (hk : k < π.steps.length), ActiveAt π.steps st m k →
      ¬ PermanentDeadLQ n (π.steps[k]'hk).clause := by
  intro k hk hak hdead
  induction hak with
  | root => exact hm_clause_nd hdead
  | @univ k u₀ idx qc hak_k hstep ih =>
      obtain ⟨hk_lt, _, _, _, _, _⟩ := activeAt_lt_and_some hinv hm
        ⟨_, [], hm_empty.choose_spec.1, hm_empty.choose_spec.2⟩ hak_k
      have hs_k : π.steps[k]'hk_lt = .univRed u₀ idx qc := by
        have := List.getElem?_eq_getElem hk_lt
        rw [hstep] at this; exact Option.some.inj this.symm
      obtain ⟨_, hmono⟩ := (dead_mono_step π hk_lt).1 u₀ idx qc hs_k
      exact ih hk_lt (hmono hdead)
  | @resL k piv iL iR qc sk0 hak_k hstep _ _ ih =>
      obtain ⟨hk_lt, _, _, _, _, _⟩ := activeAt_lt_and_some hinv hm
        ⟨_, [], hm_empty.choose_spec.1, hm_empty.choose_spec.2⟩ hak_k
      have hs_k : π.steps[k]'hk_lt = .ldResolve piv iL iR qc := by
        have := List.getElem?_eq_getElem hk_lt
        rw [hstep] at this; exact Option.some.inj this.symm
      obtain ⟨_, _, hmono⟩ := (dead_mono_step π hk_lt).2 piv iL iR qc hs_k
      exact ih hk_lt (hmono (Or.inl hdead))
  | @resR k piv iL iR qc sk0 hak_k hstep _ _ ih =>
      obtain ⟨hk_lt, _, _, _, _, _⟩ := activeAt_lt_and_some hinv hm
        ⟨_, [], hm_empty.choose_spec.1, hm_empty.choose_spec.2⟩ hak_k
      have hs_k : π.steps[k]'hk_lt = .ldResolve piv iL iR qc := by
        have := List.getElem?_eq_getElem hk_lt
        rw [hstep] at this; exact Option.some.inj this.symm
      obtain ⟨_, _, hmono⟩ := (dead_mono_step π hk_lt).2 piv iL iR qc hs_k
      exact ih hk_lt (hmono (Or.inr hdead))

private theorem kbkflq_isExist_f {n m : Nat} (hm : m < n) :
    isExistVar (kbkflqPrefix n) (3 * n + 3 + m) = true :=
  kbkflq_isExist_of_lt (n := n) (v := 3 * n + 3 + m) (by omega) ⟨fun h => by omega, by omega⟩

private theorem kbkflq_isExist_lqMain (n : Nat) (isE : Bool) :
    isExistVar (kbkflqPrefix n) (lqMainV n isE) = true :=
  kbkflq_isExist_of_lt (n := n) (v := lqMainV n isE)
    (by cases isE <;> simp [lqMainV] <;> omega)
    ⟨fun ⟨h1, h2⟩ => by cases isE <;> simp [lqMainV] at h1 h2,
     by cases isE <;> simp [lqMainV]⟩

private theorem kbkflq_non_tail_dead {n : Nat} (hn : 1 ≤ n) (β : Fin (2 ^ n))
    {raw : QClause}
    (hdead_ql : ∀ ql ∈ raw, ql.var < 3 * n + 2 → ql.eval
      (fun v => if v < 3 * n + 2 then betaAssign n β v else false) = true → False)
    (hcase : raw = [⟨0, true⟩, ⟨1, true⟩] ∨
      ∃ i < n,
        raw = [⟨3 * i, false⟩, ⟨3 * i + 2, true⟩, ⟨3 * i + 3, true⟩, ⟨3 * i + 4, true⟩] ∨
        raw = [⟨3 * i + 1, false⟩, ⟨3 * i + 2, false⟩, ⟨3 * i + 3, true⟩, ⟨3 * i + 4, true⟩]) :
    False := by
  rcases hcase with rfl | ⟨i, _, hstep⟩
  · cases hb0 : bitAtFin n β 0
    · refine hdead_ql ⟨0, true⟩ (by simp) (by dsimp; omega) ?_
      have hbd := betaAssign_d (r := 0) β (by omega)
      simp only [Nat.mul_zero] at hbd
      simp [QLit.eval, show (0 : Nat) < 3 * n + 2 by omega, hbd, hb0]
    · refine hdead_ql ⟨1, true⟩ (by simp) (by dsimp; omega) ?_
      have hbe := betaAssign_e (r := 0) β (by omega)
      simp only [Nat.mul_zero, Nat.zero_add] at hbe
      simp [QLit.eval, show (1 : Nat) < 3 * n + 2 by omega, hbe, hb0]
  · rcases hstep with rfl | rfl <;> by_cases hin : i + 1 < n
    · cases hb_nxt : bitAtFin n β (i + 1)
      · refine hdead_ql ⟨3 * (i + 1), true⟩ (by simp; omega) (by dsimp; omega) ?_
        simp [QLit.eval, show 3 * (i + 1) < 3 * n + 2 by omega, betaAssign_d β hin, hb_nxt]
      · refine hdead_ql ⟨3 * (i + 1) + 1, true⟩ (by simp; omega) (by dsimp; omega) ?_
        simp [QLit.eval, show 3 * (i + 1) + 1 < 3 * n + 2 by omega, betaAssign_e β hin, hb_nxt]
    · have heqn : i + 1 = n := by omega
      have hbg := betaAssign_ge (v := 3 * (i + 1)) β (by omega)
      refine hdead_ql ⟨3 * (i + 1), true⟩ (by simp; omega) (by dsimp; omega) ?_
      simp only [QLit.eval, show 3 * (i + 1) < 3 * n + 2 by omega, ↓reduceIte, hbg]; rfl
    · cases hb_nxt : bitAtFin n β (i + 1)
      · refine hdead_ql ⟨3 * (i + 1), true⟩ (by simp; omega) (by dsimp; omega) ?_
        simp [QLit.eval, show 3 * (i + 1) < 3 * n + 2 by omega, betaAssign_d β hin, hb_nxt]
      · refine hdead_ql ⟨3 * (i + 1) + 1, true⟩ (by simp; omega) (by dsimp; omega) ?_
        simp [QLit.eval, show 3 * (i + 1) + 1 < 3 * n + 2 by omega, betaAssign_e β hin, hb_nxt]
    · have heqn : i + 1 = n := by omega
      have hbg := betaAssign_ge (v := 3 * (i + 1)) β (by omega)
      refine hdead_ql ⟨3 * (i + 1), true⟩ (by simp; omega) (by dsimp; omega) ?_
      simp only [QLit.eval, show 3 * (i + 1) < 3 * n + 2 by omega, ↓reduceIte, hbg]; rfl

private theorem exists_min_k0 {n : Nat} (hn : 1 ≤ n)
    (π : LDQResProof (kbkflqPCNF n)) (β : Fin (2 ^ n))
    (st : List LDStepState)
    (hinv : ldRoundInv (kbkflqPCNF n) (3 * n + 2)
      (fun v => if v < 3 * n + 2 then betaAssign n β v else false) π.steps st)
    {m : Nat} (hm : m < π.steps.length)
    (hm_empty : ∃ sm, st[m]? = some sm ∧ sm.core = some []) :
    ∃ k₀, ∃ (hk₀_lt : k₀ < π.steps.length), ActiveAt π.steps st m k₀ ∧
      ∃ sk₀ d₀, st[k₀]? = some sk₀ ∧ sk₀.core = some d₀ ∧
        (∀ l ∈ d₀, l.var < 3 * n + 3) ∧
        ∃ piv iL iR qc, π.steps[k₀]'hk₀_lt = .ldResolve piv iL iR qc ∧
          sk₀.lock = none ∧ iL < k₀ ∧ iR < k₀ ∧ 3 * n + 3 ≤ piv ∧
          ActiveAt π.steps st k₀ iL ∧ ActiveAt π.steps st k₀ iR := by
  have hex : ∃ k, k < π.steps.length ∧ ActiveAt π.steps st m k ∧
      ∃ sk dK, st[k]? = some sk ∧ sk.core = some dK ∧ ∀ l ∈ dK, l.var < 3 * n + 3 := by
    obtain ⟨sm, hsm, hcore⟩ := hm_empty
    exact ⟨m, hm, ActiveAt.root, sm, [], hsm, hcore, fun l hl => by simp at hl⟩
  obtain ⟨k₀, ⟨hk₀_lt, hak₀, sk₀, d₀, hsk₀, hd₀, hlt_f⟩, hmin⟩ := exists_min_nat _ hex
  obtain ⟨hlen, _, hstepsInv⟩ := hinv
  have hinv_k₀ := hstepsInv k₀ hk₀_lt
  have hst_k₀ : st[k₀]'(hlen ▸ hk₀_lt) = sk₀ := by
    have := List.getElem?_eq_getElem (hlen ▸ hk₀_lt)
    rw [hsk₀] at this; exact Option.some.inj this.symm
  cases hs : π.steps[k₀]'hk₀_lt with
  | axiomClause raw =>
      exfalso
      have hax := hinv_k₀.2.2.2.2 raw hs (by rw [hst_k₀, hd₀]; rfl)
      have hvj := (kbkflq_proof_step_spec π hk₀_lt).1
      rw [hs] at hvj; dsimp only [LDStep.isValid, LDStep.clause] at hvj
      obtain ⟨hmem_dec, hnt⟩ := Bool.and_eq_true_iff.mp hvj
      have hc_in : raw ∈ kbkflqMatrix n := of_decide_eq_true hmem_dec
      have hmem_norm := mem_normLDClause_of_nonTaut hnt
      have hdead_ql : ∀ ql ∈ raw, ql.var < 3 * n + 2 → ql.eval
          (fun v => if v < 3 * n + 2 then betaAssign n β v else false) = true → False := by
        intro ql hql hlt hev
        have hf := hax.1 ql hql (by dsimp only [kbkflqPCNF]; rw [levelOf_kbkflqPrefix (by omega)]; exact hlt)
        rw [hf] at hev; cases hev
      have hkeep_ql : ∀ ql ∈ raw, 3 * n + 2 ≤ ql.var → ql.var < 4 * n + 3 →
          ldLitFromQLit ql ∈ d₀ := by
        intro ql hql hge hlt
        obtain ⟨d', hc', hl'⟩ := hax.2 (ldLitFromQLit ql)
          ((hmem_norm _).mpr (List.mem_map.mpr ⟨ql, hql, rfl⟩))
          (by dsimp only [kbkflqPCNF]; simpa [ldLitFromQLit, levelOf_kbkflqPrefix hlt] using hge)
        rw [hst_k₀, hd₀] at hc'; cases hc'; exact hl'
      rcases kbkflq_matrix_cases hc_in with h0 | h1 | htail | ⟨i, hi, _, _, rfl⟩
      · exact kbkflq_non_tail_dead hn β hdead_ql (Or.inl h0)
      · exact kbkflq_non_tail_dead hn β hdead_ql (Or.inr h1)
      · rcases htail with rfl | rfl
        · have hm0 : ⟨3 * n + 3, .pos⟩ ∈ d₀ := hkeep_ql ⟨3 * n + 3 + 0, true⟩
            (by simp; exact hn) (by dsimp; omega) (by dsimp; omega)
          have hl0 := hlt_f _ hm0
          dsimp only at hl0; omega
        · have hm0 : ⟨3 * n + 3, .pos⟩ ∈ d₀ := hkeep_ql ⟨3 * n + 3 + 0, true⟩
            (by simp; exact hn) (by dsimp; omega) (by dsimp; omega)
          have hl0 := hlt_f _ hm0
          dsimp only at hl0; omega
      · have hmi := hkeep_ql ⟨3 * n + 3 + i, false⟩ (by simp) (by dsimp; omega) (by dsimp; omega)
        have hli := hlt_f _ hmi
        dsimp only [ldLitFromQLit] at hli; omega
  | univRed u₀ idx qc =>
      exfalso
      obtain ⟨hidx, _, _, hcore_eq⟩ := hinv_k₀.2.1 u₀ idx qc hs
      cases hci : (st[idx]'(hlen ▸ Nat.lt_trans hidx hk₀_lt)).core with
      | none => rw [hst_k₀, hd₀, hci] at hcore_eq; simp at hcore_eq
      | some d_idx =>
          have hd_eq : d₀ = d_idx.filter fun l =>
              !(isUnivVar (kbkflqPrefix n) l.var &&
                decide (levelOf (kbkflqPrefix n) u₀ ≤ levelOf (kbkflqPrefix n) l.var)) := by
            rw [hst_k₀, hd₀, hci] at hcore_eq; exact Option.some.inj hcore_eq
          have hak_idx : ActiveAt π.steps st m idx :=
            ActiveAt.univ hak₀ (by rw [List.getElem?_eq_getElem hk₀_lt, hs])
          refine hmin idx hidx ⟨Nat.lt_trans hidx hk₀_lt, hak_idx,
            st[idx]'(hlen ▸ Nat.lt_trans hidx hk₀_lt), d_idx, List.getElem?_eq_getElem _, hci, ?_⟩
          intro l hl
          by_contra hge
          have hge' : 3 * n + 3 ≤ l.var := Nat.le_of_not_lt hge
          have hlt_v := (hstepsInv idx (Nat.lt_trans hidx hk₀_lt)).1.2.2
          have hlt4 : l.var < 4 * n + 3 := by
            obtain ⟨l', hl'c, hsub⟩ := ((hstepsInv idx (Nat.lt_trans hidx hk₀_lt)).2.2.2.1 d_idx hci).2.1 l hl
            have hmp : l'.var ∈ prefixVars (kbkflqPrefix n) := hlt_v l' hl'c
            rw [kbkflqPrefix_vars_eq, List.mem_range] at hmp
            exact hsub.1 ▸ hmp
          have hnu : isUnivVar (kbkflqPrefix n) l.var = false := by
            have hex := kbkflq_isExist_of_lt (n := n) (v := l.var) hlt4 ⟨fun h => by omega, by omega⟩
            cases hu : isUnivVar (kbkflqPrefix n) l.var
            · rfl
            · rw [kbkflq_not_isExist_of_univ hu] at hex; cases hex
          have hl_d0 : l ∈ d₀ := hd_eq ▸ List.mem_filter.mpr ⟨hl, by rw [hnu, Bool.false_and]; rfl⟩
          exact hge (hlt_f l hl_d0)
  | ldResolve piv iL iR qc =>
      obtain ⟨hiL, hiR, hpiv_ex, hnone, hlockF, hlockT⟩ := hinv_k₀.2.2.1 piv iL iR qc hs
      cases hlk : sk₀.lock with
      | some b =>
          exfalso
          cases b
          · have hak_L : ActiveAt π.steps st m iL :=
              ActiveAt.resL hak₀ (by rw [List.getElem?_eq_getElem hk₀_lt, hs]) hsk₀ (by rw [hlk]; decide)
            have hce := hlockF (hst_k₀ ▸ hlk)
            rw [hst_k₀, hd₀] at hce
            exact hmin iL hiL ⟨Nat.lt_trans hiL hk₀_lt, hak_L,
              st[iL]'(hlen ▸ Nat.lt_trans hiL hk₀_lt), d₀, List.getElem?_eq_getElem _, hce.symm, hlt_f⟩
          · have hak_R : ActiveAt π.steps st m iR :=
              ActiveAt.resR hak₀ (by rw [List.getElem?_eq_getElem hk₀_lt, hs]) hsk₀ (by rw [hlk]; decide)
            have hce := hlockT (hst_k₀ ▸ hlk)
            rw [hst_k₀, hd₀] at hce
            exact hmin iR hiR ⟨Nat.lt_trans hiR hk₀_lt, hak_R,
              st[iR]'(hlen ▸ Nat.lt_trans hiR hk₀_lt), d₀, List.getElem?_eq_getElem _, hce.symm, hlt_f⟩
      | none =>
          obtain ⟨hpiv_ge, _, _, _, _, _, _, _⟩ := hnone (by rw [hst_k₀, hd₀]; rfl) (hst_k₀ ▸ hlk)
          have hpiv_lt : piv < 4 * n + 3 := (kbkflq_ldResolve_unpack π hk₀_lt hs).2.2.1
          have hpiv_lev : levelOf (kbkflqPrefix n) piv = piv := levelOf_kbkflqPrefix hpiv_lt
          have hne_z : piv ≠ 3 * n + 2 := fun heq => by
            change isExistVar (kbkflqPrefix n) piv = true at hpiv_ex
            rw [heq, kbkflq_not_isExist_of_univ (kbkflq_isUniv_z n)] at hpiv_ex; cases hpiv_ex
          change 3 * n + 2 ≤ levelOf (kbkflqPrefix n) piv at hpiv_ge
          rw [hpiv_lev] at hpiv_ge
          have hstep_k0 : π.steps[k₀]'hk₀_lt = .ldResolve piv iL iR qc := hs
          have hak_L : ActiveAt π.steps st k₀ iL :=
            ActiveAt.resL ActiveAt.root (by rw [List.getElem?_eq_getElem hk₀_lt, hs]) hsk₀ (by rw [hlk]; decide)
          have hak_R : ActiveAt π.steps st k₀ iR :=
            ActiveAt.resR ActiveAt.root (by rw [List.getElem?_eq_getElem hk₀_lt, hs]) hsk₀ (by rw [hlk]; decide)
          exact ⟨k₀, hk₀_lt, hak₀, sk₀, d₀, hsk₀, hd₀, hlt_f, piv, iL, iR, qc,
            hs, hlk, hiL, hiR, by omega, hak_L, hak_R⟩

private theorem neg_f_core_no_satU {n : Nat} (π : LDQResProof (kbkflqPCNF n))
    (β : Fin (2 ^ n)) (st : List LDStepState)
    (hinv : ldRoundInv (kbkflqPCNF n) (3 * n + 2)
      (fun v => if v < 3 * n + 2 then betaAssign n β v else false) π.steps st) :
    ∀ j (hj : j < π.steps.length) sj dJ,
      st[j]? = some sj → sj.core = some dJ →
      ∀ r < n, ⟨3 * n + 3 + r, .neg⟩ ∈ dJ →
        oppU n β r ∈ (π.steps[j]'hj).clause ∧ satU n β r ∉ (π.steps[j]'hj).clause := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
      intro hj sj dJ hsj hdJ r hr hneg_d
      obtain ⟨hlen, _, hstepsInv⟩ := hinv
      have hspec := kbkflq_proof_step_spec π hj
      have hinv_j := hstepsInv j hj
      have hst_j : st[j]'(hlen ▸ hj) = sj := by
        have := List.getElem?_eq_getElem (hlen ▸ hj)
        rw [hsj] at this; exact Option.some.inj this.symm
      have hfr_ex : isExistVar (kbkflqPrefix n) (3 * n + 3 + r) = true :=
        kbkflq_isExist_of_lt (n := n) (v := 3 * n + 3 + r) (by omega) ⟨fun h => by omega, by omega⟩
      have hneg_c : ⟨3 * n + 3 + r, .neg⟩ ∈ (π.steps[j]'hj).clause :=
        approx_exist_mem (hinv_j.2.2.2.1 dJ (hst_j ▸ hdJ)).2.1 hspec.2.2.1 hneg_d hfr_ex
      obtain ⟨⟨pU, hpU_ns, hu_c⟩, _⟩ := kbkflq_neg_f_only_vars π hj hr hneg_c
      have finishFromNoSat : satU n β r ∉ (π.steps[j]'hj).clause →
          oppU n β r ∈ (π.steps[j]'hj).clause ∧ satU n β r ∉ (π.steps[j]'hj).clause := by
        intro hno
        refine ⟨?_, hno⟩
        cases hbr : bitAtFin n β r <;> cases hpU : pU
        · simpa [oppU, hbr] using (hpU ▸ hu_c)
        · exact absurd (hpU ▸ hu_c) (fun h => hno (by simpa [satU, hbr] using h))
        · exact absurd hpU hpU_ns
        · exact absurd (hpU ▸ hu_c) (fun h => hno (by simpa [satU, hbr] using h))
        · simpa [oppU, hbr] using (hpU ▸ hu_c)
        · exact absurd hpU hpU_ns
      apply finishFromNoSat
      intro hsat_c
      cases hs : π.steps[j]'hj with
      | axiomClause raw =>
          have hax := hinv_j.2.2.2.2 raw hs (by rw [hst_j, hdJ]; rfl)
          have hmem_raw : satU n β r ∈ raw.map ldLitFromQLit := by
            rw [hs] at hsat_c
            dsimp only [LDStep.clause] at hsat_c
            have hvj := hspec.1; rw [hs] at hvj; dsimp only [LDStep.isValid] at hvj
            exact ((mem_normLDClause_of_nonTaut (Bool.and_eq_true_iff.mp hvj).2) _).mp hsat_c
          rcases List.mem_map.mp hmem_raw with ⟨ql, hql, heq⟩
          have hql_lt : ql.var < 3 * n + 2 := by
            have hv := congrArg LDLit.var heq; dsimp [ldLitFromQLit, satU] at hv; rw [hv]; omega
          have hql_f := hax.1 ql hql (by dsimp only [kbkflqPCNF]; rw [levelOf_kbkflqPrefix (by omega)]; exact hql_lt)
          have ha_u : (if ql.var < 3 * n + 2 then betaAssign n β ql.var else false) = bitAtFin n β r := by
            have hv := congrArg LDLit.var heq; dsimp [ldLitFromQLit, satU] at hv
            rw [hv]; simp only [show 3 * r + 2 < 3 * n + 2 by omega, ↓reduceIte, betaAssign_u β hr]
          have hql_s : ql.sign = bitAtFin n β r := by
            have hp := congrArg LDLit.pol heq
            dsimp [ldLitFromQLit, satU] at hp
            cases hb : bitAtFin n β r <;> rw [hb] at hp <;> cases hqs : ql.sign <;>
              simp [hqs] at hp ⊢
          simp only [QLit.eval, ha_u, hql_s, beq_self_eq_true] at hql_f
          cases hql_f
      | univRed u idx qc =>
          obtain ⟨hi, _, _, _, hcf, _⟩ := kbkflq_univRed_unpack π hj hs
          obtain ⟨hidx, _, _, hcore_eq⟩ := hinv_j.2.1 u idx qc hs
          cases hci : (st[idx]'(hlen ▸ Nat.lt_trans hidx hj)).core with
          | none => rw [hst_j, hdJ, hci] at hcore_eq; simp at hcore_eq
          | some d_idx =>
              have hd_eq : dJ = d_idx.filter fun l => !(isUnivVar (kbkflqPrefix n) l.var &&
                  decide (levelOf (kbkflqPrefix n) u ≤ levelOf (kbkflqPrefix n) l.var)) := by
                rw [hst_j, hdJ, hci] at hcore_eq; exact Option.some.inj hcore_eq
              have hneg_idx : ⟨3 * n + 3 + r, .neg⟩ ∈ d_idx :=
                (List.mem_filter.mp (hd_eq ▸ hneg_d)).1
              have ih_idx := ih idx hi (Nat.lt_trans hi hj) _ d_idx (List.getElem?_eq_getElem _) hci r hr hneg_idx
              rw [hs] at hsat_c; dsimp only [LDStep.clause] at hsat_c; rw [hcf] at hsat_c
              exact ih_idx.2 (List.mem_filter.mp hsat_c).1
      | ldResolve piv iL iR qc =>
          obtain ⟨hL, hR, _, _, hmL, hmR, _, hcm⟩ := kbkflq_ldResolve_unpack π hj hs
          obtain ⟨hiL, hiR, hpiv_ex, hnone, hlockF, hlockT⟩ := hinv_j.2.2.1 piv iL iR qc hs
          have hne_u : (3 * r + 2 : Nat) ≠ piv := fun heq => by
            change isExistVar (kbkflqPrefix n) piv = true at hpiv_ex
            rw [← heq, kbkflq_not_isExist_of_univ (kbkflq_isUniv_of_u hr)] at hpiv_ex; cases hpiv_ex
          have checkSide : ∀ (side : Bool),
              oppU n β r ∈ (π.steps[if side then iR else iL]'(by cases side <;> dsimp <;> omega)).clause →
              False := by
            intro side hopp_side
            let cL := (π.steps[iL]'(by omega)).clause
            let cR := (π.steps[iR]'(by omega)).clause
            let comb := cL.filter (·.var != piv) ++ cR.filter (·.var != piv)
            have hmem_comb : oppU n β r ∈ comb := by
              cases side
              · exact List.mem_append_left _
                  (List.mem_filter.mpr ⟨hopp_side, bne_iff_ne.mpr (by dsimp [oppU]; exact hne_u)⟩)
              · exact List.mem_append_right _
                  (List.mem_filter.mpr ⟨hopp_side, bne_iff_ne.mpr (by dsimp [oppU]; exact hne_u)⟩)
            obtain ⟨y, hy_in, hvy, hpy⟩ := (normLDClause_spec comb).2.1 (oppU n β r) hmem_comb
            have hy_c : y ∈ (π.steps[j]'hj).clause := by
              rw [hs]; dsimp only [LDStep.clause]; rw [hcm]; exact hy_in
            have hvar_y : y.var = 3 * r + 2 := by simpa [oppU] using hvy.symm
            have hy_eq : y = satU n β r := hspec.2.2.2.2 y hy_c (satU n β r) hsat_c
              (by dsimp [satU]; exact hvar_y)
            rw [hy_eq] at hpy
            cases hbr : bitAtFin n β r <;> simp [oppU, satU, hbr] at hpy
          cases hlk : sj.lock with
          | some b =>
              cases b
              · have hce := hlockF (hst_j ▸ hlk)
                rw [hst_j, hdJ] at hce
                exact checkSide false (ih iL hL (Nat.lt_trans hL hj) _ dJ
                  (List.getElem?_eq_getElem _) hce.symm r hr hneg_d).1
              · have hce := hlockT (hst_j ▸ hlk)
                rw [hst_j, hdJ] at hce
                exact checkSide true (ih iR hR (Nat.lt_trans hR hj) _ dJ
                  (List.getElem?_eq_getElem _) hce.symm r hr hneg_d).1
          | none =>
              obtain ⟨_, dL, dR, hLcore, hRcore, _, _, hmerge⟩ :=
                hnone (by rw [hst_j, hdJ]; rfl) (hst_j ▸ hlk)
              have hdJ_eq : dJ = ldMergeClauses dL dR piv := by
                rw [hst_j, hdJ] at hmerge; exact Option.some.inj hmerge
              rcases (ldMerge_mem_back (hdJ_eq ▸ hneg_d)).2.1 (by simp) with hL_neg | hR_neg
              · exact checkSide false (ih iL hL (Nat.lt_trans hL hj) _ dL
                  (List.getElem?_eq_getElem _) hLcore r hr hL_neg).1
              · exact checkSide true (ih iR hR (Nat.lt_trans hR hj) _ dR
                  (List.getElem?_eq_getElem _) hRcore r hr hR_neg).1

private theorem res_check_not_in_merged {n r piv iL iR k : Nat} {qc : LDClause}
    (π : LDQResProof (kbkflqPCNF n)) (β : Fin (2 ^ n))
    (hr : r < n) (hk_lt : k < π.steps.length)
    (hL_lt : iL < π.steps.length) (hR_lt : iR < π.steps.length)
    (hs_k : π.steps[k]'hk_lt = .ldResolve piv iL iR qc)
    (hne_u : (3 * r + 2 : Nat) ≠ piv)
    {dK : LDClause} (happrox : ldClauseApprox dK (π.steps[k]'hk_lt).clause)
    (hnd_k : ¬ PermanentDeadLQ n (π.steps[k]'hk_lt).clause)
    (hno_satK : satU n β r ∉ (π.steps[k]'hk_lt).clause)
    (hsat_side : satU n β r ∈ (π.steps[iL]'hL_lt).clause ∨
      satU n β r ∈ (π.steps[iR]'hR_lt).clause)
    (hposK : ⟨3 * n + 3 + r, .pos⟩ ∈ dK) : False := by
  obtain ⟨_, _, _, _, _, _, _, hcm⟩ := kbkflq_ldResolve_unpack π hk_lt hs_k
  have hspec_k := kbkflq_proof_step_spec π hk_lt
  have hpos_cK : ⟨3 * n + 3 + r, .pos⟩ ∈ (π.steps[k]'hk_lt).clause :=
    approx_exist_mem happrox hspec_k.2.2.1 hposK (kbkflq_isExist_f hr)
  let cL := (π.steps[iL]'hL_lt).clause
  let cR := (π.steps[iR]'hR_lt).clause
  let comb := cL.filter (·.var != piv) ++ cR.filter (·.var != piv)
  have hc1 : satU n β r ∈ comb := by
    rcases hsat_side with h | h
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨h, bne_iff_ne.mpr (by dsimp [satU]; exact hne_u)⟩)
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨h, bne_iff_ne.mpr (by dsimp [satU]; exact hne_u)⟩)
  obtain ⟨y, hy_in, hvy, hpy⟩ := (normLDClause_spec comb).2.1 (satU n β r) hc1
  have hy_cK : y ∈ (π.steps[k]'hk_lt).clause := by
    rw [hs_k]; dsimp only [LDStep.clause]; rw [hcm]; exact hy_in
  have hvar_y : y.var = 3 * r + 2 := by simpa [satU] using hvy.symm
  rcases hpy with hp | hst
  · have hy_eq : y = satU n β r := by
      cases y; cases hvar_y; dsimp [satU] at hp ⊢; cases hp; rfl
    exact hno_satK (hy_eq ▸ hy_cK)
  · have hy_eq : y = ⟨3 * r + 2, .star⟩ := by cases y; cases hvar_y; cases hst; rfl
    exact hnd_k (Or.inr (Or.inl ⟨r, hr, hy_eq ▸ hy_cK, hpos_cK⟩))

private theorem no_blocked_sat_f {n : Nat} (π : LDQResProof (kbkflqPCNF n))
    (β : Fin (2 ^ n)) (st : List LDStepState)
    (hinv : ldRoundInv (kbkflqPCNF n) (3 * n + 2)
      (fun v => if v < 3 * n + 2 then betaAssign n β v else false) π.steps st)
    {m : Nat} (hm : m < π.steps.length)
    (hm_empty : ∃ sm, st[m]? = some sm ∧ sm.core = some [])
    (hm_clause_nd : ¬ PermanentDeadLQ n (π.steps[m]'hm).clause)
    {k₀ : Nat} (hk₀_lt : k₀ < π.steps.length) (hak₀ : ActiveAt π.steps st m k₀)
    (hk₀_f : ∃ sk₀ d₀, st[k₀]? = some sk₀ ∧ sk₀.core = some d₀ ∧ ∀ l ∈ d₀, l.var < 3 * n + 3) :
    ∀ k, ActiveAt π.steps st k₀ k →
      ∀ (hk : k < π.steps.length) sk dK, st[k]? = some sk → sk.core = some dK →
      ∀ r < n, ⟨3 * n + 3 + r, .pos⟩ ∈ dK → satU n β r ∉ (π.steps[k]'hk).clause := by
  intro k hak
  induction hak with
  | root =>
      intro hk sk dK hsk hdK r _ hpos
      obtain ⟨sk₀, d₀, hsk₀, hd₀, hlt⟩ := hk₀_f
      rw [hsk₀] at hsk; cases hsk
      rw [hd₀] at hdK; cases hdK
      have := hlt _ hpos; dsimp at this; omega
  | @univ k u₀ idx qc hak_k hstep ih =>
      intro hidx sk_idx d_idx hsk_idx hd_idx r hr hpos_idx _
      obtain ⟨hk_lt, _, sk, dK, hsk, hdK⟩ := activeAt_lt_and_some hinv hk₀_lt
        ⟨hk₀_f.choose, hk₀_f.choose_spec.choose, hk₀_f.choose_spec.choose_spec.1,
         hk₀_f.choose_spec.choose_spec.2.1⟩ hak_k
      have hs_k : π.steps[k]'hk_lt = .univRed u₀ idx qc := by
        have := List.getElem?_eq_getElem hk_lt; rw [hstep] at this; exact Option.some.inj this.symm
      obtain ⟨_, _, _, hu_disj, _, hlev⟩ := kbkflq_univRed_unpack π hk_lt hs_k
      obtain ⟨hlen, _, hstepsInv⟩ := hinv
      have hinv_k := hstepsInv k hk_lt
      have hst_k : st[k]'(hlen ▸ hk_lt) = sk := by
        have := List.getElem?_eq_getElem (hlen ▸ hk_lt); rw [hsk] at this; exact Option.some.inj this.symm
      obtain ⟨hidx_lt, _, _, hcore_eq⟩ := hinv_k.2.1 u₀ idx qc hs_k
      have hst_idx : st[idx]'(hlen ▸ Nat.lt_trans hidx_lt hk_lt) = sk_idx := by
        have := List.getElem?_eq_getElem (hlen ▸ Nat.lt_trans hidx_lt hk_lt)
        rw [hsk_idx] at this; exact Option.some.inj this.symm
      have hfr_ex : isExistVar (kbkflqPrefix n) (3 * n + 3 + r) = true :=
        kbkflq_isExist_of_lt (n := n) (v := 3 * n + 3 + r) (by omega) ⟨fun h => by omega, by omega⟩
      have hfr_in_cidx : ⟨3 * n + 3 + r, .pos⟩ ∈ (π.steps[idx]'(by omega)).clause :=
        approx_exist_mem ((hstepsInv idx hidx).2.2.2.1 d_idx (hst_idx ▸ hd_idx)).2.1
          (kbkflq_proof_step_spec π hidx).2.2.1 hpos_idx hfr_ex
      have hlt_u := hlev _ hfr_in_cidx hfr_ex
      rcases hu_disj with ⟨hu3, _⟩ | rfl <;> (dsimp at hlt_u; omega)
  | @resL k piv iL iR qc sk0 hak_k hstep hsk0 hnt ih =>
      intro hiL skL dL hskL hdL r hr hposL hsatL
      obtain ⟨hk_lt, _, sk, dK, hsk, hdK⟩ := activeAt_lt_and_some hinv hk₀_lt
        ⟨hk₀_f.choose, hk₀_f.choose_spec.choose, hk₀_f.choose_spec.choose_spec.1,
         hk₀_f.choose_spec.choose_spec.2.1⟩ hak_k
      have hs_k : π.steps[k]'hk_lt = .ldResolve piv iL iR qc := by
        have := List.getElem?_eq_getElem hk_lt; rw [hstep] at this; exact Option.some.inj this.symm
      obtain ⟨hL_lt, hR_lt, _, _, hmL, hmR, hcompat, hcm⟩ := kbkflq_ldResolve_unpack π hk_lt hs_k
      have hinv_saved := hinv
      obtain ⟨hlen, _, hstepsInv⟩ := hinv_saved
      have hinv_k := hstepsInv k hk_lt
      have hst_k : st[k]'(hlen ▸ hk_lt) = sk := by
        have := List.getElem?_eq_getElem (hlen ▸ hk_lt); rw [hsk] at this; exact Option.some.inj this.symm
      obtain ⟨_, _, hpiv_ex, hnone, hlockF, _⟩ := hinv_k.2.2.1 piv iL iR qc hs_k
      have hnd_k := activeAt_not_dead π hinv hm hm_empty hm_clause_nd hk_lt (activeAt_trans hak₀ hak_k)
      have hspec_k := kbkflq_proof_step_spec π hk_lt
      have hfr_ex : isExistVar (kbkflqPrefix n) (3 * n + 3 + r) = true :=
        kbkflq_isExist_of_lt (n := n) (v := 3 * n + 3 + r) (by omega) ⟨fun h => by omega, by omega⟩
      have hne_u : (3 * r + 2 : Nat) ≠ piv := fun heq => by
        change isExistVar (kbkflqPrefix n) piv = true at hpiv_ex
        rw [← heq, kbkflq_not_isExist_of_univ (kbkflq_isUniv_of_u hr)] at hpiv_ex; cases hpiv_ex
      have huniqL := (kbkflq_proof_step_spec π (j := iL) (by omega)).2.2.2.2
      have huniqR := (kbkflq_proof_step_spec π (j := iR) (by omega)).2.2.2.2
      have checkNotInMerged : ⟨3 * n + 3 + r, .pos⟩ ∈ dK → False := fun hposK =>
        res_check_not_in_merged π β hr hk_lt (Nat.lt_trans hL_lt hk_lt) (Nat.lt_trans hR_lt hk_lt)
          hs_k hne_u (hinv_k.2.2.2.1 dK (hst_k ▸ hdK)).2.1 hnd_k
          (ih hk_lt sk dK hsk hdK r hr hposK) (Or.inl hsatL) hposK
      have hsk_eq : sk0 = sk := by rw [hsk0] at hsk; exact Option.some.inj hsk
      cases hlk : sk.lock with
      | some b =>
          cases b
          · have hce := hlockF (hst_k ▸ hlk)
            rw [hst_k, hdK] at hce
            have hstL : st[iL]'(hlen ▸ Nat.lt_trans hL_lt hk_lt) = skL := by
              have := List.getElem?_eq_getElem (hlen ▸ Nat.lt_trans hL_lt hk_lt)
              rw [hskL] at this; exact Option.some.inj this.symm
            rw [hstL, hdL] at hce
            exact checkNotInMerged (Option.some.inj hce ▸ hposL)
          · exact False.elim (hnt (hsk_eq ▸ hlk))
      | none =>
          obtain ⟨_, dL', dR', hLcore, hRcore, _, hpivR, hmerge⟩ :=
            hnone (by rw [hst_k, hdK]; rfl) (hst_k ▸ hlk)
          have hstL : st[iL]'(hlen ▸ Nat.lt_trans hL_lt hk_lt) = skL := by
            have := List.getElem?_eq_getElem (hlen ▸ Nat.lt_trans hL_lt hk_lt)
            rw [hskL] at this; exact Option.some.inj this.symm
          have hdL_eq : dL = dL' := by rw [hstL, hdL] at hLcore; exact Option.some.inj hLcore
          have hdK_eq : dK = ldMergeClauses dL' dR' piv := by
            rw [hst_k, hdK] at hmerge; exact Option.some.inj hmerge
          by_cases hpiv_r : piv = 3 * n + 3 + r
          · have hnegR : ⟨3 * n + 3 + r, .neg⟩ ∈ dR' := hpiv_r ▸ hpivR
            have hoppR := (neg_f_core_no_satU π β st hinv iR (Nat.lt_trans hR_lt hk_lt) _ dR'
              (List.getElem?_eq_getElem _) hRcore r hr hnegR).1
            have hlev_u : levelOf (kbkflqPrefix n) (3 * r + 2) < levelOf (kbkflqPrefix n) piv := by
              rw [levelOf_kbkflqPrefix (by omega), hpiv_r, levelOf_kbkflqPrefix (by omega)]; omega
            have hcm_u := kbkflq_ldResolveCompat_lt_agree hcompat hsatL hoppR
              (by dsimp [satU, oppU]) hne_u (Or.inr hlev_u)
            cases hbr : bitAtFin n β r <;> simp [satU, oppU, hbr] at hcm_u
          · have hns_k : ∀ y ∈ dK, y.var = 3 * n + 3 + r → y.pol ≠ .star := fun y hy hvy =>
              (hinv_k.2.2.2.1 dK (hst_k ▸ hdK)).2.2.2.2 y hy (hvy ▸ hfr_ex)
            have hposK : ⟨3 * n + 3 + r, .pos⟩ ∈ dK :=
              hdK_eq ▸ ldMerge_nonstar_of_no_star (Ne.symm hpiv_r) (Or.inl (hdL_eq ▸ hposL))
                (fun y hy hvy => hns_k y (hdK_eq ▸ hy) hvy)
            exact checkNotInMerged hposK
  | @resR k piv iL iR qc sk0 hak_k hstep hsk0 hnf ih =>
      intro hiR skR dR hskR hdR r hr hposR hsatR
      obtain ⟨hk_lt, _, sk, dK, hsk, hdK⟩ := activeAt_lt_and_some hinv hk₀_lt
        ⟨hk₀_f.choose, hk₀_f.choose_spec.choose, hk₀_f.choose_spec.choose_spec.1,
         hk₀_f.choose_spec.choose_spec.2.1⟩ hak_k
      have hs_k : π.steps[k]'hk_lt = .ldResolve piv iL iR qc := by
        have := List.getElem?_eq_getElem hk_lt; rw [hstep] at this; exact Option.some.inj this.symm
      obtain ⟨hL_lt, hR_lt, _, _, hmL, hmR, hcompat, hcm⟩ := kbkflq_ldResolve_unpack π hk_lt hs_k
      have hinv_saved := hinv
      obtain ⟨hlen, _, hstepsInv⟩ := hinv_saved
      have hinv_k := hstepsInv k hk_lt
      have hst_k : st[k]'(hlen ▸ hk_lt) = sk := by
        have := List.getElem?_eq_getElem (hlen ▸ hk_lt); rw [hsk] at this; exact Option.some.inj this.symm
      obtain ⟨_, _, hpiv_ex, hnone, _, hlockT⟩ := hinv_k.2.2.1 piv iL iR qc hs_k
      have hnd_k := activeAt_not_dead π hinv hm hm_empty hm_clause_nd hk_lt (activeAt_trans hak₀ hak_k)
      have hspec_k := kbkflq_proof_step_spec π hk_lt
      have hfr_ex : isExistVar (kbkflqPrefix n) (3 * n + 3 + r) = true :=
        kbkflq_isExist_of_lt (n := n) (v := 3 * n + 3 + r) (by omega) ⟨fun h => by omega, by omega⟩
      have hne_u : (3 * r + 2 : Nat) ≠ piv := fun heq => by
        change isExistVar (kbkflqPrefix n) piv = true at hpiv_ex
        rw [← heq, kbkflq_not_isExist_of_univ (kbkflq_isUniv_of_u hr)] at hpiv_ex; cases hpiv_ex
      have checkNotInMerged : ⟨3 * n + 3 + r, .pos⟩ ∈ dK → False := fun hposK =>
        res_check_not_in_merged π β hr hk_lt (Nat.lt_trans hL_lt hk_lt) (Nat.lt_trans hR_lt hk_lt)
          hs_k hne_u (hinv_k.2.2.2.1 dK (hst_k ▸ hdK)).2.1 hnd_k
          (ih hk_lt sk dK hsk hdK r hr hposK) (Or.inr hsatR) hposK
      have hsk_eq : sk0 = sk := by rw [hsk0] at hsk; exact Option.some.inj hsk
      cases hlk : sk.lock with
      | some b =>
          cases b
          · exact False.elim (hnf (hsk_eq ▸ hlk))
          · have hce := hlockT (hst_k ▸ hlk)
            rw [hst_k, hdK] at hce
            have hstR : st[iR]'(hlen ▸ Nat.lt_trans hR_lt hk_lt) = skR := by
              have := List.getElem?_eq_getElem (hlen ▸ Nat.lt_trans hR_lt hk_lt)
              rw [hskR] at this; exact Option.some.inj this.symm
            rw [hstR, hdR] at hce
            exact checkNotInMerged (Option.some.inj hce ▸ hposR)
      | none =>
          obtain ⟨_, dL', dR', _, hRcore, _, hpivR, hmerge⟩ :=
            hnone (by rw [hst_k, hdK]; rfl) (hst_k ▸ hlk)
          have hstR : st[iR]'(hlen ▸ Nat.lt_trans hR_lt hk_lt) = skR := by
            have := List.getElem?_eq_getElem (hlen ▸ Nat.lt_trans hR_lt hk_lt)
            rw [hskR] at this; exact Option.some.inj this.symm
          have hdR_eq : dR = dR' := by rw [hstR, hdR] at hRcore; exact Option.some.inj hRcore
          have hdK_eq : dK = ldMergeClauses dL' dR' piv := by
            rw [hst_k, hdK] at hmerge; exact Option.some.inj hmerge
          by_cases hpiv_r : piv = 3 * n + 3 + r
          · have hnegR : ⟨3 * n + 3 + r, .neg⟩ ∈ dR' := hpiv_r ▸ hpivR
            have hnd_R := ((hstepsInv iR (Nat.lt_trans hR_lt hk_lt)).2.2.2.1 dR' hRcore).2.2.2.1
            have hp_eq := congrArg LDLit.pol (nodup_var_eq hnd_R (a := ⟨3 * n + 3 + r, .pos⟩)
              (b := ⟨3 * n + 3 + r, .neg⟩) (hdR_eq ▸ hposR) hnegR rfl)
            cases hp_eq
          · have hns_k : ∀ y ∈ dK, y.var = 3 * n + 3 + r → y.pol ≠ .star := fun y hy hvy =>
              (hinv_k.2.2.2.1 dK (hst_k ▸ hdK)).2.2.2.2 y hy (hvy ▸ hfr_ex)
            have hposK : ⟨3 * n + 3 + r, .pos⟩ ∈ dK :=
              hdK_eq ▸ ldMerge_nonstar_of_no_star (Ne.symm hpiv_r) (Or.inr (hdR_eq ▸ hposR))
                (fun y hy hvy => hns_k y (hdK_eq ▸ hy) hvy)
            exact checkNotInMerged hposK

private def HasAnyDE (n : Nat) (c : LDClause) : Prop :=
  ⟨3 * n, .neg⟩ ∈ c ∨ ⟨3 * n + 1, .neg⟩ ∈ c ∨ ⟨3 * n, .pos⟩ ∈ c ∨ ⟨3 * n + 1, .pos⟩ ∈ c

private def FullLQ (n : Nat) (β : Fin (2 ^ n)) (c : LDClause) : Prop :=
  ∀ r < n, oppU n β r ∈ c

private def ActiveStruct (n : Nat) (β : Fin (2 ^ n)) (dK cK : LDClause) : Prop :=
  (∃ m < n, ⟨3 * n + 3 + m, .neg⟩ ∈ dK ∧ oppU n β m ∈ cK) ∨
  ((∀ m < n, ⟨3 * n + 3 + m, .pos⟩ ∈ dK ∨ oppU n β m ∈ cK) ∧
   (∀ m < n, ⟨3 * n + 3 + m, .neg⟩ ∉ dK) ∧
   (HasAnyDE n cK ∨ FullLQ n β cK))

private theorem ldMerge_match_pol_or_star {cL cR : LDClause} {piv v : Nat} {p : LDPol}
    (hne : v ≠ piv) (hm : ⟨v, p⟩ ∈ cL ∨ ⟨v, p⟩ ∈ cR) :
    ⟨v, p⟩ ∈ ldMergeClauses cL cR piv ∨ ⟨v, .star⟩ ∈ ldMergeClauses cL cR piv := by
  let comb := cL.filter (·.var != piv) ++ cR.filter (·.var != piv)
  have hmem_comb : ⟨v, p⟩ ∈ comb := by
    rcases hm with h | h
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨h, bne_iff_ne.mpr hne⟩)
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨h, bne_iff_ne.mpr hne⟩)
  obtain ⟨y, hy_in, hvy, hpy⟩ := (normLDClause_spec comb).2.1 ⟨v, p⟩ hmem_comb
  rcases hpy with hp | hst
  · have : y = ⟨v, p⟩ := by cases y; cases hvy; cases hp; rfl
    exact Or.inl (this ▸ hy_in)
  · have : y = ⟨v, .star⟩ := by cases y; cases hvy; cases hst; rfl
    exact Or.inr (this ▸ hy_in)

private theorem merge_keeps_oppU_of_hasDE {n : Nat} (π : LDQResProof (kbkflqPCNF n))
    (β : Fin (2 ^ n)) (st : List LDStepState)
    (hinv : ldRoundInv (kbkflqPCNF n) (3 * n + 2)
      (fun v => if v < 3 * n + 2 then betaAssign n β v else false) π.steps st)
    {m : Nat} (hm : m < π.steps.length)
    (hm_empty : ∃ sm, st[m]? = some sm ∧ sm.core = some [])
    (hm_clause_nd : ¬ PermanentDeadLQ n (π.steps[m]'hm).clause)
    {k₀ : Nat} (_hk₀_lt : k₀ < π.steps.length) (hak₀ : ActiveAt π.steps st m k₀)
    {k : Nat} (hk_lt : k < π.steps.length) (hak_k : ActiveAt π.steps st k₀ k)
    {piv iL iR : Nat} {qc : LDClause} (hL_lt : iL < π.steps.length) (hR_lt : iR < π.steps.length)
    (hs_k : π.steps[k]'hk_lt = .ldResolve piv iL iR qc)
    {side : Bool} {sIdx : Nat} (hsIdx_lt : sIdx < π.steps.length)
    (hsIdx_eq : sIdx = if side then iR else iL)
    (hde_side : HasAnyDE n (π.steps[sIdx]'hsIdx_lt).clause)
    {r : Nat} (hr : r < n)
    (hopp_side : oppU n β r ∈ (π.steps[sIdx]'hsIdx_lt).clause) :
    oppU n β r ∈ (π.steps[k]'hk_lt).clause := by
  obtain ⟨_, _, _, hpiv_ex, hmL, hmR, hcompat, hcm⟩ := kbkflq_ldResolve_unpack π hk_lt hs_k
  have huniqL := (kbkflq_proof_step_spec π hL_lt).2.2.2.2
  have huniqR := (kbkflq_proof_step_spec π hR_lt).2.2.2.2
  have hnd_k := activeAt_not_dead π hinv hm hm_empty hm_clause_nd hk_lt (activeAt_trans hak₀ hak_k)
  have hne_u : (3 * r + 2 : Nat) ≠ piv := fun heq => by
    rw [← heq, kbkflq_not_isExist_of_univ (kbkflq_isUniv_of_u hr)] at hpiv_ex; cases hpiv_ex
  have hstep_c : (π.steps[k]'hk_lt).clause =
      ldMergeClauses (π.steps[iL]'hL_lt).clause (π.steps[iR]'hR_lt).clause piv := by
    rw [hs_k]; exact hcm
  rw [hstep_c]
  have hor_opp : oppU n β r ∈ (π.steps[iL]'hL_lt).clause ∨
      oppU n β r ∈ (π.steps[iR]'hR_lt).clause := by
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte] at hsIdx_eq
      exact Or.inl (by simpa [hsIdx_eq] using hopp_side)
    · simp only [↓reduceIte] at hsIdx_eq
      exact Or.inr (by simpa [hsIdx_eq] using hopp_side)
  rcases ldMerge_match_pol_or_star (cL := (π.steps[iL]'hL_lt).clause)
      (cR := (π.steps[iR]'hR_lt).clause) (piv := piv) (v := 3 * r + 2)
      (p := (oppU n β r).pol) hne_u hor_opp with hok | hstar
  · exact hok
  · exfalso
    have hstar_k : ⟨3 * r + 2, .star⟩ ∈ (π.steps[k]'hk_lt).clause := hstep_c ▸ hstar
    have checkNeg : ∀ (isE : Bool),
        ⟨lqMainV n isE, .neg⟩ ∈ (π.steps[sIdx]'hsIdx_lt).clause → False := by
      intro isE hneg
      by_cases hpiv_de : piv = lqMainV n isE
      · cases side
        · simp only [Bool.false_eq_true, ↓reduceIte] at hsIdx_eq
          have hnegL : ⟨lqMainV n isE, .neg⟩ ∈ (π.steps[iL]'hL_lt).clause := by
            simpa [hsIdx_eq] using hneg
          have hmL' : ⟨lqMainV n isE, .pos⟩ ∈ (π.steps[iL]'hL_lt).clause := hpiv_de ▸ hmL
          have := congrArg LDLit.pol (huniqL _ hmL' _ hnegL rfl); cases this
        · simp only [↓reduceIte] at hsIdx_eq
          have hoppR : oppU n β r ∈ (π.steps[iR]'hR_lt).clause := by
            simpa [hsIdx_eq] using hopp_side
          have hagree : ∀ y ∈ (π.steps[iL]'hL_lt).clause ++ (π.steps[iR]'hR_lt).clause,
              y.var = 3 * r + 2 → y.pol = (oppU n β r).pol := by
            intro y hy hvy
            rcases List.mem_append.mp hy with hyL | hyR
            · have hlev_u : levelOf (kbkflqPrefix n) (3 * r + 2) < levelOf (kbkflqPrefix n) piv := by
                rw [levelOf_kbkflqPrefix (by omega), hpiv_de, levelOf_kbkflqPrefix (by
                  cases isE <;> simp [lqMainV] <;> omega)]
                cases isE <;> simp [lqMainV] <;> omega
              exact (kbkflq_ldResolveCompat_lt_agree hcompat hyL hoppR
                (by simpa [oppU] using hvy) (by rw [hvy]; exact hne_u)
                (Or.inr (by rw [hvy]; exact hlev_u))).2.2
            · exact congrArg LDLit.pol (huniqR _ hyR _ hoppR (by simpa [oppU] using hvy))
          have hpol_ns : (oppU n β r).pol ≠ .star := by cases hbr : bitAtFin n β r <;> simp [oppU, hbr]
          exact hpol_ns ((ldMerge_only_of_agree hpol_ns hagree).1 ⟨3 * r + 2, .star⟩ hstar rfl).symm
      · have hnegK : ⟨lqMainV n isE, .neg⟩ ∈ (π.steps[k]'hk_lt).clause := by
          rw [hstep_c]
          refine (kbkflq_ldMerge_lt_mem_iff huniqL huniqR hcompat (by dsimp; exact Ne.symm hpiv_de)
            (Or.inl (kbkflq_isExist_lqMain n isE))).1.mpr ?_
          cases side
          · simp only [Bool.false_eq_true, ↓reduceIte] at hsIdx_eq
            exact Or.inl (by simpa [hsIdx_eq] using hneg)
          · simp only [↓reduceIte] at hsIdx_eq
            exact Or.inr (by simpa [hsIdx_eq] using hneg)
        obtain ⟨_, _, _, hns⟩ := (kbkflq_neg_de_inv π k hk_lt n (Nat.le_refl n) isE hnegK).2.2
          ⟨3 * r + 2, .star⟩ hstar_k (by dsimp; omega)
        exact hns rfl
    have checkPos : ∀ (isE : Bool),
        ⟨lqMainV n isE, .pos⟩ ∈ (π.steps[sIdx]'hsIdx_lt).clause → False := by
      intro isE hpos
      by_cases hpiv_de : piv = lqMainV n isE
      · cases side
        · simp only [Bool.false_eq_true, ↓reduceIte] at hsIdx_eq
          have hoppL : oppU n β r ∈ (π.steps[iL]'hL_lt).clause := by
            simpa [hsIdx_eq] using hopp_side
          have hagree : ∀ y ∈ (π.steps[iL]'hL_lt).clause ++ (π.steps[iR]'hR_lt).clause,
              y.var = 3 * r + 2 → y.pol = (oppU n β r).pol := by
            intro y hy hvy
            rcases List.mem_append.mp hy with hyL | hyR
            · exact congrArg LDLit.pol (huniqL _ hyL _ hoppL (by simpa [oppU] using hvy))
            · have hlev_u : levelOf (kbkflqPrefix n) (3 * r + 2) < levelOf (kbkflqPrefix n) piv := by
                rw [levelOf_kbkflqPrefix (by omega), hpiv_de, levelOf_kbkflqPrefix (by
                  cases isE <;> simp [lqMainV] <;> omega)]
                cases isE <;> simp [lqMainV] <;> omega
              exact (kbkflq_ldResolveCompat_lt_agree hcompat hoppL hyR
                (by simpa [oppU] using hvy.symm) hne_u (Or.inr hlev_u)).2.2.symm
          have hpol_ns : (oppU n β r).pol ≠ .star := by cases hbr : bitAtFin n β r <;> simp [oppU, hbr]
          exact hpol_ns ((ldMerge_only_of_agree hpol_ns hagree).1 ⟨3 * r + 2, .star⟩ hstar rfl).symm
        · simp only [↓reduceIte] at hsIdx_eq
          have hposR : ⟨lqMainV n isE, .pos⟩ ∈ (π.steps[iR]'hR_lt).clause := by
            simpa [hsIdx_eq] using hpos
          have hmR' : ⟨lqMainV n isE, .neg⟩ ∈ (π.steps[iR]'hR_lt).clause := hpiv_de ▸ hmR
          have := congrArg LDLit.pol (huniqR _ hmR' _ hposR rfl); cases this
      · have hposK : ⟨lqMainV n isE, .pos⟩ ∈ (π.steps[k]'hk_lt).clause := by
          rw [hstep_c]
          refine (kbkflq_ldMerge_lt_mem_iff huniqL huniqR hcompat (by dsimp; exact Ne.symm hpiv_de)
            (Or.inl (kbkflq_isExist_lqMain n isE))).1.mpr ?_
          cases side
          · simp only [Bool.false_eq_true, ↓reduceIte] at hsIdx_eq
            exact Or.inl (by simpa [hsIdx_eq] using hpos)
          · simp only [↓reduceIte] at hsIdx_eq
            exact Or.inr (by simpa [hsIdx_eq] using hpos)
        cases isE <;> simp only [lqMainV] at hposK
        · exact hnd_k (Or.inr (Or.inr ⟨⟨r, hr, hstar_k⟩, Or.inl hposK⟩))
        · exact hnd_k (Or.inr (Or.inr ⟨⟨r, hr, hstar_k⟩, Or.inr hposK⟩))
    rcases hde_side with hd | he | hdp | hep
    · exact checkNeg false hd
    · exact checkNeg true he
    · exact checkPos false hdp
    · exact checkPos true hep

private theorem lock_resolves_de_false {n : Nat} (π : LDQResProof (kbkflqPCNF n))
    (β : Fin (2 ^ n)) (st : List LDStepState)
    (hinv : ldRoundInv (kbkflqPCNF n) (3 * n + 2)
      (fun v => if v < 3 * n + 2 then betaAssign n β v else false) π.steps st)
    {m : Nat} (hm : m < π.steps.length)
    (hm_empty : ∃ sm, st[m]? = some sm ∧ sm.core = some [])
    (hm_clause_nd : ¬ PermanentDeadLQ n (π.steps[m]'hm).clause)
    {k₀ : Nat} (hk₀_lt : k₀ < π.steps.length) (hak₀ : ActiveAt π.steps st m k₀)
    (hk₀_f : ∃ sk₀ d₀, st[k₀]? = some sk₀ ∧ sk₀.core = some d₀ ∧ ∀ l ∈ d₀, l.var < 3 * n + 3)
    (hno_full : ∀ j (hj : j < π.steps.length), ¬ FullLQ n β (π.steps[j]'hj).clause)
    {k : Nat} (hk_lt : k < π.steps.length) (hak_k : ActiveAt π.steps st k₀ k)
    {sk : LDStepState} {dK : LDClause} (hsk : st[k]? = some sk) (hdK : sk.core = some dK)
    {piv iL iR : Nat} {qc : LDClause} (hL_lt : iL < π.steps.length) (hR_lt : iR < π.steps.length)
    (hs_k : π.steps[k]'hk_lt = .ldResolve piv iL iR qc)
    {isE : Bool} (hpiv_de : piv = lqMainV n isE)
    {side : Bool}
    (hde_side : HasAnyDE n
      (π.steps[if side then iR else iL]'(by cases side; exact hL_lt; exact hR_lt)).clause)
    (hcov_side : ∀ r < n, ⟨3 * n + 3 + r, .pos⟩ ∈ dK ∨ oppU n β r ∈
      (π.steps[if side then iR else iL]'(by cases side; exact hL_lt; exact hR_lt)).clause)
    (hno_other : ⟨lqOtherV n isE, .pos⟩ ∉ (π.steps[iL]'hL_lt).clause) :
    False := by
  obtain ⟨_, _, _, hpiv_ex, hmL, hmR, hcompat, hcm⟩ := kbkflq_ldResolve_unpack π hk_lt hs_k
  have huniqL := (kbkflq_proof_step_spec π hL_lt).2.2.2.2
  have huniqR := (kbkflq_proof_step_spec π hR_lt).2.2.2.2
  have hnd_k := activeAt_not_dead π hinv hm hm_empty hm_clause_nd hk_lt (activeAt_trans hak₀ hak_k)
  have hspec_k := kbkflq_proof_step_spec π hk_lt
  have hinv_saved := hinv
  obtain ⟨hlen, _, hstepsInv⟩ := hinv_saved
  have hinv_k := hstepsInv k hk_lt
  have hst_k : st[k]'(hlen ▸ hk_lt) = sk := by
    have := List.getElem?_eq_getElem (hlen ▸ hk_lt); rw [hsk] at this; exact Option.some.inj this.symm
  have hstep_c : (π.steps[k]'hk_lt).clause =
      ldMergeClauses (π.steps[iL]'hL_lt).clause (π.steps[iR]'hR_lt).clause piv := by
    rw [hs_k]; exact hcm
  have hnob := no_blocked_sat_f π β st hinv hm hm_empty hm_clause_nd hk₀_lt hak₀ hk₀_f k hak_k hk_lt sk dK hsk hdK
  have oppUFromPosOrOpp : ∀ r < n,
      (∃ p, ⟨3 * r + 2, p⟩ ∈ (π.steps[k]'hk_lt).clause) →
      oppU n β r ∈ (π.steps[k]'hk_lt).clause := by
    intro r hr ⟨p, hp_in⟩
    rcases hcov_side r hr with hfK | hoppS
    · have hf_cK : ⟨3 * n + 3 + r, .pos⟩ ∈ (π.steps[k]'hk_lt).clause :=
        approx_exist_mem (hinv_k.2.2.2.1 dK (hst_k ▸ hdK)).2.1 hspec_k.2.2.1 hfK (kbkflq_isExist_f hr)
      cases hp : p
      · cases hbr : bitAtFin n β r
        · simpa [oppU, hbr] using (hp ▸ hp_in)
        · exact False.elim (hnob r hr hfK (by simpa [satU, hbr] using (hp ▸ hp_in)))
      · cases hbr : bitAtFin n β r
        · exact False.elim (hnob r hr hfK (by simpa [satU, hbr] using (hp ▸ hp_in)))
        · simpa [oppU, hbr] using (hp ▸ hp_in)
      · exact False.elim (hnd_k (Or.inr (Or.inl ⟨r, hr, hp ▸ hp_in, hf_cK⟩)))
    · exact merge_keeps_oppU_of_hasDE π β st hinv hm hm_empty hm_clause_nd hk₀_lt hak₀
        hk_lt hak_k hL_lt hR_lt hs_k (by cases side; exact hL_lt; exact hR_lt) rfl hde_side hr hoppS
  have hmL_main : ⟨lqMainV n isE, .pos⟩ ∈ (π.steps[iL]'hL_lt).clause := hpiv_de ▸ hmL
  have hmR_main : ⟨lqMainV n isE, .neg⟩ ∈ (π.steps[iR]'hR_lt).clause := hpiv_de ▸ hmR
  have hne_z : (3 * n + 2 : Nat) ≠ piv := fun heq => by
    rw [← heq, kbkflq_not_isExist_of_univ (kbkflq_isUniv_z n)] at hpiv_ex; cases hpiv_ex
  let oppZ : LDPol := if isE then .pos else .neg
  let zPol : LDPol := if isE then .neg else .pos
  by_cases hzsL : ⟨3 * n + 2, .star⟩ ∈ (π.steps[iL]'hL_lt).clause
  · have hzsK : ⟨3 * n + 2, .star⟩ ∈ (π.steps[k]'hk_lt).clause :=
      hstep_c ▸ ldMerge_star_keep hne_z (Or.inl hzsL)
    apply hno_full k hk_lt
    intro r hr
    rcases hcov_side r hr with hfK | hoppS
    · have hf_cK : ⟨3 * n + 3 + r, .pos⟩ ∈ (π.steps[k]'hk_lt).clause :=
        approx_exist_mem (hinv_k.2.2.2.1 dK (hst_k ▸ hdK)).2.1 hspec_k.2.2.1 hfK (kbkflq_isExist_f hr)
      exact False.elim (hnd_k (Or.inl ⟨hzsK, r, hr, hf_cK⟩))
    · exact merge_keeps_oppU_of_hasDE π β st hinv hm hm_empty hm_clause_nd hk₀_lt hak₀
        hk_lt hak_k hL_lt hR_lt hs_k (by cases side; exact hL_lt; exact hR_lt) rfl hde_side hr hoppS
  · by_cases hozL : ⟨3 * n + 2, oppZ⟩ ∈ (π.steps[iL]'hL_lt).clause
    · have hdeR : ⟨3 * n, .neg⟩ ∈ (π.steps[iR]'hR_lt).clause ∨
          ⟨3 * n + 1, .neg⟩ ∈ (π.steps[iR]'hR_lt).clause := by
        cases isE <;> simp only [lqMainV] at hmR_main
        · exact Or.inl hmR_main
        · exact Or.inr hmR_main
      by_cases hex_fR : ∃ r < n, ⟨3 * n + 3 + r, .pos⟩ ∈ (π.steps[iR]'hR_lt).clause
      · obtain ⟨r, hr, hfr_R⟩ := hex_fR
        have hzR := (kbkflq_neg_dn_en_has_z π iR hR_lt isE hmR_main).2 ⟨r, hr, hfr_R⟩
        have hzsK : ⟨3 * n + 2, .star⟩ ∈ (π.steps[k]'hk_lt).clause := by
          rw [hstep_c]
          let comb := (π.steps[iL]'hL_lt).clause.filter (·.var != piv) ++
            (π.steps[iR]'hR_lt).clause.filter (·.var != piv)
          have hc1 : ⟨3 * n + 2, oppZ⟩ ∈ comb := List.mem_append_left _
            (List.mem_filter.mpr ⟨hozL, bne_iff_ne.mpr (by dsimp; exact hne_z)⟩)
          have hc2 : ⟨3 * n + 2, zPol⟩ ∈ comb := List.mem_append_right _
            (List.mem_filter.mpr ⟨hzR, bne_iff_ne.mpr (by dsimp; exact hne_z)⟩)
          obtain ⟨y1, hy1, hvy1, hpy1⟩ := (normLDClause_spec comb).2.1 ⟨3 * n + 2, oppZ⟩ hc1
          obtain ⟨y2, hy2, hvy2, hpy2⟩ := (normLDClause_spec comb).2.1 ⟨3 * n + 2, zPol⟩ hc2
          have hy_eq : y1 = y2 := nodup_var_eq
            (by dsimp only [ldMergeClauses] at hstep_c; rw [← hstep_c]; exact hspec_k.2.1) hy1 hy2
            (by rw [← hvy1, ← hvy2])
          rw [← hy_eq] at hpy2
          have hst : y1.pol = .star := by
            rcases hpy1 with h1 | h1
            · rcases hpy2 with h2 | h2
              · cases isE <;> simp [oppZ, zPol] at h1 h2 <;> rw [← h1] at h2 <;> cases h2
              · exact h2
            · exact h1
          have : y1 = ⟨3 * n + 2, .star⟩ := by cases y1; cases hvy1; cases hst; rfl
          exact this ▸ hy1
        have hne_fr : (⟨3 * n + 3 + r, .pos⟩ : LDLit).var ≠ piv := by
          dsimp; rw [hpiv_de]; cases isE <;> simp [lqMainV] <;> omega
        have hfrK : ⟨3 * n + 3 + r, .pos⟩ ∈ (π.steps[k]'hk_lt).clause := by
          rw [hstep_c]
          exact (kbkflq_ldMerge_lt_mem_iff huniqL huniqR hcompat hne_fr (Or.inl (kbkflq_isExist_f hr))).1.mpr
            (Or.inr hfr_R)
        exact hnd_k (Or.inl ⟨hzsK, r, hr, hfrK⟩)
      · apply hno_full k hk_lt
        intro r hr
        rcases kbkflq_neg_dn_en_cover π iR hR_lt hdeR r hr with hbad | ⟨p, huR⟩
        · exact False.elim (hex_fR ⟨r, hr, hbad⟩)
        · have hne_u : (3 * r + 2 : Nat) ≠ piv := fun heq => by
            rw [← heq, kbkflq_not_isExist_of_univ (kbkflq_isUniv_of_u hr)] at hpiv_ex; cases hpiv_ex
          refine oppUFromPosOrOpp r hr ?_
          rw [hstep_c]
          exact ldMerge_preserves_any_pol hne_u (p := p) (Or.inr huR)
    · have hall_uL := kbkflq_pos_dn_en_without_opp_z_has_all_u π iL hL_lt isE
        hmL_main hno_other hozL hzsL
      apply hno_full k hk_lt
      intro r hr
      obtain ⟨p, huL⟩ := hall_uL r hr
      have hne_u : (3 * r + 2 : Nat) ≠ piv := fun heq => by
        rw [← heq, kbkflq_not_isExist_of_univ (kbkflq_isUniv_of_u hr)] at hpiv_ex; cases hpiv_ex
      refine oppUFromPosOrOpp r hr ?_
      rw [hstep_c]
      exact ldMerge_preserves_any_pol hne_u (p := p) (Or.inl huL)

private theorem activeAt_struct {n : Nat} (hn : 1 ≤ n)
    (π : LDQResProof (kbkflqPCNF n)) (β : Fin (2 ^ n)) (st : List LDStepState)
    (hinv : ldRoundInv (kbkflqPCNF n) (3 * n + 2)
      (fun v => if v < 3 * n + 2 then betaAssign n β v else false) π.steps st)
    {m : Nat} (hm : m < π.steps.length)
    (hm_empty : ∃ sm, st[m]? = some sm ∧ sm.core = some [])
    (hm_clause_nd : ¬ PermanentDeadLQ n (π.steps[m]'hm).clause)
    {k₀ : Nat} (hk₀_lt : k₀ < π.steps.length) (hak₀ : ActiveAt π.steps st m k₀)
    (hk₀_f : ∃ sk₀ d₀, st[k₀]? = some sk₀ ∧ sk₀.core = some d₀ ∧ ∀ l ∈ d₀, l.var < 3 * n + 3)
    (hno_full : ∀ j (hj : j < π.steps.length), ¬ FullLQ n β (π.steps[j]'hj).clause) :
    ∀ k (hk : k < π.steps.length), ActiveAt π.steps st k₀ k →
      ∀ sk dK, st[k]? = some sk → sk.core = some dK →
      ActiveStruct n β dK (π.steps[k]'hk).clause := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk_lt hak_k sk dK hsk hdK
      have hinv_saved := hinv
      obtain ⟨hlen, _, hstepsInv⟩ := hinv_saved
      have hspec := kbkflq_proof_step_spec π hk_lt
      have hinv_k := hstepsInv k hk_lt
      have hst_k : st[k]'(hlen ▸ hk_lt) = sk := by
        have := List.getElem?_eq_getElem (hlen ▸ hk_lt)
        rw [hsk] at this; exact Option.some.inj this.symm
      have hnd_k := activeAt_not_dead π hinv hm hm_empty hm_clause_nd hk_lt (activeAt_trans hak₀ hak_k)
      cases hs : π.steps[k]'hk_lt with
      | axiomClause raw =>
          rw [← hs]
          have hax := hinv_k.2.2.2.2 raw hs (by rw [hst_k, hdK]; rfl)
          have hvj := hspec.1; rw [hs] at hvj; dsimp only [LDStep.isValid, LDStep.clause] at hvj
          obtain ⟨hmem_dec, hnt⟩ := Bool.and_eq_true_iff.mp hvj
          have hc_in : raw ∈ kbkflqMatrix n := of_decide_eq_true hmem_dec
          have hmem_norm := mem_normLDClause_of_nonTaut hnt
          have hdead_ql : ∀ ql ∈ raw, ql.var < 3 * n + 2 → ql.eval
              (fun v => if v < 3 * n + 2 then betaAssign n β v else false) = true → False := by
            intro ql hql hlt hev
            have hf := hax.1 ql hql (by dsimp only [kbkflqPCNF]; rw [levelOf_kbkflqPrefix (by omega)]; exact hlt)
            rw [hf] at hev; cases hev
          have hkeep_ql : ∀ ql ∈ raw, 3 * n + 2 ≤ ql.var → ql.var < 4 * n + 3 →
              ldLitFromQLit ql ∈ dK := by
            intro ql hql hge hlt
            obtain ⟨d', hc', hl'⟩ := hax.2 (ldLitFromQLit ql)
              ((hmem_norm _).mpr (List.mem_map.mpr ⟨ql, hql, rfl⟩))
              (by dsimp only [kbkflqPCNF]; simpa [ldLitFromQLit, levelOf_kbkflqPrefix hlt] using hge)
            rw [hst_k, hdK] at hc'; cases hc'; exact hl'
          have hlit_in_c : ∀ ql ∈ raw, ldLitFromQLit ql ∈ (π.steps[k]'hk_lt).clause := by
            intro ql hql
            rw [hs]; dsimp only [LDStep.clause]
            exact (hmem_norm _).mpr (List.mem_map.mpr ⟨ql, hql, rfl⟩)
          rcases kbkflq_matrix_cases hc_in with h0 | h1 | htail | ⟨i, hi, bU, bZ, rfl⟩
          · exact False.elim (kbkflq_non_tail_dead hn β hdead_ql (Or.inl h0))
          · exact False.elim (kbkflq_non_tail_dead hn β hdead_ql (Or.inr h1))
          · right
            have tailCase : ∀ (isE : Bool),
                ((⟨lqMainV n isE, false⟩ : QLit) :: ⟨3 * n + 2, !isE⟩ ::
                  (List.range n).map fun m => ⟨3 * n + 3 + m, true⟩) = raw →
                (∀ r < n, ⟨3 * n + 3 + r, .pos⟩ ∈ dK ∨ oppU n β r ∈ (π.steps[k]'hk_lt).clause) ∧
                (∀ r < n, ⟨3 * n + 3 + r, .neg⟩ ∉ dK) ∧
                (HasAnyDE n (π.steps[k]'hk_lt).clause ∨ FullLQ n β (π.steps[k]'hk_lt).clause) := by
              intro isE hraw
              subst hraw
              refine ⟨fun r hr => Or.inl (hkeep_ql ⟨3 * n + 3 + r, true⟩ (by simp [hr])
                (by dsimp; omega) (by dsimp; omega)), fun r hr hneg => ?_, Or.inl ?_⟩
              · have hfr_ex : isExistVar (kbkflqPrefix n) (3 * n + 3 + r) = true :=
                  kbkflq_isExist_of_lt (n := n) (v := 3 * n + 3 + r) (by omega) ⟨fun h => by omega, by omega⟩
                have hc_neg : ⟨3 * n + 3 + r, .neg⟩ ∈ (π.steps[k]'hk_lt).clause :=
                  approx_exist_mem (hinv_k.2.2.2.1 dK (hst_k ▸ hdK)).2.1 hspec.2.2.1 hneg hfr_ex
                rw [hs] at hc_neg; dsimp only [LDStep.clause] at hc_neg
                rcases List.mem_map.mp ((hmem_norm _).mp hc_neg) with ⟨ql, hql, heq⟩
                rcases List.mem_cons.mp hql with rfl | hql1
                · have hv := congrArg LDLit.var heq; cases isE <;> simp [ldLitFromQLit, lqMainV] at hv <;> omega
                · rcases List.mem_cons.mp hql1 with rfl | hft
                  · have hv := congrArg LDLit.var heq; simp [ldLitFromQLit] at hv; omega
                  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hft; cases congrArg LDLit.pol heq
              · have hmem_de := hlit_in_c ⟨lqMainV n isE, false⟩ List.mem_cons_self
                cases isE <;> simp only [ldLitFromQLit, lqMainV] at hmem_de
                · exact Or.inl hmem_de
                · exact Or.inr (Or.inl hmem_de)
            rcases htail with htd | hte
            · exact tailCase false (by simpa [lqMainV] using htd.symm)
            · exact tailCase true (by simpa [lqMainV] using hte.symm)
          · left
            have hneg_dk : ⟨3 * n + 3 + i, .neg⟩ ∈ dK :=
              hkeep_ql ⟨3 * n + 3 + i, false⟩ (by simp) (by dsimp; omega) (by dsimp; omega)
            have hopp_ck : oppU n β i ∈ (π.steps[k]'hk_lt).clause := by
              have hbu : bU = !(bitAtFin n β i) := by
                cases hbr : bitAtFin n β i <;> cases hbu' : bU
                · exfalso; refine hdead_ql ⟨3 * i + 2, false⟩ (by simp [hbu']) (by dsimp; omega) ?_
                  simp [QLit.eval, show 3 * i + 2 < 3 * n + 2 by omega, betaAssign_u β hi, hbr]
                · rfl
                · rfl
                · exfalso; refine hdead_ql ⟨3 * i + 2, true⟩ (by simp [hbu']) (by dsimp; omega) ?_
                  simp [QLit.eval, show 3 * i + 2 < 3 * n + 2 by omega, betaAssign_u β hi, hbr]
              have hql := hlit_in_c ⟨3 * i + 2, bU⟩ List.mem_cons_self
              cases hbr : bitAtFin n β i <;> simp [oppU, hbr, hbu] at hql ⊢ <;> exact hql
            exact ⟨i, hi, hneg_dk, hopp_ck⟩
      | univRed u₀ idx qc =>
          exfalso
          obtain ⟨hidx, _, _, hu_disj, _, hlev⟩ := kbkflq_univRed_unpack π hk_lt hs
          have hspec_idx := kbkflq_proof_step_spec π (j := idx) (by omega)
          have hak_idx : ActiveAt π.steps st k₀ idx :=
            ActiveAt.univ hak_k (by rw [List.getElem?_eq_getElem hk_lt, hs])
          obtain ⟨_, _, sk_idx, d_idx, hsk_idx, hd_idx⟩ := activeAt_lt_and_some hinv hk₀_lt
            ⟨hk₀_f.choose, hk₀_f.choose_spec.choose, hk₀_f.choose_spec.choose_spec.1,
             hk₀_f.choose_spec.choose_spec.2.1⟩ hak_idx
          have hst_idx : st[idx]'(hlen ▸ Nat.lt_trans hidx hk_lt) = sk_idx := by
            have := List.getElem?_eq_getElem (hlen ▸ Nat.lt_trans hidx hk_lt)
            rw [hsk_idx] at this; exact Option.some.inj this.symm
          have ih_idx := ih idx hidx (by omega) hak_idx sk_idx d_idx hsk_idx hd_idx
          have uKill : ∀ {p : LDPol} {r : Nat}, r < n → ⟨3 * n + 3 + r, p⟩ ∈ d_idx → False := by
            intro p r hr hf_d
            have hfr_ex : isExistVar (kbkflqPrefix n) (3 * n + 3 + r) = true :=
              kbkflq_isExist_of_lt (n := n) (v := 3 * n + 3 + r) (by omega) ⟨fun h => by omega, by omega⟩
            have hf_c := approx_exist_mem ((hstepsInv idx (by omega)).2.2.2.1 d_idx
              (hst_idx ▸ hd_idx)).2.1 hspec_idx.2.2.1 hf_d hfr_ex
            have hlt_u := hlev _ hf_c hfr_ex
            rcases hu_disj with ⟨hu3, _⟩ | rfl <;> (dsimp at hlt_u; omega)
          rcases ih_idx with ⟨r, hr, hneg, _⟩ | ⟨hcov, _, _⟩
          · exact uKill hr hneg
          · apply hno_full idx (by omega)
            intro r hr
            rcases hcov r hr with hpos | hopp
            · exact False.elim (uKill hr hpos)
            · exact hopp
      | ldResolve piv iL iR qc =>
          rw [← hs]
          obtain ⟨hL_lt, hR_lt, hpiv_lt, hpiv_ex, hmL, hmR, hcompat, hcm⟩ := kbkflq_ldResolve_unpack π hk_lt hs
          obtain ⟨_, _, _, hnone, hlockF, hlockT⟩ := hinv_k.2.2.1 piv iL iR qc hs
          have huniqL := (kbkflq_proof_step_spec π (j := iL) (by omega)).2.2.2.2
          have huniqR := (kbkflq_proof_step_spec π (j := iR) (by omega)).2.2.2.2
          have hstep_c : (π.steps[k]'hk_lt).clause =
              ldMergeClauses (π.steps[iL]'(by omega)).clause (π.steps[iR]'(by omega)).clause piv := by
            rw [hs]; exact hcm
          have negFCase : ∀ {r : Nat}, r < n → ⟨3 * n + 3 + r, .neg⟩ ∈ dK → ActiveStruct n β dK
              (π.steps[k]'hk_lt).clause := fun {r} hr hnegK =>
            Or.inl ⟨r, hr, hnegK, (neg_f_core_no_satU π β st hinv k hk_lt sk dK hsk hdK r hr hnegK).1⟩
          have finishLockedMain : ∀ {side : Bool}
              (hcovS : ∀ r < n, ⟨3 * n + 3 + r, .pos⟩ ∈ dK ∨
                oppU n β r ∈ (π.steps[if side then iR else iL]'(by cases side <;> dsimp <;> omega)).clause)
              (hno_negS : ∀ r < n, ⟨3 * n + 3 + r, .neg⟩ ∉ dK)
              (hde_or_fullS : HasAnyDE n
                (π.steps[if side then iR else iL]'(by cases side <;> dsimp <;> omega)).clause ∨
                FullLQ n β (π.steps[if side then iR else iL]'(by cases side <;> dsimp <;> omega)).clause),
              ActiveStruct n β dK (π.steps[k]'hk_lt).clause := by
            intro side hcovS hno_negS hde_or_fullS
            have hdeS : HasAnyDE n
                (π.steps[if side then iR else iL]'(by cases side <;> dsimp <;> omega)).clause :=
              hde_or_fullS.resolve_right (hno_full (if side then iR else iL) (by cases side <;> dsimp <;> omega))
            have hcovK : ∀ r < n, ⟨3 * n + 3 + r, .pos⟩ ∈ dK ∨ oppU n β r ∈ (π.steps[k]'hk_lt).clause := by
              intro r hr
              rcases hcovS r hr with hfK | hoppS
              · exact Or.inl hfK
              · exact Or.inr (merge_keeps_oppU_of_hasDE π β st hinv hm hm_empty hm_clause_nd hk₀_lt hak₀
                  hk_lt hak_k (Nat.lt_trans hL_lt hk_lt) (Nat.lt_trans hR_lt hk_lt) hs
                  (by cases side <;> dsimp <;> omega) rfl hdeS hr hoppS)
            have keepDE : ∀ {isE : Bool} {p : LDPol}, p ≠ .star →
                ⟨lqMainV n isE, p⟩ ∈
                  (π.steps[if side then iR else iL]'(by cases side <;> dsimp <;> omega)).clause →
                HasAnyDE n (π.steps[k]'hk_lt).clause := by
              intro isE p hp_ns hmem_de
              by_cases hpiv_de : piv = lqMainV n isE
              · by_cases hoL : ⟨lqOtherV n isE, .pos⟩ ∈ (π.steps[iL]'(by omega)).clause
                · have hne_o : (⟨lqOtherV n isE, .pos⟩ : LDLit).var ≠ piv := by
                    dsimp; rw [hpiv_de]; cases isE <;> simp [lqMainV, lqOtherV]
                  have hoK : ⟨lqOtherV n isE, .pos⟩ ∈ (π.steps[k]'hk_lt).clause := by
                    rw [hstep_c]
                    exact (kbkflq_ldMerge_lt_mem_iff huniqL huniqR hcompat hne_o
                      (Or.inl (by cases isE <;> [exact kbkflq_isExist_lqMain n true;
                        exact kbkflq_isExist_lqMain n false]))).1.mpr (Or.inl hoL)
                  cases isE <;> simp only [lqOtherV] at hoK
                  · exact Or.inr (Or.inr (Or.inr hoK))
                  · exact Or.inr (Or.inr (Or.inl hoK))
                · exact False.elim (lock_resolves_de_false π β st hinv hm hm_empty hm_clause_nd hk₀_lt hak₀
                    hk₀_f hno_full hk_lt hak_k hsk hdK (Nat.lt_trans hL_lt hk_lt)
                    (Nat.lt_trans hR_lt hk_lt) hs hpiv_de hdeS hcovS hoL)
              · have hdeK : ⟨lqMainV n isE, p⟩ ∈ (π.steps[k]'hk_lt).clause := by
                  rw [hstep_c]
                  refine (kbkflq_ldMerge_lt_mem_iff huniqL huniqR hcompat (by dsimp; exact Ne.symm hpiv_de)
                    (Or.inl (kbkflq_isExist_lqMain n isE))).1.mpr ?_
                  cases side <;> [exact Or.inl hmem_de; exact Or.inr hmem_de]
                cases isE <;> cases p
                · simp only [lqMainV, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hdeK
                  exact Or.inr (Or.inr (Or.inl hdeK))
                · simp only [lqMainV, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hdeK
                  exact Or.inl hdeK
                · exact False.elim (hp_ns rfl)
                · simp only [lqMainV, ↓reduceIte] at hdeK
                  exact Or.inr (Or.inr (Or.inr hdeK))
                · simp only [lqMainV, ↓reduceIte] at hdeK
                  exact Or.inr (Or.inl hdeK)
                · exact False.elim (hp_ns rfl)
            have hdeK : HasAnyDE n (π.steps[k]'hk_lt).clause := by
              rcases hdeS with h | h | h | h
              · exact keepDE (isE := false) (p := .neg) (by decide) h
              · exact keepDE (isE := true) (p := .neg) (by decide) h
              · exact keepDE (isE := false) (p := .pos) (by decide) h
              · exact keepDE (isE := true) (p := .pos) (by decide) h
            exact Or.inr ⟨hcovK, hno_negS, Or.inl hdeK⟩
          cases hlk : sk.lock with
          | some b =>
              cases b
              · have hak_L : ActiveAt π.steps st k₀ iL :=
                  ActiveAt.resL hak_k (by rw [List.getElem?_eq_getElem hk_lt, hs]) hsk (by rw [hlk]; decide)
                have hce := hlockF (hst_k ▸ hlk)
                rw [hst_k, hdK] at hce
                have ih_L := ih iL hL_lt (by omega) hak_L
                  (st[iL]'(hlen ▸ Nat.lt_trans hL_lt hk_lt)) dK (List.getElem?_eq_getElem _) hce.symm
                rcases ih_L with ⟨r, hr, hneg, _⟩ | ⟨hcovL, hno_negL, hde_fullL⟩
                · exact negFCase hr hneg
                · exact finishLockedMain (side := false) hcovL hno_negL hde_fullL
              · have hak_R : ActiveAt π.steps st k₀ iR :=
                  ActiveAt.resR hak_k (by rw [List.getElem?_eq_getElem hk_lt, hs]) hsk (by rw [hlk]; decide)
                have hce := hlockT (hst_k ▸ hlk)
                rw [hst_k, hdK] at hce
                have ih_R := ih iR hR_lt (by omega) hak_R
                  (st[iR]'(hlen ▸ Nat.lt_trans hR_lt hk_lt)) dK (List.getElem?_eq_getElem _) hce.symm
                rcases ih_R with ⟨r, hr, hneg, _⟩ | ⟨hcovR, hno_negR, hde_fullR⟩
                · exact negFCase hr hneg
                · exact finishLockedMain (side := true) hcovR hno_negR hde_fullR
          | none =>
              have hak_L : ActiveAt π.steps st k₀ iL :=
                ActiveAt.resL hak_k (by rw [List.getElem?_eq_getElem hk_lt, hs]) hsk (by rw [hlk]; decide)
              have hak_R : ActiveAt π.steps st k₀ iR :=
                ActiveAt.resR hak_k (by rw [List.getElem?_eq_getElem hk_lt, hs]) hsk (by rw [hlk]; decide)
              obtain ⟨hpiv_ge, dL, dR, hLcore, hRcore, hpivL, hpivR, hmerge⟩ :=
                hnone (by rw [hst_k, hdK]; rfl) (hst_k ▸ hlk)
              have hdK_eq : dK = ldMergeClauses dL dR piv := by
                rw [hst_k, hdK] at hmerge; exact Option.some.inj hmerge
              have hpiv_lev : levelOf (kbkflqPrefix n) piv = piv := levelOf_kbkflqPrefix hpiv_lt
              have hne_z : piv ≠ 3 * n + 2 := fun heq => by
                rw [heq, kbkflq_not_isExist_of_univ (kbkflq_isUniv_z n)] at hpiv_ex; cases hpiv_ex
              change 3 * n + 2 ≤ levelOf (kbkflqPrefix n) piv at hpiv_ge
              rw [hpiv_lev] at hpiv_ge
              have hpiv_ge3 : 3 * n + 3 ≤ piv := by omega
              have ih_L := ih iL hL_lt (by omega) hak_L
                (st[iL]'(hlen ▸ Nat.lt_trans hL_lt hk_lt)) dL (List.getElem?_eq_getElem _) hLcore
              have ih_R := ih iR hR_lt (by omega) hak_R
                (st[iR]'(hlen ▸ Nat.lt_trans hR_lt hk_lt)) dR (List.getElem?_eq_getElem _) hRcore
              rcases ih_L with ⟨mL, hmL_lt, hnegL, _⟩ | ⟨hcovL, hno_negL, hde_fullL⟩
              · have hneL : 3 * n + 3 + mL ≠ piv := fun heq => by
                  have hndL := ((hstepsInv iL (by omega)).2.2.2.1 dL hLcore).2.2.2.1
                  have := congrArg LDLit.pol (nodup_var_eq hndL hnegL hpivL heq)
                  cases this
                have hfr_ex : isExistVar (kbkflqPrefix n) (3 * n + 3 + mL) = true :=
                  kbkflq_isExist_of_lt (n := n) (v := 3 * n + 3 + mL) (by omega) ⟨fun h => by omega, by omega⟩
                have hns : ∀ y ∈ dK, y.var = 3 * n + 3 + mL → y.pol ≠ .star := fun y hy hvy =>
                  (hinv_k.2.2.2.1 dK (hst_k ▸ hdK)).2.2.2.2 y hy (hvy ▸ hfr_ex)
                have hnegK : ⟨3 * n + 3 + mL, .neg⟩ ∈ dK :=
                  hdK_eq ▸ ldMerge_nonstar_of_no_star hneL (Or.inl hnegL)
                    (fun y hy hvy => hns y (hdK_eq ▸ hy) hvy)
                exact negFCase hmL_lt hnegK
              · rcases ih_R with ⟨mR, hmR_lt, hnegR, hoppR⟩ | ⟨_, hno_negR, _⟩
                · by_cases hpiv_mR : piv = 3 * n + 3 + mR
                  · have hdeL : HasAnyDE n (π.steps[iL]'(by omega)).clause :=
                      hde_fullL.resolve_right (hno_full iL (by omega))
                    have hneg_cR : ⟨3 * n + 3 + mR, .neg⟩ ∈ (π.steps[iR]'(by omega)).clause := by
                      rw [← hpiv_mR]; exact hmR
                    obtain ⟨_, _, hcR_vars⟩ := kbkflq_neg_f_only_vars π (by omega) hmR_lt hneg_cR
                    have hcovK : ∀ r < n, ⟨3 * n + 3 + r, .pos⟩ ∈ dK ∨
                        oppU n β r ∈ (π.steps[k]'hk_lt).clause := by
                      intro r hr
                      by_cases hrm : r = mR
                      · subst hrm
                        have hnobL := no_blocked_sat_f π β st hinv hm hm_empty hm_clause_nd hk₀_lt hak₀
                          hk₀_f iL hak_L (Nat.lt_trans hL_lt hk_lt) _ dL
                          (List.getElem?_eq_getElem _) hLcore r hmR_lt (hpiv_mR ▸ hpivL)
                        have hne_ur : (3 * r + 2 : Nat) ≠ piv := fun heq => by
                          rw [← heq, kbkflq_not_isExist_of_univ (kbkflq_isUniv_of_u hmR_lt)] at hpiv_ex
                          cases hpiv_ex
                        have hagree : ∀ y ∈ (π.steps[iL]'(by omega)).clause ++
                            (π.steps[iR]'(by omega)).clause,
                            y.var = 3 * r + 2 → y.pol = (oppU n β r).pol := by
                          intro y hy hvy
                          rcases List.mem_append.mp hy with hyL | hyR
                          · have hlev_u : levelOf (kbkflqPrefix n) (3 * r + 2) <
                                levelOf (kbkflqPrefix n) piv := by
                              rw [levelOf_kbkflqPrefix (by omega), hpiv_mR, levelOf_kbkflqPrefix (by omega)]
                              omega
                            exact (kbkflq_ldResolveCompat_lt_agree hcompat hyL hoppR
                              (by simpa [oppU] using hvy) (by rw [hvy]; exact hne_ur)
                              (Or.inr (by rw [hvy]; exact hlev_u))).2.2
                          · exact congrArg LDLit.pol (huniqR _ hyR _ hoppR (by simpa [oppU] using hvy))
                        have hpol_ns : (oppU n β r).pol ≠ .star := by
                          cases hbr : bitAtFin n β r <;> simp [oppU, hbr]
                        exact Or.inr (by
                          rw [hstep_c]
                          exact (ldMerge_only_of_agree hpol_ns hagree).2 hne_ur (Or.inr hoppR))
                      · rcases hcovL r hr with hfL | hoppL
                        · have hne_fr : 3 * n + 3 + r ≠ piv := by omega
                          have hns : ∀ y ∈ dK, y.var = 3 * n + 3 + r → y.pol ≠ .star := fun y hy hvy =>
                            (hinv_k.2.2.2.1 dK (hst_k ▸ hdK)).2.2.2.2 y hy (hvy ▸ kbkflq_isExist_f hr)
                          exact Or.inl (hdK_eq ▸ ldMerge_nonstar_of_no_star hne_fr (Or.inl hfL)
                            (fun y hy hvy => hns y (hdK_eq ▸ hy) hvy))
                        · exact Or.inr (merge_keeps_oppU_of_hasDE π β st hinv hm hm_empty hm_clause_nd hk₀_lt hak₀
                            hk_lt hak_k (Nat.lt_trans hL_lt hk_lt) (Nat.lt_trans hR_lt hk_lt) hs
                            (side := false) (Nat.lt_trans hL_lt hk_lt) rfl hdeL hr hoppL)
                    have hno_negK : ∀ r < n, ⟨3 * n + 3 + r, .neg⟩ ∉ dK := by
                      intro r hr hbad
                      rcases (ldMerge_mem_back (hdK_eq ▸ hbad)).2.1 (by simp) with h1 | h2
                      · exact hno_negL r hr h1
                      · have hfr_ex : isExistVar (kbkflqPrefix n) (3 * n + 3 + r) = true :=
                          kbkflq_isExist_of_lt (n := n) (v := 3 * n + 3 + r) (by omega)
                            ⟨fun h => by omega, by omega⟩
                        have hcR_bad := approx_exist_mem ((hstepsInv iR (by omega)).2.2.2.1 dR hRcore).2.1
                          (kbkflq_proof_step_spec π (j := iR) (by omega)).2.2.1 h2 hfr_ex
                        rcases hcR_vars _ hcR_bad with h | h | h
                        · dsimp at h; omega
                        · dsimp at h; omega
                        · have hv := congrArg LDLit.var h; dsimp at hv
                          have hne_piv : 3 * n + 3 + r ≠ piv := (mem_ldMerge_var_in (hdK_eq ▸ hbad)).1
                          omega
                    have hdeK : HasAnyDE n (π.steps[k]'hk_lt).clause := by
                      have keepOneDE : ∀ {isE : Bool} {p : LDPol}, p ≠ .star →
                          ⟨lqMainV n isE, p⟩ ∈ (π.steps[iL]'(by omega)).clause →
                          HasAnyDE n (π.steps[k]'hk_lt).clause := by
                        intro isE p hp_ns hmem_de
                        have hne_de : (lqMainV n isE : Nat) ≠ piv := by
                          cases isE <;> simp [lqMainV] <;> omega
                        have hex_de : isExistVar (kbkflqPrefix n) (lqMainV n isE) = true :=
                          kbkflq_isExist_of_lt (n := n) (v := lqMainV n isE)
                            (by cases isE <;> simp [lqMainV] <;> omega)
                            ⟨fun ⟨h1, h2⟩ => by cases isE <;> simp [lqMainV] at h1 h2,
                             by cases isE <;> simp [lqMainV]⟩
                        have hdeK := (kbkflq_ldMerge_lt_mem_iff huniqL huniqR hcompat hne_de (Or.inl hex_de)).1.mpr
                          (Or.inl hmem_de)
                        rw [← hstep_c] at hdeK
                        cases isE <;> cases p
                        · simp only [lqMainV, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hdeK
                          exact Or.inr (Or.inr (Or.inl hdeK))
                        · simp only [lqMainV, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hdeK
                          exact Or.inl hdeK
                        · exact False.elim (hp_ns rfl)
                        · simp only [lqMainV, ↓reduceIte] at hdeK
                          exact Or.inr (Or.inr (Or.inr hdeK))
                        · simp only [lqMainV, ↓reduceIte] at hdeK
                          exact Or.inr (Or.inl hdeK)
                        · exact False.elim (hp_ns rfl)
                      rcases hdeL with h | h | h | h
                      · exact keepOneDE (isE := false) (p := .neg) (by decide) h
                      · exact keepOneDE (isE := true) (p := .neg) (by decide) h
                      · exact keepOneDE (isE := false) (p := .pos) (by decide) h
                      · exact keepOneDE (isE := true) (p := .pos) (by decide) h
                    exact Or.inr ⟨hcovK, hno_negK, Or.inl hdeK⟩
                  · have hneR : 3 * n + 3 + mR ≠ piv := Ne.symm hpiv_mR
                    have hfr_ex : isExistVar (kbkflqPrefix n) (3 * n + 3 + mR) = true :=
                      kbkflq_isExist_of_lt (n := n) (v := 3 * n + 3 + mR) (by omega)
                        ⟨fun h => by omega, by omega⟩
                    have hns : ∀ y ∈ dK, y.var = 3 * n + 3 + mR → y.pol ≠ .star := fun y hy hvy =>
                      (hinv_k.2.2.2.1 dK (hst_k ▸ hdK)).2.2.2.2 y hy (hvy ▸ hfr_ex)
                    have hnegK : ⟨3 * n + 3 + mR, .neg⟩ ∈ dK :=
                      hdK_eq ▸ ldMerge_nonstar_of_no_star hneR (Or.inr hnegR)
                        (fun y hy hvy => hns y (hdK_eq ▸ hy) hvy)
                    exact negFCase hmR_lt hnegK
                · exfalso
                  exact hno_negR (piv - (3 * n + 3)) (by omega) (by
                    have : 3 * n + 3 + (piv - (3 * n + 3)) = piv := by omega
                    rw [this]; exact hpivR)


private def markStepParents (steps : List LDStep) (k : Nat) (m : Nat → Bool) : Nat → Bool :=
  if m k then
    match steps[k]? with
    | some (.univRed _ idx _) => fun j => m j || decide (j = idx)
    | some (.ldResolve _ iL iR _) => fun j => m j || decide (j = iL) || decide (j = iR)
    | _ => m
  else m

private def markParents (steps : List LDStep) : Nat → (Nat → Bool) → (Nat → Bool)
  | 0, m => m
  | k + 1, m => markParents steps k (markStepParents steps k m)

private theorem markStepParents_mono {steps : List LDStep} {k : Nat} {m : Nat → Bool} {j : Nat}
    (hj : m j = true) : markStepParents steps k m j = true := by
  dsimp only [markStepParents]
  split_ifs
  · cases steps[k]? with
    | none => exact hj
    | some s => cases s <;> simp [hj]
  · exact hj

private theorem markParents_mono {steps : List LDStep} :
    ∀ (t : Nat) {m : Nat → Bool} {j : Nat}, m j = true → markParents steps t m j = true
  | 0, _, _, hj => hj
  | k + 1, _, _, hj => markParents_mono k (markStepParents_mono hj)

private theorem markStepParents_ge_eq {steps : List LDStep} {k : Nat} {m : Nat → Bool}
    (hidx_lt : ∀ u idx qc, steps[k]? = some (.univRed u idx qc) → idx < k)
    (hres_lt : ∀ piv iL iR qc, steps[k]? = some (.ldResolve piv iL iR qc) → iL < k ∧ iR < k)
    {j : Nat} (hj : k ≤ j) :
    markStepParents steps k m j = m j := by
  dsimp only [markStepParents]
  split_ifs with hmk
  · cases hs : steps[k]? with
    | none => rfl
    | some s =>
        cases s with
        | axiomClause _ => rfl
        | univRed u idx qc =>
            have hlt := hidx_lt u idx qc hs
            simp [show j ≠ idx by omega]
        | ldResolve piv iL iR qc =>
            have hlt := hres_lt piv iL iR qc hs
            simp [show j ≠ iL by omega, show j ≠ iR by omega]
  · rfl

private theorem markParents_ge_eq {steps : List LDStep}
    (hstep_lt : ∀ k < steps.length,
      (∀ u idx qc, steps[k]? = some (.univRed u idx qc) → idx < k) ∧
      (∀ piv iL iR qc, steps[k]? = some (.ldResolve piv iL iR qc) → iL < k ∧ iR < k)) :
    ∀ (t : Nat) (_ht : t ≤ steps.length) {m : Nat → Bool} {j : Nat},
      t ≤ j → markParents steps t m j = m j
  | 0, _, _, _, _ => rfl
  | k + 1, hk_le, m, j, hj => by
      have hk_lt : k < steps.length := by omega
      dsimp only [markParents]
      have h1 := markParents_ge_eq hstep_lt k (by omega)
        (m := markStepParents steps k m) (j := j) (by omega)
      rw [h1]
      exact markStepParents_ge_eq (hstep_lt k hk_lt).1 (hstep_lt k hk_lt).2 (by omega)

private def ldStepParentOf (s : LDStep) (j : Nat) : Prop :=
  (∃ u qc, s = .univRed u j qc) ∨ (∃ piv iL iR qc, s = .ldResolve piv iL iR qc ∧ (j = iL ∨ j = iR))

private def MarkClosedFrom (steps : List LDStep) (N t : Nat) (m : Nat → Bool) : Prop :=
  (∀ k, t ≤ k → k < N → m k = true →
    (∀ u idx qc, steps[k]? = some (.univRed u idx qc) → m idx = true) ∧
    (∀ piv iL iR qc, steps[k]? = some (.ldResolve piv iL iR qc) → m iL = true ∧ m iR = true)) ∧
  (∀ k, k < N → m k = true →
    k = N - 1 ∨ ∃ k' hj', k < k' ∧ m k' = true ∧ ldStepParentOf (steps[k']'hj') k)

private theorem markParents_inv {steps : List LDStep} (hN : 0 < steps.length)
    (hstep_lt : ∀ k < steps.length,
      (∀ u idx qc, steps[k]? = some (.univRed u idx qc) → idx < k) ∧
      (∀ piv iL iR qc, steps[k]? = some (.ldResolve piv iL iR qc) → iL < k ∧ iR < k)) :
    ∀ t ≤ steps.length, ∀ m, MarkClosedFrom steps steps.length t m →
      MarkClosedFrom steps steps.length 0 (markParents steps t m)
  | 0, _, m, hm => hm
  | t + 1, ht_le, m, ⟨hclosed, hreach⟩ => by
      have ht_lt : t < steps.length := by omega
      let m' := markStepParents steps t m
      have hclosed' : ∀ k, t ≤ k → k < steps.length → m' k = true →
          (∀ u idx qc, steps[k]? = some (.univRed u idx qc) → m' idx = true) ∧
          (∀ piv iL iR qc, steps[k]? = some (.ldResolve piv iL iR qc) → m' iL = true ∧ m' iR = true) := by
        intro k hk_ge hk_lt hmk'
        have hmk : m k = true := by
          dsimp only [m'] at hmk'
          rwa [markStepParents_ge_eq (hstep_lt t ht_lt).1 (hstep_lt t ht_lt).2 hk_ge] at hmk'
        by_cases hkt : k = t
        · subst hkt
          constructor
          · intro u idx qc hsk
            dsimp only [m', markStepParents]
            simp only [hmk, ↓reduceIte, hsk, Bool.or_eq_true]
            simp
          · intro piv iL iR qc hsk
            dsimp only [m', markStepParents]
            simp only [hmk, ↓reduceIte, hsk, Bool.or_eq_true]
            simp
        · obtain ⟨hc1, hc2⟩ := hclosed k (by omega) hk_lt hmk
          exact ⟨fun u idx qc hsk => markStepParents_mono (hc1 u idx qc hsk),
                 fun piv iL iR qc hsk => ⟨markStepParents_mono (hc2 piv iL iR qc hsk).1,
                   markStepParents_mono (hc2 piv iL iR qc hsk).2⟩⟩
      have hreach' : ∀ k, k < steps.length → m' k = true →
          k = steps.length - 1 ∨
          ∃ k' hk', k < k' ∧ m' k' = true ∧ ldStepParentOf (steps[k']'hk') k := by
        intro k hk_lt hmk'
        by_cases hmk : m k = true
        · rcases hreach k hk_lt hmk with rfl | ⟨k', hk', hlt, hmk'', hpar⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨k', hk', hlt, markStepParents_mono hmk'', hpar⟩
        · have hne_f : m k = false := Bool.eq_false_of_ne_true hmk
          dsimp only [m', markStepParents] at hmk'
          split_ifs at hmk' with hmt
          · cases hs : steps[t]? with
            | none => rw [hs] at hmk'; simp [hne_f] at hmk'
            | some s =>
                cases s with
                | axiomClause _ => rw [hs] at hmk'; simp [hne_f] at hmk'
                | univRed u idx qc =>
                    rw [hs] at hmk'; simp only [hne_f, Bool.false_or, decide_eq_true_eq] at hmk'
                    subst hmk'
                    have hlt := (hstep_lt t ht_lt).1 u k qc hs
                    have hst : steps[t]'ht_lt = .univRed u k qc := by
                      have := List.getElem?_eq_getElem ht_lt; rw [hs] at this; exact Option.some.inj this.symm
                    have hmt' : m' t = true := by
                      dsimp only [m']
                      rw [markStepParents_ge_eq (hstep_lt t ht_lt).1 (hstep_lt t ht_lt).2 (Nat.le_refl t)]
                      exact hmt
                    exact Or.inr ⟨t, ht_lt, hlt, hmt', Or.inl ⟨u, qc, hst⟩⟩
                | ldResolve piv iL iR qc =>
                    rw [hs] at hmk'; simp only [hne_f, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hmk'
                    have hlt := (hstep_lt t ht_lt).2 piv iL iR qc hs
                    have hst : steps[t]'ht_lt = .ldResolve piv iL iR qc := by
                      have := List.getElem?_eq_getElem ht_lt; rw [hs] at this; exact Option.some.inj this.symm
                    have hmt' : m' t = true := by
                      dsimp only [m']
                      rw [markStepParents_ge_eq (hstep_lt t ht_lt).1 (hstep_lt t ht_lt).2 (Nat.le_refl t)]
                      exact hmt
                    rcases hmk' with rfl | rfl
                    · exact Or.inr ⟨t, ht_lt, hlt.1, hmt', Or.inr ⟨piv, k, iR, qc, hst, Or.inl rfl⟩⟩
                    · exact Or.inr ⟨t, ht_lt, hlt.2, hmt', Or.inr ⟨piv, iL, k, qc, hst, Or.inr rfl⟩⟩
          · rw [hne_f] at hmk'; cases hmk'
      exact markParents_inv hN hstep_lt t (by omega) m' ⟨hclosed', hreach'⟩

private theorem filter_range_len_lt {m : Nat → Bool} :
    ∀ (N k : Nat), k < N → m k = true →
      ((List.range k).filter m).length < ((List.range N).filter m).length
  | 0, _, hk, _ => False.elim (Nat.not_lt_zero _ hk)
  | N + 1, k, hk, hmk => by
      rw [List.range_succ, List.filter_append]
      simp only [List.length_append]
      by_cases hkn : k = N
      · subst hkn; simp [hmk]
      · have hlt := filter_range_len_lt N k (by omega) hmk
        omega

private theorem filter_range_getElem?_idx {m : Nat → Bool} :
    ∀ (N k : Nat), k < N → m k = true →
      getElem? ((List.range N).filter m) ((List.range k).filter m).length = some k
  | 0, _, hk, _ => False.elim (Nat.not_lt_zero _ hk)
  | N + 1, k, hk, hmk => by
      rw [List.range_succ, List.filter_append]
      by_cases hkn : k = N
      · subst hkn
        simp [hmk]
      · have hlt := filter_range_len_lt N k (by omega) hmk
        rw [List.getElem?_append_left hlt]
        exact filter_range_getElem?_idx N k (by omega) hmk

private theorem remap_clause_eq (steps : List LDStep) (newIdx : Nat → Nat) (k : Nat)
    (hk : k < steps.length) :
    (match steps[k]'hk with
     | .axiomClause c => LDStep.axiomClause c
     | .univRed u idx c => .univRed u (newIdx idx) c
     | .ldResolve piv iL iR c => .ldResolve piv (newIdx iL) (newIdx iR) c).clause =
      (steps[k]'hk).clause := by
  cases steps[k]'hk <;> rfl

private theorem ldStepsValid_of_forall {Φ : PCNF} :
    ∀ (steps : List LDStep) (prev : List LDClause),
      (∀ k (hk : k < steps.length),
        (steps[k]'hk).isValid Φ (prev ++ (steps.take k).map LDStep.clause) = true) →
      ldStepsValid Φ prev steps = true
  | [], _, _ => rfl
  | s :: ss, prev, h => by
      simp only [ldStepsValid, Bool.and_eq_true]
      refine ⟨by simpa using h 0 (Nat.zero_lt_succ _), ldStepsValid_of_forall ss (prev ++ [s.clause]) ?_⟩
      intro k hk
      have h1 := h (k + 1) (Nat.succ_lt_succ hk)
      simpa only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons,
        List.append_assoc, List.singleton_append] using h1

private theorem pruneLDProof_with_mark {Φ : PCNF} (π : LDQResProof Φ) :
    ∃ (π' : LDQResProof Φ) (mark : Nat → Bool),
      MarkClosedFrom π.steps π.steps.length 0 mark ∧
      mark (π.steps.length - 1) = true ∧
      (∀ j (hj : j < π'.steps.length), ∃ (k : Nat) (hk : k < π.steps.length),
        mark k = true ∧ (π'.steps[j]'hj).clause = (π.steps[k]'hk).clause) := by
  have hN : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hvalid := ldStepsValid_indexed π.valid
  have hstep_lt : ∀ k (hk : k < π.steps.length),
      (∀ u idx qc, π.steps[k]? = some (.univRed u idx qc) → idx < k) ∧
      (∀ piv iL iR qc, π.steps[k]? = some (.ldResolve piv iL iR qc) → iL < k ∧ iR < k) := by
    intro k hk
    have hv := hvalid k hk
    constructor
    · intro u idx qc hsk
      have heq : π.steps[k]'hk = .univRed u idx qc := by
        have := List.getElem?_eq_getElem hk; rw [hsk] at this; exact Option.some.inj this.symm
      rw [heq] at hv; dsimp only [LDStep.isValid] at hv
      let prevK := (π.steps.take k).map LDStep.clause
      change (match prevK[idx]? with | none => false | some _ => _) = true at hv
      cases hget : prevK[idx]? with
      | none => rw [hget] at hv; cases hv
      | some _ =>
          have hlt := (List.getElem?_eq_some_iff.mp hget).1
          simp only [prevK, List.length_map, List.length_take] at hlt; omega
    · intro piv iL iR qc hsk
      have heq : π.steps[k]'hk = .ldResolve piv iL iR qc := by
        have := List.getElem?_eq_getElem hk; rw [hsk] at this; exact Option.some.inj this.symm
      rw [heq] at hv; dsimp only [LDStep.isValid] at hv
      let prevK := (π.steps.take k).map LDStep.clause
      change (match prevK[iL]?, prevK[iR]? with | some _, some _ => _ | _, _ => false) = true at hv
      cases hL : prevK[iL]? with
      | none => rw [hL] at hv; cases hv
      | some _ =>
          cases hR : prevK[iR]? with
          | none => rw [hL, hR] at hv; cases hv
          | some _ =>
              have hltL := (List.getElem?_eq_some_iff.mp hL).1
              have hltR := (List.getElem?_eq_some_iff.mp hR).1
              simp only [prevK, List.length_map, List.length_take] at hltL hltR; omega
  let m0 : Nat → Bool := fun j => decide (j = π.steps.length - 1)
  have hm0_inv : MarkClosedFrom π.steps π.steps.length π.steps.length m0 := by
    refine ⟨fun k hk_ge hk_lt _ => by omega, fun k hk_lt hmk => ?_⟩
    exact Or.inl (of_decide_eq_true hmk)
  let mark := markParents π.steps π.steps.length m0
  have hmark_inv : MarkClosedFrom π.steps π.steps.length 0 mark :=
    markParents_inv hN hstep_lt π.steps.length (Nat.le_refl _) m0 hm0_inv
  have hmark_last : mark (π.steps.length - 1) = true :=
    markParents_mono π.steps.length (m := m0) (j := π.steps.length - 1) (decide_eq_true rfl)
  let kept : List Nat := (List.range π.steps.length).filter mark
  let newIdx (k : Nat) : Nat := ((List.range k).filter mark).length
  let remapStep (s : LDStep) : LDStep :=
    match s with
    | .axiomClause c => .axiomClause c
    | .univRed u idx c => .univRed u (newIdx idx) c
    | .ldResolve piv iL iR c => .ldResolve piv (newIdx iL) (newIdx iR) c
  let newSteps : List LDStep := kept.map fun k => remapStep (π.steps.getD k (.axiomClause []))
  have hgetD : ∀ (k : Nat) (hk : k < π.steps.length),
      π.steps.getD k (.axiomClause []) = π.steps[k]'hk := fun k hk => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  have hkept_ne : kept ≠ [] := by
    intro hnil
    have hm_in : π.steps.length - 1 ∈ kept :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hmark_last⟩
    rw [hnil] at hm_in; cases hm_in
  have hnew_ne : newSteps ≠ [] := by
    intro hnil; apply hkept_ne
    have := congrArg List.length hnil; simp [newSteps] at this; exact this
  have hkept_last : kept.getLast hkept_ne = π.steps.length - 1 := by
    have hsp : π.steps.length = (π.steps.length - 1) + 1 := by omega
    have hkeq : kept = (List.range (π.steps.length - 1)).filter mark ++ [π.steps.length - 1] := by
      dsimp only [kept]
      conv_lhs => rw [hsp, List.range_succ, List.filter_append]
      simp [hmark_last]
    simp_rw [hkeq, List.getLast_append_singleton]
  have hnew_last : (newSteps.getLast hnew_ne).clause = [] := by
    have hk_len : 0 < kept.length := List.length_pos_of_ne_nil hkept_ne
    have hn_len : newSteps.length = kept.length := by simp [newSteps]
    rw [List.getLast_eq_getElem hnew_ne]
    have hidx_new : newSteps.length - 1 < newSteps.length := by omega
    have hidx_kept : newSteps.length - 1 < kept.length := by omega
    have hstep_map : newSteps[newSteps.length - 1]'hidx_new =
        remapStep (π.steps.getD (kept[newSteps.length - 1]'hidx_kept) (.axiomClause [])) := by
      dsimp only [newSteps]; rw [List.getElem_map]
    have hlast_val : kept[newSteps.length - 1]'hidx_kept = π.steps.length - 1 := by
      have h1 := List.getLast_eq_getElem hkept_ne
      rw [hkept_last] at h1
      have hidx2 : kept.length - 1 < kept.length := by omega
      have h2 : kept[newSteps.length - 1]'hidx_kept = kept[kept.length - 1]'hidx2 := by
        congr 1; omega
      rw [h2, ← h1]
    have hlast_lt : π.steps.length - 1 < π.steps.length := by omega
    have hce := remap_clause_eq π.steps newIdx (π.steps.length - 1) hlast_lt
    rw [hstep_map, hlast_val, hgetD _ hlast_lt, hce, ← List.getLast_eq_getElem π.nonempty]
    exact π.concludes_empty
  have hkept_mem : ∀ j (hj : j < kept.length),
      kept[j]'hj < π.steps.length ∧ mark (kept[j]'hj) = true ∧ newIdx (kept[j]'hj) = j := by
    intro j hj
    have hmem : kept[j]'hj ∈ kept := List.getElem_mem hj
    obtain ⟨hr, hm⟩ := List.mem_filter.mp hmem
    have hk_lt := List.mem_range.mp hr
    refine ⟨hk_lt, hm, ?_⟩
    have hget := filter_range_getElem?_idx (m := mark) π.steps.length (kept[j]'hj) hk_lt hm
    have hlen_lt : newIdx (kept[j]'hj) < kept.length :=
      filter_range_len_lt π.steps.length (kept[j]'hj) hk_lt hm
    change kept[newIdx (kept[j]'hj)]? = some (kept[j]'hj) at hget
    rw [List.getElem?_eq_getElem hlen_lt] at hget
    have heq := Option.some.inj hget
    have hnd : kept.Nodup := List.Nodup.filter _ List.nodup_range
    exact (List.Nodup.getElem_inj_iff hnd).mp heq
  have hnew_valid : ldStepsValid Φ [] newSteps = true := by
    refine ldStepsValid_of_forall newSteps [] fun j hj => ?_
    rw [List.nil_append]
    have hj_kept : j < kept.length := by simpa [newSteps] using hj
    obtain ⟨hk_lt, hmk, hidx_eq⟩ := hkept_mem j hj_kept
    let k := kept[j]'hj_kept
    have hstep_eq : newSteps[j]'hj = remapStep (π.steps[k]'hk_lt) := by
      dsimp only [newSteps]
      rw [List.getElem_map, hgetD k hk_lt]
    have hv_orig := hvalid k hk_lt
    let prevNew := (newSteps.take j).map LDStep.clause
    have hprev_map : ∀ i (hi : i < k), mark i = true →
        prevNew[newIdx i]? = some (π.steps[i]'(Nat.lt_trans hi hk_lt)).clause := by
      intro i hi hmi
      have hni_lt : newIdx i < j := by
        rw [← hidx_eq]
        exact filter_range_len_lt k i hi hmi
      have hni_kept : newIdx i < kept.length := Nat.lt_trans hni_lt hj_kept
      have hget_kept : kept[newIdx i]? = some i :=
        filter_range_getElem?_idx (m := mark) π.steps.length i (Nat.lt_trans hi hk_lt) hmi
      have hki : kept[newIdx i]'hni_kept = i := by
        rw [List.getElem?_eq_getElem hni_kept] at hget_kept; exact Option.some.inj hget_kept
      have hlen_take : newIdx i < prevNew.length := by
        dsimp only [prevNew]
        rw [List.length_map, List.length_take]; simp [newSteps]; omega
      dsimp only [prevNew]
      rw [List.getElem?_eq_getElem hlen_take, List.getElem_map, List.getElem_take]
      congr 1
      dsimp only [newSteps]
      rw [List.getElem_map]
      have hki_lt : kept[newIdx i]'hni_kept < π.steps.length := by
        rw [hki]; exact Nat.lt_trans hi hk_lt
      rw [hgetD _ hki_lt]
      have hce := remap_clause_eq π.steps newIdx (kept[newIdx i]'hni_kept) hki_lt
      have hsteps_eq : π.steps[kept[newIdx i]'hni_kept]'hki_lt =
          π.steps[i]'(Nat.lt_trans hi hk_lt) := by
        apply Option.some.inj
        rw [← List.getElem?_eq_getElem hki_lt, ← List.getElem?_eq_getElem (Nat.lt_trans hi hk_lt), hki]
      rw [hce, hsteps_eq]
    let prevOrig := (π.steps.take k).map LDStep.clause
    have hprev_orig : ∀ i (hi : i < k),
        prevOrig[i]? = some (π.steps[i]'(Nat.lt_trans hi hk_lt)).clause := by
      intro i hi
      have hlt_t : i < prevOrig.length := by
        dsimp only [prevOrig]
        rw [List.length_map, List.length_take]; omega
      dsimp only [prevOrig]
      rw [List.getElem?_eq_getElem hlt_t, List.getElem_map, List.getElem_take]
    rw [hstep_eq]
    cases hs : π.steps[k]'hk_lt with
    | axiomClause c =>
        rw [hs] at hv_orig
        simpa [remapStep, LDStep.isValid] using hv_orig
    | univRed u idx c =>
        have hsk_some : π.steps[k]? = some (.univRed u idx c) := by
          rw [List.getElem?_eq_getElem hk_lt, hs]
        have hidx_lt := (hstep_lt k hk_lt).1 u idx c hsk_some
        have hidx_mark := (hmark_inv.1 k (Nat.zero_le _) hk_lt hmk).1 u idx c hsk_some
        rw [hs] at hv_orig
        dsimp only [LDStep.isValid, remapStep] at hv_orig ⊢
        change (match prevOrig[idx]? with | none => false | some _ => _) = true at hv_orig
        change (match prevNew[newIdx idx]? with | none => false | some _ => _) = true
        rw [hprev_orig idx hidx_lt] at hv_orig
        rw [hprev_map idx hidx_lt hidx_mark]
        exact hv_orig
    | ldResolve piv iL iR c =>
        have hsk_some : π.steps[k]? = some (.ldResolve piv iL iR c) := by
          rw [List.getElem?_eq_getElem hk_lt, hs]
        have hlt_pair := (hstep_lt k hk_lt).2 piv iL iR c hsk_some
        have hm_pair := (hmark_inv.1 k (Nat.zero_le _) hk_lt hmk).2 piv iL iR c hsk_some
        rw [hs] at hv_orig
        dsimp only [LDStep.isValid, remapStep] at hv_orig ⊢
        change (match prevOrig[iL]?, prevOrig[iR]? with | some _, some _ => _ | _, _ => false) = true at hv_orig
        change (match prevNew[newIdx iL]?, prevNew[newIdx iR]? with
          | some _, some _ => _ | _, _ => false) = true
        rw [hprev_orig iL hlt_pair.1, hprev_orig iR hlt_pair.2] at hv_orig
        rw [hprev_map iL hlt_pair.1 hm_pair.1, hprev_map iR hlt_pair.2 hm_pair.2]
        exact hv_orig
  refine ⟨{ steps := newSteps, nonempty := hnew_ne, valid := hnew_valid, concludes_empty := hnew_last },
    mark, hmark_inv, hmark_last, fun j hj => ?_⟩
  have hj_kept : j < kept.length := by simpa [newSteps] using hj
  obtain ⟨hk_lt, hmk, _⟩ := hkept_mem j hj_kept
  refine ⟨kept[j]'hj_kept, hk_lt, hmk, ?_⟩
  dsimp only [newSteps]
  rw [List.getElem_map, hgetD _ hk_lt]
  have hce := remap_clause_eq π.steps newIdx (kept[j]'hj_kept) hk_lt
  exact hce

private theorem mark_not_dead {n : Nat} (π : LDQResProof (kbkflqPCNF n)) (mark : Nat → Bool)
    (hclosed : MarkClosedFrom π.steps π.steps.length 0 mark) :
    ∀ d k (hk : k < π.steps.length), π.steps.length - 1 - k = d →
      mark k = true → ¬ PermanentDeadLQ n (π.steps[k]'hk).clause := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
      intro k hk hd hmk hdead
      rcases hclosed.2 k hk hmk with rfl | ⟨k', hk', hlt, hmk', hpar⟩
      · have hnil : (π.steps[π.steps.length - 1]'hk).clause = [] := by
          rw [← List.getLast_eq_getElem π.nonempty]; exact π.concludes_empty
        rw [hnil] at hdead
        rcases hdead with ⟨h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨⟨_, _, h1⟩, _⟩ <;> cases h1
      · have hd' : π.steps.length - 1 - k' < d := by omega
        have hnd' := ih (π.steps.length - 1 - k') hd' k' hk' rfl hmk'
        apply hnd'
        rcases hpar with ⟨u, qc, hs⟩ | ⟨piv, iL, iR, qc, hs, hlr⟩
        · obtain ⟨hi, hmono⟩ := (dead_mono_step π hk').1 u k qc hs
          exact hmono hdead
        · obtain ⟨hL, hR, hmono⟩ := (dead_mono_step π hk').2 piv iL iR qc hs
          rcases hlr with rfl | rfl
          · exact hmono (Or.inl hdead)
          · exact hmono (Or.inr hdead)

private theorem exists_full_clause {n : Nat} (hn : 1 ≤ n)
    (π : LDQResProof (kbkflqPCNF n)) (β : Fin (2 ^ n)) :
    ∃ (j : Nat) (hj : j < π.steps.length), FullLQ n β (π.steps[j]'hj).clause := by
  obtain ⟨π', mark, hmark_inv, _, hmap⟩ := pruneLDProof_with_mark π
  suffices h' : ∃ (j : Nat) (hj : j < π'.steps.length), FullLQ n β (π'.steps[j]'hj).clause by
    obtain ⟨j, hj, hfull⟩ := h'
    obtain ⟨k, hk, _, hceq⟩ := hmap j hj
    exact ⟨k, hk, hceq ▸ hfull⟩
  by_contra hno_full
  have hnf : ∀ j (hj : j < π'.steps.length), ¬ FullLQ n β (π'.steps[j]'hj).clause := fun j hj hf =>
    hno_full ⟨j, hj, hf⟩
  obtain ⟨st, hinv, m, hm, hm_empty⟩ := restrict_to_f_layer π' β
  have hm_clause_nd : ¬ PermanentDeadLQ n (π'.steps[m]'hm).clause := by
    obtain ⟨k, hk, hmk, hceq⟩ := hmap m hm
    rw [hceq]
    exact mark_not_dead π mark hmark_inv (π.steps.length - 1 - k) k hk rfl hmk
  obtain ⟨k₀, hk₀_lt, hak₀, sk₀, d₀, hsk₀, hd₀, hlt_f, piv, iL, iR, qc,
      _, _, _, _, _, _, _⟩ := exists_min_k0 hn π' β st hinv hm hm_empty
  have hstruct := activeAt_struct hn π' β st hinv hm hm_empty hm_clause_nd hk₀_lt hak₀
    ⟨sk₀, d₀, hsk₀, hd₀, hlt_f⟩ hnf k₀ hk₀_lt ActiveAt.root sk₀ d₀ hsk₀ hd₀
  apply hnf k₀ hk₀_lt
  rcases hstruct with ⟨r, hr, hneg, _⟩ | ⟨hcov, _, _⟩
  · have hlt := hlt_f _ hneg; dsimp only at hlt; omega
  · intro r hr
    rcases hcov r hr with hpos | hopp
    · have hlt := hlt_f _ hpos; dsimp only at hlt; omega
    · exact hopp

/-- **Unconditional Exponential `LD-Q-Res` Lower Bound on `KBKF-lq_n`:**
Every `LDQResProof (kbkflqPCNF n)` requires size at least `2 ^ n`
(whereas `QU-Res` refutes `kbkflqPCNF n` in `≤ 17 * n + 7` steps). -/
theorem ldQRes_kbkflq_exp_lower_bound (n : Nat) (π : LDQResProof (kbkflqPCNF n)) :
    2 ^ n ≤ π.size := by
  by_cases hn0 : n = 0
  · subst hn0; exact π.one_le_size
  · have hn : 1 ≤ n := by omega
    let stepCl (j : Nat) : LDClause := (π.steps.map LDStep.clause).getD j []
    have hstepCl : ∀ (j : Nat) (hj : j < π.steps.length), stepCl j = (π.steps[j]'hj).clause := fun j hj => by
      simp only [stepCl, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
        Option.map_some, Option.getD_some]
    let matchJ (β : Fin (2 ^ n)) (j : Nat) : Bool :=
      (List.range n).all fun r => decide (oppU n β r ∈ stepCl j)
    let pickJ (β : Fin (2 ^ n)) : Nat := ((List.range π.steps.length).find? (matchJ β)).getD 0
    have hpick : ∀ β : Fin (2 ^ n),
        pickJ β < π.steps.length ∧ ∀ r < n, oppU n β r ∈ stepCl (pickJ β) := by
      intro β
      obtain ⟨j₀, hj₀_lt, hj₀_full⟩ := exists_full_clause hn π β
      cases hf : (List.range π.steps.length).find? (matchJ β) with
      | none =>
          exfalso
          refine (List.find?_eq_none.mp hf) j₀ (List.mem_range.mpr hj₀_lt) ?_
          exact List.all_eq_true.mpr fun r hr =>
            decide_eq_true (hstepCl j₀ hj₀_lt ▸ hj₀_full r (List.mem_range.mp hr))
      | some jFound =>
          have hp : pickJ β = jFound := by dsimp only [pickJ]; rw [hf]; rfl
          rw [hp]
          exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some hf),
            fun r hr => of_decide_eq_true
              (List.all_eq_true.mp (List.find?_some (p := matchJ β) hf) r (List.mem_range.mpr hr))⟩
    refine inj_fin_le pickJ (fun β => (hpick β).1) fun β₁ β₂ heq => ?_
    apply Fin.ext
    apply bitAt_inj n β₁.val β₂.val β₁.isLt β₂.isLt
    intro r hr
    have h1 := (hpick β₁).2 r hr
    have h2 := (hpick β₂).2 r hr
    rw [heq, hstepCl _ (hpick β₂).1] at h1
    rw [hstepCl _ (hpick β₂).1] at h2
    have huniq := (kbkflq_proof_step_spec π (hpick β₂).1).2.2.2.2
    have heq_lit := huniq _ h1 _ h2 (by simp [oppU])
    have hpol := congrArg LDLit.pol heq_lit
    dsimp only [oppU] at hpol
    change bitAtFin n β₁ r = bitAtFin n β₂ r
    cases hb1 : bitAtFin n β₁ r <;> cases hb2 : bitAtFin n β₂ r
    · rfl
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hpol; cases hpol
    · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hpol; cases hpol
    · rfl

end PNP.QBFKBKFLqLowerBound
