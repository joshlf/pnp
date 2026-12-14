/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CS24IRAndExpansionSim
import PNP.LongDistanceQResCore
import PNP.QBFFregeGenuineTransfer

/-!
# CS24 Uniform QBF Certification Atlas (`IRM-calc`, `IR-calc`, `∀Exp+Res`, `Q-Res`, `LD-Q-Res`)

Completes Chew–Slivovsky (*LMCS* 20(1:14), 2024, Secs 4–5) polynomial simulation of
`IRM-calc` (`Theorem 5.9`), `IR-calc` (`Theorem 4.15`), `∀Exp+Res` & `Q-Res` (`Corollary 4.16`),
and `LD-Q-Res` (`Corollary 5.10`) in `EF + ∀-red`, alongside family-level `HasPolyQEF` /
`HasPolyCircuitStrategyAndEF` transfer and concrete separating witnesses.
-/

namespace PNP.CS24UniformQBFCertAtlas

open PNP.QBFProofComplexityCore PNP.LongDistanceQResCore PNP.IRMCalcCore PNP.IRMStrategyExtraction
open PNP.ExtendedAndSubstitutionFrege PNP.QBFFregeStrategyCore PNP.QBFFregeAC0Compile
open PNP.FregeAndEFForallRedCore PNP.QBFFregeCircuitStrategy PNP.CS24PolicyCore
open PNP.CS24IRMRuleSim PNP.CS24IRAndExpansionSim PNP.QBFFregeGenuineTransfer

private theorem cs24_mem_zipIdx_iff {α : Type*} {xs : List α} {a : α} {i : Nat} :
    (a, i) ∈ xs.zipIdx ↔ ∃ hi : i < xs.length, xs[i]'hi = a :=
  (@List.mem_zipIdx_iff_getElem? α (a, i) xs).trans List.getElem?_eq_some_iff
private theorem cs24_irmClauseEq_mem_symm {c₁ c₂ : IRMClause} (heq : irmClauseEq c₁ c₂ = true) :
    ∀ l ∈ c₂, l ∈ c₁ := fun l hl => by
  simp only [irmClauseEq, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at heq; exact heq.2 l hl
private theorem cs24_irmClauseWF_mem {P : Prefix} {c : IRMClause} (hwf : irmClauseWF P c = true)
    {l : IRMLit} (hl : l ∈ c) : isExistVar P l.var = true ∧ l.annot = irmCanonAnnot P l.var l.annot := by
  simp only [irmClauseWF, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hwf; exact hwf l hl

private theorem cs24_irmLookup_append (a b : List (Nat × LDPol)) (u : Nat) :
    irmLookup (a ++ b) u = match irmLookup a u with | some x => some x | none => irmLookup b u := by
  induction a with
  | nil => simp [irmLookup]
  | cons p rest ih =>
      simp only [irmLookup, List.cons_append, List.find?_cons] at ih ⊢
      by_cases hp : (p.1 == u) = true
      · simp [hp]
      · have hpf : (p.1 == u) = false := Bool.eq_false_iff.mpr hp; simp only [hpf]; exact ih

private theorem cs24_hm_and {N : Nat} {A B : PForm} (hA : A.maxVarSucc ≤ N) (hB : B.maxVarSucc ≤ N) :
    (A.and B).maxVarSucc ≤ N := by rw [maxVarSucc_and]; exact Nat.max_le.mpr ⟨hA, hB⟩

private theorem cs24_hm_neg {N : Nat} {A : PForm} (hA : A.maxVarSucc ≤ N) :
    A.neg.maxVarSucc ≤ N := by rw [maxVarSucc_neg]; exact hA

private theorem cs24_hm_or {N : Nat} {A B : PForm} (hA : A.maxVarSucc ≤ N) (hB : B.maxVarSucc ≤ N) :
    (A.or B).maxVarSucc ≤ N := by rw [maxVarSucc_or]; exact Nat.max_le.mpr ⟨hA, hB⟩

private theorem cs24_hm_iff {N : Nat} {A B : PForm} (hA : A.maxVarSucc ≤ N) (hB : B.maxVarSucc ≤ N) :
    (A.iff B).maxVarSucc ≤ N := by rw [maxVarSucc_iff]; exact Nat.max_le.mpr ⟨hA, hB⟩

private theorem cs24_hm_ite {N : Nat} {c t e : PForm} (hc : c.maxVarSucc ≤ N)
    (ht : t.maxVarSucc ≤ N) (he : e.maxVarSucc ≤ N) : (c.iteForm t e).maxVarSucc ≤ N := by
  rw [maxVarSucc_iteForm]; exact Nat.max_le.mpr ⟨hc, Nat.max_le.mpr ⟨ht, he⟩⟩

private theorem cs24_hm_imp {N : Nat} {A B : PForm} (hA : A.maxVarSucc ≤ N) (hB : B.maxVarSucc ≤ N) :
    (A.imp B).maxVarSucc ≤ N := by simp only [PForm.maxVarSucc]; exact Nat.max_le.mpr ⟨hA, hB⟩

private theorem cs24_mono_m (k : Nat) {Φ : PCNF} {base : Nat} {defs avail : List PForm} {F : PForm}
    {c N M : Nat} (h : QEFDerives Φ base defs avail F (c + k * (schemaMaxTree * N))) (hM : N ≤ M) :
    QEFDerives Φ base defs avail F (c + k * (schemaMaxTree * M)) :=
  h.mono (fun _ hx => hx) (Nat.add_le_add_left (Nat.mul_le_mul_left k (cs24_sch_mul_le hM)) c)
private theorem qef_trans_m {Φ : PCNF} {base : Nat} {defs avail : List PForm} {A B C : PForm} {c1 c2 M : Nat}
    (h1 : QEFDerives Φ base defs avail (A.imp B) c1) (h2 : QEFDerives Φ base defs avail (B.imp C) c2)
    (hmA : A.maxVarSucc ≤ base + defs.length) (hmB : B.maxVarSucc ≤ base + defs.length)
    (hmC : C.maxVarSucc ≤ base + defs.length) (hM : max A.formSize (max B.formSize C.formSize) + 1 ≤ M) :
    QEFDerives Φ base defs avail (A.imp C) (c1 + c2 + 3 * (schemaMaxTree * M)) :=
  cs24_mono_m 3 (qef_imp_trans h1 h2 hmA hmB hmC) hM
private theorem qef_mp_m {Φ : PCNF} {base : Nat} {defs avail : List PForm} {H A B : PForm} {c1 c2 M : Nat}
    (h1 : QEFDerives Φ base defs avail (H.imp (A.imp B)) c1) (h2 : QEFDerives Φ base defs avail (H.imp A) c2)
    (hmH : H.maxVarSucc ≤ base + defs.length) (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) (hM : max H.formSize (max A.formSize B.formSize) + 1 ≤ M) :
    QEFDerives Φ base defs avail (H.imp B) (c1 + c2 + 3 * (schemaMaxTree * M)) :=
  cs24_mono_m 3 (qef_mp_under h1 h2 hmH hmA hmB) hM
private theorem qef_const_m {Φ : PCNF} {base : Nat} {defs avail : List PForm} {H A B : PForm} {c M : Nat}
    (h : QEFDerives Φ base defs avail (H.imp B) c) (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length) (hmB : B.maxVarSucc ≤ base + defs.length)
    (hM : H.formSize + A.formSize + B.formSize + 15 ≤ M) :
    QEFDerives Φ base defs avail (H.imp (A.imp B)) (c + 12 * (schemaMaxTree * M)) :=
  cs24_mono_m 12 (cs24_qef_imp_const_under h hmH hmA hmB) hM
private theorem qef_and_i_m {Φ : PCNF} {base : Nat} {defs avail : List PForm} {H A B : PForm} {c1 c2 M : Nat}
    (h1 : QEFDerives Φ base defs avail (H.imp A) c1) (h2 : QEFDerives Φ base defs avail (H.imp B) c2)
    (hmH : H.maxVarSucc ≤ base + defs.length) (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) (hM : max H.formSize (max A.formSize B.formSize) + 1 ≤ M) :
    QEFDerives Φ base defs avail (H.imp (A.and B)) (c1 + c2 + 3 * (schemaMaxTree * M)) :=
  cs24_mono_m 3 (qef_and_intro_under h1 h2 hmH hmA hmB) hM
private theorem qef_and_l_m {Φ : PCNF} {base : Nat} {defs avail : List PForm} {H A B : PForm} {c M : Nat}
    (h : QEFDerives Φ base defs avail (H.imp (A.and B)) c) (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length) (hmB : B.maxVarSucc ≤ base + defs.length)
    (hM : max H.formSize (A.formSize + B.formSize + 6) + 1 ≤ M) :
    QEFDerives Φ base defs avail (H.imp A) (c + 4 * (schemaMaxTree * M)) :=
  cs24_mono_m 4 (qef_and_left_under h hmH hmA hmB) hM
private theorem qef_and_r_m {Φ : PCNF} {base : Nat} {defs avail : List PForm} {H A B : PForm} {c M : Nat}
    (h : QEFDerives Φ base defs avail (H.imp (A.and B)) c) (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length) (hmB : B.maxVarSucc ≤ base + defs.length)
    (hM : max H.formSize (A.formSize + B.formSize + 6) + 1 ≤ M) :
    QEFDerives Φ base defs avail (H.imp B) (c + 4 * (schemaMaxTree * M)) :=
  cs24_mono_m 4 (qef_and_right_under h hmH hmA hmB) hM
private theorem qef_or_l_m {Φ : PCNF} {base : Nat} {defs avail : List PForm} {H A B : PForm} {c M : Nat}
    (h : QEFDerives Φ base defs avail (H.imp A) c) (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length) (hmB : B.maxVarSucc ≤ base + defs.length)
    (hM : max H.formSize (max A.formSize B.formSize) + 1 ≤ M) :
    QEFDerives Φ base defs avail (H.imp (A.or B)) (c + 2 * (schemaMaxTree * M)) :=
  cs24_mono_m 2 (qef_or_inl_under h hmH hmA hmB) hM
private theorem qef_or_r_m {Φ : PCNF} {base : Nat} {defs avail : List PForm} {H A B : PForm} {c M : Nat}
    (h : QEFDerives Φ base defs avail (H.imp B) c) (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length) (hmB : B.maxVarSucc ≤ base + defs.length)
    (hM : max H.formSize (max A.formSize B.formSize) + 1 ≤ M) :
    QEFDerives Φ base defs avail (H.imp (A.or B)) (c + 2 * (schemaMaxTree * M)) :=
  cs24_mono_m 2 (qef_or_inr_under h hmH hmA hmB) hM
private theorem qef_case_m {Φ : PCNF} {base : Nat} {defs avail : List PForm} {H A B : PForm} {c1 c2 M : Nat}
    (h1 : QEFDerives Φ base defs avail (H.imp (A.imp B)) c1)
    (h2 : QEFDerives Φ base defs avail (H.imp (A.neg.imp B)) c2) (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length) (hmB : B.maxVarSucc ≤ base + defs.length)
    (hM : max H.formSize (A.formSize + B.formSize + 6) + 1 ≤ M) :
    QEFDerives Φ base defs avail (H.imp B) (c1 + c2 + 24 * (schemaMaxTree * M)) :=
  cs24_mono_m 24 (qef_case_split_under h1 h2 hmH hmA hmB) hM
private theorem qef_exf_m {Φ : PCNF} {base : Nat} {defs avail : List PForm} {H A B : PForm} {c1 c2 M : Nat}
    (h1 : QEFDerives Φ base defs avail (H.imp A) c1) (h2 : QEFDerives Φ base defs avail (H.imp A.neg) c2)
    (hmH : H.maxVarSucc ≤ base + defs.length) (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) (hM : max H.formSize (A.formSize + B.formSize + 6) + 1 ≤ M) :
    QEFDerives Φ base defs avail (H.imp B) (c1 + c2 + 16 * (schemaMaxTree * M)) :=
  cs24_mono_m 16 (qef_ex_falso_under h1 h2 hmH hmA hmB) hM
private theorem qef_iff_mp_m {Φ : PCNF} {base : Nat} {defs avail : List PForm} {H A B : PForm} {c M : Nat}
    (h : QEFDerives Φ base defs avail (H.imp (A.iff B)) c) (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length) (hmB : B.maxVarSucc ≤ base + defs.length)
    (hM : max H.formSize (2 * A.formSize + 2 * B.formSize + 8) + 1 ≤ M) :
    QEFDerives Φ base defs avail (H.imp (A.imp B)) (c + 5 * (schemaMaxTree * M)) :=
  cs24_mono_m 5 (qef_iff_mp_under h hmH hmA hmB) hM
private theorem qef_iff_mpr_m {Φ : PCNF} {base : Nat} {defs avail : List PForm} {H A B : PForm} {c M : Nat}
    (h : QEFDerives Φ base defs avail (H.imp (A.iff B)) c) (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length) (hmB : B.maxVarSucc ≤ base + defs.length)
    (hM : max H.formSize (2 * A.formSize + 2 * B.formSize + 8) + 1 ≤ M) :
    QEFDerives Φ base defs avail (H.imp (B.imp A)) (c + 5 * (schemaMaxTree * M)) :=
  cs24_mono_m 5 (qef_iff_mpr_under h hmH hmA hmB) hM
private theorem qef_iff_i_m {Φ : PCNF} {base : Nat} {defs avail : List PForm} {H A B : PForm} {c1 c2 M : Nat}
    (h1 : QEFDerives Φ base defs avail (H.imp (A.imp B)) c1) (h2 : QEFDerives Φ base defs avail (H.imp (B.imp A)) c2)
    (hmH : H.maxVarSucc ≤ base + defs.length) (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length)
    (hM : max H.formSize (max (A.imp B).formSize (B.imp A).formSize) + 1 ≤ M) :
    QEFDerives Φ base defs avail (H.imp (A.iff B)) (c1 + c2 + 3 * (schemaMaxTree * M)) :=
  cs24_mono_m 3 (qef_iff_intro_under h1 h2 hmH hmA hmB) hM
private theorem qef_cur_m {Φ : PCNF} {base : Nat} {defs avail : List PForm} {H A B : PForm} {c M : Nat}
    (h : QEFDerives Φ base defs avail ((A.and H).imp B) c) (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length) (hmB : B.maxVarSucc ≤ base + defs.length)
    (hM : H.formSize + A.formSize + B.formSize + 5 ≤ M) :
    QEFDerives Φ base defs avail (H.imp (A.imp B)) (c + 2 * (schemaMaxTree * M)) :=
  cs24_mono_m 2 (qef_and_imp_to_imp_under h hmH hmA hmB) hM
private theorem qef_contra_m {Φ : PCNF} {base : Nat} {defs avail : List PForm} {H A B : PForm} {c1 c2 M : Nat}
    (h1 : QEFDerives Φ base defs avail (H.imp (A.imp B)) c1) (h2 : QEFDerives Φ base defs avail (H.imp B.neg) c2)
    (hmH : H.maxVarSucc ≤ base + defs.length) (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) (hM : H.formSize + A.formSize + B.formSize + 15 ≤ M) :
    QEFDerives Φ base defs avail (H.imp A.neg) (c1 + c2 + 44 * (schemaMaxTree * M)) :=
  cs24_mono_m 44 (cs24_qef_contrapose_bot h1 h2 hmH hmA hmB) hM
private theorem qef_top_m {Φ : PCNF} {base : Nat} {defs avail : List PForm} (H : PForm) {M : Nat}
    (hmH : H.maxVarSucc ≤ base + defs.length) (hM : H.formSize + 5 ≤ M) :
    QEFDerives Φ base defs avail (H.imp PForm.top) (3 * (schemaMaxTree * M)) := by
  have hmT : PForm.top.maxVarSucc ≤ base + defs.length := by rw [maxVarSucc_top]; exact Nat.zero_le _
  have h1 := qef_imp_const (qef_top (Φ := Φ) (base := base) (defs := defs) (avail := avail)) hmH hmT
  have k0 : schemaMaxTree ≤ schemaMaxTree * M := by simpa [Nat.mul_one] using cs24_sch_mul_le (show 1 ≤ M by omega)
  have k1 := cs24_sch_mul_le (show max H.formSize PForm.top.formSize + 1 ≤ M by rw [formSize_top]; omega)
  exact h1.mono (fun _ hx => hx) (by omega)
private theorem qef_ctx_m {Φ : PCNF} {base : Nat} {defs avail : List PForm} (A H K : PForm) {M : Nat}
    (hK : K = A.and H) (hmA : A.maxVarSucc ≤ base + defs.length) (hmH : H.maxVarSucc ≤ base + defs.length)
    (hM : H.formSize + A.formSize + 12 ≤ M) :
    QEFDerives Φ base defs avail (K.imp A) (5 * (schemaMaxTree * M)) ∧
    QEFDerives Φ base defs avail (K.imp H) (5 * (schemaMaxTree * M)) := by
  subst hK; have hmK := cs24_hm_and hmA hmH
  have hsK : (A.and H).formSize = A.formSize + H.formSize + 5 := formSize_and A H
  have hKr := qef_imp_refl (Φ := Φ) (base := base) (defs := defs) (avail := avail) (A.and H) hmK
  have k1 := cs24_sch_mul_le (show (A.and H).formSize + 1 ≤ M by omega)
  have k2 := cs24_sch_mul_le (show max (A.and H).formSize (A.formSize + H.formSize + 6) + 1 ≤ M by omega)
  exact ⟨(qef_and_left_under hKr hmK hmA hmH).mono (fun _ hx => hx) (by omega),
    (qef_and_right_under hKr hmK hmA hmH).mono (fun _ hx => hx) (by omega)⟩
private theorem qef_anno_some_s_m {Φ : PCNF} {base : Nat} {defs avail : List PForm} {H s v : PForm} {p : LDPol}
    {c M : Nat} (h : QEFDerives Φ base defs avail (H.imp (annoBoolPForm s v (some p))) c)
    (hmH : H.maxVarSucc ≤ base + defs.length) (hms : s.maxVarSucc ≤ base + defs.length)
    (hmv : v.maxVarSucc ≤ base + defs.length) (hM : H.formSize + s.formSize + v.formSize + 15 ≤ M) :
    QEFDerives Φ base defs avail (H.imp s) (c + 4 * (schemaMaxTree * M)) := by
  cases p
  · exact qef_and_l_m h hmH hms hmv (by omega)
  · exact qef_and_l_m h hmH hms (cs24_hm_neg hmv) (by rw [formSize_neg]; omega)
  · exact h.mono (fun _ hx => hx) (by omega)
private theorem qef_anno_ldBool_m {Φ : PCNF} {base : Nat} {defs avail : List PForm} {H s v : PForm} {b : Bool}
    {c M : Nat} (h : QEFDerives Φ base defs avail (H.imp (annoBoolPForm s v (some (ldPolOfBool b)))) c)
    (hmH : H.maxVarSucc ≤ base + defs.length) (hms : s.maxVarSucc ≤ base + defs.length)
    (hmv : v.maxVarSucc ≤ base + defs.length) (hM : H.formSize + s.formSize + v.formSize + 15 ≤ M) :
    QEFDerives Φ base defs avail (H.imp (if b then v else v.neg)) (c + 4 * (schemaMaxTree * M)) := by
  cases b <;> dsimp only [ldPolOfBool, annoBoolPForm] at h <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact qef_and_r_m (M := M) h hmH hms (cs24_hm_neg hmv) (by rw [formSize_neg]; omega)
  · exact qef_and_r_m (M := M) h hmH hms hmv (by omega)
private theorem qef_imp_trans_m {Φ : PCNF} {base : Nat} {defs avail : List PForm} {H A B C : PForm} {c1 c2 M : Nat}
    (h1 : QEFDerives Φ base defs avail (H.imp (A.imp B)) c1) (h2 : QEFDerives Φ base defs avail (H.imp (B.imp C)) c2)
    (hmH : H.maxVarSucc ≤ base + defs.length) (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) (hmC : C.maxVarSucc ≤ base + defs.length)
    (hM : H.formSize + A.formSize + B.formSize + C.formSize + 15 ≤ M) :
    QEFDerives Φ base defs avail (H.imp (A.imp C)) (c1 + c2 + 36 * (schemaMaxTree * M)) :=
  cs24_mono_m 36 (qef_imp_trans_under h1 h2 hmH hmA hmB hmC) hM
private theorem qef_not_to_imp_m {Φ : PCNF} {base : Nat} {defs avail : List PForm} {H A G : PForm} {c M : Nat}
    (hneg : QEFDerives Φ base defs avail (H.imp A.neg) c) (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length) (hmG : G.maxVarSucc ≤ base + defs.length)
    (hM : H.formSize + A.formSize + G.formSize + 15 ≤ M) :
    QEFDerives Φ base defs avail (H.imp (A.imp G)) (c + 36 * (schemaMaxTree * M)) :=
  cs24_mono_m 36 (qef_not_to_imp_under hneg hmH hmA hmG) hM

private theorem cs24_res_eqd_maxVar {Φ : PCNF} {base : Nat} {defs : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol)) :
    let base0 := base + defs.length; let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    ∀ j ≤ (univVarsAsc Φ).length, (PForm.var (resEqVar base0 j)).maxVarSucc ≤ base + defs'.length ∧
      (PForm.var (resDifVar base0 j)).maxVarSucc ≤ base + defs'.length := by
  intro base0 defs' j hj; dsimp only [defs']
  rw [List.length_append, resPolicyDefs_length]; simp only [PForm.maxVarSucc]
  have h1 := cs24_resEqVar_lt (base0 := base0) (m := (univVarsAsc Φ).length) (k := j) hj
  have h2 := cs24_resDifVar_lt (base0 := base0) (m := (univVarsAsc Φ).length) (k := j) hj
  dsimp only [base0] at h1 h2 ⊢; omega

/-! ### Section 1B: Resolution Chain Monotonicity and Policy Preservation -/

private theorem cs24_qef_ite_mp_b (b : Bool) {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {K c t e : PForm} {a1 a2 : Nat} (h1 : QEFDerives Φ base defs avail (K.imp (PForm.iteForm c t e)) a1)
    (h2 : QEFDerives Φ base defs avail (K.imp (cond b c c.neg)) a2) (hmK : K.maxVarSucc ≤ base + defs.length)
    (hmc : c.maxVarSucc ≤ base + defs.length) (hmt : t.maxVarSucc ≤ base + defs.length)
    (hme : e.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (K.imp (cond b t e))
      (a1 + a2 + 12 * (schemaMaxTree * (max K.formSize (2 * c.formSize + t.formSize + e.formSize + 15) + 1))) := by
  cases b <;> [exact qef_ite_mp_false h1 h2 hmK hmc hmt hme; exact qef_ite_mp_true h1 h2 hmK hmc hmt hme]

private theorem cs24_qef_ite_mpr_b (b : Bool) {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {K c t e : PForm} {a1 a2 : Nat} (h1 : QEFDerives Φ base defs avail (K.imp (cond b c c.neg)) a1)
    (h2 : QEFDerives Φ base defs avail (K.imp (cond b t e)) a2) (hmK : K.maxVarSucc ≤ base + defs.length)
    (hmc : c.maxVarSucc ≤ base + defs.length) (hmt : t.maxVarSucc ≤ base + defs.length)
    (hme : e.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (K.imp (PForm.iteForm c t e))
      (a1 + a2 + 24 * (schemaMaxTree * (max K.formSize (2 * c.formSize + t.formSize + e.formSize + 15) + 1))) := by
  cases b <;> [exact qef_ite_mpr_false h1 h2 hmK hmc hmt hme; exact qef_ite_mpr_true h1 h2 hmK hmc hmt hme]

/-- Shared core for peeling `PForm.iteForm c t e` inside `H → (X ↔ ite c t e)`. -/
private theorem cs24_qef_ite_of_cond_iff (b : Bool) {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H X c t e : PForm} {c1 c2 : Nat} (h_eq : QEFDerives Φ base defs avail (H.imp (X.iff (PForm.iteForm c t e))) c1)
    (hc : QEFDerives Φ base defs avail (H.imp (cond b c c.neg)) c2) (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmX : X.maxVarSucc ≤ base + defs.length) (hmc : c.maxVarSucc ≤ base + defs.length)
    (hmt : t.maxVarSucc ≤ base + defs.length) (hme : e.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (H.imp (X.iff (cond b t e)))
      (2 * c1 + 2 * c2 + 120 * (schemaMaxTree * (H.formSize + 2 * X.formSize + 4 * c.formSize +
        2 * t.formSize + 2 * e.formSize + 40))) := by
  have hmC : (cond b c c.neg).maxVarSucc ≤ base + defs.length := by cases b <;> [exact cs24_hm_neg hmc; exact hmc]
  have hsC : (cond b c c.neg).formSize ≤ c.formSize + 2 := by
    cases b <;> [exact Nat.le_of_eq (formSize_neg c); exact Nat.le_add_right _ _]
  have hmtgt : (cond b t e).maxVarSucc ≤ base + defs.length := by cases b <;> assumption
  have hstgt : (cond b t e).formSize ≤ t.formSize + e.formSize := by
    cases b <;> [exact Nat.le_add_left _ _; exact Nat.le_add_right _ _]
  have hmit : (PForm.iteForm c t e).maxVarSucc ≤ base + defs.length := cs24_hm_ite hmc hmt hme
  have hsit : (PForm.iteForm c t e).formSize ≤ 2 * c.formSize + t.formSize + e.formSize + 10 := by
    dsimp only [PForm.iteForm]; rw [formSize_and]; simp only [PForm.formSize]; rw [formSize_neg]; omega
  let M := H.formSize + 2 * X.formSize + 4 * c.formSize + 2 * t.formSize + 2 * e.formSize + 40
  let S := schemaMaxTree * M; have hS_def : schemaMaxTree * M = S := rfl
  have h_fwd : QEFDerives Φ base defs avail (H.imp (X.imp (cond b t e))) (c1 + c2 + 55 * S) := by
    let K := X.and H; have hmK := cs24_hm_and hmX hmH
    have hsK : K.formSize = X.formSize + H.formSize + 5 := formSize_and X H
    obtain ⟨hKX, hKH⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs) (avail := avail) X H K (M := M)
      rfl hmX hmH (by omega)
    have hK_eq := qef_trans_m (M := M) hKH h_eq hmK hmH (cs24_hm_iff hmX hmit) (by rw [formSize_iff]; omega)
    have hK_it := qef_mp_m (M := M) (qef_iff_mp_m (M := M) hK_eq hmK hmX hmit (by omega)) hKX hmK hmX hmit (by omega)
    have hK_c := qef_trans_m (M := M) hKH hc hmK hmH hmC (by omega)
    have hK_tgt := (cs24_qef_ite_mp_b b hK_it hK_c hmK hmc hmt hme).mono (fun _ hx => hx)
      (Nat.add_le_add_left (cs24_sch_k_le 12 12 _ M (Nat.le_refl _) (by omega)) _)
    exact (qef_cur_m (M := M) hK_tgt hmH hmX hmtgt (by omega)).mono (fun _ hx => hx) (by rw [hS_def]; omega)
  have h_bwd : QEFDerives Φ base defs avail (H.imp ((cond b t e).imp X)) (c1 + c2 + 60 * S) := by
    let K := (cond b t e).and H; have hmK := cs24_hm_and hmtgt hmH
    have hsK : K.formSize = (cond b t e).formSize + H.formSize + 5 := formSize_and (cond b t e) H
    obtain ⟨hKT, hKH⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs) (avail := avail)
      (cond b t e) H K (M := M) rfl hmtgt hmH (by omega)
    have hK_c := qef_trans_m (M := M) hKH hc hmK hmH hmC (by omega)
    have hK_it := (cs24_qef_ite_mpr_b b hK_c hKT hmK hmc hmt hme).mono (fun _ hx => hx)
      (Nat.add_le_add_left (cs24_sch_k_le 24 24 _ M (Nat.le_refl _) (by omega)) _)
    have hK_eq := qef_trans_m (M := M) hKH h_eq hmK hmH (cs24_hm_iff hmX hmit) (by rw [formSize_iff]; omega)
    have hK_X := qef_mp_m (M := M) (qef_iff_mpr_m (M := M) hK_eq hmK hmX hmit (by omega)) hK_it hmK hmit hmX (by omega)
    exact (qef_cur_m (M := M) hK_X hmH hmtgt hmX (by omega)).mono (fun _ hx => hx) (by rw [hS_def]; omega)
  exact (qef_iff_i_m (M := M) h_fwd h_bwd hmH hmX hmtgt (by simp only [PForm.formSize]; omega)).mono
    (fun _ hx => hx) (by rw [hS_def]; omega)

/-- `formSize` and `maxVarSucc` bounds for `instValPForm`. -/
private theorem cs24_instVal_bounds (s v : Nat) (a : Option LDPol) {N : Nat} (hs : s < N) (hv : v < N) :
    let p := instValPForm (PForm.var s) (PForm.var v) a
    p.1.maxVarSucc ≤ N ∧ p.2.maxVarSucc ≤ N ∧ p.1.formSize ≤ 3 ∧ p.2.formSize ≤ 16 := by
  dsimp only [instValPForm]; cases a with
  | none => simp [PForm.maxVarSucc, PForm.formSize]; omega
  | some q => cases q <;> simp [boolPForm, PForm.top, PForm.iteForm, PForm.and, PForm.neg,
      PForm.maxVarSucc, PForm.formSize] <;> omega

/-- Shared `maxVarSucc` and `formSize` bounds for `resStepQuad` wire formulas when `¬(u_k < v)`. -/
private theorem cs24_res_gt_quad_bounds {Φ : PCNF} {base : Nat} {defs : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
    (hvalid' : pefExtValid base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)))
    {k : Nat} (hk : k < (univVarsAsc Φ).length)
    (hnlt : ¬ levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) < levelOf Φ.qprefix v) :
    let base0 := base + defs.length; let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let sel := (PForm.var (resEqVar base0 k)).iteForm (PForm.var v) (PForm.var (resDifVar base0 k))
    sel.maxVarSucc ≤ base + defs'.length ∧
    (PForm.var (P_R.setAt k)).maxVarSucc ≤ base + defs'.length ∧
    (PForm.var (P_L.setAt k)).maxVarSucc ≤ base + defs'.length ∧
    (PForm.var (P_R.valAt k)).maxVarSucc ≤ base + defs'.length ∧
    (PForm.var (P_L.valAt k)).maxVarSucc ≤ base + defs'.length ∧
    (PForm.var ((resPolicy Φ base0).setAt k)).maxVarSucc ≤ base + defs'.length ∧
    (PForm.var ((resPolicy Φ base0).valAt k)).maxVarSucc ≤ base + defs'.length ∧
    sel.formSize ≤ 16 := by
  intro base0 defs' sel; let m := (univVarsAsc Φ).length
  have hlen : (resPolicyDefs Φ P_L P_R v τ ξ σ base0).length = 2 + 4 * m := resPolicyDefs_length Φ P_L P_R v τ ξ σ base0
  let u := GetElem.getElem (univVarsAsc Φ) k hk
  let sL := PForm.var (P_L.setAt k); let sR := PForm.var (P_R.setAt k)
  let vL := PForm.var (P_L.valAt k); let vR := PForm.var (P_R.valAt k)
  have hj0 : defs.length + (2 + 4 * k) < defs'.length := by dsimp only [defs']; rw [List.length_append, hlen]; omega
  have hj1 : defs.length + (2 + 4 * k + 1) < defs'.length := by
    dsimp only [defs']; rw [List.length_append, hlen]; omega
  have hit1 : (resStepQuad Φ P_L P_R v τ ξ σ base0 k u).1 = sel.iteForm sR sL := by
    dsimp only [resStepQuad]; rw [ite_eq_right_of_eq_false _ _ (eq_false hnlt)]
  have hit2 : (resStepQuad Φ P_L P_R v τ ξ σ base0 k u).2.1 = sel.iteForm vR vL := by
    dsimp only [resStepQuad]; rw [ite_eq_right_of_eq_false _ _ (eq_false hnlt)]
  have hm_0 := pefExtValid_getElem_maxVarSucc base defs' hvalid' (defs.length + (2 + 4 * k)) hj0
  have hm_1 := pefExtValid_getElem_maxVarSucc base defs' hvalid' (defs.length + (2 + 4 * k + 1)) hj1
  have hq0 : defs'[defs.length + (2 + 4 * k)]'hj0 = sel.iteForm sR sL := by
    dsimp only [defs']; rw [cs24_getElem_append_add defs _ (by rw [hlen]; omega),
      (resPolicyDefs_getElem_quad Φ P_L P_R v τ ξ σ base0 hk).1, hit1]
  have hq1 : defs'[defs.length + (2 + 4 * k + 1)]'hj1 = sel.iteForm vR vL := by
    dsimp only [defs']; rw [cs24_getElem_append_add defs _ (by rw [hlen]; omega),
      (resPolicyDefs_getElem_quad Φ P_L P_R v τ ξ σ base0 hk).2.1, hit2]
  rw [hq0, maxVarSucc_iteForm, Nat.max_le, Nat.max_le] at hm_0
  rw [hq1, maxVarSucc_iteForm, Nat.max_le, Nat.max_le] at hm_1
  have hbd : ∀ {x y : Nat}, y = defs.length + (2 + 4 * k) ∨ y = defs.length + (2 + 4 * k + 1) →
      x ≤ base + y → x ≤ base + defs'.length := fun hy hxy =>
    Nat.le_trans hxy (by dsimp only [defs']; rw [List.length_append, hlen]; rcases hy with rfl | rfl <;> omega)
  have hs1 : (PForm.var (resEqVar base0 k)).formSize = 1 := rfl
  have hs2 : (PForm.var v).formSize = 1 := rfl; have hs3 : (PForm.var (resDifVar base0 k)).formSize = 1 := rfl
  have hs_sel : sel.formSize ≤ 16 := by
    dsimp only [sel, PForm.iteForm]; rw [formSize_and]; simp only [PForm.formSize]; rw [formSize_neg]; omega
  refine ⟨hbd (Or.inl rfl) hm_0.1, hbd (Or.inl rfl) hm_0.2.1, hbd (Or.inl rfl) hm_0.2.2,
    hbd (Or.inr rfl) hm_1.2.1, hbd (Or.inr rfl) hm_1.2.2, ?_, ?_, hs_sel⟩
  · rw [resPolicy_setAt Φ base0 hk]; dsimp only [defs']; rw [List.length_append, hlen]
    simp only [PForm.maxVarSucc, resSetVar]; omega
  · rw [resPolicy_valAt Φ base0 hk]; dsimp only [defs']; rw [List.length_append, hlen]
    simp only [PForm.maxVarSucc, resValVar]; omega

private theorem cs24_sch120 (H B n : Nat) (h : n ≤ H + B) :
    120 * (schemaMaxTree * n) ≤ 120 * (schemaMaxTree * (H + B)) :=
  cs24_sch_k_le 120 120 n (H + B) (Nat.le_refl _) h

/-- Shared core for `cs24_res_copy_gt_{R,L}` when `¬(u_k < v)`. -/
private theorem cs24_res_copy_gt_core (isR : Bool) {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol)) (H : PForm)
    (hmH : H.maxVarSucc ≤ base + defs.length + (2 + 4 * (univVarsAsc Φ).length))
    (hvalid' : pefExtValid base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)))
    {k : Nat} (hk : k < (univVarsAsc Φ).length)
    (hnlt : ¬ levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) < levelOf Φ.qprefix v) {c_sel : Nat}
    (hsel : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) avail
      (H.imp (cond isR ((PForm.var (resEqVar (base + defs.length) k)).iteForm
        (PForm.var v) (PForm.var (resDifVar (base + defs.length) k)))
        ((PForm.var (resEqVar (base + defs.length) k)).iteForm
          (PForm.var v) (PForm.var (resDifVar (base + defs.length) k))).neg)) c_sel) :
    let base0 := base + defs.length; let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let P_res := resPolicy Φ base0; let tgtP := if isR then P_R else P_L
    QEFDerives Φ base defs' avail (H.imp ((PForm.var (P_res.setAt k)).iff (PForm.var (tgtP.setAt k))))
      (2 * c_sel + 130 * (schemaMaxTree * (H.formSize + 350))) ∧
    QEFDerives Φ base defs' avail (H.imp ((PForm.var (P_res.valAt k)).iff (PForm.var (tgtP.valAt k))))
      (2 * c_sel + 130 * (schemaMaxTree * (H.formSize + 350))) := by
  intro base0 defs' P_res tgtP; have hlen := resPolicyDefs_length Φ P_L P_R v τ ξ σ base0
  have hmH' : H.maxVarSucc ≤ base + defs'.length := by dsimp only [defs']; rw [List.length_append, hlen]; omega
  let u := GetElem.getElem (univVarsAsc Φ) k hk
  let sel := (PForm.var (resEqVar base0 k)).iteForm (PForm.var v) (PForm.var (resDifVar base0 k))
  let sL := PForm.var (P_L.setAt k); let sR := PForm.var (P_R.setAt k)
  let vL := PForm.var (P_L.valAt k); let vR := PForm.var (P_R.valAt k)
  obtain ⟨hm_sel, hm_sR, hm_sL, hm_vR, hm_vL, hm_set, hm_val, hs_sel⟩ := cs24_res_gt_quad_bounds τ ξ σ hvalid' hk hnlt
  have hit1 : (resStepQuad Φ P_L P_R v τ ξ σ base0 k u).1 = sel.iteForm sR sL := by
    dsimp only [resStepQuad]; rw [ite_eq_right_of_eq_false _ _ (eq_false hnlt)]
  have hit2 : (resStepQuad Φ P_L P_R v τ ξ σ base0 k u).2.1 = sel.iteForm vR vL := by
    dsimp only [resStepQuad]; rw [ite_eq_right_of_eq_false _ _ (eq_false hnlt)]
  have hq := qef_resQuad_iff (avail := avail) τ ξ σ H hmH hvalid' hk
  have h_set := cs24_qef_ite_of_cond_iff isR ((resPolicy_setAt Φ base0 hk) ▸ (hit1 ▸ hq.1)) hsel
    hmH' hm_set hm_sel hm_sR hm_sL
  have h_val := cs24_qef_ite_of_cond_iff isR ((resPolicy_valAt Φ base0 hk) ▸ (hit2 ▸ hq.2.1)) hsel
    hmH' hm_val hm_sel hm_vR hm_vL
  have hs_r1 : (PForm.var (P_res.setAt k)).formSize = 1 := rfl; have hs1 : sR.formSize = 1 := rfl
  have hs_r2 : (PForm.var (P_res.valAt k)).formSize = 1 := rfl; have hs2 : sL.formSize = 1 := rfl
  have hs3 : vR.formSize = 1 := rfl; have hs4 : vL.formSize = 1 := rfl
  have hg1 : (PForm.var (tgtP.setAt k)) = cond isR sR sL := by cases isR <;> rfl
  have hg2 : (PForm.var (tgtP.valAt k)) = cond isR vR vL := by cases isR <;> rfl
  rw [hg1, hg2]
  have k3 := cs24_sch_k_le 3 3 (H.formSize + 300) (H.formSize + 350) (Nat.le_refl _) (by omega)
  have ka := cs24_sch120 H.formSize 350 (H.formSize + 2 * (PForm.var (P_res.setAt k)).formSize +
    4 * sel.formSize + 2 * sR.formSize + 2 * sL.formSize + 40)
    (by dsimp only [base0, sel] at hs_sel ⊢; rw [hs_r1, hs1, hs2]; omega)
  have kb := cs24_sch120 H.formSize 350 (H.formSize + 2 * (PForm.var (P_res.valAt k)).formSize +
    4 * sel.formSize + 2 * vR.formSize + 2 * vL.formSize + 40)
    (by dsimp only [base0, sel] at hs_sel ⊢; rw [hs_r2, hs3, hs4]; omega)
  dsimp only [P_res, sel, base0, sR, sL, vR, vL] at ka kb
  exact ⟨h_set.mono (fun _ hx => hx) (by omega), h_val.mono (fun _ hx => hx) (by omega)⟩

/-- Shared `maxVarSucc` and `formSize` bounds for `resStepQuad` wire formulas when `u_k < v`. -/
private theorem cs24_res_lt_quad_bounds {Φ : PCNF} {base : Nat} {defs : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
    (hpL : PolicyValid Φ base defs P_L) (hpR : PolicyValid Φ base defs P_R)
    (hvalid' : pefExtValid base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)))
    {k : Nat} (hk : k < (univVarsAsc Φ).length)
    (hlt : levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) < levelOf Φ.qprefix v) :
    let base0 := base + defs.length; let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let u := GetElem.getElem (univVarsAsc Φ) k hk; let P_res := resPolicy Φ base0
    let eq := PForm.var (resEqVar base0 k); let dif := PForm.var (resDifVar base0 k)
    let okL := annoBoolPForm (PForm.var (P_L.setAt k)) (PForm.var (P_L.valAt k))
      ((irmLookup (irmBoolAnnot τ) u).or (irmLookup ξ u))
    let okR := annoBoolPForm (PForm.var (P_R.setAt k)) (PForm.var (P_R.valAt k))
      ((irmLookup (irmBoolAnnot τ) u).or (irmLookup σ u))
    let instL := instValPForm (PForm.var (P_L.setAt k)) (PForm.var (P_L.valAt k)) (irmLookup σ u)
    let instR := instValPForm (PForm.var (P_R.setAt k)) (PForm.var (P_R.valAt k)) (irmLookup ξ u)
    (eq.maxVarSucc ≤ base + defs'.length ∧ dif.maxVarSucc ≤ base + defs'.length ∧
     okL.maxVarSucc ≤ base + defs'.length ∧ okR.maxVarSucc ≤ base + defs'.length ∧
     (PForm.var (P_L.setAt k)).maxVarSucc ≤ base + defs'.length ∧
     (PForm.var (P_L.valAt k)).maxVarSucc ≤ base + defs'.length ∧
     (PForm.var (P_R.setAt k)).maxVarSucc ≤ base + defs'.length ∧
     (PForm.var (P_R.valAt k)).maxVarSucc ≤ base + defs'.length ∧
     instL.1.maxVarSucc ≤ base + defs'.length ∧ instL.2.maxVarSucc ≤ base + defs'.length ∧
     instR.1.maxVarSucc ≤ base + defs'.length ∧ instR.2.maxVarSucc ≤ base + defs'.length ∧
     (PForm.var (P_res.setAt k)).maxVarSucc ≤ base + defs'.length ∧
     (PForm.var (P_res.valAt k)).maxVarSucc ≤ base + defs'.length) ∧
    (okL.formSize ≤ 9 ∧ okR.formSize ≤ 9 ∧ instL.1.formSize ≤ 3 ∧ instL.2.formSize ≤ 16 ∧
     instR.1.formSize ≤ 3 ∧ instR.2.formSize ≤ 16) := by
  intro base0 defs' u P_res eq dif okL okR instL instR
  let m := (univVarsAsc Φ).length; have hlen := resPolicyDefs_length Φ P_L P_R v τ ξ σ base0
  obtain ⟨hm_okL, hm_okR, _, _⟩ := cs24_res_ok_bounds τ ξ σ hvalid' hk hlt
  have hsL_lt : P_L.setAt k < base + defs'.length :=
    Nat.lt_of_lt_of_le (hpL.setVars_lt k hk) (by dsimp only [defs']; rw [List.length_append]; omega)
  have hvL_lt : P_L.valAt k < base + defs'.length :=
    Nat.lt_of_lt_of_le (hpL.valVars_lt k hk) (by dsimp only [defs']; rw [List.length_append]; omega)
  have hsR_lt : P_R.setAt k < base + defs'.length :=
    Nat.lt_of_lt_of_le (hpR.setVars_lt k hk) (by dsimp only [defs']; rw [List.length_append]; omega)
  have hvR_lt : P_R.valAt k < base + defs'.length :=
    Nat.lt_of_lt_of_le (hpR.valVars_lt k hk) (by dsimp only [defs']; rw [List.length_append]; omega)
  have hiL := cs24_instVal_bounds (P_L.setAt k) (P_L.valAt k) (irmLookup σ u) hsL_lt hvL_lt
  have hiR := cs24_instVal_bounds (P_R.setAt k) (P_R.valAt k) (irmLookup ξ u) hsR_lt hvR_lt
  have hs_okL : okL.formSize ≤ 9 := by
    dsimp only [okL]; rw [annoBoolPForm_vars]; exact formSize_annoVarPForm_le_nine _ _ _
  have hs_okR : okR.formSize ≤ 9 := by
    dsimp only [okR]; rw [annoBoolPForm_vars]; exact formSize_annoVarPForm_le_nine _ _ _
  refine ⟨⟨?_, ?_, hm_okL, hm_okR, hsL_lt, hvL_lt, hsR_lt, hvR_lt,
    hiL.1, hiL.2.1, hiR.1, hiR.2.1, ?_, ?_⟩, hs_okL, hs_okR, hiL.2.2.1, hiL.2.2.2, hiR.2.2.1, hiR.2.2.2⟩
  · dsimp only [defs']; rw [List.length_append, hlen]; simp only [PForm.maxVarSucc, eq]
    have := cs24_resEqVar_lt (base0 := base0) (m := m) (k := k) (Nat.le_of_lt hk); dsimp only [base0] at this ⊢; omega
  · dsimp only [defs']; rw [List.length_append, hlen]; simp only [PForm.maxVarSucc, dif]
    have := cs24_resDifVar_lt (base0 := base0) (m := m) (k := k) (Nat.le_of_lt hk); dsimp only [base0] at this ⊢; omega
  · rw [resPolicy_setAt Φ base0 hk]; dsimp only [defs']; rw [List.length_append, hlen]
    simp only [PForm.maxVarSucc, resSetVar]; omega
  · rw [resPolicy_valAt Φ base0 hk]; dsimp only [defs']; rw [List.length_append, hlen]
    simp only [PForm.maxVarSucc, resValVar]; omega

/-- Shared core for first-level peel on `u_k < v` (`H → eq_k` or `H → ¬eq_k`). -/
private theorem cs24_res_peel_eq_core (isTrue : Bool) {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
    (H : PForm) (hmH : H.maxVarSucc ≤ base + defs.length + (2 + 4 * (univVarsAsc Φ).length))
    (hpL : PolicyValid Φ base defs P_L) (hpR : PolicyValid Φ base defs P_R)
    (hvalid' : pefExtValid base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)))
    {k : Nat} (hk : k < (univVarsAsc Φ).length)
    (hlt : levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) < levelOf Φ.qprefix v) {c_eq : Nat}
    (heq : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) avail
      (H.imp (cond isTrue (PForm.var (resEqVar (base + defs.length) k))
        (PForm.var (resEqVar (base + defs.length) k)).neg)) c_eq) :
    let base0 := base + defs.length; let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let u := GetElem.getElem (univVarsAsc Φ) k hk; let P_res := resPolicy Φ base0
    let dif := PForm.var (resDifVar base0 k)
    let sL := PForm.var (P_L.setAt k); let sR := PForm.var (P_R.setAt k)
    let vL := PForm.var (P_L.valAt k); let vR := PForm.var (P_R.valAt k)
    let okL := annoBoolPForm sL vL ((irmLookup (irmBoolAnnot τ) u).or (irmLookup ξ u))
    let okR := annoBoolPForm sR vR ((irmLookup (irmBoolAnnot τ) u).or (irmLookup σ u))
    let instL := instValPForm sL vL (irmLookup σ u); let instR := instValPForm sR vR (irmLookup ξ u)
    QEFDerives Φ base defs' avail
      (H.imp ((PForm.var (P_res.setAt k)).iff (cond isTrue (okL.iteForm (okR.iteForm (sL.or sR) sR) sL)
        (dif.iteForm instR.1 instL.1)))) (2 * c_eq + 130 * (schemaMaxTree * (H.formSize + 600))) ∧
    QEFDerives Φ base defs' avail
      (H.imp ((PForm.var (P_res.valAt k)).iff (cond isTrue (okL.iteForm (okR.iteForm (sL.iteForm vL vR) vR) vL)
        (dif.iteForm instR.2 instL.2)))) (2 * c_eq + 130 * (schemaMaxTree * (H.formSize + 600))) := by
  intro base0 defs' u P_res dif sL sR vL vR okL okR instL instR
  have hlen := resPolicyDefs_length Φ P_L P_R v τ ξ σ base0
  have hmH' : H.maxVarSucc ≤ base + defs'.length := by dsimp only [defs']; rw [List.length_append, hlen]; omega
  obtain ⟨⟨hm_eq, hm_dif, hm_okL, hm_okR, hm_sL, hm_vL, hm_sR, hm_vR, hm_iL1, hm_iL2, hm_iR1, hm_iR2,
    hm_set, hm_val⟩, hs_okL, hs_okR, hs_iL1, hs_iL2, hs_iR1, hs_iR2⟩ :=
    cs24_res_lt_quad_bounds τ ξ σ hpL hpR hvalid' hk hlt
  let eq := PForm.var (resEqVar base0 k)
  let t1 := okL.iteForm (okR.iteForm (sL.or sR) sR) sL; let e1 := dif.iteForm instR.1 instL.1
  let t2 := okL.iteForm (okR.iteForm (sL.iteForm vL vR) vR) vL; let e2 := dif.iteForm instR.2 instL.2
  have hm_t1 : t1.maxVarSucc ≤ base + defs'.length :=
    cs24_hm_ite hm_okL (cs24_hm_ite hm_okR (cs24_hm_or hm_sL hm_sR) hm_sR) hm_sL
  have hm_e1 : e1.maxVarSucc ≤ base + defs'.length := cs24_hm_ite hm_dif hm_iR1 hm_iL1
  have hm_t2 : t2.maxVarSucc ≤ base + defs'.length :=
    cs24_hm_ite hm_okL (cs24_hm_ite hm_okR (cs24_hm_ite hm_sL hm_vL hm_vR) hm_vR) hm_vL
  have hm_e2 : e2.maxVarSucc ≤ base + defs'.length := cs24_hm_ite hm_dif hm_iR2 hm_iL2
  have hit1 : (resStepQuad Φ P_L P_R v τ ξ σ base0 k u).1 = eq.iteForm t1 e1 := by
    dsimp only [resStepQuad]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
  have hit2 : (resStepQuad Φ P_L P_R v τ ξ σ base0 k u).2.1 = eq.iteForm t2 e2 := by
    dsimp only [resStepQuad]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
  have hq := qef_resQuad_iff (avail := avail) τ ξ σ H hmH hvalid' hk
  have h1 := cs24_qef_ite_of_cond_iff isTrue ((resPolicy_setAt Φ base0 hk) ▸ (hit1 ▸ hq.1)) heq
    hmH' hm_set hm_eq hm_t1 hm_e1
  have h2 := cs24_qef_ite_of_cond_iff isTrue ((resPolicy_valAt Φ base0 hk) ▸ (hit2 ▸ hq.2.1)) heq
    hmH' hm_val hm_eq hm_t2 hm_e2
  have hs_r1 : (PForm.var (P_res.setAt k)).formSize = 1 := rfl; have hs_sL : sL.formSize = 1 := rfl
  have hs_r2 : (PForm.var (P_res.valAt k)).formSize = 1 := rfl; have hs_sR : sR.formSize = 1 := rfl
  have hs_eq : eq.formSize = 1 := rfl; have hs_dif : dif.formSize = 1 := rfl; have hs_vL : vL.formSize = 1 := rfl
  have hs_vR : vR.formSize = 1 := rfl
  have hs_okL' : okL.formSize ≤ 9 := hs_okL; have hs_okR' : okR.formSize ≤ 9 := hs_okR
  have hs_iL1' : instL.1.formSize ≤ 3 := hs_iL1; have hs_iL2' : instL.2.formSize ≤ 16 := hs_iL2
  have hs_iR1' : instR.1.formSize ≤ 3 := hs_iR1; have hs_iR2' : instR.2.formSize ≤ 16 := hs_iR2
  have hs_t1 : t1.formSize ≤ 100 := by
    dsimp only [t1, PForm.iteForm]; simp only [formSize_and, formSize_neg, PForm.formSize, formSize_or]
    rw [hs_sL, hs_sR]; omega
  have hs_e1 : e1.formSize ≤ 30 := by
    dsimp only [e1, PForm.iteForm]; simp only [formSize_and, formSize_neg, PForm.formSize]; rw [hs_dif]; omega
  have hs_t2 : t2.formSize ≤ 120 := by
    dsimp only [t2, PForm.iteForm]; simp only [formSize_and, formSize_neg, PForm.formSize]
    rw [hs_sL, hs_vL, hs_vR]; omega
  have hs_e2 : e2.formSize ≤ 60 := by
    dsimp only [e2, PForm.iteForm]; simp only [formSize_and, formSize_neg, PForm.formSize]; rw [hs_dif]; omega
  have k3 := cs24_sch_k_le 3 3 (H.formSize + 300) (H.formSize + 600) (Nat.le_refl _) (by omega)
  have k120a := cs24_sch120 H.formSize 600 (H.formSize + 2 * (PForm.var (P_res.setAt k)).formSize +
    4 * eq.formSize + 2 * t1.formSize + 2 * e1.formSize + 40) (by rw [hs_r1, hs_eq]; omega)
  have k120b := cs24_sch120 H.formSize 600 (H.formSize + 2 * (PForm.var (P_res.valAt k)).formSize +
    4 * eq.formSize + 2 * t2.formSize + 2 * e2.formSize + 40) (by rw [hs_r2, hs_eq]; omega)
  dsimp only [P_res, eq, base0] at k120a k120b
  exact ⟨h1.mono (fun _ hx => hx) (by omega), h2.mono (fun _ hx => hx) (by omega)⟩

private theorem cs24_res_okL_core (isOkR : Bool) {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
    (H : PForm) (hmH : H.maxVarSucc ≤ base + defs.length + (2 + 4 * (univVarsAsc Φ).length))
    (hpL : PolicyValid Φ base defs P_L) (hpR : PolicyValid Φ base defs P_R)
    (hvalid' : pefExtValid base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)))
    {k : Nat} (hk : k < (univVarsAsc Φ).length)
    (hlt : levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) < levelOf Φ.qprefix v) {c_eq cL cR : Nat}
    (heq0 : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) avail
      (H.imp (PForm.var (resEqVar (base + defs.length) k))) c_eq)
    (hokL : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) avail
      (H.imp (annoBoolPForm (PForm.var (P_L.setAt k)) (PForm.var (P_L.valAt k))
        ((irmLookup (irmBoolAnnot τ) (GetElem.getElem (univVarsAsc Φ) k hk)).or
          (irmLookup ξ (GetElem.getElem (univVarsAsc Φ) k hk))))) cL)
    (hR : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) avail (H.imp (cond isOkR
        (annoBoolPForm (PForm.var (P_R.setAt k)) (PForm.var (P_R.valAt k))
          ((irmLookup (irmBoolAnnot τ) (GetElem.getElem (univVarsAsc Φ) k hk)).or
            (irmLookup σ (GetElem.getElem (univVarsAsc Φ) k hk))))
        (annoBoolPForm (PForm.var (P_R.setAt k)) (PForm.var (P_R.valAt k))
          ((irmLookup (irmBoolAnnot τ) (GetElem.getElem (univVarsAsc Φ) k hk)).or
            (irmLookup σ (GetElem.getElem (univVarsAsc Φ) k hk)))).neg)) cR) :
    let base0 := base + defs.length; let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let P_res := resPolicy Φ base0
    let sL := PForm.var (P_L.setAt k); let sR := PForm.var (P_R.setAt k)
    let vL := PForm.var (P_L.valAt k); let vR := PForm.var (P_R.valAt k)
    QEFDerives Φ base defs' avail (H.imp ((PForm.var (P_res.setAt k)).iff (cond isOkR (sL.or sR) sR)))
      (8 * c_eq + 4 * cL + 2 * cR + 900 * (schemaMaxTree * (H.formSize + 600))) ∧
    QEFDerives Φ base defs' avail (H.imp ((PForm.var (P_res.valAt k)).iff (cond isOkR (sL.iteForm vL vR) vR)))
      (8 * c_eq + 4 * cL + 2 * cR + 900 * (schemaMaxTree * (H.formSize + 600))) := by
  intro base0 defs' P_res sL sR vL vR; have hlen := resPolicyDefs_length Φ P_L P_R v τ ξ σ base0
  have hmH' : H.maxVarSucc ≤ base + defs'.length := by dsimp only [defs']; rw [List.length_append, hlen]; omega
  obtain ⟨⟨_, _, hm_okL, hm_okR, hm_sL, hm_vL, hm_sR, hm_vR, _, _, _, _, hm_set, hm_val⟩,
    hs_okL, hs_okR, _, _, _, _⟩ := cs24_res_lt_quad_bounds τ ξ σ hpL hpR hvalid' hk hlt
  obtain ⟨hp1, hp2⟩ := cs24_res_peel_eq_core true τ ξ σ H hmH hpL hpR hvalid' hk hlt heq0
  let u := GetElem.getElem (univVarsAsc Φ) k hk
  let okL := annoBoolPForm sL vL ((irmLookup (irmBoolAnnot τ) u).or (irmLookup ξ u))
  let okR := annoBoolPForm sR vR ((irmLookup (irmBoolAnnot τ) u).or (irmLookup σ u))
  have hm_or : (sL.or sR).maxVarSucc ≤ base + defs'.length := cs24_hm_or hm_sL hm_sR
  have hm_vit : (sL.iteForm vL vR).maxVarSucc ≤ base + defs'.length := cs24_hm_ite hm_sL hm_vL hm_vR
  have hm_r1 : (okR.iteForm (sL.or sR) sR).maxVarSucc ≤ base + defs'.length := cs24_hm_ite hm_okR hm_or hm_sR
  have hm_r2 : (okR.iteForm (sL.iteForm vL vR) vR).maxVarSucc ≤ base + defs'.length := cs24_hm_ite hm_okR hm_vit hm_vR
  have h1a := cs24_qef_ite_of_cond_iff true hp1 hokL hmH' hm_set hm_okL hm_r1 hm_sL
  have h2a := cs24_qef_ite_of_cond_iff true hp2 hokL hmH' hm_val hm_okL hm_r2 hm_vL
  have h1 := cs24_qef_ite_of_cond_iff isOkR h1a hR hmH' hm_set hm_okR hm_or hm_sR
  have h2 := cs24_qef_ite_of_cond_iff isOkR h2a hR hmH' hm_val hm_okR hm_vit hm_vR
  have hs_r1 : (PForm.var (P_res.setAt k)).formSize = 1 := rfl
  have hs_r2 : (PForm.var (P_res.valAt k)).formSize = 1 := rfl
  have hs_sL : sL.formSize = 1 := rfl; have hs_sR : sR.formSize = 1 := rfl
  have hs_vL : vL.formSize = 1 := rfl; have hs_vR : vR.formSize = 1 := rfl
  have hs_or : (sL.or sR).formSize = 5 := by rw [formSize_or, hs_sL, hs_sR]
  have hs_vit : (sL.iteForm vL vR).formSize ≤ 16 := by
    dsimp only [PForm.iteForm]; rw [formSize_and]; simp only [PForm.formSize, formSize_neg, hs_sL, hs_vL, hs_vR]; omega
  have hs_okR' : okR.formSize ≤ 9 := hs_okR; have hs_okL' : okL.formSize ≤ 9 := hs_okL
  have hs_it1 : (okR.iteForm (sL.or sR) sR).formSize ≤ 45 := by
    dsimp only [PForm.iteForm]; simp only [formSize_and, formSize_neg, PForm.formSize]; rw [hs_or, hs_sR]; omega
  have hs_it2 : (okR.iteForm (sL.iteForm vL vR) vR).formSize ≤ 60 := by
    dsimp only [PForm.iteForm]; simp only [formSize_and, formSize_neg, PForm.formSize]; rw [hs_vR]; omega
  let M := H.formSize + 600; let S := schemaMaxTree * M; have hS : S = schemaMaxTree * M := rfl
  have ka := cs24_sch_k_le 130 130 (H.formSize + 600) M (Nat.le_refl _) (by dsimp only [M]; omega)
  have kb := cs24_sch_k_le 120 120 (H.formSize + 2 * (PForm.var (P_res.setAt k)).formSize +
    4 * okL.formSize + 2 * (okR.iteForm (sL.or sR) sR).formSize + 2 * sL.formSize + 40) M (Nat.le_refl _)
    (by dsimp only [M]; rw [hs_r1, hs_sL]; omega)
  have kc := cs24_sch_k_le 120 120 (H.formSize + 2 * (PForm.var (P_res.valAt k)).formSize +
    4 * okL.formSize + 2 * (okR.iteForm (sL.iteForm vL vR) vR).formSize + 2 * vL.formSize + 40) M (Nat.le_refl _)
    (by dsimp only [M]; rw [hs_r2, hs_vL]; omega)
  have kd := cs24_sch_k_le 120 120 (H.formSize + 2 * (PForm.var (P_res.setAt k)).formSize +
    4 * okR.formSize + 2 * (sL.or sR).formSize + 2 * sR.formSize + 40) M (Nat.le_refl _)
    (by dsimp only [M]; rw [hs_r1, hs_or, hs_sR]; omega)
  have ke := cs24_sch_k_le 120 120 (H.formSize + 2 * (PForm.var (P_res.valAt k)).formSize +
    4 * okR.formSize + 2 * (sL.iteForm vL vR).formSize + 2 * vR.formSize + 40) M (Nat.le_refl _)
    (by dsimp only [M]; rw [hs_r2, hs_vR]; omega)
  dsimp only [base0, P_res, okL, okR, u, sL, sR, vL, vR] at kb kc kd ke; rw [← hS] at ka kb kc kd ke
  have hgoal : schemaMaxTree * (H.formSize + 600) = S := rfl
  exact ⟨h1.mono (fun _ hx => hx) (by rw [hgoal]; omega), h2.mono (fun _ hx => hx) (by rw [hgoal]; omega)⟩

/-- When `u_k < v`, `eq_k`, and `¬okL`, `P_res` copies `(P_L.setAt k, P_L.valAt k)`. -/
private theorem cs24_res_copy_eq_not_okL {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
    (H : PForm) (hmH : H.maxVarSucc ≤ base + defs.length + (2 + 4 * (univVarsAsc Φ).length))
    (hpL : PolicyValid Φ base defs P_L) (hpR : PolicyValid Φ base defs P_R)
    (hvalid' : pefExtValid base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)))
    {k : Nat} (hk : k < (univVarsAsc Φ).length)
    (hlt : levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) < levelOf Φ.qprefix v) {c_eq cL : Nat}
    (heq0 : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) avail
      (H.imp (PForm.var (resEqVar (base + defs.length) k))) c_eq)
    (hnokL : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) avail
      (H.imp (annoBoolPForm (PForm.var (P_L.setAt k)) (PForm.var (P_L.valAt k))
        ((irmLookup (irmBoolAnnot τ) (GetElem.getElem (univVarsAsc Φ) k hk)).or
          (irmLookup ξ (GetElem.getElem (univVarsAsc Φ) k hk)))).neg) cL) :
    let base0 := base + defs.length; let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let P_res := resPolicy Φ base0
    QEFDerives Φ base defs' avail (H.imp ((PForm.var (P_res.setAt k)).iff (PForm.var (P_L.setAt k))))
      (4 * c_eq + 2 * cL + 400 * (schemaMaxTree * (H.formSize + 600))) ∧
    QEFDerives Φ base defs' avail (H.imp ((PForm.var (P_res.valAt k)).iff (PForm.var (P_L.valAt k))))
      (4 * c_eq + 2 * cL + 400 * (schemaMaxTree * (H.formSize + 600))) := by
  intro base0 defs' P_res; have hlen := resPolicyDefs_length Φ P_L P_R v τ ξ σ base0
  have hmH' : H.maxVarSucc ≤ base + defs'.length := by dsimp only [defs']; rw [List.length_append, hlen]; omega
  obtain ⟨⟨_, _, hm_okL, hm_okR, hm_sL, hm_vL, hm_sR, hm_vR, _, _, _, _, hm_set, hm_val⟩,
    hs_okL, hs_okR, _, _, _, _⟩ := cs24_res_lt_quad_bounds τ ξ σ hpL hpR hvalid' hk hlt
  obtain ⟨hp1, hp2⟩ := cs24_res_peel_eq_core true τ ξ σ H hmH hpL hpR hvalid' hk hlt heq0
  let u := GetElem.getElem (univVarsAsc Φ) k hk
  let sL := PForm.var (P_L.setAt k); let sR := PForm.var (P_R.setAt k)
  let vL := PForm.var (P_L.valAt k); let vR := PForm.var (P_R.valAt k)
  let okL := annoBoolPForm sL vL ((irmLookup (irmBoolAnnot τ) u).or (irmLookup ξ u))
  let okR := annoBoolPForm sR vR ((irmLookup (irmBoolAnnot τ) u).or (irmLookup σ u))
  have hm_r1 := cs24_hm_ite hm_okR (cs24_hm_or hm_sL hm_sR) hm_sR
  have hm_r2 := cs24_hm_ite hm_okR (cs24_hm_ite hm_sL hm_vL hm_vR) hm_vR
  have h1 := cs24_qef_ite_of_cond_iff false hp1 hnokL hmH' hm_set hm_okL hm_r1 hm_sL
  have h2 := cs24_qef_ite_of_cond_iff false hp2 hnokL hmH' hm_val hm_okL hm_r2 hm_vL
  have hs_r1 : (PForm.var (P_res.setAt k)).formSize = 1 := rfl
  have hs_r2 : (PForm.var (P_res.valAt k)).formSize = 1 := rfl
  have hs_sL : sL.formSize = 1 := rfl; have hs_sR : sR.formSize = 1 := rfl
  have hs_vL : vL.formSize = 1 := rfl; have hs_vR : vR.formSize = 1 := rfl
  have hs_okR' : okR.formSize ≤ 9 := hs_okR; have hs_okL' : okL.formSize ≤ 9 := hs_okL
  have hs_it1 : (okR.iteForm (sL.or sR) sR).formSize ≤ 45 := by
    dsimp only [PForm.iteForm]; simp only [formSize_and, formSize_neg, PForm.formSize, formSize_or]
    rw [hs_sL, hs_sR]; omega
  have hs_it2 : (okR.iteForm (sL.iteForm vL vR) vR).formSize ≤ 60 := by
    dsimp only [PForm.iteForm]; simp only [formSize_and, formSize_neg, PForm.formSize]; rw [hs_sL, hs_vL, hs_vR]; omega
  let M := H.formSize + 600; let S := schemaMaxTree * M; have hS : S = schemaMaxTree * M := rfl
  have ka := cs24_sch_k_le 130 130 (H.formSize + 600) M (Nat.le_refl _) (by dsimp only [M]; omega)
  have kb := cs24_sch120 H.formSize 600 (H.formSize + 2 * (PForm.var (P_res.setAt k)).formSize +
    4 * okL.formSize + 2 * (okR.iteForm (sL.or sR) sR).formSize + 2 * sL.formSize + 40) (by rw [hs_r1, hs_sL]; omega)
  have kc := cs24_sch120 H.formSize 600 (H.formSize + 2 * (PForm.var (P_res.valAt k)).formSize +
    4 * okL.formSize + 2 * (okR.iteForm (sL.iteForm vL vR) vR).formSize + 2 * vL.formSize + 40)
    (by rw [hs_r2, hs_vL]; omega)
  dsimp only [base0, P_res, okL, okR, u, sL, sR, vL, vR] at kb kc; rw [← hS] at ka kb kc
  have hgoal : schemaMaxTree * (H.formSize + 600) = S := rfl
  exact ⟨h1.mono (fun _ hx => hx) (by rw [hgoal]; omega), h2.mono (fun _ hx => hx) (by rw [hgoal]; omega)⟩

/-- Shared core for `cs24_res_inst_{R,L}` when `u_k < v` and `¬eq_k`. -/
private theorem cs24_res_inst_core (isR : Bool) {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
    (H : PForm) (hmH : H.maxVarSucc ≤ base + defs.length + (2 + 4 * (univVarsAsc Φ).length))
    (hpL : PolicyValid Φ base defs P_L) (hpR : PolicyValid Φ base defs P_R)
    (hvalid' : pefExtValid base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)))
    {k : Nat} (hk : k < (univVarsAsc Φ).length)
    (hlt : levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) < levelOf Φ.qprefix v) {c_eq c_dif : Nat}
    (hne0 : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) avail
      (H.imp (PForm.var (resEqVar (base + defs.length) k)).neg) c_eq)
    (hdif : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) avail
      (H.imp (cond isR (PForm.var (resDifVar (base + defs.length) k))
        (PForm.var (resDifVar (base + defs.length) k)).neg)) c_dif) :
    let base0 := base + defs.length; let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let u := GetElem.getElem (univVarsAsc Φ) k hk; let P_res := resPolicy Φ base0
    let tgtP := if isR then P_R else P_L; let tgtA := if isR then ξ else σ
    let instT := instValPForm (PForm.var (tgtP.setAt k)) (PForm.var (tgtP.valAt k)) (irmLookup tgtA u)
    QEFDerives Φ base defs' avail (H.imp ((PForm.var (P_res.setAt k)).iff instT.1))
      (4 * c_eq + 2 * c_dif + 400 * (schemaMaxTree * (H.formSize + 600))) ∧
    QEFDerives Φ base defs' avail (H.imp ((PForm.var (P_res.valAt k)).iff instT.2))
      (4 * c_eq + 2 * c_dif + 400 * (schemaMaxTree * (H.formSize + 600))) := by
  intro base0 defs' u P_res tgtP tgtA instT; have hlen := resPolicyDefs_length Φ P_L P_R v τ ξ σ base0
  have hmH' : H.maxVarSucc ≤ base + defs'.length := by dsimp only [defs']; rw [List.length_append, hlen]; omega
  obtain ⟨⟨_, hm_dif, _, _, _, _, _, _, hm_iL1, hm_iL2, hm_iR1, hm_iR2, hm_set, hm_val⟩,
    _, _, hs_iL1, hs_iL2, hs_iR1, hs_iR2⟩ := cs24_res_lt_quad_bounds τ ξ σ hpL hpR hvalid' hk hlt
  obtain ⟨hp1, hp2⟩ := cs24_res_peel_eq_core false τ ξ σ H hmH hpL hpR hvalid' hk hlt hne0
  let dif := PForm.var (resDifVar base0 k)
  let instL := instValPForm (PForm.var (P_L.setAt k)) (PForm.var (P_L.valAt k)) (irmLookup σ u)
  let instR := instValPForm (PForm.var (P_R.setAt k)) (PForm.var (P_R.valAt k)) (irmLookup ξ u)
  have h1 := cs24_qef_ite_of_cond_iff isR hp1 hdif hmH' hm_set hm_dif hm_iR1 hm_iL1
  have h2 := cs24_qef_ite_of_cond_iff isR hp2 hdif hmH' hm_val hm_dif hm_iR2 hm_iL2
  have hs_r1 : (PForm.var (P_res.setAt k)).formSize = 1 := rfl
  have hs_r2 : (PForm.var (P_res.valAt k)).formSize = 1 := rfl; have hs_dif : dif.formSize = 1 := rfl
  have hg1 : instT.1 = cond isR instR.1 instL.1 := by cases isR <;> rfl
  have hg2 : instT.2 = cond isR instR.2 instL.2 := by cases isR <;> rfl
  rw [hg1, hg2]; have hs_iL1' : instL.1.formSize ≤ 3 := hs_iL1; have hs_iL2' : instL.2.formSize ≤ 16 := hs_iL2
  have hs_iR1' : instR.1.formSize ≤ 3 := hs_iR1; have hs_iR2' : instR.2.formSize ≤ 16 := hs_iR2
  have kb := cs24_sch120 H.formSize 600 (H.formSize + 2 * (PForm.var (P_res.setAt k)).formSize +
    4 * dif.formSize + 2 * instR.1.formSize + 2 * instL.1.formSize + 40) (by rw [hs_r1, hs_dif]; omega)
  have kc := cs24_sch120 H.formSize 600 (H.formSize + 2 * (PForm.var (P_res.valAt k)).formSize +
    4 * dif.formSize + 2 * instR.2.formSize + 2 * instL.2.formSize + 40) (by rw [hs_r2, hs_dif]; omega)
  dsimp only [base0, P_res, dif, instR, instL, u] at kb kc
  exact ⟨h1.mono (fun _ hx => hx) (by omega), h2.mono (fun _ hx => hx) (by omega)⟩

/-! ## Section 2: Guard / Annotation Transports & `IRMStep.resolve` Simulation -/

/-- Shared `M`-parameterized `QEFDerives` wrappers (`c + k * (schemaMaxTree * M)`). -/
private theorem cs24_maxVar_annoBool {base : Nat} {s v : PForm} (a : Option LDPol)
    (hms : s.maxVarSucc ≤ base) (hmv : v.maxVarSucc ≤ base) : (annoBoolPForm s v a).maxVarSucc ≤ base := by
  cases a with
  | none => rw [annoBoolPForm, maxVarSucc_neg]; exact hms
  | some p => cases p <;> simp only [annoBoolPForm, maxVarSucc_and, maxVarSucc_neg, Nat.max_le] <;>
      first | exact hms | exact ⟨hms, hmv⟩

private theorem cs24_formSize_annoBool (s v : PForm) (a : Option LDPol) :
    (annoBoolPForm s v a).formSize ≤ s.formSize + v.formSize + 10 := by
  cases a with
  | none => simp only [annoBoolPForm, formSize_neg]; omega
  | some p => cases p <;> simp only [annoBoolPForm, formSize_and, formSize_neg] <;> omega

private theorem cs24_formSize_ite (c t e : PForm) :
    (c.iteForm t e).formSize ≤ 2 * c.formSize + t.formSize + e.formSize + 15 := by
  dsimp only [PForm.iteForm]; simp only [formSize_and, formSize_neg, PForm.formSize]; omega

/-- Equivalence symmetry under context `H`. -/
private theorem cs24_qef_iff_symm_under {Φ : PCNF} {base : Nat} {defs avail : List PForm} {H A B : PForm} {c M : Nat}
    (h : QEFDerives Φ base defs avail (H.imp (A.iff B)) c) (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length) (hmB : B.maxVarSucc ≤ base + defs.length)
    (hM : H.formSize + 2 * A.formSize + 2 * B.formSize + 15 ≤ M) :
    QEFDerives Φ base defs avail (H.imp (B.iff A)) (2 * c + 15 * (schemaMaxTree * M)) :=
  (qef_iff_i_m (M := M) (qef_iff_mpr_m (M := M) h hmH hmA hmB (by omega))
    (qef_iff_mp_m (M := M) h hmH hmA hmB (by omega)) hmH hmB hmA
    (by simp only [PForm.formSize]; omega)).mono (fun _ hx => hx) (by omega)

/-- Equivalence transitivity under context `H`. -/
private theorem cs24_qef_iff_trans_under {Φ : PCNF} {base : Nat} {defs avail : List PForm} {H A B C : PForm}
    {c1 c2 M : Nat} (h1 : QEFDerives Φ base defs avail (H.imp (A.iff B)) c1)
    (h2 : QEFDerives Φ base defs avail (H.imp (B.iff C)) c2) (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length) (hmB : B.maxVarSucc ≤ base + defs.length)
    (hmC : C.maxVarSucc ≤ base + defs.length)
    (hM : H.formSize + 2 * A.formSize + 2 * B.formSize + 2 * C.formSize + 25 ≤ M) :
    QEFDerives Φ base defs avail (H.imp (A.iff C)) (2 * c1 + 2 * c2 + 120 * (schemaMaxTree * M)) :=
  (qef_iff_i_m (M := M) (qef_imp_trans_m (M := M) (qef_iff_mp_m (M := M) h1 hmH hmA hmB (by omega))
    (qef_iff_mp_m (M := M) h2 hmH hmB hmC (by omega)) hmH hmA hmB hmC (by omega))
    (qef_imp_trans_m (M := M) (qef_iff_mpr_m (M := M) h2 hmH hmB hmC (by omega))
      (qef_iff_mpr_m (M := M) h1 hmH hmA hmB (by omega)) hmH hmC hmB hmA (by omega))
    hmH hmA hmC (by simp only [PForm.formSize]; omega)).mono (fun _ hx => hx) (by omega)

/-- Build `H → (A ↔ B)` from `H → A` and `H → B`. -/
private theorem cs24_qef_iff_of_both {Φ : PCNF} {base : Nat} {defs avail : List PForm} {H A B : PForm} {c1 c2 M : Nat}
    (h1 : QEFDerives Φ base defs avail (H.imp A) c1) (h2 : QEFDerives Φ base defs avail (H.imp B) c2)
    (hmH : H.maxVarSucc ≤ base + defs.length) (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) (hM : H.formSize + A.formSize + B.formSize + 20 ≤ M) :
    QEFDerives Φ base defs avail (H.imp (A.iff B)) (c1 + c2 + 30 * (schemaMaxTree * M)) :=
  (qef_iff_i_m (M := M) (qef_const_m (M := M) h2 hmH hmA hmB (by omega))
    (qef_const_m (M := M) h1 hmH hmB hmA (by omega)) hmH hmA hmB
    (by simp only [PForm.formSize]; omega)).mono (fun _ hx => hx) (by omega)

/-- Build `H → (A ↔ B)` from `H → ¬A` and `H → ¬B`. -/
private theorem cs24_qef_iff_of_both_neg {Φ : PCNF} {base : Nat} {defs avail : List PForm} {H A B : PForm}
    {c1 c2 M : Nat} (h1 : QEFDerives Φ base defs avail (H.imp A.neg) c1)
    (h2 : QEFDerives Φ base defs avail (H.imp B.neg) c2) (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmA : A.maxVarSucc ≤ base + defs.length) (hmB : B.maxVarSucc ≤ base + defs.length)
    (hM : H.formSize + A.formSize + B.formSize + 20 ≤ M) :
    QEFDerives Φ base defs avail (H.imp (A.iff B)) (c1 + c2 + 80 * (schemaMaxTree * M)) :=
  (qef_iff_i_m (M := M) (qef_not_to_imp_m (M := M) h1 hmH hmA hmB (by omega))
    (qef_not_to_imp_m (M := M) h2 hmH hmB hmA (by omega)) hmH hmA hmB
    (by simp only [PForm.formSize]; omega)).mono (fun _ hx => hx) (by omega)

/-- Transport a policy guard `(s₂ → (u ↔ v₂))` back along `(s₁ ↔ s₂)` and `(v₁ ↔ v₂)`. -/
private theorem cs24_qef_guard_of_iff {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H s₁ v₁ s₂ v₂ u_f : PForm} {cs cv cg M : Nat} (hs : QEFDerives Φ base defs avail (H.imp (s₁.iff s₂)) cs)
    (hv : QEFDerives Φ base defs avail (H.imp (v₁.iff v₂)) cv)
    (hg : QEFDerives Φ base defs avail (H.imp (s₂.imp (u_f.iff v₂))) cg) (hmH : H.maxVarSucc ≤ base + defs.length)
    (hms1 : s₁.maxVarSucc ≤ base + defs.length) (hmv1 : v₁.maxVarSucc ≤ base + defs.length)
    (hms2 : s₂.maxVarSucc ≤ base + defs.length) (hmv2 : v₂.maxVarSucc ≤ base + defs.length)
    (hmu : u_f.maxVarSucc ≤ base + defs.length) (hss1 : s₁.formSize ≤ 16) (hsv1 : v₁.formSize ≤ 16)
    (hss2 : s₂.formSize ≤ 16) (hsv2 : v₂.formSize ≤ 16) (hsu : u_f.formSize ≤ 16) (hM : H.formSize + 160 ≤ M) :
    QEFDerives Φ base defs avail (H.imp (s₁.imp (u_f.iff v₁)))
      (2 * cs + 4 * cv + 2 * cg + 300 * (schemaMaxTree * M)) := by
  let K := s₁.and H; have hmK : K.maxVarSucc ≤ base + defs.length := cs24_hm_and hms1 hmH
  have hsK : K.formSize = s₁.formSize + H.formSize + 5 := formSize_and s₁ H
  obtain ⟨hKs1, hKH⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs) (avail := avail) s₁ H K (M := M)
    rfl hms1 hmH (by omega)
  have hm_s12 := cs24_hm_iff hms1 hms2; have hm_v12 := cs24_hm_iff hmv1 hmv2
  have hm_uv2 := cs24_hm_iff hmu hmv2; have hm_uv1 := cs24_hm_iff hmu hmv1
  have ks12 : (s₁.iff s₂).formSize ≤ 75 := by rw [formSize_iff]; omega
  have kv12 : (v₁.iff v₂).formSize ≤ 75 := by rw [formSize_iff]; omega
  have kuv2 : (u_f.iff v₂).formSize ≤ 75 := by rw [formSize_iff]; omega
  have kuv1 : (u_f.iff v₁).formSize ≤ 75 := by rw [formSize_iff]; omega
  have hK_s2 := qef_mp_m (M := M) (qef_iff_mp_m (M := M) (qef_trans_m (M := M) hKH hs hmK hmH hm_s12 (by omega))
    hmK hms1 hms2 (by omega)) hKs1 hmK hms1 hms2 (by omega)
  have hK_uv2 := qef_mp_m (M := M) (qef_trans_m (M := M) hKH hg hmK hmH
    (by simp [PForm.maxVarSucc, hms2, hm_uv2]) (by simp only [PForm.formSize]; omega)) hK_s2 hmK hms2 hm_uv2 (by omega)
  have hK_v21 := cs24_qef_iff_symm_under (M := M) (qef_trans_m (M := M) hKH hv hmK hmH hm_v12 (by omega))
    hmK hmv1 hmv2 (by omega)
  have hK_uv1 := cs24_qef_iff_trans_under (M := M) hK_uv2 hK_v21 hmK hmu hmv2 hmv1 (by omega)
  exact (qef_cur_m (M := M) hK_uv1 hmH hms1 hm_uv1 (by omega)).mono (fun _ hx => hx) (by omega)

/-- Equivalence `H → (ite c t e ↔ if isT then t else e)` given `H → cond isT c c.neg`. -/
private theorem cs24_qef_ite_equiv (isT : Bool) {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H c t e : PForm} {cc M : Nat} (hc : QEFDerives Φ base defs avail (H.imp (cond isT c c.neg)) cc)
    (hmH : H.maxVarSucc ≤ base + defs.length) (hmc : c.maxVarSucc ≤ base + defs.length)
    (hmt : t.maxVarSucc ≤ base + defs.length) (hme : e.maxVarSucc ≤ base + defs.length)
    (hM : H.formSize + 2 * c.formSize + 2 * t.formSize + 2 * e.formSize + 30 ≤ M) :
    QEFDerives Φ base defs avail (H.imp ((c.iteForm t e).iff (if isT then t else e)))
      (2 * cc + 80 * (schemaMaxTree * M)) := by
  let it := c.iteForm t e; have hmit : it.maxVarSucc ≤ base + defs.length := cs24_hm_ite hmc hmt hme
  have hmcn : c.neg.maxVarSucc ≤ base + defs.length := cs24_hm_neg hmc
  have hscn : c.neg.formSize = c.formSize + 2 := formSize_neg c
  have hsit : it.formSize ≤ 2 * c.formSize + t.formSize + e.formSize + 15 := cs24_formSize_ite c t e
  have hsit0 : (c.iteForm t e).formSize ≤ 2 * c.formSize + t.formSize + e.formSize + 15 := hsit
  obtain ⟨h1it, h1H⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs) (avail := avail) it H (it.and H) (M := M)
    rfl hmit hmH (by omega)
  have hmK1 : (it.and H).maxVarSucc ≤ base + defs.length := cs24_hm_and hmit hmH
  have hsK1 : (it.and H).formSize = it.formSize + H.formSize + 5 := formSize_and it H
  cases isT
  · simp only [cond, Bool.false_eq_true, ↓reduceIte] at hc ⊢
    obtain ⟨h2t, h2H⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs) (avail := avail) e H (e.and H) (M := M)
      rfl hme hmH (by omega)
    have hmK2 : (e.and H).maxVarSucc ≤ base + defs.length := cs24_hm_and hme hmH
    have hsK2 : (e.and H).formSize = e.formSize + H.formSize + 5 := formSize_and e H
    have h1 := qef_cur_m (M := M) ((qef_ite_mp_false h1it (qef_trans_m (M := M) h1H hc hmK1 hmH hmcn (by omega))
      hmK1 hmc hmt hme).mono (fun _ hx => hx) (Nat.add_le_add_left (Nat.mul_le_mul_left 12
      (cs24_sch_mul_le (b := M) (by omega))) _)) hmH hmit hme (by omega)
    have h2 := qef_cur_m (M := M) ((qef_ite_mpr_false (qef_trans_m (M := M) h2H hc hmK2 hmH hmcn (by omega)) h2t
      hmK2 hmc hmt hme).mono (fun _ hx => hx) (Nat.add_le_add_left (Nat.mul_le_mul_left 24
      (cs24_sch_mul_le (b := M) (by omega))) _)) hmH hme hmit (by omega)
    exact (qef_iff_i_m (M := M) h1 h2 hmH hmit hme (by simp only [PForm.formSize]; omega)).mono
      (fun _ hx => hx) (by omega)
  · simp only [cond, ↓reduceIte] at hc ⊢
    obtain ⟨h2t, h2H⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs) (avail := avail) t H (t.and H) (M := M)
      rfl hmt hmH (by omega)
    have hmK2 : (t.and H).maxVarSucc ≤ base + defs.length := cs24_hm_and hmt hmH
    have hsK2 : (t.and H).formSize = t.formSize + H.formSize + 5 := formSize_and t H
    have h1 := qef_cur_m (M := M) ((qef_ite_mp_true h1it (qef_trans_m (M := M) h1H hc hmK1 hmH hmc (by omega))
      hmK1 hmc hmt hme).mono (fun _ hx => hx) (Nat.add_le_add_left (Nat.mul_le_mul_left 12
      (cs24_sch_mul_le (b := M) (by omega))) _)) hmH hmit hmt (by omega)
    have h2 := qef_cur_m (M := M) ((qef_ite_mpr_true (qef_trans_m (M := M) h2H hc hmK2 hmH hmc (by omega)) h2t
      hmK2 hmc hmt hme).mono (fun _ hx => hx) (Nat.add_le_add_left (Nat.mul_le_mul_left 24
      (cs24_sch_mul_le (b := M) (by omega))) _)) hmH hmt hmit (by omega)
    exact (qef_iff_i_m (M := M) h1 h2 hmH hmit hmt (by simp only [PForm.formSize]; omega)).mono
      (fun _ hx => hx) (by omega)

/-- Transport a policy guard along `instValPForm s v a`. -/
private theorem cs24_qef_guard_of_inst {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H s_res v_res s v u_f : PForm} {a : Option LDPol} {cs cv cg M : Nat}
    (hs : QEFDerives Φ base defs avail (H.imp (s_res.iff (instValPForm s v a).1)) cs)
    (hv : QEFDerives Φ base defs avail (H.imp (v_res.iff (instValPForm s v a).2)) cv)
    (hg : QEFDerives Φ base defs avail (H.imp (s_res.imp (u_f.iff v_res))) cg)
    (hmH : H.maxVarSucc ≤ base + defs.length) (hmsr : s_res.maxVarSucc ≤ base + defs.length)
    (hmvr : v_res.maxVarSucc ≤ base + defs.length) (hms : s.maxVarSucc ≤ base + defs.length)
    (hmv : v.maxVarSucc ≤ base + defs.length) (hmu : u_f.maxVarSucc ≤ base + defs.length)
    (hssr : s_res.formSize ≤ 16) (hsvr : v_res.formSize ≤ 16) (hss : s.formSize ≤ 16) (hsv : v.formSize ≤ 16)
    (hsu : u_f.formSize ≤ 16) (hM : H.formSize + 260 ≤ M) :
    QEFDerives Φ base defs avail (H.imp (s.imp (u_f.iff v)))
      (4 * cs + 8 * cv + 4 * cg + 900 * (schemaMaxTree * M)) := by
  cases a with
  | none =>
      dsimp only [instValPForm] at hs hv
      have hs' := cs24_qef_iff_symm_under (M := M) hs hmH hmsr hms (by omega)
      have hv' := cs24_qef_iff_symm_under (M := M) hv hmH hmvr hmv (by omega)
      exact (cs24_qef_guard_of_iff (M := M) hs' hv' hg hmH hms hmv hmsr hmvr hmu hss hsv hssr hsvr hsu
        (by omega)).mono (fun _ hx => hx) (by omega)
  | some q =>
      dsimp only [instValPForm] at hs hv
      let bp := boolPForm (q == .pos); let it := s.iteForm v bp
      have hs' : QEFDerives Φ base defs avail (H.imp (s_res.iff PForm.top)) cs := hs
      have hv' : QEFDerives Φ base defs avail (H.imp (v_res.iff it)) cv := hv; let K := s.and H
      have hmb : bp.maxVarSucc ≤ base + defs.length := by rw [maxVarSucc_boolPForm]; exact Nat.zero_le _
      have hmit : it.maxVarSucc ≤ base + defs.length := cs24_hm_ite hms hmv hmb
      have hsb : bp.formSize ≤ 3 := by dsimp only [bp, boolPForm]; split_ifs <;> simp [PForm.top, PForm.formSize]
      have hsit : it.formSize ≤ 2 * s.formSize + v.formSize + bp.formSize + 15 := cs24_formSize_ite s v bp
      have hstop : PForm.top.formSize = 3 := formSize_top
      have hmstop : PForm.top.maxVarSucc ≤ base + defs.length := by rw [maxVarSucc_top]; exact Nat.zero_le _
      have hmK : K.maxVarSucc ≤ base + defs.length := cs24_hm_and hms hmH
      have hsK : K.formSize = s.formSize + H.formSize + 5 := formSize_and s H
      obtain ⟨hKs, hKH⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs) (avail := avail) s H K (M := M)
        rfl hms hmH (by omega)
      have hs_stop : (s_res.iff PForm.top).formSize ≤ 50 := by rw [formSize_iff, hstop]; omega
      have hs_uvr : (u_f.iff v_res).formSize ≤ 75 := by rw [formSize_iff]; omega
      have hs_vrit : (v_res.iff it).formSize ≤ 180 := by rw [formSize_iff]; omega
      have hs_uv : (u_f.iff v).formSize ≤ 75 := by rw [formSize_iff]; omega
      have hK_top := qef_top_m (Φ := Φ) (base := base) (defs := defs) (avail := avail) K (M := M) hmK (by omega)
      have hK_sr := qef_mp_m (M := M) (qef_iff_mpr_m (M := M) (qef_trans_m (M := M) hKH hs' hmK hmH
        (cs24_hm_iff hmsr hmstop) (by omega)) hmK hmsr hmstop (by omega)) hK_top hmK hmstop hmsr (by omega)
      have hK_uvr := qef_mp_m (M := M) (qef_trans_m (M := M) hKH hg hmK hmH
        (cs24_hm_imp hmsr (cs24_hm_iff hmu hmvr)) (by simp only [PForm.formSize]; omega))
        hK_sr hmK hmsr (cs24_hm_iff hmu hmvr) (by omega)
      have hK_it0 : QEFDerives Φ base defs avail (K.imp (it.iff v)) (90 * (schemaMaxTree * M)) :=
        (cs24_qef_ite_equiv true (M := M) hKs hmK hms hmv hmb (by omega)).mono (fun _ hx => hx) (by omega)
      have hK_vrv := cs24_qef_iff_trans_under (M := M) (qef_trans_m (M := M) hKH hv' hmK hmH
        (cs24_hm_iff hmvr hmit) (by omega)) hK_it0 hmK hmvr hmit hmv (by omega)
      have hK_uv := cs24_qef_iff_trans_under (M := M) hK_uvr hK_vrv hmK hmu hmvr hmv (by omega)
      exact (qef_cur_m (M := M) hK_uv hmH hms (cs24_hm_iff hmu hmv) (by omega)).mono (fun _ hx => hx) (by omega)

/-- Transport positive `annoBoolPForm s₁ v₁ (some p)` to `(s₂, v₂)` from `H → s₂` and `H → (v₁ ↔ v₂)`. -/
private theorem cs24_qef_annoBool_of_true {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H s₁ v₁ s₂ v₂ : PForm} (p : LDPol) {cs cv M : Nat}
    (hs2 : QEFDerives Φ base defs avail (H.imp s₂) cs) (hvv : QEFDerives Φ base defs avail (H.imp (v₁.iff v₂)) cv)
    (hmH : H.maxVarSucc ≤ base + defs.length) (hms1 : s₁.maxVarSucc ≤ base + defs.length)
    (hmv1 : v₁.maxVarSucc ≤ base + defs.length) (hms2 : s₂.maxVarSucc ≤ base + defs.length)
    (hmv2 : v₂.maxVarSucc ≤ base + defs.length) (hss1 : s₁.formSize ≤ 16) (hsv1 : v₁.formSize ≤ 16)
    (hss2 : s₂.formSize ≤ 16) (hsv2 : v₂.formSize ≤ 16) (hM : H.formSize + 100 ≤ M) :
    QEFDerives Φ base defs avail (H.imp ((annoBoolPForm s₁ v₁ (some p)).imp (annoBoolPForm s₂ v₂ (some p))))
      (cs + cv + 90 * (schemaMaxTree * M)) := by
  cases p with
  | star => exact (qef_const_m (M := M) hs2 hmH hms1 hms2 (by omega)).mono (fun _ hx => hx) (by omega)
  | pos =>
      let A := s₁.and v₁; let K := A.and H
      have hmA : A.maxVarSucc ≤ base + defs.length := cs24_hm_and hms1 hmv1
      have hmB : (s₂.and v₂).maxVarSucc ≤ base + defs.length := cs24_hm_and hms2 hmv2
      have hsA : A.formSize = s₁.formSize + v₁.formSize + 5 := formSize_and s₁ v₁
      have hsK : K.formSize = A.formSize + H.formSize + 5 := formSize_and A H
      have hmK : K.maxVarSucc ≤ base + defs.length := cs24_hm_and hmA hmH
      obtain ⟨hKA, hKH⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs) (avail := avail)
        A H K (M := M) rfl hmA hmH (by omega)
      have hKs2 := qef_trans_m (M := M) hKH hs2 hmK hmH hms2 (by omega)
      have hm12 := cs24_hm_iff hmv1 hmv2; have hs12 : (v₁.iff v₂).formSize ≤ 75 := by rw [formSize_iff]; omega
      have hKv2 := qef_mp_m (M := M) (qef_iff_mp_m (M := M) (qef_trans_m (M := M) hKH hvv hmK hmH hm12 (by omega))
        hmK hmv1 hmv2 (by omega)) (qef_and_r_m (M := M) hKA hmK hms1 hmv1 (by omega)) hmK hmv1 hmv2 (by omega)
      have hKB := qef_and_i_m (M := M) hKs2 hKv2 hmK hms2 hmv2 (by omega)
      exact (qef_cur_m (M := M) hKB hmH hmA hmB (by simp only [formSize_and]; omega)).mono (fun _ hx => hx) (by omega)
  | neg =>
      let A := s₁.and v₁.neg; let K := A.and H
      have hmv1n : v₁.neg.maxVarSucc ≤ base + defs.length := cs24_hm_neg hmv1
      have hmv2n : v₂.neg.maxVarSucc ≤ base + defs.length := cs24_hm_neg hmv2
      have hmA : A.maxVarSucc ≤ base + defs.length := cs24_hm_and hms1 hmv1n
      have hmB : (s₂.and v₂.neg).maxVarSucc ≤ base + defs.length := cs24_hm_and hms2 hmv2n
      have hsv1n : v₁.neg.formSize = v₁.formSize + 2 := formSize_neg v₁
      have hsv2n : v₂.neg.formSize = v₂.formSize + 2 := formSize_neg v₂
      have hsA : A.formSize = s₁.formSize + v₁.neg.formSize + 5 := formSize_and s₁ v₁.neg
      have hsK : K.formSize = A.formSize + H.formSize + 5 := formSize_and A H
      have hmK : K.maxVarSucc ≤ base + defs.length := cs24_hm_and hmA hmH
      obtain ⟨hKA, hKH⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs) (avail := avail)
        A H K (M := M) rfl hmA hmH (by omega)
      have hKs2 := qef_trans_m (M := M) hKH hs2 hmK hmH hms2 (by omega)
      have hm12 := cs24_hm_iff hmv1 hmv2; have hs12 : (v₁.iff v₂).formSize ≤ 75 := by rw [formSize_iff]; omega
      have hKv2n := qef_contra_m (M := M) (qef_iff_mpr_m (M := M) (qef_trans_m (M := M) hKH hvv hmK hmH hm12 (by omega))
        hmK hmv1 hmv2 (by omega)) (qef_and_r_m (M := M) hKA hmK hms1 hmv1n (by omega)) hmK hmv2 hmv1 (by omega)
      have hKB := qef_and_i_m (M := M) hKs2 hKv2n hmK hms2 hmv2n (by omega)
      exact (qef_cur_m (M := M) hKB hmH hmA hmB (by simp only [formSize_and]; omega)).mono (fun _ hx => hx) (by omega)

/-- Transport `annoBoolPForm s₁ v₁ a → annoBoolPForm s₂ v₂ a` along `(s₁ ↔ s₂)` and `(v₁ ↔ v₂)`. -/
private theorem cs24_qef_annoBool_of_iff {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H s₁ v₁ s₂ v₂ : PForm} {a : Option LDPol} {cs cv M : Nat}
    (hs : QEFDerives Φ base defs avail (H.imp (s₁.iff s₂)) cs)
    (hv : QEFDerives Φ base defs avail (H.imp (v₁.iff v₂)) cv) (hmH : H.maxVarSucc ≤ base + defs.length)
    (hms1 : s₁.maxVarSucc ≤ base + defs.length) (hmv1 : v₁.maxVarSucc ≤ base + defs.length)
    (hms2 : s₂.maxVarSucc ≤ base + defs.length) (hmv2 : v₂.maxVarSucc ≤ base + defs.length)
    (hss1 : s₁.formSize ≤ 16) (hsv1 : v₁.formSize ≤ 16)
    (hss2 : s₂.formSize ≤ 16) (hsv2 : v₂.formSize ≤ 16) (hM : H.formSize + 150 ≤ M) :
    QEFDerives Φ base defs avail (H.imp ((annoBoolPForm s₁ v₁ a).imp (annoBoolPForm s₂ v₂ a)))
      (cs + cv + 150 * (schemaMaxTree * M)) := by
  cases a with
  | none =>
      let K := s₁.neg.and H
      have hms1n : s₁.neg.maxVarSucc ≤ base + defs.length := cs24_hm_neg hms1
      have hms2n : s₂.neg.maxVarSucc ≤ base + defs.length := cs24_hm_neg hms2
      have hss1n : s₁.neg.formSize = s₁.formSize + 2 := formSize_neg s₁
      have hss2n : s₂.neg.formSize = s₂.formSize + 2 := formSize_neg s₂
      have hsK : K.formSize = s₁.neg.formSize + H.formSize + 5 := formSize_and s₁.neg H
      have hmK : K.maxVarSucc ≤ base + defs.length := cs24_hm_and hms1n hmH
      obtain ⟨hKA, hKH⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs) (avail := avail)
        s₁.neg H K (M := M) rfl hms1n hmH (by omega)
      have hm12 := cs24_hm_iff hms1 hms2; have hs12 : (s₁.iff s₂).formSize ≤ 75 := by rw [formSize_iff]; omega
      have hKs2n := qef_contra_m (M := M) (qef_iff_mpr_m (M := M) (qef_trans_m (M := M) hKH hs hmK hmH hm12 (by omega))
        hmK hms1 hms2 (by omega)) hKA hmK hms2 hms1 (by omega)
      exact (qef_cur_m (M := M) hKs2n hmH hms1n hms2n (by omega)).mono (fun _ hx => hx) (by omega)
  | some p =>
      let A := annoBoolPForm s₁ v₁ (some p); let B := annoBoolPForm s₂ v₂ (some p); let K := A.and H
      have hmA : A.maxVarSucc ≤ base + defs.length := cs24_maxVar_annoBool (some p) hms1 hmv1
      have hmB : B.maxVarSucc ≤ base + defs.length := cs24_maxVar_annoBool (some p) hms2 hmv2
      have hsA : A.formSize ≤ s₁.formSize + v₁.formSize + 10 := cs24_formSize_annoBool s₁ v₁ (some p)
      have hsB : B.formSize ≤ s₂.formSize + v₂.formSize + 10 := cs24_formSize_annoBool s₂ v₂ (some p)
      have hsK : K.formSize = A.formSize + H.formSize + 5 := formSize_and A H
      have hmK : K.maxVarSucc ≤ base + defs.length := cs24_hm_and hmA hmH
      obtain ⟨hKA, hKH⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs) (avail := avail)
        A H K (M := M) rfl hmA hmH (by omega)
      have hKs1 := qef_anno_some_s_m (M := M) hKA hmK hms1 hmv1 (by omega)
      have hm12 := cs24_hm_iff hms1 hms2; have hm12v := cs24_hm_iff hmv1 hmv2
      have hs12 : (s₁.iff s₂).formSize ≤ 75 := by rw [formSize_iff]; omega
      have hs12v : (v₁.iff v₂).formSize ≤ 75 := by rw [formSize_iff]; omega
      have hKs2 := qef_mp_m (M := M) (qef_iff_mp_m (M := M) (qef_trans_m (M := M) hKH hs hmK hmH hm12 (by omega))
        hmK hms1 hms2 (by omega)) hKs1 hmK hms1 hms2 (by omega)
      have hK_AB : QEFDerives Φ base defs avail (K.imp (A.imp B)) (cs + cv + 125 * (schemaMaxTree * M)) :=
        (cs24_qef_annoBool_of_true (M := M) p hKs2 (qef_trans_m (M := M) hKH hv hmK hmH hm12v (by omega))
          hmK hms1 hmv1 hms2 hmv2 hss1 hsv1 hss2 hsv2 (by omega)).mono (fun _ hx => hx) (by omega)
      have hKB := qef_mp_m (M := M) hK_AB hKA hmK hmA hmB (by omega)
      exact (qef_cur_m (M := M) hKB hmH hmA hmB (by omega)).mono (fun _ hx => hx) (by omega)

/-- Transport `annoBoolPForm` when an external extension forces `s₁`. -/
private theorem cs24_qef_annoBool_of_not_ok {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H s₁ v₁ s₂ v₂ : PForm} {a b : Option LDPol} {cs cv cnok M : Nat}
    (hs : QEFDerives Φ base defs avail (H.imp (s₁.iff s₂)) cs)
    (hv : QEFDerives Φ base defs avail (H.imp (v₁.iff v₂)) cv)
    (hnok : b.isSome → QEFDerives Φ base defs avail (H.imp s₁) cnok) (hmH : H.maxVarSucc ≤ base + defs.length)
    (hms1 : s₁.maxVarSucc ≤ base + defs.length) (hmv1 : v₁.maxVarSucc ≤ base + defs.length)
    (hms2 : s₂.maxVarSucc ≤ base + defs.length) (hmv2 : v₂.maxVarSucc ≤ base + defs.length)
    (hss1 : s₁.formSize ≤ 16) (hsv1 : v₁.formSize ≤ 16)
    (hss2 : s₂.formSize ≤ 16) (hsv2 : v₂.formSize ≤ 16) (hM : H.formSize + 150 ≤ M) :
    QEFDerives Φ base defs avail (H.imp ((annoBoolPForm s₁ v₁ a).imp (annoBoolPForm s₂ v₂ (a.or b))))
      (cs + cv + cnok + 170 * (schemaMaxTree * M)) := by
  cases b with
  | none => cases a <;> exact (cs24_qef_annoBool_of_iff (M := M) hs hv hmH hms1 hmv1 hms2 hmv2
      hss1 hsv1 hss2 hsv2 hM).mono (fun _ hx => hx) (by omega)
  | some q => cases a with
    | none =>
        let B := annoBoolPForm s₂ v₂ (some q); let K := s₁.neg.and H
        have hms1n : s₁.neg.maxVarSucc ≤ base + defs.length := cs24_hm_neg hms1
        have hmB : B.maxVarSucc ≤ base + defs.length := cs24_maxVar_annoBool (some q) hms2 hmv2
        have hss1n : s₁.neg.formSize = s₁.formSize + 2 := formSize_neg s₁
        have hsB : B.formSize ≤ s₂.formSize + v₂.formSize + 10 := cs24_formSize_annoBool s₂ v₂ (some q)
        have hsK : K.formSize = s₁.neg.formSize + H.formSize + 5 := formSize_and s₁.neg H
        have hmK : K.maxVarSucc ≤ base + defs.length := cs24_hm_and hms1n hmH
        obtain ⟨hKA, hKH⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs) (avail := avail) s₁.neg H K (M := M)
          rfl hms1n hmH (by omega)
        have hKB := qef_exf_m (M := M) (qef_trans_m (M := M) hKH (hnok rfl) hmK hmH hms1 (by omega))
          hKA hmK hms1 hmB (by omega)
        exact (qef_cur_m (M := M) hKB hmH hms1n hmB (by omega)).mono (fun _ hx => hx) (by omega)
    | some p => exact (cs24_qef_annoBool_of_iff (M := M) hs hv hmH hms1 hmv1 hms2 hmv2
        hss1 hsv1 hss2 hsv2 hM).mono (fun _ hx => hx) (by omega)

/-- Tripartite domain decomposition for `irmResolveDomainsOK`. -/
private theorem cs24_irmResolve_tri {P : Prefix} {v u : Nat} {τ : List (Nat × Bool)} {ξ σ : List (Nat × LDPol)}
    (hdok : irmResolveDomainsOK P v τ ξ σ = true) :
    (irmLookup (irmBoolAnnot τ) u = none ∧ (irmLookup ξ u = none ∨ irmLookup σ u = none)) ∨
    (∃ b : Bool, irmLookup (irmBoolAnnot τ) u = some (ldPolOfBool b) ∧
      irmLookup ξ u = none ∧ irmLookup σ u = none) := by
  have hd := cs24_irmResolveDomainsOK_props (u := u) hdok
  cases hτ : irmLookup (irmBoolAnnot τ) u with
  | none =>
      refine Or.inl ⟨rfl, ?_⟩
      cases hξ : irmLookup ξ u with
      | none => exact Or.inl rfl
      | some _ => refine Or.inr (hd.2.2.1 (by simp [hξ])).2
  | some _ =>
      obtain ⟨b, hb⟩ := hd.2.2.2.2 (by simp [hτ])
      have hdisj := hd.2.1 (by simp [hτ])
      exact Or.inr ⟨b, by rw [← hτ]; exact hb, hdisj.1, hdisj.2⟩

/-- Transport `annoBoolPForm s v a → annoBoolPForm s_res v_res (a.or b)` along `instValPForm s v b`. -/
private theorem cs24_qef_annoBool_of_inst {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H s_res v_res s v : PForm} {a b : Option LDPol} {cs cv M : Nat}
    (hs : QEFDerives Φ base defs avail (H.imp (s_res.iff (instValPForm s v b).1)) cs)
    (hv : QEFDerives Φ base defs avail (H.imp (v_res.iff (instValPForm s v b).2)) cv)
    (hmH : H.maxVarSucc ≤ base + defs.length) (hmsr : s_res.maxVarSucc ≤ base + defs.length)
    (hmvr : v_res.maxVarSucc ≤ base + defs.length) (hms : s.maxVarSucc ≤ base + defs.length)
    (hmv : v.maxVarSucc ≤ base + defs.length) (hssr : s_res.formSize ≤ 16) (hsvr : v_res.formSize ≤ 16)
    (hss : s.formSize ≤ 16) (hsv : v.formSize ≤ 16) (hM : H.formSize + 280 ≤ M) :
    QEFDerives Φ base defs avail (H.imp ((annoBoolPForm s v a).imp (annoBoolPForm s_res v_res (a.or b))))
      (2 * cs + 4 * cv + 850 * (schemaMaxTree * M)) := by
  cases b with
  | none =>
      dsimp only [instValPForm] at hs hv
      cases a <;> exact (cs24_qef_annoBool_of_iff (M := M)
        (cs24_qef_iff_symm_under (M := M) hs hmH hmsr hms (by omega))
        (cs24_qef_iff_symm_under (M := M) hv hmH hmvr hmv (by omega))
        hmH hms hmv hmsr hmvr hss hsv hssr hsvr (by omega)).mono (fun _ hx => hx) (by omega)
  | some q =>
      dsimp only [instValPForm] at hs hv
      let bp := boolPForm (q == .pos); let it := s.iteForm v bp
      have hmb : bp.maxVarSucc ≤ base + defs.length := by rw [maxVarSucc_boolPForm]; exact Nat.zero_le _
      have hmit : it.maxVarSucc ≤ base + defs.length := cs24_hm_ite hms hmv hmb
      have hsb : bp.formSize ≤ 3 := by dsimp only [bp, boolPForm]; split_ifs <;> simp [PForm.top, PForm.formSize]
      have hsit : it.formSize ≤ 2 * s.formSize + v.formSize + bp.formSize + 15 := cs24_formSize_ite s v bp
      have hstop : PForm.top.formSize = 3 := formSize_top
      have hmstop : PForm.top.maxVarSucc ≤ base + defs.length := by rw [maxVarSucc_top]; exact Nat.zero_le _
      have hs_st : (s_res.iff PForm.top).formSize ≤ 50 := by rw [formSize_iff, hstop]; omega
      have hs_vrit : (v_res.iff it).formSize ≤ 180 := by rw [formSize_iff]; omega
      have hs' : QEFDerives Φ base defs avail (H.imp (s_res.iff PForm.top)) cs := hs
      have hv' : QEFDerives Φ base defs avail (H.imp (v_res.iff it)) cv := hv
      cases a with
      | none =>
          let B := annoBoolPForm s_res v_res (some q); let K := s.neg.and H
          have hmsn : s.neg.maxVarSucc ≤ base + defs.length := cs24_hm_neg hms
          have hmK : K.maxVarSucc ≤ base + defs.length := cs24_hm_and hmsn hmH
          have hmB : B.maxVarSucc ≤ base + defs.length := cs24_maxVar_annoBool (some q) hmsr hmvr
          have hssn : s.neg.formSize = s.formSize + 2 := formSize_neg s
          have hsK : K.formSize = s.neg.formSize + H.formSize + 5 := formSize_and s.neg H
          have hsB : B.formSize ≤ s_res.formSize + v_res.formSize + 10 := cs24_formSize_annoBool s_res v_res (some q)
          obtain ⟨hKsn, hKH⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs) (avail := avail)
            s.neg H K (M := M) rfl hmsn hmH (by omega)
          have hKtop := qef_top_m (Φ := Φ) (base := base) (defs := defs) (avail := avail) K (M := M) hmK (by omega)
          have hKsr := qef_mp_m (M := M) (qef_iff_mpr_m (M := M) (qef_trans_m (M := M) hKH hs' hmK hmH
            (cs24_hm_iff hmsr hmstop) (by omega)) hmK hmsr hmstop (by omega)) hKtop hmK hmstop hmsr (by omega)
          have hKit_0 : QEFDerives Φ base defs avail (K.imp (it.iff bp)) (90 * (schemaMaxTree * M)) :=
            (cs24_qef_ite_equiv false (M := M) hKsn hmK hms hmv hmb (by omega)).mono (fun _ hx => hx) (by omega)
          have hKvr_bp := cs24_qef_iff_trans_under (M := M) (qef_trans_m (M := M) hKH hv' hmK hmH
            (cs24_hm_iff hmvr hmit) (by omega)) hKit_0 hmK hmvr hmit hmb (by omega)
          have ka : QEFDerives Φ base defs avail (K.imp B) (cs + 2 * cv + 390 * (schemaMaxTree * M)) := by
            cases q with
            | pos =>
                have hbp : bp = PForm.top := rfl; rw [hbp] at hKvr_bp
                have hKvr := qef_mp_m (M := M) (qef_iff_mpr_m (M := M) hKvr_bp hmK hmvr hmstop (by omega))
                  hKtop hmK hmstop hmvr (by omega)
                dsimp only [B, annoBoolPForm]
                exact (qef_and_i_m (M := M) hKsr hKvr hmK hmsr hmvr (by omega)).mono (fun _ hx => hx) (by omega)
            | neg =>
                have hbp : bp = PForm.bot := rfl; rw [hbp] at hKvr_bp
                have hmBot : PForm.bot.maxVarSucc ≤ base + defs.length := by rw [maxVarSucc_bot]; exact Nat.zero_le _
                have hsBot : PForm.bot.formSize = 1 := rfl
                have hKvrn : QEFDerives Φ base defs avail (K.imp v_res.neg) (2 * cv + 321 * (schemaMaxTree * M)) :=
                  (qef_iff_mp_m (M := M) hKvr_bp hmK hmvr hmBot (by omega)).mono (fun _ hx => hx) (by omega)
                dsimp only [B, annoBoolPForm]; exact (qef_and_i_m (M := M) hKsr hKvrn hmK hmsr (cs24_hm_neg hmvr)
                  (by rw [formSize_neg]; omega)).mono (fun _ hx => hx) (by omega)
            | star => dsimp only [B, annoBoolPForm]; exact hKsr.mono (fun _ hx => hx) (by omega)
          exact (qef_cur_m (M := M) ka hmH hmsn hmB (by omega)).mono (fun _ hx => hx) (by omega)
      | some p =>
          let A := annoBoolPForm s v (some p); let B := annoBoolPForm s_res v_res (some p); let K := A.and H
          have hmA : A.maxVarSucc ≤ base + defs.length := cs24_maxVar_annoBool (some p) hms hmv
          have hmB : B.maxVarSucc ≤ base + defs.length := cs24_maxVar_annoBool (some p) hmsr hmvr
          have hsA : A.formSize ≤ s.formSize + v.formSize + 10 := cs24_formSize_annoBool s v (some p)
          have hsB : B.formSize ≤ s_res.formSize + v_res.formSize + 10 := cs24_formSize_annoBool s_res v_res (some p)
          have hsK : K.formSize = A.formSize + H.formSize + 5 := formSize_and A H
          have hmK : K.maxVarSucc ≤ base + defs.length := cs24_hm_and hmA hmH
          obtain ⟨hKA, hKH⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs) (avail := avail)
            A H K (M := M) rfl hmA hmH (by omega)
          have hKs := qef_anno_some_s_m (M := M) hKA hmK hms hmv (by omega)
          have hKtop := qef_top_m (Φ := Φ) (base := base) (defs := defs) (avail := avail) K (M := M) hmK (by omega)
          have hKsr := qef_mp_m (M := M) (qef_iff_mpr_m (M := M) (qef_trans_m (M := M) hKH hs' hmK hmH
            (cs24_hm_iff hmsr hmstop) (by omega)) hmK hmsr hmstop (by omega)) hKtop hmK hmstop hmsr (by omega)
          have hKit_0 : QEFDerives Φ base defs avail (K.imp (it.iff v)) (98 * (schemaMaxTree * M)) :=
            (cs24_qef_ite_equiv true (M := M) hKs hmK hms hmv hmb (by omega)).mono (fun _ hx => hx) (by omega)
          have hKvr_v := cs24_qef_iff_trans_under (M := M) (qef_trans_m (M := M) hKH hv' hmK hmH
            (cs24_hm_iff hmvr hmit) (by omega)) hKit_0 hmK hmvr hmit hmv (by omega)
          have hK_AB : QEFDerives Φ base defs avail (K.imp (A.imp B)) (cs + 4 * cv + 790 * (schemaMaxTree * M)) :=
            (cs24_qef_annoBool_of_true (M := M) p hKsr
              (cs24_qef_iff_symm_under (M := M) hKvr_v hmK hmvr hmv (by omega))
              hmK hms hmv hmsr hmvr hss hsv hssr hsvr (by omega)).mono (fun _ hx => hx) (by omega)
          have h_res := qef_mp_m (M := M) hK_AB hKA hmK hmA hmB (by omega)
          exact (qef_cur_m (M := M) h_res hmH hmA hmB (by omega)).mono (fun _ hx => hx) (by omega)

/-- Merge transport of policy guards `(P_L, P_R)` under `resStepQuad` merge mode. -/
private theorem cs24_qef_guard_of_merge {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H s_res v_res sL vL sR vR u_f : PForm} {P : Prefix} {v u : Nat} {τ : List (Nat × Bool)}
    {ξ σ : List (Nat × LDPol)} {cs cv coL coR cg M : Nat} (hdok : irmResolveDomainsOK P v τ ξ σ = true)
    (hs : QEFDerives Φ base defs avail (H.imp (s_res.iff (sL.or sR))) cs)
    (hv : QEFDerives Φ base defs avail (H.imp (v_res.iff (sL.iteForm vL vR))) cv)
    (hokL : QEFDerives Φ base defs avail
      (H.imp (annoBoolPForm sL vL ((irmLookup (irmBoolAnnot τ) u).or (irmLookup ξ u)))) coL)
    (hokR : QEFDerives Φ base defs avail
      (H.imp (annoBoolPForm sR vR ((irmLookup (irmBoolAnnot τ) u).or (irmLookup σ u)))) coR)
    (hg : QEFDerives Φ base defs avail (H.imp (s_res.imp (u_f.iff v_res))) cg)
    (hmH : H.maxVarSucc ≤ base + defs.length) (hmsr : s_res.maxVarSucc ≤ base + defs.length)
    (hmvr : v_res.maxVarSucc ≤ base + defs.length) (hmsL : sL.maxVarSucc ≤ base + defs.length)
    (hmvL : vL.maxVarSucc ≤ base + defs.length) (hmsR : sR.maxVarSucc ≤ base + defs.length)
    (hmvR : vR.maxVarSucc ≤ base + defs.length) (hmu : u_f.maxVarSucc ≤ base + defs.length)
    (hssr : s_res.formSize ≤ 16) (hsvr : v_res.formSize ≤ 16) (hssL : sL.formSize ≤ 16)
    (hsvL : vL.formSize ≤ 16) (hssR : sR.formSize ≤ 16) (hsvR : vR.formSize ≤ 16)
    (hsu : u_f.formSize ≤ 16) (hM : H.formSize + 300 ≤ M) :
    QEFDerives Φ base defs avail (H.imp (sL.imp (u_f.iff vL)))
      (4 * cs + 12 * cv + 4 * coL + 4 * coR + 4 * cg + 3300 * (schemaMaxTree * M)) ∧
    QEFDerives Φ base defs avail (H.imp (sR.imp (u_f.iff vR)))
      (4 * cs + 12 * cv + 4 * coL + 4 * coR + 4 * cg + 3300 * (schemaMaxTree * M)) := by
  have hm_or := cs24_hm_or hmsL hmsR; have hm_it := cs24_hm_ite hmsL hmvL hmvR
  have hm_uvr := cs24_hm_iff hmu hmvr; have hm_uvL := cs24_hm_iff hmu hmvL; have hm_uvR := cs24_hm_iff hmu hmvR
  have hs_or : (sL.or sR).formSize = sL.formSize + sR.formSize + 3 := formSize_or sL sR
  have hs_it := cs24_formSize_ite sL vL vR
  have hs_ssr : (s_res.iff (sL.or sR)).formSize ≤ 120 := by rw [formSize_iff]; omega
  have hs_vrit : (v_res.iff (sL.iteForm vL vR)).formSize ≤ 200 := by rw [formSize_iff]; omega
  have hs_uvr : (u_f.iff v_res).formSize ≤ 75 := by rw [formSize_iff]; omega
  have hs_uvL : (u_f.iff vL).formSize ≤ 75 := by rw [formSize_iff]; omega
  have hs_uvR : (u_f.iff vR).formSize ≤ 75 := by rw [formSize_iff]; omega
  constructor
  · let K := sL.and H; have hmK := cs24_hm_and hmsL hmH
    have hsK : K.formSize = sL.formSize + H.formSize + 5 := formSize_and sL H
    obtain ⟨hKL, hKH⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs) (avail := avail) sL H K (M := M)
      rfl hmsL hmH (by omega)
    have hKsr := qef_mp_m (M := M) (qef_iff_mpr_m (M := M) (qef_trans_m (M := M) hKH hs hmK hmH
      (cs24_hm_iff hmsr hm_or) (by omega)) hmK hmsr hm_or (by omega))
      (qef_or_l_m (M := M) hKL hmK hmsL hmsR (by omega)) hmK hm_or hmsr (by omega)
    have hKuvr := qef_mp_m (M := M) (qef_trans_m (M := M) hKH hg hmK hmH
      (cs24_hm_imp hmsr hm_uvr) (by simp only [PForm.formSize]; omega)) hKsr hmK hmsr hm_uvr (by omega)
    have hKit_L : QEFDerives Φ base defs avail (K.imp ((sL.iteForm vL vR).iff vL)) (90 * (schemaMaxTree * M)) :=
      (cs24_qef_ite_equiv true (M := M) hKL hmK hmsL hmvL hmvR (by omega)).mono (fun _ hx => hx) (by omega)
    have hKvrv := cs24_qef_iff_trans_under (M := M) (qef_trans_m (M := M) hKH hv hmK hmH
      (cs24_hm_iff hmvr hm_it) (by omega)) hKit_L hmK hmvr hm_it hmvL (by omega)
    have hKuvL := cs24_qef_iff_trans_under (M := M) hKuvr hKvrv hmK hmu hmvr hmvL (by omega)
    exact (qef_cur_m (M := M) hKuvL hmH hmsL hm_uvL (by omega)).mono (fun _ hx => hx) (by omega)
  · let K := sR.and H; have hmK := cs24_hm_and hmsR hmH
    have hsK : K.formSize = sR.formSize + H.formSize + 5 := formSize_and sR H
    obtain ⟨hKR, hKH⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs) (avail := avail) sR H K (M := M)
      rfl hmsR hmH (by omega)
    have hKsr := qef_mp_m (M := M) (qef_iff_mpr_m (M := M) (qef_trans_m (M := M) hKH hs hmK hmH
      (cs24_hm_iff hmsr hm_or) (by omega)) hmK hmsr hm_or (by omega))
      (qef_or_r_m (M := M) hKR hmK hmsL hmsR (by omega)) hmK hm_or hmsr (by omega)
    have hKuvr := qef_mp_m (M := M) (qef_trans_m (M := M) hKH hg hmK hmH
      (cs24_hm_imp hmsr hm_uvr) (by simp only [PForm.formSize]; omega)) hKsr hmK hmsr hm_uvr (by omega)
    have hKvr_it := qef_trans_m (M := M) hKH hv hmK hmH (cs24_hm_iff hmvr hm_it) (by omega)
    have h_nsL : QEFDerives Φ base defs avail (K.imp (sL.neg.imp (u_f.iff vR)))
        (2 * cs + 4 * cv + 2 * cg + 880 * (schemaMaxTree * M)) := by
      let K1 := sL.neg.and K; have hmLn := cs24_hm_neg hmsL; have hmK1 := cs24_hm_and hmLn hmK
      have hsLn : sL.neg.formSize = sL.formSize + 2 := formSize_neg sL
      have hsK1 : K1.formSize = sL.neg.formSize + K.formSize + 5 := formSize_and sL.neg K
      obtain ⟨hK1n, hK1K⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs) (avail := avail)
        sL.neg K K1 (M := M) rfl hmLn hmK (by omega)
      have h1it_R : QEFDerives Φ base defs avail (K1.imp ((sL.iteForm vL vR).iff vR)) _ :=
        cs24_qef_ite_equiv false (M := M) hK1n hmK1 hmsL hmvL hmvR (by omega)
      have h1vr := cs24_qef_iff_trans_under (M := M) (qef_trans_m (M := M) hK1K hKvr_it hmK1 hmK
        (cs24_hm_iff hmvr hm_it) (by omega)) h1it_R hmK1 hmvr hm_it hmvR (by omega)
      have h1uvR := cs24_qef_iff_trans_under (M := M) (qef_trans_m (M := M) hK1K hKuvr hmK1 hmK hm_uvr (by omega))
        h1vr hmK1 hmu hmvr hmvR (by omega)
      exact (qef_cur_m (M := M) h1uvR hmK hmLn hm_uvR (by omega)).mono (fun _ hx => hx) (by omega)
    have h_sL : QEFDerives Φ base defs avail (K.imp (sL.imp (u_f.iff vR)))
        (2 * cs + 8 * cv + 4 * coL + 4 * coR + 2 * cg + 2300 * (schemaMaxTree * M)) := by
      let K2 := sL.and K; have hmK2 := cs24_hm_and hmsL hmK
      have hsK2 : K2.formSize = sL.formSize + K.formSize + 5 := formSize_and sL K
      obtain ⟨hK2L, hK2K⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs) (avail := avail)
        sL K K2 (M := M) rfl hmsL hmK (by omega)
      have h2H := qef_trans_m (M := M) hK2K hKH hmK2 hmK hmH (by omega)
      have h2R := qef_trans_m (M := M) hK2K hKR hmK2 hmK hmsR (by omega)
      have h2uvr := qef_trans_m (M := M) hK2K hKuvr hmK2 hmK hm_uvr (by omega)
      have h2vrit := qef_trans_m (M := M) hK2K hKvr_it hmK2 hmK (cs24_hm_iff hmvr hm_it) (by omega)
      have h2it_L : QEFDerives Φ base defs avail (K2.imp ((sL.iteForm vL vR).iff vL)) _ :=
        cs24_qef_ite_equiv true (M := M) hK2L hmK2 hmsL hmvL hmvR (by omega)
      have h2vrL := cs24_qef_iff_trans_under (M := M) h2vrit h2it_L hmK2 hmvr hm_it hmvL (by omega)
      have h2_tri : QEFDerives Φ base defs avail (K2.imp (vL.iff vR)) (coL + coR + 120 * (schemaMaxTree * M)) := by
        rcases cs24_irmResolve_tri (u := u) hdok with ⟨htτ, htξ | htσ⟩ | ⟨b, hb, htξ, htσ⟩
        · rw [show (irmLookup (irmBoolAnnot τ) u).or (irmLookup ξ u) = none by simp [htτ, htξ]] at hokL
          dsimp only [annoBoolPForm] at hokL
          have h2n := qef_trans_m (M := M) h2H hokL hmK2 hmH (cs24_hm_neg hmsL) (by rw [formSize_neg]; omega)
          exact (qef_exf_m (M := M) hK2L h2n hmK2 hmsL (cs24_hm_iff hmvL hmvR)
            (by rw [formSize_iff]; omega)).mono (fun _ hx => hx) (by omega)
        · rw [show (irmLookup (irmBoolAnnot τ) u).or (irmLookup σ u) = none by simp [htτ, htσ]] at hokR
          dsimp only [annoBoolPForm] at hokR
          have h2n := qef_trans_m (M := M) h2H hokR hmK2 hmH (cs24_hm_neg hmsR) (by rw [formSize_neg]; omega)
          exact (qef_exf_m (M := M) h2R h2n hmK2 hmsR (cs24_hm_iff hmvL hmvR)
            (by rw [formSize_iff]; omega)).mono (fun _ hx => hx) (by omega)
        · rw [show (irmLookup (irmBoolAnnot τ) u).or (irmLookup ξ u) = some (ldPolOfBool b) by simp [hb, htξ]] at hokL
          rw [show (irmLookup (irmBoolAnnot τ) u).or (irmLookup σ u) = some (ldPolOfBool b) by simp [hb, htσ]] at hokR
          have hbvL := qef_anno_ldBool_m (M := M) (qef_trans_m (M := M) h2H hokL hmK2 hmH
            (cs24_maxVar_annoBool _ hmsL hmvL) (by have := cs24_formSize_annoBool sL vL (some (ldPolOfBool b)); omega))
            hmK2 hmsL hmvL (by omega)
          have hbvR := qef_anno_ldBool_m (M := M) (qef_trans_m (M := M) h2H hokR hmK2 hmH
            (cs24_maxVar_annoBool _ hmsR hmvR) (by have := cs24_formSize_annoBool sR vR (some (ldPolOfBool b)); omega))
            hmK2 hmsR hmvR (by omega)
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at hbvL hbvR
            exact (cs24_qef_iff_of_both_neg (M := M) hbvL hbvR hmK2 hmvL hmvR (by omega)).mono
              (fun _ hx => hx) (by omega)
          · simp only [↓reduceIte] at hbvL hbvR
            exact (cs24_qef_iff_of_both (M := M) hbvL hbvR hmK2 hmvL hmvR (by omega)).mono
              (fun _ hx => hx) (by omega)
      have h2vrR := cs24_qef_iff_trans_under (M := M) h2vrL h2_tri hmK2 hmvr hmvL hmvR (by omega)
      have h2uvR := cs24_qef_iff_trans_under (M := M) h2uvr h2vrR hmK2 hmu hmvr hmvR (by omega)
      exact (qef_cur_m (M := M) h2uvR hmK hmsL hm_uvR (by omega)).mono (fun _ hx => hx) (by omega)
    have h_case := qef_case_m (M := M) h_sL h_nsL hmK hmsL hm_uvR (by omega)
    exact (qef_cur_m (M := M) h_case hmH hmsR hm_uvR (by omega)).mono (fun _ hx => hx) (by omega)

/-- Under `H → ¬sL` (or `¬sR`), `(sL ∨ sR) ↔ sR` (or `sL`). -/
private theorem cs24_qef_or_iff (isRight : Bool) {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H sL sR : PForm} {cns M : Nat} (hns : QEFDerives Φ base defs avail (H.imp (if isRight then sL else sR).neg) cns)
    (hmH : H.maxVarSucc ≤ base + defs.length) (hmsL : sL.maxVarSucc ≤ base + defs.length)
    (hmsR : sR.maxVarSucc ≤ base + defs.length) (hM : H.formSize + 2 * sL.formSize + 2 * sR.formSize + 30 ≤ M) :
    QEFDerives Φ base defs avail (H.imp ((sL.or sR).iff (if isRight then sR else sL)))
      (2 * cns + 80 * (schemaMaxTree * M)) := by
  have hmo : (sL.or sR).maxVarSucc ≤ base + defs.length := cs24_hm_or hmsL hmsR
  have hso : (sL.or sR).formSize = sL.formSize + sR.formSize + 3 := formSize_or sL sR
  have hmnL : sL.neg.maxVarSucc ≤ base + defs.length := cs24_hm_neg hmsL
  have hsnL : sL.neg.formSize = sL.formSize + 2 := formSize_neg sL
  have hmnR : sR.neg.maxVarSucc ≤ base + defs.length := cs24_hm_neg hmsR
  have hsnR : sR.neg.formSize = sR.formSize + 2 := formSize_neg sR
  cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte] at hns ⊢
  · have hmK1 : (sL.and H).maxVarSucc ≤ base + defs.length := cs24_hm_and hmsL hmH
    have hsK1 : (sL.and H).formSize = sL.formSize + H.formSize + 5 := formSize_and sL H
    obtain ⟨hK1L, _⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs) (avail := avail) sL H (sL.and H)
      (M := M) rfl hmsL hmH (by omega)
    have h_mpr := qef_cur_m (M := M) (qef_or_l_m (M := M) hK1L hmK1 hmsL hmsR (by omega)) hmH hmsL hmo (by omega)
    have hmK2 : ((sL.or sR).and H).maxVarSucc ≤ base + defs.length := cs24_hm_and hmo hmH
    have hsK2 : ((sL.or sR).and H).formSize = (sL.or sR).formSize + H.formSize + 5 := formSize_and (sL.or sR) H
    obtain ⟨hK2o, hK2H⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs) (avail := avail)
      (sL.or sR) H ((sL.or sR).and H) (M := M) rfl hmo hmH (by omega)
    have hK2or : QEFDerives Φ base defs avail (((sL.or sR).and H).imp (sL.neg.imp sR)) (5 * (schemaMaxTree * M)) := hK2o
    have hK2nn := qef_contra_m (M := M) hK2or (qef_trans_m (M := M) hK2H hns hmK2 hmH hmnR (by omega))
      hmK2 hmnL hmsR (by omega)
    have hK2L := (qef_dne_under hK2nn hmK2 hmsL).mono (fun _ hx => hx)
      (Nat.add_le_add_left (Nat.mul_le_mul_left 5 (cs24_sch_mul_le (b := M) (by omega))) _)
    exact (qef_iff_i_m (M := M) (qef_cur_m (M := M) hK2L hmH hmo hmsL (by omega)) h_mpr hmH hmo hmsL
      (by simp only [PForm.formSize]; omega)).mono (fun _ hx => hx) (by omega)
  · have hmK1 : (sR.and H).maxVarSucc ≤ base + defs.length := cs24_hm_and hmsR hmH
    have hsK1 : (sR.and H).formSize = sR.formSize + H.formSize + 5 := formSize_and sR H
    obtain ⟨hK1R, _⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs) (avail := avail) sR H (sR.and H)
      (M := M) rfl hmsR hmH (by omega)
    have h_mpr := qef_cur_m (M := M) (qef_or_r_m (M := M) hK1R hmK1 hmsL hmsR (by omega)) hmH hmsR hmo (by omega)
    have hmK2 : ((sL.or sR).and H).maxVarSucc ≤ base + defs.length := cs24_hm_and hmo hmH
    have hsK2 : ((sL.or sR).and H).formSize = (sL.or sR).formSize + H.formSize + 5 := formSize_and (sL.or sR) H
    obtain ⟨hK2o, hK2H⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs) (avail := avail)
      (sL.or sR) H ((sL.or sR).and H) (M := M) rfl hmo hmH (by omega)
    have hK2or : QEFDerives Φ base defs avail (((sL.or sR).and H).imp (sL.neg.imp sR)) (5 * (schemaMaxTree * M)) := hK2o
    have hK2_mp := qef_mp_m (M := M) hK2or (qef_trans_m (M := M) hK2H hns hmK2 hmH hmnL (by omega))
      hmK2 hmnL hmsR (by omega)
    exact (qef_iff_i_m (M := M) (qef_cur_m (M := M) hK2_mp hmH hmo hmsR (by omega)) h_mpr hmH hmo hmsR
      (by simp only [PForm.formSize]; omega)).mono (fun _ hx => hx) (by omega)

/-- Shared merge tail when an external extension `q` forces `s_cur` false and `s_ext` witnesses `(s_res, v_res)`. -/
private theorem cs24_qef_annoBool_of_merge_ext {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H s_res v_res s_cur v_cur s_ext v_ext : PForm} {a : Option LDPol} (q : LDPol) {c_sr c_vr c_ex c_nc M : Nat}
    (hs_res : QEFDerives Φ base defs avail (H.imp s_res) c_sr)
    (hv_res : QEFDerives Φ base defs avail (H.imp (v_res.iff v_ext)) c_vr)
    (hok_ext : QEFDerives Φ base defs avail (H.imp (annoBoolPForm s_ext v_ext (some q))) c_ex)
    (hns_cur : QEFDerives Φ base defs avail (H.imp s_cur.neg) c_nc) (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmsr : s_res.maxVarSucc ≤ base + defs.length) (hmvr : v_res.maxVarSucc ≤ base + defs.length)
    (hmsc : s_cur.maxVarSucc ≤ base + defs.length) (hmvc : v_cur.maxVarSucc ≤ base + defs.length)
    (hmse : s_ext.maxVarSucc ≤ base + defs.length) (hmve : v_ext.maxVarSucc ≤ base + defs.length)
    (hssr : s_res.formSize ≤ 16) (hsvr : v_res.formSize ≤ 16) (hssc : s_cur.formSize ≤ 16)
    (hsvc : v_cur.formSize ≤ 16) (hsse : s_ext.formSize ≤ 16) (hsve : v_ext.formSize ≤ 16)
    (hM : H.formSize + 350 ≤ M) :
    QEFDerives Φ base defs avail
      (H.imp ((annoBoolPForm s_cur v_cur a).imp (annoBoolPForm s_res v_res (a.or (some q)))))
      (c_sr + 2 * c_vr + c_ex + c_nc + 200 * (schemaMaxTree * M)) := by
  let A := annoBoolPForm s_cur v_cur a; let K := A.and H
  have hmA : A.maxVarSucc ≤ base + defs.length := cs24_maxVar_annoBool a hmsc hmvc
  have hmK : K.maxVarSucc ≤ base + defs.length := cs24_hm_and hmA hmH
  have hsA : A.formSize ≤ s_cur.formSize + v_cur.formSize + 10 := cs24_formSize_annoBool s_cur v_cur a
  have hsK : K.formSize = A.formSize + H.formSize + 5 := formSize_and A H
  obtain ⟨hKA, hKH⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs) (avail := avail)
    A H K (M := M) rfl hmA hmH (by omega)
  cases a with
  | none =>
      have hmBE := cs24_maxVar_annoBool (some q) hmse hmve
      have hsBE : (annoBoolPForm s_ext v_ext (some q)).formSize ≤ s_ext.formSize + v_ext.formSize + 10 :=
        cs24_formSize_annoBool s_ext v_ext (some q)
      have hmBR := cs24_maxVar_annoBool (some q) hmsr hmvr
      have hsBR : (annoBoolPForm s_res v_res (some q)).formSize ≤ s_res.formSize + v_res.formSize + 10 :=
        cs24_formSize_annoBool s_res v_res (some q)
      have hK_AB := cs24_qef_annoBool_of_true (M := M) q (qef_trans_m (M := M) hKH hs_res hmK hmH hmsr (by omega))
        (cs24_qef_iff_symm_under (M := M) (qef_trans_m (M := M) hKH hv_res hmK hmH (cs24_hm_iff hmvr hmve)
          (by rw [formSize_iff]; omega)) hmK hmvr hmve (by omega))
        hmK hmse hmve hmsr hmvr hsse hsve hssr hsvr (by omega)
      have hKB := qef_mp_m (M := M) hK_AB (qef_trans_m (M := M) hKH hok_ext hmK hmH hmBE (by omega))
        hmK hmBE hmBR (by omega)
      exact (qef_cur_m (M := M) hKB hmH hmA hmBR (by omega)).mono (fun _ hx => hx) (by omega)
  | some p =>
      let BR := annoBoolPForm s_res v_res (some p)
      have hmBR : BR.maxVarSucc ≤ base + defs.length := cs24_maxVar_annoBool (some p) hmsr hmvr
      have hsBR : BR.formSize ≤ s_res.formSize + v_res.formSize + 10 := cs24_formSize_annoBool s_res v_res (some p)
      have hKB := qef_exf_m (M := M) (qef_anno_some_s_m (M := M) hKA hmK hmsc hmvc (by omega))
        (qef_trans_m (M := M) hKH hns_cur hmK hmH (cs24_hm_neg hmsc) (by rw [formSize_neg]; omega))
        hmK hmsc hmBR (by omega)
      exact (qef_cur_m (M := M) hKB hmH hmA hmBR (by omega)).mono (fun _ hx => hx) (by omega)

private theorem cs24_qef_annoBool_of_merge_both {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H s_res v_res s_cur v_cur : PForm} {a : Option LDPol} {c_sr c_vr c_sc M : Nat}
    (hs_res : QEFDerives Φ base defs avail (H.imp s_res) c_sr)
    (hv_res : QEFDerives Φ base defs avail (H.imp (v_res.iff v_cur)) c_vr)
    (hs_cur : QEFDerives Φ base defs avail (H.imp s_cur) c_sc) (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmsr : s_res.maxVarSucc ≤ base + defs.length) (hmvr : v_res.maxVarSucc ≤ base + defs.length)
    (hmsc : s_cur.maxVarSucc ≤ base + defs.length) (hmvc : v_cur.maxVarSucc ≤ base + defs.length)
    (hssr : s_res.formSize ≤ 16) (hsvr : v_res.formSize ≤ 16) (hssc : s_cur.formSize ≤ 16)
    (hsvc : v_cur.formSize ≤ 16) (hM : H.formSize + 350 ≤ M) :
    QEFDerives Φ base defs avail (H.imp ((annoBoolPForm s_cur v_cur a).imp (annoBoolPForm s_res v_res a)))
      (c_sr + 2 * c_vr + c_sc + 200 * (schemaMaxTree * M)) := by
  let A := annoBoolPForm s_cur v_cur a; let K := A.and H
  have hmA : A.maxVarSucc ≤ base + defs.length := cs24_maxVar_annoBool a hmsc hmvc
  have hmK : K.maxVarSucc ≤ base + defs.length := cs24_hm_and hmA hmH
  have hsA : A.formSize ≤ s_cur.formSize + v_cur.formSize + 10 := cs24_formSize_annoBool s_cur v_cur a
  have hsK : K.formSize = A.formSize + H.formSize + 5 := formSize_and A H
  obtain ⟨hKA, hKH⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs) (avail := avail)
    A H K (M := M) rfl hmA hmH (by omega)
  have hmB := cs24_maxVar_annoBool a hmsr hmvr
  have hsB : (annoBoolPForm s_res v_res a).formSize ≤ s_res.formSize + v_res.formSize + 10 :=
    cs24_formSize_annoBool s_res v_res a
  cases a with
  | none =>
      have hKns : QEFDerives Φ base defs avail (K.imp s_cur.neg) (5 * (schemaMaxTree * M)) := hKA
      have hKB := qef_exf_m (M := M) (qef_trans_m (M := M) hKH hs_cur hmK hmH hmsc (by omega))
        hKns hmK hmsc hmB (by omega)
      exact (qef_cur_m (M := M) hKB hmH hmA hmB (by omega)).mono (fun _ hx => hx) (by omega)
  | some p =>
      have hK_AB : QEFDerives Φ base defs avail (K.imp (A.imp (annoBoolPForm s_res v_res (some p)))) _ :=
        cs24_qef_annoBool_of_true (M := M) p (qef_trans_m (M := M) hKH hs_res hmK hmH hmsr (by omega))
          (cs24_qef_iff_symm_under (M := M) (qef_trans_m (M := M) hKH hv_res hmK hmH (cs24_hm_iff hmvr hmvc)
            (by rw [formSize_iff]; omega)) hmK hmvr hmvc (by omega))
          hmK hmsc hmvc hmsr hmvr hssc hsvc hssr hsvr (by omega)
      have hKB := qef_mp_m (M := M) hK_AB hKA hmK hmA hmB (by omega)
      exact (qef_cur_m (M := M) hKB hmH hmA hmB (by omega)).mono (fun _ hx => hx) (by omega)

/-- Left/right merge transport of `annoBoolPForm` along `s_res ↔ sL ∨ sR` and `v_res ↔ ite sL vL vR`. -/
private theorem cs24_qef_annoBool_of_merge_core (isR : Bool) {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H s_res v_res sL vL sR vR : PForm} {P : Prefix} {v u : Nat} {τ : List (Nat × Bool)}
    {ξ σ : List (Nat × LDPol)} {a : Option LDPol} {cs cv coL coR M : Nat}
    (hdok : irmResolveDomainsOK P v τ ξ σ = true) (hs : QEFDerives Φ base defs avail (H.imp (s_res.iff (sL.or sR))) cs)
    (hv : QEFDerives Φ base defs avail (H.imp (v_res.iff (sL.iteForm vL vR))) cv)
    (hokL : QEFDerives Φ base defs avail
      (H.imp (annoBoolPForm sL vL ((irmLookup (irmBoolAnnot τ) u).or (irmLookup ξ u)))) coL)
    (hokR : QEFDerives Φ base defs avail
      (H.imp (annoBoolPForm sR vR ((irmLookup (irmBoolAnnot τ) u).or (irmLookup σ u)))) coR)
    (hmH : H.maxVarSucc ≤ base + defs.length) (hmsr : s_res.maxVarSucc ≤ base + defs.length)
    (hmvr : v_res.maxVarSucc ≤ base + defs.length) (hmsL : sL.maxVarSucc ≤ base + defs.length)
    (hmvL : vL.maxVarSucc ≤ base + defs.length) (hmsR : sR.maxVarSucc ≤ base + defs.length)
    (hmvR : vR.maxVarSucc ≤ base + defs.length)
    (hssr : s_res.formSize ≤ 16) (hsvr : v_res.formSize ≤ 16) (hssL : sL.formSize ≤ 16) (hsvL : vL.formSize ≤ 16)
    (hssR : sR.formSize ≤ 16) (hsvR : vR.formSize ≤ 16) (hM : H.formSize + 350 ≤ M) :
    QEFDerives Φ base defs avail
      (H.imp ((annoBoolPForm (if isR then sR else sL) (if isR then vR else vL) a).imp
        (annoBoolPForm s_res v_res (a.or (irmLookup (if isR then ξ else σ) u)))))
      (4 * cs + 8 * cv + 32 * coL + 32 * coR + 2800 * (schemaMaxTree * M)) := by
  have hm_or := cs24_hm_or hmsL hmsR; have hm_it := cs24_hm_ite hmsL hmvL hmvR
  have hs_or : (sL.or sR).formSize = sL.formSize + sR.formSize + 3 := formSize_or sL sR
  have hs_it := cs24_formSize_ite sL vL vR
  have hs_ssr : (s_res.iff (sL.or sR)).formSize ≤ 120 := by rw [formSize_iff]; omega
  have hs_vrit : (v_res.iff (sL.iteForm vL vR)).formSize ≤ 200 := by rw [formSize_iff]; omega
  have hmB := cs24_maxVar_annoBool a hmsr hmvr
  have hsB : (annoBoolPForm s_res v_res a).formSize ≤ s_res.formSize + v_res.formSize + 10 :=
    cs24_formSize_annoBool s_res v_res a
  have h_none_gen : ∀ {sA vA sO : PForm} {coO : Nat},
      sA.maxVarSucc ≤ base + defs.length → vA.maxVarSucc ≤ base + defs.length →
      sO.maxVarSucc ≤ base + defs.length → sA.formSize ≤ 16 → vA.formSize ≤ 16 → sO.formSize ≤ 16 →
      QEFDerives Φ base defs avail (H.imp sO.neg) coO →
      (∀ {K2 : PForm}, K2.maxVarSucc ≤ base + defs.length → K2.formSize ≤ H.formSize + 150 →
        QEFDerives Φ base defs avail (K2.imp sO.neg) (30 * (schemaMaxTree * M)) →
        QEFDerives Φ base defs avail (K2.imp ((sL.or sR).iff sA)) (140 * (schemaMaxTree * M))) →
      (∀ {K2 : PForm}, K2.maxVarSucc ≤ base + defs.length → K2.formSize ≤ H.formSize + 150 →
        QEFDerives Φ base defs avail (K2.imp sO.neg) (30 * (schemaMaxTree * M)) →
        QEFDerives Φ base defs avail (K2.imp sA) (30 * (schemaMaxTree * M)) →
        QEFDerives Φ base defs avail (K2.imp ((sL.iteForm vL vR).iff vA)) (140 * (schemaMaxTree * M))) →
      QEFDerives Φ base defs avail (H.imp ((annoBoolPForm sA vA a).imp (annoBoolPForm s_res v_res a)))
        (2 * cs + 4 * cv + coO + 1950 * (schemaMaxTree * M)) := by
    intro sA vA sO coO hmsA hmvA hmsO hssA hsvA hssO hokO hor hit; let A := annoBoolPForm sA vA a; let K := A.and H
    have hmA : A.maxVarSucc ≤ base + defs.length := cs24_maxVar_annoBool a hmsA hmvA
    have hmK : K.maxVarSucc ≤ base + defs.length := cs24_hm_and hmA hmH
    have hsA : A.formSize ≤ sA.formSize + vA.formSize + 10 := cs24_formSize_annoBool sA vA a
    have hsK : K.formSize = A.formSize + H.formSize + 5 := formSize_and A H
    have hsK_u : (A.and H).formSize = A.formSize + H.formSize + 5 := hsK
    obtain ⟨hKA, hKH⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs) (avail := avail)
      A H K (M := M) rfl hmA hmH (by omega)
    have h_sO : QEFDerives Φ base defs avail (K.imp (sO.imp (annoBoolPForm s_res v_res a)))
        (coO + 50 * (schemaMaxTree * M)) := by
      have hmK1 := cs24_hm_and hmsO hmK
      have hsK1 : (sO.and K).formSize = sO.formSize + K.formSize + 5 := formSize_and sO K
      obtain ⟨hK1O, hK1K⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs) (avail := avail)
        sO K (sO.and K) (M := M) rfl hmsO hmK (by omega)
      have h1nsO := qef_trans_m (M := M) (qef_trans_m (M := M) hK1K hKH hmK1 hmK hmH (by omega)) hokO hmK1 hmH
        (cs24_hm_neg hmsO) (by rw [formSize_neg]; omega)
      exact (qef_cur_m (M := M) (qef_exf_m (M := M) hK1O h1nsO hmK1 hmsO hmB (by omega))
        hmK hmsO hmB (by omega)).mono (fun _ hx => hx) (by omega)
    have h_nsO : QEFDerives Φ base defs avail (K.imp (sO.neg.imp (annoBoolPForm s_res v_res a)))
        (2 * cs + 4 * cv + 1850 * (schemaMaxTree * M)) := by
      let K2 := sO.neg.and K; have hmsn := cs24_hm_neg hmsO; have hmK2 := cs24_hm_and hmsn hmK
      have hssn : sO.neg.formSize = sO.formSize + 2 := formSize_neg sO
      have hsK2 : K2.formSize = sO.neg.formSize + K.formSize + 5 := formSize_and sO.neg K
      obtain ⟨hK2n, hK2K⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs) (avail := avail)
        sO.neg K K2 (M := M) rfl hmsn hmK (by omega)
      have h2H := qef_trans_m (M := M) hK2K hKH hmK2 hmK hmH (by omega)
      have h2A := qef_trans_m (M := M) hK2K hKA hmK2 hmK hmA (by omega)
      have h2s_or : QEFDerives Φ base defs avail (K2.imp ((sL.or sR).iff sA)) (140 * (schemaMaxTree * M)) :=
        hor hmK2 (by omega) (hK2n.mono (fun _ hx => hx) (by omega))
      have h2s := cs24_qef_iff_trans_under (M := M) (qef_trans_m (M := M) h2H hs hmK2 hmH
        (cs24_hm_iff hmsr hm_or) (by rw [formSize_iff]; omega)) h2s_or hmK2 hmsr hm_or hmsA (by omega)
      have h2B : QEFDerives Φ base defs avail (K2.imp (annoBoolPForm s_res v_res a))
          (2 * cs + 4 * cv + 1800 * (schemaMaxTree * M)) := by
        cases a with
        | none =>
            have h2nsA : QEFDerives Φ base defs avail (K2.imp sA.neg) (13 * (schemaMaxTree * M)) :=
              h2A.mono (fun _ hx => hx) (by omega)
            exact (qef_contra_m (M := M) (qef_iff_mp_m (M := M) h2s hmK2 hmsr hmsA (by omega))
              h2nsA hmK2 hmsr hmsA (by omega)).mono (fun _ hx => hx) (by omega)
        | some p =>
            have h2sA := qef_anno_some_s_m (M := M) h2A hmK2 hmsA hmvA (by omega)
            have h2sr := qef_mp_m (M := M) (qef_iff_mpr_m (M := M) h2s hmK2 hmsr hmsA (by omega))
              h2sA hmK2 hmsA hmsr (by omega)
            have h2it : QEFDerives Φ base defs avail (K2.imp ((sL.iteForm vL vR).iff vA)) _ :=
              hit hmK2 (by omega) (hK2n.mono (fun _ hx => hx) (by omega)) (h2sA.mono (fun _ hx => hx) (by omega))
            have h2v := cs24_qef_iff_trans_under (M := M) (qef_trans_m (M := M) h2H hv hmK2 hmH
              (cs24_hm_iff hmvr hm_it) (by rw [formSize_iff]; omega)) h2it hmK2 hmvr hm_it hmvA (by omega)
            have h2AB' : QEFDerives Φ base defs avail (K2.imp (A.imp (annoBoolPForm s_res v_res (some p)))) _ :=
              cs24_qef_annoBool_of_true (M := M) p h2sr
                (cs24_qef_iff_symm_under (M := M) h2v hmK2 hmvr hmvA (by omega))
                hmK2 hmsA hmvA hmsr hmvr hssA hsvA hssr hsvr (by omega)
            exact (qef_mp_m (M := M) h2AB' h2A hmK2 hmA hmB (by omega)).mono (fun _ hx => hx) (by omega)
      exact (qef_cur_m (M := M) h2B hmK hmsn hmB (by omega)).mono (fun _ hx => hx) (by omega)
    exact (qef_cur_m (M := M) (qef_case_m (M := M) h_sO h_nsO hmK hmsO hmB (by omega))
      hmH hmA hmB (by omega)).mono (fun _ hx => hx) (by omega)
  cases isR
  · simp only [Bool.false_eq_true, ↓reduceIte]; let A := annoBoolPForm sL vL a
    have h_none : irmLookup (irmBoolAnnot τ) u = none → irmLookup σ u = none →
        QEFDerives Φ base defs avail (H.imp (A.imp (annoBoolPForm s_res v_res a)))
          (4 * cs + 8 * cv + 32 * coL + 32 * coR + 2800 * (schemaMaxTree * M)) := fun htτ htσ => by
      have hokR' := hokR; rw [show (irmLookup (irmBoolAnnot τ) u).or (irmLookup σ u) = none by simp [htτ, htσ]] at hokR'
      dsimp only [annoBoolPForm] at hokR'
      exact (h_none_gen hmsL hmvL hmsR hssL hsvL hssR hokR'
        (fun hm _ hn => (cs24_qef_or_iff false (M := M) hn hm hmsL hmsR (by omega)).mono (fun _ hx => hx) (by omega))
        (fun hm _ _ hsA => (cs24_qef_ite_equiv true (M := M) hsA hm hmsL hmvL hmvR (by omega)).mono
          (fun _ hx => hx) (by omega))).mono (fun _ hx => hx) (by omega)
    rcases cs24_irmResolve_tri (u := u) hdok with ⟨htτ, htξ | htσ⟩ | ⟨b, hb, htξ, htσ⟩
    · cases hσ : irmLookup σ u with
      | none => cases a <;> exact h_none htτ hσ
      | some q =>
          have hokL' := hokL; have hokR' := hokR
          rw [show (irmLookup (irmBoolAnnot τ) u).or (irmLookup ξ u) = none by simp [htτ, htξ]] at hokL'
          rw [show (irmLookup (irmBoolAnnot τ) u).or (irmLookup σ u) = some q by simp [htτ, hσ]] at hokR'
          dsimp only [annoBoolPForm] at hokL'
          have hsR_t := qef_anno_some_s_m (M := M) hokR' hmH hmsR hmvR (by omega)
          have h_sr := qef_mp_m (M := M) (qef_iff_mpr_m (M := M) hs hmH hmsr hm_or (by omega))
            (qef_or_r_m (M := M) hsR_t hmH hmsL hmsR (by omega)) hmH hm_or hmsr (by omega)
          have h_itR : QEFDerives Φ base defs avail (H.imp ((sL.iteForm vL vR).iff vR)) _ :=
            cs24_qef_ite_equiv false (M := M) hokL' hmH hmsL hmvL hmvR (by omega)
          have h_vr := cs24_qef_iff_trans_under (M := M) hv h_itR hmH hmvr hm_it hmvR (by omega)
          exact (cs24_qef_annoBool_of_merge_ext (a := a) q h_sr h_vr hokR' hokL'
            hmH hmsr hmvr hmsL hmvL hmsR hmvR hssr hsvr hssL hsvL hssR hsvR hM).mono (fun _ hx => hx) (by omega)
    · rw [htσ]; cases a <;> exact h_none htτ htσ
    · rw [htσ]; have hokL' := hokL
      rw [show (irmLookup (irmBoolAnnot τ) u).or (irmLookup ξ u) = some (ldPolOfBool b) by simp [hb, htξ]] at hokL'
      have hsL_t := qef_anno_some_s_m (M := M) hokL' hmH hmsL hmvL (by omega)
      have h_sr := qef_mp_m (M := M) (qef_iff_mpr_m (M := M) hs hmH hmsr hm_or (by omega))
        (qef_or_l_m (M := M) hsL_t hmH hmsL hmsR (by omega)) hmH hm_or hmsr (by omega)
      have h_itL : QEFDerives Φ base defs avail (H.imp ((sL.iteForm vL vR).iff vL)) _ :=
        cs24_qef_ite_equiv true (M := M) hsL_t hmH hmsL hmvL hmvR (by omega)
      have h_vL := cs24_qef_iff_trans_under (M := M) hv h_itL hmH hmvr hm_it hmvL (by omega)
      cases a <;> exact (cs24_qef_annoBool_of_merge_both h_sr h_vL hsL_t hmH hmsr hmvr hmsL hmvL
        hssr hsvr hssL hsvL hM).mono (fun _ hx => hx) (by omega)
  · simp only [↓reduceIte]; let A := annoBoolPForm sR vR a
    have h_none : irmLookup (irmBoolAnnot τ) u = none → irmLookup ξ u = none →
        QEFDerives Φ base defs avail (H.imp (A.imp (annoBoolPForm s_res v_res a)))
          (4 * cs + 8 * cv + 32 * coL + 32 * coR + 2800 * (schemaMaxTree * M)) := fun htτ htξ => by
      have hokL' := hokL; rw [show (irmLookup (irmBoolAnnot τ) u).or (irmLookup ξ u) = none by simp [htτ, htξ]] at hokL'
      dsimp only [annoBoolPForm] at hokL'
      exact (h_none_gen hmsR hmvR hmsL hssR hsvR hssL hokL'
        (fun hm _ hn => (cs24_qef_or_iff true (M := M) hn hm hmsL hmsR (by omega)).mono (fun _ hx => hx) (by omega))
        (fun hm _ hnO _ => (cs24_qef_ite_equiv false (M := M) hnO hm hmsL hmvL hmvR (by omega)).mono
          (fun _ hx => hx) (by omega))).mono (fun _ hx => hx) (by omega)
    rcases cs24_irmResolve_tri (u := u) hdok with ⟨htτ, htξ | htσ⟩ | ⟨b, hb, htξ, htσ⟩
    · rw [htξ]; cases a <;> exact h_none htτ htξ
    · cases hξ : irmLookup ξ u with
      | none => cases a <;> exact h_none htτ hξ
      | some q =>
          have hokL' := hokL; have hokR' := hokR
          rw [show (irmLookup (irmBoolAnnot τ) u).or (irmLookup ξ u) = some q by simp [htτ, hξ]] at hokL'
          rw [show (irmLookup (irmBoolAnnot τ) u).or (irmLookup σ u) = none by simp [htτ, htσ]] at hokR'
          dsimp only [annoBoolPForm] at hokR'
          have hsL_true := qef_anno_some_s_m (M := M) hokL' hmH hmsL hmvL (by omega)
          have h_sr := qef_mp_m (M := M) (qef_iff_mpr_m (M := M) hs hmH hmsr hm_or (by omega))
            (qef_or_l_m (M := M) hsL_true hmH hmsL hmsR (by omega)) hmH hm_or hmsr (by omega)
          have h_itL : QEFDerives Φ base defs avail (H.imp ((sL.iteForm vL vR).iff vL)) _ :=
            cs24_qef_ite_equiv true (M := M) hsL_true hmH hmsL hmvL hmvR (by omega)
          have h_vr := cs24_qef_iff_trans_under (M := M) hv h_itL hmH hmvr hm_it hmvL (by omega)
          exact (cs24_qef_annoBool_of_merge_ext (a := a) q h_sr h_vr hokL' hokR'
            hmH hmsr hmvr hmsR hmvR hmsL hmvL hssr hsvr hssR hsvR hssL hsvL hM).mono (fun _ hx => hx) (by omega)
    · rw [htξ]; have hokL' := hokL; have hokR' := hokR
      rw [show (irmLookup (irmBoolAnnot τ) u).or (irmLookup ξ u) = some (ldPolOfBool b) by simp [hb, htξ]] at hokL'
      rw [show (irmLookup (irmBoolAnnot τ) u).or (irmLookup σ u) = some (ldPolOfBool b) by simp [hb, htσ]] at hokR'
      have hsL_t := qef_anno_some_s_m (M := M) hokL' hmH hmsL hmvL (by omega)
      have hsR_t := qef_anno_some_s_m (M := M) hokR' hmH hmsR hmvR (by omega)
      have hbvL := qef_anno_ldBool_m (M := M) hokL' hmH hmsL hmvL (by omega)
      have hbvR := qef_anno_ldBool_m (M := M) hokR' hmH hmsR hmvR (by omega)
      have hvLR : QEFDerives Φ base defs avail (H.imp (vL.iff vR)) (coL + coR + 120 * (schemaMaxTree * M)) := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hbvL hbvR
          exact (cs24_qef_iff_of_both_neg (M := M) hbvL hbvR hmH hmvL hmvR (by omega)).mono (fun _ hx => hx) (by omega)
        · simp only [↓reduceIte] at hbvL hbvR
          exact (cs24_qef_iff_of_both (M := M) hbvL hbvR hmH hmvL hmvR (by omega)).mono (fun _ hx => hx) (by omega)
      have h_sr := qef_mp_m (M := M) (qef_iff_mpr_m (M := M) hs hmH hmsr hm_or (by omega))
        (qef_or_r_m (M := M) hsR_t hmH hmsL hmsR (by omega)) hmH hm_or hmsr (by omega)
      have h_itL : QEFDerives Φ base defs avail (H.imp ((sL.iteForm vL vR).iff vL)) _ :=
        cs24_qef_ite_equiv true (M := M) hsL_t hmH hmsL hmvL hmvR (by omega)
      have h_vL := cs24_qef_iff_trans_under (M := M) hv h_itL hmH hmvr hm_it hmvL (by omega)
      have h_vR := cs24_qef_iff_trans_under (M := M) h_vL hvLR hmH hmvr hmvL hmvR (by omega)
      cases a <;> exact (cs24_qef_annoBool_of_merge_both h_sr h_vR hsR_t hmH hmsr hmvr hmsR hmvR
        hssr hsvr hssR hsvR hM).mono (fun _ hx => hx) (by omega)

private theorem qef_ite_mpr_m (isT : Bool) {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H c t e : PForm} {c1 c2 M : Nat} (hc : QEFDerives Φ base defs avail (H.imp (cond isT c c.neg)) c1)
    (hb : QEFDerives Φ base defs avail (H.imp (cond isT t e)) c2)
    (hmH : H.maxVarSucc ≤ base + defs.length) (hmc : c.maxVarSucc ≤ base + defs.length)
    (hmt : t.maxVarSucc ≤ base + defs.length) (hme : e.maxVarSucc ≤ base + defs.length)
    (hM : max H.formSize (2 * c.formSize + t.formSize + e.formSize + 15) + 1 ≤ M) :
    QEFDerives Φ base defs avail (H.imp (c.iteForm t e)) (c1 + c2 + 24 * (schemaMaxTree * M)) := by
  cases isT
  · exact cs24_mono_m 24 (qef_ite_mpr_false hc hb hmH hmc hmt hme) hM
  · exact cs24_mono_m 24 (qef_ite_mpr_true hc hb hmH hmc hmt hme) hM

/-- Pivot falsifies `annoPForm Φ v P_L τL` when `¬eq_k ∧ ¬dif_k` holds (`CS24` Lemma 5.6 left lock). -/
theorem qef_res_lockL_neg_anno {Φ : PCNF} {base : Nat} {defs avail : List PForm} {P_L P_R : PolicyVars}
    {v : Nat} (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol)) (H : PForm)
    (hmH : H.maxVarSucc ≤ base + defs.length + (2 + 4 * (univVarsAsc Φ).length)) (hvalid : pefExtValid base defs)
    (hvalid' : pefExtValid base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)))
    (hpL : PolicyValid Φ base defs P_L) (_hv_ex : isExistVar Φ.qprefix v = true)
    (_hdok : irmResolveDomainsOK Φ.qprefix v τ ξ σ = true) {k : Nat} (hk : k ≤ (univVarsAsc Φ).length) :
    let base0 := base + defs.length; let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let τL := irmCanonAnnot Φ.qprefix v (irmBoolAnnot τ ++ ξ); let M := H.formSize + Φ.qprefix.length * 28 + 400
    QEFDerives Φ base defs' avail (H.imp ((PForm.var (resEqVar base0 k)).neg.imp
      ((PForm.var (resDifVar base0 k)).neg.imp (annoPForm Φ v P_L τL).neg)))
      ((k + 1) * ((Φ.qprefix.length + 1) * (900 * (schemaMaxTree * M)))) := by
  intro base0 defs' τL M; let m := (univVarsAsc Φ).length; let qlen := Φ.qprefix.length; let S := schemaMaxTree * M
  have hS_def : schemaMaxTree * M = S := rfl; have hq_def : Φ.qprefix.length = qlen := rfl
  have hlen := resPolicyDefs_length Φ P_L P_R v τ ξ σ base0
  have hmH' : H.maxVarSucc ≤ base + defs'.length := by dsimp only [defs']; rw [List.length_append, hlen]; omega
  have hpL' := hpL.append_right hvalid hvalid'; let A := annoPForm Φ v P_L τL
  have hmA : A.maxVarSucc ≤ base + defs'.length := maxVarSucc_annoPForm_le hpL' v τL
  have hmAn : A.neg.maxVarSucc ≤ base + defs'.length := cs24_hm_neg hmA
  have hsA : A.formSize ≤ qlen * 14 + 3 :=
    Nat.le_trans (formSize_annoPForm_le Φ v P_L τL) (by have := univVarsAsc_length_le Φ; omega)
  have hsAn : A.neg.formSize ≤ qlen * 14 + 5 := by rw [formSize_neg]; omega
  have hm_bot : PForm.bot.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_bot]; exact Nat.zero_le _
  have hs_bot : PForm.bot.formSize = 1 := rfl
  have hm_eqd := cs24_res_eqd_maxVar (Φ := Φ) (base := base) (defs := defs) (P_L := P_L) (P_R := P_R) (v := v) τ ξ σ
  have ctx : ∀ (X Y Z : PForm), Z = X.and Y → X.maxVarSucc ≤ base + defs'.length →
      Y.maxVarSucc ≤ base + defs'.length → Y.formSize + X.formSize + 12 ≤ M →
      QEFDerives Φ base defs' avail (Z.imp X) (5 * S) ∧ QEFDerives Φ base defs' avail (Z.imp Y) (5 * S) :=
    fun X Y Z hZ hmX hmY hM =>
      qef_ctx_m (Φ := Φ) (base := base) (defs := defs') (avail := avail) X Y Z (M := M) hZ hmX hmY hM
  induction k with
  | zero =>
      let e0 := PForm.var (resEqVar base0 0); let d0 := PForm.var (resDifVar base0 0)
      have hme0 := (hm_eqd 0 (by omega)).1; have hmd0 := (hm_eqd 0 (by omega)).2
      have hme0n := cs24_hm_neg hme0; have hmd0n := cs24_hm_neg hmd0
      have hse0 : e0.formSize = 1 := rfl; have hsd0 : d0.formSize = 1 := rfl
      have hse0n : e0.neg.formSize = 3 := rfl; have hsd0n : d0.neg.formSize = 3 := rfl
      let K1 := e0.neg.and H; let K := d0.neg.and K1
      have hmK1 : K1.maxVarSucc ≤ base + defs'.length := cs24_hm_and hme0n hmH'
      have hmK : K.maxVarSucc ≤ base + defs'.length := cs24_hm_and hmd0n hmK1
      have hsK1 : (e0.neg.and H).formSize = H.formSize + 8 := by rw [formSize_and, hse0n]; omega
      have hsK : (d0.neg.and (e0.neg.and H)).formSize = H.formSize + 16 := by rw [formSize_and, hsK1, hsd0n]; omega
      obtain ⟨_, hK_K1⟩ := ctx d0.neg K1 K rfl hmd0n hmK1 (by dsimp only [K1, M, qlen]; omega)
      obtain ⟨hK1_ne0, _⟩ := ctx e0.neg H K1 rfl hme0n hmH' (by dsimp only [M, qlen]; omega)
      have hK_ne0 := qef_trans_m (M := M) hK_K1 hK1_ne0 hmK hmK1 hme0n (by dsimp only [K, K1, M, qlen]; omega)
      have hmK_raw : K.maxVarSucc ≤ base + defs.length + (2 + 4 * m) := by
        change K.maxVarSucc ≤ base + (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0).length at hmK
        rw [List.length_append, hlen] at hmK; omega
      have hK_e0 : QEFDerives Φ base defs' avail (K.imp e0) (14 * S) :=
        (qef_resEqDif_0 (avail := avail) τ ξ σ K hmK_raw hvalid').1.mono (fun _ hx => hx)
          (cs24_sch_k_le 14 14 (K.formSize + 20) M (Nat.le_refl _) (by dsimp only [K, K1, M, qlen]; omega))
      have hK_bot := qef_exf_m (M := M) hK_e0 hK_ne0 hmK hme0 hm_bot (by dsimp only [K, K1, M, qlen]; omega)
      have hK_an := qef_trans_m (M := M) hK_bot ((qef_bot_imp A.neg hmAn).mono (fun _ hx => hx)
        (cs24_sch_mul_le (b := M) (by omega))) hmK hm_bot hmAn (by dsimp only [K, K1, M, qlen]; omega)
      refine (qef_cur_m (M := M) (qef_cur_m (M := M) hK_an hmK1 hmd0n hmAn (by dsimp only [K1, M, qlen]; omega))
        hmH' hme0n (cs24_hm_imp hmd0n hmAn)
        (by simp only [PForm.formSize, hse0n, hsd0n]; dsimp only [M, qlen]; omega)).mono (fun _ hx => hx) (by
          rw [hS_def]; simp only [Nat.zero_add, Nat.one_mul]
          exact Nat.le_trans (by omega : _ ≤ 900 * S) (cs24_le_add_one_mul_pub _ qlen))
  | succ k ih =>
      have hk_lt : k < m := by omega
      have ih1 := ih (by omega)
      let e0 := PForm.var (resEqVar base0 k); let e1 := PForm.var (resEqVar base0 (k + 1))
      let d0 := PForm.var (resDifVar base0 k); let d1 := PForm.var (resDifVar base0 (k + 1))
      have hse0 : e0.formSize = 1 := rfl; have hse1 : e1.formSize = 1 := rfl
      have hsd0 : d0.formSize = 1 := rfl; have hsd1 : d1.formSize = 1 := rfl
      have hse0n : e0.neg.formSize = 3 := rfl; have hse1n : e1.neg.formSize = 3 := rfl
      have hsd0n : d0.neg.formSize = 3 := rfl; have hsd1n : d1.neg.formSize = 3 := rfl
      have hme0 := (hm_eqd k (by omega)).1; have hme1 := (hm_eqd (k + 1) (by omega)).1
      have hmd0 := (hm_eqd k (by omega)).2; have hmd1 := (hm_eqd (k + 1) (by omega)).2
      have hme0n := cs24_hm_neg hme0; have hme1n := cs24_hm_neg hme1
      have hmd0n := cs24_hm_neg hmd0; have hmd1n := cs24_hm_neg hmd1
      let P1 := e0.neg.imp (d0.neg.imp A.neg)
      have hmP1 : P1.maxVarSucc ≤ base + defs'.length := cs24_hm_imp hme0n (cs24_hm_imp hmd0n hmAn)
      have hsP1 : P1.formSize ≤ qlen * 14 + 17 := by simp only [P1, PForm.formSize, hse0n, hsd0n]; omega
      have hsP1u : (e0.neg.imp (d0.neg.imp A.neg)).formSize ≤ qlen * 14 + 17 := hsP1
      let K0 := e1.neg.and H; let K1 := d1.neg.and K0; let K := P1.and K1
      have hmK0 : K0.maxVarSucc ≤ base + defs'.length := cs24_hm_and hme1n hmH'
      have hmK1 : K1.maxVarSucc ≤ base + defs'.length := cs24_hm_and hmd1n hmK0
      have hmK : K.maxVarSucc ≤ base + defs'.length := cs24_hm_and hmP1 hmK1
      have hP1_def : (PForm.var (resEqVar base0 k)).neg.imp
          ((PForm.var (resDifVar base0 k)).neg.imp (annoPForm Φ v P_L τL).neg) = P1 := rfl
      have hsK0 : K0.formSize = H.formSize + 8 := by rw [formSize_and, hse1n]; omega
      have hsK1 : K1.formSize = H.formSize + 16 := by rw [formSize_and, hsK0, hsd1n]; omega
      have hsK0u : (e1.neg.and H).formSize = H.formSize + 8 := hsK0
      have hsK1u : (d1.neg.and (e1.neg.and H)).formSize = H.formSize + 16 := hsK1
      have hsK : K.formSize ≤ H.formSize + qlen * 14 + 38 := by rw [formSize_and]; omega
      obtain ⟨hK_P1, hK_K1⟩ := ctx P1 K1 K rfl hmP1 hmK1 (by dsimp only [M, qlen]; omega)
      obtain ⟨hK1_nd1, hK1_K0⟩ := ctx d1.neg K0 K1 rfl hmd1n hmK0 (by dsimp only [M, qlen]; omega)
      obtain ⟨hK0_ne1, hK0_H⟩ := ctx e1.neg H K0 rfl hme1n hmH' (by dsimp only [M, qlen]; omega)
      have hK_H := qef_trans_m (M := M) hK_K1 (qef_trans_m (M := M) hK1_K0 hK0_H hmK1 hmK0 hmH'
        (by dsimp only [M, qlen]; omega)) hmK hmK1 hmH' (by dsimp only [M, qlen]; omega)
      have hK_ne1 := qef_trans_m (M := M) hK_K1 (qef_trans_m (M := M) hK1_K0 hK0_ne1 hmK1 hmK0 hme1n
        (by dsimp only [M, qlen]; omega)) hmK hmK1 hme1n (by dsimp only [M, qlen]; omega)
      have hK_nd1 := qef_trans_m (M := M) hK_K1 hK1_nd1 hmK hmK1 hmd1n (by dsimp only [M, qlen]; omega)
      have hK1_H := qef_trans_m (M := M) hK1_K0 hK0_H hmK1 hmK0 hmH' (by dsimp only [M, qlen]; omega)
      have hK1_P1 := qef_trans_m (M := M) hK1_H (hP1_def ▸ ih1) hmK1 hmH' hmP1 (by dsimp only [M, qlen]; omega)
      have h_wrap : ∀ {cBody : Nat},
          QEFDerives Φ base defs' avail (K.imp A.neg) ((qlen + 1) * (15 * S) + cBody * S) → cBody ≤ 800 →
          QEFDerives Φ base defs' avail (H.imp (e1.neg.imp (d1.neg.imp A.neg)))
            ((k + 1 + 1) * ((qlen + 1) * (900 * S))) := by
        intro cBody hK_an hcBody
        have hfin := qef_cur_m (M := M) (qef_cur_m (M := M) (qef_mp_m (M := M)
          (qef_cur_m (M := M) hK_an hmK1 hmP1 hmAn (by dsimp only [M]; omega)) hK1_P1 hmK1 hmP1 hmAn
          (by dsimp only [M]; omega)) hmK0 hmd1n hmAn (by dsimp only [M]; omega)) hmH' hme1n
          (cs24_hm_imp hmd1n hmAn) (by simp only [PForm.formSize, hse1n, hsd1n]; dsimp only [M]; omega)
        refine hfin.mono (fun _ hx => hx) ?_; rw [hS_def, hq_def]
        have hstep_b : (cBody + 25) * S ≤ (qlen + 1) * (885 * S) := Nat.le_trans
          (cs24_le_add_one_mul_pub _ qlen) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right S (by omega)))
        have hl : (qlen + 1) * (15 * S) + cBody * S + 2 * S +
            (5 * S + 5 * S + 3 * S + (k + 1) * ((qlen + 1) * (900 * S)) + 3 * S + 3 * S) + 2 * S + 2 * S =
            (k + 1) * ((qlen + 1) * (900 * S)) + ((qlen + 1) * (15 * S) + (cBody + 25) * S) := by ring
        have hr : (k + 1) * ((qlen + 1) * (900 * S)) + ((qlen + 1) * (15 * S) + (qlen + 1) * (885 * S)) =
            (k + 1 + 1) * ((qlen + 1) * (900 * S)) := by ring
        omega
      have hmK0' : K.maxVarSucc ≤ base + defs.length + (2 + 4 * m) := by
        dsimp only [defs'] at hmK; rw [List.length_append, hlen] at hmK; omega
      let u := GetElem.getElem (univVarsAsc Φ) k hk_lt
      by_cases hlt : levelOf Φ.qprefix u < levelOf Φ.qprefix v
      · let okL := annoBoolPForm (PForm.var (P_L.setAt k)) (PForm.var (P_L.valAt k))
          ((irmLookup (irmBoolAnnot τ) u).or (irmLookup ξ u))
        let okR := annoBoolPForm (PForm.var (P_R.setAt k)) (PForm.var (P_R.valAt k))
          ((irmLookup (irmBoolAnnot τ) u).or (irmLookup σ u))
        have hitE : (resStepQuad Φ P_L P_R v τ ξ σ base0 k u).2.2.1 = PForm.iteForm e0 (okL.and okR) PForm.bot := by
          dsimp only [resStepQuad]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
        have hitD : (resStepQuad Φ P_L P_R v τ ξ σ base0 k u).2.2.2 = PForm.iteForm e0 (okL.and okR.neg) d0 := by
          dsimp only [resStepQuad]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
        have hj2 : defs.length + (2 + 4 * k + 2) < defs'.length := by
          dsimp only [defs']; rw [List.length_append, hlen]; omega
        have hm_itE := pefExtValid_getElem_maxVarSucc base defs' hvalid' (defs.length + (2 + 4 * k + 2)) hj2
        have hg_E : defs'[defs.length + (2 + 4 * k + 2)]'hj2 = PForm.iteForm e0 (okL.and okR) PForm.bot := by
          dsimp only [defs']; rw [cs24_getElem_append_add defs _ (by rw [hlen]; omega),
            (resPolicyDefs_getElem_quad Φ P_L P_R v τ ξ σ base0 hk_lt).2.2.1, hitE]
        rw [hg_E, maxVarSucc_iteForm, Nat.max_le, Nat.max_le, maxVarSucc_and, Nat.max_le] at hm_itE
        have hm_okL : okL.maxVarSucc ≤ base + defs'.length := by omega
        have hm_okR : okR.maxVarSucc ≤ base + defs'.length := by omega
        have hm_okRn := cs24_hm_neg hm_okR; have hm_itE' := cs24_hm_ite hme0 (cs24_hm_and hm_okL hm_okR) hm_bot
        have hm_itD' := cs24_hm_ite hme0 (cs24_hm_and hm_okL hm_okRn) hmd0
        have hs_itE : (PForm.iteForm e0 (okL.and okR) PForm.bot).formSize ≤ 140 := by
          rw [← hitE]; exact (resStepQuad_formSize_le Φ P_L P_R v τ ξ σ base0 k _).2.2.1
        have hs_itD : (PForm.iteForm e0 (okL.and okR.neg) d0).formSize ≤ 140 := by
          rw [← hitD]; exact (resStepQuad_formSize_le Φ P_L P_R v τ ξ σ base0 k _).2.2.2
        have hs_okL : okL.formSize ≤ 12 := Nat.le_trans (cs24_formSize_annoBool _ _ _) (by simp [PForm.formSize])
        have hs_okR : okR.formSize ≤ 12 := Nat.le_trans (cs24_formSize_annoBool _ _ _) (by simp [PForm.formSize])
        have hs_okRn : okR.neg.formSize ≤ 14 := by rw [formSize_neg]; omega
        have hs_andE : (okL.and okR).formSize ≤ 30 := by rw [formSize_and]; omega
        have hs_andD : (okL.and okR.neg).formSize ≤ 32 := by rw [formSize_and]; omega
        have h_okL_fs : (annoBoolPForm (PForm.var (P_L.setAt k)) (PForm.var (P_L.valAt k))
            ((irmLookup (irmBoolAnnot τ) u).or (irmLookup ξ u))).formSize ≤ 12 := hs_okL
        have h_okR_fs : (annoBoolPForm (PForm.var (P_R.setAt k)) (PForm.var (P_R.valAt k))
            ((irmLookup (irmBoolAnnot τ) u).or (irmLookup σ u))).formSize ≤ 12 := hs_okR
        have hq := qef_resQuad_iff (avail := avail) τ ξ σ K hmK0' hvalid' hk_lt
        have hqE : QEFDerives Φ base defs' avail (K.imp (e1.iff (PForm.iteForm e0 (okL.and okR) PForm.bot))) (3 * S) :=
          (hitE ▸ hq.2.2.1).mono (fun _ hx => hx)
            (cs24_sch_k_le 3 3 (K.formSize + 300) M (Nat.le_refl _) (by dsimp only [M, qlen]; omega))
        have hqD : QEFDerives Φ base defs' avail (K.imp (d1.iff (PForm.iteForm e0 (okL.and okR.neg) d0))) (3 * S) :=
          (hitD ▸ hq.2.2.2).mono (fun _ hx => hx)
            (cs24_sch_k_le 3 3 (K.formSize + 300) M (Nat.le_refl _) (by dsimp only [M, qlen]; omega))
        have hb_neg : QEFDerives Φ base defs' avail (K.imp (e0.neg.imp A.neg)) (190 * S) := by
          let K2 := e0.neg.and K; have hmK2 := cs24_hm_and hme0n hmK
          have hsK2 : K2.formSize ≤ H.formSize + qlen * 14 + 46 := by rw [formSize_and, hse0n]; omega
          have hsK2u : (e0.neg.and K).formSize ≤ H.formSize + qlen * 14 + 46 := hsK2
          have hsbF : (cond false e0 e0.neg).formSize = 3 := hse0n
          have hsd0u : (PForm.var (resDifVar base0 k)).formSize = 1 := rfl
          obtain ⟨h2ne0, h2K⟩ := ctx e0.neg K K2 rfl hme0n hmK (by dsimp only [M, qlen]; omega)
          have h2_nd0 : QEFDerives Φ base defs' avail (K2.imp d0.neg) (140 * S) := by
            let K3 := d0.and K2; have hmK3 := cs24_hm_and hmd0 hmK2
            have hsK3 : K3.formSize ≤ H.formSize + qlen * 14 + 52 := by rw [formSize_and, hsd0]; omega
            have hsK3u : (d0.and K2).formSize ≤ H.formSize + qlen * 14 + 52 := hsK3
            have hsK3u2 : (d0.and (e0.neg.and K)).formSize ≤ H.formSize + qlen * 14 + 52 := hsK3
            obtain ⟨h3_d0, h3_2⟩ := ctx d0 K2 K3 rfl hmd0 hmK2 (by dsimp only [M, qlen]; omega)
            have h3_K := qef_trans_m (M := M) h3_2 h2K hmK3 hmK2 hmK (by dsimp only [M, qlen]; omega)
            have h3_it := qef_ite_mpr_m (M := M) false
              (qef_trans_m (M := M) h3_2 h2ne0 hmK3 hmK2 hme0n (by dsimp only [M]; omega))
              h3_d0 hmK3 hme0 (cs24_hm_and hm_okL hm_okRn) hmd0 (by dsimp only [M]; omega)
            have h3_d1 := qef_mp_m (M := M) (qef_iff_mpr_m (M := M) (qef_trans_m (M := M) h3_K hqD hmK3 hmK
              (cs24_hm_iff hmd1 hm_itD') (by rw [formSize_iff]; dsimp only [M]; omega)) hmK3 hmd1 hm_itD'
              (by dsimp only [M]; omega)) h3_it hmK3 hm_itD' hmd1 (by dsimp only [M]; omega)
            have h3_bot := qef_exf_m (M := M) h3_d1 (qef_trans_m (M := M) h3_K hK_nd1 hmK3 hmK hmd1n
              (by dsimp only [M]; omega)) hmK3 hmd1 hm_bot (by dsimp only [M]; omega)
            exact (qef_cur_m (M := M) h3_bot hmK2 hmd0 hm_bot (by dsimp only [M]; omega)).mono
              (fun _ hx => hx) (by rw [hS_def]; omega)
          have h2_d0na := qef_mp_m (M := M) (qef_trans_m (M := M) h2K hK_P1 hmK2 hmK hmP1 (by dsimp only [M]; omega))
            h2ne0 hmK2 hme0n (cs24_hm_imp hmd0n hmAn) (by simp only [PForm.formSize, hsd0n]; dsimp only [M]; omega)
          exact (qef_cur_m (M := M) (qef_mp_m (M := M) h2_d0na h2_nd0 hmK2 hmd0n hmAn (by dsimp only [M]; omega))
            hmK hme0n hmAn (by dsimp only [M]; omega)).mono (fun _ hx => hx) (by rw [hS_def]; omega)
        have hb_pos : QEFDerives Φ base defs' avail (K.imp (e0.imp A.neg)) ((qlen + 1) * (15 * S) + 545 * S) := by
          let K2 := e0.and K; have hmK2 : K2.maxVarSucc ≤ base + defs'.length := cs24_hm_and hme0 hmK
          have hsK2 : K2.formSize ≤ H.formSize + qlen * 14 + 44 := by rw [formSize_and, hse0]; omega
          have hsK2p : (e0.and K).formSize ≤ H.formSize + qlen * 14 + 44 := hsK2
          have hsbT : (cond true e0 e0.neg).formSize = 1 := hse0
          obtain ⟨h2e0, h2K⟩ := ctx e0 K K2 rfl hme0 hmK (by dsimp only [M, qlen]; omega)
          have h2_nokL : QEFDerives Φ base defs' avail (K2.imp okL.neg) (420 * S) := by
            let K3 := okL.and K2; have hmK3 := cs24_hm_and hm_okL hmK2
            have hsK3 : K3.formSize ≤ H.formSize + qlen * 14 + 189 := by rw [formSize_and]; omega
            have hsK3p : (okL.and K2).formSize ≤ H.formSize + qlen * 14 + 189 := hsK3
            have hsK3p2 : (okL.and (e0.and K)).formSize ≤ H.formSize + qlen * 14 + 189 := hsK3
            obtain ⟨h3_okL, h3_2⟩ := ctx okL K2 K3 rfl hm_okL hmK2 (by dsimp only [M, qlen]; omega)
            have h3_K := qef_trans_m (M := M) h3_2 h2K hmK3 hmK2 hmK (by dsimp only [M, qlen]; omega)
            have h3_e0 := qef_trans_m (M := M) h3_2 h2e0 hmK3 hmK2 hme0 (by dsimp only [M, qlen]; omega)
            have h3_aux : ∀ {litR tgt other : PForm}, litR.maxVarSucc ≤ base + defs'.length →
                tgt.maxVarSucc ≤ base + defs'.length → other.maxVarSucc ≤ base + defs'.length →
                litR.formSize ≤ 140 → tgt.formSize = 1 → other.formSize ≤ 1 → (okL.and litR).formSize ≤ 140 →
                QEFDerives Φ base defs' avail (K.imp (tgt.iff (PForm.iteForm e0 (okL.and litR) other))) (3 * S) →
                QEFDerives Φ base defs' avail (K.imp tgt.neg) (24 * S) →
                QEFDerives Φ base defs' avail (K3.imp (litR.imp PForm.bot)) (180 * S) := by
              intro litR tgt other hm_lr hm_tg hm_ot hs_lr hs_tg hs_ot hs_alr hq_b hK_ntgt
              let K4 := litR.and K3; have hmK4 := cs24_hm_and hm_lr hmK3
              have hsK4 : K4.formSize ≤ H.formSize + qlen * 14 + 334 := by rw [formSize_and]; omega
              have hsK4p : (litR.and K3).formSize ≤ H.formSize + qlen * 14 + 334 := hsK4
              have hsK4p2 : (litR.and (okL.and (e0.and K))).formSize ≤ H.formSize + qlen * 14 + 334 := hsK4
              have hm_and := cs24_hm_and hm_okL hm_lr; have hm_it := cs24_hm_ite hme0 hm_and hm_ot
              have hs_it := cs24_formSize_ite e0 (okL.and litR) other
              have hse0u : (PForm.var (resEqVar base0 k)).formSize = 1 := rfl
              have hs_alr_u : (okL.imp litR.neg).neg.formSize ≤ 140 := hs_alr
              have hsbTu :
                  (cond true (PForm.var (resEqVar base0 k)) (PForm.var (resEqVar base0 k)).neg).formSize = 1 := rfl
              obtain ⟨h4_lr, h4_3⟩ := ctx litR K3 K4 rfl hm_lr hmK3 (by dsimp only [M]; omega)
              have h4_K := qef_trans_m (M := M) h4_3 h3_K hmK4 hmK3 hmK (by dsimp only [M]; omega)
              have h4_and := qef_and_i_m (M := M) (qef_trans_m (M := M) h4_3 h3_okL hmK4 hmK3 hm_okL
                (by dsimp only [M]; omega)) h4_lr hmK4 hm_okL hm_lr (by dsimp only [M]; omega)
              have h4_it := qef_ite_mpr_m (M := M) true (qef_trans_m (M := M) h4_3 h3_e0 hmK4 hmK3 hme0
                (by dsimp only [M]; omega)) h4_and hmK4 hme0 hm_and hm_ot (by dsimp only [M]; omega)
              have h4_tgt := qef_mp_m (M := M) (qef_iff_mpr_m (M := M) (qef_trans_m (M := M) h4_K hq_b hmK4 hmK
                (cs24_hm_iff hm_tg hm_it) (by rw [formSize_iff]; dsimp only [M]; omega)) hmK4 hm_tg hm_it
                (by dsimp only [M]; omega)) h4_it hmK4 hm_it hm_tg (by dsimp only [M]; omega)
              have h4_bot := qef_exf_m (M := M) h4_tgt (qef_trans_m (M := M) h4_K hK_ntgt hmK4 hmK
                (cs24_hm_neg hm_tg) (by rw [formSize_neg]; dsimp only [M]; omega)) hmK4 hm_tg hm_bot
                (by dsimp only [M]; omega)
              exact (qef_cur_m (M := M) h4_bot hmK3 hm_lr hm_bot (by dsimp only [M]; omega)).mono
                (fun _ hx => hx) (by rw [hS_def]; omega)
            have h3_okR := h3_aux hm_okR hme1 hm_bot (by omega : okR.formSize ≤ 140) hse1 (by rw [hs_bot])
              (by omega : (okL.and okR).formSize ≤ 140) hqE (hK_ne1.mono (fun _ hx => hx) (by rw [hS_def]; omega))
            have h3_okRn := h3_aux hm_okRn hmd1 hmd0 (by omega : okR.neg.formSize ≤ 140) hsd1 (by rw [hsd0])
              (by omega : (okL.and okR.neg).formSize ≤ 140) hqD (hK_nd1.mono (fun _ hx => hx) (by rw [hS_def]; omega))
            exact (qef_cur_m (M := M) (qef_case_m (M := M) h3_okR h3_okRn hmK3 hm_okR hm_bot
              (by dsimp only [M]; omega)) hmK2 hm_okL hm_bot (by dsimp only [M]; omega)).mono
              (fun _ hx => hx) (by rw [hS_def]; omega)
          have hu_eq : quantOf Φ.qprefix u = some .univ := mem_univVarsAsc_iff.mp (List.getElem_mem hk_lt)
          have hok_eq : annoVarPForm (P_L.setAt k) (P_L.valAt k) (irmLookup τL u) = okL := by
            dsimp only [τL]; rw [cs24_irmLookup_irmCanonAnnot_lt_u Φ.wf_prefix _ hu_eq hlt,
              cs24_irmLookup_append_some_none]; exact (annoBoolPForm_vars _ _ _).symm
          have h2_mem : QEFDerives Φ base defs' avail (K2.imp (A.imp okL)) _ :=
            (hok_eq ▸ cs24_qef_annoPForm_mem (avail := avail) τL hmK2 hpL' hk_lt rfl hlt).mono (fun _ hx => hx)
              (Nat.mul_le_mul_left _ (cs24_sch_k_le 15 15 _ M (Nat.le_refl _) (by dsimp only [M]; omega)))
          exact (qef_cur_m (M := M) (qef_contra_m (M := M) h2_mem h2_nokL hmK2 hmA hm_okL
            (by dsimp only [M]; omega)) hmK hme0 hmAn (by dsimp only [M]; omega)).mono
            (fun _ hx => hx) (by rw [hq_def, hS_def]; omega)
        exact h_wrap (cBody := 765) ((qef_case_m (M := M) hb_pos hb_neg hmK hme0 hmAn
          (by dsimp only [M, qlen]; omega)).mono (fun _ hx => hx) (by rw [hS_def]; omega)) (by omega)
      · have hgt := qef_res_gt_eq_dif_step (avail := avail) τ ξ σ K hmK0' hvalid' hk_lt hlt
        have hgtE : QEFDerives Φ base defs' avail (K.imp (e1.iff e0)) (3 * S) := hgt.1.mono (fun _ hx => hx)
          (cs24_sch_k_le 3 3 (K.formSize + 300) M (Nat.le_refl _) (by dsimp only [M, qlen]; omega))
        have hgtD : QEFDerives Φ base defs' avail (K.imp (d1.iff d0)) (3 * S) := hgt.2.mono (fun _ hx => hx)
          (cs24_sch_k_le 3 3 (K.formSize + 300) M (Nat.le_refl _) (by dsimp only [M, qlen]; omega))
        have hK_ne0 := qef_contra_m (M := M) (qef_iff_mpr_m (M := M) hgtE hmK hme1 hme0
          (by dsimp only [M, qlen]; omega)) hK_ne1 hmK hme0 hme1 (by dsimp only [M, qlen]; omega)
        have hK_nd0 := qef_contra_m (M := M) (qef_iff_mpr_m (M := M) hgtD hmK hmd1 hmd0
          (by dsimp only [M, qlen]; omega)) hK_nd1 hmK hmd0 hmd1 (by dsimp only [M, qlen]; omega)
        have hK_an := qef_mp_m (M := M) (qef_mp_m (M := M) hK_P1 hK_ne0 hmK hme0n (cs24_hm_imp hmd0n hmAn)
          (by simp only [PForm.formSize, hsd0n]; dsimp only [M, qlen]; omega))
          hK_nd0 hmK hmd0n hmAn (by dsimp only [M, qlen]; omega)
        exact h_wrap (cBody := 270) (hK_an.mono (fun _ hx => hx)
          (by rw [hS_def]; exact Nat.le_trans (by omega : _ ≤ 270 * S) (Nat.le_add_left _ _))) (by omega)

/-! ### Section 3: Resolution Simulation (`qef_simulates_irmStep_resolve`) -/

private theorem cs24_q_add_mul_le {q S a b c : Nat} (h : a + b ≤ c) :
    a * S + (q + 1) * (b * S) ≤ (q + 1) * (c * S) := by
  have h1 : a * S ≤ (q + 1) * (a * S) := cs24_le_add_one_mul_pub _ q
  calc a * S + (q + 1) * (b * S) ≤ (q + 1) * (a * S) + (q + 1) * (b * S) := Nat.add_le_add_right h1 _
    _ = (q + 1) * ((a + b) * S) := by ring
    _ ≤ (q + 1) * (c * S) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right S h)

private theorem cs24_q_le_rhs {q S a b c : Nat} (h : a + b ≤ c) : a * S + b * ((q + 1) * S) ≤ (q + 1) * (c * S) := by
  have h1 : (q + 1) * (b * S) = b * ((q + 1) * S) := by ring
  rw [← h1]; exact cs24_q_add_mul_le h

private theorem cs24_q1_pull (k q b S : Nat) : k * ((q + 1) * (b * S)) = (k * b) * ((q + 1) * S) := by ring

private theorem cs24_q1_comm (q b S : Nat) : (q + 1) * (b * S) = b * ((q + 1) * S) := by ring

private theorem cs24_q2_add_mul_le {q S a b c d : Nat} (h : a + b + c ≤ d) :
    a * S + (q + 1) * (b * S) + (q + 1) ^ 2 * (c * S) ≤ (q + 1) ^ 2 * (d * S) := by
  have ha : a * S ≤ (q + 1) ^ 2 * (a * S) := by
    rw [Nat.pow_two, Nat.mul_assoc]
    exact Nat.le_trans (cs24_le_add_one_mul_pub _ q) (Nat.mul_le_mul_left (q + 1) (cs24_le_add_one_mul_pub _ q))
  have hb : (q + 1) * (b * S) ≤ (q + 1) ^ 2 * (b * S) := by
    rw [Nat.pow_two, Nat.mul_assoc]; exact Nat.mul_le_mul_left (q + 1) (cs24_le_add_one_mul_pub _ q)
  calc a * S + (q + 1) * (b * S) + (q + 1) ^ 2 * (c * S)
      ≤ (q + 1) ^ 2 * (a * S) + (q + 1) ^ 2 * (b * S) + (q + 1) ^ 2 * (c * S) := by omega
    _ = (q + 1) ^ 2 * ((a + b + c) * S) := by ring
    _ ≤ (q + 1) ^ 2 * (d * S) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right S h)

/-- Under `eq_k` and `dif_{k+1}` when `u_k < v`, `okL` holds and `okR` is false. -/
theorem cs24_res_lt_okL_not_okR_of_dif {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
    (H : PForm) (hmH : H.maxVarSucc ≤ base + defs.length + (2 + 4 * (univVarsAsc Φ).length))
    (hvalid' : pefExtValid base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)))
    {k : Nat} (hk : k < (univVarsAsc Φ).length)
    (hlt : levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) < levelOf Φ.qprefix v) {c0 c1 : Nat}
    (heq0 : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length))
      avail (H.imp (PForm.var (resEqVar (base + defs.length) k))) c0)
    (hdif1 : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length))
      avail (H.imp (PForm.var (resDifVar (base + defs.length) (k + 1)))) c1) :
    let base0 := base + defs.length; let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let u := GetElem.getElem (univVarsAsc Φ) k hk
    let okL := annoBoolPForm (PForm.var (P_L.setAt k)) (PForm.var (P_L.valAt k))
      ((irmLookup (irmBoolAnnot τ) u).or (irmLookup ξ u))
    let okR := annoBoolPForm (PForm.var (P_R.setAt k)) (PForm.var (P_R.valAt k))
      ((irmLookup (irmBoolAnnot τ) u).or (irmLookup σ u))
    QEFDerives Φ base defs' avail (H.imp okL) (c0 + c1 + 40 * (schemaMaxTree * (H.formSize + 350))) ∧
    QEFDerives Φ base defs' avail (H.imp okR.neg) (c0 + c1 + 40 * (schemaMaxTree * (H.formSize + 350))) := by
  intro base0 defs' u okL okR
  let M := H.formSize + 350; let S := schemaMaxTree * M; have hS : schemaMaxTree * M = S := rfl
  have hmH' : H.maxVarSucc ≤ base + defs'.length := by
    dsimp only [defs']; rw [List.length_append, resPolicyDefs_length]; omega
  obtain ⟨hmL0, hmR0, hsL0, hsR0⟩ := cs24_res_ok_bounds τ ξ σ hvalid' hk hlt
  have hm_okL : okL.maxVarSucc ≤ base + defs'.length := hmL0
  have hm_okR : okR.maxVarSucc ≤ base + defs'.length := hmR0
  have hs_okL : okL.formSize ≤ 140 := hsL0; have hs_okR : okR.formSize ≤ 140 := hsR0
  have hmeqd := cs24_res_eqd_maxVar (Φ := Φ) (base := base) (defs := defs) (P_L := P_L) (P_R := P_R) (v := v) τ ξ σ
  have hme0 := (hmeqd k (Nat.le_of_lt hk)).1
  have hmd0 := (hmeqd k (Nat.le_of_lt hk)).2; have hmd1 := (hmeqd (k + 1) hk).2
  have hm_okRn : okR.neg.maxVarSucc ≤ base + defs'.length := cs24_hm_neg hm_okR
  have hm_ok : (okL.and okR.neg).maxVarSucc ≤ base + defs'.length := cs24_hm_and hm_okL hm_okRn
  have hm_it : (PForm.iteForm (PForm.var (resEqVar base0 k)) (okL.and okR.neg)
      (PForm.var (resDifVar base0 k))).maxVarSucc ≤ base + defs'.length :=
    cs24_hm_ite hme0 hm_ok hmd0
  have hit : (resStepQuad Φ P_L P_R v τ ξ σ base0 k u).2.2.2 = PForm.iteForm (PForm.var (resEqVar base0 k))
      (okL.and okR.neg) (PForm.var (resDifVar base0 k)) := by
    dsimp only [resStepQuad]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
  have hse0 : (PForm.var (resEqVar base0 k)).formSize = 1 := rfl
  have hsd0 : (PForm.var (resDifVar base0 k)).formSize = 1 := rfl
  have hsd1 : (PForm.var (resDifVar base0 (k + 1))).formSize = 1 := rfl
  have hsRn : okR.neg.formSize ≤ 142 := by rw [formSize_neg]; omega
  have hsok : (okL.and okR.neg).formSize ≤ 287 := by rw [formSize_and]; omega
  have hsit : (PForm.iteForm (PForm.var (resEqVar base0 k)) (okL.and okR.neg) (PForm.var (resDifVar base0 k))).formSize
      ≤ 140 := by rw [← hit]; exact (resStepQuad_formSize_le Φ P_L P_R v τ ξ σ base0 k u).2.2.2
  have hq : QEFDerives Φ base defs' avail (H.imp ((PForm.var (resDifVar base0 (k + 1))).iff
      (PForm.iteForm (PForm.var (resEqVar base0 k)) (okL.and okR.neg) (PForm.var (resDifVar base0 k))))) (3 * S) :=
    (hit ▸ (qef_resQuad_iff (avail := avail) τ ξ σ H hmH hvalid' hk).2.2.2).mono (fun _ hx => hx)
      (cs24_sch_k_le 3 3 (H.formSize + 300) M (Nat.le_refl _) (by dsimp [M]; omega))
  have hmp := qef_mp_m (M := M) (qef_iff_mp_m (M := M) hq hmH' hmd1 hm_it (by rw [hsd1]; omega)) hdif1 hmH' hmd1 hm_it
    (by rw [hsd1]; omega)
  have h_ok := (qef_ite_mp_true hmp heq0 hmH' hme0 hm_ok hmd0).mono (fun _ hx => hx)
    (Nat.add_le_add_left (cs24_sch_k_le 12 12 _ M (Nat.le_refl _) (by rw [hse0, hsd0]; omega)) _)
  refine ⟨(qef_and_l_m (M := M) h_ok hmH' hm_okL hm_okRn (by omega)).mono (fun _ hx => hx) (by rw [hS]; omega),
    (qef_and_r_m (M := M) h_ok hmH' hm_okL hm_okRn (by omega)).mono (fun _ hx => hx) (by rw [hS]; omega)⟩

/-- From `K → A` and `K → ¬(A ∧ B)`, derive `K → ¬B`. -/
private theorem cs24_qef_not_and_right_of {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {K A B : PForm} {c1 c2 : Nat} (h1 : QEFDerives Φ base defs avail (K.imp A) c1)
    (h2 : QEFDerives Φ base defs avail (K.imp (A.and B).neg) c2)
    (hmK : K.maxVarSucc ≤ base + defs.length) (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (K.imp B.neg)
      (c1 + c2 + 44 * (schemaMaxTree * (K.formSize + A.formSize + B.formSize + 15))) := by
  let M := K.formSize + A.formSize + B.formSize + 15; let K2 := B.and K
  have hmK2 : K2.maxVarSucc ≤ base + defs.length := cs24_hm_and hmB hmK
  have hsK2 : K2.formSize = B.formSize + K.formSize + 5 := formSize_and B K
  have hsAB : (A.and B).formSize = A.formSize + B.formSize + 5 := formSize_and A B
  have hsABn : (A.and B).neg.formSize = A.formSize + B.formSize + 7 := by rw [formSize_neg, hsAB]
  have hmAB : (A.and B).maxVarSucc ≤ base + defs.length := cs24_hm_and hmA hmB
  have hmABn : (A.and B).neg.maxVarSucc ≤ base + defs.length := cs24_hm_neg hmAB
  have hm_bot : PForm.bot.maxVarSucc ≤ base + defs.length := by rw [maxVarSucc_bot]; exact Nat.zero_le _
  have hs_bot : PForm.bot.formSize = 1 := rfl
  obtain ⟨hK2_B, hK2_K⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs) (avail := avail)
    B K K2 (M := M) rfl hmB hmK (by omega)
  have hK2_AB := qef_and_i_m (M := M) (qef_trans_m (M := M) hK2_K h1 hmK2 hmK hmA (by omega)) hK2_B hmK2 hmA hmB
    (by omega)
  have hK2_nAB := qef_trans_m (M := M) hK2_K h2 hmK2 hmK hmABn (by rw [hsABn]; omega)
  have hK2_bot := qef_exf_m (M := M) hK2_AB hK2_nAB hmK2 hmAB hm_bot (by rw [hsAB, hs_bot]; omega)
  exact (qef_cur_m (M := M) hK2_bot hmK hmB hm_bot (by rw [hs_bot]; omega)).mono (fun _ hx => hx)
    (by dsimp only [M]; omega)

/-- Under `eq_k`, `¬eq_{k+1}`, and `¬dif_{k+1}` when `u_k < v`, `¬okL` holds. -/
theorem cs24_res_lt_not_okL_of_ndif {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
    (H : PForm) (hmH : H.maxVarSucc ≤ base + defs.length + (2 + 4 * (univVarsAsc Φ).length))
    (hvalid' : pefExtValid base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)))
    {k : Nat} (hk : k < (univVarsAsc Φ).length)
    (hlt : levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) < levelOf Φ.qprefix v) {c0 c1 c2 : Nat}
    (heq0 : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length))
      avail (H.imp (PForm.var (resEqVar (base + defs.length) k))) c0)
    (hne1 : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length))
      avail (H.imp (PForm.var (resEqVar (base + defs.length) (k + 1))).neg) c1)
    (hnd1 : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length))
      avail (H.imp (PForm.var (resDifVar (base + defs.length) (k + 1))).neg) c2) :
    let base0 := base + defs.length; let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let u := GetElem.getElem (univVarsAsc Φ) k hk
    let okL := annoBoolPForm (PForm.var (P_L.setAt k)) (PForm.var (P_L.valAt k))
      ((irmLookup (irmBoolAnnot τ) u).or (irmLookup ξ u))
    QEFDerives Φ base defs' avail (H.imp okL.neg)
      (2 * c0 + c1 + c2 + 1200 * (schemaMaxTree * (H.formSize + 700))) := by
  intro base0 defs' u okL; let okR := annoBoolPForm (PForm.var (P_R.setAt k)) (PForm.var (P_R.valAt k))
    ((irmLookup (irmBoolAnnot τ) u).or (irmLookup σ u))
  let M := H.formSize + 700; let S := schemaMaxTree * M; have hS : schemaMaxTree * M = S := rfl
  have hmH' : H.maxVarSucc ≤ base + defs'.length := by
    dsimp only [defs']; rw [List.length_append, resPolicyDefs_length]; omega
  obtain ⟨hmL0, hmR0, hsL0, hsR0⟩ := cs24_res_ok_bounds τ ξ σ hvalid' hk hlt
  have hm_okL : okL.maxVarSucc ≤ base + defs'.length := hmL0
  have hm_okR : okR.maxVarSucc ≤ base + defs'.length := hmR0
  have hs_okL : okL.formSize ≤ 140 := hsL0; have hs_okR : okR.formSize ≤ 140 := hsR0
  have hmeqd := cs24_res_eqd_maxVar (Φ := Φ) (base := base) (defs := defs) (P_L := P_L) (P_R := P_R) (v := v) τ ξ σ
  have hme0 := (hmeqd k (Nat.le_of_lt hk)).1; have hme1 := (hmeqd (k + 1) hk).1
  have hmd0 := (hmeqd k (Nat.le_of_lt hk)).2; have hmd1 := (hmeqd (k + 1) hk).2
  have hm_bot : PForm.bot.maxVarSucc ≤ base + defs'.length := by rw [maxVarSucc_bot]; exact Nat.zero_le _
  have hm_okRn : okR.neg.maxVarSucc ≤ base + defs'.length := cs24_hm_neg hm_okR
  have hm_ok1 : (okL.and okR).maxVarSucc ≤ base + defs'.length := cs24_hm_and hm_okL hm_okR
  have hm_ok2 : (okL.and okR.neg).maxVarSucc ≤ base + defs'.length := cs24_hm_and hm_okL hm_okRn
  have hm_it1 : (PForm.iteForm (PForm.var (resEqVar base0 k)) (okL.and okR) PForm.bot).maxVarSucc ≤
      base + defs'.length := cs24_hm_ite hme0 hm_ok1 hm_bot
  have hm_it2 : (PForm.iteForm (PForm.var (resEqVar base0 k)) (okL.and okR.neg)
      (PForm.var (resDifVar base0 k))).maxVarSucc ≤ base + defs'.length := cs24_hm_ite hme0 hm_ok2 hmd0
  have hit1 : (resStepQuad Φ P_L P_R v τ ξ σ base0 k u).2.2.1 = PForm.iteForm (PForm.var (resEqVar base0 k))
      (okL.and okR) PForm.bot := by dsimp only [resStepQuad]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
  have hit2 : (resStepQuad Φ P_L P_R v τ ξ σ base0 k u).2.2.2 = PForm.iteForm (PForm.var (resEqVar base0 k))
      (okL.and okR.neg) (PForm.var (resDifVar base0 k)) := by
    dsimp only [resStepQuad]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
  have hse0 : (PForm.var (resEqVar base0 k)).formSize = 1 := rfl
  have hse1 : (PForm.var (resEqVar base0 (k + 1))).formSize = 1 := rfl
  have hsd0 : (PForm.var (resDifVar base0 k)).formSize = 1 := rfl
  have hsd1 : (PForm.var (resDifVar base0 (k + 1))).formSize = 1 := rfl
  have hsbot : PForm.bot.formSize = 1 := rfl; have hsRn : okR.neg.formSize ≤ 142 := by rw [formSize_neg]; omega
  have hsok1 : (okL.and okR).formSize ≤ 285 := by rw [formSize_and]; omega
  have hsok2 : (okL.and okR.neg).formSize ≤ 287 := by rw [formSize_and]; omega
  have hsit1 : (PForm.iteForm (PForm.var (resEqVar base0 k)) (okL.and okR) PForm.bot).formSize ≤ 140 := by
    rw [← hit1]; exact (resStepQuad_formSize_le Φ P_L P_R v τ ξ σ base0 k u).2.2.1
  have hsit2 : (PForm.iteForm (PForm.var (resEqVar base0 k)) (okL.and okR.neg) (PForm.var (resDifVar base0 k))).formSize
      ≤ 140 := by rw [← hit2]; exact (resStepQuad_formSize_le Φ P_L P_R v τ ξ σ base0 k u).2.2.2
  have h3M : 3 * (schemaMaxTree * (H.formSize + 300)) ≤ 3 * S := by
    rw [← hS]; exact cs24_sch_k_le 3 3 (H.formSize + 300) M (Nat.le_refl _) (by omega)
  have hq := qef_resQuad_iff (avail := avail) τ ξ σ H hmH hvalid' hk
  have h_nit1 := qef_contra_m (M := M) (qef_iff_mpr_m (M := M) ((hit1 ▸ hq.2.2.1).mono (fun _ hx => hx) h3M)
    hmH' hme1 hm_it1 (by rw [hse1]; omega)) hne1 hmH' hm_it1 hme1 (by rw [hse1]; omega)
  have h_nit2 := qef_contra_m (M := M) (qef_iff_mpr_m (M := M) ((hit2 ▸ hq.2.2.2).mono (fun _ hx => hx) h3M)
    hmH' hmd1 hm_it2 (by rw [hsd1]; omega)) hnd1 hmH' hm_it2 hmd1 (by rw [hsd1]; omega)
  have h_nok1 := (cs24_qef_ite_neg_left h_nit1 heq0 hmH' hme0 hm_ok1 hm_bot).mono (fun _ hx => hx)
    (Nat.add_le_add_left (cs24_sch_k_le 86 86 _ M (Nat.le_refl _) (by rw [hse0, hsbot]; omega)) _)
  have h_nok2 := (cs24_qef_ite_neg_left h_nit2 heq0 hmH' hme0 hm_ok2 hmd0).mono (fun _ hx => hx)
    (Nat.add_le_add_left (cs24_sch_k_le 86 86 _ M (Nat.le_refl _) (by rw [hse0, hsd0]; omega)) _)
  let K := okL.and H; have hmK : K.maxVarSucc ≤ base + defs'.length := cs24_hm_and hm_okL hmH'
  have hsK : K.formSize = okL.formSize + H.formSize + 5 := formSize_and okL H
  obtain ⟨hK_okL, hK_H⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs') (avail := avail)
    okL H K (M := M) rfl hm_okL hmH' (by omega)
  have hm_n1 : (okL.and okR).neg.maxVarSucc ≤ base + defs'.length := cs24_hm_neg hm_ok1
  have hm_n2 : (okL.and okR.neg).neg.maxVarSucc ≤ base + defs'.length := cs24_hm_neg hm_ok2
  have hK_Rn := (cs24_qef_not_and_right_of hK_okL (qef_trans_m (M := M) hK_H h_nok1 hmK hmH' hm_n1
    (by rw [hsK, formSize_neg]; omega)) hmK hm_okL hm_okR).mono (fun _ hx => hx)
    (Nat.add_le_add_left (cs24_sch_k_le 44 44 _ M (Nat.le_refl _) (by rw [hsK]; omega)) _)
  have hK_Rnn := (cs24_qef_not_and_right_of hK_okL (qef_trans_m (M := M) hK_H h_nok2 hmK hmH' hm_n2
    (by rw [hsK, formSize_neg]; omega)) hmK hm_okL hm_okRn).mono (fun _ hx => hx)
    (Nat.add_le_add_left (cs24_sch_k_le 44 44 _ M (Nat.le_refl _) (by rw [hsK]; omega)) _)
  have hK_bot := qef_exf_m (M := M) hK_Rn hK_Rnn hmK hm_okRn hm_bot (by rw [hsK, hsbot]; omega)
  exact (qef_cur_m (M := M) hK_bot hmH' hm_okL hm_bot (by rw [hsbot]; omega)).mono (fun _ hx => hx) (by rw [hS]; omega)

private theorem cs24_res_transport_difk (isR : Bool) (M : Nat) {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H difk difm : PForm} {c_iff c_dif : Nat} (hiff : QEFDerives Φ base defs avail (H.imp (difk.iff difm)) c_iff)
    (hdifm : QEFDerives Φ base defs avail (H.imp (cond isR difm difm.neg)) c_dif)
    (hmH : H.maxVarSucc ≤ base + defs.length)
    (hmk : difk.maxVarSucc ≤ base + defs.length) (hmm : difm.maxVarSucc ≤ base + defs.length)
    (hsk : difk.formSize = 1) (hsm : difm.formSize = 1) (hM : H.formSize + 30 ≤ M) :
    QEFDerives Φ base defs avail (H.imp (cond isR difk difk.neg)) (c_iff + c_dif + 55 * (schemaMaxTree * M)) := by
  cases isR
  · simp only [cond] at hdifm ⊢
    exact (qef_contra_m (M := M) (qef_iff_mp_m (M := M) hiff hmH hmk hmm (by omega))
      hdifm hmH hmk hmm (by omega)).mono (fun _ hx => hx) (by omega)
  · simp only [cond] at hdifm ⊢
    exact (qef_mp_m (M := M) (qef_iff_mpr_m (M := M) hiff hmH hmk hmm (by omega))
      hdifm hmH hmm hmk (by omega)).mono (fun _ hx => hx) (by omega)

private theorem cs24_qef_ite_sel_b (isR isT : Bool) {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H c t e : PForm} {c1 c2 : Nat} (M : Nat) (hc : QEFDerives Φ base defs avail (H.imp (cond isT c c.neg)) c1)
    (ht : QEFDerives Φ base defs avail (H.imp (cond isR (cond isT t e) (cond isT t.neg e.neg))) c2)
    (hmH : H.maxVarSucc ≤ base + defs.length) (hmc : c.maxVarSucc ≤ base + defs.length)
    (hmt : t.maxVarSucc ≤ base + defs.length) (hme : e.maxVarSucc ≤ base + defs.length)
    (hM : H.formSize + 2 * c.formSize + 2 * t.formSize + 2 * e.formSize + 30 ≤ M) :
    QEFDerives Φ base defs avail (H.imp (cond isR (c.iteForm t e) (c.iteForm t e).neg))
      (c1 + c2 + 90 * (schemaMaxTree * M)) := by
  let it := PForm.iteForm c t e; have hmit : it.maxVarSucc ≤ base + defs.length := cs24_hm_ite hmc hmt hme
  have hsit : it.formSize ≤ 2 * c.formSize + t.formSize + e.formSize + 10 := by
    dsimp only [it, PForm.iteForm]; rw [formSize_and]; simp only [PForm.formSize]; rw [formSize_neg]; omega
  cases isR
  · simp only [cond] at ht ⊢
    let K := it.and H; have hmK : K.maxVarSucc ≤ base + defs.length := cs24_hm_and hmit hmH
    have hsK : K.formSize = it.formSize + H.formSize + 5 := formSize_and it H
    obtain ⟨hKit, hKH⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs) (avail := avail) it H K (M := M)
      rfl hmit hmH (by dsimp [it] at hsit ⊢; omega)
    have hmc' : (cond isT c c.neg).maxVarSucc ≤ base + defs.length := by
      cases isT <;> [exact cs24_hm_neg hmc; exact hmc]
    have hsc' : (cond isT c c.neg).formSize ≤ c.formSize + 2 := by
      cases isT <;> [exact Nat.le_of_eq (formSize_neg c); exact Nat.le_add_right _ _]
    have hKc := qef_trans_m (M := M) hKH hc hmK hmH hmc' (by omega)
    have hKb := cs24_qef_ite_mp_b isT hKit hKc hmK hmc hmt hme
    have hm_tgt : (cond isT t e).maxVarSucc ≤ base + defs.length := by cases isT <;> assumption
    have hs_tgt : (cond isT t e).formSize ≤ t.formSize + e.formSize := by
      cases isT <;> [exact Nat.le_add_left _ _; exact Nat.le_add_right _ _]
    have h_imp := qef_cur_m (M := M) hKb hmH hmit hm_tgt (by omega)
    have ht' : QEFDerives Φ base defs avail (H.imp (cond isT t e).neg) c2 := by cases isT <;> exact ht
    have hcon := qef_contra_m (M := M) h_imp ht' hmH hmit hm_tgt (by dsimp [it] at hsit ⊢; omega)
    have k1 := cs24_sch_k_le 12 12 (max K.formSize (2 * c.formSize + t.formSize + e.formSize + 15) + 1)
      M (Nat.le_refl _) (by omega)
    exact hcon.mono (fun _ hx => hx) (by omega)
  · simp only [cond] at ht ⊢
    have k24 := cs24_sch_k_le 24 24 (max H.formSize (2 * c.formSize + t.formSize + e.formSize + 15) + 1)
      M (Nat.le_refl _) (by omega)
    exact (cs24_qef_ite_mpr_b isT hc ht hmH hmc hmt hme).mono (fun _ hx => hx) (by omega)

private theorem cs24_qef_not_and_b (isLeft : Bool) {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H A B : PForm} {c : Nat} (M : Nat) (hn : QEFDerives Φ base defs avail (H.imp (cond isLeft A.neg B.neg)) c)
    (hmH : H.maxVarSucc ≤ base + defs.length) (hmA : A.maxVarSucc ≤ base + defs.length)
    (hmB : B.maxVarSucc ≤ base + defs.length) (hM : H.formSize + 2 * A.formSize + 2 * B.formSize + 30 ≤ M) :
    QEFDerives Φ base defs avail (H.imp (A.and B).neg) (c + 38 * (schemaMaxTree * M)) := by
  let AB := A.and B; let K := AB.and H
  have hmAB : AB.maxVarSucc ≤ base + defs.length := cs24_hm_and hmA hmB
  have hsAB : AB.formSize = A.formSize + B.formSize + 5 := formSize_and A B
  have hmK : K.maxVarSucc ≤ base + defs.length := cs24_hm_and hmAB hmH
  have hsK : K.formSize = AB.formSize + H.formSize + 5 := formSize_and AB H
  obtain ⟨hKAB, hKH⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs) (avail := avail) AB H K (M := M)
    rfl hmAB hmH (by omega)
  have hKbot : QEFDerives Φ base defs avail (K.imp PForm.bot) (c + 34 * (schemaMaxTree * M)) := by
    cases isLeft <;> simp only [cond] at hn
    · exact (qef_exf_m (M := M) (qef_and_r_m (M := M) hKAB hmK hmA hmB (by omega))
        (qef_trans_m (M := M) hKH hn hmK hmH ((maxVarSucc_neg B) ▸ hmB) (by rw [formSize_neg]; omega))
        hmK hmB (by rw [maxVarSucc_bot]; exact Nat.zero_le _) (by simp [PForm.formSize]; omega)).mono
        (fun _ hx => hx) (by omega)
    · exact (qef_exf_m (M := M) (qef_and_l_m (M := M) hKAB hmK hmA hmB (by omega))
        (qef_trans_m (M := M) hKH hn hmK hmH ((maxVarSucc_neg A) ▸ hmA) (by rw [formSize_neg]; omega))
        hmK hmA (by rw [maxVarSucc_bot]; exact Nat.zero_le _) (by simp [PForm.formSize]; omega)).mono
        (fun _ hx => hx) (by omega)
  exact (qef_cur_m (M := M) hKbot hmH hmAB (by rw [maxVarSucc_bot]; exact Nat.zero_le _)
    (by simp [PForm.formSize]; omega)).mono (fun _ hx => hx) (by omega)

private theorem cs24_qef_polGuardAt_of_polConj {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {H : PForm} {P : PolicyVars} {c_pol k : Nat} (M : Nat)
    (hge : pcnfVarBound Φ ≤ base) (hp : PolicyValid Φ base defs P)
    (hpol : QEFDerives Φ base defs avail (H.imp (polConj Φ P)) c_pol)
    (hmH : H.maxVarSucc ≤ base + defs.length) (hk : k < (univVarsAsc Φ).length)
    (hM : H.formSize + Φ.qprefix.length * 18 + 30 ≤ M) :
    QEFDerives Φ base defs avail (H.imp (polGuardAt P k (GetElem.getElem (univVarsAsc Φ) k hk)))
      (c_pol + (Φ.qprefix.length + 1) * (15 * (schemaMaxTree * M))) := by
  let u := GetElem.getElem (univVarsAsc Φ) k hk; let S := schemaMaxTree * M
  have hS : schemaMaxTree * M = S := rfl; have hg_mem : polGuardAt P k u ∈ polGuards Φ P :=
    List.mem_map.mpr ⟨(u, k), cs24_mem_zipIdx_iff.mpr ⟨hk, rfl⟩, rfl⟩
  have hpol_k := qef_imp_trans hpol (qef_wrapAnd_mem (polGuards Φ P) hg_mem (fun g hg => by
      dsimp only [polGuards] at hg; rcases List.mem_map.mp hg with ⟨⟨w, j⟩, hw, rfl⟩
      obtain ⟨hj, hwu⟩ := cs24_mem_zipIdx_iff.mp hw; exact maxVarSucc_polGuardAt_le hge hp hj hwu)
    (K := 13) (fun g hg => by
      dsimp only [polGuards] at hg; rcases List.mem_map.mp hg with ⟨⟨w, j⟩, _, rfl⟩; rw [formSize_polGuardAt]))
    hmH (maxVarSucc_polConj_le hge hp) (maxVarSucc_polGuardAt_le hge hp hk rfl)
  have hpol_len : (polGuards Φ P).length ≤ Φ.qprefix.length := by
    dsimp only [polGuards]; rw [List.length_map, List.length_zipIdx]; exact univVarsAsc_length_le Φ
  have hpol_fs : (polConj Φ P).formSize ≤ Φ.qprefix.length * 18 + 3 := Nat.le_trans (formSize_polConj_le Φ P)
    (Nat.add_le_add_right (Nat.mul_le_mul_right 18 (univVarsAsc_length_le Φ)) 3)
  have hm_pol_cost : (polGuards Φ P).length * (10 * schemaMaxTree * ((polGuards Φ P).length * (13 + 5) + 13 + 15)) ≤
      Φ.qprefix.length * (10 * S) := by
    refine Nat.mul_le_mul hpol_len ?_
    rw [← hS]; calc 10 * schemaMaxTree * ((polGuards Φ P).length * (13 + 5) + 13 + 15)
        = 10 * (schemaMaxTree * ((polGuards Φ P).length * 18 + 28)) := by ring
      _ ≤ 10 * (schemaMaxTree * M) := cs24_sch_k_le 10 10 _ M (Nat.le_refl _) (by omega)
  have hq_g : 3 * (schemaMaxTree * (max H.formSize (max (polConj Φ P).formSize
      (polGuardAt P k u).formSize) + 1)) ≤ 3 * S := by
    rw [← hS]; exact cs24_sch_k_le 3 3 _ M (Nat.le_refl _) (by rw [formSize_polGuardAt]; omega)
  refine hpol_k.mono (fun _ hx => hx) ?_
  calc c_pol + (polGuards Φ P).length * (10 * schemaMaxTree * ((polGuards Φ P).length * (13 + 5) + 13 + 15)) +
        3 * (schemaMaxTree * (max H.formSize (max (polConj Φ P).formSize (polGuardAt P k u).formSize) + 1))
      ≤ c_pol + Φ.qprefix.length * (10 * S) + 3 * S := by omega
    _ ≤ c_pol + (Φ.qprefix.length + 1) * (15 * S) := by
        have h1 : 3 * S ≤ 1 * (15 * S) := by omega
        have h2 : Φ.qprefix.length * (10 * S) ≤ Φ.qprefix.length * (15 * S) := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.add_mul]; omega

private theorem cs24_res_coord_vars {Φ : PCNF} {base : Nat} {defs : List PForm} {P_L P_R : PolicyVars}
    {v : Nat} (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol)) (H : PForm)
    (hmH : H.maxVarSucc ≤ base + defs.length + (2 + 4 * (univVarsAsc Φ).length))
    (hge : pcnfVarBound Φ ≤ base) (hvalid : pefExtValid base defs)
    (hvalid' : pefExtValid base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)))
    (hpL : PolicyValid Φ base defs P_L) (hpR : PolicyValid Φ base defs P_R)
    (hv_ex : isExistVar Φ.qprefix v = true) {k : Nat} (hk : k < (univVarsAsc Φ).length) :
    let base0 := base + defs.length; let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let P_res := resPolicy Φ base0
    H.maxVarSucc ≤ base + defs'.length ∧ PolicyValid Φ base defs' P_res ∧
    PolicyValid Φ base defs' P_L ∧ PolicyValid Φ base defs' P_R ∧
    (PForm.var (P_res.setAt k)).maxVarSucc ≤ base + defs'.length ∧
    (PForm.var (P_res.valAt k)).maxVarSucc ≤ base + defs'.length ∧
    (PForm.var (P_L.setAt k)).maxVarSucc ≤ base + defs'.length ∧
    (PForm.var (P_L.valAt k)).maxVarSucc ≤ base + defs'.length ∧
    (PForm.var (P_R.setAt k)).maxVarSucc ≤ base + defs'.length ∧
    (PForm.var (P_R.valAt k)).maxVarSucc ≤ base + defs'.length ∧
    (PForm.var (GetElem.getElem (univVarsAsc Φ) k hk)).maxVarSucc ≤ base + defs'.length ∧
    (PForm.var v).maxVarSucc ≤ base + defs'.length ∧
    (∀ j ≤ (univVarsAsc Φ).length, (PForm.var (resEqVar base0 j)).maxVarSucc ≤ base + defs'.length ∧
      (PForm.var (resDifVar base0 j)).maxVarSucc ≤ base + defs'.length) := by
  intro base0 defs' P_res; have hmH' : H.maxVarSucc ≤ base + defs'.length := by
    dsimp only [defs']; rw [List.length_append, resPolicyDefs_length]; omega
  have hpr := policyValid_resPolicy τ ξ σ hge hvalid hv_ex hpL hpR
  have hpL' := hpL.append_right hvalid hvalid'; have hpR' := hpR.append_right hvalid hvalid'
  have hm_u : (PForm.var (GetElem.getElem (univVarsAsc Φ) k hk)).maxVarSucc ≤ base + defs'.length := by
    simp only [PForm.maxVarSucc]; exact Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_prefixVars
      (mem_vars_of_quantOf_eq_some (mem_univVarsAsc_iff.mp (List.getElem_mem hk)))) (by omega)
  have hm_v : (PForm.var v).maxVarSucc ≤ base + defs'.length := by
    simp only [PForm.maxVarSucc]; exact Nat.lt_of_lt_of_le
      (lt_pcnfVarBound_of_mem_prefixVars (mem_vars_of_quantOf_eq_some (beq_iff_eq.mp hv_ex))) (by omega)
  exact ⟨hmH', hpr, hpL', hpR', Nat.succ_le_of_lt (hpr.setVars_lt k hk), Nat.succ_le_of_lt (hpr.valVars_lt k hk),
    Nat.succ_le_of_lt (hpL'.setVars_lt k hk), Nat.succ_le_of_lt (hpL'.valVars_lt k hk),
    Nat.succ_le_of_lt (hpR'.setVars_lt k hk), Nat.succ_le_of_lt (hpR'.valVars_lt k hk),
    hm_u, hm_v, cs24_res_eqd_maxVar (base := base) (defs := defs) (P_L := P_L) (P_R := P_R) (v := v) τ ξ σ⟩

private theorem cs24_qef_res_coord_gt (isR : Bool) {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (M : Nat) (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
    (H : PForm) (hmH : H.maxVarSucc ≤ base + defs.length + (2 + 4 * (univVarsAsc Φ).length))
    (hge : pcnfVarBound Φ ≤ base) (hvalid : pefExtValid base defs)
    (hvalid' : pefExtValid base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)))
    (hpL : PolicyValid Φ base defs P_L) (hpR : PolicyValid Φ base defs P_R)
    (hv_ex : isExistVar Φ.qprefix v = true) (hdok : irmResolveDomainsOK Φ.qprefix v τ ξ σ = true)
    {c_pol c_sel : Nat} {k : Nat} (hk : k < (univVarsAsc Φ).length)
    (hpol_k : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) avail
      (H.imp (polGuardAt (resPolicy Φ (base + defs.length)) k (GetElem.getElem (univVarsAsc Φ) k hk))) c_pol)
    (hnlt : ¬ levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) < levelOf Φ.qprefix v)
    (hsel : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) avail
      (H.imp (cond isR ((PForm.var (resEqVar (base + defs.length) k)).iteForm
        (PForm.var v) (PForm.var (resDifVar (base + defs.length) k)))
        ((PForm.var (resEqVar (base + defs.length) k)).iteForm
          (PForm.var v) (PForm.var (resDifVar (base + defs.length) k))).neg)) c_sel)
    (hM : H.formSize + 350 ≤ M) :
    let base0 := base + defs.length; let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let u := GetElem.getElem (univVarsAsc Φ) k hk
    let tgtP := if isR then P_R else P_L; let ext := if isR then ξ else σ; let P_res := resPolicy Φ base0
    QEFDerives Φ base defs' avail (H.imp (polGuardAt tgtP k u))
      (2 * c_pol + 24 * c_sel + 2200 * (schemaMaxTree * M)) ∧
    ∀ (a : Option LDPol), QEFDerives Φ base defs' avail (H.imp ((annoVarPForm (tgtP.setAt k) (tgtP.valAt k) a).imp
        (annoVarPForm (P_res.setAt k) (P_res.valAt k) (a.or (irmLookup ext u)))))
      (2 * c_pol + 24 * c_sel + 2200 * (schemaMaxTree * M)) := by
  intro base0 defs' u tgtP ext P_res
  obtain ⟨hmH', hp_res, hpL', hpR', hm_sr, hm_vr, hm_sL, hm_vL, hm_sR, hm_vR, hm_u, _, _⟩ :=
    cs24_res_coord_vars τ ξ σ H hmH hge hvalid hvalid' hpL hpR hv_ex hk
  have hm_st : (PForm.var (tgtP.setAt k)).maxVarSucc ≤ base + defs'.length := by cases isR <;> assumption
  have hm_vt : (PForm.var (tgtP.valAt k)).maxVarSucc ≤ base + defs'.length := by cases isR <;> assumption
  obtain ⟨hs_cp, hv_cp⟩ := cs24_res_copy_gt_core isR τ ξ σ H hmH hvalid' hk hnlt hsel
  have hcp_s := cs24_sch_k_le 130 130 (H.formSize + 350) M (Nat.le_refl _) (by omega)
  have hext_none : irmLookup ext u = none := by
    obtain ⟨⟨hξc, hσc, _⟩, _⟩ := cs24_irmResolveDomainsOK_props (u := u) hdok
    cases isR
    · simp only [ext, Bool.false_eq_true, ↓reduceIte]; rw [hσc]
      exact cs24_irmLookup_irmCanonAnnot_ge Φ.wf_prefix σ (Nat.le_of_not_lt hnlt)
    · simp only [ext, ↓reduceIte]; rw [hξc]
      exact cs24_irmLookup_irmCanonAnnot_ge Φ.wf_prefix ξ (Nat.le_of_not_lt hnlt)
  have hs_sym := cs24_qef_iff_symm_under (M := M) hs_cp hmH' hm_sr hm_st (by simp [PForm.formSize]; omega)
  have hv_sym := cs24_qef_iff_symm_under (M := M) hv_cp hmH' hm_vr hm_vt (by simp [PForm.formSize]; omega)
  refine ⟨(cs24_qef_guard_of_iff (M := M) hs_sym hv_sym hpol_k hmH' hm_st hm_vt hm_sr hm_vr hm_u
      (by simp [PForm.formSize]) (by simp [PForm.formSize]) (by simp [PForm.formSize]) (by simp [PForm.formSize])
      (by simp [PForm.formSize]) (by omega)).mono (fun _ hx => hx) (by omega), fun a => ?_⟩
  have hor : a.or (irmLookup ext u) = a := by rw [hext_none]; cases a <;> rfl
  rw [hor, ← annoBoolPForm_vars, ← annoBoolPForm_vars]
  exact (cs24_qef_annoBool_of_iff (M := M) (a := a) hs_sym hv_sym hmH' hm_st hm_vt hm_sr hm_vr
    (by simp [PForm.formSize]) (by simp [PForm.formSize]) (by simp [PForm.formSize])
    (by simp [PForm.formSize]) (by omega)).mono (fun _ hx => hx) (by omega)

private theorem cs24_qef_res_coord_merge (isR : Bool) {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (M : Nat) (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
    (H : PForm) (hmH : H.maxVarSucc ≤ base + defs.length + (2 + 4 * (univVarsAsc Φ).length))
    (hge : pcnfVarBound Φ ≤ base) (hvalid : pefExtValid base defs)
    (hvalid' : pefExtValid base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)))
    (hpL : PolicyValid Φ base defs P_L) (hpR : PolicyValid Φ base defs P_R)
    (hv_ex : isExistVar Φ.qprefix v = true) (hdok : irmResolveDomainsOK Φ.qprefix v τ ξ σ = true)
    {c_pol c0 c1 : Nat} {k : Nat} (hk : k < (univVarsAsc Φ).length)
    (hlt : levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) < levelOf Φ.qprefix v)
    (hpol_k : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) avail
      (H.imp (polGuardAt (resPolicy Φ (base + defs.length)) k (GetElem.getElem (univVarsAsc Φ) k hk))) c_pol)
    (heq0 : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) avail
      (H.imp (PForm.var (resEqVar (base + defs.length) k))) c0)
    (heq1 : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) avail
      (H.imp (PForm.var (resEqVar (base + defs.length) (k + 1)))) c1)
    (hM : H.formSize + 600 ≤ M) :
    let base0 := base + defs.length; let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let u := GetElem.getElem (univVarsAsc Φ) k hk
    let tgtP := if isR then P_R else P_L; let ext := if isR then ξ else σ; let P_res := resPolicy Φ base0
    QEFDerives Φ base defs' avail (H.imp (polGuardAt tgtP k u))
      (4 * c_pol + 256 * c0 + 256 * c1 + 25000 * (schemaMaxTree * M)) ∧
    ∀ (a : Option LDPol), QEFDerives Φ base defs' avail (H.imp ((annoVarPForm (tgtP.setAt k) (tgtP.valAt k) a).imp
        (annoVarPForm (P_res.setAt k) (P_res.valAt k) (a.or (irmLookup ext u)))))
      (4 * c_pol + 256 * c0 + 256 * c1 + 25000 * (schemaMaxTree * M)) := by
  intro base0 defs' u tgtP ext P_res; obtain ⟨hmH', _, _, _, hm_sr, hm_vr, hm_sL, hm_vL, hm_sR, hm_vR, hm_u, _, _⟩ :=
    cs24_res_coord_vars τ ξ σ H hmH hge hvalid hvalid' hpL hpR hv_ex hk
  obtain ⟨hokL, hokR⟩ := cs24_res_lt_okLR_of_eq τ ξ σ H hmH hvalid' hk hlt heq0 heq1
  have h40 := cs24_sch_k_le 40 40 (H.formSize + 350) M (Nat.le_refl _) (by omega)
  obtain ⟨hs_mr, hv_mr⟩ := cs24_res_okL_core true τ ξ σ H hmH hpL hpR hvalid' hk hlt heq0 hokL hokR
  have h900 := cs24_sch_k_le 900 900 (H.formSize + 600) M (Nat.le_refl _) (by omega)
  have hgm := cs24_qef_guard_of_merge (M := M) hdok hs_mr hv_mr hokL hokR hpol_k
    hmH' hm_sr hm_vr hm_sL hm_vL hm_sR hm_vR hm_u (by simp [PForm.formSize]) (by simp [PForm.formSize])
    (by simp [PForm.formSize]) (by simp [PForm.formSize]) (by simp [PForm.formSize]) (by simp [PForm.formSize])
    (by simp [PForm.formSize]) (by omega)
  refine ⟨by cases isR <;> [exact hgm.1.mono (fun _ hx => hx) (by omega); exact hgm.2.mono (fun _ hx => hx) (by omega)],
    fun a => ?_⟩
  rw [← annoBoolPForm_vars, ← annoBoolPForm_vars]
  have hmg := cs24_qef_annoBool_of_merge_core isR (M := M) (a := a) hdok hs_mr hv_mr hokL hokR
    hmH' hm_sr hm_vr hm_sL hm_vL hm_sR hm_vR (by simp [PForm.formSize]) (by simp [PForm.formSize])
    (by simp [PForm.formSize]) (by simp [PForm.formSize]) (by simp [PForm.formSize]) (by simp [PForm.formSize])
    (by omega)
  cases isR <;> exact hmg.mono (fun _ hx => hx) (by omega)

private theorem cs24_qef_res_coord_notok (isR : Bool) {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (M : Nat) (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
    (H : PForm) (hmH : H.maxVarSucc ≤ base + defs.length + (2 + 4 * (univVarsAsc Φ).length))
    (hge : pcnfVarBound Φ ≤ base) (hvalid : pefExtValid base defs)
    (hvalid' : pefExtValid base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)))
    (hpL : PolicyValid Φ base defs P_L) (hpR : PolicyValid Φ base defs P_R)
    (hv_ex : isExistVar Φ.qprefix v = true) (hdok : irmResolveDomainsOK Φ.qprefix v τ ξ σ = true)
    {c_pol c0 c1 c_dif : Nat} {k : Nat} (hk : k < (univVarsAsc Φ).length)
    (hlt : levelOf Φ.qprefix (GetElem.getElem (univVarsAsc Φ) k hk) < levelOf Φ.qprefix v)
    (hpol_k : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) avail
      (H.imp (polGuardAt (resPolicy Φ (base + defs.length)) k (GetElem.getElem (univVarsAsc Φ) k hk))) c_pol)
    (heq0 : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) avail
      (H.imp (PForm.var (resEqVar (base + defs.length) k))) c0)
    (hnek1 : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) avail
      (H.imp (PForm.var (resEqVar (base + defs.length) (k + 1))).neg) c1)
    (hdifm : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) avail
      (H.imp (cond isR (PForm.var (resDifVar (base + defs.length) (univVarsAsc Φ).length))
        (PForm.var (resDifVar (base + defs.length) (univVarsAsc Φ).length)).neg)) c_dif)
    (hM : H.formSize + 700 ≤ M) :
    let base0 := base + defs.length; let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let u := GetElem.getElem (univVarsAsc Φ) k hk
    let tgtP := if isR then P_R else P_L; let ext := if isR then ξ else σ; let P_res := resPolicy Φ base0
    QEFDerives Φ base defs' avail (H.imp (polGuardAt tgtP k u))
      (2 * c_pol + 176 * c0 + 80 * c1 + 80 * c_dif + ((Φ.qprefix.length + 1) * (90000 * (schemaMaxTree * M)))) ∧
    ∀ (a : Option LDPol), QEFDerives Φ base defs' avail (H.imp ((annoVarPForm (tgtP.setAt k) (tgtP.valAt k) a).imp
        (annoVarPForm (P_res.setAt k) (P_res.valAt k) (a.or (irmLookup ext u)))))
      (2 * c_pol + 176 * c0 + 80 * c1 + 80 * c_dif + ((Φ.qprefix.length + 1) * (90000 * (schemaMaxTree * M)))) := by
  intro base0 defs' u tgtP ext P_res
  let m := (univVarsAsc Φ).length; let q := Φ.qprefix.length; let S := schemaMaxTree * M; let Q := (q + 1) * S
  have hq_def : Φ.qprefix.length = q := rfl; have hS_def : schemaMaxTree * M = S := rfl
  have hQ_def : (q + 1) * S = Q := rfl; have hml : m ≤ q := univVarsAsc_length_le Φ
  have hq_le_Q : ∀ {a b c : Nat}, a + b ≤ c → a * S + b * Q ≤ (q + 1) * (c * S) := fun h => hQ_def ▸ cs24_q_le_rhs h
  obtain ⟨hmH', _, _, _, hm_sr, hm_vr, hm_sL, hm_vL, hm_sR, hm_vR, hm_u, _, hm_eqd⟩ :=
    cs24_res_coord_vars τ ξ σ H hmH hge hvalid hvalid' hpL hpR hv_ex hk
  let eqk1 := PForm.var (resEqVar base0 (k + 1)); let difk1 := PForm.var (resDifVar base0 (k + 1))
  let difm := PForm.var (resDifVar base0 m)
  have hsd1 : difk1.formSize = 1 := rfl; have hsdm : difm.formSize = 1 := rfl
  have hse1n' : (PForm.var (resEqVar (base + defs.length) (k + 1))).neg.formSize = 3 := rfl
  have hm_eqk1n : eqk1.neg.maxVarSucc ≤ base + defs'.length := cs24_hm_neg (hm_eqd (k + 1) hk).1
  have hm_difk1 := (hm_eqd (k + 1) hk).2; have hm_difm := (hm_eqd m (Nat.le_refl _)).2
  have h960 : 960 * (schemaMaxTree * (H.formSize + 400)) ≤ 960 * S := by
    rw [← hS_def]; exact cs24_sch_k_le 960 960 (H.formSize + 400) M (Nat.le_refl _) (by omega)
  have hmk1 : (univVarsAsc Φ).length - (k + 1) + 1 ≤ q + 1 := by change m - (k + 1) + 1 ≤ q + 1; omega
  have hm_iff_d : (difk1.iff difm).maxVarSucc ≤ base + defs'.length := cs24_hm_iff hm_difk1 hm_difm
  have hdif1_iff : QEFDerives Φ base defs' avail (H.imp (difk1.iff difm)) (c1 + 960 * Q + 3 * S) := by
    refine (qef_mp_m (M := M) ((qef_res_not_eq_dif_iff (avail := avail) τ ξ σ H hmH hvalid' hk).mono
      (fun _ hx => hx) (Nat.mul_le_mul hmk1 h960)) hnek1 hmH' hm_eqk1n hm_iff_d
      (by rw [formSize_iff, hsd1, hsdm, hse1n']; omega)).mono (fun _ hx => hx) ?_
    rw [hS_def, ← hQ_def]; exact Nat.le_of_eq (by ring)
  have hdif1_side : QEFDerives Φ base defs' avail (H.imp (cond isR difk1 difk1.neg)) (c1 + c_dif + 1020 * Q) := by
    refine (cs24_res_transport_difk isR M hdif1_iff hdifm hmH' hm_difk1 hm_difm hsd1 hsdm (by omega)).mono
      (fun _ hx => hx) ?_
    rw [hS_def]
    have h1 : 60 * S ≤ 60 * Q := Nat.mul_le_mul_left 60 (by rw [← hQ_def]; exact cs24_le_add_one_mul_pub _ q)
    have hq : 58 * S + 960 * Q ≤ 1020 * Q := by omega
    omega
  have hS_Q : S ≤ Q := by rw [← hQ_def]; exact cs24_le_add_one_mul_pub S q
  have hcp_res : QEFDerives Φ base defs' avail (H.imp ((PForm.var (P_res.setAt k)).iff (PForm.var (tgtP.setAt k))))
      (14 * c0 + 6 * c1 + 6 * c_dif + 7260 * Q) ∧
    QEFDerives Φ base defs' avail (H.imp ((PForm.var (P_res.valAt k)).iff (PForm.var (tgtP.valAt k))))
      (14 * c0 + 6 * c1 + 6 * c_dif + 7260 * Q) ∧
    ((irmLookup ext u).isSome → QEFDerives Φ base defs' avail (H.imp (PForm.var (tgtP.setAt k)))
      (2 * c0 + 2 * c1 + c_dif + 2225 * Q)) := by
    cases isR <;> simp only [cond] at hdif1_side ⊢
    · have h1200 : 1200 * (schemaMaxTree * (H.formSize + 700)) ≤ 1200 * S := by
        rw [← hS_def]; exact cs24_sch_k_le 1200 1200 (H.formSize + 700) M (Nat.le_refl _) (by omega)
      have h400 : 400 * (schemaMaxTree * (H.formSize + 600)) ≤ 400 * S := by
        rw [← hS_def]; exact cs24_sch_k_le 400 400 (H.formSize + 600) M (Nat.le_refl _) (by omega)
      have hnokL : QEFDerives Φ base defs' avail (H.imp (annoBoolPForm (PForm.var (P_L.setAt k))
            (PForm.var (P_L.valAt k)) ((irmLookup (irmBoolAnnot τ) u).or (irmLookup ξ u))).neg)
          (2 * c0 + 2 * c1 + c_dif + 1020 * Q + 1200 * S) :=
        (cs24_res_lt_not_okL_of_ndif τ ξ σ H hmH hvalid' hk hlt heq0 hnek1 hdif1_side).mono (fun _ hx => hx) (by omega)
      obtain ⟨hs_cp0, hv_cp0⟩ := cs24_res_copy_eq_not_okL τ ξ σ H hmH hpL hpR hvalid' hk hlt heq0 hnokL
      refine ⟨hs_cp0.mono (fun _ hx => hx) (by omega), hv_cp0.mono (fun _ hx => hx) (by omega), fun hsome => ?_⟩
      obtain ⟨_, _, _, hσp, _⟩ := cs24_irmResolveDomainsOK_props (u := u) hdok; obtain ⟨ht0, hξ0⟩ := hσp hsome
      have hnok' : QEFDerives Φ base defs' avail (H.imp (PForm.var (P_L.setAt k)).neg.neg)
          (2 * c0 + 2 * c1 + c_dif + 1020 * Q + 1200 * S) := by simpa [ht0, hξ0, annoBoolPForm] using hnokL
      have h5 : 5 * (schemaMaxTree * (max H.formSize ((PForm.var (P_L.setAt k)).formSize + 6) + 1)) ≤ 5 * S := by
        rw [← hS_def]; exact cs24_sch_k_le 5 5 _ M (Nat.le_refl _) (by simp [PForm.formSize]; omega)
      exact (qef_dne_under hnok' hmH' hm_sL).mono (fun _ hx => hx) (by omega)
    · have h40 : 40 * (schemaMaxTree * (H.formSize + 350)) ≤ 40 * S := by
        rw [← hS_def]; exact cs24_sch_k_le 40 40 (H.formSize + 350) M (Nat.le_refl _) (by omega)
      have h900 : 900 * (schemaMaxTree * (H.formSize + 600)) ≤ 900 * S := by
        rw [← hS_def]; exact cs24_sch_k_le 900 900 (H.formSize + 600) M (Nat.le_refl _) (by omega)
      obtain ⟨hokL0, hnokR0⟩ := cs24_res_lt_okL_not_okR_of_dif τ ξ σ H hmH hvalid' hk hlt heq0 hdif1_side
      have hokL : QEFDerives Φ base defs' avail (H.imp (annoBoolPForm (PForm.var (P_L.setAt k))
          (PForm.var (P_L.valAt k)) ((irmLookup (irmBoolAnnot τ) u).or (irmLookup ξ u))))
          (c0 + c1 + c_dif + 1020 * Q + 40 * S) := hokL0.mono (fun _ hx => hx) (by omega)
      have hnokR : QEFDerives Φ base defs' avail (H.imp (annoBoolPForm (PForm.var (P_R.setAt k))
          (PForm.var (P_R.valAt k)) ((irmLookup (irmBoolAnnot τ) u).or (irmLookup σ u))).neg)
          (c0 + c1 + c_dif + 1020 * Q + 40 * S) := hnokR0.mono (fun _ hx => hx) (by omega)
      obtain ⟨hs_cp0, hv_cp0⟩ := cs24_res_okL_core false τ ξ σ H hmH hpL hpR hvalid' hk hlt heq0 hokL hnokR
      refine ⟨hs_cp0.mono (fun _ hx => hx) (by omega), hv_cp0.mono (fun _ hx => hx) (by omega), fun hsome => ?_⟩
      obtain ⟨_, _, hξp, _, _⟩ := cs24_irmResolveDomainsOK_props (u := u) hdok; obtain ⟨ht0, hσ0⟩ := hξp hsome
      have hnok' : QEFDerives Φ base defs' avail (H.imp (PForm.var (P_R.setAt k)).neg.neg)
          (c0 + c1 + c_dif + 1020 * Q + 40 * S) := by simpa [ht0, hσ0, annoBoolPForm] using hnokR
      have h5 : 5 * (schemaMaxTree * (max H.formSize ((PForm.var (P_R.setAt k)).formSize + 6) + 1)) ≤ 5 * S := by
        rw [← hS_def]; exact cs24_sch_k_le 5 5 _ M (Nat.le_refl _) (by simp [PForm.formSize]; omega)
      exact (qef_dne_under hnok' hmH' hm_sR).mono (fun _ hx => hx) (by omega)
  have hm_st : (PForm.var (tgtP.setAt k)).maxVarSucc ≤ base + defs'.length := by cases isR <;> assumption
  have hm_vt : (PForm.var (tgtP.valAt k)).maxVarSucc ≤ base + defs'.length := by cases isR <;> assumption
  obtain ⟨hs_cp, hv_cp, hnok_s⟩ := hcp_res
  refine ⟨(cs24_qef_guard_of_iff (M := M)
    (cs24_qef_iff_symm_under (M := M) hs_cp hmH' hm_sr hm_st (by simp [PForm.formSize]; omega))
    (cs24_qef_iff_symm_under (M := M) hv_cp hmH' hm_vr hm_vt (by simp [PForm.formSize]; omega))
    hpol_k hmH' hm_st hm_vt hm_sr hm_vr hm_u (by simp [PForm.formSize]) (by simp [PForm.formSize])
    (by simp [PForm.formSize]) (by simp [PForm.formSize]) (by simp [PForm.formSize]) (by omega)).mono (fun _ hx => hx)
    (by rw [hq_def, hS_def]; have := hq_le_Q (a := 390) (b := 87120) (c := 90000) (by omega); omega), fun a => ?_⟩
  rw [← annoBoolPForm_vars, ← annoBoolPForm_vars]; refine (cs24_qef_annoBool_of_not_ok (M := M) (a := a)
    (cs24_qef_iff_symm_under (M := M) hs_cp hmH' hm_sr hm_st (by simp [PForm.formSize]; omega))
    (cs24_qef_iff_symm_under (M := M) hv_cp hmH' hm_vr hm_vt (by simp [PForm.formSize]; omega))
    hnok_s hmH' hm_st hm_vt hm_sr hm_vr (by simp [PForm.formSize]) (by simp [PForm.formSize])
    (by simp [PForm.formSize]) (by simp [PForm.formSize]) (by omega)).mono (fun _ hx => hx)
    (by rw [hq_def, hS_def]; have := hq_le_Q (a := 200) (b := 31265) (c := 90000) (by omega); omega)

private theorem cs24_qef_res_coord_eq (isR : Bool) {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (M : Nat) (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
    (H : PForm) (hmH : H.maxVarSucc ≤ base + defs.length + (2 + 4 * (univVarsAsc Φ).length))
    (hge : pcnfVarBound Φ ≤ base) (hvalid : pefExtValid base defs)
    (hvalid' : pefExtValid base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)))
    (hpL : PolicyValid Φ base defs P_L) (hpR : PolicyValid Φ base defs P_R)
    (hv_ex : isExistVar Φ.qprefix v = true) (hdok : irmResolveDomainsOK Φ.qprefix v τ ξ σ = true)
    {c_pol c_eq c_v : Nat}
    (hpol : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) avail
      (H.imp (polConj Φ (resPolicy Φ (base + defs.length)))) c_pol)
    (heqm : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) avail
      (H.imp (PForm.var (resEqVar (base + defs.length) (univVarsAsc Φ).length))) c_eq)
    (hv_lit : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) avail
      (H.imp (cond isR (PForm.var v) (PForm.var v).neg)) c_v)
    {k : Nat} (hk : k < (univVarsAsc Φ).length) (hM : H.formSize + Φ.qprefix.length * 40 + 1100 ≤ M) :
    let base0 := base + defs.length; let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let u := GetElem.getElem (univVarsAsc Φ) k hk
    let tgtP := if isR then P_R else P_L; let ext := if isR then ξ else σ; let P_res := resPolicy Φ base0
    QEFDerives Φ base defs' avail (H.imp (polGuardAt tgtP k u))
      (4 * c_pol + 512 * c_eq + 24 * c_v + ((Φ.qprefix.length + 1) * (130000 * (schemaMaxTree * M)))) ∧
    ∀ (a : Option LDPol), QEFDerives Φ base defs' avail (H.imp ((annoVarPForm (tgtP.setAt k) (tgtP.valAt k) a).imp
        (annoVarPForm (P_res.setAt k) (P_res.valAt k) (a.or (irmLookup ext u)))))
      (4 * c_pol + 512 * c_eq + 24 * c_v + ((Φ.qprefix.length + 1) * (130000 * (schemaMaxTree * M)))) := by
  intro base0 defs' u tgtP ext P_res
  let m := (univVarsAsc Φ).length; let q := Φ.qprefix.length; let S := schemaMaxTree * M
  have hq_def : Φ.qprefix.length = q := rfl; have hS_def : schemaMaxTree * M = S := rfl
  have hml : m ≤ q := univVarsAsc_length_le Φ
  obtain ⟨hmH', hp_res, _, _, _, _, _, _, _, _, _, hm_v, hm_eqd⟩ :=
    cs24_res_coord_vars τ ξ σ H hmH hge hvalid hvalid' hpL hpR hv_ex hk
  have hpol_k := cs24_qef_polGuardAt_of_polConj M hge hp_res hpol hmH' hk (by omega)
  have hm_eqk := (hm_eqd k (Nat.le_of_lt hk)).1; have hm_eqk1 := (hm_eqd (k + 1) hk).1
  have hm_eqm := (hm_eqd m (Nat.le_refl _)).1; have hm_difk := (hm_eqd k (Nat.le_of_lt hk)).2
  by_cases hlt : levelOf Φ.qprefix u < levelOf Φ.qprefix v
  · have h190 := cs24_sch_k_le 190 190 (H.formSize + 300) M (Nat.le_refl _) (by omega)
    have hmk0 : (univVarsAsc Φ).length - k + 1 ≤ q + 1 := by omega
    have hmk1 : (univVarsAsc Φ).length - (k + 1) + 1 ≤ q + 1 := by omega
    have heqk := qef_mp_m (M := M) ((qef_res_eq_j_imp_k (avail := avail) τ ξ σ H hmH hvalid'
      (Nat.le_of_lt hk) (Nat.le_refl m)).mono (fun _ hx => hx) (Nat.mul_le_mul hmk0 h190))
      heqm hmH' hm_eqm hm_eqk (by simp [PForm.formSize]; omega)
    have heqk1 := qef_mp_m (M := M) ((qef_res_eq_j_imp_k (avail := avail) τ ξ σ H hmH hvalid'
      hk (Nat.le_refl m)).mono (fun _ hx => hx) (Nat.mul_le_mul hmk1 h190))
      heqm hmH' hm_eqm hm_eqk1 (by simp [PForm.formSize]; omega)
    obtain ⟨hg, ha⟩ := cs24_qef_res_coord_merge isR M τ ξ σ H hmH hge hvalid hvalid' hpL hpR hv_ex hdok
      hk hlt hpol_k heqk heqk1 (by omega)
    refine ⟨hg.mono (fun _ hx => hx) ?_, fun a => (ha a).mono (fun _ hx => hx) ?_⟩
    all_goals rw [hq_def, hS_def]; simp only [Nat.mul_add, cs24_q1_pull]
    all_goals have := cs24_q_le_rhs (q := q) (S := S) (a := 26536) (b := 97340) (c := 130000) (by omega); omega
  · obtain ⟨hchain_eq, _⟩ := cs24_res_gt_eq_dif_chain τ ξ σ H hmH hvalid' hk hlt
    have h200 := cs24_sch_k_le 200 200 (H.formSize + 300) M (Nat.le_refl _) (by omega)
    have hmk0 : (univVarsAsc Φ).length - k + 1 ≤ q + 1 := by omega
    have hm_c : ((univVarsAsc Φ).length - k + 1) * (200 * (schemaMaxTree * (H.formSize + 300))) ≤
        (q + 1) * (200 * S) := Nat.mul_le_mul hmk0 h200
    have heqk := qef_mp_m (M := M) (qef_iff_mpr_m (M := M) (hchain_eq.mono (fun _ hx => hx) hm_c)
      hmH' hm_eqk hm_eqm (by simp [PForm.formSize]; omega)) heqm hmH' hm_eqm hm_eqk (by simp [PForm.formSize]; omega)
    have hsel := cs24_qef_ite_sel_b isR true M heqk hv_lit hmH' hm_eqk hm_v hm_difk (by simp [PForm.formSize]; omega)
    obtain ⟨hg, ha⟩ := cs24_qef_res_coord_gt isR M τ ξ σ H hmH hge hvalid hvalid' hpL hpR hv_ex hdok
      hk hpol_k hlt hsel (by omega)
    refine ⟨hg.mono (fun _ hx => hx) ?_, fun a => (ha a).mono (fun _ hx => hx) ?_⟩
    all_goals rw [hq_def, hS_def]; simp only [Nat.mul_add, cs24_q1_pull]
    all_goals have := cs24_q_le_rhs (q := q) (S := S) (a := 4552) (b := 4830) (c := 130000) (by omega); omega

private theorem cs24_qef_res_coord_neq (isR : Bool) {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P_L P_R : PolicyVars} {v : Nat} (M : Nat) (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol))
    (H : PForm) (hmH : H.maxVarSucc ≤ base + defs.length + (2 + 4 * (univVarsAsc Φ).length))
    (hge : pcnfVarBound Φ ≤ base) (hvalid : pefExtValid base defs)
    (hvalid' : pefExtValid base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)))
    (hpL : PolicyValid Φ base defs P_L) (hpR : PolicyValid Φ base defs P_R)
    (hv_ex : isExistVar Φ.qprefix v = true) (hdok : irmResolveDomainsOK Φ.qprefix v τ ξ σ = true)
    {c_pol c_eq c_dif : Nat}
    (hpol : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) avail
      (H.imp (polConj Φ (resPolicy Φ (base + defs.length)))) c_pol)
    (hneqm : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) avail
      (H.imp (PForm.var (resEqVar (base + defs.length) (univVarsAsc Φ).length)).neg) c_eq)
    (hdifm : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) avail
      (H.imp (cond isR (PForm.var (resDifVar (base + defs.length) (univVarsAsc Φ).length))
        (PForm.var (resDifVar (base + defs.length) (univVarsAsc Φ).length)).neg)) c_dif)
    {k : Nat} (hk : k < (univVarsAsc Φ).length) (hM : H.formSize + Φ.qprefix.length * 40 + 1100 ≤ M) :
    let base0 := base + defs.length; let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let u := GetElem.getElem (univVarsAsc Φ) k hk
    let tgtP := if isR then P_R else P_L; let ext := if isR then ξ else σ; let P_res := resPolicy Φ base0
    QEFDerives Φ base defs' avail (H.imp (polGuardAt tgtP k u))
      (16 * c_pol + 32 * c_eq + 320 * c_dif + ((Φ.qprefix.length + 1) * (400000 * (schemaMaxTree * M)))) ∧
    ∀ (a : Option LDPol), QEFDerives Φ base defs' avail (H.imp ((annoVarPForm (tgtP.setAt k) (tgtP.valAt k) a).imp
        (annoVarPForm (P_res.setAt k) (P_res.valAt k) (a.or (irmLookup ext u)))))
      (16 * c_pol + 32 * c_eq + 320 * c_dif + ((Φ.qprefix.length + 1) * (400000 * (schemaMaxTree * M)))) := by
  intro base0 defs' u tgtP ext P_res
  let m := (univVarsAsc Φ).length; let q := Φ.qprefix.length; let S := schemaMaxTree * M; let Q := (q + 1) * S
  have hq_def : Φ.qprefix.length = q := rfl; have hS_def : schemaMaxTree * M = S := rfl
  have hQ_def : (q + 1) * S = Q := rfl; have hml : m ≤ q := univVarsAsc_length_le Φ
  have hq_le_Q : ∀ {a b c : Nat}, a + b ≤ c → a * S + b * Q ≤ (q + 1) * (c * S) := fun h => hQ_def ▸ cs24_q_le_rhs h
  obtain ⟨hmH', hp_res, hpL', hpR', hm_sr, hm_vr, hm_sL, hm_vL, hm_sR, hm_vR, hm_u, hm_v, hm_eqd⟩ :=
    cs24_res_coord_vars τ ξ σ H hmH hge hvalid hvalid' hpL hpR hv_ex hk
  have hpt : PolicyValid Φ base defs' tgtP := by cases isR <;> assumption
  have hpol_k : QEFDerives Φ base defs' avail (H.imp (polGuardAt P_res k u)) (c_pol + 15 * Q) :=
    (cs24_qef_polGuardAt_of_polConj M hge hp_res hpol hmH' hk (by omega)).mono (fun _ hx => hx)
      (by rw [hq_def, hS_def, cs24_q1_comm, hQ_def])
  let eqk := PForm.var (resEqVar base0 k); let eqk1 := PForm.var (resEqVar base0 (k + 1))
  let eqm := PForm.var (resEqVar base0 m); let difk := PForm.var (resDifVar base0 k)
  let difm := PForm.var (resDifVar base0 m)
  have hsek : eqk.formSize = 1 := rfl; have hse1 : eqk1.formSize = 1 := rfl; have hsem : eqm.formSize = 1 := rfl
  have hsdk : difk.formSize = 1 := rfl; have hsdm : difm.formSize = 1 := rfl; have hsekn : eqk.neg.formSize = 3 := rfl
  have hse1n : eqk1.neg.formSize = 3 := rfl
  have hsekn' : (PForm.var (resEqVar (base + defs.length) k)).neg.formSize = 3 := rfl
  have hm_eqk := (hm_eqd k (Nat.le_of_lt hk)).1; have hm_eqk1 := (hm_eqd (k + 1) hk).1
  have hm_eqm := (hm_eqd m (Nat.le_refl _)).1; have hm_difk := (hm_eqd k (Nat.le_of_lt hk)).2
  have hm_difm := (hm_eqd m (Nat.le_refl _)).2
  have hm_pg := maxVarSucc_polGuardAt_le hge hpt hk rfl; have hs_pg := formSize_polGuardAt tgtP k u
  have hm_pr := maxVarSucc_polGuardAt_le hge hp_res hk rfl; have hs_pr := formSize_polGuardAt P_res k u
  by_cases hlt : levelOf Φ.qprefix u < levelOf Φ.qprefix v
  · have hm_st : (PForm.var (tgtP.setAt k)).maxVarSucc ≤ base + defs'.length := by cases isR <;> assumption
    have hm_vt : (PForm.var (tgtP.valAt k)).maxVarSucc ≤ base + defs'.length := by cases isR <;> assumption
    let K_ne := eqk.neg.and H; have hm_eqkn := cs24_hm_neg hm_eqk; have hmK_ne := cs24_hm_and hm_eqkn hmH'
    have hsK_ne : K_ne.formSize = H.formSize + 8 := by dsimp only [K_ne]; have := formSize_and eqk.neg H; omega
    obtain ⟨hK_ne_eq, hK_ne_H⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs') (avail := avail)
      eqk.neg H K_ne (M := M) rfl hm_eqkn hmH' (by omega)
    have hK_ne_H' : K_ne.maxVarSucc ≤ base + defs.length + (2 + 4 * m) := by
      have hm' : K_ne.maxVarSucc ≤ base + (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0).length := hmK_ne
      rw [List.length_append, resPolicyDefs_length] at hm'; omega
    have h960 : 960 * (schemaMaxTree * (K_ne.formSize + 400)) ≤ 960 * S := by
      rw [← hS_def]; exact cs24_sch_k_le 960 960 (K_ne.formSize + 400) M (Nat.le_refl _) (by omega)
    have hmk_ne : (univVarsAsc Φ).length - k + 1 ≤ q + 1 := by change m - k + 1 ≤ q + 1; omega
    have hm_iff_d := cs24_hm_iff hm_difk hm_difm
    have h_ne_iff : QEFDerives Φ base defs' avail (K_ne.imp (difk.iff difm)) (960 * Q + 8 * S) := by
      refine (qef_mp_m (M := M) ((qef_res_not_eq_dif_iff (avail := avail) τ ξ σ K_ne hK_ne_H' hvalid'
        (Nat.le_of_lt hk)).mono (fun _ hx => hx) (Nat.mul_le_mul hmk_ne h960))
        hK_ne_eq hmK_ne hm_eqkn hm_iff_d (by rw [formSize_iff, hsdk, hsdm, hsekn']; omega)).mono (fun _ hx => hx) ?_
      have h_comm : (q + 1) * (960 * S) = 960 * Q := by rw [cs24_q1_comm, hQ_def]
      rw [hS_def, h_comm]; omega
    have h_ne_difm : QEFDerives Φ base defs' avail (K_ne.imp (cond isR difm difm.neg)) (c_dif + 8 * S) := by
      cases isR <;> simp only [cond] at hdifm ⊢
      · exact (qef_trans_m (M := M) hK_ne_H hdifm hmK_ne hmH' (cs24_hm_neg hm_difm)
          (by rw [formSize_neg, hsdm]; omega)).mono (fun _ hx => hx) (by rw [hS_def]; omega)
      · exact (qef_trans_m (M := M) hK_ne_H hdifm hmK_ne hmH' hm_difm (by rw [hsdm]; omega)).mono
          (fun _ hx => hx) (by rw [hS_def]; omega)
    have h_ne_difk : QEFDerives Φ base defs' avail (K_ne.imp (cond isR difk difk.neg)) (c_dif + 1035 * Q) := by
      refine (cs24_res_transport_difk isR M h_ne_iff h_ne_difm hmK_ne hm_difk hm_difm hsdk hsdm (by omega)).mono
        (fun _ hx => hx) ?_
      rw [hS_def]; have hq := hq_le_Q (a := 71) (b := 960) (c := 1035) (by omega)
      have h1 : 1035 * Q = (q + 1) * (1035 * S) := (by rw [← hQ_def]; ring); omega
    obtain ⟨hs_ir, hv_ir⟩ := cs24_res_inst_core isR τ ξ σ K_ne hK_ne_H' hpL hpR hvalid' hk hlt hK_ne_eq h_ne_difk
    have h400 : 400 * (schemaMaxTree * (K_ne.formSize + 600)) ≤ 400 * S := by
      rw [← hS_def]; exact cs24_sch_k_le 400 400 (K_ne.formSize + 600) M (Nat.le_refl _) (by omega)
    have hpol_ne := qef_trans_m (M := M) hK_ne_H hpol_k hmK_ne hmH' hm_pr (by omega)
    have hg_ne := cs24_qef_guard_of_inst (M := M) hs_ir hv_ir hpol_ne hmK_ne hm_sr hm_vr hm_st hm_vt hm_u
      (by simp [PForm.formSize]) (by simp [PForm.formSize]) (by simp [PForm.formSize])
      (by simp [PForm.formSize]) (by simp [PForm.formSize]) (by omega)
    have ha_ne : ∀ a : Option LDPol, QEFDerives Φ base defs' avail (K_ne.imp ((annoVarPForm (tgtP.setAt k)
        (tgtP.valAt k) a).imp (annoVarPForm (P_res.setAt k) (P_res.valAt k) (a.or (irmLookup ext u)))))
        (12 * c_dif + 16000 * Q) := fun a => by
      rw [← annoBoolPForm_vars, ← annoBoolPForm_vars]
      refine (cs24_qef_annoBool_of_inst (M := M) (a := a) hs_ir hv_ir hmK_ne hm_sr hm_vr hm_st hm_vt
        (by simp [PForm.formSize]) (by simp [PForm.formSize]) (by simp [PForm.formSize])
        (by simp [PForm.formSize]) (by omega)).mono (fun _ hx => hx) ?_
      rw [hS_def]; have hq := hq_le_Q (a := 3500) (b := 12420) (c := 16000) (by omega)
      have h1 : 16000 * Q = (q + 1) * (16000 * S) := (by rw [← hQ_def]; ring); omega
    let K_eq := eqk.and H; have hmK_eq := cs24_hm_and hm_eqk hmH'
    have hsK_eq : K_eq.formSize = H.formSize + 6 := by rw [formSize_and, hsek]; omega
    obtain ⟨hK_eq_eq, hK_eq_H⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs') (avail := avail)
      eqk H K_eq (M := M) rfl hm_eqk hmH' (by omega)
    let K1 := eqk1.and K_eq; have hmK1 := cs24_hm_and hm_eqk1 hmK_eq
    have hsK1 : K1.formSize = H.formSize + 12 := by rw [formSize_and, hsK_eq, hse1]; omega
    obtain ⟨hK1_1, hK1_eq⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs') (avail := avail)
      eqk1 K_eq K1 (M := M) rfl hm_eqk1 hmK_eq (by omega)
    have hK1_H' : K1.maxVarSucc ≤ base + defs.length + (2 + 4 * m) := by
      have hm' : K1.maxVarSucc ≤ base + (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0).length := hmK1
      rw [List.length_append, resPolicyDefs_length] at hm'; omega
    have hK1_0 := qef_trans_m (M := M) hK1_eq hK_eq_eq hmK1 hmK_eq hm_eqk (by omega)
    have hK1_pol := qef_trans_m (M := M) (qef_trans_m (M := M) hK1_eq hK_eq_H hmK1 hmK_eq hmH' (by omega))
      hpol_k hmK1 hmH' hm_pr (by omega)
    obtain ⟨h1_g0, h1_a0⟩ := cs24_qef_res_coord_merge isR M τ ξ σ K1 hK1_H' hge hvalid hvalid' hpL hpR hv_ex hdok
      hk hlt hK1_pol hK1_0 hK1_1 (by omega)
    have h1_g : QEFDerives Φ base defs' avail (K1.imp (polGuardAt tgtP k u)) (4 * c_pol + 60 * Q + 30000 * S) :=
      h1_g0.mono (fun _ hx => hx) (by rw [hS_def]; omega)
    have h1_a : ∀ a, QEFDerives Φ base defs' avail (K1.imp ((annoVarPForm (tgtP.setAt k) (tgtP.valAt k) a).imp
        (annoVarPForm (P_res.setAt k) (P_res.valAt k) (a.or (irmLookup ext u)))))
        (4 * c_pol + 60 * Q + 30000 * S) := fun a => (h1_a0 a).mono (fun _ hx => hx) (by rw [hS_def]; omega)
    let K0 := eqk1.neg.and K_eq; have hm_eqk1n := cs24_hm_neg hm_eqk1; have hmK0 := cs24_hm_and hm_eqk1n hmK_eq
    have hsK0 : K0.formSize = H.formSize + 14 := by rw [formSize_and, hsK_eq, hse1n]; omega
    obtain ⟨hK0_1n, hK0_eq⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs') (avail := avail)
      eqk1.neg K_eq K0 (M := M) rfl hm_eqk1n hmK_eq (by omega)
    have hK0_H' : K0.maxVarSucc ≤ base + defs.length + (2 + 4 * m) := by
      have hm' : K0.maxVarSucc ≤ base + (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0).length := hmK0
      rw [List.length_append, resPolicyDefs_length] at hm'; omega
    have hK0_0 := qef_trans_m (M := M) hK0_eq hK_eq_eq hmK0 hmK_eq hm_eqk (by omega)
    have hK0_H := qef_trans_m (M := M) hK0_eq hK_eq_H hmK0 hmK_eq hmH' (by omega)
    have hK0_pol := qef_trans_m (M := M) hK0_H hpol_k hmK0 hmH' hm_pr (by omega)
    have hK0_difm : QEFDerives Φ base defs' avail (K0.imp (cond isR difm difm.neg)) (c_dif + 16 * S) := by
      cases isR <;> simp only [cond] at hdifm ⊢
      · exact (qef_trans_m (M := M) hK0_H hdifm hmK0 hmH' (cs24_hm_neg hm_difm)
          (by rw [formSize_neg, hsdm]; omega)).mono (fun _ hx => hx) (by rw [hS_def]; omega)
      · exact (qef_trans_m (M := M) hK0_H hdifm hmK0 hmH' hm_difm (by rw [hsdm]; omega)).mono
          (fun _ hx => hx) (by rw [hS_def]; omega)
    obtain ⟨h0_g0, h0_a0⟩ := cs24_qef_res_coord_notok isR M τ ξ σ K0 hK0_H' hge hvalid hvalid' hpL hpR hv_ex hdok
      hk hlt hK0_pol hK0_0 hK0_1n hK0_difm (by omega)
    have h90k : (q + 1) * (90000 * S) = 90000 * Q := by rw [cs24_q1_comm, hQ_def]
    have h0_g : QEFDerives Φ base defs' avail (K0.imp (polGuardAt tgtP k u))
        (2 * c_pol + 80 * c_dif + 90030 * Q + 4000 * S) :=
      h0_g0.mono (fun _ hx => hx) (by rw [hq_def, hS_def, h90k]; omega)
    have h0_a : ∀ a, QEFDerives Φ base defs' avail (K0.imp ((annoVarPForm (tgtP.setAt k) (tgtP.valAt k) a).imp
        (annoVarPForm (P_res.setAt k) (P_res.valAt k) (a.or (irmLookup ext u)))))
        (2 * c_pol + 80 * c_dif + 90030 * Q + 4000 * S) := fun a =>
      (h0_a0 a).mono (fun _ hx => hx) (by rw [hq_def, hS_def, h90k]; omega)
    have h_eqk_g := qef_case_m (M := M) (qef_cur_m (M := M) h1_g hmK_eq hm_eqk1 hm_pg (by omega))
      (qef_cur_m (M := M) h0_g hmK_eq hm_eqk1n hm_pg (by omega)) hmK_eq hm_eqk1 hm_pg (by omega)
    refine ⟨(qef_case_m (M := M) (qef_cur_m (M := M) h_eqk_g hmH' hm_eqk hm_pg (by omega))
      (qef_cur_m (M := M) hg_ne hmH' hm_eqkn hm_pg (by omega)) hmH' hm_eqk hm_pg (by omega)).mono (fun _ hx => hx)
      (by rw [hq_def, hS_def]; have := hq_le_Q (a := 41000) (b := 150000) (c := 400000) (by omega); omega), fun a => ?_⟩
    let B := (annoVarPForm (tgtP.setAt k) (tgtP.valAt k) a).imp
      (annoVarPForm (P_res.setAt k) (P_res.valAt k) (a.or (irmLookup ext u)))
    have hmB : B.maxVarSucc ≤ base + defs'.length := Nat.max_le.mpr
      ⟨maxVarSucc_annoVarPForm_le (hpt.setVars_lt k hk) (hpt.valVars_lt k hk),
       maxVarSucc_annoVarPForm_le (hp_res.setVars_lt k hk) (hp_res.valVars_lt k hk)⟩
    have hsB' : ((annoVarPForm (tgtP.setAt k) (tgtP.valAt k) a).imp (annoVarPForm (P_res.setAt k)
        (P_res.valAt k) (a.or (irmLookup ext u)))).formSize ≤ 25 := by
      dsimp only [PForm.formSize]; have h1 := formSize_annoVarPForm_le (tgtP.setAt k) (tgtP.valAt k) a
      have h2 := formSize_annoVarPForm_le (P_res.setAt k) (P_res.valAt k) (a.or (irmLookup ext u)); omega
    have h_eqk_a := qef_case_m (M := M) (qef_cur_m (M := M) (h1_a a) hmK_eq hm_eqk1 hmB (by have := hsB'; omega))
      (qef_cur_m (M := M) (h0_a a) hmK_eq hm_eqk1n hmB (by have := hsB'; omega))
      hmK_eq hm_eqk1 hmB (by have := hsB'; omega)
    exact (qef_case_m (M := M) (qef_cur_m (M := M) h_eqk_a hmH' hm_eqk hmB (by have := hsB'; omega))
      (qef_cur_m (M := M) (ha_ne a) hmH' hm_eqkn hmB (by have := hsB'; omega)) hmH' hm_eqk hmB
      (by have := hsB'; omega)).mono (fun _ hx => hx)
      (by rw [hq_def, hS_def]; have := hq_le_Q (a := 41000) (b := 107000) (c := 400000) (by omega); omega)
  · obtain ⟨hchain_eq, hchain_dif⟩ := cs24_res_gt_eq_dif_chain τ ξ σ H hmH hvalid' hk hlt
    have h200 : 200 * (schemaMaxTree * (H.formSize + 300)) ≤ 200 * S := by
      rw [← hS_def]; exact cs24_sch_k_le 200 200 (H.formSize + 300) M (Nat.le_refl _) (by omega)
    have hmk_gt : (univVarsAsc Φ).length - k + 1 ≤ q + 1 := by change m - k + 1 ≤ q + 1; omega
    have hm_c : ((univVarsAsc Φ).length - k + 1) * (200 * (schemaMaxTree * (H.formSize + 300))) ≤ 200 * Q := by
      rw [← hQ_def, ← cs24_q1_comm (q := q) (b := 200) (S := S)]; exact Nat.mul_le_mul hmk_gt h200
    have hn_eqk := qef_contra_m (M := M) (qef_iff_mp_m (M := M) (hchain_eq.mono (fun _ hx => hx) hm_c)
      hmH' hm_eqk hm_eqm (by rw [hsek, hsem]; omega)) hneqm hmH' hm_eqk hm_eqm (by rw [hsek, hsem]; omega)
    have hdifk : QEFDerives Φ base defs' avail (H.imp (cond isR difk difk.neg)) (c_dif + 300 * Q) := by
      refine (cs24_res_transport_difk isR M (hchain_dif.mono (fun _ hx => hx) hm_c) hdifm
        hmH' hm_difk hm_difm hsdk hsdm (by omega)).mono (fun _ hx => hx) ?_
      rw [hS_def]; have hq := hq_le_Q (a := 55) (b := 200) (c := 300) (by omega)
      have h1 : 300 * Q = (q + 1) * (300 * S) := (by rw [← hQ_def]; ring); omega
    have hsel := cs24_qef_ite_sel_b isR false M hn_eqk hdifk hmH' hm_eqk hm_v hm_difk
      (by simp only [PForm.formSize]; omega)
    obtain ⟨hg, ha⟩ := cs24_qef_res_coord_gt isR M τ ξ σ H hmH hge hvalid hvalid' hpL hpR hv_ex hdok
      hk hpol_k hlt hsel (by omega)
    refine ⟨hg.mono (fun _ hx => hx) ?_, fun a => (ha a).mono (fun _ hx => hx) ?_⟩
    all_goals rw [hq_def, hS_def]; have := hq_le_Q (a := 6856) (b := 12030) (c := 400000) (by omega); omega

private theorem cs24_qef_res_side_mode {Φ : PCNF} {base : Nat} {defs' avail : List PForm}
    {H : PForm} {P_side P_res : PolicyVars} {c_side c_res : IRMClause} {p_side : IRMLit}
    {ext : List (Nat × LDPol)} {cG cA c_piv : Nat} (M : Nat)
    (hge : pcnfVarBound Φ ≤ base) (hp_side : PolicyValid Φ base defs' P_side)
    (hp_res : PolicyValid Φ base defs' P_res)
    (hwf_side : irmClauseWF Φ.qprefix c_side = true) (hwf_res : irmClauseWF Φ.qprefix c_res = true)
    (hc_side : ((polConj Φ P_side).imp (conClausePForm Φ P_side c_side)) ∈ avail)
    (hsub : ∀ l ∈ c_side.filter (· != p_side), irmInstLitLD Φ.qprefix ext l ∈ c_res)
    (hmH : H.maxVarSucc ≤ base + defs'.length) (hpt_guard : ∀ (k : Nat) (hk : k < (univVarsAsc Φ).length),
      QEFDerives Φ base defs' avail (H.imp (polGuardAt P_side k (GetElem.getElem (univVarsAsc Φ) k hk))) cG)
    (hpt_anno : ∀ (k : Nat) (hk : k < (univVarsAsc Φ).length) (a : Option LDPol),
      QEFDerives Φ base defs' avail (H.imp ((annoVarPForm (P_side.setAt k) (P_side.valAt k) a).imp
        (annoVarPForm (P_res.setAt k) (P_res.valAt k)
          (a.or (irmLookup ext (GetElem.getElem (univVarsAsc Φ) k hk)))))) cA)
    (hpiv : QEFDerives Φ base defs' avail (H.imp (conLitPForm Φ P_side p_side).neg) c_piv)
    (hM : H.formSize + (c_side.length + c_res.length + 1) * (Φ.qprefix.length * 16 + 16) +
      Φ.qprefix.length * 32 + 120 ≤ M) :
    QEFDerives Φ base defs' avail (H.imp (conClausePForm Φ P_res c_res)) ((c_side.length + 1) * ((c_res.length + 1) *
        ((Φ.qprefix.length + 1) * (cG + cA + c_piv + 400 * (schemaMaxTree * M))))) := by
  let S := schemaMaxTree * M; let q := Φ.qprefix.length; let G := conClausePForm Φ P_res c_res
  have hS_def : schemaMaxTree * M = S := rfl; have hq_def : Φ.qprefix.length = q := rfl
  change H.formSize + (c_side.length + c_res.length + 1) * (q * 16 + 16) + q * 32 + 120 ≤ M at hM
  have hql := univVarsAsc_length_le Φ
  have hmG : G.maxVarSucc ≤ base + defs'.length := maxVarSucc_conClausePForm_le hge hp_res hwf_res
  have hsG : G.formSize ≤ c_res.length * (q * 14 + 14) + 1 :=
    Nat.le_trans (formSize_conClausePForm_le Φ P_res c_res) (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1)
  have h_sum14 : c_res.length * (q * 14 + 14) + c_side.length * (q * 14 + 14) + (q * 14 + 14) ≤
      (c_side.length + c_res.length + 1) * (q * 16 + 16) := by
    rw [show c_res.length * (q * 14 + 14) + c_side.length * (q * 14 + 14) + (q * 14 + 14) =
      (c_side.length + c_res.length + 1) * (q * 14 + 14) from by ring]; exact Nat.mul_le_mul_left _ (by omega)
  have hcr_le := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) h_sum14)
  have hcs_le := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) h_sum14)
  have h_one_q := cs24_le_add_one_mul_pub (q * 16 + 16) (c_side.length + c_res.length)
  have hpol : QEFDerives Φ base defs' avail (H.imp (polConj Φ P_side)) ((q + 1) * (cG + 4 * S)) := by
    have hW := qef_wrapAnd_intro H hmH (polGuards Φ P_side) (K := 13)
      (fun g hg => by rcases List.mem_map.mp hg with ⟨⟨w, j⟩, hw, rfl⟩
                      obtain ⟨hj, hwu⟩ := cs24_mem_zipIdx_iff.mp hw; exact maxVarSucc_polGuardAt_le hge hp_side hj hwu)
      (fun g hg => by rcases List.mem_map.mp hg with ⟨⟨w, j⟩, _, rfl⟩; rw [formSize_polGuardAt])
      (fun f hf => by rcases List.mem_map.mp hf with ⟨⟨w, j⟩, hw, rfl⟩
                      obtain ⟨hj, rfl⟩ := cs24_mem_zipIdx_iff.mp hw; exact hpt_guard j hj)
    have hlen : (polGuards Φ P_side).length ≤ q := by
      dsimp only [polGuards]; rw [List.length_map, List.length_zipIdx]; exact hql
    have hlen18 := Nat.mul_le_mul hlen (by omega : 13 + 5 ≤ 18)
    have hk4 := cs24_sch_k_le 4 4 (H.formSize + (polGuards Φ P_side).length * (13 + 5) + 13 + 10)
      M (Nat.le_refl _) (by omega)
    refine hW.mono (fun _ hx => hx) (Nat.mul_le_mul (by omega) ?_); rw [Nat.mul_assoc]; exact Nat.add_le_add_left hk4 _
  have hm_pol := maxVarSucc_polConj_le hge hp_side; have hm_cs := maxVarSucc_conClausePForm_le hge hp_side hwf_side
  have hs_pol : (polConj Φ P_side).formSize ≤ q * 18 + 3 :=
    Nat.le_trans (formSize_polConj_le Φ P_side) (Nat.add_le_add_right (Nat.mul_le_mul_right 18 hql) 3)
  have hs_cs : (conClausePForm Φ P_side c_side).formSize ≤ c_side.length * (q * 14 + 14) + 1 :=
    Nat.le_trans (formSize_conClausePForm_le Φ P_side c_side)
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1)
  have hS_le := cs24_le_add_one_mul_pub S q
  have hH_cs : QEFDerives Φ base defs' avail (H.imp (conClausePForm Φ P_side c_side)) ((q + 1) * (cG + 10 * S)) := by
    have hk1 := cs24_sch_k_le 1 1
      (max H.formSize ((polConj Φ P_side).imp (conClausePForm Φ P_side c_side)).formSize + 1)
      M (Nat.le_refl _) (by simp [PForm.formSize]; omega)
    simp only [Nat.one_mul, hS_def] at hk1; have hk2 := Nat.mul_le_mul_left 2 hk1
    have hq := cs24_q_add_mul_le (q := q) (S := S) (a := 5) (b := 4) (c := 10) (by omega)
    have he1 : (q + 1) * (cG + 4 * S) = (q + 1) * cG + (q + 1) * (4 * S) := by ring
    have he2 : (q + 1) * (cG + 10 * S) = (q + 1) * cG + (q + 1) * (10 * S) := by ring
    refine (qef_mp_m (M := M) (qef_imp_const (QEFDerives.of_avail (Φ := Φ) (base := base) (defs := defs') hc_side)
      hmH (Nat.max_le.mpr ⟨hm_pol, hm_cs⟩)) hpol hmH hm_pol hm_cs (by omega)).mono
      (fun _ hx => hx) (by rw [hS_def]; omega)
  have hfs_G : ∀ g ∈ c_res.map (conLitPForm Φ P_res), g.maxVarSucc ≤ base + defs'.length := fun g hg => by
    rcases List.mem_map.mp hg with ⟨l, hl, rfl⟩
    exact maxVarSucc_conLitPForm_le hge hp_res (cs24_irmClauseWF_mem hwf_res hl).1
  have hk_G : ∀ g ∈ c_res.map (conLitPForm Φ P_res), g.formSize ≤ q * 14 + 11 := fun g hg => by
    rcases List.mem_map.mp hg with ⟨l, _, rfl⟩; exact Nat.le_trans (formSize_conLitPForm_le Φ P_res l) (by omega)
  have h_sL_m : ∀ g ∈ c_side.map (conLitPForm Φ P_side), g.maxVarSucc ≤ base + defs'.length := fun g hg => by
    rcases List.mem_map.mp hg with ⟨l, hl, rfl⟩
    exact maxVarSucc_conLitPForm_le hge hp_side (cs24_irmClauseWF_mem hwf_side hl).1
  have hfs_S : ∀ f ∈ c_side.map (conLitPForm Φ P_side), f.formSize ≤ q * 14 + 11 := fun f hf => by
    rcases List.mem_map.mp hf with ⟨l, _, rfl⟩; exact Nat.le_trans (formSize_conLitPForm_le Φ P_side l) (by omega)
  have h14_eq : q * 14 + 11 + 3 = q * 14 + 14 := rfl
  have h_step : ∀ f ∈ c_side.map (conLitPForm Φ P_side), QEFDerives Φ base defs' avail (H.imp (f.imp G))
      ((c_res.length + 1) * ((q + 1) * (cA + c_piv + 340 * S))) := by
    intro f hf; rcases List.mem_map.mp hf with ⟨l, hl, rfl⟩
    have hm_l := maxVarSucc_conLitPForm_le hge hp_side (cs24_irmClauseWF_mem hwf_side hl).1
    have hs_l : (conLitPForm Φ P_side l).formSize ≤ q * 14 + 11 :=
      Nat.le_trans (formSize_conLitPForm_le Φ P_side l) (by omega)
    by_cases hlp : l = p_side
    · rw [hlp] at hm_l hs_l ⊢
      have hk36 : 36 * (schemaMaxTree * (H.formSize + (conLitPForm Φ P_side p_side).formSize + G.formSize + 15)) ≤
          36 * S := by rw [← hS_def]; exact cs24_sch_k_le 36 36 _ M (Nat.le_refl _) (by omega)
      have hcp := cs24_le_add_one_mul_pub c_piv q
      have hq340 := cs24_q_add_mul_le (q := q) (S := S) (a := 36) (b := 0) (c := 340) (by omega)
      have hmul : (q + 1) * (cA + c_piv + 340 * S) = (q + 1) * cA + (q + 1) * c_piv + (q + 1) * (340 * S) := by ring
      exact (qef_not_to_imp_under hpiv hmH hm_l hmG).mono (fun _ hx => hx)
        (Nat.le_trans (by omega) (cs24_le_add_one_mul_pub _ c_res.length))
    · have hl'_mem := hsub l (List.mem_filter.mpr ⟨hl, by simp [hlp]⟩); let l' := irmInstLitLD Φ.qprefix ext l
      have hl_lt : l'.var < base + defs'.length := Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_prefixVars
        (mem_vars_of_quantOf_eq_some (beq_iff_eq.mp (cs24_irmClauseWF_mem hwf_res hl'_mem).1))) (by omega)
      have h_anno := qef_annoPForm_pointwise (Φ := Φ) (base := base) (defs := defs') (avail := avail)
        (x := l.var) (P₁ := P_side) (P₂ := P_res) (τ₁ := l.annot) (τ₂ := l'.annot) hmH hp_side hp_res
        (fun u i hi hueq hlt_u => by
          have hu_mem : u ∈ univVarsAsc Φ := hueq ▸ List.getElem_mem hi
          have hu_q := mem_univVarsAsc_iff.mp hu_mem
          have hl'_an : irmLookup l'.annot u = (irmLookup l.annot u).or (irmLookup ext u) := by
            dsimp only [l', irmInstLitLD, irmInstAnnotLD]
            rw [cs24_irmLookup_irmCanonAnnot_lt_u Φ.wf_prefix _ hu_q hlt_u, cs24_irmLookup_append]
            cases irmLookup l.annot u <;> rfl
          rw [hl'_an, ← hueq]; exact hpt_anno i hi (irmLookup l.annot (GetElem.getElem (univVarsAsc Φ) i hi)))
      have h_con := qef_conLit_of_anno_imp (l₁ := l) (l₂ := l') rfl rfl h_anno hmH hp_side hp_res hl_lt
      have h_mem : QEFDerives Φ base defs' avail ((conLitPForm Φ P_res l').imp G) _ :=
        qef_wrapOr_mem (Φ := Φ) (base := base) (defs := defs') (avail := avail)
          (c_res.map (conLitPForm Φ P_res)) (List.mem_map.mpr ⟨l', hl'_mem, rfl⟩) hfs_G hk_G
      have hm_l' := maxVarSucc_conLitPForm_le hge hp_res (cs24_irmClauseWF_mem hwf_res hl'_mem).1
      have hs_l' : (conLitPForm Φ P_res l').formSize ≤ q * 14 + 11 :=
        Nat.le_trans (formSize_conLitPForm_le Φ P_res l') (by omega)
      have h_imp := qef_imp_trans_m (M := M) h_con (qef_imp_const h_mem hmH (Nat.max_le.mpr ⟨hm_l', hmG⟩))
        hmH hm_l hm_l' hmG (by omega)
      have hlen_r : (c_res.map (conLitPForm Φ P_res)).length = c_res.length := List.length_map _
      have k250 := cs24_sch_k_le 250 250 (H.formSize + q * 14 + 20) M (Nat.le_refl _) (by omega)
      have k36 : 36 * (schemaMaxTree * (H.formSize + q * 28 + 30)) ≤ 36 * S := by
        rw [← hS_def]; exact cs24_sch_k_le 36 36 _ M (Nat.le_refl _) (by omega)
      have k6 := cs24_sch_k_le 6 6 (c_res.length * (q * 14 + 14) + (q * 14 + 11) + 10) M (Nat.le_refl _) (by omega)
      have k1 : schemaMaxTree * (max H.formSize ((conLitPForm Φ P_res l').imp G).formSize + 1) ≤ S := by
        rw [← hS_def]; exact cs24_sch_mul_le (by simp only [PForm.formSize]; omega)
      have k36M : 36 * (schemaMaxTree * M) = 36 * S := by rw [hS_def]
      have hq250 : (q + 1) * (cA + 250 * schemaMaxTree * (H.formSize + q * 14 + 20)) ≤ (q + 1) * (cA + 250 * S) := by
        refine Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ cA); rw [Nat.mul_assoc]; exact k250
      have h_mem_le : (c_res.map (conLitPForm Φ P_res)).length * (6 * schemaMaxTree *
          ((c_res.map (conLitPForm Φ P_res)).length * (q * 14 + 11 + 3) + (q * 14 + 11) + 10)) ≤
          c_res.length * (6 * S) := by
        rw [hlen_r, h14_eq]; refine Nat.mul_le_mul_left _ ?_; rw [Nat.mul_assoc]; exact k6
      have h6_le : c_res.length * (6 * S) ≤ c_res.length * ((q + 1) * (cA + c_piv + 340 * S)) :=
        Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_right S (by omega : 6 ≤ 340))
          (cs24_le_add_one_mul_pub _ q)) (Nat.mul_le_mul_left _ (by omega)))
      have hq_rest := cs24_q_add_mul_le (q := q) (S := S) (a := 74) (b := 250) (c := 340) (by omega)
      have hcap : (q + 1) * cA + (q + 1) * (340 * S) ≤ (q + 1) * (cA + c_piv + 340 * S) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
      refine h_imp.mono (fun _ hx => hx) (Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hq250 k36)
        (Nat.add_le_add h_mem_le (Nat.mul_le_mul_left 2 k1))) k36M.le) ?_)
      calc (q + 1) * (cA + 250 * S) + 36 * S + (c_res.length * (6 * S) + 2 * S) + 36 * S
          = (q + 1) * cA + (74 * S + (q + 1) * (250 * S)) + c_res.length * (6 * S) := by ring
        _ ≤ 1 * ((q + 1) * (cA + c_piv + 340 * S)) + c_res.length * ((q + 1) * (cA + c_piv + 340 * S)) := by omega
        _ = (c_res.length + 1) * ((q + 1) * (cA + c_piv + 340 * S)) := by ring
  have h_elim : QEFDerives Φ base defs' avail (H.imp ((conClausePForm Φ P_side c_side).imp G)) _ :=
    qef_wrapOr_elim_under H G hmH hmG _ h_sL_m hfs_S h_step
  have h_fin := qef_mp_m (M := M) h_elim hH_cs hmH hm_cs hmG (by omega)
  have hlen_s : (c_side.map (conLitPForm Φ P_side)).length = c_side.length := List.length_map _
  have k24 := cs24_sch_k_le 24 24 (H.formSize + G.formSize + c_side.length * (q * 14 + 14) + (q * 14 + 11) + 10)
    M (Nat.le_refl _) (by omega)
  have ha1 := Nat.le_trans (cs24_le_add_one_mul_pub (24 * S) q) (cs24_le_add_one_mul_pub _ c_res.length)
  have ha2 : 24 * schemaMaxTree * (H.formSize + G.formSize + c_side.length * (q * 14 + 14) + (q * 14 + 11) + 10) ≤
      (c_res.length + 1) * ((q + 1) * (24 * S)) := by
    rw [Nat.mul_assoc]; exact Nat.le_trans k24 (by rw [hS_def]; exact ha1)
  have hq15 := cs24_q_add_mul_le (q := q) (S := S) (a := 3) (b := 10) (c := 15) (by omega)
  have hb0 : (q + 1) * (cG + 10 * S) + 3 * S = (q + 1) * cG + (3 * S + (q + 1) * (10 * S)) := by ring
  have hb0' : (q + 1) * cG + (q + 1) * (15 * S) = (q + 1) * (cG + 15 * S) := by ring
  have hb1 : (q + 1) * (cG + 10 * S) + 3 * S ≤
      (c_side.length + 1) * ((c_res.length + 1) * ((q + 1) * (cG + 15 * S))) := Nat.le_trans (by omega)
    (Nat.le_trans (cs24_le_add_one_mul_pub _ c_res.length) (cs24_le_add_one_mul_pub _ c_side.length))
  have hmul1 := Nat.mul_le_mul_left (c_side.length + 1)
    (Nat.add_le_add_left ha2 ((c_res.length + 1) * ((q + 1) * (cA + c_piv + 340 * S))))
  have hs1 : (c_res.length + 1) * ((q + 1) * (cA + c_piv + 340 * S)) + (c_res.length + 1) * ((q + 1) * (24 * S)) =
      (c_res.length + 1) * ((q + 1) * (cA + c_piv + 364 * S)) := by ring
  have hs2 : (c_side.length + 1) * ((c_res.length + 1) * ((q + 1) * (cA + c_piv + 364 * S))) + (c_side.length + 1) *
      ((c_res.length + 1) * ((q + 1) * (cG + 15 * S))) = (c_side.length + 1) * ((c_res.length + 1) *
      ((q + 1) * (cG + cA + c_piv + 379 * S))) := by ring
  refine h_fin.mono (fun _ hx => hx) ?_; rw [hlen_s, h14_eq, hS_def, hq_def, Nat.add_assoc _ _ (3 * S)]
  refine Nat.le_trans (Nat.add_le_add hmul1 hb1) ?_; rw [hs1, hs2]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))

private structure CS24ResEnv (Φ : PCNF) (base : Nat) (defs avail : List PForm) (P_L P_R : PolicyVars)
    (v M : Nat) (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol)) (c cL cR : IRMClause) : Prop where
  hge : pcnfVarBound Φ ≤ base
  hvalid : pefExtValid base defs
  hvalid' : pefExtValid base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length))
  hpL : PolicyValid Φ base defs P_L
  hpR : PolicyValid Φ base defs P_R
  hv_ex : isExistVar Φ.qprefix v = true
  hdok : irmResolveDomainsOK Φ.qprefix v τ ξ σ = true
  hwfL : irmClauseWF Φ.qprefix cL = true
  hwfR : irmClauseWF Φ.qprefix cR = true
  hwf_c : irmClauseWF Φ.qprefix c = true
  hcL : ((polConj Φ P_L).imp (conClausePForm Φ P_L cL)) ∈ avail
  hcR : ((polConj Φ P_R).imp (conClausePForm Φ P_R cR)) ∈ avail
  hsubL : ∀ l ∈ cL.filter (· != ⟨v, true, irmCanonAnnot Φ.qprefix v (irmBoolAnnot τ ++ ξ)⟩),
    irmInstLitLD Φ.qprefix σ l ∈ c
  hsubR : ∀ l ∈ cR.filter (· != ⟨v, false, irmCanonAnnot Φ.qprefix v (irmBoolAnnot τ ++ σ)⟩),
    irmInstLitLD Φ.qprefix ξ l ∈ c
  hM1 : Φ.qprefix.length * 120 + 1620 ≤ M
  hM2 : (cL.length + cR.length + c.length + 1) * (Φ.qprefix.length * 16 + 16) + Φ.qprefix.length * 72 + 1572 ≤ M

private theorem cs24_res_case_split {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {K L C : PForm} {M q a b c d lenA lenB : Nat} (rT : QEFDerives Φ base defs avail ((L.and K).imp C)
      ((lenA + 1) * ((lenB + 1) * ((q + 1) ^ 3 * (a * (schemaMaxTree * M))))))
    (rF : QEFDerives Φ base defs avail ((L.neg.and K).imp C)
      ((lenA + 1) * ((lenB + 1) * ((q + 1) ^ 3 * (b * (schemaMaxTree * M))))))
    (hmK : K.maxVarSucc ≤ base + defs.length) (hmL : L.maxVarSucc ≤ base + defs.length)
    (hmC : C.maxVarSucc ≤ base + defs.length) (hM : K.formSize + L.formSize + C.formSize + 15 ≤ M)
    (hd : 28 ≤ d) (hsum : a + b + d ≤ c) :
    QEFDerives Φ base defs avail (K.imp C) ((lenA + 1) * ((lenB + 1) * ((q + 1) ^ 3 * (c * (schemaMaxTree * M))))) := by
  set S := schemaMaxTree * M
  have h28 : 28 * S ≤ (lenA + 1) * ((lenB + 1) * ((q + 1) ^ 3 * (d * S))) :=
    Nat.le_trans (by rw [Nat.one_mul]; exact Nat.mul_le_mul_right S hd)
      (Nat.le_trans (Nat.mul_le_mul_right (d * S) (Nat.pow_pos (n := 3) (Nat.succ_pos q)))
        (Nat.le_trans (cs24_le_add_one_mul_pub _ lenB) (cs24_le_add_one_mul_pub _ lenA)))
  have hcase := qef_case_m (M := M) (qef_cur_m (M := M) rT hmK hmL hmC (by omega))
    (qef_cur_m (M := M) rF hmK ((maxVarSucc_neg L) ▸ hmL) hmC (by rw [formSize_neg]; omega)) hmK hmL hmC (by omega)
  have htot : (lenA + 1) * ((lenB + 1) * ((q + 1) ^ 3 * (a * S))) +
      (lenA + 1) * ((lenB + 1) * ((q + 1) ^ 3 * (b * S))) +
      (lenA + 1) * ((lenB + 1) * ((q + 1) ^ 3 * (d * S))) =
      (lenA + 1) * ((lenB + 1) * ((q + 1) ^ 3 * ((a + b + d) * S))) := by ring
  exact hcase.mono (fun _ hx => hx) (Nat.le_trans (by omega)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hsum)))))

private theorem cs24_res_side_finish (isR : Bool) {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P_L P_R : PolicyVars} {v M : Nat} {τ : List (Nat × Bool)} {ξ σ : List (Nat × LDPol)}
    {c cL cR : IRMClause} {H : PForm} {cG cA c_piv a b c0 K : Nat}
    (E : CS24ResEnv Φ base defs avail P_L P_R v M τ ξ σ c cL cR)
    (hmH : H.maxVarSucc ≤ base + (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)).length)
    (hsH : H.formSize ≤ Φ.qprefix.length * 18 + 19) (hcoord : ∀ k (hk : k < (univVarsAsc Φ).length), QEFDerives Φ base
      (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) avail
      (H.imp (polGuardAt (if isR then P_R else P_L) k (GetElem.getElem (univVarsAsc Φ) k hk))) cG ∧
      ∀ (x : Option LDPol), QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) avail
        (H.imp ((annoVarPForm ((if isR then P_R else P_L).setAt k) ((if isR then P_R else P_L).valAt k) x).imp
          (annoVarPForm ((resPolicy Φ (base + defs.length)).setAt k) ((resPolicy Φ (base + defs.length)).valAt k)
            (x.or (irmLookup (if isR then ξ else σ) (GetElem.getElem (univVarsAsc Φ) k hk)))))) cA)
    (hpiv : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) avail
      (H.imp (conLitPForm Φ (if isR then P_R else P_L)
        ⟨v, !isR, irmCanonAnnot Φ.qprefix v (irmBoolAnnot τ ++ if isR then σ else ξ)⟩).neg) c_piv)
    (hk_le : a + b + c0 ≤ K) (hc_le : cG + cA + c_piv + 400 * (schemaMaxTree * M) ≤ a * (schemaMaxTree * M) +
      (Φ.qprefix.length + 1) * (b * (schemaMaxTree * M)) + (Φ.qprefix.length + 1) ^ 2 * (c0 * (schemaMaxTree * M))) :
    let base0 := base + defs.length; let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    QEFDerives Φ base defs' avail (H.imp (conClausePForm Φ (resPolicy Φ base0) c))
      ((cL.length + cR.length + 1) * ((c.length + 1) * ((Φ.qprefix.length + 1) ^ 3 * (K * (schemaMaxTree * M))))) := by
  intro base0 defs'
  let P_res := resPolicy Φ base0; let P_side := if isR then P_R else P_L; let c_side := if isR then cR else cL
  let annSide := irmCanonAnnot Φ.qprefix v (irmBoolAnnot τ ++ if isR then σ else ξ)
  let p_side : IRMLit := ⟨v, !isR, annSide⟩
  have hp_res := policyValid_resPolicy τ ξ σ E.hge E.hvalid E.hv_ex E.hpL E.hpR
  have hpL' := E.hpL.append_right E.hvalid E.hvalid'; have hpR' := E.hpR.append_right E.hvalid E.hvalid'
  have hp_side : PolicyValid Φ base defs' P_side := by cases isR <;> [exact hpL'; exact hpR']
  have hwf_side : irmClauseWF Φ.qprefix c_side = true := by cases isR <;> [exact E.hwfL; exact E.hwfR]
  have hc_side : ((polConj Φ P_side).imp (conClausePForm Φ P_side c_side)) ∈ avail := by
    cases isR <;> [exact E.hcL; exact E.hcR]
  have hsub : ∀ l ∈ c_side.filter (· != p_side), irmInstLitLD Φ.qprefix (if isR then ξ else σ) l ∈ c := by
    cases isR; exact E.hsubL; exact E.hsubR
  have hlen_s : c_side.length ≤ cL.length + cR.length := by
    cases isR; exact Nat.le_add_right _ _; exact Nat.le_add_left _ _
  have hM_le : H.formSize + (c_side.length + c.length + 1) * (Φ.qprefix.length * 16 + 16) +
      Φ.qprefix.length * 32 + 120 ≤ M := by
    have hM2 := E.hM2; have := Nat.mul_le_mul_right (Φ.qprefix.length * 16 + 16)
      (Nat.add_le_add_right (Nat.add_le_add_right hlen_s c.length) 1); omega
  refine (cs24_qef_res_side_mode M E.hge hp_side hp_res hwf_side E.hwf_c hc_side hsub hmH
    (fun k hk => (hcoord k hk).1) (fun k hk x => (hcoord k hk).2 x) hpiv hM_le).mono (fun _ hx => hx) ?_
  set q := Φ.qprefix.length; set S := schemaMaxTree * M
  have h1 : (q + 1) * (cG + cA + c_piv + 400 * S) ≤ (q + 1) ^ 3 * (K * S) := by
    rw [Nat.pow_succ _ 2, Nat.mul_comm ((q + 1) ^ 2) (q + 1), Nat.mul_assoc]
    exact Nat.mul_le_mul_left (q + 1) (Nat.le_trans hc_le (cs24_q2_add_mul_le hk_le))
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ h1)

private theorem cs24_res_env_mvars {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P_L P_R : PolicyVars} {v M : Nat} {τ : List (Nat × Bool)} {ξ σ : List (Nat × LDPol)}
    {c cL cR : IRMClause} (E : CS24ResEnv Φ base defs avail P_L P_R v M τ ξ σ c cL cR) :
    let base0 := base + defs.length; let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let m := (univVarsAsc Φ).length; let P_res := resPolicy Φ base0
    PolicyValid Φ base defs' P_res ∧ PolicyValid Φ base defs' P_L ∧ PolicyValid Φ base defs' P_R ∧
    (PForm.var v).maxVarSucc ≤ base + defs'.length ∧ (PForm.var (resEqVar base0 m)).maxVarSucc ≤ base + defs'.length ∧
    (PForm.var (resEqVar base0 m)).neg.maxVarSucc ≤ base + defs'.length ∧
    (PForm.var (resDifVar base0 m)).maxVarSucc ≤ base + defs'.length ∧
    (polConj Φ P_res).maxVarSucc ≤ base + defs'.length ∧ (polConj Φ P_res).formSize ≤ Φ.qprefix.length * 18 + 3 := by
  intro base0 defs' m P_res; have hlen := resPolicyDefs_length Φ P_L P_R v τ ξ σ base0
  have hp_res := policyValid_resPolicy τ ξ σ E.hge E.hvalid E.hv_ex E.hpL E.hpR
  have hm_v : (PForm.var v).maxVarSucc ≤ base + defs'.length := by
    simp only [PForm.maxVarSucc]; exact Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_prefixVars
      (mem_vars_of_quantOf_eq_some (beq_iff_eq.mp E.hv_ex))) (Nat.le_trans E.hge (Nat.le_add_right _ _))
  have hm_eqm : (PForm.var (resEqVar base0 m)).maxVarSucc ≤ base + defs'.length := by
    dsimp only [defs']; rw [List.length_append, hlen]; simp only [PForm.maxVarSucc]
    have := cs24_resEqVar_lt (base0 := base0) (m := m) (k := m) (Nat.le_refl _); dsimp only [base0] at this ⊢; omega
  have hm_difm : (PForm.var (resDifVar base0 m)).maxVarSucc ≤ base + defs'.length := by
    dsimp only [defs']; rw [List.length_append, hlen]; simp only [PForm.maxVarSucc]
    have := cs24_resDifVar_lt (base0 := base0) (m := m) (k := m) (Nat.le_refl _); dsimp only [base0] at this ⊢; omega
  exact ⟨hp_res, E.hpL.append_right E.hvalid E.hvalid', E.hpR.append_right E.hvalid E.hvalid', hm_v, hm_eqm,
    cs24_hm_neg hm_eqm, hm_difm, maxVarSucc_polConj_le E.hge hp_res,
    Nat.le_trans (formSize_polConj_le Φ _) (Nat.add_le_add_right (Nat.mul_le_mul_right 18 (univVarsAsc_length_le Φ)) 3)⟩

private theorem cs24_res_mode_side (isR : Bool) {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P_L P_R : PolicyVars} {v M : Nat} {τ : List (Nat × Bool)} {ξ σ : List (Nat × LDPol)}
    {c cL cR : IRMClause} {Keq : PForm} (E : CS24ResEnv Φ base defs avail P_L P_R v M τ ξ σ c cL cR)
    (hmKeq : Keq.maxVarSucc ≤ base + (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)).length)
    (hsKeq : Keq.formSize ≤ Φ.qprefix.length * 18 + 9)
    (hKeq_e : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) avail
      (Keq.imp (PForm.var (resEqVar (base + defs.length) (univVarsAsc Φ).length))) (5 * (schemaMaxTree * M)))
    (hKeq_G : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) avail
      (Keq.imp (polConj Φ (resPolicy Φ (base + defs.length)))) (5 * (schemaMaxTree * M))) :
    let base0 := base + defs.length; let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    QEFDerives Φ base defs' avail (((cond isR (PForm.var v) (PForm.var v).neg).and Keq).imp
      (conClausePForm Φ (resPolicy Φ base0) c))
      ((cL.length + cR.length + 1) * ((c.length + 1) *
        ((Φ.qprefix.length + 1) ^ 3 * (290000 * (schemaMaxTree * M))))) := by
  intro base0 defs'; let m := (univVarsAsc Φ).length; let q := Φ.qprefix.length; let S := schemaMaxTree * M
  let vv := PForm.var v; have hS_def : schemaMaxTree * M = S := rfl; have hq_def : Φ.qprefix.length = q := rfl
  have hml := univVarsAsc_length_le Φ; have hM1 := E.hM1; change q * 120 + 1620 ≤ M at hM1
  change Keq.formSize ≤ q * 18 + 9 at hsKeq; obtain ⟨_, hpL', hpR', hm_v, hm_eqm, _, _, hmG, _⟩ := cs24_res_env_mvars E
  have hsv : vv.formSize = 1 := rfl; have hsvn : vv.neg.formSize = 3 := rfl
  let H := (cond isR vv vv.neg).and Keq
  have hm_lit : (cond isR vv vv.neg).maxVarSucc ≤ base + defs'.length := by
    cases isR <;> [exact cs24_hm_neg hm_v; exact hm_v]
  have hs_lit : (cond isR vv vv.neg).formSize ≤ 3 := by cases isR <;> simp [cond, hsv, hsvn]
  have hmH : H.maxVarSucc ≤ base + defs'.length := cs24_hm_and hm_lit hmKeq
  have hsH : H.formSize ≤ q * 18 + 17 := by rw [formSize_and]; omega
  have hmH' : H.maxVarSucc ≤ base + defs.length + (2 + 4 * m) := by
    dsimp only [defs', m] at hmH ⊢; rw [List.length_append, resPolicyDefs_length] at hmH; omega
  obtain ⟨hH_v, hH_K⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs') (avail := avail)
    (cond isR vv vv.neg) Keq H (M := M) rfl hm_lit hmKeq (by omega)
  have hH_eq := qef_trans_m (M := M) hH_K hKeq_e hmH hmKeq hm_eqm (by change max _ (max _ 1) + 1 ≤ M; omega)
  have hH_G := qef_trans_m (M := M) hH_K hKeq_G hmH hmKeq hmG (by omega)
  have hcoord := fun k (hk : k < m) => cs24_qef_res_coord_eq isR M τ ξ σ H hmH' E.hge E.hvalid E.hvalid'
    E.hpL E.hpR E.hv_ex E.hdok hH_G hH_eq hH_v hk (by omega)
  have hpiv : QEFDerives Φ base defs' avail (H.imp (conLitPForm Φ (if isR then P_R else P_L)
      ⟨v, !isR, irmCanonAnnot Φ.qprefix v (irmBoolAnnot τ ++ if isR then σ else ξ)⟩).neg) (48 * S) := by
    cases isR
    · let τL := irmCanonAnnot Φ.qprefix v (irmBoolAnnot τ ++ ξ)
      change QEFDerives Φ base defs' avail (H.imp (conLitPForm Φ P_L ⟨v, true, τL⟩).neg) (48 * S)
      have hs_an : (annoPForm Φ v P_L τL).formSize ≤ q * 14 + 4 :=
        Nat.le_trans (formSize_annoPForm_le Φ v P_L τL) (by omega)
      exact (cs24_qef_not_and_b false M (H := H) (A := annoPForm Φ v P_L τL) (B := vv) hH_v hmH
        (maxVarSucc_annoPForm_le hpL' v τL) hm_v (by rw [hsv]; omega)).mono (fun _ hx => hx) (by rw [hS_def]; omega)
    · let τR := irmCanonAnnot Φ.qprefix v (irmBoolAnnot τ ++ σ)
      change QEFDerives Φ base defs' avail (H.imp (conLitPForm Φ P_R ⟨v, false, τR⟩).neg) (48 * S)
      have hs_an : (annoPForm Φ v P_R τR).formSize ≤ q * 14 + 4 :=
        Nat.le_trans (formSize_annoPForm_le Φ v P_R τR) (by omega)
      have hnnv := (qef_dni_under hH_v hmH hm_v).mono (fun _ hx => hx) (Nat.add_le_add_left (cs24_sch_k_le 5 5 _ M
        (Nat.le_refl _) (by rw [show (cond true (PForm.var v) (PForm.var v).neg).formSize = 1 from rfl]; omega)) _)
      exact (cs24_qef_not_and_b false M (H := H) (A := annoPForm Φ v P_R τR) (B := vv.neg) hnnv hmH
        (maxVarSucc_annoPForm_le hpR' v τR) (cs24_hm_neg hm_v) (by rw [hsvn]; omega)).mono
        (fun _ hx => hx) (by rw [hS_def]; omega)
  exact cs24_res_side_finish isR E hmH (by change H.formSize ≤ q * 18 + 19; omega) hcoord hpiv
    (by omega : 15000 + 260000 + 0 ≤ 290000) (by rw [hq_def, hS_def]; ring_nf; omega)

private theorem cs24_res_lock_side (isR : Bool) {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {P_L P_R : PolicyVars} {v M : Nat} {τ : List (Nat × Bool)} {ξ σ : List (Nat × LDPol)}
    {c cL cR : IRMClause} {Kneq : PForm} (E : CS24ResEnv Φ base defs avail P_L P_R v M τ ξ σ c cL cR)
    (hmKneq : Kneq.maxVarSucc ≤ base + (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)).length)
    (hsKneq : Kneq.formSize ≤ Φ.qprefix.length * 18 + 11)
    (hKneq_ne : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) avail
      (Kneq.imp (PForm.var (resEqVar (base + defs.length) (univVarsAsc Φ).length)).neg) (5 * (schemaMaxTree * M)))
    (hKneq_G : QEFDerives Φ base (defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ (base + defs.length)) avail
      (Kneq.imp (polConj Φ (resPolicy Φ (base + defs.length)))) (5 * (schemaMaxTree * M))) :
    let base0 := base + defs.length; let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let difm := PForm.var (resDifVar base0 (univVarsAsc Φ).length)
    QEFDerives Φ base defs' avail (((cond isR difm difm.neg).and Kneq).imp (conClausePForm Φ (resPolicy Φ base0) c))
      ((cL.length + cR.length + 1) * ((c.length + 1) *
        ((Φ.qprefix.length + 1) ^ 3 * (900000 * (schemaMaxTree * M))))) := by
  intro base0 defs' difm; let m := (univVarsAsc Φ).length; let q := Φ.qprefix.length; let S := schemaMaxTree * M
  let vv := PForm.var v; have hS_def : schemaMaxTree * M = S := rfl; have hq_def : Φ.qprefix.length = q := rfl
  have hml := univVarsAsc_length_le Φ; have hM1 := E.hM1; change q * 120 + 1620 ≤ M at hM1
  change Kneq.formSize ≤ q * 18 + 11 at hsKneq; obtain ⟨_, hpL', hpR', hm_v, _, hm_neqm, hm_difm, hmG, _⟩ :=
    cs24_res_env_mvars E
  have hsv : vv.formSize = 1 := rfl; have hsvn : vv.neg.formSize = 3 := rfl
  have hsdm : difm.formSize = 1 := rfl; have hsdmn : difm.neg.formSize = 3 := rfl
  let H := (cond isR difm difm.neg).and Kneq
  have hm_lit : (cond isR difm difm.neg).maxVarSucc ≤ base + defs'.length := by
    cases isR <;> [exact cs24_hm_neg hm_difm; exact hm_difm]
  have hs_lit : (cond isR difm difm.neg).formSize ≤ 3 := by cases isR <;> simp [cond, hsdm, hsdmn]
  have hmH : H.maxVarSucc ≤ base + defs'.length := cs24_hm_and hm_lit hmKneq
  have hsH : H.formSize ≤ q * 18 + 19 := by rw [formSize_and]; omega
  have hmH' : H.maxVarSucc ≤ base + defs.length + (2 + 4 * m) := by
    dsimp only [defs', m] at hmH ⊢; rw [List.length_append, resPolicyDefs_length] at hmH; omega
  obtain ⟨hH_dif, hH_K⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs') (avail := avail)
    (cond isR difm difm.neg) Kneq H (M := M) rfl hm_lit hmKneq (by omega)
  have hH_neq := qef_trans_m (M := M) hH_K hKneq_ne hmH hmKneq hm_neqm (by change max _ (max _ 3) + 1 ≤ M; omega)
  have hH_G := qef_trans_m (M := M) hH_K hKneq_G hmH hmKneq hmG (by omega)
  have hcoord := fun k (hk : k < m) => cs24_qef_res_coord_neq isR M τ ξ σ H hmH' E.hge E.hvalid E.hvalid'
    E.hpL E.hpR E.hv_ex E.hdok hH_G hH_neq hH_dif hk (by omega)
  have hpiv : QEFDerives Φ base defs' avail (H.imp (conLitPForm Φ (if isR then P_R else P_L)
      ⟨v, !isR, irmCanonAnnot Φ.qprefix v (irmBoolAnnot τ ++ if isR then σ else ξ)⟩).neg)
      ((q + 1) ^ 2 * (900 * S) + 64 * S) := by
    cases isR
    · let τL := irmCanonAnnot Φ.qprefix v (irmBoolAnnot τ ++ ξ)
      change QEFDerives Φ base defs' avail (H.imp (conLitPForm Φ P_L ⟨v, true, τL⟩).neg)
        ((q + 1) ^ 2 * (900 * S) + 64 * S)
      have hm_anL : (annoPForm Φ v P_L τL).maxVarSucc ≤ base + defs'.length := maxVarSucc_annoPForm_le hpL' v τL
      have hs_an : (annoPForm Φ v P_L τL).formSize ≤ q * 14 + 4 :=
        Nat.le_trans (formSize_annoPForm_le Φ v P_L τL) (by omega)
      have h900 : 900 * (schemaMaxTree * (H.formSize + Φ.qprefix.length * 28 + 400)) ≤ 900 * S := by
        rw [← hS_def]; exact cs24_sch_k_le 900 900 (H.formSize + q * 28 + 400) M (Nat.le_refl _) (by omega)
      have hlk : QEFDerives Φ base defs' avail (H.imp ((PForm.var (resEqVar base0 (univVarsAsc Φ).length)).neg.imp
          ((PForm.var (resDifVar base0 (univVarsAsc Φ).length)).neg.imp (annoPForm Φ v P_L τL).neg))) _ :=
        (qef_res_lockL_neg_anno (avail := avail) τ ξ σ H hmH' E.hvalid E.hvalid'
          E.hpL E.hv_ex E.hdok (Nat.le_refl m)).mono (fun _ hx => hx)
          (Nat.mul_le_mul (show m + 1 ≤ q + 1 by omega) (Nat.mul_le_mul (Nat.le_refl _) h900))
      have h_s1 := qef_mp_m (M := M) hlk hH_neq hmH hm_neqm (cs24_hm_imp (cs24_hm_neg hm_difm) (cs24_hm_neg hm_anL))
        (by simp only [PForm.formSize, formSize_neg]; omega)
      have h_an := qef_mp_m (M := M) h_s1 hH_dif hmH (cs24_hm_neg hm_difm) (cs24_hm_neg hm_anL)
        (by simp only [PForm.formSize, formSize_neg]; omega)
      exact (cs24_qef_not_and_b true M (H := H) (A := annoPForm Φ v P_L τL) (B := vv) h_an hmH hm_anL hm_v
        (by rw [hsv]; omega)).mono (fun _ hx => hx)
        (by rw [hq_def, hS_def, ← Nat.mul_assoc (q + 1), ← Nat.pow_two]; omega)
    · let τR := irmCanonAnnot Φ.qprefix v (irmBoolAnnot τ ++ σ)
      change QEFDerives Φ base defs' avail (H.imp (conLitPForm Φ P_R ⟨v, false, τR⟩).neg)
        ((q + 1) ^ 2 * (900 * S) + 64 * S)
      have hm_anR : (annoPForm Φ v P_R τR).maxVarSucc ≤ base + defs'.length := maxVarSucc_annoPForm_le hpR' v τR
      have hs_an : (annoPForm Φ v P_R τR).formSize ≤ q * 14 + 4 :=
        Nat.le_trans (formSize_annoPForm_le Φ v P_R τR) (by omega)
      have h550 : 550 * (schemaMaxTree * (H.formSize + Φ.qprefix.length * 28 + 400)) ≤ 550 * S := by
        rw [← hS_def]; exact cs24_sch_k_le 550 550 (H.formSize + q * 28 + 400) M (Nat.le_refl _) (by omega)
      have hlk : QEFDerives Φ base defs' avail (H.imp (difm.imp (annoPForm Φ v P_R τR).neg)) _ :=
        (qef_res_lockR_neg_anno (avail := avail) τ ξ σ H hmH' E.hvalid E.hvalid'
          E.hpR E.hv_ex E.hdok (Nat.le_refl m)).mono (fun _ hx => hx)
          (Nat.mul_le_mul (show m + 1 ≤ q + 1 by omega) (Nat.mul_le_mul (Nat.le_refl _) h550))
      have h_an := qef_mp_m (M := M) hlk hH_dif hmH hm_difm (cs24_hm_neg hm_anR)
        (by simp only [formSize_neg]; omega)
      exact (cs24_qef_not_and_b true M (H := H) (A := annoPForm Φ v P_R τR) (B := vv.neg) h_an hmH hm_anR
        (cs24_hm_neg hm_v) (by rw [hsvn]; omega)).mono (fun _ hx => hx) (by
          rw [hq_def, hS_def, ← Nat.mul_assoc (q + 1), ← Nat.pow_two]
          have := Nat.mul_le_mul_left ((q + 1) ^ 2) (Nat.mul_le_mul_right S (by omega : 550 ≤ 900)); omega)
  exact cs24_res_side_finish isR E hmH hsH hcoord hpiv (by omega : 5000 + 800000 + 900 ≤ 900000)
    (by rw [hq_def, hS_def]; ring_nf; omega)

/-- **CS24 Section 5 Resolution Simulation (`IRM-calc.resolve ≤_p EF + ∀-red`):**
Constructively simulates `.resolve v τ ξ σ iL iR c` under `resPolicyDefs` in polynomial QEF size. -/
theorem qef_simulates_irmStep_resolve {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {prev : List IRMClause} {v : Nat} {τ : List (Nat × Bool)} {ξ σ : List (Nat × LDPol)}
    {iL iR : Nat} {c cL cR : IRMClause} {P_L P_R : PolicyVars}
    (hge : pcnfVarBound Φ ≤ base) (hvalid : pefExtValid base defs)
    (hgetL : prev[iL]? = some cL) (hgetR : prev[iR]? = some cR)
    (hwfL : irmClauseWF Φ.qprefix cL = true) (hwfR : irmClauseWF Φ.qprefix cR = true)
    (hpL : PolicyValid Φ base defs P_L) (hpR : PolicyValid Φ base defs P_R)
    (hcL : ((polConj Φ P_L).imp (conClausePForm Φ P_L cL)) ∈ avail)
    (hcR : ((polConj Φ P_R).imp (conClausePForm Φ P_R cR)) ∈ avail)
    (hstep : IRMStep.isValid Φ prev (.resolve v τ ξ σ iL iR c) = true) :
    let base0 := base + defs.length; let defs' := defs ++ resPolicyDefs Φ P_L P_R v τ ξ σ base0
    let P_res := resPolicy Φ base0
    pefExtValid base defs' ∧ PolicyValid Φ base defs' P_res ∧
    QEFDerives Φ base defs' avail ((polConj Φ P_res).imp (conClausePForm Φ P_res c))
      ((cL.length + cR.length + 1) * ((c.length + 1) * ((Φ.qprefix.length + 1) ^ 3 * (6000000 * (schemaMaxTree *
        ((cL.length + cR.length + c.length + 1) * (Φ.qprefix.length * 40 + 40) + 1500)))))) := by
  intro base0 defs' P_res
  simp only [IRMStep.isValid, hgetL, hgetR, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hstep
  obtain ⟨hv_ex, hdok, hwf_c, hpL_mem, hpR_mem, heq_c⟩ := hstep
  have hv_lt_base : v < base := Nat.lt_of_lt_of_le
    (lt_pcnfVarBound_of_mem_prefixVars (mem_vars_of_quantOf_eq_some (beq_iff_eq.mp hv_ex))) hge
  have hvalid' := pefExtValid_append base defs _ hvalid
    (pefExtValid_resPolicyDefs τ ξ σ (Nat.lt_of_lt_of_le hv_lt_base (Nat.le_add_right _ _)) hpL hpR)
  let m := (univVarsAsc Φ).length; let q := Φ.qprefix.length
  let M := (cL.length + cR.length + c.length + 1) * (q * 40 + 40) + 1500
  have hsubL : ∀ l ∈ cL.filter (· != ⟨v, true, irmCanonAnnot Φ.qprefix v (irmBoolAnnot τ ++ ξ)⟩),
      irmInstLitLD Φ.qprefix σ l ∈ c := fun l hl =>
    cs24_irmClauseEq_mem_symm heq_c _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, rfl⟩))
  have hsubR : ∀ l ∈ cR.filter (· != ⟨v, false, irmCanonAnnot Φ.qprefix v (irmBoolAnnot τ ++ σ)⟩),
      irmInstLitLD Φ.qprefix ξ l ∈ c := fun l hl =>
    cs24_irmClauseEq_mem_symm heq_c _ (List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩))
  have hcL_pos : 1 ≤ cL.length := List.length_pos_of_ne_nil (fun h => by rw [h] at hpL_mem; simp at hpL_mem)
  have hcR_pos : 1 ≤ cR.length := List.length_pos_of_ne_nil (fun h => by rw [h] at hpR_mem; simp at hpR_mem)
  have hlen3 : 3 ≤ cL.length + cR.length + c.length + 1 := by omega
  have hM_q120 : Φ.qprefix.length * 120 + 1620 ≤ M := Nat.le_trans
    (by change q * 120 + 1620 ≤ 3 * (q * 40 + 40) + 1500; omega)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen3) 1500)
  have hM_40_16 : (cL.length + cR.length + c.length + 1) * (Φ.qprefix.length * 16 + 16) +
      Φ.qprefix.length * 72 + 1572 ≤ M := by
    change _ * (q * 16 + 16) + q * 72 + 1572 ≤ M; have h1 : q * 72 + 72 = 3 * (q * 24 + 24) := by ring
    have h2 : q * 72 + 72 ≤ (cL.length + cR.length + c.length + 1) * (q * 24 + 24) := by
      rw [h1]; exact Nat.mul_le_mul_right _ hlen3
    have h3 : (cL.length + cR.length + c.length + 1) * (q * 16 + 16) +
        (cL.length + cR.length + c.length + 1) * (q * 24 + 24) + 1500 = M := by dsimp [M]; ring
    omega
  let E : CS24ResEnv Φ base defs avail P_L P_R v M τ ξ σ c cL cR :=
    ⟨hge, hvalid, hvalid', hpL, hpR, hv_ex, hdok, hwfL, hwfR, hwf_c, hcL, hcR, hsubL, hsubR, hM_q120, hM_40_16⟩
  obtain ⟨hp_res, _, _, hm_v, hm_eqm, hm_neqm, hm_difm, hmG, hsG⟩ := cs24_res_env_mvars E
  refine ⟨hvalid', hp_res, ?_⟩; let G := polConj Φ P_res; let C := conClausePForm Φ P_res c
  let eqm := PForm.var (resEqVar base0 m); let difm := PForm.var (resDifVar base0 m); let vv := PForm.var v
  change G.maxVarSucc ≤ base + defs'.length at hmG; change G.formSize ≤ q * 18 + 3 at hsG
  change q * 120 + 1620 ≤ M at hM_q120
  have hmC : C.maxVarSucc ≤ base + defs'.length := maxVarSucc_conClausePForm_le hge hp_res hwf_c
  have hml := univVarsAsc_length_le Φ
  have hsC : C.formSize ≤ c.length * (q * 14 + 14) + 1 :=
    Nat.le_trans (formSize_conClausePForm_le Φ P_res c) (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1)
  have hsem : eqm.formSize = 1 := rfl; have hsemn : eqm.neg.formSize = 3 := rfl
  have hC_M : C.formSize + q * 36 + 30 ≤ M := by
    change (cL.length + cR.length + c.length + 1) * (q * 16 + 16) + q * 72 + 1572 ≤ M at hM_40_16
    have := Nat.le_trans hsC (Nat.add_le_add_right (Nat.mul_le_mul
      (by omega : c.length ≤ cL.length + cR.length + c.length + 1) (by omega : q * 14 + 14 ≤ q * 16 + 16)) 1); omega
  let Keq := eqm.and G; have hmKeq : Keq.maxVarSucc ≤ base + defs'.length := cs24_hm_and hm_eqm hmG
  have hsKeq : Keq.formSize ≤ q * 18 + 9 := by rw [formSize_and, hsem]; omega
  obtain ⟨hKeq_e, hKeq_G⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs') (avail := avail)
    eqm G Keq (M := M) rfl hm_eqm hmG (Nat.le_trans (by rw [hsem]; omega) hM_q120)
  have h_eqm_C := cs24_res_case_split (cs24_res_mode_side true E hmKeq hsKeq hKeq_e hKeq_G)
    (cs24_res_mode_side false E hmKeq hsKeq hKeq_e hKeq_G) hmKeq hm_v hmC
    (by change Keq.formSize + vv.formSize + C.formSize + 15 ≤ M; rw [show vv.formSize = 1 from rfl]; omega)
    (by omega : 28 ≤ 20000) (by omega : 290000 + 290000 + 20000 ≤ 600000)
  let Kneq := eqm.neg.and G; have hmKneq : Kneq.maxVarSucc ≤ base + defs'.length := cs24_hm_and hm_neqm hmG
  have hsKneq : Kneq.formSize ≤ q * 18 + 11 := by rw [formSize_and, hsemn]; omega
  obtain ⟨hKneq_ne, hKneq_G⟩ := qef_ctx_m (Φ := Φ) (base := base) (defs := defs') (avail := avail)
    eqm.neg G Kneq (M := M) rfl hm_neqm hmG (Nat.le_trans (by rw [hsemn]; omega) hM_q120)
  have h_neqm_C := cs24_res_case_split (cs24_res_lock_side true E hmKneq hsKneq hKneq_ne hKneq_G)
    (cs24_res_lock_side false E hmKneq hsKneq hKneq_ne hKneq_G) hmKneq hm_difm hmC
    (by change Kneq.formSize + difm.formSize + C.formSize + 15 ≤ M; rw [show difm.formSize = 1 from rfl]; omega)
    (by omega : 28 ≤ 100000) (by omega : 900000 + 900000 + 100000 ≤ 1900000)
  have h_fin_M : G.formSize + eqm.formSize + C.formSize + 15 ≤ M := by rw [hsem]; omega
  exact cs24_res_case_split h_eqm_C h_neqm_C hmG hm_eqm hmC h_fin_M
    (by omega : 28 ≤ 3500000) (by omega : 600000 + 1900000 + 3500000 ≤ 6000000)

/-! ## Section 4: Proof Lifting, Simulation Theorems 4.15 & 5.9, Corollaries, and Atlas -/

/-- Per-step `QEFDerives` cost upper bound for simulating `IR(M)-calc` derivations. -/
def cs24StepCost (Φ : PCNF) (S : Nat) : Nat := 20000000000 * schemaMaxTree * (S + 1) ^ 3 * (Φ.qprefix.length + 1) ^ 4

private theorem cs24_box_cost_le {Φ : PCNF} {S a b c K C A : Nat} (ha : a ≤ 2 * (S + 1)) (hb : b ≤ S + 1)
    (hc : c ≤ (Φ.qprefix.length + 1) ^ 3) (hA : A ≤ C * ((S + 1) * (Φ.qprefix.length + 1)))
    (hKC : 2 * K * C ≤ 20000000000) : a * (b * (c * (K * (schemaMaxTree * A)))) ≤ cs24StepCost Φ S := by
  have h1 := Nat.mul_le_mul ha (Nat.mul_le_mul hb (Nat.mul_le_mul hc
    (Nat.mul_le_mul_left K (Nat.mul_le_mul_left schemaMaxTree hA))))
  have h2 : (2 * (S + 1)) * ((S + 1) * ((Φ.qprefix.length + 1) ^ 3 *
      (K * (schemaMaxTree * (C * ((S + 1) * (Φ.qprefix.length + 1))))))) =
      (2 * K * C) * schemaMaxTree * (S + 1) ^ 3 * (Φ.qprefix.length + 1) ^ 4 := by ring
  rw [h2] at h1; exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hKC)))
private theorem cs24_pair_box_le {S a b q k : Nat} (hq : 1 ≤ q) (ha : a ≤ S) (hb : b ≤ S) (hk : k ≤ 4) :
    (a + b + 1) * q + k ≤ 6 * ((S + 1) * q) := by
  have hm := Nat.mul_le_mul_right q (by omega : a + b + 1 ≤ 2 * (S + 1))
  have hk4 : k ≤ 4 * ((S + 1) * q) := Nat.le_trans hk (Nat.mul_le_mul_left 4 (Nat.mul_pos (Nat.succ_pos _) hq))
  have hr : (2 * (S + 1)) * q + 4 * ((S + 1) * q) = 6 * ((S + 1) * q) := by ring
  omega
private theorem cs24_irmClauseWF_of_isValid {Φ : PCNF} {prev : List IRMClause} {s : IRMStep}
    (hv : s.isValid Φ prev = true) : irmClauseWF Φ.qprefix s.clause = true := by
  cases s with
  | inst _ _ _ => simp only [IRMStep.isValid, Bool.and_eq_true] at hv; exact hv.1
  | axiomClause _ _ | resolve _ _ _ _ _ _ _ | merge _ _ _ _ _ _ =>
      simp only [IRMStep.isValid, Bool.and_eq_true] at hv; exact hv.1.2
private structure CS24SimTrace (Φ : PCNF) (base : Nat) (clauses : List IRMClause) where
  defs : List PForm
  entries : List (IRMClause × PolicyVars)
  steps : List QEFStep
  hvalid : pefExtValid base defs
  hlen : entries.length = clauses.length
  hpair : ∀ i (hi : i < clauses.length), (entries[i]'(hlen ▸ hi)).1 = clauses[i]'hi ∧
    irmClauseWF Φ.qprefix (clauses[i]'hi) = true ∧ PolicyValid Φ base defs (entries[i]'(hlen ▸ hi)).2 ∧
    (polConj Φ (entries[i]'(hlen ▸ hi)).2).imp
      (conClausePForm Φ (entries[i]'(hlen ▸ hi)).2 (clauses[i]'hi)) ∈ steps.map QEFStep.formula
  hsteps_val : qefStepsValid Φ base defs [] steps = true

private theorem cs24_step_prem {Φ : PCNF} {base S : Nat} {prev : List IRMClause}
    (tr : CS24SimTrace Φ base prev) (hprev : ∀ c ∈ prev, c.length ≤ S) {idx : Nat} {c : IRMClause}
    (hget : prev[idx]? = some c) :
    let e := tr.entries[idx]'(tr.hlen ▸ (List.getElem?_eq_some_iff.mp hget).1)
    c.length ≤ S ∧ irmClauseWF Φ.qprefix c = true ∧ PolicyValid Φ base tr.defs e.2 ∧
      (polConj Φ e.2).imp (conClausePForm Φ e.2 c) ∈ tr.steps.map QEFStep.formula := by
  obtain ⟨hidx, hc⟩ := List.getElem?_eq_some_iff.mp hget; have hp := tr.hpair idx hidx; rw [hc] at hp
  exact ⟨hprev c (List.mem_of_getElem? hget), hp.2.1, hp.2.2.1, hp.1 ▸ hp.2.2.2⟩

private theorem cs24_trace_extend {Φ : PCNF} {base : Nat} {prev : List IRMClause}
    (tr : CS24SimTrace Φ base prev) {newDefs : List PForm} {P_new : PolicyVars} {c_new : IRMClause}
    {cost : Nat} (hvalid' : pefExtValid base (tr.defs ++ newDefs)) (hwf_new : irmClauseWF Φ.qprefix c_new = true)
    (hp_new : PolicyValid Φ base (tr.defs ++ newDefs) P_new) (hder : QEFDerives Φ base (tr.defs ++ newDefs)
      (tr.steps.map QEFStep.formula) ((polConj Φ P_new).imp (conClausePForm Φ P_new c_new)) cost) :
    ∃ tr' : CS24SimTrace Φ base (prev ++ [c_new]), tr'.defs = tr.defs ++ newDefs ∧
      PForm.listFormSize (tr'.steps.map QEFStep.formula) ≤
        PForm.listFormSize (tr.steps.map QEFStep.formula) + cost := by
  have hpre_val := qefStepsValid_append_defs Φ base tr.defs newDefs tr.hvalid hvalid' tr.steps tr.hsteps_val
  obtain ⟨ext, hval_ext, _, hmem_ext⟩ := hder tr.steps hpre_val (fun _ hx => hx)
  refine ⟨⟨tr.defs ++ newDefs, tr.entries ++ [(c_new, P_new)], tr.steps ++ ext, hvalid',
    by simp [tr.hlen], fun i hi => ?_, hval_ext⟩, rfl, by rw [List.map_append, PForm.listFormSize_append]; omega⟩
  by_cases hlt : i < prev.length
  · have hp_i := tr.hpair i hlt; rw [List.getElem_append_left (tr.hlen ▸ hlt), List.getElem_append_left hlt]
    exact ⟨hp_i.1, hp_i.2.1, hp_i.2.2.1.append_right tr.hvalid hvalid',
      by rw [List.map_append]; exact List.mem_append_left _ hp_i.2.2.2⟩
  · have hi_eq : i = prev.length := by simp only [List.length_append, List.length_singleton] at hi; omega
    subst hi_eq; rw [List.getElem_append_right (by rw [tr.hlen]), List.getElem_append_right (Nat.le_refl _)]
    simp only [tr.hlen, Nat.sub_self, List.getElem_cons_zero]; exact ⟨trivial, hwf_new, hp_new, hmem_ext⟩

private def cs24StepSizeOK (S : Nat) (s : IRMStep) : Prop :=
  s.clause.length ≤ S ∧ match s with | .axiomClause raw _ => raw.length ≤ S | _ => True
private theorem cs24_sim_step_resolve {Φ : PCNF} {base S : Nat} (hge : pcnfVarBound Φ ≤ base)
    {prev : List IRMClause} (tr : CS24SimTrace Φ base prev) {v : Nat} {τ : List (Nat × Bool)}
    {ξ σ : List (Nat × LDPol)} {iL iR : Nat} {c : IRMClause} (hs_c : c.length ≤ S)
    (hs_val : (IRMStep.resolve v τ ξ σ iL iR c).isValid Φ prev = true) (hprev_len : ∀ c ∈ prev, c.length ≤ S) :
    ∃ tr' : CS24SimTrace Φ base (prev ++ [c]), tr'.defs.length ≤ tr.defs.length + 4 * (Φ.qprefix.length + 1) ∧
      PForm.listFormSize tr'.defs ≤ PForm.listFormSize tr.defs + 560 * (Φ.qprefix.length + 1) ∧
      PForm.listFormSize (tr'.steps.map QEFStep.formula) ≤
        PForm.listFormSize (tr.steps.map QEFStep.formula) + cs24StepCost Φ S := by
  have hwf_s := cs24_irmClauseWF_of_isValid hs_val; have hu := univVarsAsc_length_le Φ
  have h1_Nq : 1 ≤ (S + 1) * (Φ.qprefix.length + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  obtain ⟨cL, hgetL⟩ := Option.ne_none_iff_exists'.mp (show prev[iL]? ≠ none from fun hn => by
    simp only [IRMStep.isValid, hn, Bool.and_false] at hs_val; cases hs_val)
  obtain ⟨cR, hgetR⟩ := Option.ne_none_iff_exists'.mp (show prev[iR]? ≠ none from fun hn => by
    simp only [IRMStep.isValid, hgetL, hn, Bool.and_false] at hs_val; cases hs_val)
  obtain ⟨hcL_len, hwfL, hpL, hmemL⟩ := cs24_step_prem tr hprev_len hgetL
  obtain ⟨hcR_len, hwfR, hpR, hmemR⟩ := cs24_step_prem tr hprev_len hgetR
  obtain ⟨hval', hp', hder⟩ := qef_simulates_irmStep_resolve
    hge tr.hvalid hgetL hgetR hwfL hwfR hpL hpR hmemL hmemR hs_val
  obtain ⟨tr', hdefs', hsteps'⟩ := cs24_trace_extend tr hval' hwf_s hp' hder
  have hiL := (List.getElem?_eq_some_iff.mp hgetL).1; have hiR := (List.getElem?_eq_some_iff.mp hgetR).1
  have hlen_rp := resPolicyDefs_length Φ (tr.entries[iL]'(tr.hlen ▸ hiL)).2
    (tr.entries[iR]'(tr.hlen ▸ hiR)).2 v τ ξ σ (base + tr.defs.length)
  have hfs_rp := resPolicyDefs_listFormSize_le Φ (tr.entries[iL]'(tr.hlen ▸ hiL)).2
    (tr.entries[iR]'(tr.hlen ▸ hiR)).2 v τ ξ σ (base + tr.defs.length)
  have h1500 : 1500 ≤ 1500 * ((S + 1) * (Φ.qprefix.length + 1)) := Nat.le_mul_of_pos_right 1500 h1_Nq
  have hm := Nat.mul_le_mul (by omega : cL.length + cR.length + c.length + 1 ≤ 3 * (S + 1))
    (by omega : Φ.qprefix.length * 40 + 40 ≤ 40 * (Φ.qprefix.length + 1))
  have h1620 : (3 * (S + 1)) * (40 * (Φ.qprefix.length + 1)) + 1500 * ((S + 1) * (Φ.qprefix.length + 1)) =
      1620 * ((S + 1) * (Φ.qprefix.length + 1)) := by ring
  have hadd := Nat.add_le_add hm h1500; rw [h1620] at hadd
  refine ⟨tr', by rw [hdefs', List.length_append, hlen_rp]; omega, by rw [hdefs', PForm.listFormSize_append]; omega,
    Nat.le_trans hsteps' (Nat.add_le_add_left (cs24_box_cost_le (K := 6000000) (C := 1620)
      (by omega) (by omega) (Nat.le_refl _) hadd (by decide)) _)⟩
private theorem cs24_sim_step {Φ : PCNF} {base S : Nat} (hge : pcnfVarBound Φ ≤ base)
    {prev : List IRMClause} (tr : CS24SimTrace Φ base prev) {s : IRMStep}
    (hs_val : s.isValid Φ prev = true) (hs_ok : cs24StepSizeOK S s) (hprev_len : ∀ c ∈ prev, c.length ≤ S) :
    ∃ tr' : CS24SimTrace Φ base (prev ++ [s.clause]), tr'.defs.length ≤ tr.defs.length + 4 * (Φ.qprefix.length + 1) ∧
      PForm.listFormSize tr'.defs ≤ PForm.listFormSize tr.defs + 560 * (Φ.qprefix.length + 1) ∧
      PForm.listFormSize (tr'.steps.map QEFStep.formula) ≤
        PForm.listFormSize (tr.steps.map QEFStep.formula) + cs24StepCost Φ S := by
  have hwf_s := cs24_irmClauseWF_of_isValid hs_val; have h1_q : 1 ≤ Φ.qprefix.length + 1 := Nat.succ_pos _
  have h1_Nq : 1 ≤ (S + 1) * (Φ.qprefix.length + 1) := Nat.mul_pos (Nat.succ_pos _) h1_q
  have hN_Nq : S + 1 ≤ (S + 1) * (Φ.qprefix.length + 1) := Nat.le_mul_of_pos_right _ h1_q
  have hq_Nq : Φ.qprefix.length + 1 ≤ (S + 1) * (Φ.qprefix.length + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hq_q3 : Φ.qprefix.length + 1 ≤ (Φ.qprefix.length + 1) ^ 3 := Nat.le_self_pow (by decide) _
  have hq2_q3 : (Φ.qprefix.length + 1) * (Φ.qprefix.length + 1) ≤ (Φ.qprefix.length + 1) ^ 3 := by
    rw [Nat.pow_succ, Nat.pow_two]; exact Nat.le_mul_of_pos_right _ h1_q
  have hu := univVarsAsc_length_le Φ
  cases s with
  | axiomClause raw c =>
      obtain ⟨ξ, _, hval', hp', hder⟩ := qef_simulates_irmStep_axiom
        (avail := tr.steps.map QEFStep.formula) hge tr.hvalid hs_val
      obtain ⟨tr', hdefs', hsteps'⟩ := cs24_trace_extend tr hval' hwf_s hp' hder
      have hlen_ad := axiomPolicyDefs_length Φ ξ; have hfs_ad := axiomPolicyDefs_listFormSize_le Φ ξ
      have hs_c : c.length ≤ S := hs_ok.1; have hs_raw : raw.length ≤ S := hs_ok.2
      refine ⟨tr', by rw [hdefs', List.length_append, hlen_ad]; omega, by rw [hdefs', PForm.listFormSize_append]; omega,
        Nat.le_trans hsteps' (Nat.add_le_add_left (by
          simp only [Nat.mul_assoc]
          have hcq := Nat.mul_le_mul_right (Φ.qprefix.length + 1) (by omega : c.length ≤ S + 1)
          exact cs24_box_cost_le (C := 63) (by omega) (by omega) hq_q3 (by omega) (by decide)) _)⟩
  | inst idx ξ c =>
      obtain ⟨c₀, hget⟩ := Option.ne_none_iff_exists'.mp (show prev[idx]? ≠ none from fun hn => by
        simp only [IRMStep.isValid, hn, Bool.and_false] at hs_val; cases hs_val)
      obtain ⟨hc₀_len, hwf₀, hp₀, hmem₀⟩ := cs24_step_prem tr hprev_len hget
      obtain ⟨hval', hp', hder⟩ := qef_simulates_irmStep_inst hge tr.hvalid hget hwf₀ hp₀ hmem₀ hs_val
      obtain ⟨tr', hdefs', hsteps'⟩ := cs24_trace_extend tr hval' hwf_s hp' hder
      have hidx := (List.getElem?_eq_some_iff.mp hget).1; have hs_c : c.length ≤ S := hs_ok.1
      have hlen_id := instLDPolicyDefs_length Φ (tr.entries[idx]'(tr.hlen ▸ hidx)).2 (irmBoolAnnot ξ)
      have hfs_id := instLDPolicyDefs_listFormSize_le Φ (tr.entries[idx]'(tr.hlen ▸ hidx)).2 (irmBoolAnnot ξ)
      refine ⟨tr', by rw [hdefs', List.length_append, hlen_id]; omega, by rw [hdefs', PForm.listFormSize_append]; omega,
        Nat.le_trans hsteps' (Nat.add_le_add_left (by
          rw [← Nat.mul_assoc (Φ.qprefix.length + 1)]
          exact cs24_box_cost_le (C := 6) (by omega) (by omega) hq2_q3
            (cs24_pair_box_le h1_q hc₀_len hs_c (by decide)) (by decide)) _)⟩
  | merge idx v b τ₁ τ₂ c =>
      obtain ⟨c₀, hget⟩ := Option.ne_none_iff_exists'.mp (show prev[idx]? ≠ none from fun hn => by
        simp only [IRMStep.isValid, hn, Bool.and_false] at hs_val; cases hs_val)
      obtain ⟨hc₀_len, hwf₀, hp₀, hmem₀⟩ := cs24_step_prem tr hprev_len hget; have hs_c : c.length ≤ S := hs_ok.1
      have hder := qef_simulates_irmStep_merge hge tr.hvalid hget hwf₀ hp₀ hmem₀ hs_val
      obtain ⟨tr', hdefs', hsteps'⟩ := cs24_trace_extend tr (newDefs := []) (by rw [List.append_nil]; exact tr.hvalid)
        hwf_s (by rw [List.append_nil]; exact hp₀) (by rw [List.append_nil]; exact hder)
      refine ⟨tr', by rw [hdefs', List.append_nil]; omega, by rw [hdefs', List.append_nil]; omega,
        Nat.le_trans hsteps' (Nat.add_le_add_left (cs24_box_cost_le (C := 6) (by omega) (by omega) hq_q3
          (cs24_pair_box_le h1_q hc₀_len hs_c (Nat.le_refl 4)) (by decide)) _)⟩
  | resolve v τ ξ σ iL iR c => exact cs24_sim_step_resolve hge tr hs_ok.1 hs_val hprev_len

private theorem cs24_sim_steps {Φ : PCNF} {base S : Nat} (hge : pcnfVarBound Φ ≤ base)
    (ss : List IRMStep) : ∀ (prev : List IRMClause) (tr : CS24SimTrace Φ base prev),
    irmStepsValid Φ prev ss = true → (∀ c ∈ prev, c.length ≤ S) → (∀ s ∈ ss, cs24StepSizeOK S s) →
    ∃ tr' : CS24SimTrace Φ base (prev ++ ss.map IRMStep.clause),
      tr'.defs.length ≤ tr.defs.length + ss.length * (4 * (Φ.qprefix.length + 1)) ∧
      PForm.listFormSize tr'.defs ≤ PForm.listFormSize tr.defs + ss.length * (560 * (Φ.qprefix.length + 1)) ∧
      PForm.listFormSize (tr'.steps.map QEFStep.formula) ≤
        PForm.listFormSize (tr.steps.map QEFStep.formula) + ss.length * cs24StepCost Φ S := by
  induction ss with
  | nil => intro prev tr _ _ _; rw [List.map_nil, List.append_nil]; exact ⟨tr, by simp, by simp, by simp⟩
  | cons s rest ih =>
      intro prev tr hv hprev hss; rw [irmStepsValid, Bool.and_eq_true] at hv; have hs := hss s (by simp)
      obtain ⟨tr₁, h1, h2, h3⟩ := cs24_sim_step hge tr hv.1 hs hprev
      have hprev₁ : ∀ c ∈ prev ++ [s.clause], c.length ≤ S := fun c hc =>
        (List.mem_append.mp hc).elim (hprev c) (fun h => (List.mem_singleton.mp h) ▸ hs.1)
      obtain ⟨tr₂, k1, k2, k3⟩ := ih (prev ++ [s.clause]) tr₁ hv.2 hprev₁ fun t ht => hss t (by simp [ht])
      rw [show prev ++ (s :: rest).map IRMStep.clause = (prev ++ [s.clause]) ++ rest.map IRMStep.clause by simp]
      refine ⟨tr₂, ?_, ?_, ?_⟩ <;> (rw [List.length_cons, Nat.succ_mul]; omega)

/-- **Chew–Slivovsky Theorem 5.9 (`IR(M)-calc ≤_p EF + ∀-red`):** Every `IR(M)-calc` refutation
`π` of `Φ` translates into an `EF + ∀-red` refutation bounded polynomially in `irmProofSymSize π` and
`Φ.qprefix.length`. -/
theorem cs24_qef_p_simulates_irmCalc {Φ : PCNF} (π : IRMCalcProof Φ) :
    ∃ π_qef : QEFProof Φ, π_qef.proofSize ≤ 20000002000 * schemaMaxTree *
        (irmProofSymSize π + 1) ^ 4 * (Φ.qprefix.length + 1) ^ 4 := by
  let S := irmProofSymSize π; let q := Φ.qprefix.length + 1; let T := schemaMaxTree
  let tr₀ : CS24SimTrace Φ (pcnfVarBound Φ) [] := ⟨[], [], [], pefExtValid_of_forall_maxVarSucc_le _ []
    (fun _ h => nomatch h), rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi), rfl⟩
  have hss : ∀ s ∈ π.steps, cs24StepSizeOK S s := fun s hs => ⟨clause_length_le_irmProofSymSize π hs, by
    cases s with
    | axiomClause _ _ =>
        have h1 := irmStepSymSize_le_proofSymSize π hs; dsimp only [irmStepSymSize] at h1; dsimp only [S]; omega
    | _ => trivial⟩
  obtain ⟨tr', hdlen, hdfs, hsfs⟩ := cs24_sim_steps (le_refl _) π.steps [] tr₀ π.valid (fun _ h => nomatch h) hss
  simp only [tr₀, List.length_nil, PForm.listFormSize, List.map_nil, List.sum_nil, Nat.zero_add] at hdlen hdfs hsfs
  have hne_map : (π.steps.map IRMStep.clause) ≠ [] := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
  let cs := ([] : List IRMClause) ++ π.steps.map IRMStep.clause; let k := (π.steps.map IRMStep.clause).length - 1
  have hk : k < cs.length := Nat.sub_lt (List.length_pos_of_ne_nil hne_map) Nat.one_pos; have hpair_k := tr'.hpair k hk
  have hlast_cl : cs[k]'hk = [] := by
    simp only [cs, List.nil_append]; rw [← List.getLast_eq_getElem hne_map, List.getLast_map, π.concludes_empty]
  change _ ∧ _ ∧ _ ∧ (polConj Φ _).imp (conClausePForm Φ _ cs[k]) ∈ _ at hpair_k
  rw [hlast_cl, conClausePForm_nil] at hpair_k
  obtain ⟨ext, hval_ext, hsz_ext, hbot_ext⟩ := (qef_peel_polConj (le_refl _) hpair_k.2.2.1
    (QEFDerives.of_avail hpair_k.2.2.2)) tr'.steps tr'.hsteps_val (fun _ h => h)
  obtain ⟨π_qef, hqef_sz⟩ := qefProof_of_valid_steps (le_refl _) tr'.hvalid hval_ext hbot_ext; refine ⟨π_qef, ?_⟩
  have hsl := cs24_steps_length_le_irmProofSymSize π; have hdlen' := Nat.le_trans hdlen (Nat.mul_le_mul_right _ hsl)
  have hdfs' := Nat.le_trans hdfs (Nat.mul_le_mul_right _ hsl)
  have hsfs' := Nat.le_trans hsfs (Nat.mul_le_mul_right _ hsl)
  have hS_pow : S ≤ (S + 1) ^ 4 := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (S + 1))
  have h1_pow : 1 ≤ (S + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos _); have hT : 1 ≤ T := schemaMaxTree_pos
  have hq_pow : q ≤ q ^ 4 := Nat.le_self_pow (by omega) q
  have hq2_pow : q * q ≤ q ^ 4 := by
    rw [show q ^ 4 = q * q * q ^ 2 by ring]; exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _))
  have hA : S * cs24StepCost Φ S ≤ 20000000000 * T * (S + 1) ^ 4 * q ^ 4 := by
    have hmul := Nat.mul_le_mul_right (20000000000 * T * (S + 1) ^ 3 * q ^ 4) (by omega : S ≤ S + 1)
    exact (by ring : (S + 1) * (20000000000 * T * (S + 1) ^ 3 * q ^ 4) = 20000000000 * T * (S + 1) ^ 4 * q ^ 4) ▸ hmul
  have hB : 2 * PForm.listFormSize tr'.defs + 9 * tr'.defs.length + 1 ≤ 1157 * T * (S + 1) ^ 4 * q ^ 4 := by
    have hSq : S * q ≤ (S + 1) ^ 4 * q ^ 4 := Nat.mul_le_mul hS_pow hq_pow
    have h1q : 1 ≤ (S + 1) ^ 4 * q ^ 4 := Nat.mul_pos h1_pow (Nat.one_le_pow _ _ (Nat.succ_pos _))
    have hm1 : 2 * (S * (560 * q)) + 9 * (S * (4 * q)) = 1156 * (S * q) := by ring
    have hsum : 2 * (S * (560 * q)) + 9 * (S * (4 * q)) + 1 ≤ 1157 * ((S + 1) ^ 4 * q ^ 4) := by omega
    calc 2 * PForm.listFormSize tr'.defs + 9 * tr'.defs.length + 1
        ≤ 2 * (S * (560 * q)) + 9 * (S * (4 * q)) + 1 := by dsimp only [S, q, PForm.listFormSize]; omega
      _ ≤ 1157 * T * (S + 1) ^ 4 * q ^ 4 := by
          have hrw : 1157 * (T * ((S + 1) ^ 4 * q ^ 4)) = 1157 * T * (S + 1) ^ 4 * q ^ 4 := by ring
          rw [← hrw]; exact Nat.le_trans hsum (Nat.mul_le_mul_left 1157 (Nat.le_mul_of_pos_left _ hT))
  have hC : PForm.listFormSize (ext.map QEFStep.formula) ≤ 300 * T * (S + 1) ^ 4 * q ^ 4 := by
    have h1 : q * (10 * T * (Φ.qprefix.length * 18 + 30)) ≤ 300 * T * (q * q) := by
      have hm := Nat.mul_le_mul_left (q * (10 * T)) (by dsimp only [q]; omega : Φ.qprefix.length * 18 + 30 ≤ 30 * q)
      have hr : q * (10 * T) * (30 * q) = 300 * T * (q * q) := by ring
      rw [Nat.mul_assoc] at hm; rw [hr] at hm; exact hm
    have h2 : 300 * T * (q * q) ≤ 300 * T * (S + 1) ^ 4 * q ^ 4 := by
      have hr : 300 * T * ((S + 1) ^ 4 * q ^ 4) = 300 * T * (S + 1) ^ 4 * q ^ 4 := by ring
      rw [← hr]; exact Nat.mul_le_mul_left _ (Nat.le_trans hq2_pow (Nat.le_mul_of_pos_left _ h1_pow))
    rw [Nat.zero_add] at hsz_ext; dsimp only [q, T] at h1 h2 ⊢; exact Nat.le_trans hsz_ext (Nat.le_trans h1 h2)
  rw [List.map_append, PForm.listFormSize_append] at hqef_sz
  dsimp only [S, q, T, PForm.listFormSize] at hsfs' hA hB hC hqef_sz
  have htot : (20000000000 + 1157 + 300) * T * (S + 1) ^ 4 * q ^ 4 ≤ 20000002000 * T * (S + 1) ^ 4 * q ^ 4 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  have hring : 20000000000 * T * (S + 1) ^ 4 * q ^ 4 + 1157 * T * (S + 1) ^ 4 * q ^ 4 +
      300 * T * (S + 1) ^ 4 * q ^ 4 = (20000000000 + 1157 + 300) * T * (S + 1) ^ 4 * q ^ 4 := by ring
  dsimp only [S, q, T] at hring htot; omega

/-- **Chew–Slivovsky Theorem 4.15 (`IR-calc ≤_p EF + ∀-red`):** Every `IR-calc` refutation
`π` of `Φ` translates into an `EF + ∀-red` refutation bounded polynomially in `irProofSymSize π`. -/
theorem cs24_qef_p_simulates_irCalc {Φ : PCNF} (π : IRCalcProof Φ) :
    ∃ π_qef : QEFProof Φ, π_qef.proofSize ≤ 20000002000 * schemaMaxTree *
        (irProofSymSize π + 1) ^ 4 * (Φ.qprefix.length + 1) ^ 4 := by
  simpa [irmProofSymSize_cs24LiftProof π] using cs24_qef_p_simulates_irmCalc (cs24LiftProof π)

/-- **Chew–Slivovsky Corollary 4.16(a) (`∀Exp+Res ≤_p EF + ∀-red`):** Every `ForallExpResProof Φ`
translates via `IRCalcProof Φ` into a polynomially-bounded `QEFProof Φ` in `irProofSymSize π_ir`. -/
theorem cs24_qef_p_simulates_forallExpRes {Φ : PCNF} (π : ForallExpResProof Φ) :
    ∃ π_ir : IRCalcProof Φ, π_ir.size ≤ 2 * π.size + 1 ∧ ∃ π_qef : QEFProof Φ, π_qef.proofSize ≤
        20000002000 * schemaMaxTree * (irProofSymSize π_ir + 1) ^ 4 * (Φ.qprefix.length + 1) ^ 4 := by
  obtain ⟨π_ir, hsz⟩ := irCalc_p_simulates_forallExpRes π; exact ⟨π_ir, hsz, cs24_qef_p_simulates_irCalc π_ir⟩

/-- **Chew–Slivovsky Corollary 4.16(b) (`Q-Res ≤_p EF + ∀-red`):** Every `QResProof Φ` translates via
`IRCalcProof Φ` into a polynomially-bounded `QEFProof Φ` in `irProofSymSize π_ir`. -/
theorem cs24_qef_p_simulates_qRes {Φ : PCNF} (π : QResProof Φ) :
    ∃ π_ir : IRCalcProof Φ, π_ir.size ≤ 3 * π.size + 1 ∧ ∃ π_qef : QEFProof Φ, π_qef.proofSize ≤
        20000002000 * schemaMaxTree * (irProofSymSize π_ir + 1) ^ 4 * (Φ.qprefix.length + 1) ^ 4 := by
  obtain ⟨π_ir, hsz⟩ := irCalc_p_simulates_qRes π; exact ⟨π_ir, hsz, cs24_qef_p_simulates_irCalc π_ir⟩

/-- **Chew–Slivovsky Corollary 5.10 (`LD-Q-Res ≤_p EF + ∀-red`):** Every `LDQResProof Φ` translates
via `IRMCalcProof Φ` into a polynomially-bounded `QEFProof Φ` in `irmProofSymSize π_irm`. -/
theorem cs24_qef_p_simulates_ldQRes {Φ : PCNF} (π : LDQResProof Φ) :
    ∃ π_irm : IRMCalcProof Φ, π_irm.size ≤ (π.litSize + 2) * π.size + 1 ∧ ∃ π_qef : QEFProof Φ,
        π_qef.proofSize ≤ 20000002000 * schemaMaxTree *
          (irmProofSymSize π_irm + 1) ^ 4 * (Φ.qprefix.length + 1) ^ 4 := by
  obtain ⟨π_irm, hsz⟩ := irmCalc_p_simulates_ldQRes π; exact ⟨π_irm, hsz, cs24_qef_p_simulates_irmCalc π_irm⟩

private def cs24WPrePCNF : PCNF :=
  ⟨[(.univ, 0), (.exist, 1)], [[⟨1, true⟩, ⟨0, false⟩], [⟨1, false⟩]], by decide, by decide⟩
private def cs24WStarPCNF : PCNF := ⟨[(.exist, 0), (.univ, 1), (.exist, 2)],
  [[⟨0, true⟩, ⟨2, true⟩, ⟨1, false⟩], [⟨0, false⟩, ⟨2, true⟩, ⟨1, true⟩], [⟨2, false⟩]], by decide, by decide⟩
private def cs24WSufPCNF : PCNF := ⟨[(.exist, 0), (.univ, 1)], [[⟨0, true⟩], [⟨0, false⟩]], by decide, by decide⟩
private def cs24WPreIRM : IRMCalcProof cs24WPrePCNF :=
  ⟨[.axiomClause [⟨1, true⟩, ⟨0, false⟩] [⟨1, true, [(0, .pos)]⟩], .axiomClause [⟨1, false⟩] [⟨1, false, []⟩],
    .inst 1 [(0, true)] [⟨1, false, [(0, .pos)]⟩], .resolve 1 [(0, true)] [] [] 0 2 []],
    by decide, by decide, by decide⟩
private def cs24WStarIRM : IRMCalcProof cs24WStarPCNF :=
  ⟨[.axiomClause [⟨0, true⟩, ⟨2, true⟩, ⟨1, false⟩] [⟨0, true, []⟩, ⟨2, true, [(1, .pos)]⟩],
    .axiomClause [⟨0, false⟩, ⟨2, true⟩, ⟨1, true⟩] [⟨0, false, []⟩, ⟨2, true, [(1, .neg)]⟩],
    .resolve 0 [] [] [] 0 1 [⟨2, true, [(1, .pos)]⟩, ⟨2, true, [(1, .neg)]⟩],
    .merge 2 2 true [(1, .pos)] [(1, .neg)] [⟨2, true, [(1, .star)]⟩],
    .axiomClause [⟨2, false⟩] [⟨2, false, []⟩], .resolve 2 [] [(1, .star)] [] 3 4 []], by decide, by decide, by decide⟩
private def cs24WSufIRM : IRMCalcProof cs24WSufPCNF := ⟨[.axiomClause [⟨0, true⟩] [⟨0, true, []⟩],
  .axiomClause [⟨0, false⟩] [⟨0, false, []⟩], .resolve 0 [] [] [] 0 1 []], by decide, by decide, by decide⟩
private def cs24WPreIR : IRCalcProof cs24WPrePCNF :=
  ⟨[.axiomClause [⟨1, true⟩, ⟨0, false⟩] [⟨1, true, [(0, true)]⟩], .axiomClause [⟨1, false⟩] [⟨1, false, []⟩],
    .inst 1 [(0, true)] [⟨1, false, [(0, true)]⟩], .resolve 1 [(0, true)] 0 2 []], by decide, by decide, by decide⟩

/-- Finite `decide`-verified witnesses exercising pre-instantiation and `*`-resolution branches. -/
theorem cs24_protocol_witnesses :
    irmStepsValid cs24WPrePCNF [] cs24WPreIRM.steps = true ∧
    splitLDAnnotBool [(0, .pos), (1, .star)] = [(0, true)] ∧ splitLDAnnotStar [(0, .pos), (1, .star)] = [(1, .star)] ∧
    irmResolveDomainsOK [(.univ, 0), (.univ, 1), (.exist, 2)] 2 [] [(0, .pos)] [(1, .neg)] = true ∧
    irmStepsValid cs24WStarPCNF [] cs24WStarIRM.steps = true ∧
    !(levelOf cs24WSufPCNF.qprefix 1 < levelOf cs24WSufPCNF.qprefix 0) ∧
    irmStepsValid cs24WSufPCNF [] cs24WSufIRM.steps = true ∧
    irmStepsValid cs24WPrePCNF [] (cs24LiftProof cs24WPreIR).steps = true := by decide

/-- A QBF family `Φ` admits polynomial symbol-size `IR(M)-calc` refutations. -/
def HasPolyIRMCalcSym (Φ : Nat → PCNF) : Prop :=
  ∃ C k : Nat, ∀ n : Nat, ∃ π : IRMCalcProof (Φ n), irmProofSymSize π ≤ C * (n + 2) ^ k

/-- A QBF family `Φ` admits polynomial symbol-size `IR-calc` refutations. -/
def HasPolyIRCalcSym (Φ : Nat → PCNF) : Prop :=
  ∃ C k : Nat, ∀ n : Nat, ∃ π : IRCalcProof (Φ n), irProofSymSize π ≤ C * (n + 2) ^ k

/-- Polynomial-symbol-size `IR(M)-calc` refutations yield `HasPolyQEF Φ` under polynomial prefix size. -/
theorem cs24_hasPolyIRMCalc_imp_hasPolyQEF {Φ : Nat → PCNF}
    (hpref : ∃ C₀ k₀ : Nat, ∀ n : Nat, (Φ n).qprefix.length ≤ C₀ * (n + 2) ^ k₀)
    (hirm : HasPolyIRMCalcSym Φ) : HasPolyQEF Φ := by
  rcases hpref with ⟨C₀, k₀, hC₀⟩; rcases hirm with ⟨C₁, k₁, hC₁⟩
  refine ⟨20000002000 * schemaMaxTree * (C₁ + 1) ^ 4 * (C₀ + 1) ^ 4, 4 * k₁ + 4 * k₀, fun n => ?_⟩
  obtain ⟨π, hπ⟩ := hC₁ n; obtain ⟨π_qef, hqef⟩ := cs24_qef_p_simulates_irmCalc π
  have h1 := Nat.one_le_pow k₀ (n + 2) (by omega); have h2 := Nat.one_le_pow k₁ (n + 2) (by omega)
  have hq0 := hC₀ n; have hS : irmProofSymSize π + 1 ≤ (C₁ + 1) * (n + 2) ^ k₁ := by nlinarith
  have hQ : (Φ n).qprefix.length + 1 ≤ (C₀ + 1) * (n + 2) ^ k₀ := by nlinarith
  have hpow : (irmProofSymSize π + 1) ^ 4 * ((Φ n).qprefix.length + 1) ^ 4 ≤
      ((C₁ + 1) ^ 4 * (C₀ + 1) ^ 4) * (n + 2) ^ (4 * k₁ + 4 * k₀) :=
    calc (irmProofSymSize π + 1) ^ 4 * ((Φ n).qprefix.length + 1) ^ 4
        ≤ ((C₁ + 1) * (n + 2) ^ k₁) ^ 4 * ((C₀ + 1) * (n + 2) ^ k₀) ^ 4 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hS 4) (Nat.pow_le_pow_left hQ 4)
      _ = ((C₁ + 1) ^ 4 * (C₀ + 1) ^ 4) * (n + 2) ^ (4 * k₁ + 4 * k₀) := by
          simp only [Nat.mul_pow, ← Nat.pow_mul, Nat.pow_add]; ring
  have hr : 20000002000 * schemaMaxTree * ((C₁ + 1) ^ 4 * (C₀ + 1) ^ 4 * (n + 2) ^ (4 * k₁ + 4 * k₀)) =
      20000002000 * schemaMaxTree * (C₁ + 1) ^ 4 * (C₀ + 1) ^ 4 * (n + 2) ^ (4 * k₁ + 4 * k₀) := by ring
  exact ⟨π_qef, Nat.le_trans hqef (by simpa [Nat.mul_assoc, hr] using Nat.mul_le_mul_left _ hpow)⟩

/-- Polynomial-symbol-size `IR-calc` refutations yield `HasPolyQEF Φ` under polynomial prefix size. -/
theorem cs24_hasPolyIRCalc_imp_hasPolyQEF {Φ : Nat → PCNF}
    (hpref : ∃ C₀ k₀ : Nat, ∀ n : Nat, (Φ n).qprefix.length ≤ C₀ * (n + 2) ^ k₀)
    (hir : HasPolyIRCalcSym Φ) : HasPolyQEF Φ :=
  cs24_hasPolyIRMCalc_imp_hasPolyQEF hpref <| let ⟨C, k, h⟩ := hir
  ⟨C, k, fun n => let ⟨π, hπ⟩ := h n; ⟨cs24LiftProof π, by simpa [irmProofSymSize_cs24LiftProof] using hπ⟩⟩

/-- Polynomial-symbol-size `IR(M)-calc` refutations imply polynomial circuit strategies and `EF`. -/
theorem cs24_poly_strategy_and_ef_of_irmCalc {Φ : Nat → PCNF} (hpoly : ∃ C₀ k₀ : Nat,
    ∀ n : Nat, (Φ n).qprefix.length + PForm.listFormSize (pcnfMatrixPForms (Φ n)) ≤ C₀ * (n + 2) ^ k₀)
    (hirm : HasPolyIRMCalcSym Φ) : HasPolyCircuitStrategyAndEF Φ :=
  let ⟨C₀, k₀, h⟩ := hpoly; (qef_poly_iff_strategy_poly_and_ef_poly Φ ⟨C₀, k₀, h⟩).mp
    (cs24_hasPolyIRMCalc_imp_hasPolyQEF ⟨C₀, k₀, fun n => Nat.le_trans (Nat.le_add_right _ _) (h n)⟩ hirm)

/-- Superpolynomial `QEF` lower bounds transfer to `IR(M)-calc`, `IR-calc`, and circuit-strategy/`EF` hardness. -/
theorem cs24_superpoly_lower_bounds {Φ : Nat → PCNF} (hpoly : ∃ C₀ k₀ : Nat,
    ∀ n : Nat, (Φ n).qprefix.length + PForm.listFormSize (pcnfMatrixPForms (Φ n)) ≤ C₀ * (n + 2) ^ k₀)
    (hnqef : ¬HasPolyQEF Φ) : ¬HasPolyIRMCalcSym Φ ∧ ¬HasPolyIRCalcSym Φ ∧ ¬HasPolyCircuitStrategyAndEF Φ :=
  let ⟨C₀, k₀, h⟩ := hpoly
  let hpref : ∃ C k : Nat, ∀ n : Nat, (Φ n).qprefix.length ≤ C * (n + 2) ^ k :=
    ⟨C₀, k₀, fun n => Nat.le_trans (Nat.le_add_right _ _) (h n)⟩
  ⟨fun hi => hnqef (cs24_hasPolyIRMCalc_imp_hasPolyQEF hpref hi),
   fun hi => hnqef (cs24_hasPolyIRCalc_imp_hasPolyQEF hpref hi),
   (qef_superpoly_iff_ef_hard_or_strategy_not_in_ppoly Φ ⟨C₀, k₀, h⟩).1.mp hnqef⟩

/-- Master uniform QBF certification atlas packaging Theorems 4.15 & 5.9 and Corollaries 4.16 & 5.10. -/
theorem cs24_uniform_qbf_certification_atlas (Φ : Nat → PCNF) (hpoly : ∃ C₀ k₀ : Nat,
    ∀ n : Nat, (Φ n).qprefix.length + PForm.listFormSize (pcnfMatrixPForms (Φ n)) ≤ C₀ * (n + 2) ^ k₀) :
    (∀ (Ψ : PCNF) (π : IRMCalcProof Ψ), ∃ π_qef : QEFProof Ψ, π_qef.proofSize ≤
        20000002000 * schemaMaxTree * (irmProofSymSize π + 1) ^ 4 * (Ψ.qprefix.length + 1) ^ 4) ∧
    (∀ (Ψ : PCNF) (π : IRCalcProof Ψ), ∃ π_qef : QEFProof Ψ, π_qef.proofSize ≤
        20000002000 * schemaMaxTree * (irProofSymSize π + 1) ^ 4 * (Ψ.qprefix.length + 1) ^ 4) ∧
    (HasPolyIRMCalcSym Φ → HasPolyQEF Φ) ∧ (HasPolyIRCalcSym Φ → HasPolyQEF Φ) :=
  let ⟨C₀, k₀, h⟩ := hpoly
  let hpref : ∃ C k : Nat, ∀ n : Nat, (Φ n).qprefix.length ≤ C * (n + 2) ^ k :=
    ⟨C₀, k₀, fun n => Nat.le_trans (Nat.le_add_right _ _) (h n)⟩
  ⟨fun _ π => cs24_qef_p_simulates_irmCalc π, fun _ π => cs24_qef_p_simulates_irCalc π,
   cs24_hasPolyIRMCalc_imp_hasPolyQEF hpref, cs24_hasPolyIRCalc_imp_hasPolyQEF hpref⟩

end PNP.CS24UniformQBFCertAtlas
