/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BCMS17CliqueCoCliqueAndStrategyInterp
import PNP.OptimalProofSystems
import PNP.HeytingFPBinaryBridge
import PNP.DAGResolutionWordCore

/-!
# Clocked `LQU+-Res` QBF Proof Verifier & `Q-Res` / `LQU+-Res` Completeness (`PNP.BCMS17ClockedVerifierCore`)

Establishes the concrete `Type 0` clocked `BinaryMachine` proof-system foundation for Beyersdorff,
Chew, Mahajan, and Shukla, *"Feasible Interpolation for QBF Resolution Calculi"*
(LMCS 13(2:7), 2017, `https://doi.org/10.23638/LMCS-13(2:7)2017` ; ICALP 2015,
`https://doi.org/10.1007/978-3-662-47672-7_15` ; arXiv:1611.01328; ECCC TR15-059):

1. **Unconditional Refutational Completeness of `Q-Res` and `LQU+-Res`:**
   - Proves `qres_complete` (`evalPCNF Φ = false → Nonempty (QResProof Φ)`) by induction on the
     quantifier prefix length via head restriction and derivation lifting, and transfers it via
     `ldQResToLQUPlus ∘ qResToLDQRes` to `lquPlus_complete`.
2. **Reusable `CorePolyTimeFn` Pair-List Combinators:**
   - Proves `fst_snd_length_lt` (`rem ≠ [] → 2 * (fstWord rem).length + (sndWord rem).length + 1 ≤ rem.length`)
     and the linear-growth bounded-fold combinator `core_pairListFoldlW_linear`, yielding concise
     `CorePolyTimeFn` proofs for `pairListAllW`, `pairListMemW`, `pairListRevW`, `pairListAppendW`,
     `pairListFilterW`, and `pairListMapW`.
3. **Clocked `LQU+-Res` Verifier (`ClockedVerifierFor falsePCNFWord`) & Super-Polynomial Lower Bound:**
   - Defines canonical `PCNF` and `LQUPlusProof` binary word codecs (`encodePCNFW`/`decodePCNFW`,
     `falsePCNFWord`), a computable `CorePolyTimeFn` step-by-step `LQU+-Res` verifier
     `checkLQUPlusProofW`, and the clocked `BinaryMachine` verifier
     `lquPlusQBFVerifier : ClockedVerifierFor falsePCNFWord`, proved sound, complete, and
     unconditionally non-polynomially-bounded (`¬ PolyBoundedFor lquPlusQBFVerifier`) via the live
     `cliqueCoCliquePCNF` family.
-/

namespace PNP.BCMS17ClockedVerifierCore

open PNP.QBFProofComplexityCore
open PNP.LongDistanceQResCore
open PNP.BCMS17LQUPlusAndSubsumptionCore
open PNP.BCMS16QBFCPMonotoneInterpolation
open PNP.BCMS17CliqueCoCliqueAndStrategyInterp
open PNP.SATCertificate
open PNP.OptimalProofSystems
open PNP.ProofAutomatabilityCore
open PNP.HeytingFPBinaryBridge hiding blanks
open PNP.HeytingRefutationLattice
  (fstWord sndWord pairWord unpairWord pairWord_length fstWord_pairWord sndWord_pairWord
    fstWord_length_le sndWord_length_le unpairWord_pairWord pairWord_inj)
open PNP.DAGResolutionWordCore

/-! ## Section 1: Refutational Completeness of `Q-Res` and `LQU+-Res` -/

/-- Drop tautological clauses, drop clauses satisfied by `v := b`, and strip falsified `v`-literals. -/
def restrictMatrixVar (v : Nat) (b : Bool) (mat : List QClause) : List QClause :=
  (mat.filter fun c => isNonTaut c && !decide (({ var := v, sign := b } : QLit) ∈ c)).map
    fun c => c.filter fun l => l.var != v

private theorem evalClause_of_not_nonTaut {c : QClause} (h : isNonTaut c = false) (a : QAssign) :
    QClause.eval c a = true := by
  have ht : isTautology c = true := by
    dsimp only [isNonTaut] at h
    cases h1 : isTautology c
    · rw [h1] at h; cases h
    · rfl
  obtain ⟨l, hl, hcomp⟩ := List.any_eq_true.mp ht
  have hcomp' : ({ var := l.var, sign := !l.sign } : QLit) ∈ c := of_decide_eq_true hcomp
  rw [QClause.eval_eq_true_iff]
  cases hlv : a l.var with
  | true =>
      cases hls : l.sign with
      | true => exact ⟨l, hl, by simp [QLit.eval, hlv, hls]⟩
      | false => exact ⟨⟨l.var, !l.sign⟩, hcomp', by simp [QLit.eval, hlv, hls]⟩
  | false =>
      cases hls : l.sign with
      | true => exact ⟨⟨l.var, !l.sign⟩, hcomp', by simp [QLit.eval, hlv, hls]⟩
      | false => exact ⟨l, hl, by simp [QLit.eval, hlv, hls]⟩

private theorem evalMatrix_restrictMatrixVar (v : Nat) (b : Bool) (mat : List QClause)
    (a : QAssign) (hav : a v = b) :
    evalMatrix (restrictMatrixVar v b mat) a = evalMatrix mat a := by
  cases h1 : evalMatrix mat a with
  | true =>
      rw [evalMatrix_eq_true_iff] at h1 ⊢
      intro c' hc'
      rcases List.mem_map.mp hc' with ⟨c, hc_filt, rfl⟩
      obtain ⟨hc_in, hcond⟩ := List.mem_filter.mp hc_filt
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
      obtain ⟨l, hl, hlev⟩ := (QClause.eval_eq_true_iff c a).mp (h1 c hc_in)
      rw [QClause.eval_eq_true_iff]
      refine ⟨l, List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr ?_⟩, hlev⟩
      intro hlv
      have hsign : l.sign = b := by
        dsimp only [QLit.eval] at hlev; rw [hlv, hav] at hlev
        exact (beq_iff_eq.mp hlev).symm
      exact hcond.2 (by cases l; dsimp at hlv hsign; subst hlv hsign; exact hl)
  | false =>
      rw [evalMatrix_eq_false_iff] at h1 ⊢
      obtain ⟨c, hc_in, hc_f⟩ := h1
      have hnt : isNonTaut c = true := by
        cases hnt' : isNonTaut c with
        | true => rfl
        | false =>
            have htr := evalClause_of_not_nonTaut hnt' a
            rw [hc_f] at htr; cases htr
      have hnot_sat : ({ var := v, sign := b } : QLit) ∉ c := by
        intro hmem
        have htr : QClause.eval c a = true :=
          (QClause.eval_eq_true_iff c a).mpr ⟨⟨v, b⟩, hmem, by simp [QLit.eval, hav]⟩
        rw [hc_f] at htr; cases htr
      refine ⟨c.filter (fun l => l.var != v), List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc_in, ?_⟩, rfl⟩, ?_⟩
      · simp [hnt, hnot_sat]
      · rw [QClause.eval_eq_false_iff] at hc_f ⊢
        intro l hl; exact hc_f l (List.mem_filter.mp hl).1

private theorem evalPrefixAux_congr_matrix {P : Prefix} {m₁ m₂ : List QClause} {a : QAssign}
    (h : ∀ a', (∀ w, w ∉ prefixVars P → a' w = a w) → evalMatrix m₁ a' = evalMatrix m₂ a') :
    evalPrefixAux P m₁ a = evalPrefixAux P m₂ a := by
  induction P generalizing a with
  | nil => exact h a (fun _ _ => rfl)
  | cons hd rest ih =>
      rcases hd with ⟨q, w⟩
      have hsub : ∀ b, ∀ a', (∀ u, u ∉ prefixVars rest → a' u = updateAssign a w b u) →
          evalMatrix m₁ a' = evalMatrix m₂ a' := by
        intro b a' ha'
        apply h a'
        intro u hu
        have hu_ne : u ≠ w := fun heq => hu (heq ▸ List.mem_cons_self)
        have hu_r : u ∉ prefixVars rest := fun hr => hu (List.mem_cons_of_mem _ hr)
        rw [ha' u hu_r, updateAssign_ne a hu_ne b]
      cases q <;> dsimp only [evalPrefixAux] <;>
        rw [ih (hsub false), ih (hsub true)]

/-- Restrict a `PCNF` with head quantifier `(q, v) :: rest` by setting `v := b`. -/
def restrictHeadPCNF (q : Quant) (v : Nat) (rest : Prefix) (mat : List QClause)
    (hnd : (prefixVars ((q, v) :: rest)).Nodup)
    (hwf : ∀ c ∈ mat, ∀ l ∈ c, l.var ∈ prefixVars ((q, v) :: rest)) (b : Bool) : PCNF where
  qprefix := rest
  matrix := restrictMatrixVar v b mat
  wf_prefix := (List.nodup_cons.mp hnd).2
  wf_matrix := by
    intro c' hc' l hl
    rcases List.mem_map.mp hc' with ⟨c, hc_f, rfl⟩
    obtain ⟨hl_c, hne⟩ := List.mem_filter.mp hl
    have hm := hwf c (List.mem_filter.mp hc_f).1 l hl_c
    rcases List.mem_cons.mp hm with hlv | hr
    · exact False.elim ((bne_iff_ne.mp hne) hlv)
    · exact hr

private theorem evalPCNF_cons_eq (q : Quant) (v : Nat) (rest : Prefix) (mat : List QClause)
    (hnd : (prefixVars ((q, v) :: rest)).Nodup)
    (hwf : ∀ c ∈ mat, ∀ l ∈ c, l.var ∈ prefixVars ((q, v) :: rest)) :
    let Φ : PCNF := ⟨(q, v) :: rest, mat, hnd, hwf⟩
    let Φ₀ := restrictHeadPCNF q v rest mat hnd hwf false
    let Φ₁ := restrictHeadPCNF q v rest mat hnd hwf true
    evalPCNF Φ =
      match q with
      | .exist => evalPCNF Φ₀ || evalPCNF Φ₁
      | .univ => evalPCNF Φ₀ && evalPCNF Φ₁ := by
  intro Φ Φ₀ Φ₁
  have hv_nin : v ∉ prefixVars rest := (List.nodup_cons.mp hnd).1
  have hbranch : ∀ b : Bool,
      evalPrefixAux rest mat (updateAssign (fun _ => false) v b) =
        evalPrefixAux rest (restrictMatrixVar v b mat) (fun _ => false) := by
    intro b
    have h1 : evalPrefixAux rest mat (updateAssign (fun _ => false) v b) =
        evalPrefixAux rest (restrictMatrixVar v b mat) (updateAssign (fun _ => false) v b) :=
      evalPrefixAux_congr_matrix fun a' ha' =>
        (evalMatrix_restrictMatrixVar v b mat a' (by rw [ha' v hv_nin, updateAssign_self])).symm
    rw [h1]
    have hvar : ∀ c ∈ restrictMatrixVar v b mat, ∀ l ∈ c, l.var ∈ prefixVars rest :=
      (restrictHeadPCNF q v rest mat hnd hwf b).wf_matrix
    have hind : ∀ (P : Prefix) (a₁ a₂ : QAssign),
        (∀ c ∈ restrictMatrixVar v b mat, ∀ l ∈ c, l.var ∈ prefixVars P ∨ a₁ l.var = a₂ l.var) →
        evalPrefixAux P (restrictMatrixVar v b mat) a₁ =
          evalPrefixAux P (restrictMatrixVar v b mat) a₂ := by
      intro P
      induction P with
      | nil =>
          intro a₁ a₂ ha
          exact evalMatrix_congr fun c hc l hl => (ha c hc l hl).resolve_left (by simp)
      | cons hd tl ih =>
          intro a₁ a₂ ha
          rcases hd with ⟨q', w'⟩
          have hsub : ∀ b', ∀ c ∈ restrictMatrixVar v b mat, ∀ l ∈ c,
              l.var ∈ prefixVars tl ∨ updateAssign a₁ w' b' l.var = updateAssign a₂ w' b' l.var := by
            intro b' c hc l hl
            by_cases hlw : l.var = w'
            · right; simp [updateAssign, hlw]
            · rcases ha c hc l hl with hm | heq
              · left; exact (List.mem_cons.mp hm).resolve_left hlw
              · right; simp [updateAssign, hlw, heq]
          cases q' <;> dsimp only [evalPrefixAux] <;>
            rw [ih _ _ (hsub false), ih _ _ (hsub true)]
    exact hind rest _ _ fun c hc l hl => Or.inl (hvar c hc l hl)
  dsimp only [evalPCNF, Φ, Φ₀, Φ₁, restrictHeadPCNF]
  cases q <;> simp only [evalPrefixAux, hbranch false, hbranch true]

private def shiftQBFResStep_idx (off : Nat) : QBFResStep → QBFResStep
  | .axiomClause c => .axiomClause c
  | .univRed u idx c => .univRed u (off + idx) c
  | .resolve piv iL iR c => .resolve piv (off + iL) (off + iR) c

private theorem shiftQBFResStep_valid {allow : Bool} {Φ : PCNF} {pfx prev : List QClause}
    {s : QBFResStep} (hv : s.isValid allow Φ prev = true) :
    (shiftQBFResStep_idx pfx.length s).isValid allow Φ (pfx ++ prev) = true := by
  cases s with
  | axiomClause c => exact hv
  | univRed u idx c =>
      dsimp only [shiftQBFResStep_idx, QBFResStep.isValid] at hv ⊢
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hv
  | resolve piv iL iR c =>
      dsimp only [shiftQBFResStep_idx, QBFResStep.isValid] at hv ⊢
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hv

private theorem shiftQBFResSteps_valid {allow : Bool} {Φ : PCNF} {pfx : List QClause}
    {steps : List QBFResStep} :
    ∀ {prev : List QClause}, qbfStepsValid allow Φ prev steps = true →
      qbfStepsValid allow Φ (pfx ++ prev) (steps.map (shiftQBFResStep_idx pfx.length)) = true := by
  induction steps with
  | nil => intro _ _; rfl
  | cons s rest ih =>
      intro prev hv
      simp only [List.map_cons, qbfStepsValid, Bool.and_eq_true] at hv ⊢
      have hcl : (shiftQBFResStep_idx pfx.length s).clause = s.clause := by
        cases s <;> rfl
      refine ⟨shiftQBFResStep_valid hv.1, ?_⟩
      rw [hcl, List.append_assoc]
      exact ih hv.2

private theorem qbfStepsValid_append {allow : Bool} {Φ : PCNF} {prev : List QClause}
    {ss₁ ss₂ : List QBFResStep}
    (h₁ : qbfStepsValid allow Φ prev ss₁ = true)
    (h₂ : qbfStepsValid allow Φ (prev ++ ss₁.map QBFResStep.clause) ss₂ = true) :
    qbfStepsValid allow Φ prev (ss₁ ++ ss₂) = true := by
  induction ss₁ generalizing prev with
  | nil => simpa using h₂
  | cons s rest ih =>
      simp only [List.cons_append, qbfStepsValid, Bool.and_eq_true] at h₁ ⊢
      refine ⟨h₁.1, ih h₁.2 ?_⟩
      simpa [List.append_assoc] using h₂

private theorem lift_qres_from_restrict (q : Quant) (v : Nat) (rest : Prefix) (mat : List QClause)
    (hnd : (prefixVars ((q, v) :: rest)).Nodup)
    (hwf : ∀ c ∈ mat, ∀ l ∈ c, l.var ∈ prefixVars ((q, v) :: rest)) (b : Bool)
    (π : QResProof (restrictHeadPCNF q v rest mat hnd hwf b)) :
    let Φ : PCNF := ⟨(q, v) :: rest, mat, hnd, hwf⟩
    ∃ steps : List QBFResStep, ∃ hne : steps ≠ [],
      qbfStepsValid false Φ [] steps = true ∧
      ∀ l ∈ (steps.getLast hne).clause, l = ⟨v, !b⟩ := by
  intro Φ
  have hv_nin : v ∉ prefixVars rest := (List.nodup_cons.mp hnd).1
  let litV : QLit := ⟨v, !b⟩
  let ΦR := restrictHeadPCNF q v rest mat hnd hwf b
  have hmem_rest_ne : ∀ w ∈ prefixVars rest, w ≠ v := fun w hw heq => hv_nin (heq ▸ hw)
  have hquant_rest : ∀ w ∈ prefixVars rest, quantOf Φ.qprefix w = quantOf rest w := fun w hw => by
    dsimp only [Φ, quantOf]; simp [hmem_rest_ne w hw]
  have hlev_rest : ∀ w ∈ prefixVars rest, levelOf Φ.qprefix w = 1 + levelOf rest w := fun w hw => by
    dsimp only [Φ, levelOf]; simp [hmem_rest_ne w hw]
  have hlev_v : levelOf Φ.qprefix v = 0 := by simp [Φ, levelOf]
  have hlift : ∀ (ss : List QBFResStep) (prevR : List QClause) (prevF : List QClause)
      (hlen : prevF.length = prevR.length),
      (∀ (i : Nat) (hi : i < prevR.length),
        isNonTaut (prevR[i]) = true ∧
        (∀ l ∈ prevR[i], l.var ∈ prefixVars rest) ∧
        isNonTaut (getElem prevF i (hlen ▸ hi)) = true ∧
        (∀ l ∈ getElem prevF i (hlen ▸ hi), l ∈ prevR[i] ∨ l = litV) ∧
        (∀ l ∈ prevR[i], l ∈ getElem prevF i (hlen ▸ hi))) →
      qbfStepsValid false ΦR prevR ss = true →
      ∃ ssF : List QBFResStep, ∃ hss : ssF.length = ss.length,
        qbfStepsValid false Φ prevF ssF = true ∧
        (∀ (hne : ss ≠ []),
          let cR := (ss.getLast hne).clause
          let cF := (ssF.getLast (fun h => hne (List.eq_nil_of_length_eq_zero (by rw [← hss, h]; rfl)))).clause
          (∀ l ∈ cF, l ∈ cR ∨ l = litV) ∧ (∀ l ∈ cR, l ∈ cF) ∧ isNonTaut cF = true) := by
    intro ss
    induction ss with
    | nil => intro _ _ _ _ _; exact ⟨[], rfl, rfl, fun h => False.elim (h rfl)⟩
    | cons s restSteps ih =>
        intro prevR prevF hlen hprev hval
        simp only [qbfStepsValid, Bool.and_eq_true] at hval
        obtain ⟨hs_val, hrest_val⟩ := hval
        have hstep_lift : ∃ sF : QBFResStep,
            sF.isValid false Φ prevF = true ∧
            isNonTaut s.clause = true ∧
            (∀ l ∈ s.clause, l.var ∈ prefixVars rest) ∧
            isNonTaut sF.clause = true ∧
            (∀ l ∈ sF.clause, l ∈ s.clause ∨ l = litV) ∧
            (∀ l ∈ s.clause, l ∈ sF.clause) := by
          cases s with
          | axiomClause c =>
              simp only [QBFResStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs_val
              obtain ⟨hc_in, hntR⟩ := hs_val
              rcases List.mem_map.mp hc_in with ⟨c0, hc0_f, rfl⟩
              obtain ⟨hc0_mat, hcond⟩ := List.mem_filter.mp hc0_f
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
              refine ⟨.axiomClause c0, by simp [QBFResStep.isValid, Φ, hc0_mat, hcond.1],
                hntR, fun l hl => ΦR.wf_matrix _ hc_in l hl, hcond.1, ?_, ?_⟩
              · intro l hl
                by_cases hlv : l.var = v
                · right
                  cases l with | mk lv ls =>
                  dsimp only at hlv; subst hlv
                  cases hb' : ls == b
                  · have hne : ls ≠ b := fun h => by subst h; simp at hb'
                    have heq : ls = !b := by cases ls <;> cases b <;> first | rfl | exact False.elim (hne rfl)
                    subst heq; rfl
                  · exfalso; have heq := beq_iff_eq.mp hb'; subst heq; exact hcond.2 hl
                · left; exact List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr hlv⟩
              · intro l hl; exact (List.mem_filter.mp hl).1
          | univRed u idx c =>
              dsimp only [QBFResStep.isValid] at hs_val
              cases hgetR : prevR[idx]? with
              | none => rw [hgetR] at hs_val; cases hs_val
              | some c₀R =>
                  have hidxR : idx < prevR.length := (List.getElem?_eq_some_iff.mp hgetR).1
                  have hc₀R_eq : prevR[idx] = c₀R := (List.getElem?_eq_some_iff.mp hgetR).2
                  have hidxF : idx < prevF.length := hlen ▸ hidxR
                  let c₀F := prevF[idx]'hidxF
                  obtain ⟨hnt0R, hvars0R, hnt0F, hsub0F, hsup0F⟩ := hprev idx hidxR
                  rw [hc₀R_eq] at hnt0R hvars0R hsub0F hsup0F
                  rw [hgetR] at hs_val
                  simp only [Bool.and_eq_true, beq_iff_eq] at hs_val
                  obtain ⟨⟨⟨⟨hu_univ, hlevR⟩, hsub1⟩, hsub2⟩, hntC⟩ := hs_val
                  have hu_mem : u ∈ prefixVars rest := mem_vars_of_quantOf_eq_some hu_univ
                  have hu_ne_v : u ≠ v := hmem_rest_ne u hu_mem
                  have hu_univF : quantOf Φ.qprefix u = some .univ := by
                    rw [hquant_rest u hu_mem]; exact hu_univ
                  have hvarsC : ∀ l ∈ c, l.var ∈ prefixVars rest := fun l hl => by
                    have h2 := (List.all_eq_true.mp hsub2) l hl
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
                    exact hvars0R l h2.1
                  let hasLitV : Bool := decide (litV ∈ c₀F)
                  let cF : QClause := if hasLitV then litV :: c else c
                  have hntCF : isNonTaut cF = true := by
                    dsimp only [cF]
                    by_cases hhv : hasLitV = true
                    · simp only [hhv, ↓reduceIte]
                      dsimp only [isNonTaut, isTautology]
                      rw [Bool.not_eq_true', List.any_eq_false]
                      intro l hl
                      rw [decide_eq_true_eq]
                      rcases List.mem_cons.mp hl with rfl | hlc
                      · intro hbad
                        rcases List.mem_cons.mp hbad with hself | hinc
                        · dsimp only [litV] at hself; cases b <;> cases hself
                        · exact hv_nin (hvarsC ⟨litV.var, !litV.sign⟩ hinc)
                      · intro hbad
                        rcases List.mem_cons.mp hbad with heq | hinc
                        · have hvar : l.var = v := congrArg QLit.var heq
                          exact hv_nin (hvar ▸ hvarsC l hlc)
                        · exact nonTaut_no_complementary hntC hlc hinc
                    · simp only [hhv, Bool.false_eq_true, ↓reduceIte]; exact hntC
                  have hsubCF : ∀ l ∈ cF, l ∈ c ∨ l = litV := fun l hl => by
                    dsimp only [cF] at hl
                    by_cases hhv : hasLitV = true
                    · simp only [hhv, ↓reduceIte, List.mem_cons] at hl
                      exact hl.elim Or.inr Or.inl
                    · simp only [hhv, Bool.false_eq_true, ↓reduceIte] at hl; exact Or.inl hl
                  have hsupCF : ∀ l ∈ c, l ∈ cF := fun l hl => by
                    dsimp only [cF]; split
                    · exact List.mem_cons_of_mem _ hl
                    · exact hl
                  refine ⟨.univRed u idx cF, ?_, hntC, hvarsC, hntCF, hsubCF, hsupCF⟩
                  dsimp only [QBFResStep.isValid]
                  rw [List.getElem?_eq_getElem hidxF]
                  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
                    decide_eq_true_eq]
                  refine ⟨⟨⟨⟨hu_univF, fun l hl => ?_⟩, fun l hl => ?_⟩, fun l hl => ?_⟩, hntCF⟩
                  · rcases hsub0F l hl with hlR | rfl
                    · have h1 := (List.all_eq_true.mp hlevR) l hlR
                      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
                        decide_eq_true_eq] at h1
                      rw [hquant_rest l.var (hvars0R l hlR)]
                      dsimp only [ΦR, restrictHeadPCNF] at h1
                      rcases h1 with hne | hlt
                      · left; rw [beq_false_of_ne hne]; rfl
                      · right; rw [hlev_rest l.var (hvars0R l hlR), hlev_rest u hu_mem]; omega
                    · right; dsimp only [litV]; rw [hlev_v, hlev_rest u hu_mem]; omega
                  · rcases hsub0F l hl with hlR | rfl
                    · have h1 := (List.all_eq_true.mp hsub1) l hlR
                      simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
                      exact h1.elim Or.inl (fun hm => Or.inr (hsupCF l hm))
                    · right
                      have hhv : hasLitV = true := decide_eq_true hl
                      dsimp only [cF]; simp [hhv]
                  · rcases hsubCF l hl with hlc | rfl
                    · have h2 := (List.all_eq_true.mp hsub2) l hlc
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
                      exact ⟨hsup0F l h2.1, h2.2⟩
                    · have hhv : hasLitV = true := by
                        by_contra hno
                        dsimp only [cF] at hl
                        simp only [Bool.eq_false_of_ne_true hno, Bool.false_eq_true, ↓reduceIte] at hl
                        exact hv_nin (hvarsC litV hl)
                      exact ⟨of_decide_eq_true hhv, hu_ne_v.symm⟩
          | resolve piv iL iR c =>
              dsimp only [QBFResStep.isValid] at hs_val
              cases hL : prevR[iL]? with
              | none => rw [hL] at hs_val; cases hs_val
              | some cLR =>
                  cases hR : prevR[iR]? with
                  | none => rw [hL, hR] at hs_val; cases hs_val
                  | some cRR =>
                      have hiLR : iL < prevR.length := (List.getElem?_eq_some_iff.mp hL).1
                      have hcLR : prevR[iL] = cLR := (List.getElem?_eq_some_iff.mp hL).2
                      have hiRR : iR < prevR.length := (List.getElem?_eq_some_iff.mp hR).1
                      have hcRR : prevR[iR] = cRR := (List.getElem?_eq_some_iff.mp hR).2
                      have hiLF : iL < prevF.length := hlen ▸ hiLR
                      have hiRF : iR < prevF.length := hlen ▸ hiRR
                      let cLF := prevF[iL]'hiLF
                      let cRF := prevF[iR]'hiRF
                      obtain ⟨hntLR, hvarsLR, _, hsubLF, hsupLF⟩ := hprev iL hiLR
                      obtain ⟨hntRR, hvarsRR, _, hsubRF, hsupRF⟩ := hprev iR hiRR
                      rw [hcLR] at hntLR hvarsLR hsubLF hsupLF
                      rw [hcRR] at hntRR hvarsRR hsubRF hsupRF
                      rw [hL, hR] at hs_val
                      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
                        decide_eq_true_eq] at hs_val
                      obtain ⟨⟨⟨⟨⟨⟨hpivE, hmL⟩, hmR⟩, hsL⟩, hsR⟩, hsubC⟩, hntC⟩ := hs_val
                      have hpiv_mem : piv ∈ prefixVars rest := mem_vars_of_quantOf_eq_some hpivE
                      have hpiv_ne_v : piv ≠ v := hmem_rest_ne piv hpiv_mem
                      have hpivEF : quantOf Φ.qprefix piv = some .exist := by
                        rw [hquant_rest piv hpiv_mem]; exact hpivE
                      have hvarsC : ∀ l ∈ c, l.var ∈ prefixVars rest := fun l hl => by
                        have h1 := (List.all_eq_true.mp hsubC) l hl
                        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
                        rcases h1 with ⟨hlL, _⟩ | ⟨hlR, _⟩
                        · exact hvarsLR l hlL
                        · exact hvarsRR l hlR
                      let hasLitV : Bool := decide (litV ∈ cLF) || decide (litV ∈ cRF)
                      let cF : QClause := if hasLitV then litV :: c else c
                      have hntCF : isNonTaut cF = true := by
                        dsimp only [cF]
                        by_cases hhv : hasLitV = true
                        · simp only [hhv, ↓reduceIte]
                          dsimp only [isNonTaut, isTautology]
                          rw [Bool.not_eq_true', List.any_eq_false]
                          intro l hl; rw [decide_eq_true_eq]
                          rcases List.mem_cons.mp hl with rfl | hlc
                          · intro hbad
                            rcases List.mem_cons.mp hbad with hself | hinc
                            · dsimp only [litV] at hself; cases b <;> cases hself
                            · exact hv_nin (hvarsC ⟨litV.var, !litV.sign⟩ hinc)
                          · intro hbad
                            rcases List.mem_cons.mp hbad with heq | hinc
                            · have hvar : l.var = v := congrArg QLit.var heq
                              exact hv_nin (hvar ▸ hvarsC l hlc)
                            · exact nonTaut_no_complementary hntC hlc hinc
                        · simp only [hhv, Bool.false_eq_true, ↓reduceIte]; exact hntC
                      have hsubCF : ∀ l ∈ cF, l ∈ c ∨ l = litV := fun l hl => by
                        dsimp only [cF] at hl
                        by_cases hhv : hasLitV = true
                        · simp only [hhv, ↓reduceIte, List.mem_cons] at hl; exact hl.elim Or.inr Or.inl
                        · simp only [hhv, Bool.false_eq_true, ↓reduceIte] at hl; exact Or.inl hl
                      have hsupCF : ∀ l ∈ c, l ∈ cF := fun l hl => by
                        dsimp only [cF]; split
                        · exact List.mem_cons_of_mem _ hl
                        · exact hl
                      refine ⟨.resolve piv iL iR cF, ?_, hntC, hvarsC, hntCF, hsubCF, hsupCF⟩
                      dsimp only [QBFResStep.isValid]
                      rw [List.getElem?_eq_getElem hiLF, List.getElem?_eq_getElem hiRF]
                      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
                        List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
                      refine ⟨⟨⟨⟨⟨⟨hpivEF, hsupLF _ hmL⟩, hsupRF _ hmR⟩, fun l hl => ?_⟩,
                        fun l hl => ?_⟩, fun l hl => ?_⟩, hntCF⟩
                      · rcases hsubLF l hl with hlR | rfl
                        · have h1 := (List.all_eq_true.mp hsL) l hlR
                          simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
                          exact h1.elim Or.inl (fun hm => Or.inr (hsupCF l hm))
                        · right
                          have hhv : hasLitV = true := by dsimp only [hasLitV, cLF]; simp [hl]
                          dsimp only [cF]; simp [hhv]
                      · rcases hsubRF l hl with hlR | rfl
                        · have h1 := (List.all_eq_true.mp hsR) l hlR
                          simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
                          exact h1.elim Or.inl (fun hm => Or.inr (hsupCF l hm))
                        · right
                          have hhv : hasLitV = true := by dsimp only [hasLitV, cRF]; simp [hl]
                          dsimp only [cF]; simp [hhv]
                      · rcases hsubCF l hl with hlc | rfl
                        · have h1 := (List.all_eq_true.mp hsubC) l hlc
                          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
                          rcases h1 with ⟨hlL, hne⟩ | ⟨hlR, hne⟩
                          · exact Or.inl ⟨hsupLF l hlL, hne⟩
                          · exact Or.inr ⟨hsupRF l hlR, hne⟩
                        · have hhv : hasLitV = true := by
                            by_contra hno
                            dsimp only [cF] at hl
                            simp only [Bool.eq_false_of_ne_true hno, Bool.false_eq_true, ↓reduceIte] at hl
                            exact hv_nin (hvarsC litV hl)
                          simp only [hasLitV, Bool.or_eq_true, decide_eq_true_eq] at hhv
                          have hne1 : litV ≠ ⟨piv, true⟩ := fun h => hpiv_ne_v (congrArg QLit.var h).symm
                          have hne2 : litV ≠ ⟨piv, false⟩ := fun h => hpiv_ne_v (congrArg QLit.var h).symm
                          exact hhv.elim (fun h => Or.inl ⟨h, hne1⟩) (fun h => Or.inr ⟨h, hne2⟩)
        obtain ⟨sF, hsF_val, hntS, hvarsS, hntSF, hsubSF, hsupSF⟩ := hstep_lift
        have hlen' : (prevF ++ [sF.clause]).length = (prevR ++ [s.clause]).length := by simp [hlen]
        have hprev' : ∀ (i : Nat) (hi : i < (prevR ++ [s.clause]).length),
            isNonTaut (getElem (prevR ++ [s.clause]) i hi) = true ∧
            (∀ l ∈ getElem (prevR ++ [s.clause]) i hi, l.var ∈ prefixVars rest) ∧
            isNonTaut (getElem (prevF ++ [sF.clause]) i (hlen' ▸ hi)) = true ∧
            (∀ l ∈ getElem (prevF ++ [sF.clause]) i (hlen' ▸ hi),
              l ∈ getElem (prevR ++ [s.clause]) i hi ∨ l = litV) ∧
            (∀ l ∈ getElem (prevR ++ [s.clause]) i hi,
              l ∈ getElem (prevF ++ [sF.clause]) i (hlen' ▸ hi)) := by
          intro i hi
          by_cases hilt : i < prevR.length
          · have hiF : i < prevF.length := hlen ▸ hilt
            simp only [List.getElem_append_left hilt, List.getElem_append_left hiF]
            exact hprev i hilt
          · have hieq : i = prevR.length := by simp at hi; omega
            subst hieq
            simp only [List.getElem_append_right (Nat.le_refl _),
              List.getElem_append_right (Nat.le_of_eq hlen), Nat.sub_self, hlen,
              List.getElem_singleton]
            exact ⟨hntS, hvarsS, hntSF, hsubSF, hsupSF⟩
        obtain ⟨restF, hlen_rest, hval_rest, hlast_rest⟩ :=
          ih (prevR ++ [s.clause]) (prevF ++ [sF.clause]) hlen' hprev' hrest_val
        refine ⟨sF :: restF, by simp [hlen_rest],
          by simp [qbfStepsValid, hsF_val, hval_rest], fun _ => ?_⟩
        cases restSteps with
        | nil =>
            have hnil : restF = [] := List.eq_nil_of_length_eq_zero hlen_rest
            subst hnil
            simpa using ⟨hsubSF, hsupSF, hntSF⟩
        | cons r rs =>
            have hneR : r :: rs ≠ [] := List.cons_ne_nil _ _
            have hneRF : restF ≠ [] := fun h => by rw [h] at hlen_rest; cases hlen_rest
            simpa [List.getLast_cons hneR, List.getLast_cons hneRF] using hlast_rest hneR
  obtain ⟨ssF, hlenF, hvalF, hlast⟩ := hlift π.steps [] [] rfl (fun _ hi => by cases hi) π.valid
  have hneF : ssF ≠ [] := fun h => by
    rw [h] at hlenF; exact π.nonempty (List.eq_nil_of_length_eq_zero hlenF.symm)
  obtain ⟨hsubF, _, _⟩ := hlast π.nonempty
  rw [π.last_nil] at hsubF
  exact ⟨ssF, hneF, hvalF, fun l hl => (hsubF l hl).resolve_left (by simp)⟩

/-- **Refutational Completeness of `Q-Res` (`qres_complete`):**
Every closed false `PCNF` (`evalPCNF Φ = false`) admits a valid `QResProof Φ`. -/
theorem qres_complete : ∀ (Φ : PCNF), evalPCNF Φ = false → Nonempty (QResProof Φ) := by
  suffices hgen : ∀ (n : Nat) (Φ : PCNF), Φ.qprefix.length = n → evalPCNF Φ = false →
      Nonempty (QResProof Φ) from fun Φ hF => hgen Φ.qprefix.length Φ rfl hF
  intro n
  induction n with
  | zero =>
      intro Φ hlen hF
      have hnil : Φ.qprefix = [] := List.eq_nil_of_length_eq_zero hlen
      rcases Φ with ⟨qp, mat, hnd, hwf⟩
      dsimp only at hnil; subst hnil
      dsimp only [evalPCNF, evalPrefixAux] at hF
      obtain ⟨c, hc_in, hc_f⟩ := (evalMatrix_eq_false_iff mat (fun _ => false)).mp hF
      have hc_nil : c = [] := by
        cases c with
        | nil => rfl
        | cons l _ => exfalso; exact List.not_mem_nil (hwf _ hc_in l List.mem_cons_self)
      subst hc_nil
      exact ⟨⟨[.axiomClause []], by simp [qbfStepsValid, QBFResStep.isValid, hc_in, isNonTaut, isTautology],
        List.cons_ne_nil _ _, rfl⟩⟩
  | succ m ih =>
      intro Φ hlen hF
      rcases Φ with ⟨qp, mat, hnd, hwf⟩
      cases qp with
      | nil => simp at hlen
      | cons hd rest =>
          rcases hd with ⟨q, v⟩
          have hrest_len : rest.length = m := by simp at hlen; exact hlen
          have hev := evalPCNF_cons_eq q v rest mat hnd hwf
          dsimp only at hev
          rw [hF] at hev
          let Φ : PCNF := ⟨(q, v) :: rest, mat, hnd, hwf⟩
          cases q with
          | univ =>
              have hcase : evalPCNF (restrictHeadPCNF .univ v rest mat hnd hwf false) = false ∨
                  evalPCNF (restrictHeadPCNF .univ v rest mat hnd hwf true) = false := by
                cases h0 : evalPCNF (restrictHeadPCNF .univ v rest mat hnd hwf false)
                · exact Or.inl rfl
                · cases h1 : evalPCNF (restrictHeadPCNF .univ v rest mat hnd hwf true)
                  · exact Or.inr rfl
                  · rw [h0, h1] at hev; cases hev
              have hfromB : ∀ b : Bool,
                  evalPCNF (restrictHeadPCNF .univ v rest mat hnd hwf b) = false →
                  Nonempty (QResProof Φ) := by
                intro b hb
                obtain ⟨πb⟩ := ih (restrictHeadPCNF .univ v rest mat hnd hwf b) hrest_len hb
                obtain ⟨ss, hne, hval, hall⟩ := lift_qres_from_restrict .univ v rest mat hnd hwf b πb
                cases hcl : (ss.getLast hne).clause with
                | nil => exact ⟨⟨ss, hval, hne, hcl⟩⟩
                | cons a as =>
                    let idx := ss.length - 1
                    have hidx_lt : idx < ss.length :=
                      Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos
                    have hget : getElem? (ss.map QBFResStep.clause) idx = some (a :: as) := by
                      rw [List.getElem?_map, List.getElem?_eq_getElem hidx_lt]
                      simp only [Option.map_some, Option.some.injEq]
                      rw [← List.getLast_eq_getElem hne]; exact hcl
                    have hstep : (QBFResStep.univRed v idx []).isValid false Φ
                        (ss.map QBFResStep.clause) = true := by
                      dsimp only [QBFResStep.isValid]
                      rw [hget]
                      have hqu : quantOf Φ.qprefix v = some .univ := by simp [Φ, quantOf]
                      simp only [hqu, beq_self_eq_true, Bool.true_and, Bool.and_eq_true,
                        List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
                      refine ⟨⟨⟨fun l hl => ?_, fun l hl => Or.inl ?_⟩, fun _ h => by cases h⟩,
                        by decide⟩
                      · have heql : l = ⟨v, !b⟩ := hall l (hcl ▸ hl)
                        left; subst heql; simp [Φ, quantOf]
                      · exact congrArg QLit.var (hall l (hcl ▸ hl))
                    have hval_all : qbfStepsValid false Φ [] (ss ++ [.univRed v idx []]) = true :=
                      qbfStepsValid_append hval (by simp [qbfStepsValid, hstep])
                    exact ⟨⟨ss ++ [.univRed v idx []], hval_all, by simp, by simp [QBFResStep.clause]⟩⟩
              exact hcase.elim (hfromB false) (hfromB true)
          | exist =>
              have h0 : evalPCNF (restrictHeadPCNF .exist v rest mat hnd hwf false) = false := by
                cases h : evalPCNF (restrictHeadPCNF .exist v rest mat hnd hwf false)
                · rfl
                · rw [h] at hev; cases hev
              have h1 : evalPCNF (restrictHeadPCNF .exist v rest mat hnd hwf true) = false := by
                cases h : evalPCNF (restrictHeadPCNF .exist v rest mat hnd hwf true)
                · rfl
                · rw [h, h0] at hev; cases hev
              obtain ⟨π0⟩ := ih (restrictHeadPCNF .exist v rest mat hnd hwf false) hrest_len h0
              obtain ⟨π1⟩ := ih (restrictHeadPCNF .exist v rest mat hnd hwf true) hrest_len h1
              obtain ⟨ss0, hne0, hval0, hall0⟩ :=
                lift_qres_from_restrict .exist v rest mat hnd hwf false π0
              obtain ⟨ss1, hne1, hval1, hall1⟩ :=
                lift_qres_from_restrict .exist v rest mat hnd hwf true π1
              cases hcl0 : (ss0.getLast hne0).clause with
              | nil => exact ⟨⟨ss0, hval0, hne0, hcl0⟩⟩
              | cons a0 as0 =>
                  cases hcl1 : (ss1.getLast hne1).clause with
                  | nil => exact ⟨⟨ss1, hval1, hne1, hcl1⟩⟩
                  | cons a1 as1 =>
                      let prev0 := ss0.map QBFResStep.clause
                      let ss1Shift := ss1.map (shiftQBFResStep_idx prev0.length)
                      have hval1' : qbfStepsValid false Φ prev0 ss1Shift = true := by
                        simpa using shiftQBFResSteps_valid (pfx := prev0) hval1
                      have hval01 : qbfStepsValid false Φ [] (ss0 ++ ss1Shift) = true :=
                        qbfStepsValid_append hval0 (by simpa [prev0] using hval1')
                      have hmap_shift : ss1Shift.map QBFResStep.clause = ss1.map QBFResStep.clause := by
                        dsimp only [ss1Shift]; rw [List.map_map]
                        refine List.map_congr_left fun s _ => ?_; cases s <;> rfl
                      let iL := ss0.length - 1
                      let iR := ss0.length + (ss1.length - 1)
                      have hiL_lt : iL < ss0.length :=
                        Nat.sub_lt (List.length_pos_of_ne_nil hne0) Nat.one_pos
                      have hiR_lt : ss1.length - 1 < ss1.length :=
                        Nat.sub_lt (List.length_pos_of_ne_nil hne1) Nat.one_pos
                      have hgetL : getElem? ((ss0 ++ ss1Shift).map QBFResStep.clause) iL = some (a0 :: as0) := by
                        rw [List.map_append, List.getElem?_append_left (by simp [hiL_lt]),
                          List.getElem?_map, List.getElem?_eq_getElem hiL_lt]
                        simp only [Option.map_some, Option.some.injEq]
                        rw [← List.getLast_eq_getElem hne0]; exact hcl0
                      have hgetR : getElem? ((ss0 ++ ss1Shift).map QBFResStep.clause) iR = some (a1 :: as1) := by
                        rw [List.map_append, hmap_shift,
                          List.getElem?_append_right (by simp; omega)]
                        have hsub : iR - (ss0.map QBFResStep.clause).length = ss1.length - 1 := by
                          simp [iR]
                        rw [hsub, List.getElem?_map, List.getElem?_eq_getElem hiR_lt]
                        simp only [Option.map_some, Option.some.injEq]
                        rw [← List.getLast_eq_getElem hne1]; exact hcl1
                      have ha0 : a0 = ⟨v, true⟩ := hall0 a0 (hcl0 ▸ List.mem_cons_self)
                      have ha1 : a1 = ⟨v, false⟩ := hall1 a1 (hcl1 ▸ List.mem_cons_self)
                      have hstep : (QBFResStep.resolve v iL iR []).isValid false Φ
                          ((ss0 ++ ss1Shift).map QBFResStep.clause) = true := by
                        dsimp only [QBFResStep.isValid]
                        rw [hgetL, hgetR]
                        have hqe : quantOf Φ.qprefix v = some .exist := by simp [Φ, quantOf]
                        simp only [Bool.false_eq_true, ↓reduceIte, hqe, beq_self_eq_true,
                          Bool.true_and, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
                          decide_eq_true_eq]
                        refine ⟨⟨⟨⟨⟨ha0 ▸ List.mem_cons_self, ha1 ▸ List.mem_cons_self⟩,
                          fun l hl => Or.inl (hall0 l (hcl0 ▸ hl))⟩,
                          fun l hl => Or.inl (hall1 l (hcl1 ▸ hl))⟩,
                          fun _ h => by cases h⟩, by decide⟩
                      have hval_all : qbfStepsValid false Φ []
                          ((ss0 ++ ss1Shift) ++ [.resolve v iL iR []]) = true :=
                        qbfStepsValid_append hval01 (by
                          rw [List.nil_append]; simp only [qbfStepsValid, Bool.and_true]; exact hstep)
                      exact ⟨⟨(ss0 ++ ss1Shift) ++ [.resolve v iL iR []], hval_all,
                        by simp, by simp [QBFResStep.clause]⟩⟩

/-- **Refutational Completeness of `LQU+-Res` (`lquPlus_complete`):**
Every closed false `PCNF` (`evalPCNF Φ = false`) admits a valid `LQUPlusProof Φ`. -/
theorem lquPlus_complete (Φ : PCNF) (hF : evalPCNF Φ = false) : Nonempty (LQUPlusProof Φ) := by
  obtain ⟨π⟩ := qres_complete Φ hF
  exact ⟨ldQResToLQUPlus (qResToLDQRes π)⟩

/-! ## Section 2: Reusable `CorePolyTimeFn` Pair-List Combinators -/

/-- Strict bit-length contraction for `fstWord`/`sndWord` on every non-empty word:
`2 * (fstWord rem).length + (sndWord rem).length + 1 ≤ rem.length`. -/
theorem fst_snd_length_lt {rem : BWord} (hne : rem ≠ []) :
    2 * (fstWord rem).length + (sndWord rem).length + 1 ≤ rem.length := by
  have hpos : 1 ≤ rem.length := List.length_pos_of_ne_nil hne
  dsimp only [fstWord, sndWord]
  cases hu : unpairWord rem with
  | none => simp only [Option.getD_none, List.length_nil]; omega
  | some p =>
      dsimp only [unpairWord] at hu
      cases hp : parseUnary rem with
      | none => rw [hp] at hu; cases hu
      | some q =>
          rw [hp] at hu
          dsimp only at hu
          split at hu
          · rename_i hle
            simp only [Option.some.injEq] at hu
            subst hu
            have hrem := parseUnary_sound hp
            have hlen : rem.length = q.1 + 1 + q.2.length := by
              rw [hrem, List.length_append, unary_length]
            simp only [Option.getD_some, List.length_take, List.length_drop]
            omega
          · cases hu

/-- Conditional branching on `[b]`-valued `CorePolyTimeFn` Boolean predicates. -/
theorem core_iteBoolW {p a b : BWord → Bool}
    (hp : CorePolyTimeFn (fun u => [p u])) (ha : CorePolyTimeFn (fun u => [a u]))
    (hb : CorePolyTimeFn (fun u => [b u])) :
    CorePolyTimeFn (fun u => [if p u then a u else b u]) :=
  (core_iteBool hp ha hb).of_eq fun u => by cases p u <;> rfl

/-- Boolean `||` combinator for `[b]`-valued `CorePolyTimeFn` predicates. -/
theorem core_orW {a b : BWord → Bool}
    (ha : CorePolyTimeFn (fun u => [a u])) (hb : CorePolyTimeFn (fun u => [b u])) :
    CorePolyTimeFn (fun u => [a u || b u]) :=
  (core_iteBool ha (core_const [true]) hb).of_eq fun u => by cases a u <;> rfl

/-- Boolean `!` combinator for `[b]`-valued `CorePolyTimeFn` predicates. -/
theorem core_notW {a : BWord → Bool}
    (ha : CorePolyTimeFn (fun u => [a u])) :
    CorePolyTimeFn (fun u => [!a u]) :=
  (core_iteBool ha (core_const [false]) (core_const [true])).of_eq fun u => by cases a u <;> rfl

/-- Generic bounded fold over a `pairWord`-encoded list `xsW` starting at `initW` with context `u`. -/
def pairListFoldlW (itemStep : BWord → BWord → BWord → BWord) (xsW initW u : BWord) : BWord :=
  sndWord (xsW.foldl (fun acc _ =>
    let rem := fstWord acc
    let st := sndWord acc
    if rem.isEmpty then acc else pairWord (sndWord rem) (itemStep (fstWord rem) st u))
    (pairWord xsW initW))

/-- Number of elements of a list never exceeds its `encodePairList` bit-length. -/
theorem encodePairList_length_ge (xs : List BWord) : xs.length ≤ (encodePairList xs).length := by
  induction xs with
  | nil => simp [encodePairList]
  | cons x rest ih =>
      simp only [encodePairList, pairWord_length, List.length_cons]
      omega

private theorem pairListFoldlW_aux (itemStep : BWord → BWord → BWord → BWord) (u : BWord)
    (xs : List BWord) (initW bits : BWord) (hbits : xs.length ≤ bits.length) :
    bits.foldl (fun acc _ =>
      let rem := fstWord acc
      let st := sndWord acc
      if rem.isEmpty then acc else pairWord (sndWord rem) (itemStep (fstWord rem) st u))
      (pairWord (encodePairList xs) initW) =
      pairWord [] (xs.foldl (fun st item => itemStep item st u) initW) := by
  induction xs generalizing initW bits with
  | nil =>
      clear hbits
      induction bits with
      | nil => rfl
      | cons _ bs ih => simpa [encodePairList] using ih
  | cons x rest ih =>
      cases bits with
      | nil => simp at hbits
      | cons b bs =>
          simp only [List.length_cons, Nat.succ_le_succ_iff] at hbits
          simp only [List.foldl_cons, encodePairList, fstWord_pairWord, sndWord_pairWord]
          have hne : (pairWord x (encodePairList rest)).isEmpty = false := by
            cases hw : pairWord x (encodePairList rest) with
            | nil => have := congrArg List.length hw; simp [pairWord_length] at this
            | cons _ _ => rfl
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          exact ih (itemStep x initW u) bs hbits

/-- Exact agreement of `pairListFoldlW` with `List.foldl` on every `encodePairList xs`. -/
theorem pairListFoldlW_encode (itemStep : BWord → BWord → BWord → BWord) (xs : List BWord)
    (initW u : BWord) :
    pairListFoldlW itemStep (encodePairList xs) initW u =
      xs.foldl (fun st item => itemStep item st u) initW := by
  dsimp only [pairListFoldlW]
  rw [pairListFoldlW_aux itemStep u xs initW (encodePairList xs) (encodePairList_length_ge xs),
    sndWord_pairWord]

/-- Linear-growth bounded-fold theorem: if `itemStep` grows state length by at most
`cItem * item.length + cStep * (u.length + 1) ^ kStep` per step, then `pairListFoldlW` is
`CorePolyTimeFn`. -/
theorem core_pairListFoldlW_linear {xsFn initFn : BWord → BWord}
    {itemStep : BWord → BWord → BWord → BWord}
    (hxs : CorePolyTimeFn xsFn) (hinit : CorePolyTimeFn initFn)
    (hstep : CorePolyTimeFn
      (fun p => itemStep (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))))
    (cItem cStep kStep : Nat)
    (hgrow : ∀ u item st, item.length ≤ (xsFn u).length →
      (itemStep item st u).length ≤ st.length + cItem * item.length + cStep * (u.length + 1) ^ kStep) :
    CorePolyTimeFn (fun u => pairListFoldlW itemStep (xsFn u) (initFn u) u) := by
  obtain ⟨Cx, Dx, hCx⟩ := corePolyTimeFn_output_length_bound hxs
  obtain ⟨Ci, Di, hCi⟩ := corePolyTimeFn_output_length_bound hinit
  let W : BWord → Nat := fun u => cItem + cStep * (u.length + 1) ^ kStep
  let kM := max (max Dx Di) (Dx + kStep)
  let CM := 2 * Cx + Ci + (cItem + cStep) * Cx + 2
  let loopStep : Bool → BWord → BWord → BWord := fun _ acc u =>
    let rem := fstWord acc
    let st := sndWord acc
    if rem.isEmpty then acc else pairWord (sndWord rem) (itemStep (fstWord rem) st u)
  have hloopStep : CorePolyTimeFn
      (fun p => loopStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let p_acc := core_fst_of core_snd
    let p_u := core_snd_of core_snd
    let p_rem := core_fst_of p_acc
    let p_st := core_snd_of p_acc
    have hnext := core_comp hstep (core_pair (core_fst_of p_rem) (core_pair p_st p_u))
    exact (core_iteBool (core_isNil_of p_rem) p_acc
      (core_pair (core_snd_of p_rem) hnext)).of_eq fun p => by
      dsimp only [loopStep]
      cases hr : fstWord (fstWord (sndWord p)) with
      | nil => simp
      | cons _ _ => simp
  let Inv : BWord → BWord → Prop := fun u acc =>
    ∃ rem st, acc = pairWord rem st ∧ rem.length ≤ (xsFn u).length ∧
      st.length + W u * rem.length ≤ (initFn u).length + W u * (xsFn u).length
  have hfold := core_loopBits_bounded hxs (core_pair hxs hinit) hloopStep Inv CM kM
    (fun u => ⟨xsFn u, initFn u, rfl, Nat.le_refl _, Nat.le_refl _⟩)
    (fun u _ acc ⟨rem, st, ha, hrem, hpot⟩ => by
      subst ha
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1M : 1 ≤ (u.length + 1) ^ kM := Nat.pow_pos hn
      have hrem_le : rem.length ≤ Cx * (u.length + 1) ^ kM :=
        Nat.le_trans hrem (Nat.le_trans (hCx u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn
            (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))))
      have hinit_le : (initFn u).length ≤ Ci * (u.length + 1) ^ kM :=
        Nat.le_trans (hCi u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))))
      have hW_le : W u * (xsFn u).length ≤ (cItem + cStep) * Cx * (u.length + 1) ^ kM := by
        have hW1 : W u ≤ (cItem + cStep) * (u.length + 1) ^ kStep := by
          dsimp only [W]
          have h1s : 1 ≤ (u.length + 1) ^ kStep := Nat.pow_pos hn
          rw [Nat.add_mul]
          have := Nat.mul_le_mul_left cItem h1s
          omega
        have hmul := Nat.mul_le_mul hW1 (hCx u)
        have hpow : (u.length + 1) ^ kStep * (u.length + 1) ^ Dx ≤ (u.length + 1) ^ kM := by
          rw [← Nat.pow_add, Nat.add_comm kStep Dx]
          exact Nat.pow_le_pow_right hn (Nat.le_max_right _ _)
        calc W u * (xsFn u).length
            ≤ (cItem + cStep) * (u.length + 1) ^ kStep * (Cx * (u.length + 1) ^ Dx) := hmul
          _ = (cItem + cStep) * Cx * ((u.length + 1) ^ kStep * (u.length + 1) ^ Dx) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm]
          _ ≤ (cItem + cStep) * Cx * (u.length + 1) ^ kM := Nat.mul_le_mul_left _ hpow
      have hst_le : st.length ≤ Ci * (u.length + 1) ^ kM + (cItem + cStep) * Cx * (u.length + 1) ^ kM := by
        omega
      refine ⟨?_, ?_⟩
      · have hCM_eq : CM * (u.length + 1) ^ kM =
            2 * (Cx * (u.length + 1) ^ kM) + Ci * (u.length + 1) ^ kM +
            (cItem + cStep) * Cx * (u.length + 1) ^ kM + 2 * (u.length + 1) ^ kM := by
          dsimp only [CM]
          simp only [Nat.add_mul, Nat.mul_assoc]
        rw [pairWord_length, hCM_eq]
        omega
      · cases rem with
        | nil => exact ⟨[], st, rfl, Nat.zero_le _, hpot⟩
        | cons b bs =>
            dsimp only [loopStep]
            simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte]
            have hlt := fst_snd_length_lt (List.cons_ne_nil b bs)
            have hitem_le : (fstWord (b :: bs)).length ≤ (xsFn u).length :=
              Nat.le_trans (fstWord_length_le _) hrem
            have hst' := hgrow u (fstWord (b :: bs)) st hitem_le
            refine ⟨sndWord (b :: bs), itemStep (fstWord (b :: bs)) st u, rfl,
              Nat.le_trans (sndWord_length_le _) hrem, ?_⟩
            have hW_step : cItem * (fstWord (b :: bs)).length + cStep * (u.length + 1) ^ kStep +
                W u * (sndWord (b :: bs)).length ≤ W u * (b :: bs).length := by
              have h1 : cItem * (fstWord (b :: bs)).length + cItem * (sndWord (b :: bs)).length ≤
                  cItem * (b :: bs).length := by
                rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
              have h2 : cStep * (u.length + 1) ^ kStep +
                  cStep * (u.length + 1) ^ kStep * (sndWord (b :: bs)).length ≤
                  cStep * (u.length + 1) ^ kStep * (b :: bs).length := by
                have h2' : 1 + (sndWord (b :: bs)).length ≤ (b :: bs).length := by omega
                have h2m := Nat.mul_le_mul_left (cStep * (u.length + 1) ^ kStep) h2'
                simpa [Nat.mul_add, Nat.mul_one] using h2m
              dsimp only [W] at *
              simp only [Nat.add_mul] at *
              omega
            omega)
  exact core_snd_of hfold

/-- Bounded universal quantifier `pairListAllW p xsW u` over a `pairWord` list `xsW`. -/
def pairListAllW (p : BWord → BWord → Bool) (xsW u : BWord) : Bool :=
  (pairListFoldlW (fun item st ctx => [st == [true] && p item ctx]) xsW [true] u) == [true]

/-- `pairListAllW` matches `List.all` on every `encodePairList xs`. -/
theorem pairListAllW_encode (p : BWord → BWord → Bool) (xs : List BWord) (u : BWord) :
    pairListAllW p (encodePairList xs) u = xs.all (fun item => p item u) := by
  dsimp only [pairListAllW]
  rw [pairListFoldlW_encode]
  suffices hgen : ∀ (ys : List BWord) (acc : Bool),
      (ys.foldl (fun st item => [st == [true] && p item u]) [acc] == [true]) =
        (acc && ys.all (fun item => p item u)) by
    simpa using hgen xs true
  intro ys
  induction ys with
  | nil => intro acc; cases acc <;> rfl
  | cons y rest ih =>
      intro acc
      simp only [List.foldl_cons, List.all_cons]
      have hstep : (([acc] : BWord) == [true]) = acc := by cases acc <;> rfl
      rw [hstep, ih (acc && p y u), Bool.and_assoc]

/-- `pairListAllW` preserves `CorePolyTimeFn`. -/
theorem core_pairListAllW {xsFn : BWord → BWord} {p : BWord → BWord → Bool}
    (hxs : CorePolyTimeFn xsFn)
    (hp : CorePolyTimeFn (fun q => [p (fstWord q) (sndWord q)])) :
    CorePolyTimeFn (fun u => [pairListAllW p (xsFn u) u]) := by
  have hstep : CorePolyTimeFn (fun q =>
      [fstWord (sndWord q) == [true] && p (fstWord q) (sndWord (sndWord q))]) := by
    have h1 := core_eq (core_fst_of core_snd) (core_const [true])
    have h2 : CorePolyTimeFn (fun q => [p (fstWord q) (sndWord (sndWord q))]) :=
      (core_comp hp (core_pair core_fst (core_snd_of core_snd))).of_eq fun q => by
        rw [fstWord_pairWord, sndWord_pairWord]
    exact core_andW h1 h2
  have hfold := core_pairListFoldlW_linear
    (itemStep := fun item st ctx => [st == [true] && p item ctx])
    hxs (core_const [true]) hstep 0 1 0 (fun _ _ _ _ => by simp)
  exact core_eq hfold (core_const [true])

/-- Congruence for `pairListFoldlW` when step functions agree on all items. -/
theorem pairListFoldlW_congr {f₁ f₂ : BWord → BWord → BWord → BWord} {xsW initW u₁ u₂ : BWord}
    (h : ∀ item st, f₁ item st u₁ = f₂ item st u₂) :
    pairListFoldlW f₁ xsW initW u₁ = pairListFoldlW f₂ xsW initW u₂ := by
  dsimp only [pairListFoldlW]
  congr 1
  suffices hgen : ∀ (bits acc : BWord),
      bits.foldl (fun a _ => let r := fstWord a; let s := sndWord a
        if r.isEmpty then a else pairWord (sndWord r) (f₁ (fstWord r) s u₁)) acc =
      bits.foldl (fun a _ => let r := fstWord a; let s := sndWord a
        if r.isEmpty then a else pairWord (sndWord r) (f₂ (fstWord r) s u₂)) acc from
    hgen xsW (pairWord xsW initW)
  intro bits
  induction bits with
  | nil => intro _; rfl
  | cons _ bs ih =>
      intro acc
      simp only [List.foldl_cons]
      have hst : (if (fstWord acc).isEmpty then acc else
            pairWord (sndWord (fstWord acc)) (f₁ (fstWord (fstWord acc)) (sndWord acc) u₁)) =
          (if (fstWord acc).isEmpty then acc else
            pairWord (sndWord (fstWord acc)) (f₂ (fstWord (fstWord acc)) (sndWord acc) u₂)) := by
        split
        · rfl
        · rw [h]
      rw [hst]
      exact ih _

/-- Membership test `pairListMemW tgtW xsW` over a `pairWord` list `xsW`. -/
def pairListMemW (tgtW xsW : BWord) : Bool :=
  !pairListAllW (fun item tgt => item != tgt) xsW tgtW

/-- `pairListMemW` matches `decide (tgtW ∈ xs)` on every `encodePairList xs`. -/
theorem pairListMemW_encode (tgtW : BWord) (xs : List BWord) :
    pairListMemW tgtW (encodePairList xs) = decide (tgtW ∈ xs) := by
  dsimp only [pairListMemW]
  rw [pairListAllW_encode]
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.all_cons, Bool.not_and, ih, List.mem_cons]
      by_cases h : tgtW = x
      · subst h; simp
      · have hne : (x != tgtW) = true := bne_iff_ne.mpr (Ne.symm h)
        simp [hne, h]

/-- `pairListMemW` preserves `CorePolyTimeFn`. -/
theorem core_pairListMemW {tgtFn xsFn : BWord → BWord}
    (htgt : CorePolyTimeFn tgtFn) (hxs : CorePolyTimeFn xsFn) :
    CorePolyTimeFn (fun u => [pairListMemW (tgtFn u) (xsFn u)]) := by
  have hp : CorePolyTimeFn (fun q => [fstWord q != fstWord (sndWord q)]) :=
    (core_notW (core_eq core_fst (core_fst_of core_snd))).of_eq fun q => by simp [bne]
  have hall := core_pairListAllW (p := fun item ctx => item != fstWord ctx) core_snd hp
  have hcomp0 : CorePolyTimeFn (fun u =>
      [pairListAllW (fun item ctx => item != fstWord ctx) (xsFn u) (pairWord (tgtFn u) (xsFn u))]) :=
    (core_comp hall (core_pair htgt hxs)).of_eq fun u => by
      rw [sndWord_pairWord]
  exact (core_notW hcomp0).of_eq fun u => by
    dsimp only [pairListMemW, pairListAllW]
    congr 1; congr 1; congr 1
    exact pairListFoldlW_congr fun item st => by rw [fstWord_pairWord]

/-- Reversal `pairListRevW xsW` of a `pairWord`-encoded list. -/
def pairListRevW (xsW : BWord) : BWord :=
  pairListFoldlW (fun item st _ => pairWord item st) xsW [] []

private theorem pairListRevFold_length_le (bits rem st : BWord) :
    (sndWord (bits.foldl (fun acc _ =>
      if (fstWord acc).isEmpty then acc
      else pairWord (sndWord (fstWord acc)) (pairWord (fstWord (fstWord acc)) (sndWord acc)))
      (pairWord rem st))).length ≤ rem.length + st.length := by
  induction bits generalizing rem st with
  | nil => simp
  | cons _ bs ih =>
      simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord]
      cases rem with
      | nil => simpa using ih [] st
      | cons b bs' =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          have h1 := ih (sndWord (b :: bs')) (pairWord (fstWord (b :: bs')) st)
          have hlt := fst_snd_length_lt (List.cons_ne_nil b bs')
          rw [pairWord_length] at h1
          omega

/-- `pairListRevW` never increases bit-length (`(pairListRevW xsW).length ≤ xsW.length`). -/
theorem pairListRevW_length_le (xsW : BWord) : (pairListRevW xsW).length ≤ xsW.length := by
  simpa [pairListRevW, pairListFoldlW] using pairListRevFold_length_le xsW xsW []

/-- `pairListRevW` matches `encodePairList xs.reverse` on every `encodePairList xs`. -/
theorem pairListRevW_encode (xs : List BWord) :
    pairListRevW (encodePairList xs) = encodePairList xs.reverse := by
  dsimp only [pairListRevW]
  rw [pairListFoldlW_encode]
  suffices hgen : ∀ (ys acc : List BWord),
      ys.foldl (fun st item => pairWord item st) (encodePairList acc) =
        encodePairList (ys.reverse ++ acc) by
    have h0 := hgen xs []
    dsimp only [encodePairList] at h0
    simpa using h0
  intro ys
  induction ys with
  | nil => intro acc; simp
  | cons y rest ih =>
      intro acc
      simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih (y :: acc)

/-- `pairListRevW` preserves `CorePolyTimeFn`. -/
theorem core_pairListRevW {xsFn : BWord → BWord} (hxs : CorePolyTimeFn xsFn) :
    CorePolyTimeFn (fun u => pairListRevW (xsFn u)) := by
  have hstep : CorePolyTimeFn (fun p => pairWord (fstWord p) (fstWord (sndWord p))) :=
    core_pair core_fst (core_fst_of core_snd)
  exact (core_pairListFoldlW_linear
    (itemStep := fun item st _ => pairWord item st)
    hxs (core_const []) hstep 2 1 0
    (fun _ item st _ => by rw [pairWord_length, Nat.pow_zero, Nat.mul_one]; omega)).of_eq fun _ => rfl

/-- Append two `pairWord`-encoded lists `xsW` and `ysW`. -/
def pairListAppendW (xsW ysW : BWord) : BWord :=
  pairListFoldlW (fun item st _ => pairWord item st) (pairListRevW xsW) ysW []

/-- Exact bit-length bound for `pairListAppendW`. -/
theorem pairListAppendW_length_le (xsW ysW : BWord) :
    (pairListAppendW xsW ysW).length ≤ xsW.length + ysW.length := by
  have h1 : (pairListAppendW xsW ysW).length ≤ (pairListRevW xsW).length + ysW.length :=
    pairListRevFold_length_le (pairListRevW xsW) (pairListRevW xsW) ysW
  have h2 := pairListRevW_length_le xsW
  omega

/-- `pairListAppendW` matches `encodePairList (xs ++ ys)` on encoded lists. -/
theorem pairListAppendW_encode (xs ys : List BWord) :
    pairListAppendW (encodePairList xs) (encodePairList ys) = encodePairList (xs ++ ys) := by
  dsimp only [pairListAppendW]
  rw [pairListRevW_encode, pairListFoldlW_encode]
  suffices hgen : ∀ (zs acc : List BWord),
      zs.foldl (fun st item => pairWord item st) (encodePairList acc) =
        encodePairList (zs.reverse ++ acc) by
    simpa [List.reverse_reverse] using hgen xs.reverse ys
  intro zs
  induction zs with
  | nil => intro acc; simp
  | cons z rest ih =>
      intro acc
      simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih (z :: acc)

/-- `pairListAppendW` preserves `CorePolyTimeFn`. -/
theorem core_pairListAppendW {xsFn ysFn : BWord → BWord}
    (hxs : CorePolyTimeFn xsFn) (hys : CorePolyTimeFn ysFn) :
    CorePolyTimeFn (fun u => pairListAppendW (xsFn u) (ysFn u)) := by
  have hstep : CorePolyTimeFn (fun p => pairWord (fstWord p) (fstWord (sndWord p))) :=
    core_pair core_fst (core_fst_of core_snd)
  exact (core_pairListFoldlW_linear
    (itemStep := fun item st _ => pairWord item st)
    (core_pairListRevW hxs) hys hstep 2 1 0
    (fun _ item st _ => by rw [pairWord_length, Nat.pow_zero, Nat.mul_one]; omega)).of_eq fun _ => rfl

/-- Filter a `pairWord`-encoded list `xsW` by a predicate `p item u`. -/
def pairListFilterW (p : BWord → BWord → Bool) (xsW u : BWord) : BWord :=
  pairListRevW (pairListFoldlW (fun item st ctx => if p item ctx then pairWord item st else st) xsW [] u)

/-- `pairListFilterW` matches `encodePairList (xs.filter ...)` on encoded lists. -/
theorem pairListFilterW_encode (p : BWord → BWord → Bool) (xs : List BWord) (u : BWord) :
    pairListFilterW p (encodePairList xs) u = encodePairList (xs.filter fun item => p item u) := by
  dsimp only [pairListFilterW]
  rw [pairListFoldlW_encode]
  suffices hgen : ∀ (ys acc : List BWord),
      ys.foldl (fun st item => if p item u then pairWord item st else st) (encodePairList acc) =
        encodePairList ((ys.filter fun item => p item u).reverse ++ acc) by
    have h0 := hgen xs []
    dsimp only [encodePairList] at h0
    rw [h0, List.append_nil, pairListRevW_encode, List.reverse_reverse]
  intro ys
  induction ys with
  | nil => intro acc; simp
  | cons y rest ih =>
      intro acc
      simp only [List.foldl_cons, List.filter_cons]
      cases p y u with
      | false => simpa using ih acc
      | true =>
          simp only [↓reduceIte, List.reverse_cons, List.append_assoc, List.singleton_append]
          exact ih (y :: acc)

/-- `pairListFilterW` preserves `CorePolyTimeFn`. -/
theorem core_pairListFilterW {xsFn : BWord → BWord} {p : BWord → BWord → Bool}
    (hxs : CorePolyTimeFn xsFn)
    (hp : CorePolyTimeFn (fun q => [p (fstWord q) (sndWord q)])) :
    CorePolyTimeFn (fun u => pairListFilterW p (xsFn u) u) := by
  have hcond : CorePolyTimeFn (fun q => [p (fstWord q) (sndWord (sndWord q))]) :=
    (core_comp hp (core_pair core_fst (core_snd_of core_snd))).of_eq fun q => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have hstep : CorePolyTimeFn (fun q =>
      if p (fstWord q) (sndWord (sndWord q)) then pairWord (fstWord q) (fstWord (sndWord q))
      else fstWord (sndWord q)) :=
    core_iteBool hcond (core_pair core_fst (core_fst_of core_snd)) (core_fst_of core_snd)
  have hfold := core_pairListFoldlW_linear
    (itemStep := fun item st ctx => if p item ctx then pairWord item st else st)
    hxs (core_const []) hstep 2 1 0
    (fun u item st _ => by
      cases p item u
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.pow_zero, Nat.mul_one]; omega
      · simp only [↓reduceIte, pairWord_length, Nat.pow_zero, Nat.mul_one]; omega)
  exact core_pairListRevW hfold

/-- Map a function `f item u` over a `pairWord`-encoded list `xsW`. -/
def pairListMapW (f : BWord → BWord → BWord) (xsW u : BWord) : BWord :=
  pairListRevW (pairListFoldlW (fun item st ctx => pairWord (f item ctx) st) xsW [] u)

/-- `pairListMapW` matches `encodePairList (xs.map ...)` on encoded lists. -/
theorem pairListMapW_encode (f : BWord → BWord → BWord) (xs : List BWord) (u : BWord) :
    pairListMapW f (encodePairList xs) u = encodePairList (xs.map fun item => f item u) := by
  dsimp only [pairListMapW]
  rw [pairListFoldlW_encode]
  suffices hgen : ∀ (ys acc : List BWord),
      ys.foldl (fun st item => pairWord (f item u) st) (encodePairList acc) =
        encodePairList ((ys.map fun item => f item u).reverse ++ acc) by
    have h0 := hgen xs []
    dsimp only [encodePairList] at h0
    rw [h0, List.append_nil, pairListRevW_encode, List.reverse_reverse]
  intro ys
  induction ys with
  | nil => intro acc; simp
  | cons y rest ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      exact ih (f y u :: acc)

/-- `pairListMapW` preserves `CorePolyTimeFn` whenever `f` has bounded linear/poly output growth. -/
theorem core_pairListMapW {xsFn : BWord → BWord} {f : BWord → BWord → BWord}
    (hxs : CorePolyTimeFn xsFn)
    (hf : CorePolyTimeFn (fun q => f (fstWord q) (sndWord q)))
    (cItem cStep kStep : Nat)
    (hgrow : ∀ u item, item.length ≤ (xsFn u).length →
      (f item u).length ≤ cItem * item.length + cStep * (u.length + 1) ^ kStep) :
    CorePolyTimeFn (fun u => pairListMapW f (xsFn u) u) := by
  have hf' : CorePolyTimeFn (fun q => f (fstWord q) (sndWord (sndWord q))) :=
    (core_comp hf (core_pair core_fst (core_snd_of core_snd))).of_eq fun q => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have hstep : CorePolyTimeFn (fun q =>
      pairWord (f (fstWord q) (sndWord (sndWord q))) (fstWord (sndWord q))) :=
    core_pair hf' (core_fst_of core_snd)
  have hfold := core_pairListFoldlW_linear
    (itemStep := fun item st ctx => pairWord (f item ctx) st)
    hxs (core_const []) hstep
    (2 * cItem) (2 * cStep + 1) kStep
    (fun u item st hle => by
      have h1 := hgrow u item hle
      have hpow : 1 ≤ (u.length + 1) ^ kStep := Nat.pow_pos (Nat.succ_pos _)
      rw [pairWord_length, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_assoc]
      omega)
  exact core_pairListRevW hfold

/-! ## Section 3: Canonical `PCNF` & `LQU+-Res` Binary Word Codecs and `CorePolyTimeFn` Primitives -/

/-- Exact unary word decoder returning `some n` iff `w = unary n`. -/
def decodeUnaryW (w : BWord) : Option Nat :=
  match parseUnary w with
  | some (n, []) => some n
  | _ => none

/-- Round-trip of `decodeUnaryW` on `unary n`. -/
@[simp] theorem decodeUnaryW_unary (n : Nat) : decodeUnaryW (unary n) = some n := by
  dsimp only [decodeUnaryW]
  have h := parseUnary_append n []
  simp only [List.append_nil] at h
  rw [h]

/-- Exact characterization of `decodeUnaryW w = some n`. -/
theorem decodeUnaryW_eq_some_iff {w : BWord} {n : Nat} :
    decodeUnaryW w = some n ↔ w = unary n := by
  constructor
  · intro h
    dsimp only [decodeUnaryW] at h
    cases hp : parseUnary w with
    | none => rw [hp] at h; cases h
    | some p =>
        rw [hp] at h
        rcases p with ⟨m, r⟩
        cases r with
        | cons _ _ => cases h
        | nil =>
            simp only [Option.some.injEq] at h
            subst h
            have hs := parseUnary_sound hp
            rw [List.append_nil] at hs
            exact hs
  · intro h; subst h; exact decodeUnaryW_unary n

/-- `isUnaryWordBool w = true` iff `(decodeUnaryW w).isSome`. -/
theorem isUnaryWordBool_eq_decodeUnaryW_isSome (w : BWord) :
    isUnaryWordBool w = (decodeUnaryW w).isSome := by
  cases h : isUnaryWordBool w with
  | true =>
      obtain ⟨k, rfl⟩ := (isUnaryWordBool_iff w).mp h
      simp
  | false =>
      cases hd : decodeUnaryW w with
      | none => rfl
      | some k =>
          have hk := decodeUnaryW_eq_some_iff.mp hd
          subst hk
          have ht := (isUnaryWordBool_iff (unary k)).mpr ⟨k, rfl⟩
          rw [ht] at h; cases h

/-- Binary word encoding of a Boolean `QLit`. -/
def encodeQLitW (l : QLit) : BWord :=
  pairWord [l.sign] (unary l.var)

/-- Binary word decoder for `QLit`. -/
def decodeQLitW (w : BWord) : Option QLit :=
  match unpairWord w with
  | some ([s], vW) => (decodeUnaryW vW).map fun v => ⟨v, s⟩
  | _ => none

/-- Round-trip of `decodeQLitW` on `encodeQLitW`. -/
@[simp] theorem decodeQLitW_encode (l : QLit) : decodeQLitW (encodeQLitW l) = some l := by
  simp [decodeQLitW, encodeQLitW]

/-- Soundness of `decodeQLitW`. -/
theorem decodeQLitW_sound {w : BWord} {l : QLit} (h : decodeQLitW w = some l) :
    w = encodeQLitW l := by
  dsimp only [decodeQLitW] at h
  cases hu : unpairWord w with
  | none => rw [hu] at h; cases h
  | some p =>
      rw [hu] at h
      rcases p with ⟨sW, vW⟩
      cases sW with
      | nil => cases h
      | cons s tl =>
          cases tl with
          | cons _ _ => cases h
          | nil =>
              dsimp only at h
              cases hd : decodeUnaryW vW with
              | none => rw [hd] at h; cases h
              | some v =>
                  rw [hd] at h
                  simp only [Option.map_some, Option.some.injEq] at h
                  subst h
                  have hv := decodeUnaryW_eq_some_iff.mp hd
                  subst hv
                  have hpair : w = pairWord [s] (unary v) := by
                    dsimp only [unpairWord] at hu
                    cases hp : parseUnary w with
                    | none => rw [hp] at hu; cases hu
                    | some q =>
                        rw [hp] at hu; dsimp only at hu
                        split at hu
                        · rename_i hle
                          simp only [Option.some.injEq, Prod.mk.injEq] at hu
                          rcases hu with ⟨h1, h2⟩
                          have hs := parseUnary_sound hp
                          have hlen : q.1 = ([s] : BWord).length := by
                            rw [← h1, List.length_take_of_le hle]
                          rw [hs, hlen]
                          dsimp only [pairWord]
                          rw [List.append_assoc, ← h1, ← h2, List.take_append_drop]
                        · cases hu
                  exact hpair

/-- Round-trip of `unpairWord`: `unpairWord w = some (a, b) → w = pairWord a b`. -/
theorem unpairWord_sound {w a b : BWord} (hu : unpairWord w = some (a, b)) :
    w = pairWord a b := by
  dsimp only [unpairWord] at hu
  cases hp : parseUnary w with
  | none => rw [hp] at hu; cases hu
  | some q =>
      rw [hp] at hu; dsimp only at hu
      split at hu
      · rename_i hle
        simp only [Option.some.injEq, Prod.mk.injEq] at hu
        rcases hu with ⟨h1, h2⟩
        have hs := parseUnary_sound hp
        have hlen : q.1 = a.length := by rw [← h1, List.length_take_of_le hle]
        rw [hs, hlen]; dsimp only [pairWord]
        rw [List.append_assoc, ← h1, ← h2, List.take_append_drop]
      · cases hu

/-- Binary word encoding of a `QClause`. -/
def encodeQClauseW (c : QClause) : BWord :=
  encodePairList (c.map encodeQLitW)

/-- Binary word decoder for `QClause`. -/
def decodeQClauseW (w : BWord) : Option QClause :=
  (decodePairList w).bind (List.mapM decodeQLitW)

/-- Binary word encoding of a prefix entry `(q, v)`. -/
def encodeQEntryW (e : Quant × Nat) : BWord :=
  pairWord [e.1 == .univ] (unary e.2)

/-- Binary word decoder for a prefix entry `(q, v)`. -/
def decodeQEntryW (w : BWord) : Option (Quant × Nat) :=
  match unpairWord w with
  | some ([b], vW) => (decodeUnaryW vW).map fun v => (if b then .univ else .exist, v)
  | _ => none

/-- Round-trip of `decodeQEntryW` on `encodeQEntryW`. -/
@[simp] theorem decodeQEntryW_encode (e : Quant × Nat) : decodeQEntryW (encodeQEntryW e) = some e := by
  rcases e with ⟨q, v⟩
  cases q <;> simp [decodeQEntryW, encodeQEntryW]

/-- Soundness of `decodeQEntryW`. -/
theorem decodeQEntryW_sound {w : BWord} {e : Quant × Nat} (h : decodeQEntryW w = some e) :
    w = encodeQEntryW e := by
  dsimp only [decodeQEntryW] at h
  cases hu : unpairWord w with
  | none => rw [hu] at h; cases h
  | some p =>
      rw [hu] at h
      rcases p with ⟨bW, vW⟩
      cases bW with
      | nil => cases h
      | cons b tl =>
          cases tl with
          | cons _ _ => cases h
          | nil =>
              dsimp only at h
              cases hd : decodeUnaryW vW with
              | none => rw [hd] at h; cases h
              | some v =>
                  rw [hd] at h
                  simp only [Option.map_some, Option.some.injEq] at h
                  subst h
                  rw [unpairWord_sound hu, decodeUnaryW_eq_some_iff.mp hd]
                  cases b <;> rfl

/-- Binary word encoding of a QBF `Prefix`. -/
def encodePrefixW (P : Prefix) : BWord :=
  encodePairList (P.map encodeQEntryW)

/-- Binary word decoder for a QBF `Prefix`. -/
def decodePrefixW (w : BWord) : Option Prefix :=
  (decodePairList w).bind (List.mapM decodeQEntryW)

/-- Binary word encoding of a QBF clause matrix. -/
def encodeMatrixW (M : List QClause) : BWord :=
  encodePairList (M.map encodeQClauseW)

/-- Binary word decoder for a QBF clause matrix. -/
def decodeMatrixW (w : BWord) : Option (List QClause) :=
  (decodePairList w).bind (List.mapM decodeQClauseW)

private theorem list_mapM_encode {α : Type} (enc : α → BWord) (dec : BWord → Option α)
    (hrt : ∀ a, dec (enc a) = some a) (xs : List α) :
    (xs.map enc).mapM dec = some xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.map_cons, List.mapM_cons, hrt, ih, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def]

private theorem list_mapM_sound {α : Type} (enc : α → BWord) (dec : BWord → Option α)
    (hs : ∀ {w a}, dec w = some a → w = enc a) {ws : List BWord} {xs : List α}
    (h : ws.mapM dec = some xs) : ws = xs.map enc := by
  induction ws generalizing xs with
  | nil =>
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h; rfl
  | cons w rest ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      rcases h with ⟨a, ha, restA, hrest, rfl⟩
      rw [hs ha, ih hrest, List.map_cons]

/-- Round-trip of `decodeQClauseW` on `encodeQClauseW`. -/
@[simp] theorem decodeQClauseW_encode (c : QClause) : decodeQClauseW (encodeQClauseW c) = some c := by
  simp [decodeQClauseW, encodeQClauseW, list_mapM_encode _ _ decodeQLitW_encode]

/-- Soundness of `decodeQClauseW`. -/
theorem decodeQClauseW_sound {w : BWord} {c : QClause} (h : decodeQClauseW w = some c) :
    w = encodeQClauseW c := by
  dsimp only [decodeQClauseW] at h
  cases hd : decodePairList w with
  | none => rw [hd] at h; cases h
  | some ws =>
      rw [hd] at h
      rw [decodePairList_sound hd, list_mapM_sound _ _ decodeQLitW_sound h]
      rfl

/-- Round-trip of `decodePrefixW` on `encodePrefixW`. -/
@[simp] theorem decodePrefixW_encode (P : Prefix) : decodePrefixW (encodePrefixW P) = some P := by
  simp [decodePrefixW, encodePrefixW, list_mapM_encode _ _ decodeQEntryW_encode]

/-- Soundness of `decodePrefixW`. -/
theorem decodePrefixW_sound {w : BWord} {P : Prefix} (h : decodePrefixW w = some P) :
    w = encodePrefixW P := by
  dsimp only [decodePrefixW] at h
  cases hd : decodePairList w with
  | none => rw [hd] at h; cases h
  | some ws =>
      rw [hd] at h
      rw [decodePairList_sound hd, list_mapM_sound _ _ decodeQEntryW_sound h]
      rfl

/-- Round-trip of `decodeMatrixW` on `encodeMatrixW`. -/
@[simp] theorem decodeMatrixW_encode (M : List QClause) :
    decodeMatrixW (encodeMatrixW M) = some M := by
  simp [decodeMatrixW, encodeMatrixW, list_mapM_encode _ _ decodeQClauseW_encode]

/-- Soundness of `decodeMatrixW`. -/
theorem decodeMatrixW_sound {w : BWord} {M : List QClause} (h : decodeMatrixW w = some M) :
    w = encodeMatrixW M := by
  dsimp only [decodeMatrixW] at h
  cases hd : decodePairList w with
  | none => rw [hd] at h; cases h
  | some ws =>
      rw [hd] at h
      rw [decodePairList_sound hd, list_mapM_sound _ _ decodeQClauseW_sound h]
      rfl

/-- Canonical self-delimiting binary word encoding of a closed `PCNF`. -/
def encodePCNFW (Φ : PCNF) : BWord :=
  pairWord (encodePrefixW Φ.qprefix) (encodeMatrixW Φ.matrix)

/-- Canonical decoder for closed `PCNF` binary words. -/
def decodePCNFW (x : BWord) : Option PCNF :=
  match unpairWord x with
  | some (pW, mW) =>
      match decodePrefixW pW, decodeMatrixW mW with
      | some qp, some mat =>
          if hnd : (prefixVars qp).Nodup then
            if hwf : ∀ c ∈ mat, ∀ l ∈ c, l.var ∈ prefixVars qp then
              some ⟨qp, mat, hnd, hwf⟩
            else none
          else none
      | _, _ => none
  | none => none

/-- Round-trip of `decodePCNFW` on `encodePCNFW`. -/
@[simp] theorem decodePCNFW_encode (Φ : PCNF) : decodePCNFW (encodePCNFW Φ) = some Φ := by
  rcases Φ with ⟨qp, mat, hnd, hwf⟩
  dsimp only [decodePCNFW, encodePCNFW]
  rw [unpairWord_pairWord]
  dsimp only
  rw [decodePrefixW_encode, decodeMatrixW_encode]
  dsimp only
  split
  · rfl
  · exact False.elim (‹¬(prefixVars qp).Nodup› hnd)

/-- Soundness of `decodePCNFW`: every decoded word equals `encodePCNFW Φ`. -/
theorem decodePCNFW_sound {x : BWord} {Φ : PCNF} (h : decodePCNFW x = some Φ) :
    x = encodePCNFW Φ := by
  dsimp only [decodePCNFW] at h
  cases hu : unpairWord x with
  | none => rw [hu] at h; cases h
  | some p =>
      rw [hu] at h
      rcases p with ⟨pW, mW⟩
      dsimp only at h
      cases hp : decodePrefixW pW with
      | none => rw [hp] at h; cases h
      | some qp =>
          cases hm : decodeMatrixW mW with
          | none => rw [hp, hm] at h; cases h
          | some mat =>
              rw [hp, hm] at h
              dsimp only at h
              split at h
              · split at h
                · simp only [Option.some.injEq] at h
                  subst h
                  rw [unpairWord_sound hu, decodePrefixW_sound hp, decodeMatrixW_sound hm]
                  rfl
                · cases h
              · cases h

/-- Injectivity of `encodePCNFW`. -/
theorem encodePCNFW_inj {Φ₁ Φ₂ : PCNF} (h : encodePCNFW Φ₁ = encodePCNFW Φ₂) : Φ₁ = Φ₂ := by
  have h1 := decodePCNFW_encode Φ₁
  rw [h, decodePCNFW_encode] at h1
  exact (Option.some.inj h1).symm

/-- Canonical binary decision language `falsePCNFWord` of closed false QBFs in `PCNF`. -/
def falsePCNFWord (x : BWord) : Bool :=
  match decodePCNFW x with
  | some Φ => !evalPCNF Φ
  | none => false

/-- `falsePCNFWord (encodePCNFW Φ) = !evalPCNF Φ`. -/
@[simp] theorem falsePCNFWord_encode (Φ : PCNF) : falsePCNFWord (encodePCNFW Φ) = !evalPCNF Φ := by
  simp [falsePCNFWord]

/-- Binary word encoding of an `LDPol`. -/
def encodeLDPolW : LDPol → BWord
  | .pos => [false]
  | .neg => [true]
  | .star => [true, true]

/-- Binary word decoder for `LDPol`. -/
def decodeLDPolW : BWord → Option LDPol
  | [false] => some .pos
  | [true] => some .neg
  | [true, true] => some .star
  | _ => none

/-- Round-trip of `decodeLDPolW`. -/
@[simp] theorem decodeLDPolW_encode (p : LDPol) : decodeLDPolW (encodeLDPolW p) = some p := by
  cases p <;> rfl

/-- Soundness of `decodeLDPolW`. -/
theorem decodeLDPolW_sound {w : BWord} {p : LDPol} (h : decodeLDPolW w = some p) :
    w = encodeLDPolW p := by
  match w with
  | [false] => simp [decodeLDPolW] at h; subst h; rfl
  | [true] => simp [decodeLDPolW] at h; subst h; rfl
  | [true, true] => simp [decodeLDPolW] at h; subst h; rfl
  | [] | [true, false] | [false, _] | _ :: _ :: _ :: _ => simp [decodeLDPolW] at h

/-- Binary word encoding of an `LDLit`. -/
def encodeLDLitW (l : LDLit) : BWord :=
  pairWord (encodeLDPolW l.pol) (unary l.var)

/-- Binary word decoder for `LDLit`. -/
def decodeLDLitW (w : BWord) : Option LDLit :=
  match unpairWord w with
  | some (pW, vW) =>
      match decodeLDPolW pW, decodeUnaryW vW with
      | some pol, some v => some ⟨v, pol⟩
      | _, _ => none
  | none => none

/-- Round-trip of `decodeLDLitW`. -/
@[simp] theorem decodeLDLitW_encode (l : LDLit) : decodeLDLitW (encodeLDLitW l) = some l := by
  simp [decodeLDLitW, encodeLDLitW]

/-- Soundness of `decodeLDLitW`. -/
theorem decodeLDLitW_sound {w : BWord} {l : LDLit} (h : decodeLDLitW w = some l) :
    w = encodeLDLitW l := by
  dsimp only [decodeLDLitW] at h
  cases hu : unpairWord w with
  | none => rw [hu] at h; cases h
  | some p =>
      rw [hu] at h; rcases p with ⟨pW, vW⟩; dsimp only at h
      cases hp : decodeLDPolW pW with
      | none => rw [hp] at h; cases h
      | some pol =>
          cases hv : decodeUnaryW vW with
          | none => rw [hp, hv] at h; cases h
          | some v =>
              rw [hp, hv] at h; simp only [Option.some.injEq] at h; subst h
              rw [unpairWord_sound hu, decodeLDPolW_sound hp, decodeUnaryW_eq_some_iff.mp hv]
              rfl

/-- Binary word encoding of an `LDClause`. -/
def encodeLDClauseW (c : LDClause) : BWord :=
  encodePairList (c.map encodeLDLitW)

/-- Binary word decoder for `LDClause`. -/
def decodeLDClauseW (w : BWord) : Option LDClause :=
  (decodePairList w).bind (List.mapM decodeLDLitW)

/-- Round-trip of `decodeLDClauseW`. -/
@[simp] theorem decodeLDClauseW_encode (c : LDClause) :
    decodeLDClauseW (encodeLDClauseW c) = some c := by
  simp [decodeLDClauseW, encodeLDClauseW, list_mapM_encode _ _ decodeLDLitW_encode]

/-- Soundness of `decodeLDClauseW`. -/
theorem decodeLDClauseW_sound {w : BWord} {c : LDClause} (h : decodeLDClauseW w = some c) :
    w = encodeLDClauseW c := by
  dsimp only [decodeLDClauseW] at h
  cases hd : decodePairList w with
  | none => rw [hd] at h; cases h
  | some ws =>
      rw [hd] at h
      rw [decodePairList_sound hd, list_mapM_sound _ _ decodeLDLitW_sound h]
      rfl

/-- Binary word encoding of an `LDStep`. -/
def encodeLDStepW : LDStep → BWord
  | .axiomClause c => pairWord [false] (encodeQClauseW c)
  | .univRed u idx c =>
      pairWord [true, false] (pairWord (unary u) (pairWord (unary idx) (encodeLDClauseW c)))
  | .ldResolve piv iL iR c =>
      pairWord [true, true] (pairWord (unary piv)
        (pairWord (unary iL) (pairWord (unary iR) (encodeLDClauseW c))))

/-- Binary word encoding of a list of `LDStep`s. -/
def encodeLQUPlusStepsW (ss : List LDStep) : BWord :=
  encodePairList (ss.map encodeLDStepW)

/-! ### Prefix Lookup, `PCNF` Well-Formedness, & `LQU+-Res` Clause Operations in `CorePolyTimeFn` -/

/-- Single-pass prefix lookup returning `pairWord [found] (pairWord qTag lvlW)` for `varW` in `pW`. -/
def lookupPrefixW (pW varW : BWord) : BWord :=
  pairListFoldlW (fun entry st vW =>
    let found := fstWord st
    let rest := sndWord st
    let lvl := sndWord rest
    if found == [true] then st
    else if sndWord entry == vW then pairWord [true] (pairWord (fstWord entry) lvl)
    else pairWord [false] (pairWord [] (true :: lvl)))
    pW (pairWord [false] (pairWord [] [false])) varW

/-- Specification of `lookupPrefixW` on any `encodePrefixW P` and `unary v`. -/
theorem lookupPrefixW_encode (P : Prefix) (v : Nat) :
    lookupPrefixW (encodePrefixW P) (unary v) =
      match quantOf P v with
      | none => pairWord [false] (pairWord [] (unary (levelOf P v)))
      | some q => pairWord [true] (pairWord [q == .univ] (unary (levelOf P v))) := by
  dsimp only [lookupPrefixW, encodePrefixW]
  rw [pairListFoldlW_encode]
  suffices hgen : ∀ (R : Prefix) (k : Nat),
      (R.map encodeQEntryW).foldl (fun st entry =>
        let found := fstWord st
        let rest := sndWord st
        let lvl := sndWord rest
        if found == [true] then st
        else if sndWord entry == unary v then pairWord [true] (pairWord (fstWord entry) lvl)
        else pairWord [false] (pairWord [] (true :: lvl)))
        (pairWord [false] (pairWord [] (unary k))) =
      match quantOf R v with
      | none => pairWord [false] (pairWord [] (unary (k + levelOf R v)))
      | some q => pairWord [true] (pairWord [q == .univ] (unary (k + levelOf R v))) by
    simpa [unary] using hgen P 0
  have hstay : ∀ (R : Prefix) (qTag lvl : BWord),
      (R.map encodeQEntryW).foldl (fun st entry =>
        let found := fstWord st
        let rest := sndWord st
        let l := sndWord rest
        if found == [true] then st
        else if sndWord entry == unary v then pairWord [true] (pairWord (fstWord entry) l)
        else pairWord [false] (pairWord [] (true :: l)))
        (pairWord [true] (pairWord qTag lvl)) = pairWord [true] (pairWord qTag lvl) := by
    intro R
    induction R with
    | nil => intro _ _; rfl
    | cons e rest ih => intro qTag lvl; simp only [List.map_cons, List.foldl_cons,
        fstWord_pairWord, beq_self_eq_true, ↓reduceIte]; exact ih qTag lvl
  intro R
  induction R with
  | nil => intro k; simp [quantOf, levelOf]
  | cons hd rest ih =>
      intro k
      rcases hd with ⟨q, w⟩
      simp only [List.map_cons, List.foldl_cons, encodeQEntryW, fstWord_pairWord, sndWord_pairWord,
        quantOf, levelOf]
      have hbf : (([false] : BWord) == [true]) = false := rfl
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      by_cases hvw : v = w
      · subst hvw
        simp only [beq_self_eq_true, ↓reduceIte, Nat.add_zero]
        exact hstay rest [q == .univ] (unary k)
      · have hne : (unary w == unary v) = false :=
          beq_false_of_ne (fun h => hvw (by
            have hlen := congrArg List.length h
            simp only [unary_length] at hlen; omega))
        simp only [hne, Bool.false_eq_true, hvw, ↓reduceIte]
        have hstep : true :: unary k = unary (k + 1) := by
          simp [unary, List.replicate_succ]
        rw [hstep, ih (k + 1)]
        have hadd : k + 1 + levelOf rest v = k + (1 + levelOf rest v) := by omega
        rw [hadd]

/-- `lookupPrefixW` preserves `CorePolyTimeFn`. -/
theorem core_lookupPrefixW {pFn vFn : BWord → BWord}
    (hp : CorePolyTimeFn pFn) (hv : CorePolyTimeFn vFn) :
    CorePolyTimeFn (fun u => lookupPrefixW (pFn u) (vFn u)) := by
  let p_entry := core_fst
  let p_st := core_fst_of core_snd
  let p_v := core_snd_of (core_snd_of core_snd)
  let p_found := core_fst_of p_st
  let p_lvl := core_snd_of (core_snd_of p_st)
  have hstep : CorePolyTimeFn (fun q =>
      let found := fstWord (fstWord (sndWord q))
      let lvl := sndWord (sndWord (fstWord (sndWord q)))
      if found == [true] then fstWord (sndWord q)
      else if sndWord (fstWord q) == sndWord (sndWord (sndWord q)) then
        pairWord [true] (pairWord (fstWord (fstWord q)) lvl)
      else pairWord [false] (pairWord [] (true :: lvl))) :=
    core_iteBool (core_eq p_found (core_const [true])) p_st
      (core_iteBool (core_eq (core_snd_of p_entry) p_v)
        (core_pair (core_const [true]) (core_pair (core_fst_of p_entry) p_lvl))
        (core_pair (core_const [false]) (core_pair (core_const []) (core_consBit_of p_lvl true))))
  have hfold := core_pairListFoldlW_linear
    (xsFn := fstWord) (initFn := fun _ => pairWord [false] (pairWord [] [false]))
    (itemStep := fun entry st ctx =>
      let found := fstWord st; let lvl := sndWord (sndWord st)
      if found == [true] then st
      else if sndWord entry == sndWord ctx then pairWord [true] (pairWord (fstWord entry) lvl)
      else pairWord [false] (pairWord [] (true :: lvl)))
    core_fst (core_const _) hstep 2 10 0
    (fun u item st _ => by
      have h1 := fstWord_length_le item
      have h2 := sndWord_length_le (sndWord st)
      have h3 := sndWord_length_le st
      dsimp only
      split
      · simp only [Nat.pow_zero, Nat.mul_one]; omega
      · split
        · simp only [pairWord_length, List.length_singleton, Nat.pow_zero, Nat.mul_one]; omega
        · simp only [pairWord_length, List.length_nil, List.length_cons,
            Nat.pow_zero, Nat.mul_one]; omega)
  exact (core_comp hfold (core_pair hp hv)).of_eq fun u => by
    dsimp only [lookupPrefixW]
    rw [fstWord_pairWord]
    exact pairListFoldlW_congr fun item st => by rw [sndWord_pairWord]

/-- Boolean helpers derived from `lookupPrefixW`. -/
def isVarInPrefixW (pW vW : BWord) : Bool := fstWord (lookupPrefixW pW vW) == [true]
/-- Check whether `vW` is universally quantified in `pW`. -/
def isUnivVarW (pW vW : BWord) : Bool :=
  let r := lookupPrefixW pW vW
  fstWord r == [true] && fstWord (sndWord r) == [true]
/-- Check whether `vW` is existentially quantified in `pW`. -/
def isExistVarW (pW vW : BWord) : Bool :=
  let r := lookupPrefixW pW vW
  fstWord r == [true] && fstWord (sndWord r) == [false]
/-- Unary quantifier level of `vW` in `pW`. -/
def levelOfW (pW vW : BWord) : BWord := sndWord (sndWord (lookupPrefixW pW vW))

/-- Exact agreement of `isVarInPrefixW` with `v ∈ prefixVars P`. -/
theorem isVarInPrefixW_encode (P : Prefix) (v : Nat) :
    isVarInPrefixW (encodePrefixW P) (unary v) = decide (v ∈ prefixVars P) := by
  dsimp only [isVarInPrefixW]
  rw [lookupPrefixW_encode]
  cases hq : quantOf P v with
  | none =>
      have hnin : v ∉ prefixVars P := fun hm => by
        have h := quantOf_isSome_iff_mem_vars.mpr hm; rw [hq] at h; cases h
      simp [hnin]
  | some q =>
      have hmem : v ∈ prefixVars P := quantOf_isSome_iff_mem_vars.mp (by rw [hq]; rfl)
      simp [hmem]

/-- Exact agreement of `isUnivVarW` with `isUnivVar P v`. -/
theorem isUnivVarW_encode (P : Prefix) (v : Nat) :
    isUnivVarW (encodePrefixW P) (unary v) = isUnivVar P v := by
  dsimp only [isUnivVarW, isUnivVar]
  rw [lookupPrefixW_encode]
  cases quantOf P v with
  | none => rfl
  | some q => cases q <;> rfl

/-- Exact agreement of `isExistVarW` with `isExistVar P v`. -/
theorem isExistVarW_encode (P : Prefix) (v : Nat) :
    isExistVarW (encodePrefixW P) (unary v) = isExistVar P v := by
  dsimp only [isExistVarW, isExistVar]
  rw [lookupPrefixW_encode]
  cases quantOf P v with
  | none => rfl
  | some q => cases q <;> rfl

/-- Exact agreement of `levelOfW` with `unary (levelOf P v)`. -/
theorem levelOfW_encode (P : Prefix) (v : Nat) :
    levelOfW (encodePrefixW P) (unary v) = unary (levelOf P v) := by
  dsimp only [levelOfW]
  rw [lookupPrefixW_encode]
  cases quantOf P v <;> simp

/-- `isVarInPrefixW` preserves `CorePolyTimeFn`. -/
theorem core_isVarInPrefixW {pFn vFn : BWord → BWord}
    (hp : CorePolyTimeFn pFn) (hv : CorePolyTimeFn vFn) :
    CorePolyTimeFn (fun u => [isVarInPrefixW (pFn u) (vFn u)]) :=
  core_eq (core_fst_of (core_lookupPrefixW hp hv)) (core_const [true])

/-- `isUnivVarW` preserves `CorePolyTimeFn`. -/
theorem core_isUnivVarW {pFn vFn : BWord → BWord}
    (hp : CorePolyTimeFn pFn) (hv : CorePolyTimeFn vFn) :
    CorePolyTimeFn (fun u => [isUnivVarW (pFn u) (vFn u)]) :=
  core_andW (core_eq (core_fst_of (core_lookupPrefixW hp hv)) (core_const [true]))
    (core_eq (core_fst_of (core_snd_of (core_lookupPrefixW hp hv))) (core_const [true]))

/-- `isExistVarW` preserves `CorePolyTimeFn`. -/
theorem core_isExistVarW {pFn vFn : BWord → BWord}
    (hp : CorePolyTimeFn pFn) (hv : CorePolyTimeFn vFn) :
    CorePolyTimeFn (fun u => [isExistVarW (pFn u) (vFn u)]) :=
  core_andW (core_eq (core_fst_of (core_lookupPrefixW hp hv)) (core_const [true]))
    (core_eq (core_fst_of (core_snd_of (core_lookupPrefixW hp hv))) (core_const [false]))

/-- `levelOfW` preserves `CorePolyTimeFn`. -/
theorem core_levelOfW {pFn vFn : BWord → BWord}
    (hp : CorePolyTimeFn pFn) (hv : CorePolyTimeFn vFn) :
    CorePolyTimeFn (fun u => levelOfW (pFn u) (vFn u)) :=
  core_snd_of (core_snd_of (core_lookupPrefixW hp hv))

/-- Check that a word encodes a valid 1-bit + unary pair (`QLit` or `Quant × Nat`). -/
def isBoolUnaryPairW (w : BWord) : Bool :=
  (unpairWord w).isSome && (fstWord w == [false] || fstWord w == [true]) &&
    isUnaryWordBool (sndWord w)

/-- `isBoolUnaryPairW` preserves `CorePolyTimeFn`. -/
theorem core_isBoolUnaryPairW {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => [isBoolUnaryPairW (f u)]) :=
  core_andW
    (core_andW (core_unpair_isSome_of hf)
      (core_orW (core_eq (core_fst_of hf) (core_const [false]))
        (core_eq (core_fst_of hf) (core_const [true]))))
    (core_comp core_isUnaryWordBool (core_snd_of hf))

private theorem isBoolUnaryPairW_iff_qlit (w : BWord) :
    isBoolUnaryPairW w = true ↔ (decodeQLitW w).isSome := by
  dsimp only [isBoolUnaryPairW, decodeQLitW]
  cases hu : unpairWord w with
  | none => simp
  | some p =>
      rcases p with ⟨sW, vW⟩
      have hfst : fstWord w = sW := by simp [fstWord, hu]
      have hsnd : sndWord w = vW := by simp [sndWord, hu]
      rw [hfst, hsnd]
      simp only [Option.isSome_some, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true,
        beq_iff_eq, isUnaryWordBool_eq_decodeUnaryW_isSome]
      constructor
      · rintro ⟨hs | hs, hv⟩
        · subst hs; cases hd : decodeUnaryW vW with
          | none => rw [hd] at hv; cases hv
          | some _ => simp [hd]
        · subst hs; cases hd : decodeUnaryW vW with
          | none => rw [hd] at hv; cases hv
          | some _ => simp [hd]
      · intro h
        cases sW with
        | nil => cases h
        | cons s tl =>
            cases tl with
            | cons _ _ => cases h
            | nil =>
                dsimp only at h
                cases hd : decodeUnaryW vW with
                | none => rw [hd] at h; cases h
                | some _ => exact ⟨by cases s <;> simp, by simp⟩

private theorem isBoolUnaryPairW_iff_qentry (w : BWord) :
    isBoolUnaryPairW w = true ↔ (decodeQEntryW w).isSome := by
  dsimp only [isBoolUnaryPairW, decodeQEntryW]
  cases hu : unpairWord w with
  | none => simp
  | some p =>
      rcases p with ⟨bW, vW⟩
      have hfst : fstWord w = bW := by simp [fstWord, hu]
      have hsnd : sndWord w = vW := by simp [sndWord, hu]
      rw [hfst, hsnd]
      simp only [Option.isSome_some, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true,
        beq_iff_eq, isUnaryWordBool_eq_decodeUnaryW_isSome]
      constructor
      · rintro ⟨hb | hb, hv⟩
        · subst hb; cases hd : decodeUnaryW vW with
          | none => rw [hd] at hv; cases hv
          | some _ => simp [hd]
        · subst hb; cases hd : decodeUnaryW vW with
          | none => rw [hd] at hv; cases hv
          | some _ => simp [hd]
      · intro h
        cases bW with
        | nil => cases h
        | cons b tl =>
            cases tl with
            | cons _ _ => cases h
            | nil =>
                dsimp only at h
                cases hd : decodeUnaryW vW with
                | none => rw [hd] at h; cases h
                | some _ => exact ⟨by cases b <;> simp, by simp⟩

/-- Check whether a prefix word has duplicate variable indices. -/
def prefixNodupW (pW : BWord) : Bool :=
  fstWord (pairListFoldlW (fun entry st _ =>
    let ok := fstWord st
    let seen := sndWord st
    let vW := sndWord entry
    if ok == [true] && !pairListMemW vW seen then
      pairWord [true] (pairWord vW seen)
    else pairWord [false] seen)
    pW (pairWord [true] []) []) == [true]

private theorem prefixNodupW_encode (P : Prefix) :
    prefixNodupW (encodePrefixW P) = decide (prefixVars P).Nodup := by
  dsimp only [prefixNodupW, encodePrefixW]
  rw [pairListFoldlW_encode]
  suffices hgen : ∀ (R : Prefix) (seen : List Nat) (ok : Bool),
      (fstWord ((R.map encodeQEntryW).foldl (fun st entry =>
        let okW := fstWord st; let sW := sndWord st; let vW := sndWord entry
        if okW == [true] && !pairListMemW vW sW then pairWord [true] (pairWord vW sW)
        else pairWord [false] sW)
        (pairWord [ok] (encodePairList (seen.map unary)))) == [true]) =
      (ok && decide (prefixVars R).Nodup && decide (∀ v ∈ prefixVars R, v ∉ seen)) by
    have h0 := hgen P [] true
    simp only [List.map_nil, encodePairList, Bool.true_and, List.not_mem_nil,
      not_false_eq_true, implies_true, decide_true, Bool.and_true] at h0
    exact h0
  intro R
  induction R with
  | nil => intro seen ok; cases ok <;> simp [prefixVars]
  | cons hd rest ih =>
      intro seen ok
      rcases hd with ⟨q, v⟩
      simp only [List.map_cons, List.foldl_cons, encodeQEntryW, fstWord_pairWord, sndWord_pairWord]
      have hmem : pairListMemW (unary v) (encodePairList (seen.map unary)) = decide (v ∈ seen) := by
        rw [pairListMemW_encode]
        by_cases hv : v ∈ seen
        · simp [hv, List.mem_map_of_mem hv]
        · have hnin : unary v ∉ seen.map unary := by
            intro hm; obtain ⟨u, hu, heq⟩ := List.mem_map.mp hm
            have hlen := congrArg List.length heq
            simp only [unary_length] at hlen
            have huv : u = v := by omega
            subst huv; exact hv hu
          simp [hv, hnin]
      rw [hmem]
      cases ok with
      | false =>
          have hbf : (([false] : BWord) == [true]) = false := rfl
          simp only [hbf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [ih seen false]; simp
      | true =>
          simp only [beq_self_eq_true, Bool.true_and]
          by_cases hv : v ∈ seen
          · simp only [hv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [ih seen false]
            have hfa : ¬(∀ w ∈ v :: List.map Prod.snd rest, w ∉ seen) := fun h =>
              h v List.mem_cons_self hv
            dsimp only [prefixVars, List.map_cons]
            rw [Bool.false_and, Bool.false_and, decide_eq_false hfa, Bool.and_false]
          · simp only [hv, decide_false, Bool.not_false, ↓reduceIte]
            have hcons : pairWord (unary v) (encodePairList (seen.map unary)) =
                encodePairList ((v :: seen).map unary) := rfl
            rw [hcons, ih (v :: seen) true]
            simp only [Bool.true_and, prefixVars, List.nodup_cons]
            by_cases hnd : (List.map Prod.snd rest).Nodup
            · by_cases hvr : v ∈ List.map Prod.snd rest
              · have hbad : ¬(∀ w ∈ List.map Prod.snd rest, w ∉ v :: seen) := fun h =>
                  h v hvr List.mem_cons_self
                rw [decide_eq_true hnd, decide_eq_false hbad,
                  decide_eq_false (fun h : v ∉ List.map Prod.snd rest ∧ _ => h.1 hvr)]
                rfl
              · by_cases hall : ∀ w ∈ List.map Prod.snd rest, w ∉ seen
                · have hall' : ∀ w ∈ List.map Prod.snd rest, w ∉ v :: seen := fun w hw hm => by
                    rcases List.mem_cons.mp hm with rfl | hs
                    · exact hvr hw
                    · exact hall w hw hs
                  have hall2 : ∀ w ∈ v :: List.map Prod.snd rest, w ∉ seen := fun w hw =>
                    (List.mem_cons.mp hw).elim (fun he => he ▸ hv) (hall w)
                  rw [decide_eq_true hnd, decide_eq_true hall',
                    decide_eq_true ⟨hvr, hnd⟩, decide_eq_true hall2]
                · have hbad1 : ¬(∀ w ∈ List.map Prod.snd rest, w ∉ v :: seen) := fun h =>
                    hall fun w hw hs => h w hw (List.mem_cons_of_mem _ hs)
                  have hbad2 : ¬(∀ w ∈ v :: List.map Prod.snd rest, w ∉ seen) := fun h =>
                    hall fun w hw => h w (List.mem_cons_of_mem _ hw)
                  rw [decide_eq_true hnd, decide_eq_false hbad1,
                    decide_eq_true ⟨hvr, hnd⟩, decide_eq_false hbad2]
            · rw [decide_eq_false hnd,
                decide_eq_false (fun h : v ∉ List.map Prod.snd rest ∧ _ => hnd h.2)]
              rfl

/-- `prefixNodupW` preserves `CorePolyTimeFn`. -/
theorem core_prefixNodupW {pFn : BWord → BWord} (hp : CorePolyTimeFn pFn) :
    CorePolyTimeFn (fun u => [prefixNodupW (pFn u)]) := by
  let p_entry := core_fst
  let p_st := core_fst_of core_snd
  let p_ok := core_fst_of p_st
  let p_seen := core_snd_of p_st
  let p_v := core_snd_of p_entry
  have hcond := core_andW (core_eq p_ok (core_const [true]))
    (core_notW (core_pairListMemW p_v p_seen))
  have hstep : CorePolyTimeFn (fun q =>
      if fstWord (fstWord (sndWord q)) == [true] &&
          !pairListMemW (sndWord (fstWord q)) (sndWord (fstWord (sndWord q)))
      then pairWord [true] (pairWord (sndWord (fstWord q)) (sndWord (fstWord (sndWord q))))
      else pairWord [false] (sndWord (fstWord (sndWord q)))) :=
    core_iteBool hcond
      (core_pair (core_const [true]) (core_pair p_v p_seen))
      (core_pair (core_const [false]) p_seen)
  have hfold := core_pairListFoldlW_linear
    (itemStep := fun entry st _ =>
      let ok := fstWord st; let seen := sndWord st; let vW := sndWord entry
      if ok == [true] && !pairListMemW vW seen then pairWord [true] (pairWord vW seen)
      else pairWord [false] seen)
    hp (core_const (pairWord [true] [])) hstep 2 6 0
    (fun _ item st _ => by
      have h1 := sndWord_length_le item
      have h2 := sndWord_length_le st
      dsimp only
      split
      · simp only [pairWord_length, List.length_singleton, Nat.pow_zero, Nat.mul_one]; omega
      · simp only [pairWord_length, List.length_singleton, Nat.pow_zero, Nat.mul_one]; omega)
  exact core_eq (core_fst_of hfold) (core_const [true])

/-- Computable `CorePolyTimeFn` predicate validating a canonical `PCNF` binary word. -/
def checkPCNFW (x : BWord) : Bool :=
  (unpairWord x).isSome &&
  (decodePairList (fstWord x)).isSome &&
  (decodePairList (sndWord x)).isSome &&
  pairListAllW (fun eW _ => isBoolUnaryPairW eW) (fstWord x) [] &&
  prefixNodupW (fstWord x) &&
  pairListAllW (fun cW pW =>
    (decodePairList cW).isSome &&
    pairListAllW (fun lW pW' => isBoolUnaryPairW lW && isVarInPrefixW pW' (sndWord lW)) cW pW)
    (sndWord x) (fstWord x)

/-- `checkPCNFW` is `CorePolyTimeFn`. -/
theorem core_checkPCNFW : CorePolyTimeFn (fun x => [checkPCNFW x]) := by
  have hisPL : ∀ {f : BWord → BWord}, CorePolyTimeFn f →
      CorePolyTimeFn (fun u => [(decodePairList (f u)).isSome]) := fun hf =>
    (core_isPairList_of hf).of_eq fun u => by simp
  have hcl : CorePolyTimeFn (fun q =>
      [(decodePairList (fstWord q)).isSome &&
        pairListAllW (fun lW pW' => isBoolUnaryPairW lW && isVarInPrefixW pW' (sndWord lW))
          (fstWord q) (sndWord q)]) := by
    have hall := core_pairListAllW
      (p := fun lW ctx => isBoolUnaryPairW lW && isVarInPrefixW (sndWord ctx) (sndWord lW))
      core_fst
      (core_andW (core_isBoolUnaryPairW core_fst)
        (core_isVarInPrefixW (core_snd_of core_snd) (core_snd_of core_fst)))
    have hall' : CorePolyTimeFn (fun q =>
        [pairListAllW (fun lW pW' => isBoolUnaryPairW lW && isVarInPrefixW pW' (sndWord lW))
          (fstWord q) (sndWord q)]) :=
      hall.of_eq fun _ => rfl
    exact core_andW (hisPL core_fst) hall'
  have hmat : CorePolyTimeFn (fun x =>
      [pairListAllW (fun cW pW =>
        (decodePairList cW).isSome &&
        pairListAllW (fun lW pW' => isBoolUnaryPairW lW && isVarInPrefixW pW' (sndWord lW)) cW pW)
        (sndWord x) (fstWord x)]) := by
    have hmat0 := core_pairListAllW
      (p := fun cW ctx =>
        (decodePairList cW).isSome &&
        pairListAllW (fun lW pW' => isBoolUnaryPairW lW && isVarInPrefixW pW' (sndWord lW))
          cW (fstWord ctx))
      core_snd
      ((core_comp hcl (core_pair core_fst (core_fst_of core_snd))).of_eq fun q => by
        rw [fstWord_pairWord, sndWord_pairWord])
    exact hmat0.of_eq fun _ => rfl
  have hp_all : CorePolyTimeFn (fun x =>
      [pairListAllW (fun eW _ => isBoolUnaryPairW eW) (fstWord x) []]) :=
    (core_pairListAllW (p := fun eW _ => isBoolUnaryPairW eW) core_fst
      (core_isBoolUnaryPairW core_fst)).of_eq fun _ => rfl
  exact core_andW
    (core_andW
      (core_andW
        (core_andW
          (core_andW (core_unpair_isSome_of core_id) (hisPL core_fst))
          (hisPL core_snd))
        hp_all)
      (core_prefixNodupW core_fst))
    hmat

private theorem list_mapM_isSome_iff {α : Type} (f : BWord → Option α) (ws : List BWord) :
    (ws.mapM f).isSome = true ↔ ∀ w ∈ ws, (f w).isSome = true := by
  induction ws with
  | nil => simp [Option.pure_def]
  | cons w rest ih =>
      simp only [List.mapM_cons, List.mem_cons, forall_eq_or_imp, Option.bind_eq_bind]
      cases hf : f w with
      | none => simp
      | some a =>
          simp only [Option.bind_some, Option.isSome_some, true_and]
          cases hm : rest.mapM f with
          | none =>
              simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff]
              intro hall
              have h1 := ih.mpr hall
              rw [hm] at h1; cases h1
          | some rs =>
              simp only [Option.bind_some, Option.pure_def, Option.isSome_some, true_iff]
              exact ih.mp (by rw [hm]; rfl)

/-- Exact equivalence: `checkPCNFW x = true ↔ (decodePCNFW x).isSome`. -/
theorem checkPCNFW_iff (x : BWord) : checkPCNFW x = true ↔ (decodePCNFW x).isSome = true := by
  dsimp only [checkPCNFW, decodePCNFW]
  cases hu : unpairWord x with
  | none => simp
  | some p =>
      rcases p with ⟨pW, mW⟩
      have hfst : fstWord x = pW := by simp [fstWord, hu]
      have hsnd : sndWord x = mW := by simp [sndWord, hu]
      rw [hfst, hsnd]
      simp only [Option.isSome_some, Bool.true_and, Bool.and_eq_true]
      cases hdp : decodePairList pW with
      | none =>
          simp [hdp, decodePrefixW]
      | some peWs =>
          cases hdm : decodePairList mW with
          | none =>
              simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true,
                and_false, false_and, decodeMatrixW, hdm, Option.bind_none, false_iff]
              cases decodePrefixW pW <;> simp
          | some clWs =>
              have hpW_eq := decodePairList_sound hdp
              have hmW_eq := decodePairList_sound hdm
              rw [hpW_eq, hmW_eq, pairListAllW_encode, pairListAllW_encode]
              simp only [Option.isSome_some, true_and, List.all_eq_true, decodePrefixW,
                decodeMatrixW, decodePairList_encode, Option.bind_some]
              constructor
              · rintro ⟨⟨hp_ok, hnd⟩, hmat_ok⟩
                have hp_some : (peWs.mapM decodeQEntryW).isSome = true :=
                  (list_mapM_isSome_iff _ _).mpr fun e he =>
                    (isBoolUnaryPairW_iff_qentry e).mp (hp_ok e he)
                cases hqp : peWs.mapM decodeQEntryW with
                | none => rw [hqp] at hp_some; cases hp_some
                | some qp =>
                    have hpe_eq : peWs = qp.map encodeQEntryW :=
                      list_mapM_sound _ _ decodeQEntryW_sound hqp
                    have hp_enc : encodePairList peWs = encodePrefixW qp := by rw [hpe_eq]; rfl
                    rw [hp_enc, prefixNodupW_encode, decide_eq_true_eq] at hnd
                    have hm_some : (clWs.mapM decodeQClauseW).isSome = true := by
                      refine (list_mapM_isSome_iff _ _).mpr fun cW hcW => ?_
                      have hc_ok := hmat_ok cW hcW
                      simp only [Bool.and_eq_true] at hc_ok
                      dsimp only [decodeQClauseW]
                      cases hdc : decodePairList cW with
                      | none => rw [hdc] at hc_ok; cases hc_ok.1
                      | some lWs =>
                          have hcW_eq := decodePairList_sound hdc
                          rw [hcW_eq, pairListAllW_encode, List.all_eq_true] at hc_ok
                          simp only [Option.bind_some]
                          exact (list_mapM_isSome_iff _ _).mpr fun lW hlW =>
                            (isBoolUnaryPairW_iff_qlit lW).mp
                              ((Bool.and_eq_true _ _).mp (hc_ok.2 lW hlW)).1
                    cases hmat : clWs.mapM decodeQClauseW with
                    | none => rw [hmat] at hm_some; cases hm_some
                    | some mat =>
                        have hwf : ∀ c ∈ mat, ∀ l ∈ c, l.var ∈ prefixVars qp := by
                          intro c hc l hl
                          have hcl_eq := list_mapM_sound _ _ decodeQClauseW_sound hmat
                          have hc_in : encodeQClauseW c ∈ clWs := by
                            rw [hcl_eq]; exact List.mem_map_of_mem hc
                          have hc_ok := hmat_ok _ hc_in
                          simp only [Bool.and_eq_true, encodeQClauseW, pairListAllW_encode,
                            List.all_eq_true, hp_enc] at hc_ok
                          have hl_ok := hc_ok.2 (encodeQLitW l) (List.mem_map_of_mem hl)
                          dsimp only [encodeQLitW] at hl_ok
                          simp only [sndWord_pairWord, isVarInPrefixW_encode,
                            decide_eq_true_eq] at hl_ok
                          exact hl_ok.2
                        dsimp only
                        split
                        · rfl
                        · exact False.elim (‹¬(prefixVars qp).Nodup› hnd)
              · intro hsome
                cases hqp : peWs.mapM decodeQEntryW with
                | none => rw [hqp] at hsome; cases hsome
                | some qp =>
                    cases hmat : clWs.mapM decodeQClauseW with
                    | none => rw [hqp, hmat] at hsome; cases hsome
                    | some mat =>
                        rw [hqp, hmat] at hsome
                        dsimp only at hsome
                        split at hsome
                        · rename_i hnd
                          split at hsome
                          · rename_i hwf
                            have hpe_eq := list_mapM_sound _ _ decodeQEntryW_sound hqp
                            have hcl_eq := list_mapM_sound _ _ decodeQClauseW_sound hmat
                            have hp_enc : encodePairList peWs = encodePrefixW qp := by
                              rw [hpe_eq]; rfl
                            refine ⟨⟨fun eW heW => ?_, ?_⟩, fun cW hcW => ?_⟩
                            · exact (isBoolUnaryPairW_iff_qentry eW).mpr
                                ((list_mapM_isSome_iff _ _).mp (by rw [hqp]; rfl) eW heW)
                            · rw [hp_enc, prefixNodupW_encode]; exact decide_eq_true hnd
                            · rw [hcl_eq] at hcW
                              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcW
                              simp only [Bool.and_eq_true, encodeQClauseW, decodePairList_encode,
                                Option.isSome_some, true_and, pairListAllW_encode, List.all_eq_true,
                                hp_enc]
                              intro lW hlW
                              obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hlW
                              have h1 : isBoolUnaryPairW (encodeQLitW l) = true :=
                                (isBoolUnaryPairW_iff_qlit _).mpr (by rw [decodeQLitW_encode]; rfl)
                              have h2 : isVarInPrefixW (encodePrefixW qp) (sndWord (encodeQLitW l)) = true := by
                                dsimp only [encodeQLitW]; rw [sndWord_pairWord, isVarInPrefixW_encode]
                                exact decide_eq_true (hwf c hc l hl)
                              simp [h1, h2]
                          · cases hsome
                        · cases hsome

/-- Computable non-tautology check on an encoded `QClause`. -/
def isNonTautW (cW : BWord) : Bool :=
  pairListAllW (fun lW clW =>
    let s := fstWord lW == [true]
    !pairListMemW (pairWord [!s] (sndWord lW)) clW) cW cW

/-- `isNonTautW` agrees with `isNonTaut` on `encodeQClauseW c`. -/
theorem isNonTautW_encode (c : QClause) : isNonTautW (encodeQClauseW c) = isNonTaut c := by
  dsimp only [isNonTautW, encodeQClauseW, isNonTaut, isTautology]
  rw [pairListAllW_encode]
  cases h : c.any (fun l => decide ({ var := l.var, sign := !l.sign } ∈ c)) with
  | true =>
      obtain ⟨l, hl, hmem⟩ := List.any_eq_true.mp h
      have hmem' : ({ var := l.var, sign := !l.sign } : QLit) ∈ c := of_decide_eq_true hmem
      have hfalse : (c.map encodeQLitW).all (fun lW =>
          !pairListMemW (pairWord [!(fstWord lW == [true])] (sndWord lW))
            (encodePairList (c.map encodeQLitW))) = false := by
        rw [List.all_eq_false]
        refine ⟨encodeQLitW l, List.mem_map_of_mem hl, ?_⟩
        rw [pairListMemW_encode]
        have heq : pairWord [!(fstWord (encodeQLitW l) == [true])] (sndWord (encodeQLitW l)) =
            encodeQLitW ⟨l.var, !l.sign⟩ := by
          dsimp only [encodeQLitW]; rw [fstWord_pairWord, sndWord_pairWord]; cases l.sign <;> rfl
        rw [heq]
        simp [List.mem_map_of_mem hmem']
      rw [hfalse]; rfl
  | false =>
      have hall := List.any_eq_false.mp h
      have htrue : (c.map encodeQLitW).all (fun lW =>
          !pairListMemW (pairWord [!(fstWord lW == [true])] (sndWord lW))
            (encodePairList (c.map encodeQLitW))) = true := by
        rw [List.all_eq_true]
        intro lW hlW
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hlW
        rw [pairListMemW_encode]
        have heq : pairWord [!(fstWord (encodeQLitW l) == [true])] (sndWord (encodeQLitW l)) =
            encodeQLitW ⟨l.var, !l.sign⟩ := by
          dsimp only [encodeQLitW]; rw [fstWord_pairWord, sndWord_pairWord]; cases l.sign <;> rfl
        rw [heq]
        have hnin : encodeQLitW ⟨l.var, !l.sign⟩ ∉ c.map encodeQLitW := by
          intro hm
          obtain ⟨l', hl', heql⟩ := List.mem_map.mp hm
          have hdec := congrArg decodeQLitW heql
          simp only [decodeQLitW_encode, Option.some.injEq] at hdec
          subst hdec
          have hno := hall l hl
          simp only [decide_eq_true_eq] at hno
          exact hno hl'
        simp [hnin]
      rw [htrue]; rfl

/-- `isNonTautW` preserves `CorePolyTimeFn`. -/
theorem core_isNonTautW {cFn : BWord → BWord} (hc : CorePolyTimeFn cFn) :
    CorePolyTimeFn (fun u => [isNonTautW (cFn u)]) := by
  have hp : CorePolyTimeFn (fun q =>
      [!pairListMemW (pairWord [!(fstWord (fstWord q) == [true])] (sndWord (fstWord q)))
        (sndWord q)]) :=
    core_notW (core_pairListMemW
      (core_pair (core_notW (core_eq (core_fst_of core_fst) (core_const [true])))
        (core_snd_of core_fst))
      core_snd)
  exact core_comp (core_pairListAllW core_id hp) hc

/-- Word-level `mergeLDPol` on encoded polarity tags. -/
def mergeLDPolW (p1 p2 : BWord) : BWord :=
  if p1 == [false] && p2 == [false] then [false]
  else if p1 == [true] && p2 == [true] then [true]
  else [true, true]

/-- `mergeLDPolW` agrees with `mergeLDPol`. -/
theorem mergeLDPolW_encode (p1 p2 : LDPol) :
    mergeLDPolW (encodeLDPolW p1) (encodeLDPolW p2) = encodeLDPolW (mergeLDPol p1 p2) := by
  cases p1 <;> cases p2 <;> rfl

/-- `mergeLDPolW` has length at most 2. -/
theorem mergeLDPolW_length_le (p1 p2 : BWord) : (mergeLDPolW p1 p2).length ≤ 2 := by
  dsimp only [mergeLDPolW]
  split
  · simp
  · split <;> simp

/-- `mergeLDPolW` preserves `CorePolyTimeFn`. -/
theorem core_mergeLDPolW {f1 f2 : BWord → BWord} (h1 : CorePolyTimeFn f1) (h2 : CorePolyTimeFn f2) :
    CorePolyTimeFn (fun u => mergeLDPolW (f1 u) (f2 u)) :=
  core_iteBool (core_andW (core_eq h1 (core_const [false])) (core_eq h2 (core_const [false])))
    (core_const [false])
    (core_iteBool (core_andW (core_eq h1 (core_const [true])) (core_eq h2 (core_const [true])))
      (core_const [true]) (core_const [true, true]))

/-- Word-level `mergeLitInto` on encoded `LDClause` and `LDLit`. -/
def mergeLitIntoW (accW lW : BWord) : BWord :=
  let res := pairListFoldlW (fun hW st litW =>
    let found := fstWord st
    let rev := sndWord st
    if found == [false] && sndWord hW == sndWord litW then
      pairWord [true] (pairWord (pairWord (mergeLDPolW (fstWord hW) (fstWord litW)) (sndWord hW)) rev)
    else pairWord found (pairWord hW rev))
    accW (pairWord [false] []) lW
  let outRev := if fstWord res == [true] then sndWord res else pairWord lW (sndWord res)
  pairListRevW outRev

/-- Linear bit-length bound for `mergeLitIntoW` on arbitrary words. -/
theorem mergeLitIntoW_length_le (accW lW : BWord) :
    (mergeLitIntoW accW lW).length ≤ accW.length + 2 * lW.length + 12 := by
  let stepF : BWord → BWord → BWord → BWord := fun hW st litW =>
    let found := fstWord st
    let rev := sndWord st
    if found == [false] && sndWord hW == sndWord litW then
      pairWord [true] (pairWord (pairWord (mergeLDPolW (fstWord hW) (fstWord litW)) (sndWord hW)) rev)
    else pairWord found (pairWord hW rev)
  have hpot : ∀ (bits rem st : BWord),
      (sndWord (sndWord (bits.foldl (fun a _ =>
        if (fstWord a).isEmpty then a
        else pairWord (sndWord (fstWord a)) (stepF (fstWord (fstWord a)) (sndWord a) lW))
        (pairWord rem st)))).length ≤
        (sndWord st).length + rem.length + (if fstWord st == [false] then 10 else 0) := by
    intro bits
    induction bits with
    | nil => intro rem st; simp only [List.foldl_nil, sndWord_pairWord]; omega
    | cons _ bs ih =>
        intro rem st
        simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord]
        cases rem with
        | nil => simpa using ih [] st
        | cons b bs' =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            have h1 := ih (sndWord (b :: bs')) (stepF (fstWord (b :: bs')) st lW)
            have hlt := fst_snd_length_lt (List.cons_ne_nil b bs')
            dsimp only [stepF] at h1 ⊢
            by_cases hcond : (fstWord st == [false] && sndWord (fstWord (b :: bs')) == sndWord lW) = true
            · simp only [hcond, ↓reduceIte] at h1 ⊢
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              rw [fstWord_pairWord, sndWord_pairWord, pairWord_length, pairWord_length] at h1
              have hmp := mergeLDPolW_length_le (fstWord (fstWord (b :: bs'))) (fstWord lW)
              have hsnd := sndWord_length_le (fstWord (b :: bs'))
              have hbf : (([true] : BWord) == [false]) = false := rfl
              rw [hbf] at h1
              simp only [Bool.false_eq_true, ↓reduceIte, hcond.1, beq_self_eq_true] at h1 ⊢
              omega
            · simp only [Bool.eq_false_of_ne_true hcond, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
              rw [fstWord_pairWord, sndWord_pairWord, pairWord_length] at h1
              omega
  have hmain := hpot accW accW (pairWord [false] [])
  simp only [fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, ↓reduceIte,
    List.length_nil, Nat.zero_add] at hmain
  have hres : (sndWord (pairListFoldlW stepF accW (pairWord [false] []) lW)).length ≤
      accW.length + 10 := hmain
  change (pairListRevW (if fstWord (pairListFoldlW stepF accW (pairWord [false] []) lW) == [true]
     then sndWord (pairListFoldlW stepF accW (pairWord [false] []) lW)
     else pairWord lW (sndWord (pairListFoldlW stepF accW (pairWord [false] []) lW)))).length ≤ _
  have hrev := pairListRevW_length_le
    (if fstWord (pairListFoldlW stepF accW (pairWord [false] []) lW) == [true]
     then sndWord (pairListFoldlW stepF accW (pairWord [false] []) lW)
     else pairWord lW (sndWord (pairListFoldlW stepF accW (pairWord [false] []) lW)))
  by_cases htr : (fstWord (pairListFoldlW stepF accW (pairWord [false] []) lW) == [true]) = true
  · simp only [htr, ↓reduceIte] at hrev ⊢; omega
  · simp only [Bool.eq_false_of_ne_true htr, Bool.false_eq_true, ↓reduceIte,
      pairWord_length] at hrev ⊢; omega

/-- `mergeLitIntoW` agrees with `mergeLitInto` on encoded clauses and literals. -/
theorem mergeLitIntoW_encode (acc : LDClause) (l : LDLit) :
    mergeLitIntoW (encodeLDClauseW acc) (encodeLDLitW l) = encodeLDClauseW (mergeLitInto acc l) := by
  dsimp only [mergeLitIntoW, encodeLDClauseW]
  rw [pairListFoldlW_encode]
  let stepF : BWord → BWord → BWord := fun st hW =>
    let found := fstWord st; let rev := sndWord st
    if found == [false] && sndWord hW == sndWord (encodeLDLitW l) then
      pairWord [true] (pairWord (pairWord (mergeLDPolW (fstWord hW) (fstWord (encodeLDLitW l)))
        (sndWord hW)) rev)
    else pairWord found (pairWord hW rev)
  have hstay : ∀ (ys : LDClause) (rev : List BWord),
      (ys.map encodeLDLitW).foldl stepF (pairWord [true] (encodePairList rev)) =
        pairWord [true] (encodePairList ((ys.map encodeLDLitW).reverse ++ rev)) := by
    intro ys
    induction ys with
    | nil => intro rev; simp
    | cons h t ih =>
        intro rev
        simp only [List.map_cons, List.foldl_cons, stepF, fstWord_pairWord, sndWord_pairWord]
        have hbf : (([true] : BWord) == [false]) = false := rfl
        simp only [hbf, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          List.reverse_cons, List.append_assoc, List.singleton_append]
        exact ih (encodeLDLitW h :: rev)
  suffices hgen : ∀ (ys : LDClause) (rev : List BWord),
      let r := (ys.map encodeLDLitW).foldl stepF (pairWord [false] (encodePairList rev))
      (if fstWord r == [true] then sndWord r else pairWord (encodeLDLitW l) (sndWord r)) =
        encodePairList (((mergeLitInto ys l).map encodeLDLitW).reverse ++ rev) by
    have h0 := hgen acc []
    dsimp only [encodePairList] at h0
    rw [h0, List.append_nil, pairListRevW_encode, List.reverse_reverse]
  intro ys
  induction ys with
  | nil =>
      intro rev
      simp only [List.map_nil, List.foldl_nil, fstWord_pairWord, sndWord_pairWord, mergeLitInto,
        List.map_cons, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
      rfl
  | cons h t ih =>
      intro rev
      dsimp only
      rw [List.map_cons, List.foldl_cons]
      by_cases hv : h.var = l.var
      · have hstep_eq : stepF (pairWord [false] (encodePairList rev)) (encodeLDLitW h) =
            pairWord [true] (encodePairList (encodeLDLitW ⟨h.var, mergeLDPol h.pol l.pol⟩ :: rev)) := by
          simp only [stepF, encodeLDLitW, encodePairList, fstWord_pairWord, sndWord_pairWord,
            hv, beq_self_eq_true, Bool.and_self, ↓reduceIte, mergeLDPolW_encode]
        rw [hstep_eq, hstay t (encodeLDLitW ⟨h.var, mergeLDPol h.pol l.pol⟩ :: rev)]
        simp only [fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, ↓reduceIte, mergeLitInto,
          hv, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      · have hne : (unary h.var == unary l.var) = false :=
          beq_false_of_ne fun heq => hv (by
            have hlen := congrArg List.length heq; simp only [unary_length] at hlen; omega)
        have hne' : (h.var == l.var) = false := beq_false_of_ne hv
        have hstep_eq : stepF (pairWord [false] (encodePairList rev)) (encodeLDLitW h) =
            pairWord [false] (encodePairList (encodeLDLitW h :: rev)) := by
          simp only [stepF, encodeLDLitW, encodePairList, fstWord_pairWord, sndWord_pairWord,
            hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [hstep_eq]
        have h1 := ih (encodeLDLitW h :: rev)
        dsimp only at h1
        rw [h1]
        simp only [mergeLitInto, hne', Bool.false_eq_true, ↓reduceIte, List.map_cons,
          List.reverse_cons, List.append_assoc, List.singleton_append]

/-- `mergeLitIntoW` preserves `CorePolyTimeFn`. -/
theorem core_mergeLitIntoW {accFn lFn : BWord → BWord}
    (hacc : CorePolyTimeFn accFn) (hl : CorePolyTimeFn lFn) :
    CorePolyTimeFn (fun u => mergeLitIntoW (accFn u) (lFn u)) := by
  let p_h := core_fst
  let p_st := core_fst_of core_snd
  let p_l := core_snd_of (core_snd_of core_snd)
  let p_found := core_fst_of p_st
  let p_rev := core_snd_of p_st
  have hcond := core_andW (core_eq p_found (core_const [false]))
    (core_eq (core_snd_of p_h) (core_snd_of p_l))
  have hmerged := core_pair (core_mergeLDPolW (core_fst_of p_h) (core_fst_of p_l))
    (core_snd_of p_h)
  have hstep : CorePolyTimeFn (fun q =>
      let found := fstWord (fstWord (sndWord q))
      let rev := sndWord (fstWord (sndWord q))
      if found == [false] && sndWord (fstWord q) == sndWord (sndWord (sndWord (sndWord q))) then
        pairWord [true] (pairWord (pairWord
          (mergeLDPolW (fstWord (fstWord q)) (fstWord (sndWord (sndWord (sndWord q)))))
          (sndWord (fstWord q))) rev)
      else pairWord found (pairWord (fstWord q) rev)) :=
    core_iteBool hcond
      (core_pair (core_const [true]) (core_pair hmerged p_rev))
      (core_pair p_found (core_pair p_h p_rev))
  have hfold := core_pairListFoldlW_linear
    (xsFn := fstWord) (initFn := fun _ => pairWord [false] [])
    (itemStep := fun hW st ctx =>
      let found := fstWord st; let rev := sndWord st
      if found == [false] && sndWord hW == sndWord (sndWord ctx) then
        pairWord [true] (pairWord (pairWord (mergeLDPolW (fstWord hW) (fstWord (sndWord ctx)))
          (sndWord hW)) rev)
      else pairWord found (pairWord hW rev))
    core_fst (core_const _) hstep 2 14 0
    (fun u item st _ => by
      have h1 := fstWord_length_le st
      have h2 := sndWord_length_le st
      have h3 := sndWord_length_le item
      have hmp := mergeLDPolW_length_le (fstWord item) (fstWord (sndWord u))
      dsimp only
      split
      · simp only [pairWord_length, List.length_singleton, Nat.pow_zero, Nat.mul_one]
        omega
      · have hst_len : 2 * (fstWord st).length + (sndWord st).length ≤ st.length := by
          cases st with
          | nil => simp [fstWord, sndWord, unpairWord, parseUnary]
          | cons b bs =>
              have := fst_snd_length_lt (List.cons_ne_nil b bs); omega
        simp only [pairWord_length, Nat.pow_zero, Nat.mul_one]; omega)
  have hres : CorePolyTimeFn (fun u =>
      pairListFoldlW (fun hW st litW =>
        let found := fstWord st; let rev := sndWord st
        if found == [false] && sndWord hW == sndWord litW then
          pairWord [true] (pairWord (pairWord (mergeLDPolW (fstWord hW) (fstWord litW))
            (sndWord hW)) rev)
        else pairWord found (pairWord hW rev))
        (accFn u) (pairWord [false] []) (lFn u)) :=
    (core_comp hfold (core_pair hacc hl)).of_eq fun u => by
      rw [fstWord_pairWord]
      exact pairListFoldlW_congr fun _ _ => by rw [sndWord_pairWord]
  have hout := core_iteBool (core_eq (core_fst_of hres) (core_const [true]))
    (core_snd_of hres) (core_pair hl (core_snd_of hres))
  exact (core_pairListRevW hout).of_eq fun _ => rfl

/-- Word-level `normLDClause` via `pairListFoldlW mergeLitIntoW`. -/
def normLDClauseW (cW : BWord) : BWord :=
  pairListFoldlW (fun lW accW _ => mergeLitIntoW accW lW) cW [] []

/-- Linear bit-length bound for `normLDClauseW` on arbitrary words. -/
theorem normLDClauseW_length_le (cW : BWord) : (normLDClauseW cW).length ≤ 14 * cW.length := by
  dsimp only [normLDClauseW, pairListFoldlW]
  suffices hgen : ∀ (bits rem st : BWord),
      (sndWord (bits.foldl (fun a _ =>
        if (fstWord a).isEmpty then a
        else pairWord (sndWord (fstWord a)) (mergeLitIntoW (sndWord a) (fstWord (fstWord a))))
        (pairWord rem st))).length ≤ st.length + 14 * rem.length by
    simpa using hgen cW cW []
  intro bits
  induction bits with
  | nil => intro rem st; simp
  | cons _ bs ih =>
      intro rem st
      simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord]
      cases rem with
      | nil => simpa using ih [] st
      | cons b bs' =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          have h1 := ih (sndWord (b :: bs')) (mergeLitIntoW st (fstWord (b :: bs')))
          have hm := mergeLitIntoW_length_le st (fstWord (b :: bs'))
          have hlt := fst_snd_length_lt (List.cons_ne_nil b bs')
          omega

/-- `normLDClauseW` agrees with `normLDClause` on encoded clauses. -/
theorem normLDClauseW_encode (c : LDClause) :
    normLDClauseW (encodeLDClauseW c) = encodeLDClauseW (normLDClause c) := by
  dsimp only [normLDClauseW, encodeLDClauseW, normLDClause]
  rw [pairListFoldlW_encode]
  suffices hgen : ∀ (ys acc : LDClause),
      (ys.map encodeLDLitW).foldl (fun a lW => mergeLitIntoW a lW) (encodeLDClauseW acc) =
        encodeLDClauseW (ys.foldl mergeLitInto acc) by
    have h0 := hgen c []
    simpa [encodeLDClauseW, encodePairList] using h0
  intro ys
  induction ys with
  | nil => intro acc; rfl
  | cons l rest ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, mergeLitIntoW_encode]
      exact ih (mergeLitInto acc l)

/-- `normLDClauseW` preserves `CorePolyTimeFn`. -/
theorem core_normLDClauseW {cFn : BWord → BWord} (hc : CorePolyTimeFn cFn) :
    CorePolyTimeFn (fun u => normLDClauseW (cFn u)) :=
  (core_pairListFoldlW_linear
    (itemStep := fun lW accW _ => mergeLitIntoW accW lW)
    hc (core_const []) (core_mergeLitIntoW (core_fst_of core_snd) core_fst) 2 12 0
    (fun _ item st _ => by
      have hm := mergeLitIntoW_length_le st item
      simp only [Nat.pow_zero, Nat.mul_one]; omega)).of_eq fun _ => rfl

/-- Lift an encoded `QClause` to an encoded `LDClause` (`ldClauseFromQClause`). -/
def ldClauseFromQClauseW (cW : BWord) : BWord :=
  pairListMapW (fun lW _ =>
    pairWord (if fstWord lW == [true] then [false] else [true]) (sndWord lW)) cW []

/-- Linear length bound for `ldClauseFromQClauseW`. -/
theorem ldClauseFromQClauseW_length_le (cW : BWord) :
    (ldClauseFromQClauseW cW).length ≤ 7 * cW.length := by
  dsimp only [ldClauseFromQClauseW, pairListMapW, pairListFoldlW]
  have hrev := pairListRevW_length_le
  suffices hgen : ∀ (bits rem st : BWord),
      (sndWord (bits.foldl (fun a _ =>
        if (fstWord a).isEmpty then a
        else pairWord (sndWord (fstWord a))
          (pairWord (pairWord (if fstWord (fstWord (fstWord a)) == [true] then [false] else [true])
            (sndWord (fstWord (fstWord a)))) (sndWord a)))
        (pairWord rem st))).length ≤ st.length + 7 * rem.length by
    have h1 := hgen cW cW []
    have h2 := hrev (sndWord (cW.foldl (fun a _ =>
        if (fstWord a).isEmpty then a
        else pairWord (sndWord (fstWord a))
          (pairWord (pairWord (if fstWord (fstWord (fstWord a)) == [true] then [false] else [true])
            (sndWord (fstWord (fstWord a)))) (sndWord a)))
        (pairWord cW [])))
    simp only [List.length_nil, Nat.zero_add] at h1
    omega
  intro bits
  induction bits with
  | nil => intro rem st; simp
  | cons _ bs ih =>
      intro rem st
      simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord]
      cases rem with
      | nil => simpa using ih [] st
      | cons b bs' =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          have h1 := ih (sndWord (b :: bs'))
            (pairWord (pairWord (if fstWord (fstWord (b :: bs')) == [true] then [false] else [true])
              (sndWord (fstWord (b :: bs')))) st)
          have hlt := fst_snd_length_lt (List.cons_ne_nil b bs')
          have hsnd := sndWord_length_le (fstWord (b :: bs'))
          have htag : (if fstWord (fstWord (b :: bs')) == [true] then ([false] : BWord)
              else [true]).length = 1 := by split <;> rfl
          rw [pairWord_length, pairWord_length, htag] at h1
          omega

/-- `ldClauseFromQClauseW` agrees with `ldClauseFromQClause`. -/
theorem ldClauseFromQClauseW_encode (c : QClause) :
    ldClauseFromQClauseW (encodeQClauseW c) = encodeLDClauseW (ldClauseFromQClause c) := by
  dsimp only [ldClauseFromQClauseW, encodeQClauseW, encodeLDClauseW, ldClauseFromQClause]
  rw [pairListMapW_encode, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp_apply, encodeQLitW, encodeLDLitW, ldLitFromQLit,
    fstWord_pairWord, sndWord_pairWord]
  cases l.sign <;> rfl

/-- `ldClauseFromQClauseW` preserves `CorePolyTimeFn`. -/
theorem core_ldClauseFromQClauseW {cFn : BWord → BWord} (hc : CorePolyTimeFn cFn) :
    CorePolyTimeFn (fun u => ldClauseFromQClauseW (cFn u)) := by
  have hf : CorePolyTimeFn (fun q =>
      pairWord (if fstWord (fstWord q) == [true] then [false] else [true])
        (sndWord (fstWord q))) :=
    core_pair (core_iteBool (core_eq (core_fst_of core_fst) (core_const [true]))
      (core_const [false]) (core_const [true])) (core_snd_of core_fst)
  exact (core_pairListMapW
    (f := fun lW _ => pairWord (if fstWord lW == [true] then [false] else [true]) (sndWord lW))
    hc hf 1 3 0
    (fun _ item _ => by
      have hs := sndWord_length_le item
      have htag : (if fstWord item == [true] then ([false] : BWord) else [true]).length = 1 := by
        split <;> rfl
      rw [pairWord_length, htag, Nat.pow_zero, Nat.mul_one, Nat.one_mul]; omega)).of_eq fun _ => rfl

/-- Word-level `ldMergeClauses` on encoded `LDClause`s and unary pivot `pivW`. -/
def ldMergeClausesW (cLW cRW pivW : BWord) : BWord :=
  normLDClauseW (pairListAppendW
    (pairListFilterW (fun lW pW => sndWord lW != pW) cLW pivW)
    (pairListFilterW (fun lW pW => sndWord lW != pW) cRW pivW))

/-- `ldMergeClausesW` agrees with `ldMergeClauses`. -/
theorem ldMergeClausesW_encode (cL cR : LDClause) (piv : Nat) :
    ldMergeClausesW (encodeLDClauseW cL) (encodeLDClauseW cR) (unary piv) =
      encodeLDClauseW (ldMergeClauses cL cR piv) := by
  have hfilt : ∀ c : LDClause,
      pairListFilterW (fun lW pW => sndWord lW != pW) (encodeLDClauseW c) (unary piv) =
        encodeLDClauseW (c.filter fun l => l.var != piv) := by
    intro c
    dsimp only [encodeLDClauseW]
    rw [pairListFilterW_encode]
    congr 1
    induction c with
    | nil => rfl
    | cons l rest ih =>
        simp only [List.map_cons, List.filter_cons, encodeLDLitW, sndWord_pairWord]
        by_cases hv : l.var = piv
        · simp [hv, ih]
        · have hne : (unary l.var != unary piv) = true :=
            bne_iff_ne.mpr fun h => hv (by
              have hlen := congrArg List.length h; simp only [unary_length] at hlen; omega)
          have hne' : (l.var != piv) = true := bne_iff_ne.mpr hv
          simp [hne, hne', ih, encodeLDLitW]
  dsimp only [ldMergeClausesW, ldMergeClauses]
  rw [hfilt cL, hfilt cR]
  dsimp only [encodeLDClauseW]
  rw [pairListAppendW_encode, ← List.map_append]
  exact normLDClauseW_encode _

/-- `ldMergeClausesW` preserves `CorePolyTimeFn`. -/
theorem core_ldMergeClausesW {cLFn cRFn pivFn : BWord → BWord}
    (hcL : CorePolyTimeFn cLFn) (hcR : CorePolyTimeFn cRFn) (hpiv : CorePolyTimeFn pivFn) :
    CorePolyTimeFn (fun u => ldMergeClausesW (cLFn u) (cRFn u) (pivFn u)) := by
  have hp : CorePolyTimeFn (fun q => [sndWord (fstWord q) != sndWord q]) :=
    (core_notW (core_eq (core_snd_of core_fst) core_snd)).of_eq fun q => by simp [bne]
  have hfilt := core_pairListFilterW
    (p := fun lW ctx => sndWord lW != sndWord ctx) core_fst
    ((core_comp hp (core_pair core_fst (core_snd_of core_snd))).of_eq fun q => by
      rw [fstWord_pairWord, sndWord_pairWord])
  have hfL : CorePolyTimeFn (fun u =>
      pairListFilterW (fun lW pW => sndWord lW != pW) (cLFn u) (pivFn u)) :=
    (core_comp hfilt (core_pair hcL hpiv)).of_eq fun u => by
      dsimp only [pairListFilterW]
      rw [fstWord_pairWord]
      congr 1
      exact pairListFoldlW_congr fun _ _ => by simp only [sndWord_pairWord]
  have hfR : CorePolyTimeFn (fun u =>
      pairListFilterW (fun lW pW => sndWord lW != pW) (cRFn u) (pivFn u)) :=
    (core_comp hfilt (core_pair hcR hpiv)).of_eq fun u => by
      dsimp only [pairListFilterW]
      rw [fstWord_pairWord]
      congr 1
      exact pairListFoldlW_congr fun _ _ => by simp only [sndWord_pairWord]
  exact core_normLDClauseW (core_pairListAppendW hfL hfR)

/-- Word-level `ldExistWellFormed` on encoded `Prefix` and `LDClause`. -/
def ldExistWellFormedW (pW cW : BWord) : Bool :=
  pairListAllW (fun lW ctx =>
    let prW := fstWord ctx
    let clW := sndWord ctx
    if isExistVarW prW (sndWord lW) then
      fstWord lW != [true, true] &&
      pairListAllW (fun l'W lW' => sndWord l'W != sndWord lW' || fstWord l'W == fstWord lW') clW lW
    else true) cW (pairWord pW cW)

/-- `ldExistWellFormedW` agrees with `ldExistWellFormed`. -/
theorem ldExistWellFormedW_encode (P : Prefix) (c : LDClause) :
    ldExistWellFormedW (encodePrefixW P) (encodeLDClauseW c) = ldExistWellFormed P c := by
  dsimp only [ldExistWellFormedW, encodeLDClauseW, ldExistWellFormed]
  rw [pairListAllW_encode, List.all_map]
  congr 1; funext l
  simp only [Function.comp_apply, fstWord_pairWord, sndWord_pairWord, encodeLDLitW,
    isExistVarW_encode]
  cases isExistVar P l.var with
  | false => rfl
  | true =>
      simp only [↓reduceIte]
      rw [pairListAllW_encode, List.all_map]
      have hst : (encodeLDPolW l.pol != [true, true]) = (l.pol != .star) := by
        cases l.pol <;> rfl
      rw [hst]; congr 1; congr 1; funext l'
      simp only [Function.comp_apply, encodeLDLitW, fstWord_pairWord, sndWord_pairWord]
      have hv : (unary l'.var != unary l.var) = (l'.var != l.var) := by
        by_cases h : l'.var = l.var
        · rw [h]; simp
        · have hne : unary l'.var ≠ unary l.var := fun he => h (by
            have hl := congrArg List.length he; simp only [unary_length] at hl; omega)
          simp [bne_iff_ne.mpr h, bne_iff_ne.mpr hne]
      have hp : (encodeLDPolW l'.pol == encodeLDPolW l.pol) = (l'.pol == l.pol) := by
        cases l'.pol <;> cases l.pol <;> rfl
      rw [hv, hp]

/-- `ldExistWellFormedW` preserves `CorePolyTimeFn`. -/
theorem core_ldExistWellFormedW {pFn cFn : BWord → BWord}
    (hp : CorePolyTimeFn pFn) (hc : CorePolyTimeFn cFn) :
    CorePolyTimeFn (fun u => [ldExistWellFormedW (pFn u) (cFn u)]) := by
  have hinner_p : CorePolyTimeFn (fun q =>
      [sndWord (fstWord q) != sndWord (fstWord (sndWord q)) ||
        fstWord (fstWord q) == fstWord (fstWord (sndWord q))]) :=
    core_orW
      ((core_notW (core_eq (core_snd_of core_fst) (core_snd_of (core_fst_of core_snd)))).of_eq
        fun q => by simp [bne])
      (core_eq (core_fst_of core_fst) (core_fst_of (core_fst_of core_snd)))
  have hinner := core_pairListAllW
    (p := fun l'W ctx => sndWord l'W != sndWord (fstWord ctx) ||
      fstWord l'W == fstWord (fstWord ctx))
    (core_snd_of (core_snd_of core_id)) hinner_p
  have houter_p : CorePolyTimeFn (fun q =>
      [if isExistVarW (fstWord (sndWord q)) (sndWord (fstWord q)) then
        fstWord (fstWord q) != [true, true] &&
        pairListAllW (fun l'W lW' => sndWord l'W != sndWord lW' || fstWord l'W == fstWord lW')
          (sndWord (sndWord q)) (fstWord q)
       else true]) := by
    have hcond := core_isExistVarW (core_fst_of core_snd) (core_snd_of core_fst)
    have hns : CorePolyTimeFn (fun q => [fstWord (fstWord q) != [true, true]]) :=
      (core_notW (core_eq (core_fst_of core_fst) (core_const [true, true]))).of_eq
        fun q => by simp [bne]
    have hsub : CorePolyTimeFn (fun q =>
        [pairListAllW (fun l'W lW' => sndWord l'W != sndWord lW' || fstWord l'W == fstWord lW')
          (sndWord (sndWord q)) (fstWord q)]) :=
      hinner.of_eq fun _ => rfl
    exact (core_iteBool hcond (core_andW hns hsub) (core_const [true])).of_eq fun q => by
      cases isExistVarW (fstWord (sndWord q)) (sndWord (fstWord q)) <;> rfl
  have hall := core_pairListAllW
    (p := fun lW ctx =>
      if isExistVarW (fstWord ctx) (sndWord lW) then
        fstWord lW != [true, true] &&
        pairListAllW (fun l'W lW' => sndWord l'W != sndWord lW' || fstWord l'W == fstWord lW')
          (sndWord ctx) lW
      else true)
    core_snd houter_p
  exact (core_comp hall (core_pair hp hc)).of_eq fun u => by
    dsimp only [ldExistWellFormedW]
    rw [sndWord_pairWord]

private def ldCompatPairW (l'W ctx : BWord) : Bool :=
  let l0 := fstWord ctx
  let m0 := sndWord ctx
  let pr0 := fstWord m0
  let pv0 := fstWord (sndWord m0)
  if sndWord l0 != sndWord l'W then true
  else if sndWord l0 == pv0 then true
  else if isExistVarW pr0 (sndWord l0) then
    fstWord l0 != [true, true] && fstWord l'W != [true, true] && fstWord l0 == fstWord l'W
  else if isUnaryWordBool (levelOfW pr0 (sndWord l0)) &&
      isUnaryWordBool (levelOfW pr0 pv0) &&
      decide ((levelOfW pr0 (sndWord l0)).length < (levelOfW pr0 pv0).length) then
    fstWord l0 != [true, true] && fstWord l'W != [true, true] && fstWord l0 == fstWord l'W
  else true

private theorem core_ldCompatPairW :
    CorePolyTimeFn (fun q => [ldCompatPairW (fstWord q) (sndWord q)]) := by
  let q_l' := core_fst
  let q_ctx := core_snd
  let q_l0 := core_fst_of q_ctx
  let q_m0 := core_snd_of q_ctx
  let q_pr0 := core_fst_of q_m0
  let q_pv0 := core_fst_of (core_snd_of q_m0)
  have hpol_ok : CorePolyTimeFn (fun q =>
      [fstWord (fstWord (sndWord q)) != [true, true] &&
        fstWord (fstWord q) != [true, true] &&
        fstWord (fstWord (sndWord q)) == fstWord (fstWord q)]) :=
    core_andW
      (core_andW
        ((core_notW (core_eq (core_fst_of q_l0) (core_const [true, true]))).of_eq fun _ => by
          simp [bne])
        ((core_notW (core_eq (core_fst_of q_l') (core_const [true, true]))).of_eq fun _ => by
          simp [bne]))
      (core_eq (core_fst_of q_l0) (core_fst_of q_l'))
  have hne_var : CorePolyTimeFn (fun q =>
      [sndWord (fstWord (sndWord q)) != sndWord (fstWord q)]) :=
    (core_notW (core_eq (core_snd_of q_l0) (core_snd_of q_l'))).of_eq fun _ => by simp [bne]
  have hlt := core_unaryLT_of (core_levelOfW q_pr0 (core_snd_of q_l0)) (core_levelOfW q_pr0 q_pv0)
  have hb3 := core_iteBoolW hlt hpol_ok (core_const [true])
  have hb2 := core_iteBoolW (core_isExistVarW q_pr0 (core_snd_of q_l0)) hpol_ok hb3
  have hb1 := core_iteBoolW (core_eq (core_snd_of q_l0) q_pv0) (core_const [true]) hb2
  exact (core_iteBoolW hne_var (core_const [true]) hb1).of_eq fun _ => rfl

/-- Word-level `ldResolveCompat` on encoded `Prefix`, unary pivot, and encoded `LDClause`s. -/
def ldResolveCompatW (pW pivW cLW cRW : BWord) : Bool :=
  let metaW := pairWord pW (pairWord pivW cRW)
  pairListAllW (fun lW m =>
    pairListAllW ldCompatPairW (sndWord (sndWord m)) (pairWord lW m)) cLW metaW &&
  ldExistWellFormedW pW cLW && ldExistWellFormedW pW cRW

/-- `ldResolveCompatW` agrees with `ldResolveCompat`. -/
theorem ldResolveCompatW_encode (P : Prefix) (piv : Nat) (cL cR : LDClause) :
    ldResolveCompatW (encodePrefixW P) (unary piv) (encodeLDClauseW cL) (encodeLDClauseW cR) =
      ldResolveCompat P piv cL cR := by
  dsimp only [ldResolveCompatW, ldResolveCompat]
  rw [ldExistWellFormedW_encode, ldExistWellFormedW_encode]
  congr 1; congr 1
  dsimp only [encodeLDClauseW]
  rw [pairListAllW_encode, List.all_map]
  congr 1; funext l
  simp only [Function.comp_apply, sndWord_pairWord]
  rw [pairListAllW_encode, List.all_map]
  congr 1; funext l'
  simp only [Function.comp_apply, ldCompatPairW, fstWord_pairWord, sndWord_pairWord, encodeLDLitW,
    isExistVarW_encode, levelOfW_encode]
  have h1 : (unary l.var != unary l'.var) = (l.var != l'.var) := by
    by_cases h : l.var = l'.var
    · rw [h]; simp
    · have hne : unary l.var ≠ unary l'.var := fun he => h (by
        have hl := congrArg List.length he; simp only [unary_length] at hl; omega)
      simp [bne_iff_ne.mpr h, bne_iff_ne.mpr hne]
  have h2 : (unary l.var == unary piv) = (l.var == piv) := by
    by_cases h : l.var = piv
    · subst h; simp
    · have hne : unary l.var ≠ unary piv := fun he => h (by
        have hl := congrArg List.length he; simp only [unary_length] at hl; omega)
      simp [beq_false_of_ne h, beq_false_of_ne hne]
  have hlt : (isUnaryWordBool (unary (levelOf P l.var)) &&
      isUnaryWordBool (unary (levelOf P piv)) &&
      decide ((unary (levelOf P l.var)).length < (unary (levelOf P piv)).length)) =
      decide (levelOf P l.var < levelOf P piv) := by
    have hu1 := (isUnaryWordBool_iff (unary (levelOf P l.var))).mpr ⟨_, rfl⟩
    have hu2 := (isUnaryWordBool_iff (unary (levelOf P piv))).mpr ⟨_, rfl⟩
    simp only [hu1, hu2, Bool.true_and, unary_length]
    by_cases h : levelOf P l.var < levelOf P piv
    · simp [h]
    · simp [h, show ¬(levelOf P l.var + 1 < levelOf P piv + 1) by omega]
  have hpol : (encodeLDPolW l.pol != [true, true] && encodeLDPolW l'.pol != [true, true] &&
      encodeLDPolW l.pol == encodeLDPolW l'.pol) =
      (l.pol != .star && l'.pol != .star && l.pol == l'.pol) := by
    cases l.pol <;> cases l'.pol <;> rfl
  rw [h1, h2, hlt, hpol]
  by_cases hc1 : (l.var != l'.var) = true
  · simp [hc1]
  · simp only [hc1]
    by_cases hc2 : (l.var == piv) = true
    · simp [hc2]
    · simp only [hc2]
      by_cases hc3 : isExistVar P l.var = true
      · simp [hc3]
      · simp only [hc3]
        by_cases hc4 : levelOf P l.var < levelOf P piv
        · simp [hc4]
        · simp [hc4]

/-- `ldResolveCompatW` preserves `CorePolyTimeFn`. -/
theorem core_ldResolveCompatW {pFn pivFn cLFn cRFn : BWord → BWord}
    (hp : CorePolyTimeFn pFn) (hpiv : CorePolyTimeFn pivFn)
    (hcL : CorePolyTimeFn cLFn) (hcR : CorePolyTimeFn cRFn) :
    CorePolyTimeFn (fun u => [ldResolveCompatW (pFn u) (pivFn u) (cLFn u) (cRFn u)]) := by
  have hinner := core_pairListAllW (p := ldCompatPairW)
    (core_snd_of (core_snd_of core_snd)) core_ldCompatPairW
  have houter := core_pairListAllW
    (xsFn := fstWord)
    (p := fun lW u => pairListAllW ldCompatPairW (sndWord (sndWord (sndWord u)))
      (pairWord lW (sndWord u)))
    core_fst
    ((core_comp hinner (core_pair core_fst (core_snd_of core_snd))).of_eq fun q => by
      rw [sndWord_pairWord])
  have hmain : CorePolyTimeFn (fun u =>
      [pairListAllW (fun lW m =>
        pairListAllW ldCompatPairW (sndWord (sndWord m)) (pairWord lW m))
        (cLFn u) (pairWord (pFn u) (pairWord (pivFn u) (cRFn u)))]) :=
    (core_comp houter (core_pair hcL (core_pair hp (core_pair hpiv hcR)))).of_eq fun u => by
      rw [fstWord_pairWord]
      congr 1; dsimp only [pairListAllW]
      exact congrArg (· == [true]) (pairListFoldlW_congr fun _ _ => by simp only [sndWord_pairWord])
  exact core_andW (core_andW hmain (core_ldExistWellFormedW hp hcL))
    (core_ldExistWellFormedW hp hcR)

end PNP.BCMS17ClockedVerifierCore
