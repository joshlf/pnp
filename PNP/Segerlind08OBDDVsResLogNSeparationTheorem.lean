/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Segerlind08TreeOBDDAndColGenCore

/-!
# Segerlind (2008) Arbitrary-Order `OBDD(∧, ∃)` vs. `Res(O(log n))` Separation Theorem

Formalizes Segerlind (*CCC '08* / ECCC TR07-126) Appendix C Theorem 31 and Section 7:

1. **Section 1 — Appendix C Theorem 31 (`WPHP^{l²}_l` in `NoCompoundNeg` `Res(⌈log₂ l⌉ + 2)`):**
   - Proves `segerlind_thm31_wphpSq_resLog_noCompoundNeg`: quasipolynomial `2 ^ (26 * (⌈log₂ l⌉ + 2)²)`
     refutation of `wphpSurplusCNF (l * l) l` in `Res(⌈log₂ l⌉ + 2)` satisfying `NoCompoundNeg` and
     `NegWidthLe (ceilLog2 l + 2)`.
2. **Section 2 — Separation 2 (`OBDD(∧, ∃) ≰_{qp} Res(O(log n))` & `≰_p`) & Grand Synthesis:**
   - Formalizes `weakCliqColSplitCNF n (l * l) l`, proves the generalized Razborov–Alon–Boppana
     exponential monotone circuit lower bound (`2 ^ t ≤ C.size`), proves the arbitrary-order
     `OBDD(∧, ∃)` lower bound on `perm(WeakCliqCol^m)`, proves the matching quasipolynomial
     `Res(O(log n))` upper bound via Theorem 31 + Lemma 8 + Corollary 9 + Lemma 12, and concludes
     `obddAnyOrderProj_cannot_qp_simulate_resLogN`, `obddAnyOrderProj_cannot_p_simulate_resLogN`,
     and `segerlind08_obdd_vs_resLogN_grand_synthesis`.
-/

namespace PNP.Segerlind08OBDDVsResLogNSeparationTheorem

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (cnfSize cnfSize_le PSimulates)
open PNP.BussPudlakLiarGame (ceilLog2 le_two_pow_ceilLog2 two_pow_ceilLog2_le ceilLog2_mono
  ceilLog2_two_pow)
open PNP.MonotoneKWAndRazborovBarrier
open PNP.OptimalProofSystems
open PNP.OBDDProofSystemCore
open PNP.OBDDFeasibleInterpolation
open PNP.ResKCoreAndHierarchy
open PNP.WeakPigeonholeComposition
open PNP.KrajicekRLogAndWPHPCore
open PNP.KrajicekRLogWPHPUpperBounds
open PNP.ParisWilkieWoodsHalvingCore
open PNP.ParisWilkieWoodsHalvingCompiler
open PNP.Segerlind08ReorderingAndResKCore
open PNP.Segerlind08TreeOBDDAndColGenCore

/-! ## Section 4: Segerlind Appendix C Theorem 31 (`NoCompoundNeg` `Res(O(log l))` for `WPHP^{l²}_l`) -/

private def dnfPos {N : Nat} (F : ResKDNF N) : Prop :=
  ∀ t ∈ F, termIsPos t = true

private theorem dnfPos_nil {N : Nat} : dnfPos ([] : ResKDNF N) := fun _ h => by cases h

private theorem dnfPos_append {N : Nat} {F G : ResKDNF N} (hF : dnfPos F) (hG : dnfPos G) :
    dnfPos (F ++ G) := fun t ht => (List.mem_append.mp ht).elim (hF t) (hG t)

private theorem dnfPos_posDNFToResK {N : Nat} (D : PosDNF N) : dnfPos (posDNFToResK D) := fun t ht => by
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
  exact termIsPos_iff.mpr fun l hl => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl; rfl

private theorem dnfPos_noCompoundNeg {N : Nat} {F : ResKDNF N} (hF : dnfPos F) :
    noCompoundNegDNF F = true :=
  noCompoundNegDNF_iff.mpr fun t ht => Or.inl (hF t ht)

private theorem noCompoundNeg_append {N : Nat} {F G : ResKDNF N}
    (hF : noCompoundNegDNF F = true) (hG : noCompoundNegDNF G = true) :
    noCompoundNegDNF (F ++ G) = true :=
  noCompoundNegDNF_iff.mpr fun t ht =>
    (List.mem_append.mp ht).elim (noCompoundNegDNF_iff.mp hF t) (noCompoundNegDNF_iff.mp hG t)

private theorem negLits_noCompoundNeg {N : Nat} (t : PosConj N) :
    noCompoundNegDNF (t.map fun v => [⟨v, false⟩]) = true :=
  noCompoundNegDNF_iff.mpr fun s hs => by obtain ⟨v, _, rfl⟩ := List.mem_map.mp hs; exact Or.inr ⟨v, rfl⟩

private theorem dnfPos_filterMap_neg {N : Nat} {F : ResKDNF N} (hF : dnfPos F) :
    F.filterMap (fun t => match t with | [⟨v, false⟩] => some v | _ => none) = [] :=
  List.filterMap_eq_nil_iff.mpr fun t ht => by
    have hp := hF t ht
    cases t with
    | nil => rfl
    | cons l ls =>
        cases ls with
        | nil =>
            rcases l with ⟨v, (_ | _)⟩
            · simp [termIsPos] at hp
            · rfl
        | cons _ _ => rcases l with ⟨_, (_ | _)⟩ <;> rfl

private theorem dnfPos_negWidth_zero {N : Nat} {F : ResKDNF N} (hF : dnfPos F) :
    negWidthDNF F = 0 := by
  dsimp only [negWidthDNF, negVarsOfDNF]
  have h := dnfPos_filterMap_neg hF
  change (F.filterMap (fun t => match t with | [⟨v, false⟩] => some v | _ => none)).dedup.length = 0
  rw [h]; rfl

private theorem negWidth_append_pos_left {N : Nat} {F G : ResKDNF N} (hF : dnfPos F) :
    negWidthDNF (F ++ G) = negWidthDNF G := by
  dsimp only [negWidthDNF, negVarsOfDNF]
  change ((F ++ G).filterMap (fun t => match t with | [⟨v, false⟩] => some v | _ => none)).dedup.length =
    (G.filterMap (fun t => match t with | [⟨v, false⟩] => some v | _ => none)).dedup.length
  rw [List.filterMap_append, dnfPos_filterMap_neg hF, List.nil_append]

private theorem negWidth_append_pos_right {N : Nat} {F G : ResKDNF N} (hG : dnfPos G) :
    negWidthDNF (F ++ G) = negWidthDNF F := by
  dsimp only [negWidthDNF, negVarsOfDNF]
  change ((F ++ G).filterMap (fun t => match t with | [⟨v, false⟩] => some v | _ => none)).dedup.length =
    (F.filterMap (fun t => match t with | [⟨v, false⟩] => some v | _ => none)).dedup.length
  rw [List.filterMap_append, dnfPos_filterMap_neg hG, List.append_nil]

private theorem negLits_negWidth_le {N : Nat} (t : PosConj N) :
    negWidthDNF (t.map fun v => [⟨v, false⟩]) ≤ t.length := by
  dsimp only [negWidthDNF, negVarsOfDNF]
  refine le_trans (List.Sublist.length_le (List.dedup_sublist _)) ?_
  induction t with
  | nil => simp
  | cons v vs ih => simp only [List.map_cons, List.filterMap_cons, List.length_cons]; omega

private theorem seg_isKDNF_append {N k : Nat} {F G : ResKDNF N}
    (hF : isKDNF k F = true) (hG : isKDNF k G = true) : isKDNF k (F ++ G) = true :=
  isKDNF_eq_true_iff.mpr fun t ht =>
    (List.mem_append.mp ht).elim (isKDNF_eq_true_iff.mp hF t) (isKDNF_eq_true_iff.mp hG t)

private theorem seg_termSubBool_self {N : Nat} (t : ResKTerm N) : termSubBool t t = true :=
  (termSubBool_eq_true_iff (s := t) (t := t)).mpr fun _ h => h

private theorem seg_resK_lift {N k : Nat} {cnf : CNF N} {b₁ b₂ : ResKBuilder k cnf}
    {ext : List (ResKStep N)} (h : b₂.steps = b₁.steps ++ ext) {i : Nat} {G : ResKDNF N}
    (hi : b₁.derived[i]? = some G) : b₂.derived[i]? = some G := by
  have hlt : i < b₁.derived.length := (List.getElem?_eq_some_iff.mp hi).1
  dsimp only [ResKBuilder.derived] at hlt hi ⊢
  rw [h, List.map_append, List.getElem?_append_left hlt]; exact hi

private theorem seg_resKStepsSymbolSize_le_mul {N M : Nat} :
    ∀ (ext : List (ResKStep N)), (∀ st ∈ ext, dnfSize st.dnf ≤ M) →
      resKStepsSymbolSize ext ≤ ext.length * M
  | [], _ => by simp [resKStepsSymbolSize]
  | st :: rest, hM => by
      have h1 := hM st List.mem_cons_self
      have h2 := seg_resKStepsSymbolSize_le_mul rest fun s hs => hM s (List.mem_cons_of_mem st hs)
      change dnfSize st.dnf + resKStepsSymbolSize rest ≤ (rest.length + 1) * M
      rw [Nat.add_mul, Nat.one_mul]; omega

/-- Self-contained `m = 1` resolution elimination preserving `noCompoundNegDNF`, `negWidthDNF ≤ max 2 W`,
step count `≤ rest₁.length * (3 * ts₂.length + 2)`, and uniform per-step `dnfSize ≤ M`. -/
private theorem seg_cut_m1_loop {n k W S M : Nat}
    (hk : 1 ≤ k) (_hn : 0 < n) (hW : W ≤ k)
    (ts₂ : PosDNF (n * n * n)) (hw2 : ∀ t₂ ∈ ts₂, t₂.length ≤ W)
    (side : ResKDNF (n * n * n)) (hside : isKDNF k side = true) (hS : dnfSize side ≤ S)
    (hsidePos : dnfPos side) :
    ∀ (rest₁ : PosDNF (n * n * n)),
      (∀ t₁ ∈ rest₁, t₁.length ≤ W) →
      (∀ t₁ ∈ rest₁, ∀ t₂ ∈ ts₂, ∃ p₁ p₂ q, p₁ ≠ p₂ ∧
        wphpVar (n * n) n p₁ q ∈ t₁ ∧ wphpVar (n * n) n p₂ q ∈ t₂) →
      (rest₁.length + ts₂.length) * (W + 1) + 2 * W + S + 20 ≤ M →
      ∀ (b : ResKBuilder k (wphpSurplusCNF (n * n) n)) (curIdx idx1 : Nat),
        b.derived[curIdx]? = some (posDNFToResK rest₁ ++ side) →
        b.derived[idx1]? = some (posDNFToResK ts₂ ++ side) →
        ∃ (b' : ResKBuilder k (wphpSurplusCNF (n * n) n)) (ext : List (ResKStep (n * n * n))) (idx : Nat),
          b'.steps = b.steps ++ ext ∧ b'.derived[idx]? = some side ∧
          ext.length ≤ rest₁.length * (3 * ts₂.length + 2) ∧
          (∀ st ∈ ext, dnfSize st.dnf ≤ M ∧ noCompoundNegDNF st.dnf = true ∧
            negWidthDNF st.dnf ≤ max 2 W) := by
  -- Inner loop: cut `rest₂` against `t₁` using `resK_baseInjLitPair`.
  have hinner : ∀ (t₁ : PosConj (n * n * n)) (ht1w : t₁.length ≤ W) (rest₂ : PosDNF (n * n * n)),
      (∀ t₂ ∈ rest₂, t₂.length ≤ W) →
      (∀ t₂ ∈ rest₂, ∃ p₁ p₂ q, p₁ ≠ p₂ ∧
        wphpVar (n * n) n p₁ q ∈ t₁ ∧ wphpVar (n * n) n p₂ q ∈ t₂) →
      rest₂.length * (W + 1) + 2 * W + S + 20 ≤ M →
      ∀ (b : ResKBuilder k (wphpSurplusCNF (n * n) n)) (curIdx : Nat),
        b.derived[curIdx]? = some (posDNFToResK rest₂ ++ ((t₁.map fun v => [⟨v, false⟩]) ++ side)) →
        ∃ (b' : ResKBuilder k (wphpSurplusCNF (n * n) n)) (ext : List (ResKStep (n * n * n))) (idx : Nat),
          b'.steps = b.steps ++ ext ∧
          b'.derived[idx]? = some ((t₁.map fun v => [⟨v, false⟩]) ++ side) ∧
          ext.length ≤ 3 * rest₂.length ∧
          (∀ st ∈ ext, dnfSize st.dnf ≤ M ∧ noCompoundNegDNF st.dnf = true ∧
            negWidthDNF st.dnf ≤ max 2 W) := by
    intro t₁ ht1w rest₂
    induction rest₂ with
    | nil =>
        intro _ _ _ b curIdx hcur
        exact ⟨b, [], curIdx, (List.append_nil _).symm, by simpa [posDNFToResK] using hcur,
          Nat.zero_le _, fun _ h => by cases h⟩
    | cons t₂ rest₂ ih =>
        intro hw2' hcw2 hM b curIdx hcur
        obtain ⟨p₁, p₂, q, hpne, hp1, hp2⟩ := hcw2 t₂ List.mem_cons_self
        -- Push injectivity clause `[¬v₁, ¬v₂]` in ≤ 2 steps.
        let tgtInj : ResKDNF (n * n * n) :=
          [[⟨wphpVar (n * n) n p₁ q, false⟩], [⟨wphpVar (n * n) n p₂ q, false⟩]]
        have hinj : ∃ (b1 : ResKBuilder k (wphpSurplusCNF (n * n) n)) (e1 : List (ResKStep (n * n * n)))
            (iInj : Nat), b1.steps = b.steps ++ e1 ∧ b1.derived[iInj]? = some tgtInj ∧ e1.length ≤ 2 ∧
            ∀ st ∈ e1, dnfSize st.dnf ≤ 5 ∧ noCompoundNegDNF st.dnf = true ∧ negWidthDNF st.dnf ≤ 2 := by
          have htk : isKDNF k tgtInj = true := isKDNF_eq_true_iff.mpr fun t ht => by
            rcases List.mem_cons.mp ht with rfl | ht2
            · exact hk
            · obtain rfl := List.mem_singleton.mp ht2; exact hk
          have hnw2 : ∀ (u₁ u₂ : Fin (n * n * n)),
              negWidthDNF [[⟨u₁, false⟩], [⟨u₂, false⟩]] ≤ 2 := fun u₁ u₂ =>
            le_trans (List.Sublist.length_le (List.dedup_sublist _)) (by simp)
          by_cases hlt : p₁.val < p₂.val
          · let st : ResKStep (n * n * n) := .axiomClause (wphpInjectivityClause (n * n) n p₁ p₂ q)
            have hsv : st.isValid k (wphpSurplusCNF (n * n) n) b.derived = true := by
              simp only [st, ResKStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨hk, wphpInjectivityClause_mem hlt q⟩
            let r0 := ResKExt.ofPush b st hsv
            exact ⟨r0.builder, r0.ext, r0.idx, r0.steps_eq, r0.derived_eq, by simp [r0, ResKExt.ofPush],
              fun s hs => by
                obtain rfl := List.mem_singleton.mp hs
                exact ⟨by
                    dsimp only [st, ResKStep.dnf, wphpInjectivityClause,
                      ParallelKtAndWeakProofBarrier.weakPhpInjectivityClause,
                      clauseToDNF, List.map, dnfSize, termSize, List.length_cons, List.length_nil]
                    decide,
                  rfl, hnw2 _ _⟩⟩
          · have hgt : p₂.val < p₁.val := by have : p₁.val ≠ p₂.val := fun h => hpne (Fin.ext h); omega
            let st1 : ResKStep (n * n * n) := .axiomClause (wphpInjectivityClause (n * n) n p₂ p₁ q)
            have hsv1 : st1.isValid k (wphpSurplusCNF (n * n) n) b.derived = true := by
              simp only [st1, ResKStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨hk, wphpInjectivityClause_mem hgt q⟩
            let r1 := ResKExt.ofPush b st1 hsv1
            let st2 : ResKStep (n * n * n) := .weaken r1.idx tgtInj
            have hsv2 : st2.isValid k (wphpSurplusCNF (n * n) n) r1.builder.derived = true := by
              dsimp only [st2, ResKStep.isValid]; rw [r1.derived_eq]
              simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
              refine ⟨htk, fun t ht => ?_⟩
              rcases List.mem_cons.mp ht with rfl | ht2
              · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, seg_termSubBool_self _⟩
              · obtain rfl := List.mem_singleton.mp ht2
                exact ⟨_, List.mem_cons_self, seg_termSubBool_self _⟩
            let r2 := ResKExt.ofPush r1.builder st2 hsv2
            exact ⟨r2.builder, [st1, st2], r2.idx,
              by rw [r2.steps_eq, r1.steps_eq, List.append_assoc]; rfl, r2.derived_eq, Nat.le_refl 2,
              fun s hs => by
                rcases List.mem_cons.mp hs with rfl | hs'
                · exact ⟨by
                      dsimp only [st1, ResKStep.dnf, wphpInjectivityClause,
                        ParallelKtAndWeakProofBarrier.weakPhpInjectivityClause,
                        clauseToDNF, List.map, dnfSize, termSize, List.length_cons, List.length_nil]
                      decide,
                    rfl, hnw2 _ _⟩
                · obtain rfl := List.mem_singleton.mp hs'
                  exact ⟨by
                      dsimp only [st2, ResKStep.dnf, tgtInj, dnfSize, termSize, List.length_cons,
                        List.length_nil]
                      decide,
                    rfl, hnw2 _ _⟩⟩
        obtain ⟨b1, e1, iInj, hst1, hder1, hlen1, hinv1⟩ := hinj
        let nextT := posDNFToResK rest₂ ++ ((t₁.map fun v => [⟨v, false⟩]) ++ side)
        let stCut : ResKStep (n * n * n) := .cut curIdx iInj (posConjToTerm t₂) nextT
        have hnext_k : isKDNF k nextT = true :=
          seg_isKDNF_append (isKDNF_posDNFToResK rest₂ fun x hx =>
            le_trans (hw2' x (List.mem_cons_of_mem t₂ hx)) hW)
            (seg_isKDNF_append (isKDNF_negLitMap hk t₁) hside)
        have hsvCut : stCut.isValid k (wphpSurplusCNF (n * n) n) b1.derived = true := by
          dsimp only [stCut, ResKStep.isValid]; rw [seg_resK_lift hst1 hcur, hder1]
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
            List.any_eq_true]
          refine ⟨⟨⟨hnext_k, by rw [posConjToTerm_length]; exact le_trans (hw2' t₂ List.mem_cons_self) hW⟩,
            fun s₁ hs₁ => ?_⟩, fun s₂ hs₂ => ?_⟩
          · rcases List.mem_cons.mp hs₁ with rfl | hr
            · exact Or.inl rfl
            · exact Or.inr hr
          · rcases List.mem_cons.mp hs₂ with rfl | hs2'
            · exact Or.inr (List.mem_append_right _ (List.mem_append_left _
                (List.mem_map.mpr ⟨wphpVar (n * n) n p₁ q, hp1, rfl⟩)))
            · obtain rfl := List.mem_singleton.mp hs2'
              exact Or.inl ⟨⟨wphpVar (n * n) n p₂ q, true⟩, List.mem_map_of_mem hp2, rfl⟩
        let rC := ResKExt.ofPush b1 stCut hsvCut
        have hszCut : dnfSize stCut.dnf ≤ M := by
          dsimp only [stCut, ResKStep.dnf, nextT]
          have h1 := pww_dnfSize_append_le (posDNFToResK rest₂) ((t₁.map fun v => [⟨v, false⟩]) ++ side)
          have h2 := dnfSize_posDNFToResK_le rest₂ fun x hx => hw2' x (List.mem_cons_of_mem t₂ hx)
          have h3 := pww_dnfSize_append_le (t₁.map fun v => [⟨v, false⟩]) side
          have h4 := dnfSize_negLitMap_le t₁
          simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hM; omega
        obtain ⟨fin, eRest, iOut, hstR, hderR, hlenR, hinvR⟩ :=
          ih (fun x hx => hw2' x (List.mem_cons_of_mem t₂ hx))
            (fun x hx => hcw2 x (List.mem_cons_of_mem t₂ hx))
            (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hM; omega)
            rC.builder rC.idx rC.derived_eq
        refine ⟨fin, e1 ++ [stCut] ++ eRest, iOut,
          by rw [hstR, rC.steps_eq, hst1]; dsimp only [rC, ResKExt.ofPush]; simp [List.append_assoc], hderR,
          by simp only [List.length_append, List.length_cons, List.length_nil]; omega, fun s hs => ?_⟩
        rcases List.mem_append.mp hs with h12 | h3
        · rcases List.mem_append.mp h12 with h1' | h2'
          · obtain ⟨hs1, hnn1, hnw1⟩ := hinv1 s h1'
            exact ⟨by omega, hnn1, le_trans hnw1 (Nat.le_max_left 2 W)⟩
          · obtain rfl := List.mem_singleton.mp h2'
            refine ⟨hszCut, noCompoundNeg_append (dnfPos_noCompoundNeg (dnfPos_posDNFToResK rest₂))
              (noCompoundNeg_append (negLits_noCompoundNeg t₁) (dnfPos_noCompoundNeg hsidePos)), ?_⟩
            dsimp only [stCut, ResKStep.dnf, nextT]
            rw [negWidth_append_pos_left (dnfPos_posDNFToResK rest₂), negWidth_append_pos_right hsidePos]
            exact le_trans (negLits_negWidth_le t₁) (le_trans ht1w (Nat.le_max_right 2 W))
        · exact hinvR s h3
  intro rest₁
  induction rest₁ with
  | nil =>
      intro _ _ _ b curIdx _ hcur _
      exact ⟨b, [], curIdx, (List.append_nil _).symm, by simpa [posDNFToResK] using hcur,
        Nat.zero_le _, fun _ h => by cases h⟩
  | cons t₁ rest₁ ih =>
      intro hw1 hcw1 hM b curIdx idx1 hcur hidx1
      have ht1w : t₁.length ≤ W := hw1 t₁ List.mem_cons_self
      let negT : ResKDNF (n * n * n) := t₁.map fun v => [⟨v, false⟩]
      let prepT := posDNFToResK ts₂ ++ (negT ++ side)
      let stPrep : ResKStep (n * n * n) := .weaken idx1 prepT
      have hprep_k : isKDNF k prepT = true :=
        seg_isKDNF_append (isKDNF_posDNFToResK ts₂ fun x hx => le_trans (hw2 x hx) hW)
          (seg_isKDNF_append (isKDNF_negLitMap hk t₁) hside)
      have hsvPrep : stPrep.isValid k (wphpSurplusCNF (n * n) n) b.derived = true := by
        dsimp only [stPrep, ResKStep.isValid]; rw [hidx1]
        simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
        refine ⟨hprep_k, fun s hs => ⟨s, ?_, seg_termSubBool_self s⟩⟩
        rcases List.mem_append.mp hs with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_append_right _ h2)
      let rP := ResKExt.ofPush b stPrep hsvPrep
      have hszPrep : dnfSize stPrep.dnf ≤ M := by
        dsimp only [stPrep, ResKStep.dnf, prepT, negT]
        have h1 := pww_dnfSize_append_le (posDNFToResK ts₂) (negT ++ side)
        have h2 := dnfSize_posDNFToResK_le ts₂ hw2
        have h3 := pww_dnfSize_append_le negT side
        have h4 := dnfSize_negLitMap_le t₁
        dsimp only [negT] at h1 h3
        have hm := Nat.mul_le_mul_right (W + 1) (by omega : ts₂.length ≤ (t₁ :: rest₁).length + ts₂.length)
        omega
      obtain ⟨bN, eN, iN, hstN, hderN, hlenN, hinvN⟩ :=
        hinner t₁ ht1w ts₂ hw2 (hcw1 t₁ List.mem_cons_self)
          (by have := Nat.mul_le_mul_right (W + 1) (by omega : ts₂.length ≤ (t₁ :: rest₁).length + ts₂.length)
              omega) rP.builder rP.idx rP.derived_eq
      let nextT := posDNFToResK rest₁ ++ side
      let stCut : ResKStep (n * n * n) := .cut curIdx iN (posConjToTerm t₁) nextT
      have hnext_k : isKDNF k nextT = true :=
        seg_isKDNF_append (isKDNF_posDNFToResK rest₁ fun x hx =>
          le_trans (hw1 x (List.mem_cons_of_mem t₁ hx)) hW) hside
      have hsvCut : stCut.isValid k (wphpSurplusCNF (n * n) n) bN.derived = true := by
        dsimp only [stCut, ResKStep.isValid]
        rw [seg_resK_lift hstN (rP.liftIdx hcur), hderN]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
          List.any_eq_true]
        refine ⟨⟨⟨hnext_k, by rw [posConjToTerm_length]; exact le_trans ht1w hW⟩,
          fun s₁ hs₁ => ?_⟩, fun s₂ hs₂ => ?_⟩
        · rcases List.mem_cons.mp hs₁ with rfl | hr
          · exact Or.inl rfl
          · exact Or.inr hr
        · rcases List.mem_append.mp hs₂ with hn2 | hsd
          · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hn2
            exact Or.inl ⟨⟨v, true⟩, List.mem_map_of_mem hv, rfl⟩
          · exact Or.inr (List.mem_append_right _ hsd)
      let rC := ResKExt.ofPush bN stCut hsvCut
      have hszCut : dnfSize stCut.dnf ≤ M := by
        dsimp only [stCut, ResKStep.dnf, nextT]
        have h1 := pww_dnfSize_append_le (posDNFToResK rest₁) side
        have h2 := dnfSize_posDNFToResK_le rest₁ fun x hx => hw1 x (List.mem_cons_of_mem t₁ hx)
        have hm := Nat.mul_le_mul_right (W + 1) (by simp only [List.length_cons]; omega :
          rest₁.length ≤ (t₁ :: rest₁).length + ts₂.length)
        omega
      obtain ⟨fin, eTail, iOut, hstT, hderT, hlenT, hinvT⟩ :=
        ih (fun x hx => hw1 x (List.mem_cons_of_mem t₁ hx))
          (fun x hx => hcw1 x (List.mem_cons_of_mem t₁ hx))
          (by have := Nat.mul_le_mul_right (W + 1) (by simp only [List.length_cons]; omega :
                rest₁.length + ts₂.length ≤ (t₁ :: rest₁).length + ts₂.length)
              omega)
          rC.builder rC.idx idx1 rC.derived_eq (rC.liftIdx (seg_resK_lift hstN (rP.liftIdx hidx1)))
      refine ⟨fin, ([stPrep] ++ eN ++ [stCut]) ++ eTail, iOut,
        by rw [hstT, rC.steps_eq, hstN, rP.steps_eq]
           dsimp only [rC, rP, ResKExt.ofPush]; simp [List.append_assoc], hderT, ?_, fun s hs => ?_⟩
      · simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_mul, Nat.one_mul]
        omega
      · rcases List.mem_append.mp hs with h123 | h4
        · rcases List.mem_append.mp h123 with h12 | h3
          · rcases List.mem_append.mp h12 with h1' | h2'
            · obtain rfl := List.mem_singleton.mp h1'
              refine ⟨hszPrep, noCompoundNeg_append (dnfPos_noCompoundNeg (dnfPos_posDNFToResK ts₂))
                (noCompoundNeg_append (negLits_noCompoundNeg t₁) (dnfPos_noCompoundNeg hsidePos)), ?_⟩
              dsimp only [stPrep, ResKStep.dnf, prepT]
              rw [negWidth_append_pos_left (dnfPos_posDNFToResK ts₂), negWidth_append_pos_right hsidePos]
              exact le_trans (negLits_negWidth_le t₁) (le_trans ht1w (Nat.le_max_right 2 W))
            · exact hinvN s h2'
          · obtain rfl := List.mem_singleton.mp h3
            have hp : dnfPos nextT := dnfPos_append (dnfPos_posDNFToResK rest₁) hsidePos
            exact ⟨hszCut, dnfPos_noCompoundNeg hp,
              by change negWidthDNF nextT ≤ max 2 W; rw [dnfPos_negWidth_zero hp]; exact Nat.zero_le _⟩
        · exact hinvT s h4

/-- Positive-only `resK_pair_term_dnf` with uniform per-step `dnfSize ≤ M` and step count `≤ B.length + 1`. -/
private theorem seg_pair_term_dnf {N k W M : Nat} {cnf : CNF N}
    (b : ResKBuilder k cnf) (idx₁ idx₂ : Nat) (a : PosConj N) (Γ : ResKDNF N)
    (B : PosDNF N) (Δ : ResKDNF N)
    (hΓ_k : isKDNF k Γ = true) (hΔ_k : isKDNF k Δ = true)
    (hΓ_pos : dnfPos Γ) (hΔ_pos : dnfPos Δ)
    (hB_w : ∀ x ∈ B, a.length + x.length ≤ W) (hW_k : W ≤ k)
    (hM : B.length * (W + 1) + dnfSize Γ + dnfSize Δ + 4 ≤ M)
    (h₁ : b.derived[idx₁]? = some (posConjToTerm a :: Γ))
    (h₂ : b.derived[idx₂]? = some (posDNFToResK B ++ Δ)) :
    ∃ (b' : ResKBuilder k cnf) (ext : List (ResKStep N)) (idx : Nat),
      b'.steps = b.steps ++ ext ∧
      b'.derived[idx]? = some (posDNFToResK (B.map (fun x => a ++ x)) ++ Γ ++ Δ) ∧
      ext.length ≤ B.length + 1 ∧
      ∀ st ∈ ext, dnfSize st.dnf ≤ M ∧ dnfPos st.dnf := by
  let Δ' := Γ ++ Δ
  have hΔ'_k : isKDNF k Δ' = true := seg_isKDNF_append hΓ_k hΔ_k
  have hΔ'_pos : dnfPos Δ' := dnfPos_append hΓ_pos hΔ_pos
  have hΔ'_sz : dnfSize Δ' ≤ dnfSize Γ + dnfSize Δ := pww_dnfSize_append_le Γ Δ
  let wst : ResKStep N := .weaken idx₂ (posDNFToResK B ++ Δ')
  have hwv : wst.isValid k cnf b.derived = true := by
    dsimp only [wst, ResKStep.isValid]; rw [h₂]
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
    refine ⟨seg_isKDNF_append (isKDNF_posDNFToResK B fun x hx => le_trans (by have := hB_w x hx; omega) hW_k)
      hΔ'_k, fun t ht => ⟨t, ?_, seg_termSubBool_self t⟩⟩
    rcases List.mem_append.mp ht with hB | hΔ
    · exact List.mem_append_left _ hB
    · exact List.mem_append_right _ (List.mem_append_right _ hΔ)
  let r0 := ResKExt.ofPush b wst hwv
  have hloop : ∀ (xs done : PosDNF N) (cur : ResKBuilder k cnf) (curIdx : Nat),
      (∀ x ∈ xs, a.length + x.length ≤ W) → (∀ s ∈ done, s.length ≤ W) →
      (xs.length + done.length) * (W + 1) + dnfSize Δ' + 4 ≤ M →
      cur.derived[idx₁]? = some (posConjToTerm a :: Γ) →
      cur.derived[curIdx]? = some (posDNFToResK xs ++ posDNFToResK done ++ Δ') →
      ∃ (fin : ResKBuilder k cnf) (ext : List (ResKStep N)) (iOut : Nat),
        fin.steps = cur.steps ++ ext ∧
        fin.derived[iOut]? = some (posDNFToResK (done ++ xs.map (fun y => a ++ y)) ++ Δ') ∧
        ext.length ≤ xs.length ∧ ∀ st ∈ ext, dnfSize st.dnf ≤ M ∧ dnfPos st.dnf := by
    intro xs
    induction xs with
    | nil =>
        intro done cur curIdx _ _ _ _ hcur
        exact ⟨cur, [], curIdx, (List.append_nil _).symm, by simpa [posDNFToResK] using hcur,
          Nat.zero_le _, fun _ h => by cases h⟩
    | cons x xs ih =>
        intro done cur curIdx hxs hdw hMl h1c hcur
        let done' := done ++ [a ++ x]
        let prodT := posConjToTerm (a ++ x)
        let tgt := posDNFToResK xs ++ posDNFToResK done' ++ Δ'
        have hdone'_w : ∀ s ∈ done', s.length ≤ W := fun s hs => by
          rcases List.mem_append.mp hs with h | h
          · exact hdw s h
          · obtain rfl := List.mem_singleton.mp h; rw [List.length_append]; exact hxs x List.mem_cons_self
        have htgt_k : isKDNF k tgt = true :=
          seg_isKDNF_append (seg_isKDNF_append
            (isKDNF_posDNFToResK xs fun y hy => le_trans (by have := hxs y (List.mem_cons_of_mem x hy); omega) hW_k)
            (isKDNF_posDNFToResK done' fun s hs => le_trans (hdone'_w s hs) hW_k)) hΔ'_k
        let st : ResKStep N := .andIntro idx₁ curIdx (posConjToTerm a) (posConjToTerm x) prodT tgt
        have hsv : st.isValid k cnf cur.derived = true := by
          dsimp only [st, ResKStep.isValid]; rw [h1c, hcur]
          simp only [posDNFToResK, List.map_cons, List.cons_append, Bool.and_eq_true,
            decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
          refine ⟨⟨⟨⟨⟨⟨htgt_k, List.mem_cons_self⟩, List.mem_cons_self⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
          · dsimp only [tgt, posDNFToResK, done']; rw [List.map_append, List.map_singleton]
            exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))
          · intro l hl; dsimp only [prodT] at hl; rw [posConjToTerm_append] at hl; exact List.mem_append.mp hl
          · intro s hs; rcases List.mem_cons.mp hs with rfl | hs'
            · exact Or.inl rfl
            · exact Or.inr (List.mem_append_right _ (List.mem_append_left _ hs'))
          · intro s hs; rcases List.mem_cons.mp hs with rfl | hs'
            · exact Or.inl rfl
            · refine Or.inr ?_
              rcases List.mem_append.mp hs' with h12 | h3
              · rcases List.mem_append.mp h12 with h1' | h2'
                · exact List.mem_append_left _ (List.mem_append_left _ h1')
                · refine List.mem_append_left _ (List.mem_append_right _ ?_)
                  dsimp only [posDNFToResK, done']; rw [List.map_append]; exact List.mem_append_left _ h2'
              · exact List.mem_append_right _ h3
        let r1 := ResKExt.ofPush cur st hsv
        have hlen_eq : xs.length + done'.length = (x :: xs).length + done.length := by
          dsimp only [done']; rw [List.length_append, List.length_singleton, List.length_cons]; omega
        have hsz_st : dnfSize st.dnf ≤ M := by
          dsimp only [st, ResKStep.dnf, tgt]
          have h1 := pww_dnfSize_append_le (posDNFToResK xs ++ posDNFToResK done') Δ'
          have h2 := pww_dnfSize_append_le (posDNFToResK xs) (posDNFToResK done')
          have h3 := dnfSize_posDNFToResK_le (W := W) xs fun y hy => by
            have := hxs y (List.mem_cons_of_mem x hy); omega
          have h4 := dnfSize_posDNFToResK_le done' hdone'_w
          have hsum : xs.length * (W + 1) + done'.length * (W + 1) =
              ((x :: xs).length + done.length) * (W + 1) := by rw [← Nat.add_mul, hlen_eq]
          omega
        obtain ⟨fin, e2, iOut, hst2, hder2, hlen2, hinv2⟩ :=
          ih done' r1.builder r1.idx (fun y hy => hxs y (List.mem_cons_of_mem x hy)) hdone'_w
            (by rw [hlen_eq]; exact hMl) (r1.liftIdx h1c) r1.derived_eq
        have heq_t : posDNFToResK (done' ++ xs.map (fun y => a ++ y)) ++ Δ' =
            posDNFToResK (done ++ (x :: xs).map (fun y => a ++ y)) ++ Δ' := by
          dsimp only [done', posDNFToResK]; rw [List.map_cons, List.append_assoc, List.singleton_append]
        refine ⟨fin, st :: e2, iOut, by rw [hst2, r1.steps_eq, List.append_assoc]; rfl,
          heq_t ▸ hder2, by simp only [List.length_cons]; omega, fun s hs => ?_⟩
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact ⟨hsz_st, dnfPos_append (dnfPos_append (dnfPos_posDNFToResK _) (dnfPos_posDNFToResK _)) hΔ'_pos⟩
        · exact hinv2 s hs'
  obtain ⟨fin, e1, iOut, hst1, hder1, hlen1, hinv1⟩ :=
    hloop B [] r0.builder r0.idx hB_w (fun _ h => by cases h) (by simp only [List.length_nil, Nat.add_zero]; omega)
      (r0.liftIdx h₁) (by simpa [r0, ResKExt.ofPush, wst, ResKStep.dnf, posDNFToResK] using r0.derived_eq)
  have hsz_wst : dnfSize wst.dnf ≤ M := by
    dsimp only [wst, ResKStep.dnf]
    have h1 := pww_dnfSize_append_le (posDNFToResK B) Δ'
    have h2 := dnfSize_posDNFToResK_le (W := W) B fun x hx => by have := hB_w x hx; omega
    omega
  refine ⟨fin, wst :: e1, iOut, by rw [hst1, r0.steps_eq, List.append_assoc]; rfl,
    by simpa [List.nil_append, List.append_assoc, Δ'] using hder1,
    by simp only [List.length_cons]; omega, fun s hs => ?_⟩
  rcases List.mem_cons.mp hs with rfl | hs'
  · exact ⟨hsz_wst, dnfPos_append (dnfPos_posDNFToResK B) hΔ'_pos⟩
  · exact hinv1 s hs'

/-- Positive-only `composeBaseWithSide` with uniform per-step `dnfSize ≤ M` and step count `≤ n * (m * L + 2) + 3`. -/
private theorem seg_composeBaseWithSide {n m k W L S M : Nat}
    (hk : 1 ≤ k) (hWk : W + 1 ≤ k) (u : Fin (n * n))
    (h : Fin n → Fin m → PosDNF (n * n * n))
    (hw_h : ∀ v j, ∀ s ∈ h v j, s.length ≤ W) (hL_h : ∀ v j, (h v j).length ≤ L)
    (side : ResKDNF (n * n * n)) (hside : isKDNF k side = true) (hS : dnfSize side ≤ S)
    (hsidePos : dnfPos side)
    (hM : (m * L + n * m * L + n) * (W + 2) + 2 * S + 16 ≤ M)
    (b : ResKBuilder k (wphpSurplusCNF (n * n) n)) (idx_h : Fin n → Nat)
    (hih : ∀ v, b.derived[idx_h v]? = some (posDNFToResK ((List.finRange m).flatMap (h v)) ++ side)) :
    ∃ (b' : ResKBuilder k (wphpSurplusCNF (n * n) n)) (ext : List (ResKStep (n * n * n))) (idx : Nat),
      b'.steps = b.steps ++ ext ∧
      b'.derived[idx]? = some (posDNFToResK ((List.finRange m).flatMap fun j =>
        (List.finRange n).flatMap fun v => (h v j).map (wphpVar (n * n) n u v :: ·)) ++ side) ∧
      ext.length ≤ n * (m * L + 2) + 3 ∧
      ∀ st ∈ ext, dnfSize st.dnf ≤ M ∧ dnfPos st.dnf := by
  let r0 := resK_basePosDNFRel_totality (m := n * n) (n := n) hk b u
  have hbase_eq : ((List.finRange n).flatMap fun j => posDNFToResK (basePosDNFRel (n * n) n u j)) =
      posDNFToResK ((List.finRange n).map fun v => [wphpVar (n * n) n u v]) := by
    induction (List.finRange n) with
    | nil => rfl
    | cons v vs ih => rw [List.flatMap_cons, List.map_cons]; exact congrArg (_ :: ·) ih
  let initLine := posDNFToResK ((List.finRange n).map fun v => [wphpVar (n * n) n u v]) ++
    posDNFToResK ([] : PosDNF (n * n * n)) ++ side
  let stInit : ResKStep (n * n * n) := .weaken r0.idx initLine
  have hsvInit : stInit.isValid k (wphpSurplusCNF (n * n) n) r0.builder.derived = true := by
    dsimp only [stInit, ResKStep.isValid]; rw [r0.derived_eq, hbase_eq]
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
    exact ⟨seg_isKDNF_append (seg_isKDNF_append (isKDNF_posDNFToResK _ fun s hs => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs; exact hk) (by rfl)) hside,
      fun s hs => ⟨s, List.mem_append_left side (List.mem_append_left _ hs), seg_termSubBool_self s⟩⟩
  let rInit := r0.chain (ResKExt.ofPush r0.builder stInit hsvInit)
  have hinvInit : ∀ st ∈ rInit.ext, dnfSize st.dnf ≤ M ∧ dnfPos st.dnf := by
    intro st hst
    have hnW : n * 2 ≤ n * (W + 2) := Nat.mul_le_mul_left n (by omega)
    have hmul_sum : n * (W + 2) ≤ (m * L + n * m * L + n) * (W + 2) :=
      Nat.mul_le_mul_right (W + 2) (by omega)
    dsimp only [rInit, ResKExt.chain, ResKExt.ofPush] at hst
    rcases List.mem_append.mp hst with h1 | h2
    · have hsz1 := le_trans (dnfSize_le_resKStepsSymbolSize h1) r0.ext_sym
      dsimp only [r0, resK_basePosDNFRel_totality, ResKExt.ofPush] at h1
      obtain rfl := List.mem_singleton.mp h1
      exact ⟨by omega, fun t ht => by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ht; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl; rfl⟩
    · obtain rfl := List.mem_singleton.mp h2
      have h1 := pww_dnfSize_append_le
        (posDNFToResK ((List.finRange n).map fun v => [wphpVar (n * n) n u v]) ++
          posDNFToResK ([] : PosDNF (n * n * n))) side
      have h2 := dnfSize_posDNFToResK_le (W := 1)
        ((List.finRange n).map fun v => [wphpVar (n * n) n u v]) fun s hs => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs; exact Nat.le_refl 1
      have h3 : posDNFToResK ([] : PosDNF (n * n * n)) = [] := rfl
      rw [h3, List.append_nil] at h1; rw [List.length_map, List.length_finRange] at h2
      have h2' : n * (1 + 1) = n * 2 := rfl
      exact ⟨by dsimp only [stInit, ResKStep.dnf, initLine]; rw [h3, List.append_nil]; omega,
        dnfPos_append (dnfPos_append (dnfPos_posDNFToResK _) dnfPos_nil) hsidePos⟩
  have hloop : ∀ (todo : List (Fin n)) (done : PosDNF (n * n * n)),
      todo.length ≤ n →
      (∀ s ∈ done, s ∈ (List.finRange m).flatMap fun j =>
        (List.finRange n).flatMap fun v => (h v j).map (wphpVar (n * n) n u v :: ·)) →
      (∀ s ∈ done, s.length ≤ W + 1) → done.length + todo.length * (m * L) ≤ n * m * L →
      ∀ (cur : ResKBuilder k (wphpSurplusCNF (n * n) n)) (curIdx : Nat),
        (∀ v, cur.derived[idx_h v]? = some (posDNFToResK ((List.finRange m).flatMap (h v)) ++ side)) →
        cur.derived[curIdx]? = some (posDNFToResK (todo.map fun v => [wphpVar (n * n) n u v]) ++
          posDNFToResK done ++ side) →
        ∃ (fin : ResKBuilder k (wphpSurplusCNF (n * n) n)) (ext : List (ResKStep (n * n * n))) (iOut : Nat),
          fin.steps = cur.steps ++ ext ∧
          fin.derived[iOut]? = some (posDNFToResK ((List.finRange m).flatMap fun j =>
            (List.finRange n).flatMap fun v => (h v j).map (wphpVar (n * n) n u v :: ·)) ++ side) ∧
          ext.length ≤ todo.length * (m * L + 2) + 1 ∧
          ∀ st ∈ ext, dnfSize st.dnf ≤ M ∧ dnfPos st.dnf := by
    intro todo
    induction todo with
    | nil =>
        intro done _ hsub _ _ cur curIdx _ hcur
        let target := posDNFToResK ((List.finRange m).flatMap fun j =>
          (List.finRange n).flatMap fun v => (h v j).map (wphpVar (n * n) n u v :: ·)) ++ side
        let st : ResKStep (n * n * n) := .weaken curIdx target
        have htgt_k : isKDNF k target = true :=
          seg_isKDNF_append (isKDNF_posDNFToResK _ fun s hs => by
            obtain ⟨j, _, hs1⟩ := List.mem_flatMap.mp hs
            obtain ⟨v, _, hs2⟩ := List.mem_flatMap.mp hs1
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs2
            have := hw_h v j t ht; dsimp only [List.length_cons]; omega) hside
        have hsv : st.isValid k (wphpSurplusCNF (n * n) n) cur.derived = true := by
          dsimp only [st, ResKStep.isValid]; rw [hcur]
          simp only [List.map_nil, posDNFToResK, List.nil_append, Bool.and_eq_true,
            List.all_eq_true, List.any_eq_true]
          refine ⟨htgt_k, fun s hs => ⟨s, ?_, seg_termSubBool_self s⟩⟩
          rcases List.mem_append.mp hs with hd | hsd
          · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hd
            exact List.mem_append_left _ (List.mem_map_of_mem (hsub t ht))
          · exact List.mem_append_right _ hsd
        let r := ResKExt.ofPush cur st hsv
        have hsz : dnfSize st.dnf ≤ M := by
          dsimp only [st, ResKStep.dnf, target]
          have h1 := pww_dnfSize_append_le (posDNFToResK ((List.finRange m).flatMap fun j =>
            (List.finRange n).flatMap fun v => (h v j).map (wphpVar (n * n) n u v :: ·))) side
          have h2 := dnfSize_posDNFToResK_le (W := W + 1)
            ((List.finRange m).flatMap fun j => (List.finRange n).flatMap fun v =>
              (h v j).map (wphpVar (n * n) n u v :: ·)) fun s hs => by
            obtain ⟨j, _, hs1⟩ := List.mem_flatMap.mp hs
            obtain ⟨v, _, hs2⟩ := List.mem_flatMap.mp hs1
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs2
            have := hw_h v j t ht; simp only [List.length_cons]; omega
          have hlen : ((List.finRange m).flatMap fun j => (List.finRange n).flatMap fun v =>
              (h v j).map (wphpVar (n * n) n u v :: ·)).length ≤ n * m * L := by
            have hl := wphp_flatMap_length_le_of (List.finRange m) (fun j => (List.finRange n).flatMap fun v =>
              (h v j).map (wphpVar (n * n) n u v :: ·)) (n * L) fun j _ =>
              le_trans (wphp_flatMap_length_le_of (List.finRange n) _ L fun v _ => by
                rw [List.length_map]; exact hL_h v j) (by rw [List.length_finRange])
            rw [List.length_finRange] at hl; exact le_trans hl (le_of_eq (by ring))
          have hm1 := Nat.mul_le_mul_right (W + 2) (by omega :
            ((List.finRange m).flatMap fun j => (List.finRange n).flatMap fun v =>
              (h v j).map (wphpVar (n * n) n u v :: ·)).length ≤ m * L + n * m * L + n)
          rw [show W + 1 + 1 = W + 2 from rfl] at h2
          omega
        exact ⟨r.builder, r.ext, r.idx, r.steps_eq, r.derived_eq, by simp [r, ResKExt.ofPush],
          fun s hs => by
            obtain rfl := List.mem_singleton.mp hs
            exact ⟨hsz, dnfPos_append (dnfPos_posDNFToResK _) hsidePos⟩⟩
    | cons v rest ih =>
        intro done htodo_n hsub hdw hcap cur curIdx hihc hcur
        let B2 := (List.finRange m).flatMap (h v)
        let Γ := posDNFToResK (rest.map fun v' => [wphpVar (n * n) n u v']) ++ posDNFToResK done ++ side
        have hB2_len : B2.length ≤ m * L :=
          le_trans (wphp_flatMap_length_le_of (List.finRange m) _ L fun j _ => hL_h v j)
            (by rw [List.length_finRange])
        have hB2_w : ∀ s ∈ B2, ([wphpVar (n * n) n u v] : PosConj _).length + s.length ≤ W + 1 :=
          fun s hs => by obtain ⟨j, _, hsj⟩ := List.mem_flatMap.mp hs; have := hw_h v j s hsj; simp; omega
        have hrest_n : rest.length ≤ n := by rw [List.length_cons] at htodo_n; omega
        have hrest_k : isKDNF k (posDNFToResK (rest.map fun v' => [wphpVar (n * n) n u v'])) = true :=
          isKDNF_posDNFToResK _ fun s hs => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs; exact hk
        have hΓ_k : isKDNF k Γ = true :=
          seg_isKDNF_append (seg_isKDNF_append hrest_k (isKDNF_posDNFToResK done fun s hs =>
            le_trans (hdw s hs) hWk)) hside
        have hΓ_pos : dnfPos Γ :=
          dnfPos_append (dnfPos_append (dnfPos_posDNFToResK _) (dnfPos_posDNFToResK _)) hsidePos
        have hΓ_sz : dnfSize Γ ≤ rest.length * 2 + 1 + (done.length * (W + 2) + 1) + S := by
          dsimp only [Γ]
          have ha := pww_dnfSize_append_le
            (posDNFToResK (rest.map fun v' => [wphpVar (n * n) n u v']) ++ posDNFToResK done) side
          have hb := pww_dnfSize_append_le
            (posDNFToResK (rest.map fun v' => [wphpVar (n * n) n u v'])) (posDNFToResK done)
          have hrc := dnfSize_posDNFToResK_le (W := 1) (rest.map fun v' => [wphpVar (n * n) n u v'])
            fun s hs => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs; exact Nat.le_refl 1
          rw [List.length_map] at hrc
          have hdc := dnfSize_posDNFToResK_le done hdw
          rw [show W + 1 + 1 = W + 2 from rfl] at hdc; omega
        have hm1 : rest.length * 2 ≤ n * (W + 2) := Nat.mul_le_mul hrest_n (by omega)
        have hm2 : done.length * (W + 2) ≤ (n * m * L) * (W + 2) := Nat.mul_le_mul_right _ (by omega)
        have hm3 : B2.length * (W + 2) ≤ (m * L) * (W + 2) := Nat.mul_le_mul_right _ hB2_len
        have hadd : (m * L) * (W + 2) + (n * m * L) * (W + 2) + n * (W + 2) =
            (m * L + n * m * L + n) * (W + 2) := by rw [Nat.add_mul, Nat.add_mul]
        obtain ⟨b1, ext1, i1, hst1, hder1, hlen1, hinv1⟩ :=
          seg_pair_term_dnf (W := W + 1) (M := M) cur curIdx (idx_h v) [wphpVar (n * n) n u v] Γ B2 side
            hΓ_k hside hΓ_pos hsidePos hB2_w hWk (by rw [show W + 1 + 1 = W + 2 from rfl]; omega)
            (by simpa [Γ, posDNFToResK, List.cons_append] using hcur) (hihc v)
        let done' := done ++ B2.map (fun s => wphpVar (n * n) n u v :: s)
        let nextLine := posDNFToResK (rest.map fun v' => [wphpVar (n * n) n u v']) ++
          posDNFToResK done' ++ side
        have hdone'_sub : ∀ s ∈ done', s ∈ (List.finRange m).flatMap fun j =>
            (List.finRange n).flatMap fun v' => (h v' j).map (wphpVar (n * n) n u v' :: ·) := fun s hs => by
          rcases List.mem_append.mp hs with h1 | h2
          · exact hsub s h1
          · obtain ⟨t, htB2, rfl⟩ := List.mem_map.mp h2
            obtain ⟨j, _, htj⟩ := List.mem_flatMap.mp htB2
            exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
              List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_map.mpr ⟨t, htj, rfl⟩⟩⟩
        have hdone'_w : ∀ s ∈ done', s.length ≤ W + 1 := fun s hs => by
          rcases List.mem_append.mp hs with h1 | h2
          · exact hdw s h1
          · obtain ⟨t, htB2, rfl⟩ := List.mem_map.mp h2; have := hB2_w t htB2; simp at this ⊢; omega
        have hdone'_cap : done'.length + rest.length * (m * L) ≤ n * m * L := by
          dsimp only [done']; rw [List.length_append, List.length_map]
          rw [List.length_cons, Nat.add_mul, Nat.one_mul] at hcap; omega
        let stW : ResKStep (n * n * n) := .weaken i1 nextLine
        have hsvW : stW.isValid k (wphpSurplusCNF (n * n) n) b1.derived = true := by
          dsimp only [stW, ResKStep.isValid]; rw [hder1]
          simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
          refine ⟨seg_isKDNF_append (seg_isKDNF_append hrest_k
            (isKDNF_posDNFToResK done' fun s hs => le_trans (hdone'_w s hs) hWk)) hside,
            fun term hterm => ⟨term, ?_, seg_termSubBool_self term⟩⟩
          rcases List.mem_append.mp hterm with h12 | h3
          · rcases List.mem_append.mp h12 with h1' | h2'
            · refine List.mem_append_left side (List.mem_append_right _ ?_)
              dsimp only [posDNFToResK, done']; rw [List.map_append]; exact List.mem_append_right _ h1'
            · rcases List.mem_append.mp h2' with h21 | h22
              · rcases List.mem_append.mp h21 with h21a | h21b
                · exact List.mem_append_left side (List.mem_append_left _ h21a)
                · refine List.mem_append_left side (List.mem_append_right _ ?_)
                  dsimp only [posDNFToResK, done']; rw [List.map_append]; exact List.mem_append_left _ h21b
              · exact List.mem_append_right _ h22
          · exact List.mem_append_right _ h3
        let rW := ResKExt.ofPush b1 stW hsvW
        have hW_sz : dnfSize stW.dnf ≤ M := by
          dsimp only [stW, ResKStep.dnf, nextLine]
          have ha := pww_dnfSize_append_le
            (posDNFToResK (rest.map fun v' => [wphpVar (n * n) n u v']) ++ posDNFToResK done') side
          have hb := pww_dnfSize_append_le
            (posDNFToResK (rest.map fun v' => [wphpVar (n * n) n u v'])) (posDNFToResK done')
          have hrc := dnfSize_posDNFToResK_le (W := 1) (rest.map fun v' => [wphpVar (n * n) n u v'])
            fun s hs => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs; exact Nat.le_refl 1
          rw [List.length_map] at hrc
          have hdc := dnfSize_posDNFToResK_le done' hdone'_w
          rw [show W + 1 + 1 = W + 2 from rfl] at hdc
          have hm2' : done'.length * (W + 2) ≤ (n * m * L) * (W + 2) := Nat.mul_le_mul_right _ (by omega)
          omega
        obtain ⟨fin, extTail, iOut, hstTail, hderTail, hlenTail, hinvTail⟩ :=
          ih done' hrest_n hdone'_sub hdone'_w hdone'_cap rW.builder rW.idx
            (fun v' => rW.liftIdx (seg_resK_lift hst1 (hihc v'))) rW.derived_eq
        refine ⟨fin, ext1 ++ [stW] ++ extTail, iOut,
          by rw [hstTail, rW.steps_eq, hst1]; dsimp only [rW, ResKExt.ofPush]; simp [List.append_assoc], hderTail,
          by simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_mul,
              Nat.one_mul]; omega, fun s hs => ?_⟩
        rcases List.mem_append.mp hs with h12 | h3
        · rcases List.mem_append.mp h12 with h1' | h2'
          · exact hinv1 s h1'
          · obtain rfl := List.mem_singleton.mp h2'
            exact ⟨hW_sz, dnfPos_append (dnfPos_append (dnfPos_posDNFToResK _) (dnfPos_posDNFToResK _)) hsidePos⟩
        · exact hinvTail s h3
  obtain ⟨fin, extLoop, iOut, hstLoop, hderLoop, hlenLoop, hinvLoop⟩ :=
    hloop (List.finRange n) [] (by rw [List.length_finRange]) (fun _ h => by cases h)
      (fun _ h => by cases h) (by rw [List.length_nil, Nat.zero_add, List.length_finRange, Nat.mul_assoc])
      rInit.builder rInit.idx (fun v => rInit.liftIdx (hih v)) rInit.derived_eq
  refine ⟨fin, rInit.ext ++ extLoop, iOut, by rw [hstLoop, rInit.steps_eq, List.append_assoc], hderLoop,
    by rw [List.length_append]; rw [List.length_finRange] at hlenLoop
       have hrlen : rInit.ext.length ≤ 2 := by
         dsimp only [rInit, ResKExt.chain, ResKExt.ofPush]; rw [List.length_append]
         have := r0.ext_len; simp; omega
       omega, fun s hs => (List.mem_append.mp hs).elim (hinvInit s) (hinvLoop s)⟩

/-- Uniform-`Q` halving solver preserving `NoCompoundNeg`, `NegWidthLe k`, and uniform per-step `dnfSize`. -/
private theorem seg_solveHalving {l : Nat} (hl : 2 ≤ l) :
    let R := ceilLog2 l
    let k := R + 2
    let Q := 2 ^ (5 * R + 8)
    let M := Q ^ (R + 2)
    ∀ (t d m W L S : Nat) (h : Fin l → Fin m → PosDNF (l * l * l)),
      d + t ≤ R → m ≤ l → m ≤ 2 ^ t → W + t + 1 ≤ k → L ≤ Q ^ d → S ≤ Q ^ (d + 1) →
      (∀ v j, ∀ s ∈ h v j, s.length ≤ W) → (∀ v j, (h v j).length ≤ L) → HasConflictWitness h →
      ∀ (side : ResKDNF (l * l * l)), isKDNF k side = true → dnfSize side ≤ S → dnfPos side →
      ∀ (b : ResKBuilder k (wphpSurplusCNF (l * l) l)) (idx_h : Fin l → Nat),
        (∀ v, b.derived[idx_h v]? = some (posDNFToResK ((List.finRange m).flatMap (h v)) ++ side)) →
        ∃ (b' : ResKBuilder k (wphpSurplusCNF (l * l) l)) (ext : List (ResKStep (l * l * l))) (idx : Nat),
          b'.steps = b.steps ++ ext ∧ b'.derived[idx]? = some side ∧
          ext.length ≤ (l + 2) ^ t * Q ^ (2 * R + 2) ∧
          ∀ st ∈ ext, dnfSize st.dnf ≤ M ∧ noCompoundNegDNF st.dnf = true ∧ negWidthDNF st.dnf ≤ k := by
  intro R k Q M
  have hR : 1 ≤ R := by
    by_contra h0; have hR0 : R = 0 := by omega
    have hle := le_two_pow_ceilLog2 l (by omega); dsimp only [R] at hR0; rw [hR0, Nat.pow_zero] at hle; omega
  have hlR : l ≤ 2 ^ R := le_two_pow_ceilLog2 l (by omega)
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  have hQ_pos : 1 ≤ Q := Nat.one_le_two_pow
  have hQ_ge : 32 * l ^ 3 * (k + 2) + 32 ≤ Q := by
    have hk2_pow : k + 2 ≤ 2 ^ (R + 2) := by
      have hlin : ∀ n, n + 4 ≤ 2 ^ (n + 2) := fun n => by
        induction n with | zero => decide | succ n ih => rw [Nat.add_right_comm, Nat.pow_succ]; omega
      exact hlin R
    have hl3 : l ^ 3 ≤ 2 ^ (3 * R) := by
      calc l ^ 3 ≤ (2 ^ R) ^ 3 := Nat.pow_le_pow_left hlR 3
        _ = 2 ^ (3 * R) := by rw [← Nat.pow_mul, Nat.mul_comm]
    have h1 : 32 * l ^ 3 * (k + 2) ≤ 2 ^ (4 * R + 7) := by
      calc 32 * l ^ 3 * (k + 2) ≤ 2 ^ 5 * 2 ^ (3 * R) * 2 ^ (R + 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 32 hl3) hk2_pow
        _ = 2 ^ (4 * R + 7) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have h2 : 2 ^ (4 * R + 7) + 32 ≤ 2 ^ (5 * R + 8) := by
      have ha : 2 ^ (4 * R + 7) ≤ 2 ^ (5 * R + 7) := Nat.pow_le_pow_right (by decide) (by omega)
      have hb : 32 ≤ 2 ^ (5 * R + 7) := le_trans (by decide : 32 ≤ 2 ^ 5)
        (Nat.pow_le_pow_right (by decide) (by omega))
      have hpow : 2 ^ (5 * R + 8) = 2 ^ (5 * R + 7) * 2 := Nat.pow_succ 2 (5 * R + 7)
      omega
    exact le_trans (Nat.add_le_add_right h1 32) h2
  have hl3_pos : 1 ≤ l ^ 3 := Nat.pow_pos (by omega)
  have hll_le_l3 : l * l ≤ l ^ 3 := by
    rw [Nat.pow_succ, Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hl_le_l3 : l ≤ l ^ 3 := le_trans (Nat.le_mul_self l) hll_le_l3
  have hQ_ge_32 : 32 ≤ Q :=
    le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  have hQ_ge_k : 2 * (k + 2) + 32 ≤ Q := by nlinarith
  have hll_le_Q : l * l ≤ Q := by nlinarith
  have hQ_ge_l2 : l * l + 2 * l + 4 ≤ Q := by nlinarith
  have hbase : ∀ (t d m W L S : Nat) (h : Fin l → Fin m → PosDNF (l * l * l)),
      d ≤ R → m ≤ 1 → W ≤ k → L ≤ Q ^ d → S ≤ Q ^ (d + 1) →
      (∀ v j, ∀ s ∈ h v j, s.length ≤ W) → (∀ v j, (h v j).length ≤ L) → HasConflictWitness h →
      ∀ (side : ResKDNF (l * l * l)), isKDNF k side = true → dnfSize side ≤ S → dnfPos side →
      ∀ (b : ResKBuilder k (wphpSurplusCNF (l * l) l)) (idx_h : Fin l → Nat),
        (∀ v, b.derived[idx_h v]? = some (posDNFToResK ((List.finRange m).flatMap (h v)) ++ side)) →
        ∃ (b' : ResKBuilder k (wphpSurplusCNF (l * l) l)) (ext : List (ResKStep (l * l * l))) (idx : Nat),
          b'.steps = b.steps ++ ext ∧ b'.derived[idx]? = some side ∧
          ext.length ≤ (l + 2) ^ t * Q ^ (2 * R + 2) ∧
          ∀ st ∈ ext, dnfSize st.dnf ≤ M ∧ noCompoundNegDNF st.dnf = true ∧ negWidthDNF st.dnf ≤ k := by
    intro t d m W L S h hd hm1 hWk hL_Q hS_Q hw hL hcw side hside hS hsidePos b idx_h hih
    by_cases hm0 : m = 0
    · subst hm0
      exact ⟨b, [], idx_h ⟨0, by omega⟩, (List.append_nil _).symm,
        by simpa [posDNFToResK] using hih ⟨0, by omega⟩, Nat.zero_le _, fun _ h => by cases h⟩
    · have hm_eq : m = 1 := by omega
      subst hm_eq
      let ts₀ := h ⟨0, by omega⟩ ⟨0, by omega⟩
      let ts₁ := h ⟨1, by omega⟩ ⟨0, by omega⟩
      have hfm0 : (List.finRange 1).flatMap (h ⟨0, by omega⟩) = ts₀ := by simp [ts₀, List.finRange]
      have hfm1 : (List.finRange 1).flatMap (h ⟨1, by omega⟩) = ts₁ := by simp [ts₁, List.finRange]
      have hM_cut : (ts₀.length + ts₁.length) * (W + 1) + 2 * W + S + 20 ≤ M := by
        have h0 : ts₀.length ≤ L := hL ⟨0, by omega⟩ ⟨0, by omega⟩
        have h1 : ts₁.length ≤ L := hL ⟨1, by omega⟩ ⟨0, by omega⟩
        have hQd : Q ^ (d + 2) ≤ M := Nat.pow_le_pow_right hQ_pos (by omega)
        have h1d : 1 ≤ Q ^ d := Nat.pow_pos hQ_pos
        have h2W : 2 * W + 20 ≤ Q ^ (d + 1) := by
          have : 2 * W + 20 ≤ Q := by omega
          calc 2 * W + 20 ≤ Q * 1 := by omega
            _ ≤ Q * Q ^ d := Nat.mul_le_mul_left Q h1d
            _ = Q ^ (d + 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]
        have hts : (ts₀.length + ts₁.length) * (W + 1) ≤ Q ^ (d + 1) := by
          have h2k : 2 * (W + 1) ≤ Q := by omega
          calc (ts₀.length + ts₁.length) * (W + 1) ≤ (2 * Q ^ d) * (W + 1) :=
                Nat.mul_le_mul_right _ (by omega)
            _ = (2 * (W + 1)) * Q ^ d := by ring
            _ ≤ Q * Q ^ d := Nat.mul_le_mul_right _ h2k
            _ = Q ^ (d + 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]
        have h3Q : 3 * Q ^ (d + 1) ≤ Q ^ (d + 2) := by
          calc 3 * Q ^ (d + 1) ≤ Q * Q ^ (d + 1) := Nat.mul_le_mul_right _ (by omega)
            _ = Q ^ (d + 2) := by rw [Nat.mul_comm, ← Nat.pow_succ]
        omega
      obtain ⟨b', ext, idx, hst, hder, hlen, hinv⟩ :=
        seg_cut_m1_loop hk1 (by omega) hWk ts₁ (fun t₂ ht => hw _ _ t₂ ht) side hside hS hsidePos
          ts₀ (fun t₁ ht => hw _ _ t₁ ht)
          (fun t₁ ht₁ t₂ ht₂ => hcw (Fin.ne_of_val_ne (by decide : (0 : Nat) ≠ 1)) ⟨0, by omega⟩ t₁ ht₁ t₂ ht₂)
          hM_cut b (idx_h ⟨0, by omega⟩) (idx_h ⟨1, by omega⟩)
          (by rw [← hfm0]; exact hih ⟨0, by omega⟩) (by rw [← hfm1]; exact hih ⟨1, by omega⟩)
      refine ⟨b', ext, idx, hst, hder, ?_, fun st hst' => ?_⟩
      · have h0 : ts₀.length ≤ L := hL ⟨0, by omega⟩ ⟨0, by omega⟩
        have h1 : ts₁.length ≤ L := hL ⟨1, by omega⟩ ⟨0, by omega⟩
        have hLR : L ≤ Q ^ R := le_trans hL_Q (Nat.pow_le_pow_right hQ_pos hd)
        have h1R : 1 ≤ Q ^ R := Nat.pow_pos hQ_pos
        have h5 : ts₀.length * (3 * ts₁.length + 2) ≤ Q ^ (2 * R + 2) := by
          have h32 : 3 * ts₁.length + 2 ≤ 5 * Q ^ R := by omega
          calc ts₀.length * (3 * ts₁.length + 2) ≤ Q ^ R * (5 * Q ^ R) := Nat.mul_le_mul (by omega) h32
            _ = 5 * (Q ^ R * Q ^ R) := by ring
            _ = 5 * Q ^ (2 * R) := by rw [← Nat.pow_add, Nat.two_mul]
            _ ≤ Q * Q ^ (2 * R) := Nat.mul_le_mul_right _ (by omega)
            _ = Q ^ (2 * R + 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]
            _ ≤ Q ^ (2 * R + 2) := Nat.pow_le_pow_right hQ_pos (by omega)
        exact le_trans hlen (le_trans h5 (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))))
      · obtain ⟨hsz, hnn, hnw⟩ := hinv st hst'
        exact ⟨hsz, hnn, le_trans hnw (Nat.max_le.mpr ⟨hk2, hWk⟩)⟩
  intro t
  induction t with
  | zero =>
      intro d m W L S h hdt _ hm hWk hL_Q hS_Q hw hL hcw side hside hS hsidePos b idx_h hih
      exact hbase 0 d m W L S h (by omega) (le_trans hm (by decide)) (by omega) hL_Q hS_Q hw hL hcw
        side hside hS hsidePos b idx_h hih
  | succ t ih =>
      intro d m W L S h hdt hml hm hWk hL_Q hS_Q hw hL hcw side hside hS hsidePos b idx_h hih
      by_cases hm1 : m ≤ 1
      · exact hbase (t + 1) d m W L S h (by omega) hm1 (by omega) hL_Q hS_Q hw hL hcw
          side hside hS hsidePos b idx_h hih
      · let mid := m / 2
        let m₂ := m - mid
        have hpow : m ≤ 2 ^ t + 2 ^ t := by rw [Nat.pow_succ] at hm; omega
        have hmid_le : mid ≤ m := Nat.div_le_self m 2
        have hm2_le : m₂ ≤ m := by omega
        have hm2_lt : ∀ j : Fin m₂, mid + j.val < m := fun j => by have := j.isLt; omega
        have hsplit : ∀ j : Fin m, j.val < mid ∨ ∃ j₂ : Fin m₂, mid + j₂.val = j.val := fun j => by
          by_cases hlt : j.val < mid
          · exact Or.inl hlt
          · exact Or.inr ⟨⟨j.val - mid, by have := j.isLt; omega⟩, by dsimp only; omega⟩
        have hL'_Q : l * l * L ≤ Q ^ (d + 1) := by
          calc l * l * L ≤ Q * Q ^ d := Nat.mul_le_mul hll_le_Q hL_Q
            _ = Q ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        have hM_comp : (m * L + l * m * L + l) * (W + 2) + 2 * S + 16 ≤ M := by
          have h1d : 1 ≤ Q ^ d := Nat.pow_pos hQ_pos
          have hl2 : m * L + l * m * L + l ≤ 3 * l * l * Q ^ d := by
            have h1 : m * L ≤ l * l * Q ^ d :=
              Nat.mul_le_mul (le_trans hml (Nat.le_mul_self l)) hL_Q
            have h2 : l * m * L ≤ l * l * Q ^ d :=
              Nat.mul_le_mul (Nat.mul_le_mul_left l hml) hL_Q
            have h3 : l ≤ l * l * Q ^ d :=
              le_trans (Nat.le_mul_self l) (Nat.le_mul_of_pos_right _ h1d)
            have h3e : 3 * l * l * Q ^ d = 3 * (l * l * Q ^ d) := by ring
            omega
          have hterm1 : (m * L + l * m * L + l) * (W + 2) ≤ Q ^ (d + 1) := by
            have h3k : 3 * l * l * (W + 2) ≤ Q := by
              have : 3 * l * l * (W + 2) ≤ 32 * l ^ 3 * (k + 2) := by
                have := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 3 ≤ 32) hll_le_l3) (by omega : W + 2 ≤ k + 2)
                nlinarith
              omega
            calc (m * L + l * m * L + l) * (W + 2) ≤ (3 * l * l * Q ^ d) * (W + 2) := Nat.mul_le_mul_right _ hl2
              _ = (3 * l * l * (W + 2)) * Q ^ d := by ring
              _ ≤ Q * Q ^ d := Nat.mul_le_mul_right _ h3k
              _ = Q ^ (d + 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]
          have hQd2 : Q ^ (d + 2) ≤ M := Nat.pow_le_pow_right hQ_pos (by omega)
          have h4Q : 4 * Q ^ (d + 1) ≤ Q ^ (d + 2) := by
            calc 4 * Q ^ (d + 1) ≤ Q * Q ^ (d + 1) := Nat.mul_le_mul_right _ (by omega)
              _ = Q ^ (d + 2) := by rw [Nat.mul_comm, ← Nat.pow_succ]
          have h16 : 16 ≤ Q ^ (d + 1) := le_trans (by omega : 16 ≤ Q)
            (Nat.le_mul_of_pos_right Q h1d |>.trans (by rw [Nat.mul_comm, ← Nat.pow_succ]))
          omega
        have hstep_y : l * (m * L + 2) + 4 ≤ Q ^ (R + 1) := by
          have h1d : 1 ≤ Q ^ d := Nat.pow_pos hQ_pos
          have hmL : l * (m * L + 2) + 4 ≤ Q * Q ^ d := by
            have h1 : l * m * L ≤ l * l * Q ^ d := Nat.mul_le_mul (Nat.mul_le_mul_left l hml) hL_Q
            have hsum : l * (m * L + 2) + 4 = l * m * L + 2 * l + 4 := by ring
            have h4 : l * m * L + 2 * l + 4 ≤ (l * l + 2 * l + 4) * Q ^ d := by
              rw [Nat.add_mul, Nat.add_mul]
              have ha : 2 * l ≤ (2 * l) * Q ^ d := Nat.le_mul_of_pos_right _ h1d
              have hb : 4 ≤ 4 * Q ^ d := Nat.le_mul_of_pos_right _ h1d
              omega
            rw [hsum]; exact le_trans h4 (Nat.mul_le_mul_right _ hQ_ge_l2)
          calc l * (m * L + 2) + 4 ≤ Q * Q ^ d := hmL
            _ = Q ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
            _ ≤ Q ^ (R + 1) := Nat.pow_le_pow_right hQ_pos (by omega)
        -- `x`-loop over `xs : List (Fin l)`.
        have hxLoop : ∀ (xs : List (Fin l)) (cur : ResKBuilder k (wphpSurplusCNF (l * l) l)),
            (∀ v, cur.derived[idx_h v]? = some (posDNFToResK ((List.finRange m).flatMap (h v)) ++ side)) →
            ∃ (fin : ResKBuilder k (wphpSurplusCNF (l * l) l)) (ext : List (ResKStep (l * l * l)))
              (idxOut : Fin l → Nat),
              fin.steps = cur.steps ++ ext ∧
              (∀ x ∈ xs, fin.derived[idxOut x]? =
                some (posDNFToResK ((List.finRange m₂).flatMap (halvingRightCollapse h mid m₂ hm2_lt x)) ++ side)) ∧
              ext.length ≤ xs.length * (l * Q ^ (R + 1) + (l + 2) ^ t * Q ^ (2 * R + 2)) ∧
              ∀ st ∈ ext, dnfSize st.dnf ≤ M ∧ noCompoundNegDNF st.dnf = true ∧ negWidthDNF st.dnf ≤ k := by
          intro xs
          induction xs with
          | nil =>
              intro cur _
              exact ⟨cur, [], fun _ => 0, (List.append_nil _).symm, (fun _ h => by cases h),
                Nat.zero_le _, (fun _ h => by cases h)⟩
          | cons x rest ihr =>
              intro cur hcur_h
              let side' := posDNFToResK ((List.finRange m₂).flatMap (halvingRightCollapse h mid m₂ hm2_lt x)) ++ side
              have hside'_k : isKDNF k side' = true :=
                seg_isKDNF_append (isKDNF_posDNFToResK _ fun s hs => by
                  obtain ⟨j, _, hsj⟩ := List.mem_flatMap.mp hs
                  exact le_trans (halvingRightCollapse_width_le hw mid m₂ hm2_lt x j s hsj) (by omega)) hside
              have hside'_pos : dnfPos side' := dnfPos_append (dnfPos_posDNFToResK _) hsidePos
              have hS' : dnfSize side' ≤ Q ^ (d + 2) := by
                dsimp only [side']
                have ha := pww_dnfSize_append_le
                  (posDNFToResK ((List.finRange m₂).flatMap (halvingRightCollapse h mid m₂ hm2_lt x))) side
                have hb := dnfSize_posDNFToResK_le (W := W + 1)
                  ((List.finRange m₂).flatMap (halvingRightCollapse h mid m₂ hm2_lt x)) fun s hs => by
                  obtain ⟨j, _, hsj⟩ := List.mem_flatMap.mp hs
                  exact halvingRightCollapse_width_le hw mid m₂ hm2_lt x j s hsj
                have hlen : ((List.finRange m₂).flatMap (halvingRightCollapse h mid m₂ hm2_lt x)).length ≤
                    l * (l * l * L) :=
                  le_trans (wphp_flatMap_length_le_of (List.finRange m₂) _ (l * l * L) fun j _ =>
                    halvingRightCollapse_length_le hL mid m₂ hm2_lt x j)
                    (by rw [List.length_finRange]; exact Nat.mul_le_mul_right _ (le_trans hm2_le hml))
                have hterm : l * (l * l * L) * (W + 2) ≤ Q ^ (d + 1) := by
                  have hk3 : l ^ 3 * (W + 2) ≤ Q := by
                    have : l ^ 3 * (W + 2) ≤ 32 * l ^ 3 * (k + 2) :=
                      Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide)) (by omega)
                    omega
                  calc l * (l * l * L) * (W + 2) = (l ^ 3 * (W + 2)) * L := by ring
                    _ ≤ Q * Q ^ d := Nat.mul_le_mul hk3 hL_Q
                    _ = Q ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
                have hm := Nat.mul_le_mul_right (W + 2) hlen
                rw [show W + 1 + 1 = W + 2 from rfl] at hb
                have h1d : 1 ≤ Q ^ (d + 1) := Nat.pow_pos hQ_pos
                have h3Q : 3 * Q ^ (d + 1) ≤ Q ^ (d + 2) := by
                  calc 3 * Q ^ (d + 1) ≤ Q * Q ^ (d + 1) := Nat.mul_le_mul_right _ (by omega)
                    _ = Q ^ (d + 2) := by
                        rw [show d + 2 = (d + 1) + 1 from rfl, Nat.pow_succ Q (d + 1), Nat.mul_comm]
                omega
              have hyLoop : ∀ (ys : List (Fin l)) (c0 : ResKBuilder k (wphpSurplusCNF (l * l) l)),
                  (∀ v, c0.derived[idx_h v]? = some (posDNFToResK ((List.finRange m).flatMap (h v)) ++ side)) →
                  ∃ (c1 : ResKBuilder k (wphpSurplusCNF (l * l) l)) (extY : List (ResKStep (l * l * l)))
                    (idxY : Fin l → Nat),
                    c1.steps = c0.steps ++ extY ∧
                    (∀ y ∈ ys, c1.derived[idxY y]? = some (posDNFToResK ((List.finRange mid).flatMap
                      (halvingSplitLeft (halvingLiftH x h) mid hmid_le y)) ++ side')) ∧
                    extY.length ≤ ys.length * Q ^ (R + 1) ∧
                    ∀ st ∈ extY, dnfSize st.dnf ≤ M ∧ dnfPos st.dnf := by
                intro ys
                induction ys with
                | nil =>
                    intro c0 _
                    exact ⟨c0, [], fun _ => 0, (List.append_nil _).symm, (fun _ h => by cases h),
                      Nat.zero_le _, (fun _ h => by cases h)⟩
                | cons y yr ihy =>
                    intro c0 hc0_h
                    obtain ⟨bC, extC, iC, hstC, hderC, hlenC, hinvC⟩ :=
                      seg_composeBaseWithSide hk1 (by omega) (pairSq l x y) h hw hL side hside hS hsidePos
                        hM_comp c0 idx_h hc0_h
                    let leftT := posDNFToResK ((List.finRange mid).flatMap
                      (halvingSplitLeft (halvingLiftH x h) mid hmid_le y)) ++ side'
                    let stW : ResKStep (l * l * l) := .weaken iC leftT
                    have hsvW : stW.isValid k (wphpSurplusCNF (l * l) l) bC.derived = true := by
                      dsimp only [stW, ResKStep.isValid]; rw [hderC]
                      simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
                      refine ⟨seg_isKDNF_append (isKDNF_posDNFToResK _ fun s hs => by
                        obtain ⟨j, _, hsj⟩ := List.mem_flatMap.mp hs
                        have := halvingLiftH_width_le x hw y ⟨j.val, lt_of_lt_of_le j.isLt hmid_le⟩ s hsj
                        omega) hside'_k, fun term hterm => ⟨term, ?_, seg_termSubBool_self term⟩⟩
                      rcases List.mem_append.mp hterm with hft | hsd
                      · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hft
                        obtain ⟨j, _, htj⟩ := List.mem_flatMap.mp ht'
                        rcases hsplit j with hlt | ⟨j₂, hj2⟩
                        · exact List.mem_append_left side' (List.mem_map_of_mem
                            (List.mem_flatMap.mpr ⟨⟨j.val, hlt⟩, List.mem_finRange _, htj⟩))
                        · refine List.mem_append_right _ (List.mem_append_left side (List.mem_map_of_mem ?_))
                          refine List.mem_flatMap.mpr ⟨j₂, List.mem_finRange j₂,
                            List.mem_flatMap.mpr ⟨y, List.mem_finRange y, ?_⟩⟩
                          have heqj : (⟨mid + j₂.val, hm2_lt j₂⟩ : Fin m) = j := Fin.ext hj2
                          rwa [heqj]
                      · exact List.mem_append_right _ (List.mem_append_right _ hsd)
                    let rW := ResKExt.ofPush bC stW hsvW
                    have hszW : dnfSize stW.dnf ≤ M := by
                      dsimp only [stW, ResKStep.dnf, leftT]
                      have ha := pww_dnfSize_append_le
                        (posDNFToResK ((List.finRange mid).flatMap
                          (halvingSplitLeft (halvingLiftH x h) mid hmid_le y))) side'
                      have hb := dnfSize_posDNFToResK_le (W := W + 1)
                        ((List.finRange mid).flatMap (halvingSplitLeft (halvingLiftH x h) mid hmid_le y)) fun s hs => by
                        obtain ⟨j, _, hsj⟩ := List.mem_flatMap.mp hs
                        exact halvingLiftH_width_le x hw y ⟨j.val, lt_of_lt_of_le j.isLt hmid_le⟩ s hsj
                      rw [show W + 1 + 1 = W + 2 from rfl] at hb
                      have hlen : ((List.finRange mid).flatMap
                          (halvingSplitLeft (halvingLiftH x h) mid hmid_le y)).length ≤ l * (l * l * L) :=
                        le_trans (wphp_flatMap_length_le_of (List.finRange mid) _ (l * L) fun j _ =>
                          halvingLiftH_length_le x hL y _) (by
                            rw [List.length_finRange]
                            exact Nat.mul_le_mul (le_trans hmid_le hml) (Nat.mul_le_mul_right L (Nat.le_mul_self l)))
                      have hterm : l * (l * l * L) * (W + 2) ≤ Q ^ (d + 1) := by
                        have hk3 : l ^ 3 * (W + 2) ≤ Q := by
                          have : l ^ 3 * (W + 2) ≤ 32 * l ^ 3 * (k + 2) :=
                            Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide)) (by omega)
                          omega
                        calc l * (l * l * L) * (W + 2) = (l ^ 3 * (W + 2)) * L := by ring
                          _ ≤ Q * Q ^ d := Nat.mul_le_mul hk3 hL_Q
                          _ = Q ^ (d + 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]
                      have hm := Nat.mul_le_mul_right (W + 2) hlen
                      have hQd2 : Q ^ (d + 2) ≤ Q ^ (R + 1) := Nat.pow_le_pow_right hQ_pos (by omega)
                      have hQM : 3 * Q ^ (R + 1) ≤ M := by
                        calc 3 * Q ^ (R + 1) ≤ Q * Q ^ (R + 1) := Nat.mul_le_mul_right _ (by omega)
                          _ = Q ^ (R + 2) := by rw [Nat.mul_comm, ← Nat.pow_succ]
                      have h1R : 1 ≤ Q ^ (R + 1) := Nat.pow_pos hQ_pos
                      have hQd1 : Q ^ (d + 1) ≤ Q ^ (R + 1) := Nat.pow_le_pow_right hQ_pos (by omega)
                      omega
                    obtain ⟨c2, extR, idxR, hstR, hderR, hlenR, hinvR⟩ :=
                      ihy rW.builder (fun v => rW.liftIdx (seg_resK_lift hstC (hc0_h v)))
                    refine ⟨c2, extC ++ [stW] ++ extR, fun z => if z = y then rW.idx else idxR z,
                      by rw [hstR, rW.steps_eq, hstC]; dsimp only [rW, ResKExt.ofPush]; simp [List.append_assoc],
                      fun z hz => ?_, ?_, fun s hs => ?_⟩
                    · by_cases hzy : z = y
                      · subst hzy; simp only [↓reduceIte]; exact seg_resK_lift hstR rW.derived_eq
                      · simp only [hzy, ↓reduceIte]; exact hderR z ((List.mem_cons.mp hz).resolve_left hzy)
                    · simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_mul,
                        Nat.one_mul]; omega
                    · rcases List.mem_append.mp hs with h12 | h3
                      · rcases List.mem_append.mp h12 with h1' | h2'
                        · exact hinvC s h1'
                        · obtain rfl := List.mem_singleton.mp h2'
                          exact ⟨hszW, dnfPos_append (dnfPos_posDNFToResK _) hside'_pos⟩
                      · exact hinvR s h3
              obtain ⟨c1, extY, idxY, hstY, hderY, hlenY, hinvY⟩ := hyLoop (List.finRange l) cur hcur_h
              obtain ⟨bL, extL, iL, hstL, hderL, hlenL, hinvL⟩ :=
                ih (d + 1) mid (W + 1) (l * l * L) (Q ^ (d + 2))
                  (halvingSplitLeft (halvingLiftH x h) mid hmid_le)
                  (by omega) (le_trans hmid_le hml) (by omega) (by omega) hL'_Q (Nat.le_refl _)
                  (fun y j s hs => halvingLiftH_width_le x hw y ⟨j.val, lt_of_lt_of_le j.isLt hmid_le⟩ s hs)
                  (fun y j => le_trans (halvingLiftH_length_le x hL y _)
                    (Nat.mul_le_mul_right L (Nat.le_mul_self l)))
                  (halvingSplitLeft_hcw (halvingLiftH_hcw x hcw) mid hmid_le)
                  side' hside'_k hS' hside'_pos c1 idxY (fun y => hderY y (List.mem_finRange y))
              obtain ⟨fin, extR, idxR, hstR, hderR, hlenR, hinvR⟩ :=
                ihr bL (fun v => seg_resK_lift hstL (seg_resK_lift hstY (hcur_h v)))
              refine ⟨fin, extY ++ extL ++ extR, fun z => if z = x then iL else idxR z,
                by rw [hstR, hstL, hstY]; simp [List.append_assoc], fun z hz => ?_, ?_, fun s hs => ?_⟩
              · by_cases hzx : z = x
                · subst hzx; simp only [↓reduceIte]; exact seg_resK_lift hstR hderL
                · simp only [hzx, ↓reduceIte]; exact hderR z ((List.mem_cons.mp hz).resolve_left hzx)
              · simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
                rw [List.length_finRange] at hlenY; omega
              · rcases List.mem_append.mp hs with h12 | h3
                · rcases List.mem_append.mp h12 with h1' | h2'
                  · obtain ⟨hsz, hp⟩ := hinvY s h1'
                    exact ⟨hsz, dnfPos_noCompoundNeg hp, by rw [dnfPos_negWidth_zero hp]; exact Nat.zero_le _⟩
                  · exact hinvL s h2'
                · exact hinvR s h3
        obtain ⟨bX, extX, idxX, hstX, hderX, hlenX, hinvX⟩ := hxLoop (List.finRange l) b hih
        obtain ⟨bR, extR, iR, hstR, hderR, hlenR, hinvR⟩ :=
          ih (d + 1) m₂ (W + 1) (l * l * L) S (halvingRightCollapse h mid m₂ hm2_lt)
            (by omega) (le_trans hm2_le hml) (by omega) (by omega) hL'_Q
            (le_trans hS_Q (Nat.pow_le_pow_right hQ_pos (by omega)))
            (halvingRightCollapse_width_le hw mid m₂ hm2_lt)
            (halvingRightCollapse_length_le hL mid m₂ hm2_lt)
            (halvingRightCollapse_hcw hcw mid m₂ hm2_lt)
            side hside hS hsidePos bX idxX (fun x => hderX x (List.mem_finRange x))
        refine ⟨bR, extX ++ extR, iR, by rw [hstR, hstX, List.append_assoc], hderR, ?_,
          fun s hs => (List.mem_append.mp hs).elim (hinvX s) (hinvR s)⟩
        rw [List.length_append]; rw [List.length_finRange] at hlenX
        have hllQ : l * (l * Q ^ (R + 1)) ≤ Q ^ (2 * R + 2) := by
          have h1 : Q ^ (R + 2) ≤ Q ^ (2 * R + 2) := Nat.pow_le_pow_right hQ_pos (by omega)
          calc l * (l * Q ^ (R + 1)) = (l * l) * Q ^ (R + 1) := by ring
            _ ≤ Q * Q ^ (R + 1) := Nat.mul_le_mul_right _ hll_le_Q
            _ = Q ^ (R + 2) := by rw [Nat.mul_comm, ← Nat.pow_succ]
            _ ≤ Q ^ (2 * R + 2) := h1
        have hpow_ge : 1 ≤ (l + 2) ^ t := Nat.pow_pos (by omega)
        have hll_t : l * (l * Q ^ (R + 1)) ≤ (l + 2) ^ t * Q ^ (2 * R + 2) :=
          le_trans hllQ (Nat.le_mul_of_pos_left _ hpow_ge)
        have hsucc : (l + 2) ^ (t + 1) * Q ^ (2 * R + 2) =
            (l + 1) * ((l + 2) ^ t * Q ^ (2 * R + 2)) + (l + 2) ^ t * Q ^ (2 * R + 2) := by
          rw [Nat.pow_succ]; ring
        have hdist : l * (l * Q ^ (R + 1) + (l + 2) ^ t * Q ^ (2 * R + 2)) =
            l * (l * Q ^ (R + 1)) + l * ((l + 2) ^ t * Q ^ (2 * R + 2)) := by ring
        rw [hsucc]; rw [hdist] at hlenX
        have hl1 : (l + 1) * ((l + 2) ^ t * Q ^ (2 * R + 2)) =
            l * ((l + 2) ^ t * Q ^ (2 * R + 2)) + (l + 2) ^ t * Q ^ (2 * R + 2) := by ring
        omega

private theorem seg_thm31_baseInv {l k M : Nat} (hl : 2 ≤ l) (hk1 : 1 ≤ k) (hM : 2 * l + 4 ≤ M)
    (xs : List (Fin (l * l))) (b : ResKBuilder k (wphpSurplusCNF (l * l) l))
    (im : Fin (l * l) → Nat)
    (hm : ∀ u, u ∉ xs → b.derived[im u]? =
      some (posDNFToResK ((List.finRange l).flatMap (basePosDNFRel (l * l) l u)) ++ [])) :
    ∀ st ∈ (halvingBuildBaseAll hl hk1 xs b im hm).ext, dnfSize st.dnf ≤ M ∧ dnfPos st.dnf := by
  induction xs generalizing b im with
  | nil => intro st hst; simp [halvingBuildBaseAll] at hst
  | cons u rest ih =>
      intro st hst
      rw [halvingBuildBaseAll] at hst
      rcases List.mem_append.mp hst with h1 | h2
      · dsimp only [resK_basePosDNFRel_totality, ResKExt.ofPush] at h1
        obtain rfl := List.mem_singleton.mp h1
        refine ⟨?_, fun t ht => by
          obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp ht; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hlt; rfl⟩
        have hsym := (resK_basePosDNFRel_totality (m := l * l) (n := l) hk1 b u).ext_sym
        dsimp only [resK_basePosDNFRel_totality, ResKExt.ofPush, resKStepsSymbolSize] at hsym
        omega
      · exact ih _ _ _ st h2

private theorem seg_thm31_baseBuild {l k M : Nat} (hl : 2 ≤ l) (hk1 : 1 ≤ k) (hM : 2 * l + 4 ≤ M) :
    ∃ (b : ResKBuilder k (wphpSurplusCNF (l * l) l)) (ext : List (ResKStep (l * l * l)))
      (idxOut : Fin (l * l) → Nat),
      b.steps = ext ∧
      (∀ u, b.derived[idxOut u]? =
        some (posDNFToResK ((List.finRange l).flatMap (basePosDNFRel (l * l) l u)) ++ [])) ∧
      ext.length ≤ l * l ∧
      ∀ st ∈ ext, dnfSize st.dnf ≤ M ∧ dnfPos st.dnf := by
  let b0 := ResKBuilder.empty k (wphpSurplusCNF (l * l) l)
  let baseBuild := halvingBuildBaseAll hl hk1 (List.finRange (l * l)) b0
    (fun _ => 0) (fun u hu => absurd (List.mem_finRange u) hu)
  refine ⟨baseBuild.builder, baseBuild.ext, baseBuild.idxOut, ?_, baseBuild.prop, ?_, ?_⟩
  · have hb0_nil : b0.steps = [] := rfl
    rw [baseBuild.steps_eq, hb0_nil, List.nil_append]
  · simpa [List.length_finRange] using baseBuild.ext_len
  · exact seg_thm31_baseInv hl hk1 hM (List.finRange (l * l)) b0
      (fun _ => 0) (fun u hu => absurd (List.mem_finRange u) hu)

private theorem seg_thm31_builtInv {l k M : Nat} (hl : 2 ≤ l) (hk1 : 1 ≤ k)
    {mid m₂ : Nat} (hmid : mid ≤ l) (hm2_lt : ∀ j : Fin m₂, mid + j.val < l)
    (hsplit : ∀ j : Fin l, j.val < mid ∨ ∃ j₂ : Fin m₂, mid + j₂.val = j.val)
    (baseH : Fin l → Fin l → Fin l → PosDNF (l * l * l))
    (hbaseH : ∀ x y j, baseH x y j = basePosDNFRel (l * l) l (pairSq l x y) j)
    (rootRight : Fin l → Fin m₂ → PosDNF (l * l * l))
    (hrr : ∀ x j, rootRight x j = (List.finRange l).flatMap fun y => baseH x y ⟨mid + j.val, hm2_lt j⟩)
    (x : Fin l) (side' : ResKDNF (l * l * l))
    (hside'_eq : side' = posDNFToResK ((List.finRange m₂).flatMap (rootRight x)) ++ [])
    (hside'_k : isKDNF k side' = true) (hside'_pos : dnfPos side')
    (hS' : dnfSize side' ≤ l * l * 3 + 4) (hM : 2 * l + (l * l * 3 + 4) + 2 ≤ M)
    (idxBase : Fin (l * l) → Nat)
    (ys : List (Fin l)) (b0' : ResKBuilder k (wphpSurplusCNF (l * l) l))
    (hb0' : ∀ u, b0'.derived[idxBase u]? =
      some (posDNFToResK ((List.finRange l).flatMap (basePosDNFRel (l * l) l u)) ++ []))
    (im : Fin l → Nat)
    (him : ∀ y, y ∉ ys → b0'.derived[im y]? =
      some (posDNFToResK ((List.finRange mid).flatMap (halvingSplitLeft (baseH x) mid hmid y)) ++ side')) :
    ∀ st ∈ (halvingBuildRootY hl hk1 hmid hm2_lt hsplit baseH hbaseH rootRight hrr x
      side' hside'_eq hside'_k hS' idxBase ys b0' hb0' im him).ext,
      dnfSize st.dnf ≤ M ∧ dnfPos st.dnf := by
  induction ys generalizing b0' hb0' im with
  | nil => intro st hst; simp [halvingBuildRootY] at hst
  | cons y yr ihy =>
      intro st hst
      rw [halvingBuildRootY] at hst
      rcases List.mem_append.mp hst with h1 | h2
      · dsimp only [ResKExt.relax, ResKExt.ofPush] at h1
        obtain rfl := List.mem_singleton.mp h1
        refine ⟨?_, dnfPos_append (dnfPos_posDNFToResK _) hside'_pos⟩
        change dnfSize (posDNFToResK ((List.finRange mid).flatMap
          (halvingSplitLeft (baseH x) mid hmid y)) ++ side') ≤ M
        have ha := pww_dnfSize_append_le
          (posDNFToResK ((List.finRange mid).flatMap (halvingSplitLeft (baseH x) mid hmid y))) side'
        have hb := dnfSize_posDNFToResK_le (W := 1)
          ((List.finRange mid).flatMap (halvingSplitLeft (baseH x) mid hmid y)) fun s hs => by
          obtain ⟨j, _, hsj⟩ := List.mem_flatMap.mp hs
          dsimp only [halvingSplitLeft] at hsj; rw [hbaseH] at hsj
          obtain rfl := List.mem_singleton.mp hsj; exact Nat.le_refl 1
        have hlen : ((List.finRange mid).flatMap (halvingSplitLeft (baseH x) mid hmid y)).length ≤ l :=
          le_trans (wphp_flatMap_length_le_of (List.finRange mid) _ 1 fun j _ => by
              dsimp only [halvingSplitLeft]; rw [hbaseH]; exact Nat.le_refl 1)
            (by rw [List.length_finRange, Nat.mul_one]; exact hmid)
        omega
      · exact ihy _ _ _ _ st h2

private theorem seg_thm31_rootX {l : Nat} (hl : 2 ≤ l)
    (mid m₂ : Nat) (hmid : mid ≤ l) (hm2_le : m₂ ≤ l)
    (hm2_lt : ∀ j : Fin m₂, mid + j.val < l)
    (hsplit : ∀ j : Fin l, j.val < mid ∨ ∃ j₂ : Fin m₂, mid + j₂.val = j.val)
    (hmid_pow : mid ≤ 2 ^ (ceilLog2 l - 1))
    (idxBase : Fin (l * l) → Nat) :
    let R := ceilLog2 l
    let k := R + 2
    let Q := 2 ^ (5 * R + 8)
    let M := Q ^ (R + 2)
    let baseH : Fin l → Fin l → Fin l → PosDNF (l * l * l) :=
      fun x y j => basePosDNFRel (l * l) l (pairSq l x y) j
    let rootRight : Fin l → Fin m₂ → PosDNF (l * l * l) :=
      fun x j => (List.finRange l).flatMap fun y => baseH x y ⟨mid + j.val, hm2_lt j⟩
    ∀ (xs : List (Fin l)) (cur : ResKBuilder k (wphpSurplusCNF (l * l) l)),
      (∀ u, cur.derived[idxBase u]? =
        some (posDNFToResK ((List.finRange l).flatMap (basePosDNFRel (l * l) l u)) ++ [])) →
      ∃ (fin : ResKBuilder k (wphpSurplusCNF (l * l) l)) (ext : List (ResKStep (l * l * l)))
        (idxOut : Fin l → Nat),
        fin.steps = cur.steps ++ ext ∧
        (∀ x ∈ xs, fin.derived[idxOut x]? =
          some (posDNFToResK ((List.finRange m₂).flatMap (rootRight x)) ++ [])) ∧
        ext.length ≤ xs.length * (l + (l + 2) ^ (R - 1) * Q ^ (2 * R + 2)) ∧
        ∀ st ∈ ext, dnfSize st.dnf ≤ M ∧ noCompoundNegDNF st.dnf = true ∧ negWidthDNF st.dnf ≤ k := by
  intro R k Q M baseH rootRight xs
  have hR : 1 ≤ R := by
    by_contra h0; have hR0 : R = 0 := by omega
    have hle := le_two_pow_ceilLog2 l (by omega); dsimp only [R] at hR0; rw [hR0, Nat.pow_zero] at hle; omega
  have hlR : l ≤ 2 ^ R := le_two_pow_ceilLog2 l (by omega)
  have hk1 : 1 ≤ k := by omega
  have hQ_pos : 1 ≤ Q := Nat.one_le_two_pow
  have hllQ : l * l * 3 + l * 2 + 6 ≤ Q := by
    have hll : l * l ≤ 2 ^ (2 * R) := by
      calc l * l ≤ 2 ^ R * 2 ^ R := Nat.mul_le_mul hlR hlR
        _ = 2 ^ (2 * R) := by rw [← Nat.pow_add, Nat.two_mul]
    have hl2 : l * 2 ≤ 2 ^ (2 * R) := le_trans (by rw [Nat.pow_succ]; omega : l * 2 ≤ 2 ^ (R + 1))
      (Nat.pow_le_pow_right (by decide) (by omega))
    have h6 : 6 ≤ 2 * 2 ^ (2 * R) := by
      have : 4 ≤ 2 ^ (2 * R) := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    have h8 : 8 * 2 ^ (2 * R) ≤ 2 ^ (5 * R + 8) := by
      calc 8 * 2 ^ (2 * R) = 2 ^ 3 * 2 ^ (2 * R) := rfl
        _ = 2 ^ (2 * R + 3) := by rw [← Nat.pow_add]; congr 1; omega
        _ ≤ 2 ^ (5 * R + 8) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hQM : Q ≤ M := by
    calc Q = Q ^ 1 := (Nat.pow_one Q).symm
      _ ≤ Q ^ (R + 2) := Nat.pow_le_pow_right hQ_pos (by omega)
  have hQ2 : Q ≤ Q ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self Q
  induction xs with
  | nil =>
      intro cur _
      exact ⟨cur, [], fun _ => 0, (List.append_nil _).symm, (fun _ h => by cases h),
        Nat.zero_le _, (fun _ h => by cases h)⟩
  | cons x rest ihx =>
      intro cur hbase
      let side' : ResKDNF (l * l * l) := posDNFToResK ((List.finRange m₂).flatMap (rootRight x)) ++ []
      have hside'_k : isKDNF k side' = true :=
        seg_isKDNF_append (isKDNF_posDNFToResK _ fun s hs => by
          obtain ⟨j, _, hsj⟩ := List.mem_flatMap.mp hs
          obtain ⟨y, _, hsy⟩ := List.mem_flatMap.mp hsj
          obtain rfl := List.mem_singleton.mp hsy; exact hk1) (by rfl)
      have hside'_pos : dnfPos side' := dnfPos_append (dnfPos_posDNFToResK _) dnfPos_nil
      have hS' : dnfSize side' ≤ l * l * 3 + 4 := by
        dsimp only [side']; rw [List.append_nil]
        have hb := dnfSize_posDNFToResK_le (W := 1) ((List.finRange m₂).flatMap (rootRight x)) fun s hs => by
          obtain ⟨j, _, hsj⟩ := List.mem_flatMap.mp hs
          obtain ⟨y, _, hsy⟩ := List.mem_flatMap.mp hsj
          obtain rfl := List.mem_singleton.mp hsy; exact Nat.le_refl 1
        have hlen : ((List.finRange m₂).flatMap (rootRight x)).length ≤ l * l :=
          le_trans (wphp_flatMap_length_le_of (List.finRange m₂) _ l fun j _ =>
            le_trans (wphp_flatMap_length_le_of (List.finRange l) _ 1 fun _ _ => Nat.le_refl 1)
              (by rw [List.length_finRange, Nat.mul_one]))
            (by rw [List.length_finRange]; exact Nat.mul_le_mul_right l hm2_le)
        omega
      let built := halvingBuildRootY hl hk1 hmid hm2_lt hsplit baseH (fun _ _ _ => rfl)
        rootRight (fun _ _ => rfl) x side' rfl hside'_k hS' idxBase
        (List.finRange l) cur hbase (fun _ => 0) (fun y hy => absurd (List.mem_finRange y) hy)
      have hbuiltInv : ∀ st ∈ built.ext, dnfSize st.dnf ≤ M ∧ dnfPos st.dnf :=
        seg_thm31_builtInv hl hk1 hmid hm2_lt hsplit baseH (fun _ _ _ => rfl) rootRight (fun _ _ => rfl)
          x side' rfl hside'_k hside'_pos hS' (by omega) idxBase (List.finRange l) cur hbase
          (fun _ => 0) (fun y hy => absurd (List.mem_finRange y) hy)
      have hcwLeft : HasConflictWitness (halvingSplitLeft (baseH x) mid hmid) := by
        intro y₁ y₂ hy j t₁ ht₁ t₂ ht₂
        dsimp only [halvingSplitLeft, baseH] at ht₁ ht₂
        obtain rfl := List.mem_singleton.mp ht₁; obtain rfl := List.mem_singleton.mp ht₂
        exact ⟨pairSq l x y₁, pairSq l x y₂, ⟨j.val, lt_of_lt_of_le j.isLt hmid⟩,
          fun heq => hy (pairSq_inj heq).2, List.mem_cons_self, List.mem_cons_self⟩
      obtain ⟨bL, extL, iL, hstL, hderL, hlenL, hinvL⟩ :=
        seg_solveHalving hl (R - 1) 1 mid 1 1 (Q ^ 2)
          (halvingSplitLeft (baseH x) mid hmid) (by omega) hmid hmid_pow (by omega)
          (by rw [Nat.pow_one]; exact hQ_pos) (Nat.le_refl _)
          (fun y j s hs => by
            dsimp only [halvingSplitLeft, baseH] at hs; obtain rfl := List.mem_singleton.mp hs; exact Nat.le_refl 1)
          (fun _ _ => Nat.le_refl 1) hcwLeft side' hside'_k (by omega) hside'_pos
          built.builder built.idxOut built.prop.2
      obtain ⟨fin, extR, idxR, hstR, hderR, hlenR, hinvR⟩ :=
        ihx bL (fun u => seg_resK_lift hstL (built.prop.1 u))
      refine ⟨fin, built.ext ++ extL ++ extR, fun z => if z = x then iL else idxR z,
        by rw [hstR, hstL, built.steps_eq]; simp [List.append_assoc], fun z hz => ?_, ?_, fun s hs => ?_⟩
      · by_cases hzx : z = x
        · subst hzx; simp only [↓reduceIte]; exact seg_resK_lift hstR hderL
        · simp only [hzx, ↓reduceIte]; exact hderR z ((List.mem_cons.mp hz).resolve_left hzx)
      · simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
        have hb1 : built.ext.length ≤ l := by simpa [List.length_finRange] using built.ext_len
        change extL.length ≤ (l + 2) ^ (R - 1) * Q ^ (2 * R + 2) at hlenL
        omega
      · rcases List.mem_append.mp hs with h12 | h3
        · rcases List.mem_append.mp h12 with h1' | h2'
          · obtain ⟨hsz, hp⟩ := hbuiltInv s h1'
            exact ⟨hsz, dnfPos_noCompoundNeg hp, by rw [dnfPos_negWidth_zero hp]; exact Nat.zero_le _⟩
          · exact hinvL s h2'
        · exact hinvR s h3

private theorem seg_thm31_exp_bound (R : Nat) :
    (R + 1) * R + (5 * R + 8) * (3 * R + 4) ≤ 26 * (R + 2) ^ 2 := by
  have h1 : (R + 1) * R + (5 * R + 8) * (3 * R + 4) = 16 * (R * R) + 45 * R + 32 := by ring
  have h2 : 26 * (R + 2) ^ 2 = 26 * (R * R) + 104 * R + 104 := by ring
  omega

private theorem seg_thm31_final_arith (l R L : Nat) (hl2 : l + 2 ≤ 2 ^ (R + 1))
    (hL : L ≤ (l + 2) ^ R * (2 ^ (5 * R + 8)) ^ (2 * R + 2)) :
    L * (2 ^ (5 * R + 8)) ^ (R + 2) ≤ 2 ^ (26 * (R + 2) ^ 2) := by
  have h1 : L * (2 ^ (5 * R + 8)) ^ (R + 2) ≤
      ((l + 2) ^ R * (2 ^ (5 * R + 8)) ^ (2 * R + 2)) * (2 ^ (5 * R + 8)) ^ (R + 2) :=
    Nat.mul_le_mul_right _ hL
  have h2 : ((l + 2) ^ R * (2 ^ (5 * R + 8)) ^ (2 * R + 2)) * (2 ^ (5 * R + 8)) ^ (R + 2) =
      (l + 2) ^ R * (2 ^ (5 * R + 8)) ^ (3 * R + 4) := by
    rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  have h3 : (l + 2) ^ R * (2 ^ (5 * R + 8)) ^ (3 * R + 4) ≤
      (2 ^ (R + 1)) ^ R * (2 ^ (5 * R + 8)) ^ (3 * R + 4) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hl2 R)
  have h4 : (2 ^ (R + 1)) ^ R * (2 ^ (5 * R + 8)) ^ (3 * R + 4) =
      2 ^ ((R + 1) * R + (5 * R + 8) * (3 * R + 4)) := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
  have h5 : 2 ^ ((R + 1) * R + (5 * R + 8) * (3 * R + 4)) ≤ 2 ^ (26 * (R + 2) ^ 2) :=
    Nat.pow_le_pow_right (by decide) (seg_thm31_exp_bound R)
  exact le_trans h1 (le_trans (Nat.le_of_eq h2) (le_trans h3 (le_trans (Nat.le_of_eq h4) h5)))

/-- **Segerlind Appendix C Theorem 31 (`WPHP^{l²}_l` in `NoCompoundNeg` `Res(⌈log₂ l⌉ + 2)`):**
For every `l ≥ 2`, `wphpSurplusCNF (l * l) l` has a `Res(⌈log₂ l⌉ + 2)` refutation `π` with
no compound negative terms (`NoCompoundNeg π`), negative width at most `ceilLog2 l + 2`
(`NegWidthLe (ceilLog2 l + 2) π`), and quasipolynomial symbol size
`π.symbolSize ≤ 2 ^ (26 * (ceilLog2 l + 2) ^ 2)`. -/
theorem segerlind_thm31_wphpSq_resLog_noCompoundNeg (l : Nat) (hl : 2 ≤ l) :
    ∃ π : ResKProof (ceilLog2 l + 2) (wphpSurplusCNF (l * l) l),
      NoCompoundNeg π ∧
      NegWidthLe (ceilLog2 l + 2) π ∧
      π.symbolSize ≤ 2 ^ (26 * (ceilLog2 l + 2) ^ 2) := by
  let R := ceilLog2 l
  let k := R + 2
  let Q := 2 ^ (5 * R + 8)
  let M := Q ^ (R + 2)
  have hR : 1 ≤ R := by
    by_contra h0; have hR0 : R = 0 := by omega
    have hle := le_two_pow_ceilLog2 l (by omega); dsimp only [R] at hR0; rw [hR0, Nat.pow_zero] at hle; omega
  have hlR : l ≤ 2 ^ R := le_two_pow_ceilLog2 l (by omega)
  have hk1 : 1 ≤ k := by omega
  have hQ_pos : 1 ≤ Q := Nat.one_le_two_pow
  have hllQ : l * l * 3 + l * 2 + 6 ≤ Q := by
    have hll : l * l ≤ 2 ^ (2 * R) := by
      calc l * l ≤ 2 ^ R * 2 ^ R := Nat.mul_le_mul hlR hlR
        _ = 2 ^ (2 * R) := by rw [← Nat.pow_add, Nat.two_mul]
    have hl2 : l * 2 ≤ 2 ^ (2 * R) := le_trans (by rw [Nat.pow_succ]; omega : l * 2 ≤ 2 ^ (R + 1))
      (Nat.pow_le_pow_right (by decide) (by omega))
    have h6 : 6 ≤ 2 * 2 ^ (2 * R) := by
      have : 4 ≤ 2 ^ (2 * R) := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    have h8 : 8 * 2 ^ (2 * R) ≤ 2 ^ (5 * R + 8) := by
      calc 8 * 2 ^ (2 * R) = 2 ^ 3 * 2 ^ (2 * R) := rfl
        _ = 2 ^ (2 * R + 3) := by rw [← Nat.pow_add]; congr 1; omega
        _ ≤ 2 ^ (5 * R + 8) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hQM : Q ≤ M := by
    calc Q = Q ^ 1 := (Nat.pow_one Q).symm
      _ ≤ Q ^ (R + 2) := Nat.pow_le_pow_right hQ_pos (by omega)
  obtain ⟨baseB, baseExt, baseIdx, hbaseSteps, hbaseProp, hbaseLen, hbaseInv⟩ :=
    seg_thm31_baseBuild (k := k) (M := M) hl hk1 (by omega)
  let mid := l / 2
  let m₂ := l - mid
  have hpow2 : l ≤ 2 ^ (R - 1) + 2 ^ (R - 1) := by
    have : R = (R - 1) + 1 := by omega
    rw [this, Nat.pow_succ] at hlR; omega
  have hmid : mid ≤ l := Nat.div_le_self l 2
  have hmid_pow : mid ≤ 2 ^ (ceilLog2 l - 1) := by
    dsimp only [mid, R] at hpow2 ⊢; omega
  have hm2_le : m₂ ≤ l := by omega
  have hm2_lt : ∀ j : Fin m₂, mid + j.val < l := fun j => by have := j.isLt; omega
  have hsplit : ∀ j : Fin l, j.val < mid ∨ ∃ j₂ : Fin m₂, mid + j₂.val = j.val := fun j => by
    by_cases hlt : j.val < mid
    · exact Or.inl hlt
    · exact Or.inr ⟨⟨j.val - mid, by have := j.isLt; omega⟩, by dsimp only; omega⟩
  let baseH : Fin l → Fin l → Fin l → PosDNF (l * l * l) :=
    fun x y j => basePosDNFRel (l * l) l (pairSq l x y) j
  let rootRight : Fin l → Fin m₂ → PosDNF (l * l * l) :=
    fun x j => (List.finRange l).flatMap fun y => baseH x y ⟨mid + j.val, hm2_lt j⟩
  obtain ⟨bX, extX, idxX, hstX, hderX, hlenX, hinvX⟩ :=
    seg_thm31_rootX hl mid m₂ hmid hm2_le hm2_lt hsplit hmid_pow baseIdx
      (List.finRange l) baseB hbaseProp
  have hcwRight : HasConflictWitness rootRight := by
    intro x₁ x₂ hx j t₁ ht₁ t₂ ht₂
    dsimp only [rootRight, baseH] at ht₁ ht₂
    obtain ⟨y₁, _, hsy1⟩ := List.mem_flatMap.mp ht₁; obtain ⟨y₂, _, hsy2⟩ := List.mem_flatMap.mp ht₂
    obtain rfl := List.mem_singleton.mp hsy1; obtain rfl := List.mem_singleton.mp hsy2
    exact ⟨pairSq l x₁ y₁, pairSq l x₂ y₂, ⟨mid + j.val, hm2_lt j⟩,
      fun heq => hx (pairSq_inj heq).1, List.mem_cons_self, List.mem_cons_self⟩
  have hl_le_Q : l ≤ Q := le_trans hlR (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨bR, extR, iR, hstR, hderR, hlenR, hinvR⟩ :=
    seg_solveHalving hl (R - 1) 1 m₂ 1 l 1 rootRight (by omega) hm2_le (by omega) (by omega)
      (by rw [Nat.pow_one]; exact hl_le_Q) (Nat.pow_pos hQ_pos)
      (fun x j s hs => by
        dsimp only [rootRight, baseH] at hs; obtain ⟨_, _, hsy⟩ := List.mem_flatMap.mp hs
        obtain rfl := List.mem_singleton.mp hsy; exact Nat.le_refl 1)
      (fun _ _ => le_trans (wphp_flatMap_length_le_of (List.finRange l) _ 1 fun _ _ => Nat.le_refl 1)
        (by rw [List.length_finRange, Nat.mul_one]))
      hcwRight [] (by rfl) (by simp [dnfSize]) dnfPos_nil bX idxX (fun x => hderX x (List.mem_finRange x))
  let stEnd : ResKStep (l * l * l) := .weaken iR []
  have hsvEnd : stEnd.isValid k (wphpSurplusCNF (l * l) l) bR.derived = true := by
    dsimp only [stEnd, ResKStep.isValid]; rw [hderR]; rfl
  let finP := bR.push stEnd hsvEnd
  have hne : finP.1.1.steps ≠ [] := by
    rw [finP.2.1]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hlast : (finP.1.1.steps.getLast hne).dnf = [] := by
    rw [List.getLast_eq_getElem]
    simp only [finP.2.1, List.length_append, List.length_singleton, Nat.add_sub_cancel]
    rw [List.getElem_append_right (by omega)]; simp [stEnd, ResKStep.dnf]
  have hallSteps : ∀ st ∈ finP.1.1.steps,
      dnfSize st.dnf ≤ M ∧ noCompoundNegDNF st.dnf = true ∧ negWidthDNF st.dnf ≤ k := by
    intro st hst
    rw [finP.2.1, hstR, hstX, hbaseSteps] at hst
    rcases List.mem_append.mp hst with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · obtain ⟨hsz, hp⟩ := hbaseInv st h1
          exact ⟨hsz, dnfPos_noCompoundNeg hp, by rw [dnfPos_negWidth_zero hp]; exact Nat.zero_le _⟩
        · exact hinvX st h2
      · exact hinvR st h3
    · obtain rfl := List.mem_singleton.mp h4
      exact ⟨by have : 1 ≤ M := Nat.pow_pos hQ_pos; exact this, rfl, Nat.zero_le _⟩
  refine ⟨finP.1.1.toProof hne hlast, fun st hst => (hallSteps st hst).2.1,
    fun st hst => (hallSteps st hst).2.2, ?_⟩
  have hsym := seg_resKStepsSymbolSize_le_mul finP.1.1.steps (fun st hst => (hallSteps st hst).1)
  have htotLen : finP.1.1.steps.length + 1 ≤ (l + 2) ^ R * Q ^ (2 * R + 2) := by
    rw [finP.2.1, hstR, hstX, hbaseSteps, List.length_append, List.length_append, List.length_append,
      List.length_singleton]
    rw [List.length_finRange] at hlenX
    have hsm : l * l + l * l + 2 ≤ Q ^ (2 * R + 2) := by
      have : Q ≤ Q ^ (2 * R + 2) := by
        calc Q = Q ^ 1 := (Nat.pow_one Q).symm
          _ ≤ Q ^ (2 * R + 2) := Nat.pow_le_pow_right hQ_pos (by omega)
      omega
    have hpow_ge : 1 ≤ (l + 2) ^ (R - 1) := Nat.pow_pos (by omega)
    have hsm' : l * l + l * l + 2 ≤ (l + 2) ^ (R - 1) * Q ^ (2 * R + 2) :=
      le_trans hsm (Nat.le_mul_of_pos_left _ hpow_ge)
    have hpowR : (l + 2) ^ R * Q ^ (2 * R + 2) =
        l * ((l + 2) ^ (R - 1) * Q ^ (2 * R + 2)) +
        (l + 2) ^ (R - 1) * Q ^ (2 * R + 2) +
        (l + 2) ^ (R - 1) * Q ^ (2 * R + 2) := by
      have hR1 : R = (R - 1) + 1 := by omega
      have hp : (l + 2) ^ R = (l + 2) ^ (R - 1) * (l + 2) := by
        conv_lhs => rw [hR1]; rw [Nat.pow_succ]
      rw [hp]
      generalize (l + 2) ^ (R - 1) = A
      generalize Q ^ (2 * R + 2) = B
      ring
    have hdist : l * (l + (l + 2) ^ (R - 1) * Q ^ (2 * R + 2)) =
        l * l + l * ((l + 2) ^ (R - 1) * Q ^ (2 * R + 2)) :=
      Nat.mul_add l l ((l + 2) ^ (R - 1) * Q ^ (2 * R + 2))
    change extR.length ≤ (l + 2) ^ (R - 1) * Q ^ (2 * R + 2) at hlenR
    rw [hpowR]; rw [hdist] at hlenX; omega
  have hl2_pow : l + 2 ≤ 2 ^ (R + 1) := by
    have : 2 ≤ 2 ^ R := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hR)
    rw [Nat.pow_succ]; omega
  dsimp only [ResKProof.symbolSize, ResKBuilder.toProof]
  have h1M : 1 ≤ M := Nat.pow_pos hQ_pos
  have hstep1 : resKStepsSymbolSize finP.1.1.steps + 1 ≤ (finP.1.1.steps.length + 1) * M := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  exact le_trans hstep1 (seg_thm31_final_arith l R (finP.1.1.steps.length + 1) hl2_pow htotLen)

/-!
## Section 2: Generalized Weak Clique–Coloring, Monotone Interpolation LB, & Separation 2

We define the generalized weak Clique–Coloring split CNF `weakCliqColSplitCNF n m l` encoding
an `m`-clique (`q_{a, u}`, `A`-half) and an `l`-coloring (`r_{u, c}`, `B`-half) on a shared
`n`-vertex graph (`z_{u, v}`, positive-only in `A` and negative-only in `B`), with parameters
`l = t ^ 2`, `m = t ^ 4`, `n = 256 * t ^ 11`.
1. **Arbitrary-Order `OBDD(∧, ∃)` Lower Bound (`permWeakCliqCol_obddProj_exp_lb`):**
   Applying Segerlind's Reordering Lemma 14 (`segerlind_reordering_lemma14_obddProj`), Krajíček's
   monotone feasible interpolation (`obddProj_monotone_feasible_interpolation`), and a generalized
   Razborov–Alon–Boppana monotone circuit lower bound (`razborov_alon_boppana_weakCliqCol_exp_bound`),
   every arbitrary-order `OBDD(∧, ∃)` refutation of `sep2PermWeakCliqColCNF t ht` has size
   `≥ 2 ^ (t / 4 - 1)`.
2. **Quasipolynomial `Res(O(log N))` Upper Bound (`permWeakCliqCol_resLog_quasipoly`):**
   Substituting `p_{a, c} ↦ ⋁_{u < n} (q_{a, u} ∧ r_{u, c})` into `segerlind_thm31_wphpSq_resLog_noCompoundNeg`
   via `segerlind_lemma8_subst_resK`, lifting through `segerlind_cor9_orify_resK` and
   `segerlind_lemma12_permBlowup_resK`, and embedding into `resLogNCNFSystem` via `resK_embed_le`
   yields a `Res(O(log N))` refutation of quasipolynomial size `2 ^ (O((log t) ^ 2))`.
3. **Unconditional Separations:**
   `obddAnyOrderProj_cannot_qp_simulate_resLogN : ¬ QPSimulates obddAnyOrderProjCNFSystem resLogNCNFSystem`,
   `obddAnyOrderProj_cannot_p_simulate_resLogN : ¬ PSimulates obddAnyOrderProjCNFSystem resLogNCNFSystem`,
   and `segerlind08_obdd_vs_resLogN_grand_synthesis`.
-/

/-- Private clique-slot variable index `q_{a, u}` in `Fin (m * n)` (`a : Fin m`, `u : Fin n`). -/
def wccCliqueSlot (n m : Nat) (a : Fin m) (u : Fin n) : Fin (m * n) :=
  ⟨a.val * n + u.val, by
    have ha := a.isLt; have hu := u.isLt
    calc a.val * n + u.val < a.val * n + n := Nat.add_lt_add_left hu _
      _ = (a.val + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ m * n := Nat.mul_le_mul_right n ha⟩

/-- Private color-slot variable index `r_{u, c}` in `Fin (n * l)` (`u : Fin n`, `c : Fin l`). -/
def wccColorSlot (n l : Nat) (u : Fin n) (c : Fin l) : Fin (n * l) :=
  ⟨u.val * l + c.val, by
    have hu := u.isLt; have hc := c.isLt
    calc u.val * l + c.val < u.val * l + l := Nat.add_lt_add_left hc _
      _ = (u.val + 1) * l := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ n * l := Nat.mul_le_mul_right l hu⟩

/-- Clique-slot variable `q_{a, u}` in the combined `SplitCNF (m * n) (n * l) (n * n)` space. -/
def wccQVar (n m l : Nat) (a : Fin m) (u : Fin n) : Fin (m * n + n * l + n * n) :=
  splitVarX (m * n) (n * l) (n * n) (wccCliqueSlot n m a u)

/-- Color-slot variable `r_{u, c}` in the combined `SplitCNF (m * n) (n * l) (n * n)` space. -/
def wccRVar (n m l : Nat) (u : Fin n) (c : Fin l) : Fin (m * n + n * l + n * n) :=
  splitVarY (m * n) (n * l) (n * n) (wccColorSlot n l u c)

/-- Shared edge variable `z_{u, v}` in the combined `SplitCNF (m * n) (n * l) (n * n)` space. -/
def wccZVar (n m l : Nat) (u v : Fin n) : Fin (m * n + n * l + n * n) :=
  splitVarZ (m * n) (n * l) (n * n) (edgeVar n u v)

/-- Clique-totality clauses `A1`: for each `a < m`, `⋁_{u < n} q_{a, u}`. -/
def wccClausesA1 (n m l : Nat) : CNF (m * n + n * l + n * n) :=
  (List.finRange m).map fun a => (List.finRange n).map fun u => ⟨wccQVar n m l a u, true⟩

/-- Clique-distinctness clauses `A2`: for `a < b < m` and `u < n`, `¬q_{a, u} ∨ ¬q_{b, u}`. -/
def wccClausesA2 (n m l : Nat) : CNF (m * n + n * l + n * n) :=
  (List.finRange m).flatMap fun a =>
    (List.finRange m).flatMap fun b =>
      if a.val < b.val then
        (List.finRange n).map fun u => [⟨wccQVar n m l a u, false⟩, ⟨wccQVar n m l b u, false⟩]
      else []

/-- Clique-edge clauses `A3`: for `a < b < m` and `u ≠ v`, `¬q_{a, u} ∨ ¬q_{b, v} ∨ z_{u, v}`. -/
def wccClausesA3 (n m l : Nat) : CNF (m * n + n * l + n * n) :=
  (List.finRange m).flatMap fun a =>
    (List.finRange m).flatMap fun b =>
      if a.val < b.val then
        (List.finRange n).flatMap fun u =>
          (List.finRange n).flatMap fun v =>
            if u ≠ v then
              [[⟨wccQVar n m l a u, false⟩, ⟨wccQVar n m l b v, false⟩, ⟨wccZVar n m l u v, true⟩]]
            else []
      else []

/-- Coloring-totality clauses `B1`: for each `u < n`, `⋁_{c < l} r_{u, c}`. -/
def wccClausesB1 (n m l : Nat) : CNF (m * n + n * l + n * n) :=
  (List.finRange n).map fun u => (List.finRange l).map fun c => ⟨wccRVar n m l u c, true⟩

/-- Proper-coloring clauses `B2`: for `u ≠ v` and `c < l`, `¬r_{u, c} ∨ ¬r_{v, c} ∨ ¬z_{u, v}`. -/
def wccClausesB2 (n m l : Nat) : CNF (m * n + n * l + n * n) :=
  (List.finRange n).flatMap fun u =>
    (List.finRange n).flatMap fun v =>
      if u ≠ v then
        (List.finRange l).map fun c =>
          [⟨wccRVar n m l u c, false⟩, ⟨wccRVar n m l v c, false⟩, ⟨wccZVar n m l u v, false⟩]
      else []

private theorem wcc_isVarY_X {nA nB nZ : Nat} (i : Fin nA) :
    isVarY nA nB nZ (splitVarX nA nB nZ i) = false := by
  dsimp only [isVarY, splitVarX]; rw [decide_eq_false (by omega), Bool.false_and]
private theorem wcc_isVarY_Z {nA nB nZ : Nat} (k : Fin nZ) :
    isVarY nA nB nZ (splitVarZ nA nB nZ k) = false := by
  dsimp only [isVarY, splitVarZ]
  rw [decide_eq_false (by omega : ¬ (nA + nB + k.val < nA + nB)), Bool.and_false]
private theorem wcc_isVarX_Y {nA nB nZ : Nat} (j : Fin nB) :
    isVarX nA nB nZ (splitVarY nA nB nZ j) = false := by
  dsimp only [isVarX, splitVarY]; exact decide_eq_false (by omega)
private theorem wcc_isVarX_Z {nA nB nZ : Nat} (k : Fin nZ) :
    isVarX nA nB nZ (splitVarZ nA nB nZ k) = false := by
  dsimp only [isVarX, splitVarZ]; exact decide_eq_false (by omega)
private theorem wcc_isVarZ_X {nA nB nZ : Nat} (i : Fin nA) :
    isVarZ nA nB nZ (splitVarX nA nB nZ i) = false := by
  dsimp only [isVarZ, splitVarX]; exact decide_eq_false (by omega)
private theorem wcc_isVarZ_Y {nA nB nZ : Nat} (j : Fin nB) :
    isVarZ nA nB nZ (splitVarY nA nB nZ j) = false := by
  dsimp only [isVarZ, splitVarY]; exact decide_eq_false (by omega)

/-- Generalized weak Clique–Coloring split CNF `A(x, z) ∧ B(y, z)` encoding an `m`-clique and an
`l`-coloring on a shared `n`-vertex graph, with `z` positive-only in `A` and negative-only in `B`. -/
def weakCliqColSplitCNF (n m l : Nat) : SplitCNF (m * n) (n * l) (n * n) where
  clausesA := wccClausesA1 n m l ++ wccClausesA2 n m l ++ wccClausesA3 n m l
  clausesB := wccClausesB1 n m l ++ wccClausesB2 n m l
  onlyXZ := by
    intro c hc
    rcases List.mem_append.mp hc with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h1
        simp [isAClause, wccQVar, wcc_isVarY_X]
      · simp only [wccClausesA2, List.mem_flatMap] at h2
        obtain ⟨a, _, b, _, hmem⟩ := h2
        split_ifs at hmem with hab
        · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hmem
          simp [isAClause, wccQVar, wcc_isVarY_X]
        · cases hmem
    · simp only [wccClausesA3, List.mem_flatMap] at h3
      obtain ⟨a, _, b, _, hmem1⟩ := h3
      split_ifs at hmem1 with hab
      · simp only [List.mem_flatMap] at hmem1
        obtain ⟨u, _, v, _, hmem2⟩ := hmem1
        split_ifs at hmem2 with huv
        · obtain rfl := List.mem_singleton.mp hmem2
          simp [isAClause, wccQVar, wccZVar, wcc_isVarY_X, wcc_isVarY_Z]
        · cases hmem2
      · cases hmem1
  onlyYZ := by
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
      simp [isBClause, wccRVar, wcc_isVarX_Y]
    · simp only [wccClausesB2, List.mem_flatMap] at h2
      obtain ⟨u, _, v, _, hmem⟩ := h2
      split_ifs at hmem with huv
      · obtain ⟨col, _, rfl⟩ := List.mem_map.mp hmem
        simp [isBClause, wccRVar, wccZVar, wcc_isVarX_Y, wcc_isVarX_Z]
      · cases hmem

/-- Every shared edge variable `z` appears only positively in `clausesA` of `weakCliqColSplitCNF`. -/
theorem weakCliqColSplitCNF_zPosOnlyInA (n m l : Nat) :
    (weakCliqColSplitCNF n m l).zPosOnlyInA := by
  intro c hc lt hlt hz
  rcases List.mem_append.mp hc with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hlt; rfl
    · simp only [wccClausesA2, List.mem_flatMap] at h2
      obtain ⟨a, _, b, _, hmem⟩ := h2
      split_ifs at hmem with hab
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
        rcases hlt with rfl | rfl <;> (dsimp only [wccQVar] at hz; rw [wcc_isVarZ_X] at hz; cases hz)
      · cases hmem
  · simp only [wccClausesA3, List.mem_flatMap] at h3
    obtain ⟨a, _, b, _, hmem1⟩ := h3
    split_ifs at hmem1 with hab
    · simp only [List.mem_flatMap] at hmem1
      obtain ⟨u, _, v, _, hmem2⟩ := hmem1
      split_ifs at hmem2 with huv
      · obtain rfl := List.mem_singleton.mp hmem2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
        rcases hlt with rfl | rfl | rfl
        · dsimp only [wccQVar] at hz; rw [wcc_isVarZ_X] at hz; cases hz
        · dsimp only [wccQVar] at hz; rw [wcc_isVarZ_X] at hz; cases hz
        · rfl
      · cases hmem2
    · cases hmem1

/-- Every shared edge variable `z` appears only negatively in `clausesB` of `weakCliqColSplitCNF`. -/
theorem weakCliqColSplitCNF_zNegOnlyInB (n m l : Nat) :
    zNegOnlyInB (weakCliqColSplitCNF n m l) := by
  intro c hc lt hlt hz
  rcases List.mem_append.mp hc with h1 | h2
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
    obtain ⟨col, _, rfl⟩ := List.mem_map.mp hlt
    dsimp only [wccRVar] at hz; rw [wcc_isVarZ_Y] at hz; cases hz
  · simp only [wccClausesB2, List.mem_flatMap] at h2
    obtain ⟨u, _, v, _, hmem⟩ := h2
    split_ifs at hmem with huv
    · obtain ⟨col, _, rfl⟩ := List.mem_map.mp hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
      rcases hlt with rfl | rfl | rfl <;> rfl
    · cases hmem

/-- Every `m`-clique `S` constructively satisfies the `A`-half of `weakCliqColSplitCNF n m l` on
`z = cliqueAssign S`. -/
theorem weakCliqColSplitCNF_evalA_of_clique {n m l : Nat}
    {S : Finset (Fin n)} (hS : S.card = m) :
    ∃ x : Assignment (m * n), (weakCliqColSplitCNF n m l).evalA x (cliqueAssign S) = true := by
  let xs : List (Fin n) := S.sort (· ≤ ·)
  have hlen : xs.length = m := by rw [Finset.length_sort, hS]
  have hnodup : xs.Nodup := Finset.sort_nodup S (· ≤ ·)
  have hmemS : ∀ u ∈ xs, u ∈ S := fun u hu => (Finset.mem_sort (· ≤ ·)).mp hu
  let x : Assignment (m * n) := fun i =>
    if hn : n = 0 then false
    else decide (xs[i.val / n]? = some ⟨i.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩)
  have hx_at : ∀ (a : Fin m) (u : Fin n),
      x (wccCliqueSlot n m a u) = decide (xs[a.val]? = some u) := by
    intro a u
    have hn : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt)
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    dsimp only [x, wccCliqueSlot]; simp only [hn, ↓reduceDIte]
    have hdiv : (a.val * n + u.val) / n = a.val := by
      rw [Nat.mul_comm a.val n, Nat.mul_add_div hnpos, Nat.div_eq_of_lt u.isLt, Nat.add_zero]
    have hmod : (a.val * n + u.val) % n = u.val := by
      rw [Nat.mul_comm a.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
    simp only [hdiv, hmod, Fin.eta]
  refine ⟨x, ?_⟩
  dsimp only [SplitCNF.evalA, weakCliqColSplitCNF]
  rw [CNF.eval_eq_true_iff]
  intro c hc
  rcases List.mem_append.mp hc with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h1
      have halt : a.val < xs.length := hlen ▸ a.isLt
      let u := xs[a.val]
      rw [Clause.eval_eq_true_iff]
      refine ⟨⟨wccQVar n m l a u, true⟩, List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩, ?_⟩
      simp [Lit.eval, wccQVar, splitAssign_varX, hx_at, List.getElem?_eq_getElem halt, u]
    · simp only [wccClausesA2, List.mem_flatMap] at h2
      obtain ⟨a, _, b, _, hmem⟩ := h2
      split_ifs at hmem with hab
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hmem
        rw [Clause.eval_eq_true_iff]
        by_cases ha : xs[a.val]? = some u
        · have hb : xs[b.val]? ≠ some u := by
            intro hbeq
            have halt : a.val < xs.length := hlen ▸ a.isLt
            have hblt : b.val < xs.length := hlen ▸ b.isLt
            rw [List.getElem?_eq_getElem halt, Option.some.injEq] at ha
            rw [List.getElem?_eq_getElem hblt, Option.some.injEq] at hbeq
            have heq := (List.Nodup.getElem_inj_iff hnodup).mp (ha.trans hbeq.symm)
            omega
          refine ⟨⟨wccQVar n m l b u, false⟩, by simp, ?_⟩
          simp [Lit.eval, wccQVar, splitAssign_varX, hx_at, hb]
        · refine ⟨⟨wccQVar n m l a u, false⟩, by simp, ?_⟩
          simp [Lit.eval, wccQVar, splitAssign_varX, hx_at, ha]
      · cases hmem
  · simp only [wccClausesA3, List.mem_flatMap] at h3
    obtain ⟨a, _, b, _, hmem1⟩ := h3
    split_ifs at hmem1 with hab
    · simp only [List.mem_flatMap] at hmem1
      obtain ⟨u, _, v, _, hmem2⟩ := hmem1
      split_ifs at hmem2 with huv
      · obtain rfl := List.mem_singleton.mp hmem2
        rw [Clause.eval_eq_true_iff]
        by_cases ha : xs[a.val]? = some u
        · by_cases hb : xs[b.val]? = some v
          · have halt : a.val < xs.length := hlen ▸ a.isLt
            have hblt : b.val < xs.length := hlen ▸ b.isLt
            rw [List.getElem?_eq_getElem halt, Option.some.injEq] at ha
            rw [List.getElem?_eq_getElem hblt, Option.some.injEq] at hb
            have huS : u ∈ S := hmemS u (ha ▸ List.getElem_mem halt)
            have hvS : v ∈ S := hmemS v (hb ▸ List.getElem_mem hblt)
            refine ⟨⟨wccZVar n m l u v, true⟩, by simp, ?_⟩
            simp [Lit.eval, wccZVar, splitAssign_varZ, cliqueAssign_edgeVar, huS, hvS, huv]
          · refine ⟨⟨wccQVar n m l b v, false⟩, by simp, ?_⟩
            simp [Lit.eval, wccQVar, splitAssign_varX, hx_at, hb]
        · refine ⟨⟨wccQVar n m l a u, false⟩, by simp, ?_⟩
          simp [Lit.eval, wccQVar, splitAssign_varX, hx_at, ha]
      · cases hmem2
    · cases hmem1

/-- Every `l`-coloring `col` constructively satisfies the `B`-half of `weakCliqColSplitCNF n m l` on
`z = coloringAssign col`. -/
theorem weakCliqColSplitCNF_evalB_of_coloring {n m l : Nat} (col : Fin n → Fin l) :
    ∃ y : Assignment (n * l), (weakCliqColSplitCNF n m l).evalB y (coloringAssign col) = true := by
  let y : Assignment (n * l) := fun i =>
    if hl : l = 0 then false
    else
      let uval := i.val / l
      let cval := i.val % l
      if hu : uval < n then decide ((col ⟨uval, hu⟩).val = cval) else false
  have hy_at : ∀ (u : Fin n) (c : Fin l), y (wccColorSlot n l u c) = decide (col u = c) := by
    intro u c
    have hl : l ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt)
    have hpos : 0 < l := Nat.pos_of_ne_zero hl
    dsimp only [y, wccColorSlot]; simp only [hl, ↓reduceDIte]
    have hdiv : (u.val * l + c.val) / l = u.val := by
      rw [Nat.mul_comm u.val l, Nat.mul_add_div hpos, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
    have hmod : (u.val * l + c.val) % l = c.val := by
      rw [Nat.mul_comm u.val l, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
    simp only [hdiv, hmod, u.isLt, ↓reduceDIte, Fin.eta]
    by_cases heq : col u = c
    · simp [heq]
    · have hne : (col u).val ≠ c.val := fun h => heq (Fin.ext h)
      simp [heq, hne]
  refine ⟨y, ?_⟩
  dsimp only [SplitCNF.evalB, weakCliqColSplitCNF]
  rw [CNF.eval_eq_true_iff]
  intro cl hcl
  rcases List.mem_append.mp hcl with h1 | h2
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
    rw [Clause.eval_eq_true_iff]
    refine ⟨⟨wccRVar n m l u (col u), true⟩, List.mem_map.mpr ⟨col u, List.mem_finRange _, rfl⟩, ?_⟩
    simp [Lit.eval, wccRVar, splitAssign_varY, hy_at]
  · simp only [wccClausesB2, List.mem_flatMap] at h2
    obtain ⟨u, _, v, _, hmem⟩ := h2
    split_ifs at hmem with huv
    · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hmem
      rw [Clause.eval_eq_true_iff]
      by_cases hcu : col u = c
      · by_cases hcv : col v = c
        · refine ⟨⟨wccZVar n m l u v, false⟩, by simp, ?_⟩
          have heq : col u = col v := hcu.trans hcv.symm
          simp [Lit.eval, wccZVar, splitAssign_varZ, coloringAssign,
            edgeSrc_edgeVar, edgeDst_edgeVar, heq]
        · refine ⟨⟨wccRVar n m l v c, false⟩, by simp, ?_⟩
          simp [Lit.eval, wccRVar, splitAssign_varY, hy_at, hcv]
      · refine ⟨⟨wccRVar n m l u c, false⟩, by simp, ?_⟩
        simp [Lit.eval, wccRVar, splitAssign_varY, hy_at, hcu]
    · cases hmem

private theorem seg_clauseNegWidth_le_length {N : Nat} (c : Clause N) :
    clauseNegWidth c ≤ c.length := by
  dsimp only [clauseNegWidth, negWidthDNF, negVarsOfDNF, clauseToDNF]
  have h1 := List.Sublist.length_le (List.dedup_sublist
    ((c.map fun l => [l]).filterMap fun t => match t with | [⟨v, false⟩] => some v | _ => none))
  have h2 := List.length_filterMap_le
    (fun t : ResKTerm N => match t with | [⟨v, false⟩] => some v | _ => none)
    (c.map fun l => [l])
  rw [List.length_map] at h2
  exact le_trans h1 h2

private theorem seg_clauseNegWidth_pos_eq_zero {N : Nat} (c : Clause N)
    (hpos : ∀ l ∈ c, l.sign = true) : clauseNegWidth c = 0 := by
  dsimp only [clauseNegWidth, negWidthDNF, negVarsOfDNF, clauseToDNF]
  have hem : ((c.map fun l => [l]).filterMap fun t =>
      match t with | [⟨v, false⟩] => some v | _ => none) = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro v hv
    obtain ⟨t, ht, hmt⟩ := List.mem_filterMap.mp hv
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ht
    rcases l with ⟨v', s⟩
    have hs : s = true := hpos ⟨v', s⟩ hl
    subst hs; cases hmt
  exact congrArg (fun xs : List (Fin N) => xs.dedup.length) hem

/-- Every clause of `(weakCliqColSplitCNF n m l).toCNF` has negative width `≤ 3` and length
`≤ n + l + 3`, and the total clause count is at most `m + m * m * n + m * m * n * n + n + n * n * l`. -/
theorem weakCliqColSplitCNF_clause_bounds (n m l : Nat) :
    (∀ c ∈ (weakCliqColSplitCNF n m l).toCNF, clauseNegWidth c ≤ 3 ∧ c.length ≤ n + l + 3) ∧
    (weakCliqColSplitCNF n m l).toCNF.length ≤
      m + m * m * n + m * m * n * n + n + n * n * l := by
  refine ⟨fun c hc => ?_, ?_⟩
  · dsimp only [SplitCNF.toCNF, weakCliqColSplitCNF] at hc
    rcases List.mem_append.mp hc with hA | hB
    · rcases List.mem_append.mp hA with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h1
          refine ⟨?_, by simp; omega⟩
          rw [seg_clauseNegWidth_pos_eq_zero _ fun lt hlt => by
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hlt; rfl]
          exact Nat.zero_le 3
        · simp only [wccClausesA2, List.mem_flatMap] at h2
          obtain ⟨a, _, b, _, hmem⟩ := h2
          split_ifs at hmem with hab
          · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hmem
            exact ⟨le_trans (seg_clauseNegWidth_le_length _) (by simp), by simp⟩
          · cases hmem
      · simp only [wccClausesA3, List.mem_flatMap] at h3
        obtain ⟨a, _, b, _, hmem1⟩ := h3
        split_ifs at hmem1 with hab
        · simp only [List.mem_flatMap] at hmem1
          obtain ⟨u, _, v, _, hmem2⟩ := hmem1
          split_ifs at hmem2 with huv
          · obtain rfl := List.mem_singleton.mp hmem2
            exact ⟨le_trans (seg_clauseNegWidth_le_length _) (by simp), by simp⟩
          · cases hmem2
        · cases hmem1
    · rcases List.mem_append.mp hB with h1 | h2
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
        refine ⟨?_, by simp; omega⟩
        rw [seg_clauseNegWidth_pos_eq_zero _ fun lt hlt => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hlt; rfl]
        exact Nat.zero_le 3
      · simp only [wccClausesB2, List.mem_flatMap] at h2
        obtain ⟨u, _, v, _, hmem⟩ := h2
        split_ifs at hmem with huv
        · obtain ⟨col, _, rfl⟩ := List.mem_map.mp hmem
          exact ⟨le_trans (seg_clauseNegWidth_le_length _) (by simp), by simp⟩
        · cases hmem
  · dsimp only [SplitCNF.toCNF, weakCliqColSplitCNF]
    simp only [List.length_append]
    have hA1 : (wccClausesA1 n m l).length ≤ m := by simp [wccClausesA1]
    have hA2 : (wccClausesA2 n m l).length ≤ m * m * n :=
      le_trans (wphp_flatMap_length_le_of _ _ (m * n) fun _ _ =>
        le_trans (wphp_flatMap_length_le_of _ _ n fun _ _ => by split_ifs <;> simp) (by simp))
        (by rw [List.length_finRange, Nat.mul_assoc])
    have hA3 : (wccClausesA3 n m l).length ≤ m * m * n * n :=
      le_trans (wphp_flatMap_length_le_of _ _ (m * (n * n)) fun _ _ =>
        le_trans (wphp_flatMap_length_le_of _ _ (n * n) fun _ _ => by
          split_ifs
          · exact le_trans (wphp_flatMap_length_le_of _ _ n fun _ _ =>
              le_trans (wphp_flatMap_length_le_of _ _ 1 fun _ _ => by split_ifs <;> simp) (by simp)) (by simp)
          · simp) (by simp))
        (by rw [List.length_finRange]; exact Nat.le_of_eq (by ring))
    have hB1 : (wccClausesB1 n m l).length ≤ n := by simp [wccClausesB1]
    have hB2 : (wccClausesB2 n m l).length ≤ n * n * l :=
      le_trans (wphp_flatMap_length_le_of _ _ (n * l) fun _ _ =>
        le_trans (wphp_flatMap_length_le_of _ _ l fun _ _ => by split_ifs <;> simp) (by simp))
        (by rw [List.length_finRange, Nat.mul_assoc])
    omega

private theorem seg_evalMonoGates_approx_inv {n k c ℓ p : Nat}
    (hp : 2 ≤ p) (hℓ : 2 ≤ ℓ) (hℓk : ℓ + 1 ≤ k) (hkn : k ≤ n) (h2l : 2 * ℓ.choose 2 ≤ c) :
    ∀ (gs : List (MonoGate (n * n))) (prev : List (Finset (Finset (Fin n))))
      (posAcc : Finset (Finset (Fin n))) (negAcc : Finset (Fin n → Fin c)),
      (∀ A ∈ prev, ValidApprox ℓ p A) →
      ∃ (res : List (Finset (Finset (Fin n))))
        (posErr : Finset (Finset (Fin n))) (negErr : Finset (Fin n → Fin c)),
        res.length = prev.length + gs.length ∧
        posAcc ⊆ posErr ∧ negAcc ⊆ negErr ∧
        (∀ A ∈ res, ValidApprox ℓ p A) ∧
        posErr.card ≤ posAcc.card +
          gs.length * (sunflowerThreshold ℓ p) ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) ∧
        negErr.card * 2 ^ p ≤ negAcc.card * 2 ^ p +
          gs.length * (sunflowerThreshold ℓ p) ^ 2 * c ^ n ∧
        (∀ S ∈ allKCliques n k, S ∉ posErr →
          ∀ vals : List Bool, vals.length = prev.length →
            (∀ i < vals.length,
              vals.getD i false = true → approxClique (prev.getD i ∅) S = true) →
            ∀ i < (evalMonoGates (cliqueAssign S) gs vals).length,
              (evalMonoGates (cliqueAssign S) gs vals).getD i false = true →
              approxClique (res.getD i ∅) S = true) ∧
        (∀ col : Fin n → Fin c, col ∉ negErr →
          ∀ vals : List Bool, vals.length = prev.length →
            (∀ i < vals.length,
              approxColor (prev.getD i ∅) col = true → vals.getD i false = true) →
            ∀ i < (evalMonoGates (coloringAssign col) gs vals).length,
              approxColor (res.getD i ∅) col = true →
              (evalMonoGates (coloringAssign col) gs vals).getD i false = true) := by
  intro gs
  induction gs with
  | nil =>
      intro prev posAcc negAcc hprev
      refine ⟨prev, posAcc, negAcc, by simp, Finset.Subset.refl _, Finset.Subset.refl _,
        hprev, by simp, by simp, ?_, ?_⟩
      · intro S _ _ vals _ hinv i hi hval; exact hinv i hi hval
      · intro col _ vals _ hinv i hi hcol; exact hinv i hi hcol
  | cons g gs ih =>
      intro prev posAcc negAcc hprev
      let m := sunflowerThreshold ℓ p
      let wL : MonoWire (n * n) := match g with | .and l _ => l | .or l _ => l
      let wR : MonoWire (n * n) := match g with | .and _ r => r | .or _ r => r
      let isOr : Bool := match g with | .and _ _ => false | .or _ _ => true
      obtain ⟨A', pStep, nStep, hA'val, hpStep, hnStep, hposStep, hnegStep⟩ :=
        approx_gate_exists hp hℓk hkn h2l (approxOfWire_valid hℓ hp prev hprev wL)
          (approxOfWire_valid hℓ hp prev hprev wR) isOr
      let prev1 := prev ++ [A']
      have hprev1 : ∀ A ∈ prev1, ValidApprox ℓ p A := fun A hA => by
        rcases List.mem_append.mp hA with h | h
        · exact hprev A h
        · rw [List.mem_singleton.mp h]; exact hA'val
      obtain ⟨res, posErr, negErr, hlen, hposSub, hnegSub, hresVal, hposCard, hnegCard,
          hposInv, hnegInv⟩ := ih prev1 (posAcc ∪ pStep) (negAcc ∪ nStep) hprev1
      refine ⟨res, posErr, negErr,
        by simp only [prev1, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega,
        Finset.Subset.trans Finset.subset_union_left hposSub,
        Finset.Subset.trans Finset.subset_union_left hnegSub, hresVal, ?_, ?_, ?_, ?_⟩
      · have hu := Finset.card_union_le posAcc pStep
        simp only [List.length_cons]
        have hstep_eq : (gs.length + 1) * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) =
            m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) +
              gs.length * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) := by
          rw [Nat.succ_mul, Nat.add_mul, Nat.add_comm]
        change posErr.card ≤ posAcc.card + (gs.length + 1) * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1))
        rw [hstep_eq]
        change pStep.card ≤ m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) at hpStep
        change posErr.card ≤ (posAcc ∪ pStep).card + gs.length * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) at hposCard
        omega
      · have hu : (negAcc ∪ nStep).card * 2 ^ p ≤ negAcc.card * 2 ^ p + nStep.card * 2 ^ p := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (Finset.card_union_le _ _)
        simp only [List.length_cons]
        have hstep_eq : (gs.length + 1) * m ^ 2 * c ^ n = m ^ 2 * c ^ n + gs.length * m ^ 2 * c ^ n := by
          rw [Nat.succ_mul, Nat.add_mul, Nat.add_comm]
        change negErr.card * 2 ^ p ≤ negAcc.card * 2 ^ p + (gs.length + 1) * m ^ 2 * c ^ n
        rw [hstep_eq]
        change nStep.card * 2 ^ p ≤ m ^ 2 * c ^ n at hnStep
        change negErr.card * 2 ^ p ≤ (negAcc ∪ nStep).card * 2 ^ p + gs.length * m ^ 2 * c ^ n at hnegCard
        omega
      · intro S hSk hSnot vals hvalsLen hinv
        have hSnotStep : S ∉ pStep := fun h => hSnot (hposSub (Finset.mem_union_right posAcc h))
        have hstep_ok : ∀ i < (vals ++ [g.eval (cliqueAssign S) vals]).length,
            (vals ++ [g.eval (cliqueAssign S) vals]).getD i false = true →
            approxClique (prev1.getD i ∅) S = true := by
          intro i hi hval
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < vals.length
          · have hlt' : i < prev.length := hvalsLen ▸ hlt
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
              prev1, List.getElem?_append_left hlt'] at hval ⊢
            exact hinv i hlt hval
          · have heq : i = vals.length := by omega
            subst heq
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hval
            rw [List.getD_eq_getElem?_getD, hvalsLen]
            simp only [prev1, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]
            cases hA' : approxClique A' S with
            | true => rfl
            | false =>
                exfalso; apply hSnotStep; apply hposStep S hSk _ hA'
                cases g with
                | and l r =>
                    dsimp only [MonoGate.eval] at hval
                    have ⟨hL, hR⟩ := Bool.and_eq_true_iff.mp hval
                    have hAL' := approxOfWire_clique_exact prev vals S hvalsLen hinv l hL
                    have hAR' := approxOfWire_clique_exact prev vals S hvalsLen hinv r hR
                    simp [wL, wR, isOr, hAL', hAR']
                | or l r =>
                    dsimp only [MonoGate.eval] at hval
                    rcases Bool.or_eq_true_iff.mp hval with hL | hR
                    · have hAL' := approxOfWire_clique_exact prev vals S hvalsLen hinv l hL
                      simp [wL, wR, isOr, hAL']
                    · have hAR' := approxOfWire_clique_exact prev vals S hvalsLen hinv r hR
                      simp [wL, wR, isOr, hAR']
        exact hposInv S hSk hSnot (vals ++ [g.eval (cliqueAssign S) vals])
          (by simp [prev1, hvalsLen]) hstep_ok
      · intro col hcolNot vals hvalsLen hinv
        have hcolNotStep : col ∉ nStep :=
          fun h => hcolNot (hnegSub (Finset.mem_union_right negAcc h))
        have hstep_ok : ∀ i < (vals ++ [g.eval (coloringAssign col) vals]).length,
            approxColor (prev1.getD i ∅) col = true →
            (vals ++ [g.eval (coloringAssign col) vals]).getD i false = true := by
          intro i hi hcol
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < vals.length
          · have hlt' : i < prev.length := hvalsLen ▸ hlt
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
              prev1, List.getElem?_append_left hlt'] at hcol ⊢
            exact hinv i hlt hcol
          · have heq : i = vals.length := by omega
            subst heq
            rw [List.getD_eq_getElem?_getD, hvalsLen] at hcol
            simp only [prev1, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some] at hcol
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            have hcomb : (if isOr then
                (approxColor (approxOfWire prev wL) col || approxColor (approxOfWire prev wR) col)
              else
                (approxColor (approxOfWire prev wL) col &&
                  approxColor (approxOfWire prev wR) col)) = true := by
              cases hres : (if isOr then
                  (approxColor (approxOfWire prev wL) col ||
                    approxColor (approxOfWire prev wR) col)
                else
                  (approxColor (approxOfWire prev wL) col &&
                    approxColor (approxOfWire prev wR) col)) with
              | true => rfl
              | false => exact False.elim (hcolNotStep (hnegStep col hcol hres))
            cases g with
            | and l r =>
                dsimp only [wL, wR, isOr] at hcomb
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcomb
                have hL := approxOfWire_color_exact prev vals col hvalsLen hinv l hcomb.1
                have hR := approxOfWire_color_exact prev vals col hvalsLen hinv r hcomb.2
                simp [MonoGate.eval, hL, hR]
            | or l r =>
                dsimp only [wL, wR, isOr] at hcomb
                simp only [↓reduceIte, Bool.or_eq_true] at hcomb
                rcases hcomb with hL' | hR'
                · have hL := approxOfWire_color_exact prev vals col hvalsLen hinv l hL'
                  simp [MonoGate.eval, hL]
                · have hR := approxOfWire_color_exact prev vals col hvalsLen hinv r hR'
                  simp [MonoGate.eval, hR]
        exact hnegInv col hcolNot (vals ++ [g.eval (coloringAssign col) vals])
          (by simp [prev1, hvalsLen]) hstep_ok

/-- Generalized Razborov–Alon–Boppana master dichotomy for separating `m`-cliques from
`l`-colorings on `n` vertices (`2 ≤ p`, `2 ≤ ℓ`, `ℓ + 1 ≤ m ≤ n`, `2 * ℓ.choose 2 ≤ l`). -/
theorem razborov_alon_boppana_weakCliqCol_master_bound {n m l ℓ p : Nat}
    (hp : 2 ≤ p) (hℓ : 2 ≤ ℓ) (hℓm : ℓ + 1 ≤ m) (hmn : m ≤ n) (h2l : 2 * ℓ.choose 2 ≤ l)
    {C : MonotoneCircuit (n * n)}
    (hCliq : ∀ S : Finset (Fin n), S.card = m → C.eval (cliqueAssign S) = true)
    (hCol : ∀ col : Fin n → Fin l, C.eval (coloringAssign col) = false) :
    let M_sf := sunflowerThreshold ℓ p
    n ^ (ℓ + 1) ≤ C.size * M_sf ^ 2 * m ^ (ℓ + 1) ∨
    2 ^ (p - 1) ≤ C.size * M_sf ^ 2 := by
  intro M_sf
  obtain ⟨res, posErr, negErr, hresLen, _, _, hresVal, hposCard, hnegCard, hposInv, hnegInv⟩ :=
    seg_evalMonoGates_approx_inv (c := l) hp hℓ hℓm hmn h2l C.gates [] ∅ ∅ (fun _ h => by cases h)
  simp only [List.length_nil, Nat.zero_add, Finset.card_empty] at hresLen hposCard
  simp only [Nat.zero_add, Finset.card_empty, Nat.zero_mul] at hnegCard
  let Aout := approxOfWire res C.output
  have hAout_val : ValidApprox ℓ p Aout := approxOfWire_valid hℓ hp res hresVal C.output
  by_cases hAempty : Aout = ∅
  · left
    have hall_err : allKCliques n m ⊆ posErr := by
      intro S hSm
      by_contra hnot
      have hScard : S.card = m := (Finset.mem_powersetCard.mp hSm).2
      have hCT : C.eval (cliqueAssign S) = true := hCliq S hScard
      have hvals_len : (evalMonoGates (cliqueAssign S) C.gates []).length = res.length := by
        rw [evalMonoGates_length, List.length_nil, Nat.zero_add, hresLen]
      have hgate_ok := hposInv S hSm hnot [] rfl (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
      have hAoutT : approxClique Aout S = true :=
        approxOfWire_clique_exact res (evalMonoGates (cliqueAssign S) C.gates []) S
          hvals_len hgate_ok C.output hCT
      rw [hAempty] at hAoutT
      obtain ⟨X, hX, _⟩ := of_decide_eq_true hAoutT
      exact Finset.notMem_empty X hX
    have hchoose_le : n.choose m ≤ C.size * M_sf ^ 2 * (n - (ℓ + 1)).choose (m - (ℓ + 1)) := by
      calc n.choose m = (allKCliques n m).card := (card_allKCliques n m).symm
        _ ≤ posErr.card := Finset.card_le_card hall_err
        _ ≤ C.size * M_sf ^ 2 * (n - (ℓ + 1)).choose (m - (ℓ + 1)) := hposCard
    have hchoose_pos : 0 < n.choose m := Nat.choose_pos hmn
    have hmul : n ^ (ℓ + 1) * n.choose m ≤ (C.size * M_sf ^ 2 * m ^ (ℓ + 1)) * n.choose m := by
      calc n ^ (ℓ + 1) * n.choose m
          ≤ n ^ (ℓ + 1) * (C.size * M_sf ^ 2 * (n - (ℓ + 1)).choose (m - (ℓ + 1))) :=
            Nat.mul_le_mul_left _ hchoose_le
        _ = (C.size * M_sf ^ 2) * (n ^ (ℓ + 1) * (n - (ℓ + 1)).choose (m - (ℓ + 1))) := by ac_rfl
        _ ≤ (C.size * M_sf ^ 2) * (m ^ (ℓ + 1) * n.choose m) :=
            Nat.mul_le_mul_left _ (pow_mul_choose_sub_le hℓm hmn)
        _ = (C.size * M_sf ^ 2 * m ^ (ℓ + 1)) * n.choose m := by ac_rfl
    exact Nat.le_of_mul_le_mul_right hmul hchoose_pos
  · right
    obtain ⟨X, hXA⟩ := Finset.nonempty_iff_ne_empty.mpr hAempty
    have hXsize : X.card ≤ ℓ := hAout_val.2 X hXA
    have hrain_sub : Finset.univ.filter (fun col : Fin n → Fin l => isRainbow col X) ⊆ negErr := by
      intro col hcol
      have hrain : isRainbow col X := (Finset.mem_filter.mp hcol).2
      by_contra hnot
      have hvals_len : (evalMonoGates (coloringAssign col) C.gates []).length = res.length := by
        rw [evalMonoGates_length, List.length_nil, Nat.zero_add, hresLen]
      have hgate_ok := hnegInv col hnot [] rfl (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
      have hAoutT : approxColor Aout col = true := decide_eq_true ⟨X, hXA, hrain⟩
      have hCT : C.eval (coloringAssign col) = true :=
        approxOfWire_color_exact res (evalMonoGates (coloringAssign col) C.gates []) col
          hvals_len hgate_ok C.output hAoutT
      rw [hCol col] at hCT; cases hCT
    have hhalf : l ^ n ≤ 2 * negErr.card :=
      le_trans (card_rainbow_ge_half h2l X hXsize)
        (Nat.mul_le_mul_left 2 (Finset.card_le_card hrain_sub))
    have hpow_split : 2 ^ p = 2 ^ (p - 1) * 2 := by
      have hp1 : p = (p - 1) + 1 := by omega
      conv_lhs => rw [hp1, Nat.pow_succ]
    have hl_pos : 0 < l := by
      have hch : 1 ≤ ℓ.choose 2 := by
        rw [Nat.choose_two_right]
        have : 2 * 1 ≤ ℓ * (ℓ - 1) := Nat.mul_le_mul hℓ (by omega)
        omega
      omega
    have hmul : 2 ^ (p - 1) * l ^ n ≤ (C.size * M_sf ^ 2) * l ^ n := by
      calc 2 ^ (p - 1) * l ^ n ≤ 2 ^ (p - 1) * (2 * negErr.card) :=
            Nat.mul_le_mul_left _ hhalf
        _ = negErr.card * (2 ^ (p - 1) * 2) := by ac_rfl
        _ = negErr.card * 2 ^ p := by rw [← hpow_split]
        _ ≤ (C.size * M_sf ^ 2) * l ^ n := hnegCard
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos hl_pos)

private theorem seg_factorial_le_pow (t : Nat) : t.factorial ≤ t ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Nat.factorial_succ, Nat.pow_succ, Nat.mul_comm (t + 1) _]
      exact Nat.mul_le_mul (le_trans ih (Nat.pow_le_pow_left (Nat.le_succ t) t)) (Nat.le_refl _)

/-- **Exponential Monotone Circuit Lower Bound for Weak Clique–Coloring (`m = t ^ 4`, `l = t ^ 2`):**
For every `t ≥ 4`, `l = t ^ 2`, `m = t ^ 4`, `n = 256 * t ^ 11`, every `MonotoneCircuit (n * n)`
separating `m`-cliques (`true`) from `l`-colorings (`false`) has `2 ^ t ≤ C.size`. -/
theorem razborov_alon_boppana_weakCliqCol_exp_bound (t : Nat) (ht : 4 ≤ t)
    {C : MonotoneCircuit ((256 * t ^ 11) * (256 * t ^ 11))}
    (hCliq : ∀ S : Finset (Fin (256 * t ^ 11)), S.card = t ^ 4 → C.eval (cliqueAssign S) = true)
    (hCol : ∀ col : Fin (256 * t ^ 11) → Fin (t ^ 2), C.eval (coloringAssign col) = false) :
    2 ^ t ≤ C.size := by
  let l := t ^ 2
  let m := t ^ 4
  let n := 256 * t ^ 11
  let ℓ := t
  let p := 8 * t ^ 2
  have hp : 2 ≤ p := by dsimp only [p]; nlinarith
  have hℓ : 2 ≤ ℓ := by omega
  have hℓm : ℓ + 1 ≤ m := by
    dsimp only [ℓ, m]
    have h1 : t ^ 2 ≤ t ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    have h2 : t + 1 ≤ t ^ 2 := by nlinarith
    omega
  have hmn : m ≤ n := by
    dsimp only [m, n]
    have h1 : t ^ 4 ≤ t ^ 11 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have h2l : 2 * ℓ.choose 2 ≤ l := by
    dsimp only [ℓ, l]; rw [Nat.choose_two_right]
    have h1 : 2 * (t * (t - 1) / 2) ≤ t * (t - 1) := Nat.mul_div_le _ 2
    have h2 : t * (t - 1) ≤ t * t := Nat.mul_le_mul_left t (Nat.sub_le t 1)
    rw [Nat.pow_two]; exact le_trans h1 h2
  have hMsf : sunflowerThreshold ℓ p ≤ 8 ^ t * t ^ (3 * t) := by
    dsimp only [sunflowerThreshold, ℓ, p]
    have h1 := seg_factorial_le_pow t
    have h2 : (8 * t ^ 2 - 1) ^ t ≤ (8 * t ^ 2) ^ t := Nat.pow_le_pow_left (Nat.sub_le _ 1) t
    have h3 : (8 * t ^ 2) ^ t = 8 ^ t * t ^ (2 * t) := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
    have h4 : t ^ t * (8 ^ t * t ^ (2 * t)) = 8 ^ t * t ^ (3 * t) := by
      rw [Nat.mul_left_comm, ← Nat.pow_add]; congr 2; omega
    exact le_trans (Nat.mul_le_mul h1 (le_trans h2 (Nat.le_of_eq h3))) (Nat.le_of_eq h4)
  have hMsf2 : (sunflowerThreshold ℓ p) ^ 2 ≤ 64 ^ t * t ^ (6 * t) := by
    calc (sunflowerThreshold ℓ p) ^ 2 ≤ (8 ^ t * t ^ (3 * t)) ^ 2 := Nat.pow_le_pow_left hMsf 2
      _ = (8 ^ t) ^ 2 * (t ^ (3 * t)) ^ 2 := Nat.mul_pow _ _ 2
      _ = (8 ^ 2) ^ t * t ^ (6 * t) := by
          rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm t 2]
          congr 2; omega
      _ = 64 ^ t * t ^ (6 * t) := rfl
  rcases razborov_alon_boppana_weakCliqCol_master_bound hp hℓ hℓm hmn h2l hCliq hCol with h1 | h2
  · by_contra hlt
    have hC : C.size < 2 ^ t := Nat.lt_of_not_ge hlt
    have hm_pow : m ^ (t + 1) = t ^ (4 * t + 4) := by
      dsimp only [m]; rw [← Nat.pow_mul, Nat.mul_add, Nat.mul_one]
    have hprod : 2 ^ t * (sunflowerThreshold ℓ p) ^ 2 * m ^ (t + 1) ≤
        128 ^ t * t ^ (10 * t + 4) := by
      calc 2 ^ t * (sunflowerThreshold ℓ p) ^ 2 * m ^ (t + 1)
          ≤ 2 ^ t * (64 ^ t * t ^ (6 * t)) * t ^ (4 * t + 4) := by
            rw [hm_pow]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hMsf2)
        _ = (2 ^ t * 64 ^ t) * (t ^ (6 * t) * t ^ (4 * t + 4)) := by ac_rfl
        _ = 128 ^ t * t ^ (10 * t + 4) := by
            rw [← Nat.mul_pow, ← Nat.pow_add]; congr 2; omega
    have hn_eq : n ^ (t + 1) = 256 ^ (t + 1) * t ^ (11 * t + 11) := by
      dsimp only [n]; rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_add, Nat.mul_one]
    have hlt1 : 128 ^ t < 256 ^ (t + 1) := by
      calc 128 ^ t ≤ 256 ^ t := Nat.pow_le_pow_left (by decide) t
        _ < 256 ^ t * 256 := by have := Nat.pow_pos (a := 256) (n := t) (by decide); omega
        _ = 256 ^ (t + 1) := (Nat.pow_succ 256 t).symm
    have hle2 : t ^ (10 * t + 4) ≤ t ^ (11 * t + 11) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hstrict : 128 ^ t * t ^ (10 * t + 4) < n ^ (t + 1) := by
      rw [hn_eq]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt1 (Nat.pow_pos (by omega)))
        (Nat.mul_le_mul_left _ hle2)
    have hC_le : C.size * (sunflowerThreshold ℓ p) ^ 2 * m ^ (t + 1) ≤
        2 ^ t * (sunflowerThreshold ℓ p) ^ 2 * m ^ (t + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_of_lt hC))
    exact Nat.not_le_of_lt (lt_of_le_of_lt (le_trans hC_le hprod) hstrict) h1
  · by_contra hlt
    have hC : C.size < 2 ^ t := Nat.lt_of_not_ge hlt
    have ht2 : t ≤ 2 ^ t := Nat.le_of_lt Nat.lt_two_pow_self
    have hMsf_pow : (sunflowerThreshold ℓ p) ^ 2 ≤ 2 ^ (6 * t + 6 * t * t) := by
      calc (sunflowerThreshold ℓ p) ^ 2 ≤ 64 ^ t * t ^ (6 * t) := hMsf2
        _ ≤ (2 ^ 6) ^ t * (2 ^ t) ^ (6 * t) :=
            Nat.mul_le_mul (Nat.le_refl _) (Nat.pow_le_pow_left ht2 (6 * t))
        _ = 2 ^ (6 * t + 6 * t * t) := by
            rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]; congr 2; ring
    have hexp : 7 * t + 6 * t * t < p - 1 := by
      dsimp only [p]
      have : 7 * t + 6 * t * t + 2 ≤ 8 * t ^ 2 := by nlinarith
      omega
    have hbound : C.size * (sunflowerThreshold ℓ p) ^ 2 < 2 ^ (p - 1) := by
      calc C.size * (sunflowerThreshold ℓ p) ^ 2
          ≤ 2 ^ t * 2 ^ (6 * t + 6 * t * t) := Nat.mul_le_mul (Nat.le_of_lt hC) hMsf_pow
        _ = 2 ^ (7 * t + 6 * t * t) := by rw [← Nat.pow_add]; congr 1; omega
        _ < 2 ^ (p - 1) := Nat.pow_lt_pow_right (by decide) hexp
    exact Nat.not_le_of_lt hbound h2

/-- Separation 2 parameter `l(t) = t ^ 2`. -/
def sep2L (t : Nat) : Nat := t ^ 2

/-- Separation 2 parameter `m(t) = l(t) * l(t) = t ^ 4`. -/
def sep2M (t : Nat) : Nat := sep2L t * sep2L t

/-- Separation 2 parameter `n(t) = 256 * t ^ 11`. -/
def sep2N (t : Nat) : Nat := 256 * t ^ 11

/-- Base variable count of `weakCliqColSplitCNF (sep2N t) (sep2M t) (sep2L t)`. -/
def sep2BaseVars (t : Nat) : Nat := sep2M t * sep2N t + sep2N t * sep2L t + sep2N t * sep2N t

/-- Segerlind reordering blow-up copy count `4 * V ^ 2` for Separation 2. -/
def sep2BlowupM (t : Nat) : Nat := 4 * (sep2BaseVars t) ^ 2

private theorem sep2BaseVars_pos (t : Nat) (ht : 1 ≤ t) : 1 ≤ sep2BaseVars t := by
  dsimp only [sep2BaseVars, sep2N, sep2M, sep2L]
  have h1 : 1 ≤ t ^ 11 := Nat.one_le_pow 11 t (by omega)
  have h2 : 1 ≤ (256 * t ^ 11) * (256 * t ^ 11) := Nat.mul_pos (by omega) (by omega); omega

private theorem sep2BlowupM_pos (t : Nat) (ht : 1 ≤ t) : 1 ≤ sep2BlowupM t := by
  have h := sep2BaseVars_pos t ht; have h2 := Nat.one_le_pow 2 (sep2BaseVars t) (by omega)
  dsimp only [sep2BlowupM]; omega

/-- **Separation 2 Witness Family (`sep2PermWeakCliqColCNF t ht`):**
The permutation-blown-up weak Clique–Coloring CNF
`permBlowupCNF (sep2BlowupM t) _ (weakCliqColSplitCNF (sep2N t) (sep2M t) (sep2L t)).toCNF`. -/
def sep2PermWeakCliqColCNF (t : Nat) (ht : 8 ≤ t) :
    CNF (segNumVars (sep2BaseVars t) (sep2BlowupM t)) :=
  permBlowupCNF (sep2BlowupM t) (sep2BlowupM_pos t (by omega))
    (weakCliqColSplitCNF (sep2N t) (sep2M t) (sep2L t)).toCNF

/-- **Arbitrary-Order `OBDD(∧, ∃)` Exponential Lower Bound on `sep2PermWeakCliqColCNF`:**
For every `t ≥ 8`, every arbitrary-order `OBDD(∧, ∃)` refutation `P` of `sep2PermWeakCliqColCNF t ht`
has `2 ^ (t / 4 - 1) ≤ P.proof.totalSize`. -/
theorem permWeakCliqCol_obddProj_exp_lb (t : Nat) (ht : 8 ≤ t)
    (P : OBDDAnyOrderProjProof (sep2PermWeakCliqColCNF t ht)) :
    2 ^ (t / 4 - 1) ≤ P.proof.totalSize := by
  let S := weakCliqColSplitCNF (sep2N t) (sep2M t) (sep2L t)
  obtain ⟨P', hP'_sz⟩ :=
    segerlind_reordering_lemma14_obddProj (sep2BaseVars_pos t (by omega))
      (Nat.le_refl (sep2BlowupM t)) S.toCNF (Equiv.refl _) P.order P.proof
  have hmono := obddProj_monotone_feasible_interpolation (xBeforeY_refl _ _ _) S
    (weakCliqColSplitCNF_zPosOnlyInA _ _ _) (Or.inl (weakCliqColSplitCNF_zNegOnlyInB _ _ _)) P'
  let I := extractMonotoneOBDDInterpolant S P'
  have hI_sz : I.size ≤ 10 * (P.proof.totalSize + 1) ^ 4 := by
    have h1 : I.size ≤ 10 * (P'.totalSize + 1) ^ 4 := hmono.2.1
    rwa [hP'_sz] at h1
  have hm4 : sep2M t = t ^ 4 := by dsimp only [sep2M, sep2L]; ring
  have hI_cliq : ∀ St : Finset (Fin (sep2N t)), St.card = t ^ 4 → I.eval (cliqueAssign St) = true :=
    fun St hSt => hmono.2.2.2.1 (cliqueAssign St) (weakCliqColSplitCNF_evalA_of_clique (hSt.trans hm4.symm))
  have hI_col : ∀ col : Fin (sep2N t) → Fin (sep2L t), I.eval (coloringAssign col) = false :=
    fun col => hmono.2.2.2.2 (coloringAssign col) (weakCliqColSplitCNF_evalB_of_coloring col)
  have hLB : 2 ^ t ≤ I.size :=
    razborov_alon_boppana_weakCliqCol_exp_bound t (by omega) hI_cliq hI_col
  by_contra hlt
  have hP_lt : P.proof.totalSize < 2 ^ (t / 4 - 1) := Nat.lt_of_not_ge hlt
  have hP_le : P.proof.totalSize + 1 ≤ 2 ^ (t / 4 - 1) := hP_lt
  have hA_pos : 1 ≤ (2 ^ (t / 4 - 1)) ^ 4 := Nat.one_le_pow 4 _ Nat.one_le_two_pow
  have hlt16 : 10 * (P.proof.totalSize + 1) ^ 4 < 16 * (2 ^ (t / 4 - 1)) ^ 4 := by
    have h1 := Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hP_le 4)
    omega
  have h16_eq : 16 * (2 ^ (t / 4 - 1)) ^ 4 = 2 ^ (4 * (t / 4)) := by
    calc 16 * (2 ^ (t / 4 - 1)) ^ 4 = 2 ^ 4 * 2 ^ ((t / 4 - 1) * 4) := by rw [← Nat.pow_mul]
      _ = 2 ^ (4 + (t / 4 - 1) * 4) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ (4 * (t / 4)) := by congr 1; omega
  have hpow_le : 2 ^ (4 * (t / 4)) ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.not_le_of_lt (lt_of_lt_of_le (h16_eq ▸ hlt16) hpow_le) (le_trans hLB hI_sz)

/-- Positive 2-DNF substitution mapping `WPHP^{l²}_l` variable `p_{a, c}` to
`⋁_{u < n} (q_{a, u} ∧ r_{u, c})` over `weakCliqColSplitCNF n (l * l) l`. -/
def wccSubst (n l : Nat) (hn : 1 ≤ n) (hl : 1 ≤ l) :
    PosDNFSubst (l * l * l) (l * l * n + n * l + n * n) 2 n where
  dnf v :=
    let a := decodeWphpPigeon (by omega : 0 < l) v
    let c := decodeWphpHole (by omega : 0 < l) v
    (List.finRange n).map fun u => [⟨wccQVar n (l * l) l a u, true⟩, ⟨wccRVar n (l * l) l u c, true⟩]
  m_pos := hn
  nonempty v := by
    intro h
    let L : ResKDNF (l * l * n + n * l + n * n) :=
      (List.finRange n).map fun u =>
        [⟨wccQVar n (l * l) l (decodeWphpPigeon (by omega) v) u, true⟩,
         ⟨wccRVar n (l * l) l u (decodeWphpHole (by omega) v), true⟩]
    have hlen : L.length = 0 := by simpa [L] using congrArg List.length h
    simp only [L, List.length_map, List.length_finRange] at hlen; omega
  len_le v := by rw [List.length_map, List.length_finRange]
  pos v T hT := by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hT; rfl
  width_le v T hT := by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hT; exact Nat.le_refl 2

private theorem wcc_axiomA1_mem (n m l : Nat) (a : Fin m) :
    ((List.finRange n).map fun u => ⟨wccQVar n m l a u, true⟩) ∈
      (weakCliqColSplitCNF n m l).toCNF :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩)))

private theorem wcc_axiomA2_mem (n m l : Nat) {a b : Fin m} (hab : a.val < b.val) (u : Fin n) :
    [⟨wccQVar n m l a u, false⟩, ⟨wccQVar n m l b u, false⟩] ∈
      (weakCliqColSplitCNF n m l).toCNF :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨a, List.mem_finRange a, List.mem_flatMap.mpr ⟨b, List.mem_finRange b,
      by simp only [hab, ↓reduceIte]; exact List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩⟩⟩)))

private theorem wcc_axiomA3_mem (n m l : Nat) {a b : Fin m} (hab : a.val < b.val)
    {u v : Fin n} (huv : u ≠ v) :
    [⟨wccQVar n m l a u, false⟩, ⟨wccQVar n m l b v, false⟩, ⟨wccZVar n m l u v, true⟩] ∈
      (weakCliqColSplitCNF n m l).toCNF :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨a, List.mem_finRange a, List.mem_flatMap.mpr ⟨b, List.mem_finRange b,
      by
        simp only [hab, ↓reduceIte]
        exact List.mem_flatMap.mpr ⟨u, List.mem_finRange u, List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
          by simp only [huv, ne_eq, not_false_eq_true, ↓reduceIte]; exact List.mem_cons_self⟩⟩⟩⟩))

private theorem wcc_axiomB1_mem (n m l : Nat) (u : Fin n) :
    ((List.finRange l).map fun c => ⟨wccRVar n m l u c, true⟩) ∈
      (weakCliqColSplitCNF n m l).toCNF :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩))

private theorem wcc_axiomB2_mem (n m l : Nat) {u v : Fin n} (huv : u ≠ v) (c : Fin l) :
    [⟨wccRVar n m l u c, false⟩, ⟨wccRVar n m l v c, false⟩, ⟨wccZVar n m l u v, false⟩] ∈
      (weakCliqColSplitCNF n m l).toCNF :=
  List.mem_append_right _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨u, List.mem_finRange u, List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
      by simp only [huv, ne_eq, not_false_eq_true, ↓reduceIte]
         exact List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩⟩⟩))

private theorem wcc_dnfSize_le_of_width2 {N : Nat} (F : ResKDNF N) (hw : ∀ t ∈ F, t.length ≤ 2) :
    dnfSize F ≤ 3 * F.length + 1 := by
  induction F with
  | nil => simp [dnfSize]
  | cons t ts ih =>
      have ht : t.length ≤ 2 := hw t List.mem_cons_self
      have hts := ih fun s hs => hw s (List.mem_cons_of_mem t hs)
      simp only [dnfSize, termSize, List.length_cons, Nat.mul_add, Nat.mul_one] at hts ⊢; omega

private theorem wcc_pair_one_u {n m l k : Nat} (hk : 2 ≤ k) (a : Fin m) (u : Fin n)
    (rest : ResKDNF (m * n + n * l + n * n)) (hrest_pos : dnfPos rest)
    (hrest_w : ∀ t ∈ rest, t.length ≤ 2)
    (b : ResKBuilder k (weakCliqColSplitCNF n m l).toCNF) (iQ : Nat)
    (hiQ : b.derived[iQ]? = some ([⟨wccQVar n m l a u, true⟩] :: rest)) :
    let paired : ResKDNF (m * n + n * l + n * n) :=
      (List.finRange l).map fun c => [⟨wccQVar n m l a u, true⟩, ⟨wccRVar n m l u c, true⟩]
    ∃ (b' : ResKBuilder k (weakCliqColSplitCNF n m l).toCNF)
      (ext : List (ResKStep (m * n + n * l + n * n))) (iOut : Nat),
      b'.steps = b.steps ++ ext ∧
      b'.derived[iOut]? = some (paired ++ rest) ∧
      ext.length ≤ l + 2 ∧
      ∀ st ∈ ext, dnfPos st.dnf ∧ dnfSize st.dnf ≤ 3 * (l + rest.length) + 1 := by
  intro paired
  let cB1 : Clause (m * n + n * l + n * n) := (List.finRange l).map fun c => ⟨wccRVar n m l u c, true⟩
  let stAx : ResKStep (m * n + n * l + n * n) := .axiomClause cB1
  have hsvAx : stAx.isValid k (weakCliqColSplitCNF n m l).toCNF b.derived = true := by
    dsimp only [stAx, ResKStep.isValid]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, wcc_axiomB1_mem n m l u⟩
  let pAx := b.push stAx hsvAx
  have hstAx_pos : dnfPos stAx.dnf := fun t ht => by
    dsimp only [stAx, ResKStep.dnf, clauseToDNF, cB1] at ht
    obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp ht
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hlt; rfl
  have hstAx_sz : dnfSize stAx.dnf ≤ 3 * (l + rest.length) + 1 := by
    have h1 := wcc_dnfSize_le_of_width2 stAx.dnf fun t ht => by
      dsimp only [stAx, ResKStep.dnf, clauseToDNF, cB1] at ht
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht; simp
    have hlen : stAx.dnf.length = l := by simp [stAx, ResKStep.dnf, clauseToDNF, cB1]
    omega
  let initR : ResKDNF (m * n + n * l + n * n) :=
    ((List.finRange l).reverse.map fun c => [⟨wccRVar n m l u c, true⟩]) ++ [] ++ rest
  let stW : ResKStep (m * n + n * l + n * n) := .weaken pAx.1.2 initR
  have hinitR_w : ∀ t ∈ initR, t.length ≤ 2 := fun t ht => by
    rcases List.mem_append.mp ht with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; simp
      · cases h2
    · exact hrest_w t h3
  have hinitR_k : isKDNF k initR = true :=
    isKDNF_eq_true_iff.mpr fun t ht => le_trans (hinitR_w t ht) hk
  have hinitR_pos : dnfPos initR := fun t ht => by
    rcases List.mem_append.mp ht with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
      · cases h2
    · exact hrest_pos t h3
  have hsvW : stW.isValid k (weakCliqColSplitCNF n m l).toCNF pAx.1.1.derived = true := by
    dsimp only [stW, ResKStep.isValid]
    rw [pAx.2.2.2]; simp only [hinitR_k, Bool.true_and, List.all_eq_true]
    intro t ht
    dsimp only [stAx, ResKStep.dnf, clauseToDNF, cB1] at ht
    obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp ht
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hlt
    exact List.any_eq_true.mpr ⟨[⟨wccRVar n m l u c, true⟩],
      List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨c, List.mem_reverse.mpr hc, rfl⟩)),
      seg_termSubBool_self _⟩
  let pW := pAx.1.1.push stW hsvW
  have hstW_sz : dnfSize stW.dnf ≤ 3 * (l + rest.length) + 1 := by
    dsimp only [stW, ResKStep.dnf]
    have h1 := wcc_dnfSize_le_of_width2 initR hinitR_w
    have hlen : initR.length = l + rest.length := by simp [initR]
    omega
  have hloop : ∀ (cs : List (Fin l)) (done : ResKDNF (m * n + n * l + n * n)),
      dnfPos done → (∀ t ∈ done, t.length ≤ 2) → cs.length + done.length ≤ l →
      ∀ (cur : ResKBuilder k (weakCliqColSplitCNF n m l).toCNF) (iCur : Nat),
        cur.derived[iQ]? = some ([⟨wccQVar n m l a u, true⟩] :: rest) →
        cur.derived[iCur]? = some ((cs.map fun c => [⟨wccRVar n m l u c, true⟩]) ++ done ++ rest) →
        ∃ (fin : ResKBuilder k (weakCliqColSplitCNF n m l).toCNF)
          (ext : List (ResKStep (m * n + n * l + n * n))) (iFin : Nat),
          fin.steps = cur.steps ++ ext ∧
          fin.derived[iFin]? = some
            (((cs.reverse.map fun c => [⟨wccQVar n m l a u, true⟩, ⟨wccRVar n m l u c, true⟩]) ++
              done) ++ rest) ∧
          ext.length ≤ cs.length ∧
          ∀ st ∈ ext, dnfPos st.dnf ∧ dnfSize st.dnf ≤ 3 * (l + rest.length) + 1 := by
    intro cs
    induction cs with
    | nil =>
        intro done _ _ _ cur iCur _ hcur
        exact ⟨cur, [], iCur, (List.append_nil _).symm, by simpa using hcur, Nat.zero_le _,
          fun _ h => by cases h⟩
    | cons c cs' ih =>
        intro done hdone_pos hdone_w hlen cur iCur hQ hcur
        let tPair : ResKTerm (m * n + n * l + n * n) :=
          [⟨wccQVar n m l a u, true⟩, ⟨wccRVar n m l u c, true⟩]
        let done' : ResKDNF (m * n + n * l + n * n) := tPair :: done
        let Fnext : ResKDNF (m * n + n * l + n * n) :=
          (cs'.map fun c' => [⟨wccRVar n m l u c', true⟩]) ++ done' ++ rest
        let stAnd : ResKStep (m * n + n * l + n * n) :=
          .andIntro iQ iCur [⟨wccQVar n m l a u, true⟩] [⟨wccRVar n m l u c, true⟩] tPair Fnext
        have hFnext_w : ∀ t ∈ Fnext, t.length ≤ 2 := fun t ht => by
          rcases List.mem_append.mp ht with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; simp
            · rcases List.mem_cons.mp h2 with rfl | h2'
              · exact Nat.le_refl 2
              · exact hdone_w t h2'
          · exact hrest_w t h3
        have hFnext_k : isKDNF k Fnext = true :=
          isKDNF_eq_true_iff.mpr fun t ht => le_trans (hFnext_w t ht) hk
        have hFnext_pos : dnfPos Fnext := fun t ht => by
          rcases List.mem_append.mp ht with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
            · rcases List.mem_cons.mp h2 with rfl | h2'
              · rfl
              · exact hdone_pos t h2'
          · exact hrest_pos t h3
        have hsvAnd : stAnd.isValid k (weakCliqColSplitCNF n m l).toCNF cur.derived = true := by
          dsimp only [stAnd, ResKStep.isValid]
          rw [hQ, hcur]
          simp only [hFnext_k, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            Bool.or_eq_true]
          refine ⟨⟨⟨⟨⟨List.mem_cons_self, List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)⟩,
            List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)⟩, ?_⟩, ?_⟩, ?_⟩
          · intro lt hlt
            simp only [tPair, List.mem_cons, List.not_mem_nil, or_false] at hlt
            rcases hlt with rfl | rfl
            · exact Or.inl List.mem_cons_self
            · exact Or.inr List.mem_cons_self
          · intro s hs
            rcases List.mem_cons.mp hs with rfl | hs'
            · exact Or.inl rfl
            · exact Or.inr (List.mem_append_right _ hs')
          · intro s hs
            rcases List.mem_append.mp hs with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · rcases List.mem_cons.mp h1 with rfl | h1'
                · exact Or.inl rfl
                · exact Or.inr (List.mem_append_left _ (List.mem_append_left _ h1'))
              · exact Or.inr (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ h2)))
            · exact Or.inr (List.mem_append_right _ h3)
        let pAnd := cur.push stAnd hsvAnd
        have hstAnd_sz : dnfSize stAnd.dnf ≤ 3 * (l + rest.length) + 1 := by
          have h1 := wcc_dnfSize_le_of_width2 Fnext hFnext_w
          have hfl : Fnext.length ≤ l + rest.length := by
            simp only [Fnext, done', List.length_append, List.length_map, List.length_cons] at hlen ⊢
            omega
          exact le_trans h1 (by omega)
        obtain ⟨fin, extR, iFin, hstR, hderR, hlenR, hinvR⟩ :=
          ih done'
            (fun t ht => by
              rcases List.mem_cons.mp ht with rfl | ht'
              · rfl
              · exact hdone_pos t ht')
            (fun t ht => by
              rcases List.mem_cons.mp ht with rfl | ht'
              · exact Nat.le_refl 2
              · exact hdone_w t ht')
            (by simp only [done', List.length_cons] at hlen ⊢; omega)
            pAnd.1.1 pAnd.1.2 (seg_resK_lift pAnd.2.1 hQ) pAnd.2.2.2
        refine ⟨fin, stAnd :: extR, iFin, ?_, ?_, ?_, ?_⟩
        · rw [hstR, pAnd.2.1, List.append_assoc]; rfl
        · simpa only [done', List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
            List.append_assoc, List.singleton_append] using hderR
        · simp only [List.length_cons]; omega
        · intro st hst
          rcases List.mem_cons.mp hst with rfl | hst'
          · exact ⟨hFnext_pos, hstAnd_sz⟩
          · exact hinvR st hst'
  obtain ⟨fin, extL, iFin, hstL, hderL, hlenL, hinvL⟩ :=
    hloop (List.finRange l).reverse [] (fun _ h => by cases h) (fun _ h => by cases h)
      (by simp) pW.1.1 pW.1.2
      (seg_resK_lift pW.2.1 (seg_resK_lift pAx.2.1 hiQ)) pW.2.2.2
  refine ⟨fin, [stAx, stW] ++ extL, iFin, ?_, ?_, ?_, ?_⟩
  · rw [hstL, pW.2.1, pAx.2.1]; simp [List.append_assoc]
  · simpa only [List.reverse_reverse, List.append_nil, paired] using hderL
  · simp only [List.length_append, List.length_cons, List.length_nil] at hlenL ⊢
    rw [List.length_reverse, List.length_finRange] at hlenL; omega
  · intro st hst
    rcases List.mem_append.mp hst with h12 | h3
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h12
      rcases h12 with rfl | rfl
      · exact ⟨hstAx_pos, hstAx_sz⟩
      · exact ⟨hinitR_pos, hstW_sz⟩
    · exact hinvL st h3

private theorem wcc_derive_totality {n l k : Nat} (hn : 1 ≤ n) (hl : 1 ≤ l) (hk : 2 ≤ k)
    (a : Fin (l * l)) (b : ResKBuilder k (weakCliqColSplitCNF n (l * l) l).toCNF) :
    let D := wccSubst n l hn hl
    ∃ (b' : ResKBuilder k (weakCliqColSplitCNF n (l * l) l).toCNF)
      (ext : List (ResKStep (l * l * n + n * l + n * n))) (iOut : Nat),
      b'.steps = b.steps ++ ext ∧
      b'.derived[iOut]? = some (substDNFAt D (clauseToDNF (wphpTotalityClause (l * l) l a)) []) ∧
      ext.length ≤ n * (l + 3) + 2 ∧
      ∀ st ∈ ext, dnfPos st.dnf ∧ dnfSize st.dnf ≤ 3 * (n * l + n + l) + 1 := by
  intro D
  let m := l * l
  let cA1 : Clause (m * n + n * l + n * n) := (List.finRange n).map fun u => ⟨wccQVar n m l a u, true⟩
  let stA1 : ResKStep (m * n + n * l + n * n) := .axiomClause cA1
  have hsvA1 : stA1.isValid k (weakCliqColSplitCNF n m l).toCNF b.derived = true := by
    dsimp only [stA1, ResKStep.isValid]; simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, wcc_axiomA1_mem n m l a⟩
  let pA1 := b.push stA1 hsvA1
  have hstA1_pos : dnfPos stA1.dnf := fun t ht => by
    dsimp only [stA1, ResKStep.dnf, clauseToDNF, cA1] at ht
    obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp ht
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hlt; rfl
  have hstA1_sz : dnfSize stA1.dnf ≤ 3 * (n * l + n + l) + 1 := by
    have h1 := wcc_dnfSize_le_of_width2 stA1.dnf fun t ht => by
      dsimp only [stA1, ResKStep.dnf, clauseToDNF, cA1] at ht
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht; simp
    have hlen : stA1.dnf.length = n := by simp [stA1, ResKStep.dnf, clauseToDNF, cA1]
    omega
  have hUloop : ∀ (us : List (Fin n)) (acc : ResKDNF (m * n + n * l + n * n)),
      dnfPos acc → (∀ t ∈ acc, t.length ≤ 2) →
      (∀ t ∈ acc, ∃ (u : Fin n) (c : Fin l),
        t = [⟨wccQVar n m l a u, true⟩, ⟨wccRVar n m l u c, true⟩]) →
      us.length * l + acc.length ≤ n * l →
      us.length + acc.length ≤ n * l + n →
      ∀ (cur : ResKBuilder k (weakCliqColSplitCNF n m l).toCNF) (iCur : Nat),
        cur.derived[iCur]? = some ((us.map fun u => [⟨wccQVar n m l a u, true⟩]) ++ acc) →
        ∃ (fin : ResKBuilder k (weakCliqColSplitCNF n m l).toCNF)
          (ext : List (ResKStep (m * n + n * l + n * n))) (iFin : Nat)
          (accOut : ResKDNF (m * n + n * l + n * n)),
          fin.steps = cur.steps ++ ext ∧
          fin.derived[iFin]? = some accOut ∧
          (∀ t ∈ accOut, ∃ (u : Fin n) (c : Fin l),
            t = [⟨wccQVar n m l a u, true⟩, ⟨wccRVar n m l u c, true⟩]) ∧
          ext.length ≤ us.length * (l + 3) ∧
          ∀ st ∈ ext, dnfPos st.dnf ∧ dnfSize st.dnf ≤ 3 * (n * l + n + l) + 1 := by
    intro us
    induction us with
    | nil =>
        intro acc _ _ hmem _ _ cur iCur hcur
        exact ⟨cur, [], iCur, acc, (List.append_nil _).symm, by simpa using hcur, hmem,
          Nat.zero_le _, fun _ h => by cases h⟩
    | cons u us' ih =>
        intro acc hacc_pos hacc_w hacc_mem hlen1 hlen2 cur iCur hcur
        let rest := (us'.map fun u' => [⟨wccQVar n m l a u', true⟩]) ++ acc
        have hrest_pos : dnfPos rest := fun t ht => by
          rcases List.mem_append.mp ht with h1 | h2
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
          · exact hacc_pos t h2
        have hrest_w : ∀ t ∈ rest, t.length ≤ 2 := fun t ht => by
          rcases List.mem_append.mp ht with h1 | h2
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; simp
          · exact hacc_w t h2
        have hrest_len : rest.length ≤ n * l + n := by
          simp only [rest, List.length_append, List.length_map, List.length_cons] at hlen2 ⊢; omega
        obtain ⟨b1, ext1, i1, hst1, hder1, hlen_e1, hinv1⟩ :=
          wcc_pair_one_u hk a u rest hrest_pos hrest_w cur iCur
            (by simpa only [List.map_cons, List.cons_append, rest] using hcur)
        let paired : ResKDNF (m * n + n * l + n * n) :=
          (List.finRange l).map fun c => [⟨wccQVar n m l a u, true⟩, ⟨wccRVar n m l u c, true⟩]
        let acc' := paired ++ acc
        let nextF := (us'.map fun u' => [⟨wccQVar n m l a u', true⟩]) ++ acc'
        have hacc'_pos : dnfPos acc' := fun t ht => by
          rcases List.mem_append.mp ht with h1 | h2
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
          · exact hacc_pos t h2
        have hacc'_w : ∀ t ∈ acc', t.length ≤ 2 := fun t ht => by
          rcases List.mem_append.mp ht with h1 | h2
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; exact Nat.le_refl 2
          · exact hacc_w t h2
        have hacc'_mem : ∀ t ∈ acc', ∃ (u' : Fin n) (c : Fin l),
            t = [⟨wccQVar n m l a u', true⟩, ⟨wccRVar n m l u' c, true⟩] := fun t ht => by
          rcases List.mem_append.mp ht with h1 | h2
          · obtain ⟨c, _, rfl⟩ := List.mem_map.mp h1; exact ⟨u, c, rfl⟩
          · exact hacc_mem t h2
        have hnextF_w : ∀ t ∈ nextF, t.length ≤ 2 := fun t ht => by
          rcases List.mem_append.mp ht with h1 | h2
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; simp
          · exact hacc'_w t h2
        have hnextF_pos : dnfPos nextF := fun t ht => by
          rcases List.mem_append.mp ht with h1 | h2
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
          · exact hacc'_pos t h2
        have hnextF_k : isKDNF k nextF = true :=
          isKDNF_eq_true_iff.mpr fun t ht => le_trans (hnextF_w t ht) hk
        let stReord : ResKStep (m * n + n * l + n * n) := .weaken i1 nextF
        have hsvReord : stReord.isValid k (weakCliqColSplitCNF n m l).toCNF b1.derived = true := by
          dsimp only [stReord, ResKStep.isValid]; rw [hder1]
          simp only [hnextF_k, Bool.true_and, List.all_eq_true]
          intro t ht
          refine List.any_eq_true.mpr ⟨t, ?_, seg_termSubBool_self t⟩
          rcases List.mem_append.mp ht with h1 | h2
          · exact List.mem_append_right _ (List.mem_append_left _ h1)
          · rcases List.mem_append.mp h2 with h21 | h22
            · exact List.mem_append_left _ h21
            · exact List.mem_append_right _ (List.mem_append_right _ h22)
        let pR := b1.push stReord hsvReord
        have hlen1' : us'.length * l + acc'.length ≤ n * l := by
          simp only [acc', paired, List.length_append, List.length_map, List.length_finRange,
            List.length_cons, Nat.add_mul, Nat.one_mul] at hlen1 ⊢; omega
        have hlen2' : us'.length + acc'.length ≤ n * l + n := by
          have : us'.length ≤ us'.length * l := Nat.le_mul_of_pos_right _ hl
          omega
        have hstReord_sz : dnfSize stReord.dnf ≤ 3 * (n * l + n + l) + 1 := by
          have h1 := wcc_dnfSize_le_of_width2 nextF hnextF_w
          have hfl : nextF.length ≤ n * l + n := by
            simp only [nextF, List.length_append, List.length_map]; exact hlen2'
          exact le_trans h1 (by omega)
        obtain ⟨fin, ext2, iFin, accOut, hst2, hder2, hmemOut, hlen_e2, hinv2⟩ :=
          ih acc' hacc'_pos hacc'_w hacc'_mem hlen1' hlen2' pR.1.1 pR.1.2 pR.2.2.2
        refine ⟨fin, ext1 ++ [stReord] ++ ext2, iFin, accOut, ?_, hder2, hmemOut, ?_, ?_⟩
        · rw [hst2, pR.2.1, hst1]; simp [List.append_assoc]
        · simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_mul, Nat.one_mul]; omega
        · intro st hst
          rcases List.mem_append.mp hst with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · obtain ⟨hp, hs⟩ := hinv1 st h1; exact ⟨hp, by omega⟩
            · obtain rfl := List.mem_singleton.mp h2; exact ⟨hnextF_pos, hstReord_sz⟩
          · exact hinv2 st h3
  have hstart : pA1.1.1.derived[pA1.1.2]? =
      some (((List.finRange n).map fun u => [⟨wccQVar n m l a u, true⟩]) ++ []) := by
    rw [pA1.2.2.2, List.append_nil]; congr 1
    simp [stA1, ResKStep.dnf, clauseToDNF, cA1]
  obtain ⟨bU, extU, iU, accOut, hstU, hderU, hmemOut, hlenU, hinvU⟩ :=
    hUloop (List.finRange n) [] (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (by simp) (by simp) pA1.1.1 pA1.1.2 hstart
  let target := substDNFAt D (clauseToDNF (wphpTotalityClause m l a)) []
  have htarget_eq : target = substPosDNF D (clauseToDNF (wphpTotalityClause m l a)) := by
    dsimp only [target, substDNFAt, choiceNegDNF, List.flatMap_nil]; exact List.append_nil _
  have htarget_w : ∀ t ∈ target, t.length ≤ 2 := fun t ht => by
    rw [htarget_eq] at ht
    obtain ⟨s, hs, hts⟩ := List.mem_flatMap.mp ht
    have hs' := (List.mem_filter.mp hs).1
    obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hs'
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hlt
    dsimp only [substPosTerm] at hts
    obtain ⟨T, hT, hTU⟩ := List.mem_flatMap.mp hts
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hTU
    obtain rfl := List.mem_singleton.mp hU
    rw [List.append_nil]; exact D.width_le _ T hT
  have htarget_pos : dnfPos target := fun t ht => by
    rw [htarget_eq] at ht
    exact (substPosDNF_spec D (isKDNF_clauseToDNF (Nat.le_refl 1) _) t ht).1
  have htarget_k : isKDNF k target = true :=
    isKDNF_eq_true_iff.mpr fun t ht => le_trans (htarget_w t ht) hk
  have htarget_len : target.length ≤ n * l := by
    rw [htarget_eq]; dsimp only [substPosDNF]
    refine le_trans (wphp_flatMap_length_le_of _ _ n fun s hs => ?_) ?_
    · have hs' := (List.mem_filter.mp hs).1
      obtain ⟨lt, _, rfl⟩ := List.mem_map.mp hs'
      have h1 := substPosTerm_length_le D [lt]; simpa using h1
    · have hf : ((clauseToDNF (wphpTotalityClause m l a)).filter termIsPos).length ≤ l := by
        refine le_trans (List.length_filter_le _ _) ?_
        simp [clauseToDNF, wphpTotalityClause, ParallelKtAndWeakProofBarrier.weakPhpTotalityClause]
      rw [Nat.mul_comm n l]; exact Nat.mul_le_mul_right n hf
  let stFin : ResKStep (m * n + n * l + n * n) := .weaken iU target
  have hsvFin : stFin.isValid k (weakCliqColSplitCNF n m l).toCNF bU.derived = true := by
    dsimp only [stFin, ResKStep.isValid]; rw [hderU]
    simp only [htarget_k, Bool.true_and, List.all_eq_true]
    intro t ht
    obtain ⟨u, c, rfl⟩ := hmemOut t ht
    refine List.any_eq_true.mpr ⟨[⟨wccQVar n m l a u, true⟩, ⟨wccRVar n m l u c, true⟩], ?_,
      seg_termSubBool_self _⟩
    rw [htarget_eq]; dsimp only [substPosDNF]
    refine List.mem_flatMap.mpr ⟨[⟨wphpVar m l a c, true⟩], ?_, ?_⟩
    · exact List.mem_filter.mpr
        ⟨List.mem_map.mpr ⟨⟨wphpVar m l a c, true⟩,
          List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩, rfl⟩, rfl⟩
    · dsimp only [substPosTerm]
      refine List.mem_flatMap.mpr ⟨[⟨wccQVar n m l a u, true⟩, ⟨wccRVar n m l u c, true⟩], ?_,
        List.mem_map.mpr ⟨[], List.mem_cons_self, List.append_nil _⟩⟩
      dsimp only [D, wccSubst, m]
      simp only [decodeWphpPigeon_wphpVar, decodeWphpHole_wphpVar]
      exact List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩
  let pFin := bU.push stFin hsvFin
  have hstFin_sz : dnfSize stFin.dnf ≤ 3 * (n * l + n + l) + 1 :=
    le_trans (wcc_dnfSize_le_of_width2 target htarget_w) (by omega)
  refine ⟨pFin.1.1, [stA1] ++ extU ++ [stFin], pFin.1.2, ?_, pFin.2.2.2, ?_, ?_⟩
  · rw [pFin.2.1, hstU, pA1.2.1]; simp only [List.append_assoc]
  · simp only [List.length_append, List.length_cons, List.length_nil]
    rw [List.length_finRange] at hlenU; omega
  · intro st hst
    rcases List.mem_append.mp hst with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain rfl := List.mem_singleton.mp h1; exact ⟨hstA1_pos, hstA1_sz⟩
      · exact hinvU st h2
    · obtain rfl := List.mem_singleton.mp h3; exact ⟨htarget_pos, hstFin_sz⟩

private theorem wcc_negVars_injClause {m l : Nat} {a₁ a₂ : Fin m} (hab : a₁.val < a₂.val)
    (c : Fin l) :
    negVarsOfDNF (clauseToDNF (wphpInjectivityClause m l a₁ a₂ c)) =
      [wphpVar m l a₁ c, wphpVar m l a₂ c] := by
  have hne : wphpVar m l a₁ c ≠ wphpVar m l a₂ c := fun h => by
    have h1 := (wphpVar_inj h).1; omega
  change ([wphpVar m l a₁ c, wphpVar m l a₂ c]).dedup = [wphpVar m l a₁ c, wphpVar m l a₂ c]
  exact List.Nodup.dedup (by simp [hne])

private theorem wcc_derive_inj_choice {n l k : Nat} (hn : 1 ≤ n) (hl : 1 ≤ l) (hk : 4 ≤ k)
    {a₁ a₂ : Fin (l * l)} (hab : a₁.val < a₂.val) (col : Fin l)
    (ch : List (Fin (l * l * l) × ResKTerm (l * l * n + n * l + n * n)))
    (hch : ch ∈ allChoices (wccSubst n l hn hl)
      (negVarsOfDNF (clauseToDNF (wphpInjectivityClause (l * l) l a₁ a₂ col))))
    (b : ResKBuilder k (weakCliqColSplitCNF n (l * l) l).toCNF) :
    let D := wccSubst n l hn hl
    ∃ (b' : ResKBuilder k (weakCliqColSplitCNF n (l * l) l).toCNF)
      (ext : List (ResKStep (l * l * n + n * l + n * n))) (iOut : Nat),
      b'.steps = b.steps ++ ext ∧
      b'.derived[iOut]? = some (substDNFAt D (clauseToDNF (wphpInjectivityClause (l * l) l a₁ a₂ col)) ch) ∧
      ext.length ≤ 4 ∧
      ∀ st ∈ ext, noCompoundNegDNF st.dnf = true ∧ negWidthDNF st.dnf ≤ 4 ∧ dnfSize st.dnf ≤ 16 := by
  intro D
  let m := l * l
  let V := m * n + n * l + n * n
  let cnf := (weakCliqColSplitCNF n m l).toCNF
  rw [wcc_negVars_injClause hab col] at hch
  dsimp only [allChoices] at hch
  obtain ⟨T₁, hT₁, h1⟩ := List.mem_flatMap.mp hch
  obtain ⟨rest, hrest, rfl⟩ := List.mem_map.mp h1
  obtain ⟨T₂, hT₂, h2⟩ := List.mem_flatMap.mp hrest
  obtain ⟨rest2, hrest2, rfl⟩ := List.mem_map.mp h2
  obtain rfl := List.mem_singleton.mp hrest2
  dsimp only [wccSubst] at hT₁ hT₂
  simp only [decodeWphpPigeon_wphpVar, decodeWphpHole_wphpVar] at hT₁ hT₂
  obtain ⟨u₁, _, rfl⟩ := List.mem_map.mp hT₁
  obtain ⟨u₂, _, rfl⟩ := List.mem_map.mp hT₂
  let target : ResKDNF V :=
    [[⟨wccQVar n m l a₁ u₁, false⟩], [⟨wccRVar n m l u₁ col, false⟩],
     [⟨wccQVar n m l a₂ u₂, false⟩], [⟨wccRVar n m l u₂ col, false⟩]]
  have htarget_eq : substDNFAt D (clauseToDNF (wphpInjectivityClause m l a₁ a₂ col))
      [(wphpVar m l a₁ col, [⟨wccQVar n m l a₁ u₁, true⟩, ⟨wccRVar n m l u₁ col, true⟩]),
       (wphpVar m l a₂ col, [⟨wccQVar n m l a₂ u₂, true⟩, ⟨wccRVar n m l u₂ col, true⟩])] = target := by
    rfl
  rw [htarget_eq]
  have htarget_k : isKDNF k target = true := by
    refine isKDNF_eq_true_iff.mpr fun t ht => ?_
    simp only [target, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> (simp only [List.length_singleton]; omega)
  have htarget_nn : noCompoundNegDNF target = true := by
    refine List.all_eq_true.mpr fun t ht => ?_
    simp only [target, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> rfl
  have htarget_nw : negWidthDNF target ≤ 4 := by
    dsimp only [negWidthDNF, negVarsOfDNF, target]
    exact le_trans (List.Sublist.length_le (List.dedup_sublist _)) (by simp)
  have htarget_sz : dnfSize target ≤ 16 := by simp [target, dnfSize, termSize]
  by_cases hu : u₁ = u₂
  · subst hu
    let cA2 : Clause V := [⟨wccQVar n m l a₁ u₁, false⟩, ⟨wccQVar n m l a₂ u₁, false⟩]
    let stA2 : ResKStep V := .axiomClause cA2
    have hsvA2 : stA2.isValid k cnf b.derived = true := by
      dsimp only [stA2, ResKStep.isValid]; simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, wcc_axiomA2_mem n m l hab u₁⟩
    let pA2 := b.push stA2 hsvA2
    let stW : ResKStep V := .weaken pA2.1.2 target
    have hsvW : stW.isValid k cnf pA2.1.1.derived = true := by
      dsimp only [stW, ResKStep.isValid]; rw [pA2.2.2.2]
      simp only [htarget_k, Bool.true_and, List.all_eq_true]
      intro t ht
      simp only [stA2, ResKStep.dnf, clauseToDNF, cA2, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact List.any_eq_true.mpr ⟨_, List.mem_cons_self, seg_termSubBool_self _⟩
      · exact List.any_eq_true.mpr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
          seg_termSubBool_self _⟩
    let pW := pA2.1.1.push stW hsvW
    refine ⟨pW.1.1, [stA2, stW], pW.1.2, by rw [pW.2.1, pA2.2.1, List.append_assoc]; rfl,
      pW.2.2.2, by simp, fun st hst => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl
    · refine ⟨?_, ?_, by simp [stA2, ResKStep.dnf, clauseToDNF, cA2, dnfSize, termSize]⟩
      · refine List.all_eq_true.mpr fun t ht => ?_
        simp only [stA2, ResKStep.dnf, clauseToDNF, cA2, List.map_cons, List.map_nil,
          List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> rfl
      · exact le_trans (seg_clauseNegWidth_le_length cA2) (by simp [cA2])
    · exact ⟨htarget_nn, htarget_nw, htarget_sz⟩
  · let cA3 : Clause V := [⟨wccQVar n m l a₁ u₁, false⟩, ⟨wccQVar n m l a₂ u₂, false⟩, ⟨wccZVar n m l u₁ u₂, true⟩]
    let cB2 : Clause V := [⟨wccRVar n m l u₁ col, false⟩, ⟨wccRVar n m l u₂ col, false⟩, ⟨wccZVar n m l u₁ u₂, false⟩]
    let stA3 : ResKStep V := .axiomClause cA3
    have hsvA3 : stA3.isValid k cnf b.derived = true := by
      dsimp only [stA3, ResKStep.isValid]; simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, wcc_axiomA3_mem n m l hab hu⟩
    let pA3 := b.push stA3 hsvA3
    let stB2 : ResKStep V := .axiomClause cB2
    have hsvB2 : stB2.isValid k cnf pA3.1.1.derived = true := by
      dsimp only [stB2, ResKStep.isValid]; simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, wcc_axiomB2_mem n m l hu col⟩
    let pB2 := pA3.1.1.push stB2 hsvB2
    let stCut : ResKStep V := .cut pA3.1.2 pB2.1.2 [⟨wccZVar n m l u₁ u₂, true⟩] target
    have hsvCut : stCut.isValid k cnf pB2.1.1.derived = true := by
      dsimp only [stCut, ResKStep.isValid]
      rw [seg_resK_lift pB2.2.1 pA3.2.2.2, pB2.2.2.2]
      simp only [htarget_k, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true]
      refine ⟨⟨by simp; omega, ?_⟩, ?_⟩
      · intro s hs
        simp only [stA3, ResKStep.dnf, clauseToDNF, cA3, List.map_cons, List.map_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl
        · exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        · exact Or.inl rfl
      · intro s hs
        simp only [stB2, ResKStep.dnf, clauseToDNF, cB2, List.map_cons, List.map_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl
        · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)))
        · exact Or.inl (List.any_eq_true.mpr
            ⟨⟨wccZVar n m l u₁ u₂, true⟩, List.mem_cons_self, by simp [negLit]⟩)
    let pCut := pB2.1.1.push stCut hsvCut
    refine ⟨pCut.1.1, [stA3, stB2, stCut], pCut.1.2,
      by rw [pCut.2.1, pB2.2.1, pA3.2.1]; simp [List.append_assoc], pCut.2.2.2, by simp, fun st hst => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl
    · refine ⟨?_, le_trans (seg_clauseNegWidth_le_length cA3) (by simp [cA3]),
        by simp [stA3, ResKStep.dnf, clauseToDNF, cA3, dnfSize, termSize]⟩
      refine List.all_eq_true.mpr fun t ht => ?_
      simp only [stA3, ResKStep.dnf, clauseToDNF, cA3, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> rfl
    · refine ⟨?_, le_trans (seg_clauseNegWidth_le_length cB2) (by simp [cB2]),
        by simp [stB2, ResKStep.dnf, clauseToDNF, cB2, dnfSize, termSize]⟩
      refine List.all_eq_true.mpr fun t ht => ?_
      simp only [stB2, ResKStep.dnf, clauseToDNF, cB2, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> rfl
    · exact ⟨htarget_nn, htarget_nw, htarget_sz⟩

private theorem wcc_pre_derivation {n l k : Nat} (hn : 1 ≤ n) (hl : 2 ≤ l) (hk : 4 ≤ k) :
    let D := wccSubst n l hn (by omega)
    let cnf' := (weakCliqColSplitCNF n (l * l) l).toCNF
    ∃ b₀ : ResKBuilder k cnf',
      (∀ s ∈ b₀.steps, noCompoundNegDNF s.dnf = true ∧ negWidthDNF s.dnf ≤ 4) ∧
      (∀ c ∈ wphpSurplusCNF (l * l) l, ∀ ch ∈ allChoices D (negVarsOfDNF (clauseToDNF c)),
        ∃ idx : Nat, b₀.derived[idx]? = some (substDNFAt D (clauseToDNF c) ch)) ∧
      b₀.steps.length ≤ l * l * (n * (l + 3) + 2) + l * l * (l * l) * l * (n * n * 4) ∧
      resKStepsSymbolSize b₀.steps ≤
        (l * l * (n * (l + 3) + 2) + l * l * (l * l) * l * (n * n * 4)) *
          (3 * (n * l + n + l) + 16) := by
  intro D cnf'
  let m := l * l
  let V := m * n + n * l + n * n
  let M_sz := 3 * (n * l + n + l) + 16
  have hTotAll : ∀ (as : List (Fin m)) (b : ResKBuilder k cnf'),
      ∃ (b' : ResKBuilder k cnf') (ext : List (ResKStep V)),
        b'.steps = b.steps ++ ext ∧
        (∀ a ∈ as, ∃ idx : Nat, b'.derived[idx]? =
          some (substDNFAt D (clauseToDNF (wphpTotalityClause m l a)) [])) ∧
        ext.length ≤ as.length * (n * (l + 3) + 2) ∧
        ∀ st ∈ ext, noCompoundNegDNF st.dnf = true ∧ negWidthDNF st.dnf ≤ 4 ∧ dnfSize st.dnf ≤ M_sz := by
    intro as
    induction as with
    | nil =>
        intro b; exact ⟨b, [], (List.append_nil _).symm, (fun _ h => by cases h),
          Nat.zero_le _, (fun _ h => by cases h)⟩
    | cons a rest ih =>
        intro b
        obtain ⟨b1, ext1, i1, hst1, hder1, hlen1, hinv1⟩ :=
          wcc_derive_totality hn (by omega) (by omega) a b
        obtain ⟨b2, ext2, hst2, hder2, hlen2, hinv2⟩ := ih b1
        refine ⟨b2, ext1 ++ ext2, by rw [hst2, hst1, List.append_assoc], fun a' ha' => ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp ha' with rfl | ha''
          · exact ⟨i1, seg_resK_lift hst2 hder1⟩
          · exact hder2 a' ha''
        · simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
        · intro st hst
          rcases List.mem_append.mp hst with h1 | h2
          · obtain ⟨hp, hs⟩ := hinv1 st h1
            exact ⟨dnfPos_noCompoundNeg hp, by rw [dnfPos_negWidth_zero hp]; exact Nat.zero_le 4, by omega⟩
          · exact hinv2 st h2
  have hInjChList : ∀ (a₁ a₂ : Fin m) (hab : a₁.val < a₂.val) (col : Fin l)
      (chs : List (List (Fin (m * l) × ResKTerm V)))
      (_hchs : ∀ ch ∈ chs, ch ∈ allChoices D (negVarsOfDNF (clauseToDNF (wphpInjectivityClause m l a₁ a₂ col))))
      (b : ResKBuilder k cnf'),
      ∃ (b' : ResKBuilder k cnf') (ext : List (ResKStep V)),
        b'.steps = b.steps ++ ext ∧
        (∀ ch ∈ chs, ∃ idx : Nat, b'.derived[idx]? =
          some (substDNFAt D (clauseToDNF (wphpInjectivityClause m l a₁ a₂ col)) ch)) ∧
        ext.length ≤ chs.length * 4 ∧
        ∀ st ∈ ext, noCompoundNegDNF st.dnf = true ∧ negWidthDNF st.dnf ≤ 4 ∧ dnfSize st.dnf ≤ M_sz := by
    intro a₁ a₂ hab col chs
    induction chs with
    | nil =>
        intro _ b; exact ⟨b, [], (List.append_nil _).symm, (fun _ h => by cases h),
          Nat.zero_le _, (fun _ h => by cases h)⟩
    | cons ch rest ih =>
        intro hchs b
        obtain ⟨b1, ext1, i1, hst1, hder1, hlen1, hinv1⟩ :=
          wcc_derive_inj_choice hn (by omega) hk hab col ch (hchs ch List.mem_cons_self) b
        obtain ⟨b2, ext2, hst2, hder2, hlen2, hinv2⟩ :=
          ih (fun x hx => hchs x (List.mem_cons_of_mem ch hx)) b1
        refine ⟨b2, ext1 ++ ext2, by rw [hst2, hst1, List.append_assoc], fun ch' hch' => ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp hch' with rfl | hch''
          · exact ⟨i1, seg_resK_lift hst2 hder1⟩
          · exact hder2 ch' hch''
        · simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
        · intro st hst
          rcases List.mem_append.mp hst with h1 | h2
          · obtain ⟨hnn, hnw, hsz⟩ := hinv1 st h1; exact ⟨hnn, hnw, by omega⟩
          · exact hinv2 st h2
  let allTriples : List (Fin m × Fin m × Fin l) :=
    (List.finRange m).flatMap fun a₁ =>
      (List.finRange m).flatMap fun a₂ =>
        (List.finRange l).map fun col => (a₁, a₂, col)
  have hTriples_len : allTriples.length ≤ m * m * l := by
    dsimp only [allTriples]
    refine le_trans (wphp_flatMap_length_le_of _ _ (m * l) fun _ _ => ?_) ?_
    · exact le_trans (wphp_flatMap_length_le_of _ _ l fun _ _ => by simp) (by simp)
    · rw [List.length_finRange, ← Nat.mul_assoc]
  have hInjAll : ∀ (ts : List (Fin m × Fin m × Fin l)) (b : ResKBuilder k cnf'),
      ∃ (b' : ResKBuilder k cnf') (ext : List (ResKStep V)),
        b'.steps = b.steps ++ ext ∧
        (∀ tr ∈ ts, tr.1.val < tr.2.1.val →
          ∀ ch ∈ allChoices D (negVarsOfDNF (clauseToDNF (wphpInjectivityClause m l tr.1 tr.2.1 tr.2.2))),
            ∃ idx : Nat, b'.derived[idx]? =
              some (substDNFAt D (clauseToDNF (wphpInjectivityClause m l tr.1 tr.2.1 tr.2.2)) ch)) ∧
        ext.length ≤ ts.length * (n * n * 4) ∧
        ∀ st ∈ ext, noCompoundNegDNF st.dnf = true ∧ negWidthDNF st.dnf ≤ 4 ∧ dnfSize st.dnf ≤ M_sz := by
    intro ts
    induction ts with
    | nil =>
        intro b; exact ⟨b, [], (List.append_nil _).symm, (fun _ h => by cases h),
          Nat.zero_le _, (fun _ h => by cases h)⟩
    | cons tr rest ih =>
        intro b
        by_cases hab : tr.1.val < tr.2.1.val
        · let chList := allChoices D (negVarsOfDNF (clauseToDNF (wphpInjectivityClause m l tr.1 tr.2.1 tr.2.2)))
          have hchList_len : chList.length ≤ n * n := by
            dsimp only [chList]
            rw [wcc_negVars_injClause hab tr.2.2]
            have h1 := allChoices_length_le D [wphpVar m l tr.1 tr.2.2, wphpVar m l tr.2.1 tr.2.2]
            simpa [Nat.pow_two] using h1
          obtain ⟨b1, ext1, hst1, hder1, hlen1, hinv1⟩ :=
            hInjChList tr.1 tr.2.1 hab tr.2.2 chList (fun _ h => h) b
          obtain ⟨b2, ext2, hst2, hder2, hlen2, hinv2⟩ := ih b1
          refine ⟨b2, ext1 ++ ext2, by rw [hst2, hst1, List.append_assoc], fun tr' htr' hab' ch hch => ?_, ?_, ?_⟩
          · rcases List.mem_cons.mp htr' with rfl | htr''
            · obtain ⟨idx, hidx⟩ := hder1 ch hch; exact ⟨idx, seg_resK_lift hst2 hidx⟩
            · exact hder2 tr' htr'' hab' ch hch
          · simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
            have : chList.length * 4 ≤ n * n * 4 := Nat.mul_le_mul_right 4 hchList_len
            omega
          · intro st hst
            rcases List.mem_append.mp hst with h1 | h2
            · exact hinv1 st h1
            · exact hinv2 st h2
        · obtain ⟨b2, ext2, hst2, hder2, hlen2, hinv2⟩ := ih b
          refine ⟨b2, ext2, hst2, fun tr' htr' hab' ch hch => ?_, ?_, hinv2⟩
          · rcases List.mem_cons.mp htr' with rfl | htr''
            · exact absurd hab' hab
            · exact hder2 tr' htr'' hab' ch hch
          · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  let bEmpty := ResKBuilder.empty k cnf'
  obtain ⟨b1, ext1, hst1, hder1, hlen1, hinv1⟩ := hTotAll (List.finRange m) bEmpty
  obtain ⟨b2, ext2, hst2, hder2, hlen2, hinv2⟩ := hInjAll allTriples b1
  have hb2_steps : b2.steps = ext1 ++ ext2 := by
    have hb0 : bEmpty.steps = [] := rfl
    rw [hst2, hst1, hb0, List.nil_append]
  have hall_inv : ∀ st ∈ b2.steps, noCompoundNegDNF st.dnf = true ∧ negWidthDNF st.dnf ≤ 4 ∧
      dnfSize st.dnf ≤ M_sz := by
    intro st hst; rw [hb2_steps] at hst
    rcases List.mem_append.mp hst with h1 | h2
    · exact hinv1 st h1
    · exact hinv2 st h2
  have hb2_len : b2.steps.length ≤ m * (n * (l + 3) + 2) + m * m * l * (n * n * 4) := by
    rw [hb2_steps, List.length_append]
    rw [List.length_finRange] at hlen1
    have h2 : ext2.length ≤ m * m * l * (n * n * 4) :=
      le_trans hlen2 (Nat.mul_le_mul_right _ hTriples_len)
    omega
  refine ⟨b2, fun s hs => ⟨(hall_inv s hs).1, (hall_inv s hs).2.1⟩, fun c hc ch hch => ?_,
    hb2_len, ?_⟩
  · dsimp only [wphpSurplusCNF, ParallelKtAndWeakProofBarrier.weakPhpCNF] at hc
    rcases List.mem_append.mp hc with hTot | hInj
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hTot
      have hneg0 : negVarsOfDNF (clauseToDNF (wphpTotalityClause (l * l) l a)) = [] := by
        have h0 := seg_clauseNegWidth_pos_eq_zero (wphpTotalityClause (l * l) l a) fun lt hlt => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hlt; rfl
        exact List.eq_nil_of_length_eq_zero h0
      change ch ∈ allChoices D (negVarsOfDNF (clauseToDNF (wphpTotalityClause (l * l) l a))) at hch
      rw [hneg0] at hch
      obtain rfl := List.mem_singleton.mp hch
      obtain ⟨idx, hidx⟩ := hder1 a ha
      exact ⟨idx, seg_resK_lift hst2 hidx⟩
    · obtain ⟨a₁, ha₁, h1⟩ := List.mem_flatMap.mp hInj
      obtain ⟨a₂, ha₂f, h2⟩ := List.mem_flatMap.mp h1
      have ha₂ : a₂ ∈ List.finRange m := (List.mem_filter.mp ha₂f).1
      have hab : a₁.val < a₂.val := of_decide_eq_true (List.mem_filter.mp ha₂f).2
      obtain ⟨col, hcol, rfl⟩ := List.mem_map.mp h2
      have htr : (a₁, a₂, col) ∈ allTriples :=
        List.mem_flatMap.mpr ⟨a₁, ha₁, List.mem_flatMap.mpr ⟨a₂, ha₂,
          List.mem_map.mpr ⟨col, hcol, rfl⟩⟩⟩
      exact hder2 (a₁, a₂, col) htr hab ch hch
  · exact le_trans (seg_resKStepsSymbolSize_le_mul b2.steps fun s hs => (hall_inv s hs).2.2)
      (Nat.mul_le_mul_right M_sz hb2_len)

private theorem seg_pow_mul {a b e₁ e₂ : Nat} (ha : a ≤ 2 ^ e₁) (hb : b ≤ 2 ^ e₂) :
    a * b ≤ 2 ^ (e₁ + e₂) :=
  le_trans (Nat.mul_le_mul ha hb) (Nat.le_of_eq (Nat.pow_add 2 e₁ e₂).symm)

private theorem seg_pow_mul_le {a b e₁ e₂ f : Nat}
    (ha : a ≤ 2 ^ e₁) (hb : b ≤ 2 ^ e₂) (hf : e₁ + e₂ ≤ f) : a * b ≤ 2 ^ f :=
  le_trans (seg_pow_mul ha hb) (Nat.pow_le_pow_right (by decide) hf)

private theorem seg_pow_add2_le {a b e f : Nat}
    (ha : a ≤ 2 ^ e) (hb : b ≤ 2 ^ e) (hf : e + 1 ≤ f) : a + b ≤ 2 ^ f := by
  have h2 : 2 ^ e + 2 ^ e = 2 ^ (e + 1) := by rw [Nat.pow_succ, Nat.mul_two]
  have hle : 2 ^ (e + 1) ≤ 2 ^ f := Nat.pow_le_pow_right (by decide) hf
  omega

private theorem seg_pow_add4_le {a b c d e f : Nat}
    (ha : a ≤ 2 ^ e) (hb : b ≤ 2 ^ e) (hc : c ≤ 2 ^ e) (hd : d ≤ 2 ^ e) (hf : e + 2 ≤ f) :
    a + b + c + d ≤ 2 ^ f := by
  have h4 : 4 * 2 ^ e = 2 ^ (e + 2) := by
    calc 4 * 2 ^ e = 2 ^ 2 * 2 ^ e := rfl
      _ = 2 ^ (e + 2) := by rw [← Nat.pow_add]; congr 1; omega
  have hle : 2 ^ (e + 2) ≤ 2 ^ f := Nat.pow_le_pow_right (by decide) hf
  omega

private theorem seg_resK_lineCount_le_symbolSize {N k : Nat} {cnf : CNF N} (π : ResKProof k cnf) :
    π.lineCount ≤ π.symbolSize := by
  dsimp only [ResKProof.lineCount, ResKProof.symbolSize]
  have hlen : ∀ xs : List (ResKStep N), xs.length ≤ resKStepsSymbolSize xs := by
    intro xs; induction xs with
    | nil => simp [resKStepsSymbolSize]
    | cons x xs ih =>
        have hx : 1 ≤ dnfSize x.dnf := one_le_dnfSize x.dnf
        simp only [resKStepsSymbolSize, List.length_cons]; omega
  have := hlen π.steps; omega

private theorem sep2_width_embed_le (t : Nat) (ht : 8 ≤ t) :
    (ceilLog2 (sep2L t) + 2) * 2 ≤ 1 * (ceilLog2 (segNumVars (sep2BaseVars t) (sep2BlowupM t)) + 2) := by
  let r := ceilLog2 t
  have hr3 : 3 ≤ r := by
    have h := ceilLog2_mono 8 t ht; have h8 : ceilLog2 8 = 3 := ceilLog2_two_pow 3; omega
  have htr : t ≤ 2 ^ r := le_two_pow_ceilLog2 t (by omega)
  have hl_le : sep2L t ≤ 2 ^ (2 * r) := by
    dsimp only [sep2L]; rw [Nat.pow_two]; exact seg_pow_mul_le htr htr (by omega)
  have hcl_l : ceilLog2 (sep2L t) ≤ 2 * r := by
    have h := ceilLog2_mono _ _ hl_le; rwa [ceilLog2_two_pow] at h
  have h2r_le : 2 ^ r ≤ 2 * t := by
    have hpred : 2 ^ (r - 1) < t :=
      PNP.KrajicekResKWPHPExpanderCore.kr_two_pow_ceilLog2_pred_lt t (by omega)
    have h1 : 2 ^ r = 2 ^ (r - 1) * 2 := by
      have : r = (r - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.pow_succ]
    omega
  have hpow_le_n : 2 ^ (4 * r + 2) ≤ sep2N t := by
    have h4 : 2 ^ (4 * r + 2) = 4 * (2 ^ r) ^ 4 := by
      rw [Nat.pow_add, Nat.mul_comm, ← Nat.pow_mul, Nat.mul_comm r 4]
    have h4t : 4 * (2 ^ r) ^ 4 ≤ 64 * t ^ 4 := by
      calc 4 * (2 ^ r) ^ 4 ≤ 4 * (2 * t) ^ 4 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h2r_le 4)
        _ = 64 * t ^ 4 := by ring
    have ht4 : t ^ 4 ≤ t ^ 11 := Nat.pow_le_pow_right (by omega) (by decide)
    dsimp only [sep2N]; omega
  have hn_le_V : sep2N t ≤ sep2BaseVars t := by
    dsimp only [sep2BaseVars]
    have h1 : 1 ≤ sep2N t := by dsimp only [sep2N]; have := Nat.one_le_pow 11 t (by omega); omega
    have h2 : sep2N t ≤ sep2N t * sep2N t := Nat.le_mul_of_pos_right _ h1
    omega
  have hV_le_N : sep2BaseVars t ≤ segNumVars (sep2BaseVars t) (sep2BlowupM t) := by
    dsimp only [segNumVars]
    have hp := segerlindPrime_ge (sep2BaseVars t) (sep2BlowupM t)
    have h1 : sep2BaseVars t ≤ sep2BaseVars t * sep2BlowupM t :=
      Nat.le_mul_of_pos_right _ (sep2BlowupM_pos t (by omega))
    have h2 : sep2BaseVars t ≤ segerlindPrime (sep2BaseVars t) (sep2BlowupM t) :=
      le_trans h1 (le_trans (Nat.le_max_right 5 _) hp)
    exact le_trans h2 (Nat.le_mul_self _)
  have hcl_N : 4 * r + 2 ≤ ceilLog2 (segNumVars (sep2BaseVars t) (sep2BlowupM t)) := by
    have h := ceilLog2_mono _ _ (le_trans hpow_le_n (le_trans hn_le_V hV_le_N))
    rwa [ceilLog2_two_pow] at h
  rw [Nat.one_mul]; omega

private theorem seg_r_quad_le (r : Nat) (hr : 3 ≤ r) :
    25 ≤ (r + 2) ^ 2 ∧ 132 * r + 114 ≤ 100 * (r + 2) ^ 2 ∧
    (44 * r + 38) * (4 * r + 4) ≤ 260 * (r + 2) ^ 2 ∧
    (11 * r + 8) * (2 * r + 2) ≤ 30 * (r + 2) ^ 2 ∧
    3 * (44 * r + 38) ≤ 100 * (r + 2) ^ 2 ∧ 45 * r + 35 ≤ 20 * (r + 2) ^ 2 ∧
    30 * r + 19 ≤ 10 * (r + 2) ^ 2 ∧ 56 * r + 51 ≤ 100 * (r + 2) ^ 2 ∧
    4 * r + 5 ≤ 5 * (r + 2) ^ 2 := by
  have hE : (r + 2) ^ 2 = r * r + 4 * r + 4 := by ring
  have h1 : (44 * r + 38) * (4 * r + 4) = 176 * (r * r) + 328 * r + 152 := by ring
  have h2 : (11 * r + 8) * (2 * r + 2) = 22 * (r * r) + 38 * r + 16 := by ring
  have hr2 : 9 ≤ r * r := Nat.mul_le_mul hr hr
  omega

/-- **Quasipolynomial `Res(O(log N))` Upper Bound on `sep2PermWeakCliqColCNF`:**
For every `t ≥ 8`, `sep2PermWeakCliqColCNF t ht` has a `resLogNCNFSystem` (`Res(⌈log₂ N⌉ + 2)`)
refutation `π` whose total instance-plus-proof measure satisfies
`resLogNCNFSystem.size π + cnfSize (sep2PermWeakCliqColCNF t ht) + N + 2 ≤ 2 ^ (4000 * (ceilLog2 t + 2) ^ 2)`. -/
theorem permWeakCliqCol_resLog_quasipoly (t : Nat) (ht : 8 ≤ t) :
    let N := segNumVars (sep2BaseVars t) (sep2BlowupM t)
    let cnf := sep2PermWeakCliqColCNF t ht
    ∃ π : resLogNCNFSystem.Proof cnf,
      resLogNCNFSystem.size π + cnfSize cnf + N + 2 ≤ 2 ^ (4000 * (ceilLog2 t + 2) ^ 2) := by
  intro N cnf
  let l := sep2L t; let m := sep2M t; let n := sep2N t
  let V := sep2BaseVars t; let mB := sep2BlowupM t
  let S := weakCliqColSplitCNF n m l
  let r := ceilLog2 t; let E := (r + 2) ^ 2
  have hr3 : 3 ≤ r := by
    have h := ceilLog2_mono 8 t ht; have h8 : ceilLog2 8 = 3 := ceilLog2_two_pow 3; omega
  have hQ := seg_r_quad_le r hr3
  have htr : t ≤ 2 ^ r := le_two_pow_ceilLog2 t (by omega)
  have hl2 : 2 ≤ l := by dsimp only [l, sep2L]; rw [Nat.pow_two]; exact le_trans (by decide) (Nat.mul_le_mul ht ht)
  have hn1 : 1 ≤ n := by dsimp only [n, sep2N]; have := Nat.one_le_pow 11 t (by omega); omega
  have hmB1 : 1 ≤ mB := sep2BlowupM_pos t (by omega)
  let k₀ := ceilLog2 l + 2; let k := k₀ * 2
  obtain ⟨p0, hp0_nn, hp0_nw, hp0_sz⟩ := segerlind_thm31_wphpSq_resLog_noCompoundNeg l hl2
  obtain ⟨b₀, hb₀_inv, hb₀_ax, _, hb₀_sym⟩ := wcc_pre_derivation (k := k) hn1 hl2 (by omega)
  obtain ⟨p1, hp1_nn, hp1_nw, _, hp1_sym⟩ :=
    segerlind_lemma8_subst_resK (k₀ := k₀) (k₁ := 2) (W_neg := k) (by omega) (by decide)
      (wccSubst n l hn1 (by omega)) (Nat.le_refl k) p0 hp0_nn hp0_nw b₀
      (fun s hs => (hb₀_inv s hs).1) (fun s hs => le_trans (hb₀_inv s hs).2 (by omega)) hb₀_ax
  obtain ⟨hS_cb, hS_len⟩ := weakCliqColSplitCNF_clause_bounds n m l
  obtain ⟨p2, _, _, _, hp2_sym⟩ :=
    segerlind_cor9_orify_resK (k := k) (m := mB) (w := k) (L_c := n + l + 3) (by omega) hmB1
      (fun c hc => le_trans (hS_cb c hc).1 (by omega)) (fun c hc => (hS_cb c hc).2)
      p1 hp1_nn hp1_nw
  obtain ⟨p3, _, hp3_sym⟩ := segerlind_lemma12_permBlowup_resK (by omega) hmB1 p2
  refine ⟨resK_embed_le (sep2_width_embed_le t ht) p3, ?_⟩
  change p3.symbolSize + cnfSize cnf + N + 2 ≤ 2 ^ (4000 * E)
  have hl_p : l ≤ 2 ^ (2 * r) := by
    dsimp only [l, sep2L]; rw [Nat.pow_two]; exact seg_pow_mul_le htr htr (by omega)
  have hm_p : m ≤ 2 ^ (4 * r) := seg_pow_mul_le hl_p hl_p (by omega)
  have hn_p : n ≤ 2 ^ (11 * r + 8) := by
    dsimp only [n, sep2N]
    exact seg_pow_mul_le (e₁ := 8) (by decide)
      (le_trans (Nat.pow_le_pow_left htr 11) (Nat.le_of_eq (Nat.pow_mul 2 r 11).symm)) (by omega)
  have hnn_p : n * n ≤ 2 ^ (22 * r + 16) := seg_pow_mul_le hn_p hn_p (by omega)
  have hV_p : V ≤ 2 ^ (22 * r + 18) := by
    have hmn : m * n ≤ 2 ^ (22 * r + 16) := seg_pow_mul_le hm_p hn_p (by omega)
    have hnl : n * l ≤ 2 ^ (22 * r + 16) := seg_pow_mul_le hn_p hl_p (by omega)
    have h4 := seg_pow_add4_le hmn hnl hnn_p (Nat.zero_le _) (f := 22 * r + 18) (by omega)
    dsimp only [V, sep2BaseVars]; omega
  have hmB_p : mB ≤ 2 ^ (44 * r + 38) := by
    dsimp only [mB, sep2BlowupM]; rw [Nat.pow_two]
    exact seg_pow_mul_le (e₁ := 2) (by decide) (seg_pow_mul hV_p hV_p) (by omega)
  let p := segerlindPrime V mB
  have hVmB5 : 5 ≤ V * mB := by
    have hV1 : 1 ≤ V := sep2BaseVars_pos t (by omega)
    have hV8 : 8 ≤ V := by
      have h1 : 8 ≤ n := by dsimp only [n, sep2N]; have := Nat.one_le_pow 11 t (by omega); omega
      have h2 : n ≤ n * n := Nat.le_mul_self n
      dsimp only [V, sep2BaseVars, n] at h1 h2 ⊢; omega
    have hV2 : 64 ≤ V ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hV8 hV8
    have hle : 4 * V ^ 2 ≤ V * mB := by dsimp only [mB, sep2BlowupM]; exact Nat.le_mul_of_pos_left _ hV1
    omega
  have hp_p : p ≤ 2 ^ (66 * r + 57) := by
    have h1 := segerlindPrime_le V mB; rw [Nat.max_eq_right hVmB5] at h1
    exact le_trans h1 (seg_pow_mul_le (e₁ := 1) (by decide) (seg_pow_mul hV_p hmB_p) (by omega))
  have hN_p : N ≤ 2 ^ (132 * r + 114) := seg_pow_mul_le hp_p hp_p (by omega)
  have hN_E : N ≤ 2 ^ (100 * E) := le_trans hN_p (Nat.pow_le_pow_right (by decide) hQ.2.1)
  have hpp_E : (p - 1) * p ≤ 2 ^ (100 * E) := le_trans (Nat.mul_le_mul_right p (Nat.sub_le p 1)) hN_E
  have hk₀_le : k₀ ≤ 2 * r + 2 := by
    have h := ceilLog2_mono _ _ hl_p; rw [ceilLog2_two_pow] at h; dsimp only [k₀]; omega
  have hk_le : k ≤ 4 * r + 4 := by dsimp only [k]; omega
  have hp0_p : p0.symbolSize ≤ 2 ^ (110 * E) := by
    refine le_trans hp0_sz (Nat.pow_le_pow_right (by decide) ?_)
    have h1 : k₀ ^ 2 ≤ (2 * (r + 2)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (2 * (r + 2)) ^ 2 = 4 * E := by dsimp only [E]; ring
    dsimp only [k₀] at h1; omega
  have hb₀_p : resKStepsSymbolSize b₀.steps ≤ 2 ^ (20 * E) := by
    have hl3 : l + 3 ≤ 2 ^ (2 * r + 2) :=
      seg_pow_add2_le hl_p (le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))) (by omega)
    have hnl3 : n * (l + 3) + 2 ≤ 2 ^ (13 * r + 11) :=
      seg_pow_add2_le (seg_pow_mul hn_p hl3)
        (le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))) (by omega)
    have ht1 : l * l * (n * (l + 3) + 2) ≤ 2 ^ (32 * r + 20) := seg_pow_mul_le hm_p hnl3 (by omega)
    have ht2 : l * l * (l * l) * l * (n * n * 4) ≤ 2 ^ (32 * r + 20) :=
      seg_pow_mul_le (seg_pow_mul (seg_pow_mul hm_p hm_p) hl_p)
        (seg_pow_mul hnn_p (e₂ := 2) (by decide)) (by omega)
    have hsum1 := seg_pow_add2_le ht1 ht2 (f := 32 * r + 21) (by omega)
    have hnl : n * l ≤ 2 ^ (13 * r + 8) := seg_pow_mul_le hn_p hl_p (by omega)
    have hfac : 3 * (n * l + n + l) + 16 ≤ 2 ^ (13 * r + 14) := by
      have h1 := seg_pow_add4_le hnl (le_trans hn_p (Nat.pow_le_pow_right (by decide) (by omega)))
        (le_trans hl_p (Nat.pow_le_pow_right (by decide) (by omega)))
        (le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by omega)))
        (f := 13 * r + 10) (by omega)
      exact le_trans (by omega : 3 * (n * l + n + l) + 16 ≤ 4 * (n * l + n + l + 16))
        (seg_pow_mul_le (e₁ := 2) (by decide) h1 (by omega))
    exact le_trans hb₀_sym (seg_pow_mul_le hsum1 hfac (by omega))
  have hnk : n ^ k₀ ≤ 2 ^ (30 * E) :=
    le_trans (le_trans (Nat.pow_le_pow_left hn_p k₀) (Nat.pow_le_pow_right Nat.one_le_two_pow hk₀_le))
      (le_trans (Nat.le_of_eq (Nat.pow_mul 2 _ _).symm) (Nat.pow_le_pow_right (by decide) hQ.2.2.2.1))
  have hn2k : n ^ (2 * k₀) ≤ 2 ^ (60 * E) := by
    rw [Nat.mul_comm 2 k₀, Nat.pow_mul]
    refine le_trans (Nat.pow_le_pow_left hnk 2) ?_
    rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hp1_p : p1.symbolSize ≤ 2 ^ (400 * E) := by
    have hA : n ^ k₀ * (n ^ (2 * k₀) + n ^ k₀ + 2) ≤ 2 ^ (95 * E) :=
      seg_pow_mul_le hnk (seg_pow_add4_le hn2k
        (le_trans hnk (Nat.pow_le_pow_right (by decide) (by omega)))
        (le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)))
        (Nat.zero_le _) (f := 65 * E) (by omega) |> fun h => by omega) (by omega)
    have hB : ((p0.symbolSize + 2) * n ^ k₀ + k₀ * 2) * (k₀ * 2 + 1) + 1 + n ^ k₀ ≤ 2 ^ (160 * E) := by
      have hs2 : p0.symbolSize + 2 ≤ 2 ^ (111 * E) :=
        seg_pow_add2_le hp0_p
          (le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))) (by omega)
      have hk2 : k₀ * 2 + 1 ≤ 2 ^ (5 * E) :=
        le_trans (by omega : k₀ * 2 + 1 ≤ 5 * E) (Nat.le_of_lt Nat.lt_two_pow_self)
      have hp2 : (p0.symbolSize + 2) * n ^ k₀ + k₀ * 2 ≤ 2 ^ (142 * E) :=
        seg_pow_add2_le (seg_pow_mul hs2 hnk)
          (le_trans (by omega) (le_trans hk2 (Nat.pow_le_pow_right (by decide) (by omega)))) (by omega)
      have h4 := seg_pow_add4_le (seg_pow_mul hp2 hk2)
        Nat.one_le_two_pow (le_trans hnk (Nat.pow_le_pow_right (by decide) (by omega)))
        (Nat.zero_le _) (f := 160 * E) (by omega)
      omega
    have ht2 := seg_pow_mul_le (seg_pow_mul (le_trans (seg_resK_lineCount_le_symbolSize p0) hp0_p) hA) hB
      (f := 365 * E) (by omega)
    have h4 := seg_pow_add4_le (le_trans hb₀_p (Nat.pow_le_pow_right (by decide) (by omega)))
      ht2 (le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)))
      (Nat.zero_le _) (f := 400 * E) (by omega)
    omega
  have hmBk : mB ^ k ≤ 2 ^ (260 * E) :=
    le_trans (le_trans (Nat.pow_le_pow_left hmB_p k) (Nat.pow_le_pow_right Nat.one_le_two_pow hk_le))
      (le_trans (Nat.le_of_eq (Nat.pow_mul 2 _ _).symm) (Nat.pow_le_pow_right (by decide) hQ.2.2.1))
  have hmB2k : mB ^ (2 * k) ≤ 2 ^ (520 * E) := by
    rw [Nat.mul_comm 2 k, Nat.pow_mul]
    refine le_trans (Nat.pow_le_pow_left hmBk 2) ?_
    rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hSlen_p : S.toCNF.length ≤ 2 ^ (10 * E) := by
    have hmm : m * m ≤ 2 ^ (8 * r) := seg_pow_mul_le hm_p hm_p (by omega)
    have h1 := seg_pow_add4_le (le_trans hm_p (Nat.pow_le_pow_right (by decide) (by omega)))
      (seg_pow_mul_le hmm hn_p (f := 30 * r + 16) (by omega))
      (seg_pow_mul_le (seg_pow_mul hmm hn_p) hn_p (f := 30 * r + 16) (by omega))
      (le_trans hn_p (Nat.pow_le_pow_right (by decide) (by omega))) (f := 30 * r + 18) (by omega)
    have h2 : n * n * l ≤ 2 ^ (30 * r + 18) := seg_pow_mul_le hnn_p hl_p (by omega)
    have hsum := seg_pow_add2_le h1 h2 (f := 10 * E) (by omega)
    dsimp only [S]; omega
  have hnl3_mB : (n + l + 3) * mB ≤ 2 ^ (56 * r + 48) := by
    have h1 := seg_pow_add4_le (e := 12 * r + 8)
      (le_trans hn_p (Nat.pow_le_pow_right (by decide) (by omega)))
      (le_trans hl_p (Nat.pow_le_pow_right (by decide) (by omega)))
      (le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega)))
      (Nat.zero_le _) (f := 12 * r + 10) (by omega)
    exact seg_pow_mul_le (by omega) hmB_p (by omega)
  have hp2_p : p2.symbolSize ≤ 2 ^ (2200 * E) := by
    have hA : S.toCNF.length * mB ^ k * (2 * ((n + l + 3) * mB + k) + 1) ≤ 2 ^ (400 * E) := by
      have hk' : k ≤ 2 ^ (56 * r + 48) :=
        le_trans (by omega : k ≤ 56 * r + 48) (Nat.le_of_lt Nat.lt_two_pow_self)
      have h1 : 2 * ((n + l + 3) * mB + k) + 1 ≤ 2 ^ (100 * E) := by
        have hs := seg_pow_add2_le hnl3_mB hk' (f := 56 * r + 49) (by omega)
        have h2 := seg_pow_mul_le (by decide : 2 ≤ 2 ^ 1) hs (f := 56 * r + 50) (by omega)
        exact seg_pow_add2_le h2 Nat.one_le_two_pow (by omega)
      exact seg_pow_mul_le (seg_pow_mul hSlen_p hmBk) h1 (by omega)
    have hB : mB ^ k * (mB ^ (2 * k) + mB ^ k + 2) ≤ 2 ^ (785 * E) :=
      seg_pow_mul_le hmBk (seg_pow_add4_le hmB2k
        (le_trans hmBk (Nat.pow_le_pow_right (by decide) (by omega)))
        (le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)))
        (Nat.zero_le _) (f := 525 * E) (by omega) |> fun h => by omega) (by omega)
    have hC : ((p1.symbolSize + 2) * mB ^ k + k) * (k + 1) + 1 + mB ^ k ≤ 2 ^ (700 * E) := by
      have hs2 := seg_pow_add2_le hp1_p
        (le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))) (f := 401 * E) (by omega)
      have hk1 : k + 1 ≤ 2 ^ (5 * E) :=
        le_trans (by omega : k + 1 ≤ 5 * E) (Nat.le_of_lt Nat.lt_two_pow_self)
      have hp2 := seg_pow_add2_le (seg_pow_mul hs2 hmBk)
        (le_trans (by omega : k ≤ k + 1) (le_trans hk1 (Nat.pow_le_pow_right (by decide) (by omega))))
        (f := 662 * E) (by omega)
      have h4 := seg_pow_add4_le (seg_pow_mul hp2 hk1)
        Nat.one_le_two_pow (le_trans hmBk (Nat.pow_le_pow_right (by decide) (by omega)))
        (Nat.zero_le _) (f := 700 * E) (by omega)
      omega
    have ht2 := seg_pow_mul_le (seg_pow_mul (le_trans (seg_resK_lineCount_le_symbolSize p1) hp1_p) hB) hC
      (f := 1885 * E) (by omega)
    have h4 := seg_pow_add4_le (le_trans hA (Nat.pow_le_pow_right (by decide) (by omega)))
      ht2 (le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)))
      (Nat.zero_le _) (f := 2200 * E) (by omega)
    exact Nat.le_trans hp2_sym (by rw [Nat.add_zero] at h4; exact h4)
  have hp3_E : p3.symbolSize ≤ 2 ^ (3500 * E) := by
    have ht1 : (p - 1) * p * (p2.symbolSize + 2 * p2.lineCount) ≤ 2 ^ (2400 * E) := by
      have hl2 := seg_pow_mul_le (by decide : 2 ≤ 2 ^ 1)
        (le_trans (seg_resK_lineCount_le_symbolSize p2) hp2_p) (f := 2200 * E + 1) (by omega)
      have hs := seg_pow_add2_le (le_trans hp2_p (Nat.pow_le_pow_right (by decide) (by omega)))
        hl2 (f := 2202 * E) (by omega)
      exact seg_pow_mul_le hpp_E hs (by omega)
    have ht2 : ((p - 1) * p + 2) * (2 * ((p - 1) * p) + 1) + 2 ≤ 2 ^ (2400 * E) := by
      have h1 := seg_pow_add2_le hpp_E
        (le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))) (f := 101 * E) (by omega)
      have h2 := seg_pow_add2_le (seg_pow_mul_le (by decide : 2 ≤ 2 ^ 1) hpp_E (f := 100 * E + 1) (by omega))
        Nat.one_le_two_pow (f := 102 * E) (by omega)
      exact seg_pow_add2_le (seg_pow_mul_le h1 h2 (f := 203 * E) (by omega))
        (le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))) (by omega)
    have hsum := seg_pow_add2_le ht1 ht2 (f := 3500 * E) (by omega)
    exact le_trans hp3_sym (by rw [Nat.add_assoc]; exact hsum)
  have hcnf_E : cnfSize cnf ≤ 2 ^ (3500 * E) := by
    have h11 := (segerlind_lemma11_permBlowup_size (n := V) (m := mB) (w := 3) (L_c := n + l + 3)
      hmB1 (fun c hc => (hS_cb c hc).1) (fun c hc => (hS_cb c hc).2)).2.2
    have hmB3 : mB ^ 3 ≤ 2 ^ (100 * E) :=
      le_trans (le_trans (Nat.pow_le_pow_left hmB_p 3)
        (Nat.le_of_eq (by rw [← Nat.pow_mul, Nat.mul_comm])))
        (Nat.pow_le_pow_right (by decide) hQ.2.2.2.2.1)
    have hf1 := seg_pow_add2_le Nat.one_le_two_pow
      (seg_pow_mul_le hpp_E (seg_pow_mul hSlen_p hmB3) (f := 210 * E) (by omega))
      (f := 220 * E) (by omega)
    have hnl4 := seg_pow_add2_le hnl3_mB
      (le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega)))
      (f := 100 * E) (by omega)
    have hf2 := seg_pow_add2_le (max_le hpp_E (by omega : (n + l + 3) * mB + 3 + 1 ≤ 2 ^ (100 * E)))
      Nat.one_le_two_pow (f := 200 * E) (by omega)
    exact le_trans h11 (seg_pow_mul_le hf1 hf2 (by omega))
  exact seg_pow_add4_le hp3_E hcnf_E
    (le_trans hN_E (Nat.pow_le_pow_right (by decide) (by omega)))
    (le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))) (by omega)

/-- **Segerlind (CCC 2008) Theorem 3 — `OBDD(∧, ∃) ≰_{qp} Res(O(log n))`:**
Arbitrary-variable-order `OBDD(∧, ∃)` (`obddAnyOrderProjCNFSystem`) does NOT quasipolynomially
simulate `Res(O(log n))` (`resLogNCNFSystem := rLogVarSystem 1`), witnessed unconditionally by
the permuted weak Clique–Coloring family `sep2PermWeakCliqColCNF`. -/
theorem obddAnyOrderProj_cannot_qp_simulate_resLogN :
    ¬ QPSimulates obddAnyOrderProjCNFSystem resLogNCNFSystem := by
  rintro ⟨C, A, deg, hdeg, hsim⟩
  let M_coef := C + A * 4002 ^ deg * 16 ^ deg + 10
  obtain ⟨Q₀, hQ₀, hpoly⟩ :=
    PNP.KrajicekResKWPHPExpanderCore.kr_exists_poly_le_two_pow_forall M_coef (2 * deg)
  let q := max 20 Q₀
  let r := q + 3
  let t := 2 ^ r
  have ht8 : 8 ≤ t := by
    dsimp only [t]
    exact le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by dsimp only [r, q]; omega))
  obtain ⟨πR, hπR⟩ := permWeakCliqCol_resLog_quasipoly t ht8
  obtain ⟨P, hP⟩ := hsim πR
  have hLB : 2 ^ (t / 4 - 1) ≤ P.proof.totalSize := permWeakCliqCol_obddProj_exp_lb t ht8 P
  have hcl_t : ceilLog2 t = r := ceilLog2_two_pow r
  rw [hcl_t] at hπR
  let Z := resLogNCNFSystem.size πR + cnfSize (sep2PermWeakCliqColCNF t ht8) +
    segNumVars (sep2BaseVars t) (sep2BlowupM t) + 2
  have hcl_tot : ceilLog2 Z + 2 ≤ 4002 * (r + 2) ^ 2 := by
    have hm := ceilLog2_mono _ _ hπR; rw [ceilLog2_two_pow] at hm
    have h1 : 1 ≤ (r + 2) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    dsimp only [Z]; omega
  have hpow_deg : (ceilLog2 Z + 2) ^ deg ≤ 4002 ^ deg * (r + 2) ^ (2 * deg) := by
    calc _ ≤ (4002 * (r + 2) ^ 2) ^ deg := Nat.pow_le_pow_left hcl_tot deg
      _ = 4002 ^ deg * ((r + 2) ^ 2) ^ deg := Nat.mul_pow 4002 _ deg
      _ = 4002 ^ deg * (r + 2) ^ (2 * deg) := by rw [← Nat.pow_mul]
  have hr2_pow : (r + 2) ^ (2 * deg) ≤ 16 ^ deg * q ^ (2 * deg) := by
    calc (r + 2) ^ (2 * deg) ≤ (4 * q) ^ (2 * deg) := Nat.pow_le_pow_left (by dsimp only [r, q]; omega) (2 * deg)
      _ = 4 ^ (2 * deg) * q ^ (2 * deg) := Nat.mul_pow 4 q (2 * deg)
      _ = (4 ^ 2) ^ deg * q ^ (2 * deg) := by rw [← Nat.pow_mul]
      _ = 16 ^ deg * q ^ (2 * deg) := rfl
  have hupper_exp : C + A * (ceilLog2 Z + 2) ^ deg < 2 ^ (q + 1) - 1 := by
    have hq_pos : 1 ≤ q ^ (2 * deg) := Nat.one_le_pow _ q (by dsimp only [q]; omega)
    have h1 : C + A * (ceilLog2 Z + 2) ^ deg ≤ M_coef * q ^ (2 * deg) - 9 := by
      have hm1 : A * (4002 ^ deg * (r + 2) ^ (2 * deg)) ≤ A * 4002 ^ deg * 16 ^ deg * q ^ (2 * deg) := by
        calc _ ≤ A * (4002 ^ deg * (16 ^ deg * q ^ (2 * deg))) :=
              Nat.mul_le_mul_left A (Nat.mul_le_mul_left _ hr2_pow)
          _ = A * 4002 ^ deg * 16 ^ deg * q ^ (2 * deg) := by ac_rfl
      have hA_le := Nat.mul_le_mul_left A hpow_deg
      have hC_le : C ≤ C * q ^ (2 * deg) := Nat.le_mul_of_pos_right C hq_pos
      have h10 : 10 ≤ 10 * q ^ (2 * deg) := Nat.le_mul_of_pos_right 10 hq_pos
      have hdist : M_coef * q ^ (2 * deg) =
          C * q ^ (2 * deg) + A * 4002 ^ deg * 16 ^ deg * q ^ (2 * deg) + 10 * q ^ (2 * deg) := by
        dsimp only [M_coef]; ring
      omega
    have h2 : (800 * M_coef * q ^ (2 * deg)) ^ 2 ≤ 2 ^ (q - 1) := hpoly q (Nat.le_max_right 20 Q₀)
    have h3 : M_coef * q ^ (2 * deg) ≤ (800 * M_coef * q ^ (2 * deg)) ^ 2 := by
      have ha : M_coef * q ^ (2 * deg) ≤ 800 * M_coef * q ^ (2 * deg) := by
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (M_coef * q ^ (2 * deg)) (by decide : 1 ≤ 800)
      exact le_trans ha (by rw [Nat.pow_two]; exact Nat.le_mul_self _)
    have hq_shift : 2 ^ (q - 1) + 2 ≤ 2 ^ (q + 1) := by
      have h2q : 2 ^ (q + 1) = 4 * 2 ^ (q - 1) := by
        have : q + 1 = (q - 1) + 2 := by dsimp only [q]; omega
        rw [this, Nat.pow_add, Nat.mul_comm]
      have hpos : 2 ≤ 2 ^ (q - 1) :=
        le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by dsimp only [q]; omega))
      omega
    omega
  have ht_div : t / 4 = 2 ^ (q + 1) := by
    dsimp only [t, r]
    rw [show q + 3 = (q + 1) + 2 from rfl, Nat.pow_add, show (2 : Nat) ^ 2 = 4 from rfl,
      Nat.mul_div_cancel _ (by decide)]
  have hupper : P.proof.totalSize < 2 ^ (t / 4 - 1) := by
    rw [ht_div]
    calc P.proof.totalSize ≤ C * 2 ^ (A * (ceilLog2 Z + 2) ^ deg) := hP
      _ ≤ 2 ^ C * 2 ^ (A * (ceilLog2 Z + 2) ^ deg) := Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self)
      _ = 2 ^ (C + A * (ceilLog2 Z + 2) ^ deg) := (Nat.pow_add 2 _ _).symm
      _ < 2 ^ (2 ^ (q + 1) - 1) := Nat.pow_lt_pow_right (by decide) hupper_exp
  exact Nat.not_le_of_lt hupper hLB

/-- **Segerlind (CCC 2008) Theorem 3 (Polynomial-Simulation Corollary):**
Arbitrary-variable-order `OBDD(∧, ∃)` (`obddAnyOrderProjCNFSystem`) does NOT polynomially
simulate `Res(O(log n))` (`resLogNCNFSystem`). -/
theorem obddAnyOrderProj_cannot_p_simulate_resLogN :
    ¬ PSimulates obddAnyOrderProjCNFSystem resLogNCNFSystem :=
  fun h => obddAnyOrderProj_cannot_qp_simulate_resLogN (qpsimulates_of_psimulates h)

/-- **Segerlind (CCC 2008) Grand Synthesis (`segerlind08_obdd_vs_resLogN_grand_synthesis`):**
Unconditional kernel-checked synthesis of all five core results of Nathan Segerlind (*CCC 2008*,
`ECCC TR07-126`):
1. Arbitrary-order tree-like `OBDD` cannot p-simulate DAG `Resolution` (`TreeOBDD ≰_p DAGRes`);
2. For every `d ≥ 1`, `ColGen_d` (`colGenCNF d`) has a polynomial `NegWidthLe 4` `DAGRes`
   refutation (Theorem 21) and its permuted blow-up has a polynomial `DAGRes` refutation
   (Corollary 23);
3. For every `l ≥ 2`, `WPHP^{l²}_l` has a quasipolynomial no-compound-negation `Res(⌈log₂ l⌉ + 2)`
   refutation (Appendix C Theorem 31);
4. Arbitrary-order `OBDD(∧, ∃)` cannot quasipolynomially simulate `Res(O(log n))` (`OBDD(∧, ∃) ≰_{qp} Res(O(log n))`);
5. Arbitrary-order `OBDD(∧, ∃)` cannot p-simulate `Res(O(log n))` (`OBDD(∧, ∃) ≰_p Res(O(log n))`). -/
theorem segerlind08_obdd_vs_resLogN_grand_synthesis :
    ¬ PSimulates treeOBDDAnyOrderCNFSystem dagResSystem ∧
    (∀ (d : Nat) (hd : 1 ≤ d),
      (∃ δ : DAGResProof (colGenCNF d hd),
        DAGNegWidthLe 4 δ ∧ δ.size ≤ 20 * (TreeCPDensityCore.tri d + 1) * (colGenU d) ^ 3) ∧
      (∃ (m : Nat) (hm : 1 ≤ m) (δ : DAGResProof (permBlowupCNF m hm (colGenCNF d hd))),
        m = 4 * (colGenVars d) ^ 3 ∧
        let p := segerlindPrime (colGenVars d) m
        δ.size ≤ (p - 1) * p * ((colGenCNF d hd).length * m ^ 4 +
          (20 * (TreeCPDensityCore.tri d + 1) * (colGenU d) ^ 3) * (m ^ 4 * (m ^ 2 + m + 2)) + 1) +
          (p - 1) * p + 2)) ∧
    (∀ l : Nat, 2 ≤ l →
      ∃ π : ResKProof (ceilLog2 l + 2) (wphpSurplusCNF (l * l) l),
        NoCompoundNeg π ∧
        NegWidthLe (ceilLog2 l + 2) π ∧
        π.symbolSize ≤ 2 ^ (26 * (ceilLog2 l + 2) ^ 2)) ∧
    ¬ QPSimulates obddAnyOrderProjCNFSystem resLogNCNFSystem ∧
    ¬ PSimulates obddAnyOrderProjCNFSystem resLogNCNFSystem := by
  refine ⟨treeOBDDAnyOrder_cannot_p_simulate_dagRes, fun d hd => ?_,
    segerlind_thm31_wphpSq_resLog_noCompoundNeg,
    obddAnyOrderProj_cannot_qp_simulate_resLogN,
    obddAnyOrderProj_cannot_p_simulate_resLogN⟩
  refine ⟨segerlind_thm21_colGen_dagRes_negWidth4 d hd, ?_⟩
  obtain ⟨δ, hδ⟩ := segerlind_cor23_permColGen_dagRes_poly d hd
  exact ⟨4 * (colGenVars d) ^ 3, _, δ, rfl, hδ⟩

end PNP.Segerlind08OBDDVsResLogNSeparationTheorem
