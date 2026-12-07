/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Selman78NPCharacterizationAndSepCore

/-!
# Selman (1978) Sharpness Contrasts, Self-Reducible/Tally Witnesses & Executable `decide` Checks

Built on `PNP.Selman78NPCharacterizationAndSepCore`, this module proves the three structural
sharpness contrasts showing that every hypothesis in Alan L. Selman's *"Polynomial Time
Enumeration Reducibility"* (*SIAM J. Comput.* **7**(4):440–457, 1978) is tight, together with
executable `decide` witnesses over `WordProg` and `PolyEnumOp`:

1. **Sharpness Contrast 1 (`Positive vs. Negated Query`, `Section 1`):**
   - `PolyOneNegRed A B` (`A x = !B (f x)` for `PolyFn f`) is the minimal single-negation
     relaxation of `≤_m^p`.
   - Whereas `InNP` is unconditionally closed downward under `≤_{pos}^p` and `≤_e^p`, allowing
     even a single negated oracle query breaks `InNP` closure unconditionally:
     - `PolyOneNegRed A B → InNP B → InCoNP A`;
     - `(∀ A B, PolyOneNegRed A B → InNP B → InNP A) ↔ (∀ L, InNP L ↔ InCoNP L)`;
     - explicit diagonal separations `PolyOneNegRed diagPosSepᶜ diagPosSep ∧ ¬ PolyPosRed ...`
       (in `E`) and `PolyOneNegRed diagEnumSepᶜ diagEnumSep ∧ ¬ PolyEnumRed ...` (computable).
2. **Sharpness Contrast 2 (`Poly-Bounded Witness Length vs. Unbounded`, `Section 2`):**
   - Dropping only the polynomial witness-length cap `w.length ≤ polyBound c x.length` yields
     `UnboundedEnumRed`, which collapses to recursively enumerable (`Σ⁰_1`) acceptance:
     - `UnboundedEnumRed A emptyOracle ↔ Sigma01 A`, and `Sigma01` is closed downward under
       `UnboundedEnumRed`;
     - `InP ⊆ InNP ⊆ InComputable ⊆ Sigma01`;
     - computable non-`NP` separation `diagNotNP = compLang diagEnumSep`:
       `InComputable diagNotNP ∧ Sigma01 diagNotNP ∧ UnboundedEnumRed diagNotNP emptyOracle ∧
        ¬ PolyEnumRed diagNotNP emptyOracle ∧ ¬ InNP diagNotNP`;
     - undecidable `Σ⁰_1` halting witness `haltLang`:
       `Sigma01 haltLang ∧ UnboundedEnumRed haltLang emptyOracle ∧
        ¬ Sigma01 (compLang haltLang) ∧ ¬ InComputable haltLang ∧ ¬ InNP haltLang`.
3. **Sharpness Contrast 3 (`Self-Reducible / Tally` Contrast, `Section 3`):**
   - `IsTally L` holds for every diagonal separator `diagConjA`, `diagDisjA`, `diagExistA`,
     `diagPosSep`, and `diagEnumSep`, separating `≤_m^p ⊊ ≤_c^p ⊊ ≤_{pos}^p ⊊ ≤_e^p`,
     `≤_{pos}^p ⊊ ≤_T^p`, and `≤_T^p ⊈ ≤_e^p` on explicit unary/tally witness families.
   - Computable downward self-reducible prefix tree `prefixTree B`: satisfies the exact
     downward self-reducibility recurrence, satisfies `PolyEnumRed (prefixTree B) B` and
     `InNP B → InNP (prefixTree B)` for every `B`, embeds `diagExistA ≤_m^p prefixTree diagExistB`,
     and separates `≤_e^p` from both `≤_T^p` and `≤_{pos}^p` on a self-reducible language.
4. **Executable `decide` Witnesses (`Section 4`) & Master Theorem (`Section 5`):**
   - Six concrete `by decide` witnesses exercising `WordProg`, `evalProg`, `inlineOracle`,
     `tableOracle`, `allInTable`, `decodeWordList`, and `prefixTree`.
   - Unified capstone `selman78_sharpness_and_witnesses_master`.
-/

set_option autoImplicit false

namespace PNP.Selman78

/-! ## Section 1: Sharpness Contrast 1 — Positive vs. Negated Query -/

/-- Single-negation polynomial-time reducibility `A x = !B (f x)`: the minimal negative-query
relaxation of `≤_m^p`. -/
def PolyOneNegRed (A B : Lang) : Prop :=
  ∃ f : Word → Word, PolyFn f ∧ ∀ x : Word, A x = !B (f x)

/-- Every language's complement reduces to it via a single negated query (`Bᶜ ≤_{1-neg}^p B`). -/
theorem compLang_polyOneNegRed_self (B : Lang) : PolyOneNegRed (compLang B) B :=
  ⟨fun x => x, polyFn_id, fun _ => rfl⟩

/-- `PolyOneNegRed A B` is equivalent to `PolyManyOneRed A (compLang B)`. -/
theorem polyOneNegRed_iff_manyOneRed_compl (A B : Lang) :
    PolyOneNegRed A B ↔ PolyManyOneRed A (compLang B) :=
  Iff.rfl

/-- Every many-one reduction is a polynomial-time Turing reduction (`≤_m^p ⊆ ≤_T^p`). -/
theorem polyManyOneRed_imp_turing {A B : Lang} (h : PolyManyOneRed A B) : PolyTuringRed A B :=
  polyPosRed_imp_turing (polyConjRed_imp_pos (polyManyOneRed_imp_conj h))

/-- Every single-negation reduction is a polynomial-time Turing reduction (`≤_{1-neg}^p ⊆ ≤_T^p`). -/
theorem polyOneNegRed_imp_turing {A B : Lang} (h : PolyOneNegRed A B) : PolyTuringRed A B :=
  polyTuringRed_trans (polyManyOneRed_imp_turing ((polyOneNegRed_iff_manyOneRed_compl A B).mp h))
    (compLang_polyTuringRed_self B)

/-- Every single-negation reduction is a `≤_T^{NP}` reduction (`≤_{1-neg}^p ⊆ ≤_T^{NP}`). -/
theorem polyOneNegRed_imp_npTuring {A B : Lang} (h : PolyOneNegRed A B) : PolyNPTuringRed A B :=
  polyTuringRed_imp_npTuring (polyOneNegRed_imp_turing h)

/-- Single-negation reductions send `NP` oracles into `co-NP` (`A ≤_{1-neg}^p B ∧ B ∈ NP → A ∈ co-NP`). -/
theorem inCoNP_of_polyOneNegRed {A B : Lang} (h : PolyOneNegRed A B) (hB : InNP B) : InCoNP A := by
  rcases h with ⟨f, hf, hEq⟩
  have hM : PolyManyOneRed (compLang A) B :=
    ⟨f, hf, fun x => by simp [compLang, hEq x]⟩
  exact inNP_closed_downward_under_pos (polyConjRed_imp_pos (polyManyOneRed_imp_conj hM)) hB

/-- **Sharpness Contrast 1 (`NP`-closure boundary):** allowing even one negated oracle query
preserves `NP` downward if and only if `NP = co-NP`, in contrast to unconditional `NP` downward
closure under `≤_{pos}^p` and `≤_e^p`. -/
theorem inNP_closed_under_oneNeg_iff_np_eq_conp :
    (∀ A B : Lang, PolyOneNegRed A B → InNP B → InNP A) ↔
      (∀ L : Lang, InNP L ↔ InCoNP L) := by
  constructor
  · intro hCl L
    constructor
    · intro hL; exact hCl (compLang L) L (compLang_polyOneNegRed_self L) hL
    · intro hCoL
      have h1 : InNP (compLang (compLang L)) :=
        hCl (compLang (compLang L)) (compLang L) (compLang_polyOneNegRed_self (compLang L)) hCoL
      simpa only [compLang_compLang] using h1
  · intro hEq A B hNeg hB
    exact (hEq A).mpr (inCoNP_of_polyOneNegRed hNeg hB)

/-- **Sharpness Contrast 1 (unified theorem):** positive monotonicity of `≤_e^p` and `≤_{pos}^p`
preserves `InNP` unconditionally, while a single negated query breaks `InNP` closure iff
`NP ≠ co-NP` and separates `PolyOneNegRed` from both `PolyPosRed` (in `E`) and `PolyEnumRed`
(in `InComputable`). -/
theorem selman78_sharpness_positive_vs_negated :
    (∀ (E : PolyEnumOp) (B₁ B₂ : Lang) (x : Word),
      OracleLe B₁ B₂ → evalEnumOp E B₁ x → evalEnumOp E B₂ x) ∧
    (∀ A B : Lang, PolyPosRed A B → InNP B → InNP A) ∧
    (∀ A B : Lang, PolyEnumRed A B → InNP B → InNP A) ∧
    (∀ A B : Lang, PolyOneNegRed A B → InNP B → InCoNP A) ∧
    ((∀ A B : Lang, PolyOneNegRed A B → InNP B → InNP A) ↔ (∀ L : Lang, InNP L ↔ InCoNP L)) ∧
    (InE diagPosSep ∧ PolyOneNegRed (compLang diagPosSep) diagPosSep ∧
      ¬ PolyPosRed (compLang diagPosSep) diagPosSep) ∧
    (InComputable diagEnumSep ∧ PolyOneNegRed (compLang diagEnumSep) diagEnumSep ∧
      ¬ PolyEnumRed (compLang diagEnumSep) diagEnumSep) :=
  ⟨fun E _ _ _ hLe hEv => evalEnumOp_mono E hLe hEv,
   fun _ _ hR hB => inNP_closed_downward_under_pos hR hB,
   fun _ _ hR hB => inNP_closed_downward_under_enum hR hB,
   fun _ _ hR hB => inCoNP_of_polyOneNegRed hR hB,
   inNP_closed_under_oneNeg_iff_np_eq_conp,
   ⟨diagPosSep_inE, compLang_polyOneNegRed_self diagPosSep, diagPosSep_compl_not_posRed⟩,
   ⟨diagEnumSep_inComputable, compLang_polyOneNegRed_self diagEnumSep,
     diagEnumSep_compl_not_enumRed⟩⟩

/-! ## Section 2: Sharpness Contrast 2 — Poly-Bounded Witness Length vs. Unbounded (`Σ⁰_1`) -/

/-- Unbounded enumeration reducibility (`≤_{e,unb}^p`): drops only the polynomial witness-length
bound `w.length ≤ polyBound c x.length` from `PolyEnumRed`, keeping polynomial-time verification
`V(⟨x, w⟩)` and positive query-list extraction `Q(⟨x, w⟩)`. -/
def UnboundedEnumRed (A B : Lang) : Prop :=
  ∃ V Q : Word → Word, PolyFn V ∧ PolyFn Q ∧
    ∀ x : Word, A x = true ↔
      ∃ w : Word, wordToBool (V (pairWord x w)) = true ∧
        ∀ q ∈ decodeWordList (Q (pairWord x w)), B q = true

/-- Recursively enumerable (`Σ⁰_1`) languages: acceptance by unbounded existential search over a
polynomial-time verifier `V(⟨x, w⟩)`. -/
def Sigma01 (A : Lang) : Prop :=
  ∃ V : Word → Word, PolyFn V ∧
    ∀ x : Word, A x = true ↔ ∃ w : Word, wordToBool (V (pairWord x w)) = true

/-- Every polynomial-time enumeration reduction is an unbounded enumeration reduction. -/
theorem polyEnumRed_imp_unboundedEnumRed {A B : Lang} (h : PolyEnumRed A B) :
    UnboundedEnumRed A B := by
  rcases h with ⟨E, hSpec⟩
  let V' : Word → Word := fun pr =>
    let x := fstWord pr
    let w := sndWord pr
    [wordToBool [w.take (polyBound E.bound x.length) == w] && wordToBool (E.verify pr)]
  have hV' : PolyFn V' :=
    polyFn_of_eq
      (polyFn_andBit
        (polyFn_eqWord (polyFn_takeBound E.bound (polyFn_fst polyFn_id) (polyFn_snd polyFn_id))
          (polyFn_snd polyFn_id))
        E.verify_poly)
      (fun _ => rfl)
  refine ⟨V', E.queries, hV', E.queries_poly, fun x => ?_⟩
  rw [hSpec x]; unfold evalEnumOp
  constructor
  · rintro ⟨w, hwlen, hVw, hQs⟩
    refine ⟨w, ?_, hQs⟩
    simp [V', List.take_of_length_le hwlen, hVw]
  · rintro ⟨w, hacc, hQs⟩
    simp only [V', fstWord_pairWord, sndWord_pairWord, wordToBool_singleton, Bool.and_eq_true,
      beq_iff_eq] at hacc
    have hwlen : w.length ≤ polyBound E.bound x.length := by
      have h1 := congrArg List.length hacc.1; simp only [List.length_take] at h1; omega
    exact ⟨w, hwlen, hacc.2, hQs⟩

/-- Every `Σ⁰_1` language reduces to any oracle `B` via `UnboundedEnumRed`. -/
theorem sigma01_imp_unboundedEnumRed_any {A : Lang} (hA : Sigma01 A) (B : Lang) :
    UnboundedEnumRed A B := by
  rcases hA with ⟨V, hV, hSpec⟩
  exact ⟨V, fun _ => [], hV, polyFn_const [], fun x => by
    rw [hSpec x]; simp⟩

/-- Dropping the witness bound collapses `≤_{e,unb}^p ∅` to `Σ⁰_1`:
`UnboundedEnumRed A emptyOracle ↔ Sigma01 A`. -/
theorem unboundedEnumRed_emptyOracle_iff_sigma01 (A : Lang) :
    UnboundedEnumRed A emptyOracle ↔ Sigma01 A := by
  constructor
  · rintro ⟨V, Q, hV, hQ, hSpec⟩
    let V' : Word → Word := fun pr =>
      [wordToBool (V pr) && wordToBool (allInTable [] (Q pr))]
    have hV' : PolyFn V' :=
      polyFn_andBit hV (polyFn_allInTable (polyFn_const []) hQ)
    refine ⟨V', hV', fun x => ?_⟩
    rw [hSpec x]
    constructor
    · rintro ⟨w, hVw, hQs⟩
      refine ⟨w, ?_⟩
      simp only [V', wordToBool_singleton, Bool.and_eq_true, allInTable_eq, List.all_eq_true,
        tableOracle_nil]
      exact ⟨hVw, hQs⟩
    · rintro ⟨w, hacc⟩
      simp only [V', wordToBool_singleton, Bool.and_eq_true, allInTable_eq, List.all_eq_true,
        tableOracle_nil] at hacc
      exact ⟨w, hacc.1, hacc.2⟩
  · intro hA; exact sigma01_imp_unboundedEnumRed_any hA emptyOracle

/-- `Σ⁰_1` is closed downward under `UnboundedEnumRed` (the r.e. analogue of Selman's `NP`
downward-closure theorem once the polynomial witness bound is dropped). -/
theorem sigma01_closed_downward_under_unboundedEnumRed {A B : Lang}
    (hRed : UnboundedEnumRed A B) (hB : Sigma01 B) : Sigma01 A := by
  rcases hRed with ⟨VA, QA, hVA, hQA, hSpecA⟩
  rcases hB with ⟨VB, hVB, hSpecB⟩
  let stepChk : Word → Word → Word → Word := fun _ q st =>
    let ok := wordToBool (fstWord st)
    let rem := sndWord st
    if wordToBool rem then
      let body := evalUnary .tail rem
      let u := fstWord body
      let rest := sndWord body
      pairWord [ok && wordToBool (VB (pairWord q u))] rest
    else pairWord [false] []
  have hStepPoly : PolyFn (fun z => stepChk (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))) := by
    let gQ := fun z => fstWord (sndWord z)
    let gSt := fun z => sndWord (sndWord z)
    let gOk := fun z => fstWord (gSt z)
    let gRem := fun z => sndWord (gSt z)
    let gBody := fun z => evalUnary .tail (gRem z)
    have hQ : PolyFn gQ := polyFn_fst (polyFn_snd polyFn_id)
    have hSt : PolyFn gSt := polyFn_snd (polyFn_snd polyFn_id)
    have hOk : PolyFn gOk := polyFn_fst hSt
    have hRem : PolyFn gRem := polyFn_snd hSt
    have hBody : PolyFn gBody := polyFn_tail hRem
    have hChk := polyFn_comp hVB (polyFn_pair hQ (polyFn_fst hBody))
    exact polyFn_of_eq
      (polyFn_ite hRem
        (polyFn_pair (polyFn_andBit hOk hChk) (polyFn_snd hBody))
        (polyFn_const (pairWord [false] [])))
      (fun _ => rfl)
  have hFoldLen : ∀ (pr : Word) (qs : List Word) (ok : Bool) (rem : Word),
      (wordListFold stepChk pr qs (pairWord [ok] rem)).length ≤ rem.length + 4 := by
    intro pr qs; induction qs with
    | nil => intro ok rem; simp [wordListFold, pairWord_length]; omega
    | cons q qs ih =>
        intro ok rem; rw [wordListFold]
        cases rem with
        | nil =>
            have hst : stepChk pr q (pairWord [ok] []) = pairWord [false] [] := by
              simp [stepChk, wordToBool]
            rw [hst]; have := ih false []; simp at this ⊢; omega
        | cons b rest =>
            cases b with
            | false =>
                have hst : stepChk pr q (pairWord [ok] (false :: rest)) = pairWord [false] [] := by
                  simp [stepChk, wordToBool]
                rw [hst]; have := ih false []; simp at this ⊢; omega
            | true =>
                let ok' := ok && wordToBool (VB (pairWord q (fstWord rest)))
                have hst : stepChk pr q (pairWord [ok] (true :: rest)) =
                    pairWord [ok'] (sndWord rest) := by
                  simp [stepChk, ok', wordToBool, evalUnary]
                rw [hst]
                have h1 := ih ok' (sndWord rest)
                have h2 := sndWord_length_le rest
                simp only [List.length_cons]; omega
  have hFoldSound : ∀ (pr : Word) (qs : List Word) (ok : Bool) (rem : Word),
      wordToBool (fstWord (wordListFold stepChk pr qs (pairWord [ok] rem))) = true →
        ok = true ∧ ∀ q ∈ qs, B q = true := by
    intro pr qs; induction qs with
    | nil => intro ok rem h; simp [wordListFold] at h; exact ⟨h, by simp⟩
    | cons q qs ih =>
        intro ok rem h; rw [wordListFold] at h
        cases rem with
        | nil =>
            have hst : stepChk pr q (pairWord [ok] []) = pairWord [false] [] := by
              simp [stepChk, wordToBool]
            rw [hst] at h; have := (ih false [] h).1; cases this
        | cons b rest =>
            cases b with
            | false =>
                have hst : stepChk pr q (pairWord [ok] (false :: rest)) = pairWord [false] [] := by
                  simp [stepChk, wordToBool]
                rw [hst] at h; have := (ih false [] h).1; cases this
            | true =>
                let ok' := ok && wordToBool (VB (pairWord q (fstWord rest)))
                have hst : stepChk pr q (pairWord [ok] (true :: rest)) =
                    pairWord [ok'] (sndWord rest) := by
                  simp [stepChk, ok', wordToBool, evalUnary]
                rw [hst] at h
                obtain ⟨h1, htl⟩ := ih ok' (sndWord rest) h
                simp only [ok', Bool.and_eq_true] at h1
                refine ⟨h1.1, fun r hr => ?_⟩
                rcases List.mem_cons.mp hr with rfl | hmem
                · exact (hSpecB r).mpr ⟨fstWord rest, h1.2⟩
                · exact htl r hmem
  have hFoldComplete : ∀ (pr : Word) (qs : List Word), (∀ q ∈ qs, B q = true) →
      ∃ us : List Word,
        wordToBool (fstWord (wordListFold stepChk pr qs
          (pairWord [true] (encodeWordList us)))) = true := by
    intro pr qs; induction qs with
    | nil => intro _; exact ⟨[], by simp [wordListFold]⟩
    | cons q qs ih =>
        intro hall
        obtain ⟨u, hu⟩ := (hSpecB q).mp (hall q (List.mem_cons_self ..))
        obtain ⟨us, hus⟩ := ih (fun r hr => hall r (List.mem_cons_of_mem _ hr))
        refine ⟨u :: us, ?_⟩
        have hst : stepChk pr q (pairWord [true] (encodeWordList (u :: us))) =
            pairWord [true] (encodeWordList us) := by
          simp only [stepChk, encodeWordList, fstWord_pairWord, sndWord_pairWord,
            wordToBool_singleton, show wordToBool (true :: pairWord u (encodeWordList us)) = true
              from rfl, ↓reduceIte, evalUnary, Bool.true_and, hu]
        rw [wordListFold, hst]; exact hus
  let getXW : Word → Word := fun pr => pairWord (fstWord pr) (fstWord (sndWord pr))
  have hGetXW : PolyFn getXW := polyFn_pair (polyFn_fst polyFn_id) (polyFn_fst (polyFn_snd polyFn_id))
  let runFold : Word → Word := fun pr =>
    wordListFold stepChk pr (decodeWordList (QA (getXW pr)))
      (pairWord [true] (sndWord (sndWord pr)))
  have hRunFold : PolyFn runFold :=
    polyFn_wordListFold (cAcc := 4) (polyFn_comp hQA hGetXW)
      (polyFn_pair (polyFn_const [true]) (polyFn_snd (polyFn_snd polyFn_id))) hStepPoly
      fun pr pref _ => by
        have h1 := hFoldLen pr pref true (sndWord (sndWord pr))
        have h2 := (sndWord_length_le _).trans (sndWord_length_le pr)
        have h3 := polyBound_ge_linear 4 pr.length
        omega
  let Vfin : Word → Word := fun pr =>
    [wordToBool (VA (getXW pr)) && wordToBool (fstWord (runFold pr))]
  have hVfin : PolyFn Vfin := polyFn_andBit (polyFn_comp hVA hGetXW) (polyFn_fst hRunFold)
  refine ⟨Vfin, hVfin, fun x => ?_⟩
  rw [hSpecA x]
  constructor
  · rintro ⟨w, hVw, hQs⟩
    obtain ⟨us, hus⟩ := hFoldComplete (pairWord x (pairWord w []))
      (decodeWordList (QA (pairWord x w))) hQs
    refine ⟨pairWord w (encodeWordList us), ?_⟩
    simp only [Vfin, getXW, runFold, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton,
      Bool.and_eq_true]
    have hIndep : ∀ qs st,
        wordListFold stepChk (pairWord x (pairWord w (encodeWordList us))) qs st =
          wordListFold stepChk (pairWord x (pairWord w [])) qs st := by
      intro qs; induction qs with
      | nil => intro _; rfl
      | cons q qs ih => intro st; simp only [wordListFold, stepChk]; exact ih _
    rw [hIndep]; exact ⟨hVw, hus⟩
  · rintro ⟨u, hacc⟩
    simp only [Vfin, getXW, runFold, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton,
      Bool.and_eq_true] at hacc
    exact ⟨fstWord u, hacc.1, (hFoldSound _ _ true _ hacc.2).2⟩

/-- Every computable language is in `Σ⁰_1` (`InComputable ⊆ Sigma01`). -/
theorem inComputable_subset_sigma01 {A : Lang} (hA : InComputable A) : Sigma01 A := by
  rcases hA with ⟨p, hof, hcl, hev⟩
  let V : Word → Word := fun pr =>
    let x := fstWord pr
    let w := sndWord pr
    let res :=
      match evalProg (tableOracle []) (decodeProg (encodeProg p)) [x] w.length with
      | some (r, _, qsr) => pairWord [true] (pairWord r (encodeWordList qsr))
      | none => [false]
    [wordToBool (fstWord res) && wordToBool (fstWord (sndWord res))]
  have hV : PolyFn V := by
    have hSim := polyFn_simProg (polyFn_const (encodeProg p)) (polyFn_fst polyFn_id)
      (polyFn_const []) (polyFn_snd polyFn_id)
    exact polyFn_andBit (polyFn_fst hSim) (polyFn_fst (polyFn_snd hSim))
  refine ⟨V, hV, fun x => ?_⟩
  constructor
  · intro hAx
    obtain ⟨fuel, out, s, hs, hDec⟩ := hev x
    refine ⟨List.replicate fuel true, ?_⟩
    simp [V, decodeProg_encodeProg, tableOracle_nil, hs, hDec, hAx]
  · rintro ⟨w, hacc⟩
    simp only [V, fstWord_pairWord, sndWord_pairWord, decodeProg_encodeProg, tableOracle_nil,
      wordToBool_singleton, Bool.and_eq_true] at hacc
    cases hsim : evalProg emptyOracle p [x] w.length with
    | none => rw [hsim] at hacc; simp [fstWord, parseUnary, wordToBool] at hacc
    | some r =>
        rcases r with ⟨out, s, qs⟩
        rw [hsim] at hacc; simp only [fstWord_pairWord, sndWord_pairWord] at hacc
        obtain ⟨fuel, out', s', hs', hDec⟩ := hev x
        have hd := evalProg_det hsim hs'; simp only [Prod.mk.injEq] at hd
        rcases hd with ⟨rfl, _, _⟩
        rw [← hDec]; exact hacc.2

/-- Every `NP` language is in `Σ⁰_1` (`InNP ⊆ Sigma01`). -/
theorem inNP_subset_sigma01 {A : Lang} (hA : InNP A) : Sigma01 A :=
  (unboundedEnumRed_emptyOracle_iff_sigma01 A).mp
    (polyEnumRed_imp_unboundedEnumRed (inNP_imp_polyEnumRed_any hA emptyOracle))

/-- Every `NP` language is computable (`InNP ⊆ InComputable`) via bounded exhaustive witness search
over `2 ^ (polyBound c |x| + 1)` candidate strings. -/
theorem inNP_subset_inComputable {A : Lang} (hA : InNP A) : InComputable A := by
  rcases hA with ⟨V, c, hV, hSpec⟩
  have hB : PolyFn (fun x => List.replicate (polyBound c x.length) true) := polyFn_padBudget c
  have hW : CompFn (fun x => List.replicate (2 ^ (polyBound c x.length + 1)) true) :=
    compFn_of_eq (compFn_comp (expFn_imp_compFn expFn_pow2) (polyFn_imp_compFn (polyFn_consTrue hB)))
      fun x => by simp
  have hPrep : CompFn (fun x => pairWord x (List.replicate (2 ^ (polyBound c x.length + 1)) true)) :=
    compFn_pair_id hW
  let stepNP : Word → Word → Word → Word := fun inp _ st =>
    let x := fstWord inp
    let cur := fstWord st
    let found := wordToBool (sndWord st)
    if found then st
    else if wordToBool [cur.take (polyBound c x.length) == cur] then
      if wordToBool (V (pairWord x cur)) then pairWord cur [true]
      else pairWord (succWord cur) [false]
    else pairWord (succWord cur) [false]
  have hStepPoly : PolyFn (fun z => stepNP (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z))) := by
    let gX := fun z => fstWord (fstWord z)
    let gSt := fun z => sndWord (sndWord z)
    let gCur := fun z => fstWord (gSt z)
    have hX : PolyFn gX := polyFn_fst (polyFn_fst polyFn_id)
    have hSt : PolyFn gSt := polyFn_snd (polyFn_snd polyFn_id)
    have hCur : PolyFn gCur := polyFn_fst hSt
    have hFit := polyFn_eqWord (polyFn_takeBound c hX hCur) hCur
    have hAcc := polyFn_comp hV (polyFn_pair hX hCur)
    have hNext := polyFn_pair (polyFn_unary .succWord hCur) (polyFn_const [false])
    exact polyFn_of_eq
      (polyFn_ite (polyFn_snd hSt) hSt
        (polyFn_ite hFit (polyFn_ite hAcc (polyFn_pair hCur (polyFn_const [true])) hNext) hNext))
      (fun z => by dsimp only [stepNP, gX, gSt, gCur]; rfl)
  have hSuccNat : ∀ j : Nat, succWord (natToWord j) = natToWord (j + 1) := fun j => by
    rw [← natToWord_wordToNat (succWord (natToWord j)), wordToNat_succWord, wordToNat_natToWord]
  have hKeep : ∀ (inp rem cur : Word),
      bitFold stepNP inp rem (pairWord cur [true]) = pairWord cur [true] := by
    intro inp rem; induction rem with
    | nil => intro _; rfl
    | cons _ bs ih => intro cur; rw [bitFold]; simpa [stepNP] using ih cur
  have hBd : ∀ (inp rem cur : Word) (ok : Bool),
      cur.length + rem.length ≤ inp.length →
      bitFoldBound stepNP inp (polyBound 6 inp.length) rem (pairWord cur [ok]) := by
    intro inp rem; induction rem with
    | nil =>
        intro cur ok hle
        simp only [bitFoldBound, pairWord_length, List.length_singleton]
        have := polyBound_ge_linear 6 inp.length; omega
    | cons b0 bs ih =>
        intro cur ok hle
        have hcurLe : (pairWord cur [ok]).length ≤ polyBound 6 inp.length := by
          simp only [pairWord_length, List.length_singleton]
          have := polyBound_ge_linear 6 inp.length; omega
        refine ⟨hcurLe, ?_⟩
        have hst : stepNP inp (b0 :: bs) (pairWord cur [ok]) =
            if ok then pairWord cur [true]
            else if (cur.take (polyBound c (fstWord inp).length) == cur) &&
                wordToBool (V (pairWord (fstWord inp) cur)) then pairWord cur [true]
            else pairWord (succWord cur) [false] := by
          unfold stepNP; dsimp only
          simp only [fstWord_pairWord, sndWord_pairWord, wordToBool_singleton]
          cases ok <;> simp only [↓reduceIte, Bool.false_eq_true]
          cases (cur.take (polyBound c (fstWord inp).length) == cur) <;> simp
        rw [hst]
        split_ifs
        · exact ih cur true (by simp only [List.length_cons] at hle; omega)
        · exact ih cur true (by simp only [List.length_cons] at hle; omega)
        · exact ih (succWord cur) false
            (by have := succWord_length_le cur; simp only [List.length_cons] at hle; omega)
  let runNP : Word → Word := fun inp =>
    sndWord (bitFold stepNP inp (sndWord inp) (pairWord [] [false]))
  have hRunPoly : PolyFn runNP :=
    polyFn_snd (polyFn_bitFold (cAcc := 6) (polyFn_snd polyFn_id)
      (polyFn_const (pairWord [] [false])) hStepPoly fun inp =>
        hBd inp (sndWord inp) [] false (by simp [sndWord_length_le]))
  have hRunIff : ∀ (inp rem : Word) (j : Nat),
      wordToBool (sndWord (bitFold stepNP inp rem (pairWord (natToWord j) [false]))) = true ↔
        ∃ i < rem.length, (natToWord (j + i)).length ≤ polyBound c (fstWord inp).length ∧
          wordToBool (V (pairWord (fstWord inp) (natToWord (j + i)))) = true := by
    intro inp rem; induction rem with
    | nil => intro j; simp [bitFold]
    | cons b0 bs ih =>
        intro j; rw [bitFold]
        let ok0 := ((natToWord j).take (polyBound c (fstWord inp).length) == natToWord j) &&
          wordToBool (V (pairWord (fstWord inp) (natToWord j)))
        have hst : stepNP inp (b0 :: bs) (pairWord (natToWord j) [false]) =
            if ok0 then pairWord (natToWord j) [true]
            else pairWord (natToWord (j + 1)) [false] := by
          unfold stepNP; dsimp only [ok0]
          simp only [fstWord_pairWord, sndWord_pairWord, wordToBool_singleton, Bool.false_eq_true,
            ↓reduceIte, hSuccNat]
          by_cases h1 : ((natToWord j).take (polyBound c (fstWord inp).length) == natToWord j) = true
          · simp only [h1, ↓reduceIte, Bool.true_and]
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        have hok0_iff : ok0 = true ↔
            (natToWord j).length ≤ polyBound c (fstWord inp).length ∧
            wordToBool (V (pairWord (fstWord inp) (natToWord j))) = true := by
          simp only [ok0, Bool.and_eq_true, beq_iff_eq]
          constructor
          · rintro ⟨h1, h2⟩
            have hl := congrArg List.length h1; simp only [List.length_take] at hl
            exact ⟨by omega, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨List.take_of_length_le h1, h2⟩
        rw [hst]
        cases h : ok0 with
        | true =>
            simp only [↓reduceIte, hKeep, sndWord_pairWord, wordToBool_singleton, true_iff]
            exact ⟨0, Nat.succ_pos _, by simpa using hok0_iff.mp h⟩
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ih (j + 1)]
            constructor
            · rintro ⟨i, hi, h1, h2⟩
              exact ⟨i + 1, Nat.succ_lt_succ hi,
                by simpa [Nat.add_assoc, Nat.add_comm 1 i] using h1,
                by simpa [Nat.add_assoc, Nat.add_comm 1 i] using h2⟩
            · rintro ⟨i, hi, h1, h2⟩
              cases i with
              | zero =>
                  have := hok0_iff.mpr ⟨by simpa using h1, by simpa using h2⟩
                  rw [h] at this; cases this
              | succ i' =>
                  exact ⟨i', Nat.lt_of_succ_lt_succ hi,
                    by simpa [Nat.add_assoc, Nat.add_comm 1 i'] using h1,
                    by simpa [Nat.add_assoc, Nat.add_comm 1 i'] using h2⟩
  refine compFn_inComputable (compFn_comp (polyFn_imp_compFn hRunPoly) hPrep) fun x => ?_
  apply Bool.eq_iff_iff.mpr
  rw [hSpec x]
  have h0 := hRunIff (pairWord x (List.replicate (2 ^ (polyBound c x.length + 1)) true))
    (List.replicate (2 ^ (polyBound c x.length + 1)) true) 0
  simp only [runNP, fstWord_pairWord, sndWord_pairWord, natToWord, Nat.zero_add,
    List.length_replicate] at h0 ⊢
  rw [h0]
  constructor
  · rintro ⟨i, _, hlen, hacc⟩; exact ⟨natToWord i, hlen, hacc⟩
  · rintro ⟨w, hlen, hacc⟩
    have hlt : wordToNat w < 2 ^ (polyBound c x.length + 1) :=
      (wordToNat_lt_pow w).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    exact ⟨wordToNat w, hlt, by simpa [natToWord_wordToNat] using hlen,
      by simpa [natToWord_wordToNat] using hacc⟩

/-- Explicit computable non-`NP` separator (`compLang diagEnumSep`): belongs to `InComputable` and
`Sigma01` and reduces to `emptyOracle` via `UnboundedEnumRed`, yet is neither `PolyEnumRed` to
`emptyOracle` nor in `InNP`. -/
def diagNotNP : Lang := compLang diagEnumSep

/-- `diagNotNP` separates `UnboundedEnumRed` from `PolyEnumRed` and `InNP` inside `InComputable`. -/
theorem diagNotNP_unbounded_vs_polyEnum :
    InComputable diagNotNP ∧
    Sigma01 diagNotNP ∧
    UnboundedEnumRed diagNotNP emptyOracle ∧
    ¬ PolyEnumRed diagNotNP emptyOracle ∧
    ¬ InNP diagNotNP := by
  have hComp : InComputable diagNotNP := inComputable_compl diagEnumSep_inComputable
  have hSig : Sigma01 diagNotNP := inComputable_subset_sigma01 hComp
  have hUnb : UnboundedEnumRed diagNotNP emptyOracle :=
    (unboundedEnumRed_emptyOracle_iff_sigma01 diagNotNP).mpr hSig
  have hNotNP : ¬ InNP diagNotNP := fun hNP =>
    diagEnumSep_compl_not_enumRed (inNP_imp_polyEnumRed_any hNP diagEnumSep)
  have hNotPoly : ¬ PolyEnumRed diagNotNP emptyOracle := fun hRed =>
    hNotNP (inNP_closed_downward_under_enum hRed (inP_subset_inNP inP_emptyOracle))
  exact ⟨hComp, hSig, hUnb, hNotPoly, hNotNP⟩

/-- Universal self-application halting language for `WordProg`: `x` is accepted iff `decodeProg x`
accepts `pairWord x w` within some finite fuel `f` under `emptyOracle` for some witness `w`. -/
noncomputable def haltLang (x : Word) : Bool :=
  @decide (∃ (w : Word) (f : Nat) (out : Word) (s : Nat) (qs : List Word),
    evalProg emptyOracle (decodeProg x) [pairWord x w] f = some (out, s, qs) ∧
      wordToBool out = true) (Classical.propDecidable _)

/-- Specification of `haltLang`. -/
theorem haltLang_iff (x : Word) :
    haltLang x = true ↔
      ∃ (w : Word) (f : Nat) (out : Word) (s : Nat) (qs : List Word),
        evalProg emptyOracle (decodeProg x) [pairWord x w] f = some (out, s, qs) ∧
          wordToBool out = true := by
  simp [haltLang]

/-- `haltLang ∈ Sigma01`. -/
theorem haltLang_sigma01 : Sigma01 haltLang := by
  let V : Word → Word := fun pr =>
    let x := fstWord pr
    let u := sndWord pr
    let w := fstWord u
    let fW := sndWord u
    let res :=
      match evalProg (tableOracle []) (decodeProg x) [pairWord x w] fW.length with
      | some (r, _, qsr) => pairWord [true] (pairWord r (encodeWordList qsr))
      | none => [false]
    [wordToBool (fstWord res) && wordToBool (fstWord (sndWord res))]
  have hV : PolyFn V := by
    let gX := fun pr => fstWord pr
    let gU := fun pr => sndWord pr
    have hX : PolyFn gX := polyFn_fst polyFn_id
    have hU : PolyFn gU := polyFn_snd polyFn_id
    have hSim := polyFn_simProg hX (polyFn_pair hX (polyFn_fst hU)) (polyFn_const []) (polyFn_snd hU)
    exact polyFn_andBit (polyFn_fst hSim) (polyFn_fst (polyFn_snd hSim))
  refine ⟨V, hV, fun x => ?_⟩
  rw [haltLang_iff]
  constructor
  · rintro ⟨w, f, out, s, qs, hev, hout⟩
    refine ⟨pairWord w (List.replicate f true), ?_⟩
    simp [V, tableOracle_nil, hev, hout]
  · rintro ⟨u, hacc⟩
    simp only [V, fstWord_pairWord, sndWord_pairWord, tableOracle_nil, wordToBool_singleton,
      Bool.and_eq_true] at hacc
    cases hsim : evalProg emptyOracle (decodeProg x) [pairWord x (fstWord u)] (sndWord u).length with
    | none => rw [hsim] at hacc; simp [fstWord, parseUnary, wordToBool] at hacc
    | some r =>
        rcases r with ⟨out, s, qs⟩
        rw [hsim] at hacc; simp only [fstWord_pairWord, sndWord_pairWord] at hacc
        exact ⟨fstWord u, (sndWord u).length, out, s, qs, hsim, hacc.2⟩

/-- `compLang haltLang ∉ Sigma01` by diagonal self-application at `encodeProg pV`. -/
theorem haltLang_compl_not_sigma01 : ¬ Sigma01 (compLang haltLang) := by
  rintro ⟨V, ⟨pV, cV, hofV, hclV, hevV⟩, hSpec⟩
  let x := encodeProg pV
  cases hx : haltLang x with
  | true =>
      obtain ⟨w, f, out, s, qs, hev, hout⟩ := (haltLang_iff x).mp hx
      simp only [x, decodeProg_encodeProg] at hev
      obtain ⟨s', hv'⟩ := hevV (pairWord x w)
      have hd := evalProg_det hev hv'; simp only [Prod.mk.injEq] at hd
      rcases hd with ⟨rfl, _, _⟩
      have hComp := (hSpec x).mpr ⟨w, hout⟩
      simp [compLang, hx] at hComp
  | false =>
      have hComp : compLang haltLang x = true := by simp [compLang, hx]
      obtain ⟨w, hVw⟩ := (hSpec x).mp hComp
      obtain ⟨s, hv⟩ := hevV (pairWord x w)
      have hT : haltLang x = true :=
        (haltLang_iff x).mpr ⟨w, polyBound cV (pairWord x w).length, V (pairWord x w), s, [],
          by simp only [x, decodeProg_encodeProg]; exact hv, hVw⟩
      rw [hx] at hT; cases hT

/-- `haltLang` is undecidable (`¬ InComputable haltLang`) and outside `NP` (`¬ InNP haltLang`). -/
theorem haltLang_not_inComputable_and_not_inNP :
    ¬ InComputable haltLang ∧ ¬ InNP haltLang := by
  have hNotComp : ¬ InComputable haltLang := fun hC =>
    haltLang_compl_not_sigma01 (inComputable_subset_sigma01 (inComputable_compl hC))
  exact ⟨hNotComp, fun hNP => hNotComp (inNP_subset_inComputable hNP)⟩

/-- **Sharpness Contrast 2 (unified theorem):** dropping the polynomial witness-length bound
collapses `≤_e^p` into `Σ⁰_1` r.e. enumeration, strictly enlarging `NP` to contain both computable
non-`NP` languages (`diagNotNP`) and undecidable `Σ⁰_1` halting languages (`haltLang`). -/
theorem selman78_sharpness_poly_vs_unbounded_witness :
    (∀ A B : Lang, PolyEnumRed A B → UnboundedEnumRed A B) ∧
    (∀ A : Lang, UnboundedEnumRed A emptyOracle ↔ Sigma01 A) ∧
    (∀ A B : Lang, UnboundedEnumRed A B → Sigma01 B → Sigma01 A) ∧
    (∀ A : Lang, InNP A → InComputable A) ∧
    (∀ A : Lang, InComputable A → Sigma01 A) ∧
    (InComputable diagNotNP ∧ Sigma01 diagNotNP ∧
      UnboundedEnumRed diagNotNP emptyOracle ∧
      ¬ PolyEnumRed diagNotNP emptyOracle ∧ ¬ InNP diagNotNP) ∧
    (Sigma01 haltLang ∧ UnboundedEnumRed haltLang emptyOracle ∧
      ¬ Sigma01 (compLang haltLang) ∧ ¬ InComputable haltLang ∧ ¬ InNP haltLang) :=
  ⟨fun _ _ h => polyEnumRed_imp_unboundedEnumRed h,
   unboundedEnumRed_emptyOracle_iff_sigma01,
   fun _ _ hR hB => sigma01_closed_downward_under_unboundedEnumRed hR hB,
   fun _ h => inNP_subset_inComputable h,
   fun _ h => inComputable_subset_sigma01 h,
   diagNotNP_unbounded_vs_polyEnum,
   ⟨haltLang_sigma01, (unboundedEnumRed_emptyOracle_iff_sigma01 haltLang).mpr haltLang_sigma01,
     haltLang_compl_not_sigma01, haltLang_not_inComputable_and_not_inNP.1,
     haltLang_not_inComputable_and_not_inNP.2⟩⟩

/-! ## Section 3: Sharpness Contrast 3 — Self-Reducible / Tally Contrast -/

/-- A language is a tally (unary) language when every accepted word consists exclusively of `true`. -/
def IsTally (L : Lang) : Prop :=
  ∀ w : Word, L w = true → isAllTrue w = true

/-- `diagConjA` is a tally language. -/
theorem diagConjA_isTally : IsTally diagConjA := fun w hw => by
  unfold diagConjA at hw
  simp only [Bool.and_eq_true] at hw
  exact hw.1.1.1

/-- `diagDisjA` is a tally language. -/
theorem diagDisjA_isTally : IsTally diagDisjA := fun w hw => by
  unfold diagDisjA at hw
  simp only [Bool.and_eq_true] at hw
  exact hw.1.1

/-- `diagExistA` is a tally language. -/
theorem diagExistA_isTally : IsTally diagExistA := fun w hw => by
  unfold diagExistA at hw
  simp only [Bool.and_eq_true] at hw
  exact hw.1

/-- `diagPosSep` is a tally language. -/
theorem diagPosSep_isTally : IsTally diagPosSep := fun w hw => by
  unfold diagPosSep towerLang towerStageAt at hw
  cases hs : stageOfLen w.length with
  | none => rw [hs] at hw; simp [tableOracle_nil, emptyOracle] at hw
  | some k =>
      rw [hs] at hw
      unfold diagPosStage at hw; dsimp only at hw
      split_ifs at hw
      · rw [tableOracle_encodeWordList_iff] at hw
        simp only [List.mem_singleton] at hw
        subst hw; exact isAllTrue_replicate (tower k)
      · simp [tableOracle_nil, emptyOracle] at hw

/-- `diagEnumSep` is a tally language. -/
theorem diagEnumSep_isTally : IsTally diagEnumSep := fun w hw => by
  unfold diagEnumSep at hw
  cases h : isAllTrue w with
  | true => rfl
  | false => simp [h] at hw

/-- Computable bounded existential check over all `k`-bit extensions of `pref` in `B`. -/
def existsExt (B : Lang) (pref : Word) : Nat → Bool
  | 0 => B pref
  | k + 1 => existsExt B (pref ++ [false]) k || existsExt B (pref ++ [true]) k

/-- Specification of `existsExt`: `existsExt B pref k = true ↔ ∃ ext, ext.length = k ∧ B (pref ++ ext) = true`. -/
theorem existsExt_iff (B : Lang) :
    ∀ (k : Nat) (pref : Word),
      existsExt B pref k = true ↔ ∃ ext : Word, ext.length = k ∧ B (pref ++ ext) = true
  | 0, pref => by
      simp only [existsExt]
      constructor
      · intro h; exact ⟨[], rfl, by simpa using h⟩
      · rintro ⟨ext, hlen, hB⟩
        cases ext with
        | nil => simpa using hB
        | cons _ _ => simp at hlen
  | k + 1, pref => by
      simp only [existsExt, Bool.or_eq_true, existsExt_iff B k]
      constructor
      · rintro (⟨ext, hlen, hB⟩ | ⟨ext, hlen, hB⟩)
        · exact ⟨false :: ext, by simp [hlen], by simpa [List.append_assoc] using hB⟩
        · exact ⟨true :: ext, by simp [hlen], by simpa [List.append_assoc] using hB⟩
      · rintro ⟨ext, hlen, hB⟩
        cases ext with
        | nil => simp at hlen
        | cons b tl =>
            have htl : tl.length = k := by simp at hlen; omega
            cases b with
            | false => exact Or.inl ⟨tl, htl, by simpa [List.append_assoc] using hB⟩
            | true => exact Or.inr ⟨tl, htl, by simpa [List.append_assoc] using hB⟩

/-- Downward self-reducible prefix-search tree of an oracle `B`: on `pairWord nUnary pref`
(with `isAllTrue nUnary` and `pref.length ≤ nUnary.length`), accepts iff `pref` extends to a
length-`nUnary.length` member of `B`. -/
def prefixTree (B : Lang) (x : Word) : Bool :=
  let nU := fstWord x
  let pref := sndWord x
  if isAllTrue nU && decide (pref.length ≤ nU.length) then
    existsExt B pref (nU.length - pref.length)
  else false

/-- Base case of downward self-reducibility for `prefixTree B`: leaf nodes (`|pref| = n`) read `B`
directly. -/
theorem prefixTree_base (B : Lang) (n : Nat) (pref : Word) (hlen : pref.length = n) :
    prefixTree B (pairWord (List.replicate n true) pref) = B pref := by
  simp [prefixTree, hlen, existsExt]

/-- Inductive downward self-reducibility equation for `prefixTree B`: every internal node
(`|pref| < n`) equals the disjunction of its two one-bit extensions. -/
theorem prefixTree_step (B : Lang) (n : Nat) (pref : Word) (hlt : pref.length < n) :
    prefixTree B (pairWord (List.replicate n true) pref) =
      (prefixTree B (pairWord (List.replicate n true) (pref ++ [false])) ||
       prefixTree B (pairWord (List.replicate n true) (pref ++ [true]))) := by
  have hdiff : n - pref.length = (n - (pref.length + 1)) + 1 := by omega
  have hle : pref.length ≤ n := Nat.le_of_lt hlt
  have hle1 : pref.length + 1 ≤ n := hlt
  simp [prefixTree, hle, hle1, hdiff, existsExt]

/-- Exact characterization of `prefixTree B`. -/
theorem prefixTree_iff (B : Lang) (x : Word) :
    prefixTree B x = true ↔
      isAllTrue (fstWord x) = true ∧
      ∃ ext : Word, (sndWord x ++ ext).length = (fstWord x).length ∧ B (sndWord x ++ ext) = true := by
  unfold prefixTree; dsimp only
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [existsExt_iff]
    constructor
    · rintro ⟨ext, hlen, hB⟩
      exact ⟨h.1, ext, by simp only [List.length_append, hlen]; omega, hB⟩
    · rintro ⟨_, ext, hlen, hB⟩
      exact ⟨ext, by simp only [List.length_append] at hlen; omega, hB⟩
  · simp only [false_iff, not_and, not_exists]
    intro hall ext hlen
    have hle : (sndWord x).length ≤ (fstWord x).length := by
      simp only [List.length_append] at hlen; omega
    exact absurd (by simp [hall, hle]) h

/-- Every downward self-reducible prefix tree `prefixTree B` is `≤_e^p`-reducible to `B`. -/
theorem prefixTree_polyEnumRed_self (B : Lang) : PolyEnumRed (prefixTree B) B := by
  let V : Word → Word := fun pr =>
    let x := fstWord pr
    let ext := sndWord pr
    [isAllTrue (fstWord x) &&
      wordToBool [List.replicate (sndWord x ++ ext).length true ==
        List.replicate (fstWord x).length true]]
  let Q : Word → Word := fun pr =>
    encodeWordList [sndWord (fstWord pr) ++ sndWord pr]
  have hV : PolyFn V := by
    let gX := fun pr => fstWord pr
    let gExt := fun pr => sndWord pr
    have hX : PolyFn gX := polyFn_fst polyFn_id
    have hExt : PolyFn gExt := polyFn_snd polyFn_id
    have hApp := polyFn_append (polyFn_snd hX) hExt
    exact polyFn_of_eq
      (polyFn_andBit (polyFn_isAllTrue (polyFn_fst hX))
        (polyFn_eqWord (polyFn_lenUnary hApp) (polyFn_lenUnary (polyFn_fst hX))))
      (fun pr => by dsimp only [V, gX, gExt]; rfl)
  have hQ : PolyFn Q :=
    polyFn_of_eq
      (polyFn_consTrue (polyFn_pair (polyFn_append (polyFn_snd (polyFn_fst polyFn_id))
        (polyFn_snd polyFn_id)) (polyFn_const [])))
      (fun _ => rfl)
  let E : PolyEnumOp :=
    { verify := V
      queries := Q
      bound := 1
      verify_poly := hV
      queries_poly := hQ }
  refine ⟨E, fun x => ?_⟩
  rw [prefixTree_iff]; unfold evalEnumOp; dsimp only [E, V, Q]
  constructor
  · rintro ⟨hall, ext, hlen, hB⟩
    have hexLe : ext.length ≤ polyBound 1 x.length := by
      have h1 := fstWord_length_le x
      have h2 := le_polyBound 1 x.length
      simp only [List.length_append] at hlen; omega
    refine ⟨ext, hexLe, ?_, ?_⟩
    · simp [hall, hlen]
    · intro q hq; simp [decodeWordList_encodeWordList] at hq; subst hq; exact hB
  · rintro ⟨ext, _, hacc, hQs⟩
    simp only [fstWord_pairWord, sndWord_pairWord, wordToBool_singleton, Bool.and_eq_true,
      beq_iff_eq] at hacc
    have hlen : (sndWord x ++ ext).length = (fstWord x).length := by
      have := congrArg List.length hacc.2; simpa using this
    exact ⟨hacc.1, ext, hlen, hQs _ (by simp [decodeWordList_encodeWordList])⟩

/-- Downward `NP` preservation of `prefixTree`: `InNP B → InNP (prefixTree B)`. -/
theorem inNP_prefixTree {B : Lang} (hB : InNP B) : InNP (prefixTree B) :=
  inNP_closed_downward_under_enum (prefixTree_polyEnumRed_self B) hB

/-- `diagExistA ≤_m^p prefixTree diagExistB` via the root-prefix embedding `x ↦ pairWord x []`. -/
theorem diagExistA_manyOneRed_prefixTree : PolyManyOneRed diagExistA (prefixTree diagExistB) := by
  refine ⟨fun x => pairWord x [], polyFn_pair polyFn_id (polyFn_const []), fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [diagExistA_iff, prefixTree_iff]
  simp

/-- The downward self-reducible tree `prefixTree diagExistB` separates `≤_e^p` from both `≤_T^p`
and `≤_{pos}^p`. -/
theorem prefixTree_diagExistB_separation :
    PolyEnumRed (prefixTree diagExistB) diagExistB ∧
    ¬ PolyTuringRed (prefixTree diagExistB) diagExistB ∧
    ¬ PolyPosRed (prefixTree diagExistB) diagExistB := by
  have hNotT : ¬ PolyTuringRed (prefixTree diagExistB) diagExistB := fun hT =>
    diagExistA_not_turingRed_diagExistB
      (polyTuringRed_trans (polyManyOneRed_imp_turing diagExistA_manyOneRed_prefixTree) hT)
  exact ⟨prefixTree_polyEnumRed_self diagExistB, hNotT,
    fun hP => hNotT (polyPosRed_imp_turing hP)⟩

/-- **Sharpness Contrast 3 (unified theorem):** explicit tally-language separations across every
step of the `≤_m^p ⊊ ≤_c^p ⊊ ≤_{pos}^p ⊊ ≤_e^p` / `≤_T^p` hierarchy paired with the downward
self-reducible `prefixTree` separation. -/
theorem selman78_sharpness_tally_and_self_reducible :
    (IsTally diagConjA ∧ PolyConjRed diagConjA diagConjB ∧ ¬ PolyManyOneRed diagConjA diagConjB) ∧
    (IsTally diagDisjA ∧ PolyDisjRed diagDisjA diagDisjB ∧ PolyPosRed diagDisjA diagDisjB ∧
      ¬ PolyConjRed diagDisjA diagDisjB) ∧
    (IsTally diagExistA ∧ PolyEnumRed diagExistA diagExistB ∧
      ¬ PolyPosRed diagExistA diagExistB ∧ ¬ PolyTuringRed diagExistA diagExistB) ∧
    (IsTally diagPosSep ∧ PolyTuringRed (compLang diagPosSep) diagPosSep ∧
      ¬ PolyPosRed (compLang diagPosSep) diagPosSep) ∧
    (IsTally diagEnumSep ∧ PolyTuringRed (compLang diagEnumSep) diagEnumSep ∧
      ¬ PolyEnumRed (compLang diagEnumSep) diagEnumSep) ∧
    (∀ (B : Lang) (n : Nat) (pref : Word), pref.length = n →
      prefixTree B (pairWord (List.replicate n true) pref) = B pref) ∧
    (∀ (B : Lang) (n : Nat) (pref : Word), pref.length < n →
      prefixTree B (pairWord (List.replicate n true) pref) =
        (prefixTree B (pairWord (List.replicate n true) (pref ++ [false])) ||
         prefixTree B (pairWord (List.replicate n true) (pref ++ [true])))) ∧
    (∀ B : Lang, PolyEnumRed (prefixTree B) B ∧ (InNP B → InNP (prefixTree B))) ∧
    (PolyManyOneRed diagExistA (prefixTree diagExistB) ∧
      PolyEnumRed (prefixTree diagExistB) diagExistB ∧
      ¬ PolyTuringRed (prefixTree diagExistB) diagExistB ∧
      ¬ PolyPosRed (prefixTree diagExistB) diagExistB) :=
  ⟨⟨diagConjA_isTally, diagConjA_conjRed_diagConjB, diagConjA_not_manyOneRed_diagConjB⟩,
   ⟨diagDisjA_isTally, diagDisjA_disjRed_diagDisjB, diagDisjA_posRed_diagDisjB,
     diagDisjA_not_conjRed_diagDisjB⟩,
   ⟨diagExistA_isTally, diagExistA_enumRed_diagExistB, diagExistA_not_posRed_diagExistB,
     diagExistA_not_turingRed_diagExistB⟩,
   ⟨diagPosSep_isTally, diagPosSep_compl_turingRed, diagPosSep_compl_not_posRed⟩,
   ⟨diagEnumSep_isTally, diagEnumSep_compl_turingRed, diagEnumSep_compl_not_enumRed⟩,
   prefixTree_base,
   prefixTree_step,
   fun B => ⟨prefixTree_polyEnumRed_self B, inNP_prefixTree⟩,
   ⟨diagExistA_manyOneRed_prefixTree, prefixTree_diagExistB_separation.1,
     prefixTree_diagExistB_separation.2.1, prefixTree_diagExistB_separation.2.2⟩⟩

/-! ## Section 4: Six Executable `decide` Witnesses over `WordProg` & `PolyEnumOp` -/

/-- Predicate selecting loop-free, simulator-free `WordProg`s whose exact clocked semantics can be
evaluated by structural recursion on syntax (`evalSimpleProg`). -/
def isSimpleProg : WordProg → Bool
  | .var _ => true
  | .const _ => true
  | .unary _ e => isSimpleProg e
  | .binary _ e₁ e₂ => isSimpleProg e₁ && isSimpleProg e₂
  | .ite c t f => isSimpleProg c && isSimpleProg t && isSimpleProg f
  | .letE v b => isSimpleProg v && isSimpleProg b
  | .oracleQuery e => isSimpleProg e
  | .loopBits _ _ _ => false
  | .simProg _ _ _ _ => false

/-- Structurally recursive clocked evaluator for `isSimpleProg` oracle programs, kernel-reducible
directly under `decide`. -/
def evalSimpleProg (O : Lang) : WordProg → List Word → Nat → Option (Word × Nat × List Word)
  | .var i, env, fuel =>
      match fuel with
      | 0 => none
      | fuel + 1 => if 1 ≤ fuel + 1 then some (env.getD i [], 1, []) else none
  | .const w, _, fuel =>
      match fuel with
      | 0 => none
      | fuel + 1 =>
          let s := w.length + 1
          if s ≤ fuel + 1 then some (w, s, []) else none
  | .unary op e, env, fuel =>
      match fuel with
      | 0 => none
      | fuel + 1 =>
          match evalSimpleProg O e env fuel with
          | none => none
          | some (u, s₁, qs₁) =>
              let s := s₁ + unaryCost u + 1
              if s ≤ fuel + 1 then some (evalUnary op u, s, qs₁) else none
  | .binary op e₁ e₂, env, fuel =>
      match fuel with
      | 0 => none
      | fuel + 1 =>
          match evalSimpleProg O e₁ env fuel with
          | none => none
          | some (u, s₁, qs₁) =>
              match evalSimpleProg O e₂ env (fuel - s₁) with
              | none => none
              | some (v, s₂, qs₂) =>
                  let s := s₁ + s₂ + binaryCost u v + 1
                  if s ≤ fuel + 1 then some (evalBin op u v, s, qs₁ ++ qs₂) else none
  | .ite c t f, env, fuel =>
      match fuel with
      | 0 => none
      | fuel + 1 =>
          match evalSimpleProg O c env fuel with
          | none => none
          | some (vc, sc, qsc) =>
              match (if wordToBool vc then evalSimpleProg O t env (fuel - sc)
                     else evalSimpleProg O f env (fuel - sc)) with
              | none => none
              | some (vb, sb, qsb) =>
                  let s := sc + sb + 1
                  if s ≤ fuel + 1 then some (vb, s, qsc ++ qsb) else none
  | .letE v b, env, fuel =>
      match fuel with
      | 0 => none
      | fuel + 1 =>
          match evalSimpleProg O v env fuel with
          | none => none
          | some (vv, sv, qsv) =>
              match evalSimpleProg O b (vv :: env) (fuel - sv) with
              | none => none
              | some (vb, sb, qsb) =>
                  let s := sv + sb + 1
                  if s ≤ fuel + 1 then some (vb, s, qsv ++ qsb) else none
  | .oracleQuery e, env, fuel =>
      match fuel with
      | 0 => none
      | fuel + 1 =>
          match evalSimpleProg O e env fuel with
          | none => none
          | some (q, s₁, qs₁) =>
              let s := s₁ + q.length + 2
              if s ≤ fuel + 1 then some ([O q], s, qs₁ ++ [q]) else none
  | .loopBits _ _ _, _, _ => none
  | .simProg _ _ _ _, _, _ => none

/-- Exact agreement between structural `evalSimpleProg` and full `evalProg` on every
`isSimpleProg` program. -/
theorem evalSimpleProg_eq_evalProg (O : Lang) :
    ∀ (p : WordProg) (env : List Word) (fuel : Nat),
      isSimpleProg p = true → evalSimpleProg O p env fuel = evalProg O p env fuel
  | .var i, env, fuel, _ => by cases fuel <;> simp [evalSimpleProg, evalProg]
  | .const w, env, fuel, _ => by cases fuel <;> simp [evalSimpleProg, evalProg]
  | .unary op e, env, fuel, hp => by
      simp only [isSimpleProg] at hp
      cases fuel with
      | zero => simp [evalSimpleProg, evalProg]
      | succ fuel =>
          simp only [evalSimpleProg, evalProg, evalSimpleProg_eq_evalProg O e env fuel hp]; rfl
  | .binary op e₁ e₂, env, fuel, hp => by
      simp only [isSimpleProg, Bool.and_eq_true] at hp
      cases fuel with
      | zero => simp [evalSimpleProg, evalProg]
      | succ fuel =>
          simp only [evalSimpleProg, evalProg, evalSimpleProg_eq_evalProg O e₁ env fuel hp.1]
          cases evalProg O e₁ env fuel with
          | none => rfl
          | some r =>
              rcases r with ⟨u, s₁, qs₁⟩
              simp only [evalSimpleProg_eq_evalProg O e₂ env (fuel - s₁) hp.2]; rfl
  | .ite c t f, env, fuel, hp => by
      simp only [isSimpleProg, Bool.and_eq_true] at hp
      cases fuel with
      | zero => simp [evalSimpleProg, evalProg]
      | succ fuel =>
          simp only [evalSimpleProg, evalProg, evalSimpleProg_eq_evalProg O c env fuel hp.1.1]
          cases evalProg O c env fuel with
          | none => rfl
          | some r =>
              rcases r with ⟨vc, sc, qsc⟩
              cases hvc : wordToBool vc with
              | true =>
                  simp only [hvc, ↓reduceIte,
                    evalSimpleProg_eq_evalProg O t env (fuel - sc) hp.1.2]; rfl
              | false =>
                  simp only [hvc, Bool.false_eq_true, ↓reduceIte,
                    evalSimpleProg_eq_evalProg O f env (fuel - sc) hp.2]; rfl
  | .letE v b, env, fuel, hp => by
      simp only [isSimpleProg, Bool.and_eq_true] at hp
      cases fuel with
      | zero => simp [evalSimpleProg, evalProg]
      | succ fuel =>
          simp only [evalSimpleProg, evalProg, evalSimpleProg_eq_evalProg O v env fuel hp.1]
          cases evalProg O v env fuel with
          | none => rfl
          | some r =>
              rcases r with ⟨vv, sv, qsv⟩
              simp only [evalSimpleProg_eq_evalProg O b (vv :: env) (fuel - sv) hp.2]; rfl
  | .oracleQuery e, env, fuel, hp => by
      simp only [isSimpleProg] at hp
      cases fuel with
      | zero => simp [evalSimpleProg, evalProg]
      | succ fuel =>
          simp only [evalSimpleProg, evalProg, evalSimpleProg_eq_evalProg O e env fuel hp]; rfl
  | .loopBits _ _ _, _, _, hp => by simp [isSimpleProg] at hp
  | .simProg _ _ _ _, _, _, hp => by simp [isSimpleProg] at hp

/-- Structurally recursive fuel-bounded word-list decoder, kernel-reducible under `decide`. -/
def decodeWordListFuel : Nat → Word → List Word
  | 0, _ => []
  | _ + 1, [] => []
  | _ + 1, false :: _ => []
  | n + 1, true :: rest => fstWord rest :: decodeWordListFuel n (sndWord rest)

/-- `decodeWordListFuel n enc` agrees with `decodeWordList enc` whenever `enc.length ≤ n`. -/
theorem decodeWordListFuel_eq_decodeWordList :
    ∀ (n : Nat) (enc : Word), enc.length ≤ n → decodeWordListFuel n enc = decodeWordList enc
  | 0, enc, hle => by
      cases enc with
      | nil => simp [decodeWordListFuel]
      | cons _ _ => simp at hle
  | n + 1, [], _ => by simp [decodeWordListFuel]
  | n + 1, false :: rest, _ => by simp [decodeWordListFuel]
  | n + 1, true :: rest, hle => by
      simp only [decodeWordListFuel, decodeWordList_cons_true]
      congr 1
      have h1 := sndWord_length_le rest
      simp only [List.length_cons] at hle
      exact decodeWordListFuel_eq_decodeWordList n (sndWord rest) (by omega)

/-- Concrete 2-query conjunctive oracle `WordProg`: `B([false]) ∧ B([true])`. -/
def witnessConjProg : WordProg :=
  .binary .andBit (.oracleQuery (.const [false])) (.oracleQuery (.const [true]))

/-- Concrete 2-query disjunctive oracle `WordProg`: `B([false]) ∨ B([true])`. -/
def witnessDisjProg : WordProg :=
  .binary .orBit (.oracleQuery (.const [false])) (.oracleQuery (.const [true]))

/-- Concrete 1-query negated oracle `WordProg`: `¬B(x)`. -/
def witnessNegProg : WordProg :=
  .unary .notBit (.oracleQuery (.var 0))

/-- Concrete 1-query positive oracle `WordProg`: `B(x)`. -/
def witnessPosProg : WordProg :=
  .oracleQuery (.var 0)

/-- **Executable `decide` Witness 1 (`Conjunctive WordProg`):**
`witnessConjProg` accepts on `{[false], [true]}` and rejects on `{[false]}`, logging exact query
transcript `[[false], [true]]`. -/
theorem witness_decide_1_conj_wordProg :
    (evalSimpleProg (fun q => decide (q ∈ ([[false], [true]] : List Word)))
        witnessConjProg [[]] 40).map (fun r => (wordToBool r.1, r.2.2)) =
      some (true, [[false], [true]]) ∧
    (evalSimpleProg (fun q => decide (q ∈ ([[false]] : List Word)))
        witnessConjProg [[]] 40).map (fun r => (wordToBool r.1, r.2.2)) =
      some (false, [[false], [true]]) := by
  decide

/-- Bridge of Witness 1 to full `evalProg`. -/
theorem witness_evalProg_1_conj_wordProg :
    (evalProg (fun q => decide (q ∈ ([[false], [true]] : List Word)))
        witnessConjProg [[]] 40).map (fun r => (wordToBool r.1, r.2.2)) =
      some (true, [[false], [true]]) ∧
    (evalProg (fun q => decide (q ∈ ([[false]] : List Word)))
        witnessConjProg [[]] 40).map (fun r => (wordToBool r.1, r.2.2)) =
      some (false, [[false], [true]]) := by
  rw [← evalSimpleProg_eq_evalProg _ witnessConjProg [[]] 40 rfl,
      ← evalSimpleProg_eq_evalProg _ witnessConjProg [[]] 40 rfl]
  exact witness_decide_1_conj_wordProg

/-- **Executable `decide` Witness 2 (`Positive Monotonicity vs. Negated Antitonicity`):**
Enlarging the oracle from `∅` to `{[]}` switches `witnessPosProg` from `false` to `true`, whereas
`witnessNegProg` flips from `true` to `false` (concrete monotonicity violation). -/
theorem witness_decide_2_pos_vs_neg_monotonicity :
    (evalSimpleProg emptyOracle witnessPosProg [[]] 20).map (fun r => (wordToBool r.1, r.2.2)) =
      some (false, [[]]) ∧
    (evalSimpleProg (fun q => q == []) witnessPosProg [[]] 20).map
      (fun r => (wordToBool r.1, r.2.2)) = some (true, [[]]) ∧
    (evalSimpleProg emptyOracle witnessNegProg [[]] 20).map (fun r => (wordToBool r.1, r.2.2)) =
      some (true, [[]]) ∧
    (evalSimpleProg (fun q => q == []) witnessNegProg [[]] 20).map
      (fun r => (wordToBool r.1, r.2.2)) = some (false, [[]]) := by
  decide

/-- Bridge of Witness 2 to full `evalProg`. -/
theorem witness_evalProg_2_pos_vs_neg_monotonicity :
    (evalProg emptyOracle witnessPosProg [[]] 20).map (fun r => (wordToBool r.1, r.2.2)) =
      some (false, [[]]) ∧
    (evalProg (fun q => q == []) witnessPosProg [[]] 20).map
      (fun r => (wordToBool r.1, r.2.2)) = some (true, [[]]) ∧
    (evalProg emptyOracle witnessNegProg [[]] 20).map (fun r => (wordToBool r.1, r.2.2)) =
      some (true, [[]]) ∧
    (evalProg (fun q => q == []) witnessNegProg [[]] 20).map
      (fun r => (wordToBool r.1, r.2.2)) = some (false, [[]]) := by
  rw [← evalSimpleProg_eq_evalProg _ witnessPosProg [[]] 20 rfl,
      ← evalSimpleProg_eq_evalProg _ witnessPosProg [[]] 20 rfl,
      ← evalSimpleProg_eq_evalProg _ witnessNegProg [[]] 20 rfl,
      ← evalSimpleProg_eq_evalProg _ witnessNegProg [[]] 20 rfl]
  exact witness_decide_2_pos_vs_neg_monotonicity

/-- **Executable `decide` Witness 3 (`Disjunctive vs. Conjunctive Asymmetry`):**
On `{[false]}`, `witnessDisjProg` accepts while `witnessConjProg` rejects on the identical query
transcript `[[false], [true]]`. -/
theorem witness_decide_3_disj_vs_conj_asymmetry :
    (evalSimpleProg (fun q => q == [false]) witnessDisjProg [[]] 40).map
      (fun r => (wordToBool r.1, r.2.2)) = some (true, [[false], [true]]) ∧
    (evalSimpleProg (fun q => q == [false]) witnessConjProg [[]] 40).map
      (fun r => (wordToBool r.1, r.2.2)) = some (false, [[false], [true]]) := by
  decide

/-- Bridge of Witness 3 to full `evalProg`. -/
theorem witness_evalProg_3_disj_vs_conj_asymmetry :
    (evalProg (fun q => q == [false]) witnessDisjProg [[]] 40).map
      (fun r => (wordToBool r.1, r.2.2)) = some (true, [[false], [true]]) ∧
    (evalProg (fun q => q == [false]) witnessConjProg [[]] 40).map
      (fun r => (wordToBool r.1, r.2.2)) = some (false, [[false], [true]]) := by
  rw [← evalSimpleProg_eq_evalProg _ witnessDisjProg [[]] 40 rfl,
      ← evalSimpleProg_eq_evalProg _ witnessConjProg [[]] 40 rfl]
  exact witness_decide_3_disj_vs_conj_asymmetry

/-- **Executable `decide` Witness 4 (`Syntactic Oracle Inlining Agreement`):**
`inlineOracle witnessNegProg witnessPosProg` under `B = {[true]}` agrees bit-for-bit with direct
execution of `witnessPosProg` under `compLang B` on both `[true]` and `[false]`. -/
theorem witness_decide_4_inlineOracle_agreement :
    let B : Lang := fun q => q == [true]
    let pInl := inlineOracle witnessNegProg witnessPosProg
    closedAt 1 pInl = true ∧
    (evalSimpleProg B pInl [[true]] 40).map (fun r => wordToBool r.1) =
      (evalSimpleProg (compLang B) witnessPosProg [[true]] 20).map (fun r => wordToBool r.1) ∧
    (evalSimpleProg B pInl [[false]] 40).map (fun r => wordToBool r.1) =
      (evalSimpleProg (compLang B) witnessPosProg [[false]] 20).map (fun r => wordToBool r.1) ∧
    (evalSimpleProg B pInl [[true]] 40).map (fun r => wordToBool r.1) = some false ∧
    (evalSimpleProg B pInl [[false]] 40).map (fun r => wordToBool r.1) = some true := by
  decide

/-- Bridge of Witness 4 to full `evalProg`. -/
theorem witness_evalProg_4_inlineOracle_agreement :
    let B : Lang := fun q => q == [true]
    let pInl := inlineOracle witnessNegProg witnessPosProg
    (evalProg B pInl [[true]] 40).map (fun r => wordToBool r.1) = some false ∧
    (evalProg B pInl [[false]] 40).map (fun r => wordToBool r.1) = some true := by
  dsimp only
  rw [← evalSimpleProg_eq_evalProg _ _ [[true]] 40 rfl,
      ← evalSimpleProg_eq_evalProg _ _ [[false]] 40 rfl]
  exact ⟨witness_decide_4_inlineOracle_agreement.2.2.2.1,
    witness_decide_4_inlineOracle_agreement.2.2.2.2⟩

/-- **Executable `decide` Witness 5 (`Downward Self-Reducible Prefix Tree`):**
Evaluates `prefixTree` over `{[true, false]}` across root, internal nodes, and leaves. -/
theorem witness_decide_5_prefixTree_eval :
    let B : Lang := fun q => q == [true, false]
    prefixTree B (pairWord [true, true] []) = true ∧
    prefixTree B (pairWord [true, true] [true]) = true ∧
    prefixTree B (pairWord [true, true] [false]) = false ∧
    prefixTree B (pairWord [true, true] [true, false]) = true ∧
    prefixTree B (pairWord [true, true] [true, true]) = false := by
  decide

/-- **Executable `decide` Witness 6 (`Positive Query-Set Inclusion Check`):**
Exercises `encodeWordList`, structural `decodeWordListFuel`, and positive query-set inclusion
matching `PolyEnumOp` semantics. -/
theorem witness_decide_6_positive_query_set_check :
    let Q := encodeWordList [[false], [true, false]]
    let qs := decodeWordListFuel Q.length Q
    qs = [[false], [true, false]] ∧
    qs.all (fun q => decide (q ∈ ([[false], [true, false], [true]] : List Word))) = true ∧
    qs.all (fun q => decide (q ∈ ([[false]] : List Word))) = false := by
  decide

/-- Bridge of Witness 6 to full `decodeWordList` and `allInTable`. -/
theorem witness_decodeWordList_6_positive_query_set_check :
    let Q := encodeWordList [[false], [true, false]]
    decodeWordList Q = [[false], [true, false]] ∧
    wordToBool (allInTable (encodeWordList [[false], [true, false], [true]]) Q) = true ∧
    wordToBool (allInTable (encodeWordList [[false]]) Q) = false := by
  have hq : decodeWordList (encodeWordList [[false], [true, false]]) = [[false], [true, false]] := by
    rw [← decodeWordListFuel_eq_decodeWordList _ _ (Nat.le_refl _)]
    exact witness_decide_6_positive_query_set_check.1
  refine ⟨hq, ?_, ?_⟩
  · rw [allInTable_eq, hq]; simp [tableOracle_encodeWordList_iff]
  · rw [allInTable_eq, hq]
    have hnot : tableOracle (encodeWordList [[false]]) [true, false] = false := by
      apply Bool.eq_false_iff.mpr; intro h
      rw [tableOracle_encodeWordList_iff] at h; simp at h
    simp [hnot]

/-! ## Section 5: Master Sharpness & Witnesses Theorem -/

/-- **Master Sharpness & Witnesses Theorem (`Selman 1978`):**
Unites Sharpness Contrasts 1–3 (`Positive vs. Negated Query`, `Poly-Bounded vs. Unbounded
Witnesses`, and `Tally / Downward Self-Reducible Separations`) together with all six executable
`decide` witnesses (bridged to full `evalProg` and `decodeWordList`). -/
theorem selman78_sharpness_and_witnesses_master :
    -- Sharpness Contrast 1: Positive monotonicity vs. single negated query
    ((∀ A B : Lang, PolyPosRed A B → InNP B → InNP A) ∧
      (∀ A B : Lang, PolyEnumRed A B → InNP B → InNP A) ∧
      ((∀ A B : Lang, PolyOneNegRed A B → InNP B → InNP A) ↔ (∀ L : Lang, InNP L ↔ InCoNP L)) ∧
      (InE diagPosSep ∧ PolyOneNegRed (compLang diagPosSep) diagPosSep ∧
        ¬ PolyPosRed (compLang diagPosSep) diagPosSep) ∧
      (InComputable diagEnumSep ∧ PolyOneNegRed (compLang diagEnumSep) diagEnumSep ∧
        ¬ PolyEnumRed (compLang diagEnumSep) diagEnumSep)) ∧
    -- Sharpness Contrast 2: Poly-bounded witness vs. unbounded `Σ⁰_1`
    ((∀ A : Lang, UnboundedEnumRed A emptyOracle ↔ Sigma01 A) ∧
      (∀ A B : Lang, UnboundedEnumRed A B → Sigma01 B → Sigma01 A) ∧
      (InComputable diagNotNP ∧ Sigma01 diagNotNP ∧
        UnboundedEnumRed diagNotNP emptyOracle ∧
        ¬ PolyEnumRed diagNotNP emptyOracle ∧ ¬ InNP diagNotNP) ∧
      (Sigma01 haltLang ∧ UnboundedEnumRed haltLang emptyOracle ∧
        ¬ Sigma01 (compLang haltLang) ∧ ¬ InComputable haltLang ∧ ¬ InNP haltLang)) ∧
    -- Sharpness Contrast 3: Tally hierarchy & downward self-reducible `prefixTree`
    ((IsTally diagConjA ∧ IsTally diagDisjA ∧ IsTally diagExistA ∧
        IsTally diagPosSep ∧ IsTally diagEnumSep) ∧
      (∀ B : Lang, PolyEnumRed (prefixTree B) B ∧ (InNP B → InNP (prefixTree B))) ∧
      (PolyManyOneRed diagExistA (prefixTree diagExistB) ∧
        PolyEnumRed (prefixTree diagExistB) diagExistB ∧
        ¬ PolyTuringRed (prefixTree diagExistB) diagExistB ∧
        ¬ PolyPosRed (prefixTree diagExistB) diagExistB)) ∧
    -- Six executable `decide` witnesses (bridged to `evalProg` / `decodeWordList`)
    (((evalProg (fun q => decide (q ∈ ([[false], [true]] : List Word)))
        witnessConjProg [[]] 40).map (fun r => (wordToBool r.1, r.2.2)) =
        some (true, [[false], [true]])) ∧
      ((evalProg emptyOracle witnessNegProg [[]] 20).map (fun r => (wordToBool r.1, r.2.2)) =
        some (true, [[]])) ∧
      ((evalProg (fun q => q == [false]) witnessDisjProg [[]] 40).map
        (fun r => (wordToBool r.1, r.2.2)) = some (true, [[false], [true]])) ∧
      ((evalProg (fun q => q == [true])
        (inlineOracle witnessNegProg witnessPosProg) [[false]] 40).map
        (fun r => wordToBool r.1) = some true) ∧
      (prefixTree (fun q => q == [true, false]) (pairWord [true, true] []) = true) ∧
      (wordToBool (allInTable (encodeWordList [[false], [true, false], [true]])
        (encodeWordList [[false], [true, false]])) = true)) :=
  ⟨⟨selman78_sharpness_positive_vs_negated.2.1,
    selman78_sharpness_positive_vs_negated.2.2.1,
    selman78_sharpness_positive_vs_negated.2.2.2.2.1,
    selman78_sharpness_positive_vs_negated.2.2.2.2.2.1,
    selman78_sharpness_positive_vs_negated.2.2.2.2.2.2⟩,
   ⟨selman78_sharpness_poly_vs_unbounded_witness.2.1,
    selman78_sharpness_poly_vs_unbounded_witness.2.2.1,
    selman78_sharpness_poly_vs_unbounded_witness.2.2.2.2.2.1,
    selman78_sharpness_poly_vs_unbounded_witness.2.2.2.2.2.2⟩,
   ⟨⟨diagConjA_isTally, diagDisjA_isTally, diagExistA_isTally, diagPosSep_isTally,
     diagEnumSep_isTally⟩,
    fun B => ⟨prefixTree_polyEnumRed_self B, inNP_prefixTree⟩,
    ⟨diagExistA_manyOneRed_prefixTree, prefixTree_diagExistB_separation.1,
      prefixTree_diagExistB_separation.2.1, prefixTree_diagExistB_separation.2.2⟩⟩,
   ⟨witness_evalProg_1_conj_wordProg.1,
    witness_evalProg_2_pos_vs_neg_monotonicity.2.2.1,
    witness_evalProg_3_disj_vs_conj_asymmetry.1,
    witness_evalProg_4_inlineOracle_agreement.2,
    witness_decide_5_prefixTree_eval.1,
    witness_decodeWordList_6_positive_query_set_check.2.1⟩⟩

end PNP.Selman78
