/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BonfanteMarionSupInterpretationsComp

/-!
# Bonfante–Marion–Moyen Polynomial Sup-Interpretations & Predicative Path Ordering (`= FP`)

This module completes the formalization of **Guillaume Bonfante, Jean-Yves Marion, & Jean-Yves
Moyen** (*Theoret. Comput. Sci.* 412(25):2745–2777, 2011; Marion *LICS* 2003), pairing the
certified compiler `compileTieredProgram` and additive polynomial sup-interpretation certificate
`compileTieredPolySupInterp` (from `PNP.BonfanteMarionSupInterpretationsComp`) with:

1. **Predicative Recursive Path Ordering (`compileTieredPredicativePathOrder`):**
   Every `1`-tier Leivant word program `p : TieredWordProg [1] 0` compiles into a well-scoped
   `FOPProgram` satisfying `PredicativePathOrder`, stratifying lower-rank calls, tier-0 vs tier-1
   argument separation (`NormOnlyTerm`), linear self-call counting, and lexicographic subpattern
   decrease (`DecLex`) on every `.wordRec` step.
2. **Big-Step Operational Equivalence (`compileTieredDefs_eval` & `supInterp_predicative_iff_fp`):**
   Every compiled program computes `evalTiered p` via `EvalFOP`, yielding the exact equivalence
   `InSupInterpFOPComputable F ↔ BMPolyTimeFn F`.
3. **Necessity & Tightness Separations (`expTreeCountProg`, `loopIdProg`):**
   - `expTreeCountProg` terminates by unpredicative `LMPOTerminating` while computing words of
     length `2 ^ |w|`, and therefore admits neither `PolySupInterp` nor `PredicativePathOrder`,
     lying strictly outside `BMPolyTimeFn`.
   - `loopIdProg` admits a trivial additive `PolySupInterp` (`θ 0 = 0`), diverges on every input
     under `EvalFOP`, and admits neither `PredicativePathOrder` nor `LMPOTerminating`.

## Prior Art & Contribution

In external proof assistants, Heraud & Nowak (*ITP* 2011) formalized Bellantoni–Cook's
two-sort function algebra against Cobham's `PV` in Coq, Férée, Hainry, Hoyrup, & Péchoux
(*CPP* 2018) formalized first-order polynomial quasi-interpretations in Coq, and Glover &
Hoffmann (*LICS* 2026) formalized Hofmann's `LFPL` in Istari. Building on
`PNP.BonfanteMarionSupInterpretationsComp` and `PNP.LeivantTieredWordRecFPEquiv`, this module
establishes the exact bidirectional equivalence between `InSupInterpFOPComputable` and
`BMPolyTimeFn` together with strict witness separations showing both certificates are necessary.
-/

set_option autoImplicit false

namespace PNP.BonfanteMarionSupInterpretations

open PNP.BellantoniCookSafeRecCore (Word)
open PNP.BellantoniCookFPCharacterization (evalWordRec)
open PNP.HeytingFPBinaryBridge
open PNP.LeivantTieredWordRecCore
open PNP.LeivantTieredWordRecFPEquiv
open PNP.BonfanteMarionSupInterpretationsComp

/-! ## Section 1: Predicative Path Ordering Certificate (`compileTieredPredicativePathOrder`) -/

section PredicativeCertificate

private theorem sliceAt_append_left (a b : List FOPDef) : SliceAt (a ++ b) 0 a :=
  ⟨by simp, fun i hi => by simp [List.getElem_append_left hi]⟩

private theorem sliceAt_append_right (a b : List FOPDef) : SliceAt (a ++ b) a.length b :=
  ⟨by simp, fun i hi => by simp [List.getElem_append_right]⟩

private theorem sliceAt_head {defs a b : List FOPDef} {off : Nat}
    (h : SliceAt defs off (a ++ b)) : SliceAt defs off a :=
  ⟨by have := h.hle; simp at this; omega, fun i hi => by
    have heq' := h.heq i (by simp; omega)
    simpa [List.getElem_append_left hi] using heq'⟩

private theorem sliceAt_tail {defs a b : List FOPDef} {off : Nat}
    (h : SliceAt defs off (a ++ b)) : SliceAt defs (off + a.length) b :=
  ⟨by have := h.hle; simp at this; omega, fun i hi => by
    have heq' := h.heq (a.length + i) (by simp; omega)
    have hlen : a.length ≤ a.length + i := Nat.le_add_right _ _
    have h1 : off + (a.length + i) = off + a.length + i := by omega
    simpa [h1, List.getElem_append_right hlen] using heq'⟩

private theorem sliceAt_single {defs : List FOPDef} {off : Nat} {d : FOPDef}
    (h : SliceAt defs off [d]) : ∃ hlt : off < defs.length, defs[off]'hlt = d :=
  ⟨by have := h.hle; simp at this; omega, by simpa using h.heq 0 (by simp)⟩

private theorem sliceAt_pair {defs : List FOPDef} {off : Nat} {a b : FOPDef}
    (h : SliceAt defs off [a, b]) :
    (∃ h0 : off < defs.length, defs[off]'h0 = a) ∧
    (∃ h1 : off + 1 < defs.length, defs[off + 1]'h1 = b) :=
  ⟨⟨by have := h.hle; simp at this; omega, by simpa using h.heq 0 (by simp)⟩,
   ⟨by have := h.hle; simp at this; omega, by simpa using h.heq 1 (by simp)⟩⟩

private theorem sliceAt_cons_last {defs a : List FOPDef} {d : FOPDef} {off : Nat}
    (h : SliceAt defs off (a ++ [d])) :
    SliceAt defs off a ∧ ∃ hlt : off + a.length < defs.length, defs[off + a.length]'hlt = d :=
  ⟨sliceAt_head h, sliceAt_single (sliceAt_tail h)⟩

private theorem sliceWF_append {fullDefs a b : List FOPDef} {off : Nat}
    (ha : SliceWF fullDefs off a) (hb : SliceWF fullDefs (off + a.length) b) :
    SliceWF fullDefs off (a ++ b) := by
  intro k hk
  by_cases hka : k < a.length
  · simpa [List.getElem_append_left hka] using ha k hka
  · have hge : a.length ≤ k := by omega
    have hk' : k - a.length < b.length := by simp at hk; omega
    simpa [List.getElem_append_right hge] using hb (k - a.length) hk'

private theorem recCallCount_shiftVarTerms (f off n : Nat) :
    ∀ t ∈ shiftVarTerms off n, recCallCount f t = 0 := by
  induction n generalizing off with
  | zero => intro t ht; cases ht
  | succ n ih =>
      intro t ht
      simp only [shiftVarTerms, List.range'_succ, List.map_cons, List.mem_cons] at ht
      rcases ht with rfl | htl
      · rfl
      · exact ih (off + 1) t htl

private theorem recCallCount_normOnlyVarTermsAux (f off : Nat) :
    ∀ Γ t, t ∈ normOnlyVarTermsAux off Γ → recCallCount f t = 0
  | [], _, ht => by cases ht
  | _ :: xs, t, ht => by
      simp only [normOnlyVarTermsAux, List.mem_cons] at ht
      rcases ht with rfl | htl
      · split_ifs <;> rfl
      · exact recCallCount_normOnlyVarTermsAux f (off + 1) xs t htl

private theorem recCallCountList_zero_of_forall (f : Nat) :
    ∀ ts : List FOPTerm, (∀ t ∈ ts, recCallCount f t = 0) → recCallCountList f ts = 0
  | [], _ => rfl
  | t :: ts, h => by
      simp only [recCallCountList, h t (List.mem_cons_self ..),
        recCallCountList_zero_of_forall f ts (fun u hu => h u (List.mem_cons_of_mem _ hu)),
        Nat.zero_add]

private theorem recCallCount_call_ne (f g : Nat) (args : List FOPTerm)
    (hne : g ≠ f) (hargs : ∀ a ∈ args, recCallCount f a = 0) :
    recCallCount f (.call g args) = 0 := by
  have hbeq : (g == f) = false := beq_false_of_ne hne
  simp [recCallCount, hbeq, recCallCountList_zero_of_forall f args hargs]

private theorem normOnlyVarTermsAux_normOnly (P : FOPProgram) (rank : Fin P.numFuncs → Nat)
    (varIsSafe varBound : Nat → Bool) (r : Nat) :
    ∀ (offVar : Nat) (Γ : List Nat),
      (∀ k (hk : k < Γ.length), Γ[k]'hk ≠ 0 →
        varBound (offVar + k) = true ∧ varIsSafe (offVar + k) = false) →
      ∀ a ∈ normOnlyVarTermsAux offVar Γ, NormOnlyTerm P rank varIsSafe varBound r a
  | _, [], _, _, ha => by cases ha
  | offVar, t :: ts, hvars, a, ha => by
      simp only [normOnlyVarTermsAux, List.mem_cons] at ha
      rcases ha with rfl | htl
      · by_cases ht0 : t = 0
        · simp [ht0, NormOnlyTerm]
        · have hbeq : (t == 0) = false := beq_false_of_ne ht0
          have hv := hvars 0 (by simp) ht0
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, NormOnlyTerm]
          exact ⟨by simpa using hv.1, by simpa using hv.2⟩
      · apply normOnlyVarTermsAux_normOnly P rank varIsSafe varBound r (offVar + 1) ts
        · intro k hk hnz
          have hv := hvars (k + 1) (by simp; omega) hnz
          simpa [show offVar + 1 + k = offVar + (k + 1) by omega] using hv
        · exact htl

private theorem predicativeCallArgs_normOnly (P : FOPProgram) (f : Fin P.numFuncs)
    (rank : Fin P.numFuncs → Nat)
    (isSafe : ∀ g : Fin P.numFuncs, Fin (P.arity g) → Bool)
    (isLinear : Fin P.numFuncs → Bool) (normIdxs : List Nat) (lhs : List FOPPat)
    (g : Fin P.numFuncs) :
    ∀ (j offVar : Nat) (Δ : List Nat) (har : P.arity g = j + Δ.length),
      (∀ (k : Nat) (hk : k < Δ.length),
        isSafe g ⟨j + k, by omega⟩ = ctxIsSafe Δ k) →
      (∀ (k : Nat) (hk : k < Δ.length), Δ[k]'hk ≠ 0 →
        varBoundInLHS lhs (offVar + k) = true ∧
        varIsSafeInLHS lhs (fun m => if hm : m < P.arity f then isSafe f ⟨m, hm⟩ else true)
          (offVar + k) = false) →
      PredicativeCallArgs P f rank isSafe isLinear normIdxs lhs g j
        (normOnlyVarTermsAux offVar Δ)
  | _, _, [], _, _, _ => trivial
  | j, offVar, t :: ts, har, hsafe, hvars => by
      dsimp only [normOnlyVarTermsAux, PredicativeCallArgs]
      have hj : j < P.arity g := by simp at har; omega
      have hsf := hsafe 0 (by simp)
      simp only [Nat.add_zero] at hsf
      refine ⟨?_, ?_⟩
      · simp only [hj, ↓reduceDIte]
        by_cases ht0 : t = 0
        · have hbeq : (t == 0) = true := beq_iff_eq.mpr ht0
          have hsfTrue : isSafe g ⟨j, hj⟩ = true := by
            rw [hsf]; simp [ctxIsSafe, ht0]
          simp [hbeq, hsfTrue, PredicativeTerm]
        · have hbeq : (t == 0) = false := beq_false_of_ne ht0
          have hsfFalse : isSafe g ⟨j, hj⟩ = false := by
            rw [hsf]; simp [ctxIsSafe, ht0]
          have hv := hvars 0 (by simp) ht0
          simp only [hbeq, hsfFalse, Bool.false_eq_true, ↓reduceIte, NormOnlyTerm]
          exact ⟨by simpa using hv.1, by simpa using hv.2⟩
      · apply predicativeCallArgs_normOnly P f rank isSafe isLinear normIdxs lhs g (j + 1)
          (offVar + 1) ts (by simp at har ⊢; omega)
        · intro k hk
          have hsfk := hsafe (k + 1) (by simp; omega)
          have h1 : j + (k + 1) = j + 1 + k := by omega
          simpa [h1, ctxIsSafe] using hsfk
        · intro k hk hnz
          have hvk := hvars (k + 1) (by simp; omega) hnz
          have h1 : offVar + (k + 1) = offVar + 1 + k := by omega
          simpa [h1] using hvk

private theorem predicativeCallArgs_shiftVars (P : FOPProgram) (f : Fin P.numFuncs)
    (rank : Fin P.numFuncs → Nat)
    (isSafe : ∀ g : Fin P.numFuncs, Fin (P.arity g) → Bool)
    (isLinear : Fin P.numFuncs → Bool) (normIdxs : List Nat) (lhs : List FOPPat)
    (g : Fin P.numFuncs) :
    ∀ (j offVar : Nat) (Δ : List Nat) (har : P.arity g = j + Δ.length),
      (∀ (k : Nat) (hk : k < Δ.length),
        isSafe g ⟨j + k, by omega⟩ = ctxIsSafe Δ k) →
      (∀ (k : Nat) (hk : k < Δ.length),
        varBoundInLHS lhs (offVar + k) = true ∧
        (Δ[k]'hk ≠ 0 →
          varIsSafeInLHS lhs (fun m => if hm : m < P.arity f then isSafe f ⟨m, hm⟩ else true)
            (offVar + k) = false)) →
      PredicativeCallArgs P f rank isSafe isLinear normIdxs lhs g j
        (shiftVarTerms offVar Δ.length)
  | _, _, [], _, _, _ => trivial
  | j, offVar, t :: ts, har, hsafe, hvars => by
      simp only [List.length_cons, shiftVarTerms, List.range'_succ, List.map_cons,
        PredicativeCallArgs]
      have hj : j < P.arity g := by simp at har; omega
      have hsf := hsafe 0 (by simp)
      simp only [Nat.add_zero] at hsf
      have hv := hvars 0 (by simp)
      refine ⟨?_, ?_⟩
      · simp only [hj, ↓reduceDIte]
        by_cases ht0 : t = 0
        · have hsfTrue : isSafe g ⟨j, hj⟩ = true := by
            rw [hsf]; simp [ctxIsSafe, ht0]
          simp only [hsfTrue, ↓reduceIte, PredicativeTerm]
          simpa using hv.1
        · have hsfFalse : isSafe g ⟨j, hj⟩ = false := by
            rw [hsf]; simp [ctxIsSafe, ht0]
          simp only [hsfFalse, Bool.false_eq_true, ↓reduceIte, NormOnlyTerm]
          exact ⟨by simpa using hv.1, by simpa using hv.2 ht0⟩
      · apply predicativeCallArgs_shiftVars P f rank isSafe isLinear normIdxs lhs g (j + 1)
          (offVar + 1) ts (by simp at har ⊢; omega)
        · intro k hk
          have hsfk := hsafe (k + 1) (by simp; omega)
          have h1 : j + (k + 1) = j + 1 + k := by omega
          simpa [h1, ctxIsSafe] using hsfk
        · intro k hk
          have hvk := hvars (k + 1) (by simp; omega)
          have h1 : offVar + (k + 1) = offVar + 1 + k := by omega
          simpa [h1] using hvk

private theorem predicativeTerm_call_of_args (P : FOPProgram) (f : Fin P.numFuncs)
    (rank : Fin P.numFuncs → Nat)
    (isSafe : ∀ g : Fin P.numFuncs, Fin (P.arity g) → Bool)
    (isLinear : Fin P.numFuncs → Bool) (normIdxs : List Nat) (lhs : List FOPPat)
    (g : Fin P.numFuncs) (hrank : rank g < rank f) (r offVar : Nat) (Δ : List Nat)
    (har : P.arity g = Δ.length)
    (hsafe : ∀ (k : Nat) (hk : k < Δ.length), isSafe g ⟨k, har ▸ hk⟩ = ctxIsSafe Δ k)
    (hvars : ∀ (k : Nat) (hk : k < Δ.length),
      varBoundInLHS lhs (offVar + k) = true ∧
      (Δ[k]'hk ≠ 0 →
        varIsSafeInLHS lhs (fun m => if hm : m < P.arity f then isSafe f ⟨m, hm⟩ else true)
          (offVar + k) = false)) :
    PredicativeTerm P f rank isSafe isLinear normIdxs lhs
      (.call g.1 (if r == 0 then shiftVarTerms offVar Δ.length else normOnlyVarTerms Δ offVar)) := by
  refine Or.inl ⟨g.2, hrank, ?_, ?_⟩
  · split_ifs <;> simp [har]
  · split_ifs
    · exact predicativeCallArgs_shiftVars P f rank isSafe isLinear normIdxs lhs g 0 offVar Δ
        (by simpa using har) (fun k hk => by simpa using hsafe k hk) hvars
    · exact predicativeCallArgs_normOnly P f rank isSafe isLinear normIdxs lhs g 0 offVar Δ
        (by simpa using har) (fun k hk => by simpa using hsafe k hk)
        (fun k hk hnz => ⟨(hvars k hk).1, (hvars k hk).2 hnz⟩)

private theorem normOnlyTerm_call_normOnly (P : FOPProgram) (rank : Fin P.numFuncs → Nat)
    (varIsSafe varBound : Nat → Bool) (rf : Nat) (g : Fin P.numFuncs) (hrank : rank g < rf)
    (offVar : Nat) (Δ : List Nat) (har : P.arity g = Δ.length)
    (hvars : ∀ (k : Nat) (hk : k < Δ.length), Δ[k]'hk ≠ 0 →
      varBound (offVar + k) = true ∧ varIsSafe (offVar + k) = false) :
    NormOnlyTerm P rank varIsSafe varBound rf (.call g.1 (normOnlyVarTerms Δ offVar)) := by
  simp only [NormOnlyTerm]
  exact ⟨g.2, hrank, by simp [har],
    normOnlyVarTermsAux_normOnly P rank varIsSafe varBound rf offVar Δ hvars⟩

private theorem stdVarPats_allVars (P : FOPProgram) (f : Fin P.numFuncs)
    (isSafe : ∀ g : Fin P.numFuncs, Fin (P.arity g) → Bool)
    (Γ : List Nat) (har : P.arity f = Γ.length)
    (hsafe : ∀ (m : Nat) (hm : m < Γ.length), isSafe f ⟨m, har ▸ hm⟩ = ctxIsSafe Γ m) :
    ∀ (k : Nat) (hk : k < Γ.length),
      varBoundInLHS (stdVarPats Γ.length) (0 + k) = true ∧
      (Γ[k]'hk ≠ 0 →
        varIsSafeInLHS (stdVarPats Γ.length)
          (fun m => if hm : m < P.arity f then isSafe f ⟨m, hm⟩ else true) (0 + k) = false) := by
  intro k hk
  refine ⟨by rw [Nat.zero_add, stdVarPats, varBoundInLHS_shiftVarPats]; omega, fun hnz => ?_⟩
  rw [Nat.zero_add, stdVarPats, varIsSafeInLHS,
    varIsSafeAux_shiftVarPats _ 0 0 Γ.length k (Nat.zero_le _) (by omega)]
  have hlt : k < P.arity f := har ▸ hk
  simp only [Nat.zero_add, Nat.sub_zero, hlt, ↓reduceDIte]
  rw [hsafe k hk]
  simp [ctxIsSafe, hk, hnz]

private theorem stdVarPats_tailVars (P : FOPProgram) (f : Fin P.numFuncs)
    (isSafe : ∀ g : Fin P.numFuncs, Fin (P.arity g) → Bool)
    (t0 : Nat) (Γ : List Nat) (har : P.arity f = 1 + Γ.length)
    (hsafe : ∀ (m : Nat) (hm : m < 1 + Γ.length),
      isSafe f ⟨m, har ▸ hm⟩ = ctxIsSafe (t0 :: Γ) m) :
    ∀ (k : Nat) (hk : k < Γ.length),
      varBoundInLHS (stdVarPats (1 + Γ.length)) (1 + k) = true ∧
      (Γ[k]'hk ≠ 0 →
        varIsSafeInLHS (stdVarPats (1 + Γ.length))
          (fun m => if hm : m < P.arity f then isSafe f ⟨m, hm⟩ else true) (1 + k) = false) := by
  intro k hk
  refine ⟨by rw [stdVarPats, varBoundInLHS_shiftVarPats]; omega, fun hnz => ?_⟩
  rw [stdVarPats, varIsSafeInLHS,
    varIsSafeAux_shiftVarPats _ 0 0 (1 + Γ.length) (1 + k) (Nat.zero_le _) (by omega)]
  have hlt : 1 + k < P.arity f := har ▸ (by omega)
  simp only [Nat.zero_add, Nat.sub_zero, hlt, ↓reduceDIte]
  rw [hsafe (1 + k) (by omega)]
  have h1k : 1 + k = k + 1 := Nat.add_comm 1 k
  have hlt1 : k + 1 < (t0 :: Γ).length := by simp; omega
  simp only [ctxIsSafe, h1k, hlt1, ↓reduceDIte, List.getElem_cons_succ, decide_eq_false_iff_not]
  exact hnz

private theorem consShiftVarPats_allVars (P : FOPProgram) (f : Fin P.numFuncs)
    (isSafe : ∀ g : Fin P.numFuncs, Fin (P.arity g) → Bool)
    (p0 : FOPPat) (hp0 : ∀ y, p0.hasVar y = true → y = 0)
    (h0 : Nat) (Γ : List Nat) (har : P.arity f = 1 + Γ.length)
    (hsafe : ∀ (m : Nat) (hm : m < 1 + Γ.length),
      isSafe f ⟨m, har ▸ hm⟩ = ctxIsSafe (h0 :: Γ) m) :
    ∀ (k : Nat) (hk : k < Γ.length),
      varBoundInLHS (p0 :: shiftVarPats 1 Γ.length) (1 + k) = true ∧
      (Γ[k]'hk ≠ 0 →
        varIsSafeInLHS (p0 :: shiftVarPats 1 Γ.length)
          (fun m => if hm : m < P.arity f then isSafe f ⟨m, hm⟩ else true) (1 + k) = false) := by
  intro k hk
  refine ⟨by
    rw [varBoundInLHS_cons_shiftVarPats]
    exact Or.inr ⟨by omega, by omega⟩, fun hnz => ?_⟩
  rw [varIsSafeInLHS_cons_shiftVarPats_tail p0 hp0 _ Γ k hk]
  have hlt : 1 + k < P.arity f := by rw [har]; omega
  simp only [hlt, ↓reduceDIte]
  rw [hsafe (1 + k) (by omega)]
  have h1k : 1 + k = k + 1 := Nat.add_comm 1 k
  have hlt1 : k + 1 < (h0 :: Γ).length := by simp; omega
  simp only [ctxIsSafe, h1k, hlt1, ↓reduceDIte, List.getElem_cons_succ, decide_eq_false_iff_not]
  exact hnz

private theorem packArgs_upper (n : Nat)
    (stepFn : Fin n → Nat → List FOPDef × Nat)
    (hEntry : ∀ j o, (stepFn j o).2 < o + (stepFn j o).1.length) :
    ∀ (off k : Nat) (hk : k ≤ n) (i : Nat) (hi : i < k),
      (packArgs n stepFn off k hk).2[i]'(by rw [packArgs_length]; exact hi) <
        off + (packArgs n stepFn off k hk).1.length
  | _, 0, _, _, hi => (Nat.not_lt_zero _ hi).elim
  | off, k + 1, hk, i, hi => by
      dsimp only [packArgs]
      let p := packArgs n stepFn off k (Nat.le_of_succ_le hk)
      have hpLen : p.2.length = k := packArgs_length n stepFn off k (Nat.le_of_succ_le hk)
      let res := (stepFn ⟨k, hk⟩ (off + p.1.length)).2
      let ys := p.2 ++ [res]
      let ds := p.1 ++ (stepFn ⟨k, hk⟩ (off + p.1.length)).1
      change ys[i]'(by rw [List.length_append, List.length_singleton, hpLen]; exact hi) <
        off + ds.length
      by_cases hik : i < k
      · have ih := packArgs_upper n stepFn hEntry off k (Nat.le_of_succ_le hk) i hik
        have hlen : i < p.2.length := by rw [hpLen]; exact hik
        have heq :
            ys[i]'(by rw [List.length_append, List.length_singleton, hpLen]; exact hi) =
              p.2[i]'hlen :=
          List.getElem_append_left hlen
        rw [heq]
        simp only [ds, List.length_append]
        have ih' : p.2[i]'hlen < off + p.1.length := ih
        omega
      · have hikEq : i = k := by omega
        subst hikEq
        have he := hEntry ⟨i, hk⟩ (off + p.1.length)
        have hle : p.2.length ≤ i := by omega
        let single : List Nat := [res]
        have hlast :
            ys[i]'(by rw [List.length_append, List.length_singleton, hpLen]; exact hi) =
              single[i - p.2.length]'(by rw [hpLen]; simp [single]) :=
          List.getElem_append_right hle
        have hlast' :
            ys[i]'(by rw [List.length_append, List.length_singleton, hpLen]; exact hi) = res := by
          simpa [single, hpLen] using hlast
        rw [hlast']
        simp only [ds, res, List.length_append]
        omega

private theorem predicativeCallArgs_compCallArgs (P : FOPProgram) (f : Fin P.numFuncs)
    (isSafe : ∀ g : Fin P.numFuncs, Fin (P.arity g) → Bool)
    (isLinear : Fin P.numFuncs → Bool) (normIdxs : List Nat) (lhs : List FOPPat)
    (gH : Fin P.numFuncs) (Γ Δ : List Nat) (eArgs : List Nat)
    (harH : P.arity gH = Δ.length)
    (hsfH : ∀ (m : Nat) (hm : m < Δ.length), isSafe gH ⟨m, harH ▸ hm⟩ = ctxIsSafe Δ m)
    (hArgs : ∀ (m : Nat) (_hm : m < Δ.length),
      ∃ gM : Fin P.numFuncs, ∃ harGM : P.arity gM = Γ.length,
        gM.1 = eArgs.getD m 0 ∧ gM.1 < f.1 ∧
        ∀ (j : Nat) (hj : j < Γ.length), isSafe gM ⟨j, harGM ▸ hj⟩ = ctxIsSafe Γ j)
    (hvars : ∀ (k : Nat) (hk : k < Γ.length),
      varBoundInLHS lhs k = true ∧
      (Γ[k]'hk ≠ 0 →
        varIsSafeInLHS lhs
          (fun m => if _hm : m < P.arity f then isSafe f ⟨m, _hm⟩ else true) k = false)) :
    ∀ (idx : Nat) (ds : List Nat),
      (∀ (j : Nat) (hj : j < ds.length), ∃ hlt : idx + j < Δ.length, Δ[idx + j]'hlt = ds[j]'hj) →
      PredicativeCallArgs P f (fun g => g.1) isSafe isLinear normIdxs lhs gH idx
        (compCallArgs Γ eArgs idx ds)
  | _, [], _ => trivial
  | idx, t :: ts, hdrop => by
      dsimp only [compCallArgs, PredicativeCallArgs]
      rcases hdrop 0 (by simp) with ⟨hidx, hteq⟩
      have hidxlt : idx < P.arity gH := by rw [harH]; simpa using hidx
      rcases hArgs idx (by simpa using hidx) with ⟨gM, harGM, hgmEq, hgmRank, hsfGM⟩
      have hsfAt : isSafe gH ⟨idx, hidxlt⟩ = ctxIsSafe Δ idx := by
        simpa using hsfH idx (by simpa using hidx)
      have hteq0 : t = Δ[idx]'(by simpa using hidx) := by simpa using hteq.symm
      refine ⟨?_, ?_⟩
      · simp only [hidxlt, ↓reduceDIte]
        by_cases ht0 : t = 0
        · have hd0 : Δ[idx]'(by simpa using hidx) = 0 := by rw [← hteq0, ht0]
          have hsfTrue : isSafe gH ⟨idx, hidxlt⟩ = true := by rw [hsfAt]; simp [ctxIsSafe, hd0]
          simp only [hsfTrue, ↓reduceIte]
          have hpt := predicativeTerm_call_of_args P f (fun g => g.1) isSafe isLinear normIdxs lhs
            gM hgmRank 0 0 Γ harGM hsfGM (fun k hk => by simpa using hvars k hk)
          simp only [beq_self_eq_true, ↓reduceIte] at hpt
          simp only [ht0, beq_self_eq_true, ↓reduceIte, ← hgmEq]
          exact hpt
        · have hdNz : Δ[idx]'(by simpa using hidx) ≠ 0 := by rw [← hteq0]; exact ht0
          have hsfFalse : isSafe gH ⟨idx, hidxlt⟩ = false := by
            rw [hsfAt]
            simp [ctxIsSafe, show idx < Δ.length by simpa using hidx, hdNz]
          have hbeq : (t == 0) = false := beq_false_of_ne ht0
          simp only [hsfFalse, Bool.false_eq_true, ↓reduceIte]
          have hnt := normOnlyTerm_call_normOnly P (fun g => g.1)
            (varIsSafeInLHS lhs (fun m => if hm : m < P.arity f then isSafe f ⟨m, hm⟩ else true))
            (varBoundInLHS lhs) f.1 gM hgmRank 0 Γ harGM
            (fun k hk hnz => by simpa using ⟨(hvars k hk).1, (hvars k hk).2 hnz⟩)
          rw [hgmEq] at hnt
          simpa [hbeq] using hnt
      · apply predicativeCallArgs_compCallArgs P f isSafe isLinear normIdxs lhs gH Γ Δ eArgs
          harH hsfH hArgs hvars (idx + 1) ts
        intro j _hj
        rcases hdrop (j + 1) (by simp; omega) with ⟨hlt, heq⟩
        simp only [List.getElem_cons_succ] at heq
        exact ⟨by omega, by simpa [show idx + 1 + j = idx + (j + 1) by omega] using heq⟩

private theorem recCallCountList_compCallArgs (f : Nat) (Γ Δ : List Nat) (eArgs : List Nat)
    (hNe : ∀ (m : Nat), m < Δ.length → eArgs.getD m 0 ≠ f) :
    ∀ (idx : Nat) (ds : List Nat),
      (∀ (j : Nat) (_hj : j < ds.length), idx + j < Δ.length) →
      recCallCountList f (compCallArgs Γ eArgs idx ds) = 0
  | _, [], _ => rfl
  | idx, t :: ts, hlt => by
      dsimp only [compCallArgs, recCallCountList]
      have harg : ∀ a ∈ (if t == 0 then stdVarTerms Γ.length else normOnlyVarTerms Γ 0),
          recCallCount f a = 0 := by
        intro a ha
        split_ifs at ha
        · exact recCallCount_shiftVarTerms f 0 Γ.length a ha
        · exact recCallCount_normOnlyVarTermsAux f 0 Γ a ha
      have h0 := recCallCount_call_ne f (eArgs.getD idx 0) _
        (hNe idx (by simpa using hlt 0 (by simp))) harg
      have htail := recCallCountList_compCallArgs f Γ Δ eArgs hNe (idx + 1) ts
        (fun j hj => by
          have hj' : idx + 1 + j = idx + (j + 1) := by omega
          rw [hj']
          exact hlt (j + 1) (by simp; omega))
      rw [h0, htail]

private theorem recCallCountList_zero_mem (f : Nat) :
    ∀ ts : List FOPTerm, recCallCountList f ts = 0 → ∀ t ∈ ts, recCallCount f t = 0
  | [], _, _, ht => by cases ht
  | t :: ts, h, u, hu => by
      simp only [recCallCountList] at h
      simp only [List.mem_cons] at hu
      rcases hu with rfl | htl
      · omega
      · exact recCallCountList_zero_mem f ts (by omega) u htl

private theorem predicativeTermList_shiftVars_cons0 (P : FOPProgram) (f : Fin P.numFuncs)
    (isSafe : ∀ g : Fin P.numFuncs, Fin (P.arity g) → Bool)
    (isLinear : Fin P.numFuncs → Bool) (normIdxs : List Nat) (lhs : List FOPPat) :
    ∀ (j off n : Nat),
      (∀ k, k < n → varBoundInLHS lhs (off + k) = true) →
      PredicativeTermList P f (fun g => g.1) isSafe isLinear normIdxs lhs f j
        (shiftVarTerms off n)
  | _, _, 0, _ => trivial
  | j, off, n + 1, hbound => by
      simp only [shiftVarTerms, List.range'_succ, List.map_cons, PredicativeTermList]
      refine ⟨by simpa [PredicativeTerm] using hbound 0 (Nat.zero_lt_succ _), ?_⟩
      apply predicativeTermList_shiftVars_cons0 P f isSafe isLinear normIdxs lhs (j + 1)
        (off + 1) n
      intro k hk
      simpa [show off + 1 + k = off + (k + 1) by omega] using hbound (k + 1) (Nat.succ_lt_succ hk)

/-- Slice-level predicative path-order invariant (`SlicePred`) asserted on every function slice
of `compileTieredProgram p`. -/
def SlicePred (_fullDefs : List FOPDef) (P : FOPProgram)
    (rank : Fin P.numFuncs → Nat)
    (isSafe : ∀ g : Fin P.numFuncs, Fin (P.arity g) → Bool)
    (isLinear : Fin P.numFuncs → Bool)
    (normIdxs : Fin P.numFuncs → List Nat)
    (off : Nat) (sub : List FOPDef) : Prop :=
  ∀ (k : Nat) (_hk : k < sub.length) (hlt : off + k < P.numFuncs),
    ∀ rule ∈ P.rules ⟨off + k, hlt⟩,
      PredicativeTerm P ⟨off + k, hlt⟩ rank isSafe isLinear (normIdxs ⟨off + k, hlt⟩)
        rule.lhs rule.rhs ∧
      (isLinear ⟨off + k, hlt⟩ = true → recCallCount (⟨off + k, hlt⟩ : Fin P.numFuncs).1 rule.rhs ≤ 1)

private theorem slicePred_append {fullDefs a b : List FOPDef} {P : FOPProgram}
    {rank : Fin P.numFuncs → Nat}
    {isSafe : ∀ g : Fin P.numFuncs, Fin (P.arity g) → Bool}
    {isLinear : Fin P.numFuncs → Bool} {normIdxs : Fin P.numFuncs → List Nat} {off : Nat}
    (ha : SlicePred fullDefs P rank isSafe isLinear normIdxs off a)
    (hb : SlicePred fullDefs P rank isSafe isLinear normIdxs (off + a.length) b) :
    SlicePred fullDefs P rank isSafe isLinear normIdxs off (a ++ b) := by
  intro k hk hlt rule hr
  by_cases hka : k < a.length
  · exact ha k hka hlt rule hr
  · have hk' : k - a.length < b.length := by simp at hk; omega
    have hlt' : off + a.length + (k - a.length) < P.numFuncs := by
      simpa [show off + a.length + (k - a.length) = off + k by omega] using hlt
    have h1 := hb (k - a.length) hk' hlt'
    have hge : a.length ≤ k := Nat.le_of_not_lt hka
    have hfeq : (⟨off + a.length + (k - a.length), hlt'⟩ : Fin P.numFuncs) = ⟨off + k, hlt⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hfeq] at h1
    exact h1 rule hr

private theorem baseFOPDefs_slicePred (fullDefs : List FOPDef) (P : FOPProgram)
    (hNum : P.numFuncs = fullDefs.length)
    (hRules : ∀ f : Fin P.numFuncs, P.rules f = (fullDefs[f.1]'(hNum ▸ f.2)).rules)
    (isSafe : ∀ g : Fin P.numFuncs, Fin (P.arity g) → Bool)
    (isLinear : Fin P.numFuncs → Bool) (normIdxs : Fin P.numFuncs → List Nat)
    (hBase : SliceAt fullDefs 0 baseFOPDefs) :
    SlicePred fullDefs P (fun g => g.1) isSafe isLinear normIdxs 0 baseFOPDefs := by
  intro k hk hlt rule hr
  rw [hRules] at hr
  have hk2 : k = 0 ∨ k = 1 := by simp [baseFOPDefs] at hk; omega
  have heq := hBase.heq k hk
  dsimp only [Nat.zero_add] at heq hlt ⊢
  rw [heq] at hr
  rcases hk2 with rfl | rfl
  · simp only [baseFOPDefs, tailNormDef, List.getElem_cons_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨trivial, fun _ => Nat.zero_le _⟩
    · refine ⟨?_, fun _ => Nat.zero_le _⟩
      simp [PredicativeTerm, varBoundInLHS, FOPPat.hasVar]
    · refine ⟨?_, fun _ => Nat.zero_le _⟩
      simp [PredicativeTerm, varBoundInLHS, FOPPat.hasVar]
  · simp only [baseFOPDefs, tailSafeDef, List.getElem_cons_succ, List.getElem_cons_zero,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨trivial, fun _ => Nat.zero_le _⟩
    · refine ⟨?_, fun _ => Nat.zero_le _⟩
      simp [PredicativeTerm, varBoundInLHS, FOPPat.hasVar]
    · refine ⟨?_, fun _ => Nat.zero_le _⟩
      simp [PredicativeTerm, varBoundInLHS, FOPPat.hasVar]

private theorem getElem_congr_idx {α : Type _} (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (h : i = j) {v : α}
    (hv : xs[i]'hi = v) : xs[j]'hj = v := by
  subst h; exact hv

private theorem compileTieredDefs_slicePred (fullDefs : List FOPDef) (P : FOPProgram)
    (hNum : P.numFuncs = fullDefs.length)
    (hAr : ∀ f : Fin P.numFuncs, P.arity f = (fullDefs[f.1]'(hNum ▸ f.2)).arity)
    (hRules : ∀ f : Fin P.numFuncs, P.rules f = (fullDefs[f.1]'(hNum ▸ f.2)).rules)
    (isSafe : ∀ g : Fin P.numFuncs, Fin (P.arity g) → Bool)
    (hSafe : ∀ g i, isSafe g i = (fullDefs[g.1]'(hNum ▸ g.2)).isSafe i.1)
    (isLinear : Fin P.numFuncs → Bool)
    (hLin : ∀ g, isLinear g = true)
    (normIdxs : Fin P.numFuncs → List Nat)
    (hNorm : ∀ g, normIdxs g = (fullDefs[g.1]'(hNum ▸ g.2)).normIdxs)
    (hBase : SliceAt fullDefs 0 baseFOPDefs) :
    ∀ {Γ : List Nat} {r : Nat} (e : TieredWordProg Γ r) (off : Nat),
      2 ≤ off → e.maxTier ≤ 1 →
      SliceAt fullDefs off (compileTieredDefs e off).1 →
      SlicePred fullDefs P (fun g => g.1) isSafe isLinear normIdxs off
        (compileTieredDefs e off).1
  | Γ, r, .nil _ _, off, _, _, hs => by
      intro k hk hlt rule hr
      have hk0 : k = 0 := by simp [compileTieredDefs] at hk; omega
      subst hk0
      dsimp only [compileTieredDefs] at hs hr ⊢
      rcases sliceAt_single hs with ⟨_, heq⟩
      rw [hRules] at hr
      simp only [Nat.add_zero] at hr ⊢
      rw [heq] at hr
      simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨trivial, fun _ => Nat.zero_le _⟩
  | Γ, r, .var i _ hr0, off, _, _, hs => by
      intro k hk hlt rule hr
      have hk0 : k = 0 := by simp [compileTieredDefs] at hk; omega
      subst hk0
      dsimp only [compileTieredDefs] at hs hr ⊢
      rcases sliceAt_single hs with ⟨_, heq⟩
      rw [hRules] at hr
      simp only [Nat.add_zero] at hr ⊢
      rw [heq] at hr
      simp only [List.mem_singleton] at hr
      subst hr
      refine ⟨?_, fun _ => Nat.zero_le _⟩
      dsimp only [PredicativeTerm]
      rw [stdVarPats, varBoundInLHS_shiftVarPats]
      exact ⟨Nat.zero_le _, by simp [i.isLt]⟩
  | Γ, r, .cons0 e, off, hoff, heMax, hs => by
      dsimp only [compileTieredDefs] at hs ⊢
      rcases sliceAt_cons_last hs with ⟨hsE, _, heqW⟩
      have heSpec := compileTieredDefs_entry_spec e off
      rcases heSpec.2.2 fullDefs hsE with ⟨heLt, harE, hsfE, _, _, _⟩
      refine slicePred_append
        (compileTieredDefs_slicePred fullDefs P hNum hAr hRules isSafe hSafe isLinear hLin
          normIdxs hNorm hBase e off hoff heMax hsE) ?_
      intro k hk hlt rule hr
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp only [Nat.add_zero] at hlt hr ⊢
      rw [hRules, heqW] at hr
      simp only [List.mem_singleton] at hr
      subst hr
      let f : Fin P.numFuncs := ⟨off + (compileTieredDefs e off).1.length, hlt⟩
      let ee : Fin P.numFuncs := ⟨(compileTieredDefs e off).2, hNum ▸ heLt⟩
      have hrank : ee.1 < f.1 := by dsimp only [ee, f]; omega
      have harF : P.arity f = Γ.length := by rw [hAr]; simp [f, heqW]
      have hsfF : ∀ m hm, isSafe f ⟨m, harF ▸ hm⟩ = ctxIsSafe Γ m := fun m _ => by
        rw [hSafe]; simp [f, heqW]
      have harEE : P.arity ee = Γ.length := by rw [hAr]; exact harE
      have hsfEE : ∀ m hm, isSafe ee ⟨m, harEE ▸ hm⟩ = ctxIsSafe Γ m := fun m _ => by
        rw [hSafe]; exact congrArg (· m) hsfE
      have hvarsAll := stdVarPats_allVars P f isSafe Γ harF hsfF
      have hpt := predicativeTerm_call_of_args P f (fun g => g.1) isSafe isLinear (normIdxs f)
        (stdVarPats Γ.length) ee hrank r 0 Γ harEE hsfEE hvarsAll
      refine ⟨hpt, fun _ => ?_⟩
      dsimp only
      change recCallCount f.1 (.call ee.1 _) ≤ 1
      rw [recCallCount_call_ne f.1 ee.1 _ (by omega) fun a ha => ?_]
      · exact Nat.zero_le _
      · split_ifs at ha
        · exact recCallCount_shiftVarTerms f.1 0 Γ.length a ha
        · exact recCallCount_normOnlyVarTermsAux f.1 0 Γ a ha
  | Γ, r, .cons1 e, off, hoff, heMax, hs => by
      dsimp only [compileTieredDefs] at hs ⊢
      rcases sliceAt_cons_last hs with ⟨hsE, _, heqW⟩
      have heSpec := compileTieredDefs_entry_spec e off
      rcases heSpec.2.2 fullDefs hsE with ⟨heLt, harE, hsfE, _, _, _⟩
      refine slicePred_append
        (compileTieredDefs_slicePred fullDefs P hNum hAr hRules isSafe hSafe isLinear hLin
          normIdxs hNorm hBase e off hoff heMax hsE) ?_
      intro k hk hlt rule hr
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp only [Nat.add_zero] at hlt hr ⊢
      rw [hRules, heqW] at hr
      simp only [List.mem_singleton] at hr
      subst hr
      let f : Fin P.numFuncs := ⟨off + (compileTieredDefs e off).1.length, hlt⟩
      let ee : Fin P.numFuncs := ⟨(compileTieredDefs e off).2, hNum ▸ heLt⟩
      have hrank : ee.1 < f.1 := by dsimp only [ee, f]; omega
      have harF : P.arity f = Γ.length := by rw [hAr]; simp [f, heqW]
      have hsfF : ∀ m hm, isSafe f ⟨m, harF ▸ hm⟩ = ctxIsSafe Γ m := fun m _ => by
        rw [hSafe]; simp [f, heqW]
      have harEE : P.arity ee = Γ.length := by rw [hAr]; exact harE
      have hsfEE : ∀ m hm, isSafe ee ⟨m, harEE ▸ hm⟩ = ctxIsSafe Γ m := fun m _ => by
        rw [hSafe]; exact congrArg (· m) hsfE
      have hvarsAll := stdVarPats_allVars P f isSafe Γ harF hsfF
      have hpt := predicativeTerm_call_of_args P f (fun g => g.1) isSafe isLinear (normIdxs f)
        (stdVarPats Γ.length) ee hrank r 0 Γ harEE hsfEE hvarsAll
      refine ⟨hpt, fun _ => ?_⟩
      dsimp only
      change recCallCount f.1 (.call ee.1 _) ≤ 1
      rw [recCallCount_call_ne f.1 ee.1 _ (by omega) fun a ha => ?_]
      · exact Nat.zero_le _
      · split_ifs at ha
        · exact recCallCount_shiftVarTerms f.1 0 Γ.length a ha
        · exact recCallCount_normOnlyVarTermsAux f.1 0 Γ a ha
  | Γ, r, .tail e, off, hoff, heMax, hs => by
      dsimp only [compileTieredDefs] at hs ⊢
      rcases sliceAt_cons_last hs with ⟨hsE, _, heqW⟩
      have heSpec := compileTieredDefs_entry_spec e off
      rcases heSpec.2.2 fullDefs hsE with ⟨heLt, harE, hsfE, _, _, _⟩
      refine slicePred_append
        (compileTieredDefs_slicePred fullDefs P hNum hAr hRules isSafe hSafe isLinear hLin
          normIdxs hNorm hBase e off hoff heMax hsE) ?_
      intro k hk hlt rule hr
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp only [Nat.add_zero] at hlt hr ⊢
      rw [hRules, heqW] at hr
      simp only [List.mem_singleton] at hr
      subst hr
      let f : Fin P.numFuncs := ⟨off + (compileTieredDefs e off).1.length, hlt⟩
      let ee : Fin P.numFuncs := ⟨(compileTieredDefs e off).2, hNum ▸ heLt⟩
      have hrankE : ee.1 < f.1 := by dsimp only [ee, f]; omega
      have hbaseLen : 2 ≤ fullDefs.length := by
        have := hBase.hle; simp [baseFOPDefs] at this; omega
      have htail0 : fullDefs[0]'(by omega) = tailNormDef := by
        simpa [baseFOPDefs] using hBase.heq 0 (by simp [baseFOPDefs])
      have htail1 : fullDefs[1]'(by omega) = tailSafeDef := by
        simpa [baseFOPDefs] using hBase.heq 1 (by simp [baseFOPDefs])
      have harF : P.arity f = Γ.length := by rw [hAr]; simp [f, heqW]
      have hsfF : ∀ m hm, isSafe f ⟨m, harF ▸ hm⟩ = ctxIsSafe Γ m := fun m _ => by
        rw [hSafe]; simp [f, heqW]
      have harEE : P.arity ee = Γ.length := by rw [hAr]; exact harE
      have hsfEE : ∀ m hm, isSafe ee ⟨m, harEE ▸ hm⟩ = ctxIsSafe Γ m := fun m _ => by
        rw [hSafe]; exact congrArg (· m) hsfE
      have hvarsAll := stdVarPats_allVars P f isSafe Γ harF hsfF
      by_cases hr0 : r = 0
      · have hbeq : (r == 0) = true := beq_iff_eq.mpr hr0
        have hg1 : 1 < P.numFuncs := hNum ▸ (by omega)
        let g1 : Fin P.numFuncs := ⟨1, hg1⟩
        have harG1 : P.arity g1 = 1 := by rw [hAr]; simp [g1, htail1, tailSafeDef]
        have hsfG1 : isSafe g1 ⟨0, by rw [harG1]; omega⟩ = true := by
          rw [hSafe]; simp [g1, htail1, tailSafeDef, ctxIsSafe]
        have hptCall := predicativeTerm_call_of_args P f (fun g => g.1) isSafe isLinear
          (normIdxs f) (stdVarPats Γ.length) ee hrankE 0 0 Γ harEE hsfEE hvarsAll
        simp only [beq_self_eq_true, ↓reduceIte] at hptCall
        simp only [hbeq, ↓reduceIte]
        refine ⟨Or.inl ⟨hg1, by dsimp [g1, f]; omega, harG1.symm, ?_⟩, fun _ => ?_⟩
        · have har1' : P.arity ⟨1, hg1⟩ = 1 := harG1
          have h0lt1 : 0 < P.arity ⟨1, hg1⟩ := by rw [har1']; omega
          simp only [PredicativeCallArgs, h0lt1, ↓reduceDIte]
          have hsf1' : isSafe ⟨1, hg1⟩ ⟨0, h0lt1⟩ = true := hsfG1
          simp only [hsf1', ↓reduceIte, and_true]
          exact hptCall
        · have hne1 : 1 ≠ f.1 := by dsimp [f]; omega
          have hneE : ee.1 ≠ f.1 := by dsimp [ee, f]; omega
          rw [recCallCount_call_ne f.1 1 _ hne1 fun a ha => by
            simp only [List.mem_singleton] at ha; subst ha
            exact recCallCount_call_ne f.1 ee.1 _ hneE fun b hb =>
              recCallCount_shiftVarTerms f.1 0 Γ.length b hb]
          exact Nat.zero_le _
      · have hbeq : (r == 0) = false := beq_false_of_ne hr0
        have hg0 : 0 < P.numFuncs := hNum ▸ (by omega)
        let g0 : Fin P.numFuncs := ⟨0, hg0⟩
        have harG0 : P.arity g0 = 1 := by rw [hAr]; simp [g0, htail0, tailNormDef]
        have hsfG0 : isSafe g0 ⟨0, by rw [harG0]; omega⟩ = false := by
          rw [hSafe]; simp [g0, htail0, tailNormDef, ctxIsSafe]
        have hnormCall := normOnlyTerm_call_normOnly P (fun g => g.1)
          (varIsSafeInLHS (stdVarPats Γ.length)
            (fun m => if hm : m < P.arity f then isSafe f ⟨m, hm⟩ else true))
          (varBoundInLHS (stdVarPats Γ.length)) f.1 ee hrankE 0 Γ harEE
          (fun k hk hnz => ⟨(hvarsAll k hk).1, (hvarsAll k hk).2 hnz⟩)
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        refine ⟨Or.inl ⟨hg0, by dsimp [g0, f]; omega, harG0.symm, ?_⟩, fun _ => ?_⟩
        · have har0' : P.arity ⟨0, hg0⟩ = 1 := harG0
          have h0lt0 : 0 < P.arity ⟨0, hg0⟩ := by rw [har0']; omega
          simp only [PredicativeCallArgs, h0lt0, ↓reduceDIte]
          have hsf0' : isSafe ⟨0, hg0⟩ ⟨0, h0lt0⟩ = false := hsfG0
          simp only [hsf0', Bool.false_eq_true, ↓reduceIte, and_true]
          exact hnormCall
        · have hne0 : 0 ≠ f.1 := by dsimp [f]; omega
          have hneE : ee.1 ≠ f.1 := by dsimp [ee, f]; omega
          rw [recCallCount_call_ne f.1 0 _ hne0 fun a ha => by
            simp only [List.mem_singleton] at ha; subst ha
            exact recCallCount_call_ne f.1 ee.1 _ hneE fun b hb =>
              recCallCount_normOnlyVarTermsAux f.1 0 Γ b hb]
          exact Nat.zero_le _
  | Γ, r, .cases s bN b0 b1, off, hoff, heMax, hs => by
      dsimp only [TieredWordProg.maxTier] at heMax
      have hsMax : s.maxTier ≤ 1 := le_trans (Nat.le_max_left _ _) heMax
      have hbNMax : bN.maxTier ≤ 1 :=
        le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _) heMax)
      have hb0Max : b0.maxTier ≤ 1 :=
        le_trans (Nat.le_max_left _ _)
          (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) heMax))
      have hb1Max : b1.maxTier ≤ 1 :=
        le_trans (Nat.le_max_right _ _)
          (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) heMax))
      dsimp only [compileTieredDefs] at hs ⊢
      let ds := (compileTieredDefs s off).1
      let es := (compileTieredDefs s off).2
      let offN := off + ds.length
      let dN := (compileTieredDefs bN offN).1
      let eN := (compileTieredDefs bN offN).2
      let off0 := offN + dN.length
      let d0 := (compileTieredDefs b0 off0).1
      let e0 := (compileTieredDefs b0 off0).2
      let off1 := off0 + d0.length
      let d1 := (compileTieredDefs b1 off1).1
      let e1 := (compileTieredDefs b1 off1).2
      let offAux := off1 + d1.length
      have hs1 : SliceAt fullDefs off (ds ++ dN ++ d0 ++ d1) := sliceAt_head hs
      have hsD1 : SliceAt fullDefs off1 d1 := by
        simpa [off1, off0, offN, Nat.add_assoc] using sliceAt_tail hs1
      have hs123 : SliceAt fullDefs off (ds ++ dN ++ d0) := sliceAt_head hs1
      have hsD0 : SliceAt fullDefs off0 d0 := by
        simpa [off0, offN, Nat.add_assoc] using sliceAt_tail hs123
      have hs12 : SliceAt fullDefs off (ds ++ dN) := sliceAt_head hs123
      have hsDN : SliceAt fullDefs offN dN := by
        simpa [offN, Nat.add_assoc] using sliceAt_tail hs12
      have hsDD : SliceAt fullDefs off ds := sliceAt_head hs12
      have hsS := hsDD
      have hsPair := sliceAt_pair (sliceAt_tail hs)
      rcases hsPair.1 with ⟨hltAux, heqAux⟩
      rcases hsPair.2 with ⟨hltWrap, heqWrap⟩
      have ihS := compileTieredDefs_slicePred fullDefs P hNum hAr hRules isSafe hSafe isLinear hLin
        normIdxs hNorm hBase s off hoff hsMax hsS
      have ihN := compileTieredDefs_slicePred fullDefs P hNum hAr hRules isSafe hSafe isLinear hLin
        normIdxs hNorm hBase bN offN (by omega) hbNMax hsDN
      have ih0 := compileTieredDefs_slicePred fullDefs P hNum hAr hRules isSafe hSafe isLinear hLin
        normIdxs hNorm hBase b0 off0 (by omega) hb0Max hsD0
      have ih1 := compileTieredDefs_slicePred fullDefs P hNum hAr hRules isSafe hSafe isLinear hLin
        normIdxs hNorm hBase b1 off1 (by omega) hb1Max hsD1
      have hoff0 : off + (ds ++ dN).length = off0 := by simp [off0, offN, List.length_append, Nat.add_assoc]
      have hoff1 : off + (ds ++ dN ++ d0).length = off1 := by
        simp [off1, off0, offN, List.length_append, Nat.add_assoc]
      have ihPre : SlicePred fullDefs P (fun g => g.1) isSafe isLinear normIdxs off
          (ds ++ dN ++ d0 ++ d1) :=
        slicePred_append (slicePred_append (slicePred_append ihS ihN) (hoff0 ▸ ih0)) (hoff1 ▸ ih1)
      refine slicePred_append ihPre ?_
      intro k hk hlt rule hr
      have hk2 : k = 0 ∨ k = 1 := by simp at hk; omega
      have hspS := (compileTieredDefs_entry_spec s off).2.2 fullDefs hsS
      have hspN := (compileTieredDefs_entry_spec bN offN).2.2 fullDefs hsDN
      have hsp0 := (compileTieredDefs_entry_spec b0 off0).2.2 fullDefs hsD0
      have hsp1 := (compileTieredDefs_entry_spec b1 off1).2.2 fullDefs hsD1
      rcases hspS with ⟨hltS, harS, hsfS, _, _, _⟩
      rcases hspN with ⟨hltN, harN, hsfN, _, _, _⟩
      rcases hsp0 with ⟨hlt0, har0, hsf0, _, _, _⟩
      rcases hsp1 with ⟨hlt1, har1, hsf1, _, _, _⟩
      have hAuxIdx : off + (ds ++ dN ++ d0 ++ d1).length = offAux := by
        simp [offAux, off1, off0, offN, List.length_append, Nat.add_assoc]
      rcases hk2 with rfl | rfl
      · simp only [Nat.add_zero] at hlt hr ⊢
        have hltA : offAux < fullDefs.length := by rw [← hAuxIdx]; exact hltAux
        have heqA := getElem_congr_idx fullDefs hltAux hltA hAuxIdx heqAux
        have hfeq : (⟨off + (ds ++ dN ++ d0 ++ d1).length, hlt⟩ : Fin P.numFuncs) =
            ⟨offAux, hNum ▸ hltA⟩ := Fin.ext hAuxIdx
        rw [hfeq] at hr ⊢
        rw [hAuxIdx]
        rw [hRules] at hr
        simp only [heqA, List.mem_cons, List.not_mem_nil, or_false] at hr
        let fA : Fin P.numFuncs := ⟨offAux, hNum ▸ hltA⟩
        have harFA : P.arity fA = 1 + Γ.length := by rw [hAr]; simp [fA, heqA]
        have hsfFA : ∀ m hm, isSafe fA ⟨m, harFA ▸ hm⟩ =
            ctxIsSafe ((if r == 0 then 0 else 1) :: Γ) m := fun m _ => by
          rw [hSafe]; simp [fA, heqA]
        have hCheckBranch : ∀ (p0 : FOPPat) (hp0 : ∀ y, p0.hasVar y = true → y = 0)
            (eX : Nat) (heXLt : eX < fullDefs.length) (hXRank : eX < offAux)
            (harX : (fullDefs[eX]'heXLt).arity = Γ.length)
            (hsfX : (fullDefs[eX]'heXLt).isSafe = ctxIsSafe Γ),
            PredicativeTerm P fA (fun g => g.1) isSafe isLinear (normIdxs fA)
              (p0 :: shiftVarPats 1 Γ.length) (.call eX (shiftVarTerms 1 Γ.length)) ∧
            (isLinear fA = true →
              recCallCount fA.1 (.call eX (shiftVarTerms 1 Γ.length)) ≤ 1) := by
          intro p0 hp0 eX heXLt hXRank harX hsfX
          have hgXLt : eX < P.numFuncs := hNum ▸ heXLt
          let gX : Fin P.numFuncs := ⟨eX, hgXLt⟩
          have harGX : P.arity gX = Γ.length := by rw [hAr]; exact harX
          have hsfGX : ∀ m hm, isSafe gX ⟨m, harGX ▸ hm⟩ = ctxIsSafe Γ m := fun m _ => by
            rw [hSafe]; exact congrArg (· m) hsfX
          have hvars := consShiftVarPats_allVars P fA isSafe p0 hp0
            (if r == 0 then 0 else 1) Γ harFA hsfFA
          refine ⟨Or.inl ⟨hgXLt, by dsimp [fA]; omega,
            by dsimp [gX] at harGX; simp [harGX], ?_⟩, fun _ => ?_⟩
          · exact predicativeCallArgs_shiftVars P fA (fun g => g.1) isSafe isLinear (normIdxs fA)
              (p0 :: shiftVarPats 1 Γ.length) gX 0 1 Γ (by simpa using harGX)
              (fun m hm => by simpa using hsfGX m hm) hvars
          · rw [recCallCount_call_ne fA.1 eX _ (by dsimp [fA]; omega)
              (fun a ha => recCallCount_shiftVarTerms fA.1 1 Γ.length a ha)]
            exact Nat.zero_le _
        rcases hr with rfl | rfl | rfl
        · dsimp only
          exact hCheckBranch .pnil (fun y hy => by simp [FOPPat.hasVar] at hy)
            eN hltN (by
              have := (compileTieredDefs_entry_spec bN offN).1
              dsimp only [eN, offAux, off1, off0, dN]; omega)
            harN hsfN
        · dsimp only
          exact hCheckBranch (.pcons0 (.pvar 0))
            (fun y hy => by simp [FOPPat.hasVar] at hy; omega)
            e0 hlt0 (by
              have := (compileTieredDefs_entry_spec b0 off0).1
              dsimp only [e0, offAux, off1, d0]; omega)
            har0 hsf0
        · dsimp only
          exact hCheckBranch (.pcons1 (.pvar 0))
            (fun y hy => by simp [FOPPat.hasVar] at hy; omega)
            e1 hlt1 (by
              have := (compileTieredDefs_entry_spec b1 off1).1
              dsimp only [e1, offAux, d1]; omega)
            har1 hsf1
      · have hWrapIdx : off + (ds ++ dN ++ d0 ++ d1).length + 1 = offAux + 1 := by omega
        have hltW' : offAux + 1 < fullDefs.length := by rw [← hAuxIdx]; exact hltWrap
        have heqW' := getElem_congr_idx fullDefs hltWrap hltW' (congrArg (· + 1) hAuxIdx) heqWrap
        have hltA : offAux < fullDefs.length := by rw [← hAuxIdx]; exact hltAux
        have heqA := getElem_congr_idx fullDefs hltAux hltA hAuxIdx heqAux
        have hfeq : (⟨off + (ds ++ dN ++ d0 ++ d1).length + 1, hlt⟩ : Fin P.numFuncs) =
            ⟨offAux + 1, hNum ▸ hltW'⟩ := Fin.ext hWrapIdx
        rw [hfeq] at hr ⊢
        rw [hRules] at hr
        simp only [heqW', List.mem_singleton] at hr
        subst hr
        dsimp only
        let fW : Fin P.numFuncs := ⟨offAux + 1, hNum ▸ hltW'⟩
        have hgA : offAux < P.numFuncs := hNum ▸ hltA
        let gA : Fin P.numFuncs := ⟨offAux, hgA⟩
        let gS : Fin P.numFuncs := ⟨es, hNum ▸ hltS⟩
        have harFW : P.arity fW = Γ.length := by rw [hAr]; simp [fW, heqW']
        have hsfFW : ∀ m hm, isSafe fW ⟨m, harFW ▸ hm⟩ = ctxIsSafe Γ m := fun m _ => by
          rw [hSafe]; simp [fW, heqW']
        have harGA : P.arity gA = 1 + Γ.length := by rw [hAr]; simp [gA, heqA]
        have hsfGA : ∀ m hm, isSafe gA ⟨m, harGA ▸ hm⟩ =
            ctxIsSafe ((if r == 0 then 0 else 1) :: Γ) m := fun m _ => by
          rw [hSafe]; simp [gA, heqA]
        have harGS : P.arity gS = Γ.length := by rw [hAr]; exact harS
        have hsfGS : ∀ m hm, isSafe gS ⟨m, harGS ▸ hm⟩ = ctxIsSafe Γ m := fun m _ => by
          rw [hSafe]; exact congrArg (· m) hsfS
        have hrankA : gA.1 < fW.1 := by dsimp [gA, fW]; omega
        have hrankS : gS.1 < fW.1 := by
          have := (compileTieredDefs_entry_spec s off).1
          dsimp only [gS, es, fW, offAux, off1, off0, offN, d1, d0, dN, ds]; omega
        have hvarsW := stdVarPats_allVars P fW isSafe Γ harFW hsfFW
        have harGA' : P.arity ⟨offAux, hgA⟩ = 1 + Γ.length := harGA
        refine ⟨Or.inl ⟨hgA, hrankA,
          by rw [harGA']; split_ifs <;> simp [stdVarTerms, normOnlyVarTerms, Nat.add_comm], ?_⟩,
          fun _ => ?_⟩
        · dsimp only [PredicativeCallArgs]
          refine ⟨?_, ?_⟩
          · by_cases hr0 : r = 0
            · have hbeq : (r == 0) = true := beq_iff_eq.mpr hr0
              simp only [hbeq, ↓reduceIte]
              split_ifs with h0lt hsf0
              · simpa [hbeq, fW, gS, es, stdVarTerms] using
                  predicativeTerm_call_of_args P fW (fun g => g.1) isSafe isLinear (normIdxs fW)
                    (stdVarPats Γ.length) gS hrankS r 0 Γ harGS hsfGS hvarsW
              · exfalso
                have hsf0_eq : isSafe ⟨offAux, hgA⟩ ⟨0, h0lt⟩ = true := by
                  simpa [gA, hbeq, ctxIsSafe] using hsfGA 0 (by omega)
                exact hsf0 hsf0_eq
            · have hbeq : (r == 0) = false := beq_false_of_ne hr0
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
              split_ifs with h0lt hsf0
              · exfalso
                have hsf0_eq : isSafe ⟨offAux, hgA⟩ ⟨0, h0lt⟩ = false := by
                  simpa [gA, hbeq, ctxIsSafe] using hsfGA 0 (by omega)
                rw [hsf0_eq] at hsf0
                cases hsf0
              · exact normOnlyTerm_call_normOnly P (fun g => g.1)
                  (varIsSafeInLHS (stdVarPats Γ.length)
                    (fun m => if hm : m < P.arity fW then isSafe fW ⟨m, hm⟩ else true))
                  (varBoundInLHS (stdVarPats Γ.length)) fW.1 gS hrankS 0 Γ harGS
                  (fun m hm hnz => ⟨(hvarsW m hm).1, (hvarsW m hm).2 hnz⟩)
          · have hsfTail : ∀ (m : Nat) (hm : m < Γ.length),
                isSafe gA ⟨1 + m, by rw [harGA]; omega⟩ = ctxIsSafe Γ m := fun m hm => by
              have h := hsfGA (m + 1) (by omega)
              simp only [ctxIsSafe, show m + 1 < ((if r == 0 then 0 else 1) :: Γ).length by
                simp; omega, List.getElem_cons_succ] at h
              simpa [ctxIsSafe, hm, Nat.add_comm] using h
            by_cases hr0 : r = 0
            · have hbeq : (r == 0) = true := beq_iff_eq.mpr hr0
              simp only [hbeq, ↓reduceIte]
              exact predicativeCallArgs_shiftVars P fW (fun g => g.1) isSafe isLinear (normIdxs fW)
                (stdVarPats Γ.length) gA 1 0 Γ harGA hsfTail hvarsW
            · have hbeq : (r == 0) = false := beq_false_of_ne hr0
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
              exact predicativeCallArgs_normOnly P fW (fun g => g.1) isSafe isLinear (normIdxs fW)
                (stdVarPats Γ.length) gA 1 0 Γ harGA hsfTail
                (fun m hm hnz => ⟨(hvarsW m hm).1, (hvarsW m hm).2 hnz⟩)
        · rw [recCallCount_call_ne fW.1 gA.1 _ (by omega) fun a ha => ?_]
          · exact Nat.zero_le _
          · simp only [List.mem_cons] at ha
            rcases ha with rfl | haTail
            · refine recCallCount_call_ne fW.1 gS.1 _ (by omega) fun b hb => ?_
              split_ifs at hb
              · exact recCallCount_shiftVarTerms fW.1 0 Γ.length b hb
              · exact recCallCount_normOnlyVarTermsAux fW.1 0 Γ b hb
            · split_ifs at haTail
              · exact recCallCount_shiftVarTerms fW.1 0 Γ.length a haTail
              · exact recCallCount_normOnlyVarTermsAux fW.1 0 Γ a haTail
  | Γ, r, .comp (Δ := Δ) hProg argFns, off, hoff, heMax, hs => by
      rcases comp_maxTier_le_one heMax with ⟨hhMax, hargsMax⟩
      dsimp only [compileTieredDefs] at hs ⊢
      let stepFn : Fin Δ.length → Nat → List FOPDef × Nat :=
        fun i o => compileTieredDefs (argFns i) o
      let pack := packArgs Δ.length stepFn off Δ.length (Nat.le_refl _)
      let offH := off + pack.1.length
      let dh := (compileTieredDefs hProg offH).1
      let eh := (compileTieredDefs hProg offH).2
      have hsPre : SliceAt fullDefs off (pack.1 ++ dh) := sliceAt_head hs
      have hsPack : SliceAt fullDefs off pack.1 := sliceAt_head hsPre
      have hsH : SliceAt fullDefs offH dh := by
        simpa [offH] using sliceAt_tail hsPre
      rcases sliceAt_single (sliceAt_tail hs) with ⟨hltW, heqW⟩
      have hPackPred : ∀ (k : Nat) (hk : k ≤ Δ.length),
          SliceAt fullDefs off (packArgs Δ.length stepFn off k hk).1 →
          SlicePred fullDefs P (fun g => g.1) isSafe isLinear normIdxs off
            (packArgs Δ.length stepFn off k hk).1 := by
        intro k hk hsk
        induction k with
        | zero => intro k0 hlt0; simp [packArgs] at hlt0
        | succ k ihk =>
            dsimp only [packArgs] at hsk ⊢
            have hsHead := sliceAt_head hsk
            have hsTail := sliceAt_tail hsk
            have h1 := ihk (Nat.le_of_succ_le hk) hsHead
            have h2 := compileTieredDefs_slicePred fullDefs P hNum hAr hRules isSafe hSafe isLinear hLin
              normIdxs hNorm hBase (argFns ⟨k, hk⟩)
              (off + (packArgs Δ.length stepFn off k (Nat.le_of_succ_le hk)).1.length)
              (by omega) (hargsMax ⟨k, hk⟩) hsTail
            exact slicePred_append h1 h2
      have ihPack := hPackPred Δ.length (Nat.le_refl _) hsPack
      have ihH := compileTieredDefs_slicePred fullDefs P hNum hAr hRules isSafe hSafe isLinear hLin
        normIdxs hNorm hBase hProg offH (by omega) hhMax hsH
      refine slicePred_append (slicePred_append ihPack ihH) ?_
      intro k hk hlt rule hr
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp only [Nat.add_zero] at hlt hr ⊢
      have hOffW : off + (pack.1 ++ dh).length = offH + dh.length := by
        simp [offH, List.length_append, Nat.add_assoc]
      have hltW' : offH + dh.length < fullDefs.length := by rw [← hOffW]; exact hltW
      have heqW' := getElem_congr_idx fullDefs hltW hltW' hOffW heqW
      have hfeq : (⟨off + (pack.1 ++ dh).length, hlt⟩ : Fin P.numFuncs) =
          ⟨offH + dh.length, hNum ▸ hltW'⟩ := Fin.ext hOffW
      rw [hfeq] at hr ⊢
      rw [hOffW]
      rw [hRules] at hr
      simp only [heqW', List.mem_singleton] at hr
      subst hr
      dsimp only
      let fW : Fin P.numFuncs := ⟨offH + dh.length, hNum ▸ hltW'⟩
      have hspH := (compileTieredDefs_entry_spec hProg offH).2.2 fullDefs hsH
      rcases hspH with ⟨hltH, harH, hsfH, _, _, _⟩
      let gH : Fin P.numFuncs := ⟨eh, hNum ▸ hltH⟩
      have harFW : P.arity fW = Γ.length := by rw [hAr]; simp [fW, heqW']
      have hsfFW : ∀ m hm, isSafe fW ⟨m, harFW ▸ hm⟩ = ctxIsSafe Γ m := fun m _ => by
        rw [hSafe]; simp [fW, heqW']
      have harGH : P.arity gH = Δ.length := by rw [hAr]; exact harH
      have hsfGH : ∀ m hm, isSafe gH ⟨m, harGH ▸ hm⟩ = ctxIsSafe Δ m := fun m _ => by
        rw [hSafe]; exact congrArg (· m) hsfH
      have hrankH : gH.1 < fW.1 := by
        have := (compileTieredDefs_entry_spec hProg offH).1
        dsimp only [gH, eh, fW, dh]; omega
      have hvarsW := stdVarPats_allVars P fW isSafe Γ harFW hsfFW
      have hpa := packArgs_spec fullDefs Δ.length stepFn off Δ.length (Nat.le_refl _)
      have hpaUp := packArgs_upper Δ.length stepFn (fun j o => by
        have hsj := compileTieredDefs_entry_spec (argFns j) o
        have hlen := hsj.2.1
        dsimp only [stepFn]
        rw [hsj.1]; omega) off Δ.length (Nat.le_refl _)
      have hArgsInfo : ∀ (m : Nat) (hm : m < Δ.length),
          ∃ gM : Fin P.numFuncs, ∃ harGM : P.arity gM = Γ.length,
            gM.1 = pack.2.getD m 0 ∧ gM.1 < fW.1 ∧
            ∀ (j : Nat) (hj : j < Γ.length), isSafe gM ⟨j, harGM ▸ hj⟩ = ctxIsSafe Γ j := by
        intro m hm
        rcases hpa.2 hsPack m hm with ⟨offM, hsm, heqm⟩
        have hspM := (compileTieredDefs_entry_spec (argFns ⟨m, hm⟩) offM).2.2 fullDefs hsm
        rcases hspM with ⟨hltM, harM, hsfM, _, _, _⟩
        have hmlen : m < pack.2.length := by rw [hpa.1]; exact hm
        have hget : pack.2.getD m 0 = (stepFn ⟨m, hm⟩ offM).2 := by
          simpa [List.getD, hmlen] using heqm
        have hup : pack.2[m]'hmlen < off + pack.1.length := hpaUp m hm
        have heqm' : pack.2[m]'hmlen = (stepFn ⟨m, hm⟩ offM).2 := heqm
        let gM : Fin P.numFuncs := ⟨(stepFn ⟨m, hm⟩ offM).2, hNum ▸ hltM⟩
        have harGM : P.arity gM = Γ.length := by rw [hAr]; exact harM
        refine ⟨gM, harGM, hget.symm, by dsimp only [gM, fW, offH]; omega, fun j _ => ?_⟩
        rw [hSafe]; exact congrArg (· j) hsfM
      refine ⟨Or.inl ⟨gH.2, hrankH, by simpa [gH, eh, offH] using harGH.symm, ?_⟩, fun _ => ?_⟩
      · exact predicativeCallArgs_compCallArgs P fW isSafe isLinear (normIdxs fW)
          (stdVarPats Γ.length) gH Γ Δ pack.2 harGH hsfGH hArgsInfo
          (fun m hm => by simpa using hvarsW m hm) 0 Δ
          (fun j _hj => ⟨by omega, by simp⟩)
      · rw [recCallCount_call_ne fW.1 gH.1 _ (by omega) fun a ha => ?_]
        · exact Nat.zero_le _
        · have h0 := recCallCountList_compCallArgs fW.1 Γ Δ pack.2
            (fun m hm => by rcases hArgsInfo m hm with ⟨gM, _, heq, hlt, _⟩; omega)
            0 Δ (fun j _hj => by omega)
          exact recCallCountList_zero_mem fW.1 _ h0 a ha
  | t :: Γ, r, .lift _ e, off, hoff, heMax, hs => by
      dsimp only [TieredWordProg.maxTier] at heMax
      have heMax' : e.maxTier ≤ 1 := le_trans (Nat.le_max_right _ _) heMax
      dsimp only [compileTieredDefs] at hs ⊢
      rcases sliceAt_cons_last hs with ⟨hsE, _, heqW⟩
      have heSpec := compileTieredDefs_entry_spec e off
      rcases heSpec.2.2 fullDefs hsE with ⟨heLt, harE, hsfE, _, _, _⟩
      refine slicePred_append
        (compileTieredDefs_slicePred fullDefs P hNum hAr hRules isSafe hSafe isLinear hLin normIdxs
          hNorm hBase e off hoff heMax' hsE) ?_
      intro k hk hlt rule hr
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp only [Nat.add_zero] at hlt hr ⊢
      rw [hRules, heqW] at hr
      simp only [List.mem_singleton] at hr
      subst hr
      let f : Fin P.numFuncs := ⟨off + (compileTieredDefs e off).1.length, hlt⟩
      let ee : Fin P.numFuncs := ⟨(compileTieredDefs e off).2, hNum ▸ heLt⟩
      have hrank : ee.1 < f.1 := by dsimp only [ee, f]; omega
      have harF : P.arity f = 1 + Γ.length := by rw [hAr]; simp [f, heqW]
      have hsfF : ∀ m hm, isSafe f ⟨m, harF ▸ hm⟩ = ctxIsSafe (t :: Γ) m := fun m _ => by
        rw [hSafe]; simp [f, heqW]
      have harEE : P.arity ee = Γ.length := by rw [hAr]; exact harE
      have hsfEE : ∀ m hm, isSafe ee ⟨m, harEE ▸ hm⟩ = ctxIsSafe Γ m := fun m _ => by
        rw [hSafe]; exact congrArg (· m) hsfE
      have hvarsTail := stdVarPats_tailVars P f isSafe t Γ harF hsfF
      have hpt := predicativeTerm_call_of_args P f (fun g => g.1) isSafe isLinear (normIdxs f)
        (stdVarPats (1 + Γ.length)) ee hrank r 1 Γ harEE hsfEE hvarsTail
      refine ⟨hpt, fun _ => ?_⟩
      dsimp only
      change recCallCount f.1 (.call ee.1 _) ≤ 1
      rw [recCallCount_call_ne f.1 ee.1 _ (by omega) fun a ha => ?_]
      · exact Nat.zero_le _
      · split_ifs at ha
        · exact recCallCount_shiftVarTerms f.1 1 Γ.length a ha
        · exact recCallCount_normOnlyVarTermsAux f.1 1 Γ a ha
  | Γ, _, .wordRec j r0 hr drv base s0 s1, off, hoff, heMax, hs => by
      rcases wordRec_maxTier_le_one heMax with ⟨hj0, hr00, drvMax, baseMax, s0Max, s1Max⟩
      dsimp only [compileTieredDefs] at hs ⊢
      let dd := (compileTieredDefs drv off).1
      let ed := (compileTieredDefs drv off).2
      let offB := off + dd.length
      let db := (compileTieredDefs base offB).1
      let eb := (compileTieredDefs base offB).2
      let off0 := offB + db.length
      let d0 := (compileTieredDefs s0 off0).1
      let e0 := (compileTieredDefs s0 off0).2
      let off1 := off0 + d0.length
      let d1 := (compileTieredDefs s1 off1).1
      let e1 := (compileTieredDefs s1 off1).2
      let recIdx := off1 + d1.length
      have hs1 : SliceAt fullDefs off (dd ++ db ++ d0 ++ d1) := sliceAt_head hs
      have hsD1 : SliceAt fullDefs off1 d1 := by
        simpa [off1, off0, offB, Nat.add_assoc] using sliceAt_tail hs1
      have hs123 : SliceAt fullDefs off (dd ++ db ++ d0) := sliceAt_head hs1
      have hsD0 : SliceAt fullDefs off0 d0 := by
        simpa [off0, offB, Nat.add_assoc] using sliceAt_tail hs123
      have hs12 : SliceAt fullDefs off (dd ++ db) := sliceAt_head hs123
      have hsDB : SliceAt fullDefs offB db := by
        simpa [offB, Nat.add_assoc] using sliceAt_tail hs12
      have hsDD : SliceAt fullDefs off dd := sliceAt_head hs12
      have hsPair := sliceAt_pair (sliceAt_tail hs)
      rcases hsPair.1 with ⟨hltRec, heqRec⟩
      rcases hsPair.2 with ⟨hltWrap, heqWrap⟩
      have ihD := compileTieredDefs_slicePred fullDefs P hNum hAr hRules isSafe hSafe isLinear hLin
        normIdxs hNorm hBase drv off hoff drvMax hsDD
      have ihB := compileTieredDefs_slicePred fullDefs P hNum hAr hRules isSafe hSafe isLinear hLin
        normIdxs hNorm hBase base offB (by omega) baseMax hsDB
      have ih0 := compileTieredDefs_slicePred fullDefs P hNum hAr hRules isSafe hSafe isLinear hLin
        normIdxs hNorm hBase s0 off0 (by omega) s0Max hsD0
      have ih1 := compileTieredDefs_slicePred fullDefs P hNum hAr hRules isSafe hSafe isLinear hLin
        normIdxs hNorm hBase s1 off1 (by omega) s1Max hsD1
      have hoff0 : off + (dd ++ db).length = off0 := by
        simp [off0, offB, List.length_append, Nat.add_assoc]
      have hoff1 : off + (dd ++ db ++ d0).length = off1 := by
        simp [off1, off0, offB, List.length_append, Nat.add_assoc]
      have ihPre : SlicePred fullDefs P (fun g => g.1) isSafe isLinear normIdxs off
          (dd ++ db ++ d0 ++ d1) :=
        slicePred_append (slicePred_append (slicePred_append ihD ihB) (hoff0 ▸ ih0)) (hoff1 ▸ ih1)
      refine slicePred_append ihPre ?_
      intro k hk hlt rule hrRule
      have hk2 : k = 0 ∨ k = 1 := by simp at hk; omega
      have hspD := (compileTieredDefs_entry_spec drv off).2.2 fullDefs hsDD
      have hspB := (compileTieredDefs_entry_spec base offB).2.2 fullDefs hsDB
      have hsp0 := (compileTieredDefs_entry_spec s0 off0).2.2 fullDefs hsD0
      have hsp1 := (compileTieredDefs_entry_spec s1 off1).2.2 fullDefs hsD1
      rcases hspD with ⟨hltD, harD, hsfD, _, _, _⟩
      rcases hspB with ⟨hltB, harB, hsfB, _, _, _⟩
      rcases hsp0 with ⟨hlt0, har0, hsf0, _, _, _⟩
      rcases hsp1 with ⟨hlt1, har1, hsf1, _, _, _⟩
      have hRecIdx : off + (dd ++ db ++ d0 ++ d1).length = recIdx := by
        simp [recIdx, off1, off0, offB, List.length_append, Nat.add_assoc]
      rcases hk2 with rfl | rfl
      · simp only [Nat.add_zero] at hlt hrRule ⊢
        have hltR : recIdx < fullDefs.length := by rw [← hRecIdx]; exact hltRec
        have heqR := getElem_congr_idx fullDefs hltRec hltR hRecIdx heqRec
        have hfeq : (⟨off + (dd ++ db ++ d0 ++ d1).length, hlt⟩ : Fin P.numFuncs) =
            ⟨recIdx, hNum ▸ hltR⟩ := Fin.ext hRecIdx
        rw [hfeq] at hrRule ⊢
        rw [hRecIdx]
        rw [hRules] at hrRule
        simp only [heqR, List.mem_cons, List.not_mem_nil, or_false] at hrRule
        let fR : Fin P.numFuncs := ⟨recIdx, hNum ▸ hltR⟩
        have harFR : P.arity fR = 1 + Γ.length := by rw [hAr]; simp [fR, heqR]
        have hsfFR : ∀ m hm, isSafe fR ⟨m, harFR ▸ hm⟩ = ctxIsSafe (1 :: Γ) m := fun m _ => by
          rw [hSafe]; simp [fR, heqR]
        have hnIR : normIdxs fR = 0 :: normIdxsAux 1 Γ := by
          rw [hNorm]; simp [fR, heqR, normIdxsOfCtx, normIdxsAux]
        have hStepRule : ∀ (p0 : FOPPat) (hp0 : ∀ y, p0.hasVar y = true → y = 0)
            (hhas0 : p0.hasVar 0 = true) (hsub0 : p0.strictVarSubPat 0 = true)
            (eX : Nat) (heXLt : eX < fullDefs.length) (hXRank : eX < recIdx)
            (harX : (fullDefs[eX]'heXLt).arity = (r0 :: (j + 1) :: Γ).length)
            (hsfX : (fullDefs[eX]'heXLt).isSafe = ctxIsSafe (r0 :: (j + 1) :: Γ)),
            PredicativeTerm P fR (fun g => g.1) isSafe isLinear (normIdxs fR)
              (p0 :: shiftVarPats 1 Γ.length)
              (.call eX (.call recIdx (.var 0 :: shiftVarTerms 1 Γ.length) :: .var 0 ::
                shiftVarTerms 1 Γ.length)) ∧
            (isLinear fR = true →
              recCallCount fR.1 (.call eX (.call recIdx (.var 0 :: shiftVarTerms 1 Γ.length) ::
                .var 0 :: shiftVarTerms 1 Γ.length)) ≤ 1) := by
          intro p0 hp0 hhas0 hsub0 eX heXLt hXRank harX hsfX
          have hgXLt : eX < P.numFuncs := hNum ▸ heXLt
          let gX : Fin P.numFuncs := ⟨eX, hgXLt⟩
          have harGX : P.arity gX = 2 + Γ.length := by
            rw [hAr]; simp only [gX]; rw [harX]; simp only [List.length_cons]; omega
          have hsfGX0 : isSafe gX ⟨0, by rw [harGX]; omega⟩ = true := by
            rw [hSafe]; simp only [gX]; rw [hsfX]; simp [ctxIsSafe, hr00]
          have hsfGX1 : isSafe gX ⟨1, by rw [harGX]; omega⟩ = false := by
            rw [hSafe]; simp only [gX]; rw [hsfX]; simp [ctxIsSafe]
          have hvars := consShiftVarPats_allVars P fR isSafe p0 hp0 1 Γ harFR hsfFR
          have h0bound : varBoundInLHS (p0 :: shiftVarPats 1 Γ.length) 0 = true := by
            rw [varBoundInLHS_cons_shiftVarPats]; exact Or.inl hhas0
          have h0safe : varIsSafeInLHS (p0 :: shiftVarPats 1 Γ.length)
              (fun m => if hm : m < P.arity fR then isSafe fR ⟨m, hm⟩ else true) 0 = false := by
            dsimp only [varIsSafeInLHS, varIsSafeAux]
            have h0lt : 0 < P.arity fR := by rw [harFR]; omega
            simp only [hhas0, ↓reduceIte, h0lt, ↓reduceDIte]
            exact hsfFR 0 (by omega)
          have hRecCallSelf : PredicativeTerm P fR (fun g => g.1) isSafe isLinear (normIdxs fR)
              (p0 :: shiftVarPats 1 Γ.length) (.call recIdx (.var 0 :: shiftVarTerms 1 Γ.length)) := by
            refine Or.inr ⟨rfl, by simp [harFR, Nat.add_comm], ?_, ?_, ?_⟩
            · refine ⟨⟨0, by rw [hnIR]; simp⟩, fun t ht => (Nat.not_lt_zero _ ht).elim,
                Or.inr ⟨0, by simp [hnIR, hsub0]⟩⟩
            · intro i hiFalse
              have hilt : i.1 < 1 + Γ.length := harFR ▸ i.2
              have hin : i.1 ∈ normIdxs fR := by
                rw [hnIR]
                cases hi1 : i.1 with
                | zero => exact List.mem_cons_self ..
                | succ c =>
                    refine List.mem_cons_of_mem _ ((mem_normIdxsAux 1 Γ (c + 1)).mpr ⟨c, by omega,
                      by omega, fun hcz => ?_⟩)
                    have hsfC := hsfFR (c + 1) (by omega)
                    have hc' : c < Γ.length := by omega
                    have hieq : (⟨c + 1, harFR ▸ (by omega)⟩ : Fin (P.arity fR)) = i :=
                      Fin.ext hi1.symm
                    have hfalse : isSafe fR ⟨c + 1, harFR ▸ (by omega)⟩ = false := by
                      rw [hieq]; exact hiFalse
                    rw [hfalse] at hsfC
                    simp [ctxIsSafe, hc', hcz] at hsfC
              refine ⟨hin, ?_⟩
              cases hi1 : i.1 with
              | zero => exact Or.inr ⟨0, rfl, h0bound, h0safe⟩
              | succ c =>
                  have hc : c < Γ.length := by omega
                  have hclen : c < (shiftVarTerms 1 Γ.length).length := by simp; exact hc
                  have hnz : Γ[c]'hc ≠ 0 := by
                    intro hcz
                    have hsfC := hsfFR (c + 1) (by omega)
                    have hieq : (⟨c + 1, harFR ▸ (by omega)⟩ : Fin (P.arity fR)) = i :=
                      Fin.ext hi1.symm
                    have hfalse : isSafe fR ⟨c + 1, harFR ▸ (by omega)⟩ = false := by
                      rw [hieq]; exact hiFalse
                    rw [hfalse] at hsfC
                    simp [ctxIsSafe, hc, hcz] at hsfC
                  let tsRec := FOPTerm.var 0 :: shiftVarTerms 1 Γ.length
                  have hterm : tsRec[c + 1]? = some (.var (1 + c)) := by
                    simp only [tsRec, List.getElem?_cons_succ, shiftVarTerms]
                    rw [List.getElem?_eq_getElem (by simp; exact hc), List.getElem_map,
                      List.getElem_range', Nat.one_mul]
                  exact Or.inr ⟨1 + c, hterm, (hvars c hc).1, (hvars c hc).2 hnz⟩
            · simp only [hLin fR, ↓reduceIte, PredicativeTermList]
              refine ⟨by simpa [PredicativeTerm] using h0bound, ?_⟩
              exact predicativeTermList_shiftVars_cons0 P fR isSafe isLinear (normIdxs fR)
                (p0 :: shiftVarPats 1 Γ.length) 1 1 Γ.length
                (fun c hc => by simpa [Nat.add_comm] using (hvars c hc).1)
          have harGX' : P.arity ⟨eX, hgXLt⟩ = 2 + Γ.length := harGX
          have h0lt : 0 < P.arity ⟨eX, hgXLt⟩ := by rw [harGX']; omega
          have h1lt : 1 < P.arity ⟨eX, hgXLt⟩ := by rw [harGX']; omega
          refine ⟨Or.inl ⟨hgXLt, by dsimp [fR]; omega,
            by rw [harGX']; simp [shiftVarTerms]; omega, ?_⟩, fun _ => ?_⟩
          · dsimp only [PredicativeCallArgs]
            have hsf0' : isSafe ⟨eX, hgXLt⟩ ⟨0, h0lt⟩ = true := hsfGX0
            have hsf1' : isSafe ⟨eX, hgXLt⟩ ⟨1, h1lt⟩ = false := hsfGX1
            refine ⟨?_, ?_, ?_⟩
            · simp only [h0lt, ↓reduceDIte, hsf0', ↓reduceIte]
              exact hRecCallSelf
            · simp only [h1lt, ↓reduceDIte, hsf1', Bool.false_eq_true, ↓reduceIte, NormOnlyTerm]
              exact ⟨h0bound, h0safe⟩
            · exact predicativeCallArgs_shiftVars P fR (fun g => g.1) isSafe isLinear (normIdxs fR)
                (p0 :: shiftVarPats 1 Γ.length) gX 2 1 Γ (by rw [harGX])
                (fun m hm => by
                  rw [hSafe]; simp only [gX]; rw [hsfX]
                  rw [show 2 + m = m + 2 from Nat.add_comm 2 m]
                  simp [ctxIsSafe, hm])
                hvars
          · have hzero := recCallCountList_zero_of_forall fR.1 (shiftVarTerms 1 Γ.length)
              (fun a ha => recCallCount_shiftVarTerms fR.1 1 Γ.length a ha)
            have hneX : eX ≠ fR.1 := by dsimp [fR]; omega
            have hbeqX : (eX == fR.1) = false := beq_false_of_ne hneX
            simp [recCallCount, hbeqX, recCallCountList, hzero, fR]
        rcases hrRule with rfl | rfl | rfl
        · let gB : Fin P.numFuncs := ⟨eb, hNum ▸ hltB⟩
          have harGB : P.arity gB = Γ.length := by rw [hAr]; exact harB
          have hsfGB : ∀ m hm, isSafe gB ⟨m, harGB ▸ hm⟩ = ctxIsSafe Γ m := fun m _ => by
            rw [hSafe]; exact congrArg (· m) hsfB
          have hrankB : gB.1 < fR.1 := by
            have := (compileTieredDefs_entry_spec base offB).1
            dsimp only [gB, eb, fR, recIdx, off1, off0, db, d0, d1]; omega
          have hvars := consShiftVarPats_allVars P fR isSafe .pnil
            (fun y hy => by simp [FOPPat.hasVar] at hy) 1 Γ harFR hsfFR
          refine ⟨Or.inl ⟨gB.2, hrankB, by simpa [gB, eb] using harGB.symm, ?_⟩, fun _ => ?_⟩
          · exact predicativeCallArgs_shiftVars P fR (fun g => g.1) isSafe isLinear (normIdxs fR)
              (.pnil :: shiftVarPats 1 Γ.length) gB 0 1 Γ (by simpa using harGB)
              (fun m hm => by simpa using hsfGB m hm) hvars
          · rw [recCallCount_call_ne fR.1 gB.1 _ (by omega)
              (fun a ha => recCallCount_shiftVarTerms fR.1 1 Γ.length a ha)]
            exact Nat.zero_le _
        · dsimp only
          exact hStepRule (.pcons0 (.pvar 0))
            (fun y hy => by simp [FOPPat.hasVar] at hy; omega) rfl rfl
            e0 hlt0 (by
              have := (compileTieredDefs_entry_spec s0 off0).1
              dsimp only [e0, recIdx, off1, d0]; omega)
            har0 hsf0
        · dsimp only
          exact hStepRule (.pcons1 (.pvar 0))
            (fun y hy => by simp [FOPPat.hasVar] at hy; omega) rfl rfl
            e1 hlt1 (by
              have := (compileTieredDefs_entry_spec s1 off1).1
              dsimp only [e1, recIdx, d1]; omega)
            har1 hsf1
      · have hWrapIdx : off + (dd ++ db ++ d0 ++ d1).length + 1 = recIdx + 1 := by omega
        have hltW' : recIdx + 1 < fullDefs.length := by rw [← hRecIdx]; exact hltWrap
        have heqW' := getElem_congr_idx fullDefs hltWrap hltW' (congrArg (· + 1) hRecIdx) heqWrap
        have hltR : recIdx < fullDefs.length := by rw [← hRecIdx]; exact hltRec
        have heqR := getElem_congr_idx fullDefs hltRec hltR hRecIdx heqRec
        have hfeq : (⟨off + (dd ++ db ++ d0 ++ d1).length + 1, hlt⟩ : Fin P.numFuncs) =
            ⟨recIdx + 1, hNum ▸ hltW'⟩ := Fin.ext hWrapIdx
        rw [hfeq] at hrRule ⊢
        rw [hRules] at hrRule
        simp only [heqW', List.mem_singleton] at hrRule
        subst hrRule
        dsimp only
        let fW : Fin P.numFuncs := ⟨recIdx + 1, hNum ▸ hltW'⟩
        have hgRLt : recIdx < P.numFuncs := hNum ▸ hltR
        let gR : Fin P.numFuncs := ⟨recIdx, hgRLt⟩
        let gD : Fin P.numFuncs := ⟨ed, hNum ▸ hltD⟩
        have harFW : P.arity fW = Γ.length := by rw [hAr]; simp [fW, heqW']
        have hsfFW : ∀ m hm, isSafe fW ⟨m, harFW ▸ hm⟩ = ctxIsSafe Γ m := fun m _ => by
          rw [hSafe]; simp [fW, heqW']
        have harGR : P.arity gR = 1 + Γ.length := by rw [hAr]; simp [gR, heqR]
        have hsfGR : ∀ m hm, isSafe gR ⟨m, harGR ▸ hm⟩ = ctxIsSafe (1 :: Γ) m := fun m _ => by
          rw [hSafe]; simp [gR, heqR]
        have harGD : P.arity gD = Γ.length := by rw [hAr]; exact harD
        have hrankR : gR.1 < fW.1 := by dsimp [gR, fW]; omega
        have hrankD : gD.1 < fW.1 := by
          have := (compileTieredDefs_entry_spec drv off).1
          dsimp only [gD, ed, fW, recIdx, off1, off0, offB, dd, db, d0, d1]; omega
        have hvarsW := stdVarPats_allVars P fW isSafe Γ harFW hsfFW
        have harGR' : P.arity ⟨recIdx, hgRLt⟩ = 1 + Γ.length := harGR
        have h0lt : 0 < P.arity ⟨recIdx, hgRLt⟩ := by rw [harGR']; omega
        refine ⟨Or.inl ⟨hgRLt, hrankR,
          by dsimp only [gR, recIdx, off1, off0, offB] at harGR' ⊢; rw [harGR']; simp [stdVarTerms]; omega,
          ?_⟩, fun _ => ?_⟩
        · dsimp only [PredicativeCallArgs]
          have hsfGR0 : isSafe ⟨recIdx, hgRLt⟩ ⟨0, h0lt⟩ = false := by
            rw [hsfGR 0 (by omega)]; simp [ctxIsSafe]
          have hsfGRTail : ∀ (m : Nat) (hm : m < Γ.length),
              isSafe gR ⟨1 + m, by rw [harGR]; omega⟩ = ctxIsSafe Γ m := fun m hm => by
            have h := hsfGR (m + 1) (by omega)
            simp only [ctxIsSafe, show m + 1 < (1 :: Γ).length by simp; omega,
              List.getElem_cons_succ] at h
            simpa [ctxIsSafe, hm, Nat.add_comm] using h
          refine ⟨?_, ?_⟩
          · have h0ltR : 0 < P.arity gR := h0lt
            have hsfGR0R : isSafe gR ⟨0, h0ltR⟩ = false := by
              have h := hsfGR 0 (by omega)
              simp only [ctxIsSafe, List.getElem_cons_zero] at h
              exact h
            dsimp only [gR, recIdx, off1, off0, offB, dd, db, d0, d1] at h0ltR hsfGR0R ⊢
            simp only [h0ltR, ↓reduceDIte, hsfGR0R, Bool.false_eq_true, ↓reduceIte]
            exact normOnlyTerm_call_normOnly P (fun g => g.1)
              (varIsSafeInLHS (stdVarPats Γ.length)
                (fun m => if hm : m < P.arity fW then isSafe fW ⟨m, hm⟩ else true))
              (varBoundInLHS (stdVarPats Γ.length)) fW.1 gD hrankD 0 Γ harGD
              (fun m hm hnz => ⟨(hvarsW m hm).1, (hvarsW m hm).2 hnz⟩)
          · exact predicativeCallArgs_shiftVars P fW (fun g => g.1) isSafe isLinear (normIdxs fW)
              (stdVarPats Γ.length) gR 1 0 Γ harGR hsfGRTail
              (fun m hm => by simpa using hvarsW m hm)
        · rw [recCallCount_call_ne fW.1 gR.1 _ (by omega) fun a ha => ?_]
          · exact Nat.zero_le _
          · simp only [List.mem_cons] at ha
            rcases ha with rfl | haTail
            · refine recCallCount_call_ne fW.1 gD.1 _ (by omega) fun b hb =>
                recCallCount_normOnlyVarTermsAux fW.1 0 Γ b hb
            · exact recCallCount_shiftVarTerms fW.1 0 Γ.length a haTail

/-- Construct the certified `PredicativePathOrder` for `compileTieredProgram p` whenever
`p.maxTier ≤ 1`. -/
def compileTieredPredicativePathOrder (p : TieredWordProg [1] 0) (hp : p.maxTier ≤ 1) :
    PredicativePathOrder (compileTieredProgram p) :=
  let dMain := (compileTieredDefs p 2).1
  let fullDefs := baseFOPDefs ++ dMain
  let P := compileTieredProgram p
  have hNum : P.numFuncs = fullDefs.length := rfl
  have hAr : ∀ f : Fin P.numFuncs, P.arity f = (fullDefs[f.1]'(hNum ▸ f.2)).arity := fun _ => rfl
  have hRules : ∀ f : Fin P.numFuncs, P.rules f = (fullDefs[f.1]'(hNum ▸ f.2)).rules := fun _ => rfl
  have hBase : SliceAt fullDefs 0 baseFOPDefs := sliceAt_append_left baseFOPDefs dMain
  have hMain : SliceAt fullDefs 2 dMain := sliceAt_append_right baseFOPDefs dMain
  have hWF : SliceWF fullDefs 0 fullDefs := by
    rw [show fullDefs = baseFOPDefs ++ dMain from rfl]
    exact sliceWF_append (baseFOPDefs_sliceWF fullDefs hBase)
      (compileTieredDefs_sliceWF fullDefs hBase p 2 hMain)
  let rank : Fin P.numFuncs → Nat := fun g => g.1
  let isSafe : ∀ f : Fin P.numFuncs, Fin (P.arity f) → Bool := fun f i =>
    (fullDefs[f.1]'(hNum ▸ f.2)).isSafe i.1
  let isLinear : Fin P.numFuncs → Bool := fun _ => true
  let normIdxs : Fin P.numFuncs → List Nat := fun f => (fullDefs[f.1]'(hNum ▸ f.2)).normIdxs
  have hPred : SlicePred fullDefs P rank isSafe isLinear normIdxs 0 fullDefs := by
    rw [show fullDefs = baseFOPDefs ++ dMain from rfl]
    exact slicePred_append
      (baseFOPDefs_slicePred fullDefs P hNum hRules isSafe isLinear normIdxs hBase)
      (compileTieredDefs_slicePred fullDefs P hNum hAr hRules isSafe (fun _ _ => rfl)
        isLinear (fun _ => rfl) normIdxs (fun _ => rfl) hBase p 2 (Nat.le_refl _) hp hMain)
  { rank := rank
    isSafe := isSafe
    isLinear := isLinear
    normIdxs := normIdxs
    normIdxs_wf := fun f i => (hWF f.1 f.2).2.1 i
    normIdxs_nodup := fun f => (hWF f.1 f.2).1
    rule_predicative := fun f rule hr => by
      have hlt : 0 + f.1 < P.numFuncs := by rw [Nat.zero_add]; exact f.2
      have hf : (⟨0 + f.1, hlt⟩ : Fin P.numFuncs) = f := Fin.ext (Nat.zero_add f.1)
      have hp' := hPred f.1 f.2 hlt
      rw [hf] at hp'
      exact hp' rule hr }

end PredicativeCertificate

/-! ## Section 2: Big-Step Operational Equivalence & Completeness (`supInterp_predicative_iff_fp`) -/

section OperationalCompleteness

private theorem matchPats_shiftVarPats :
    ∀ (off : Nat) (vs : List Word) (acc : List (Nat × Word)),
      ∃ acc', matchPats (shiftVarPats off vs.length) vs acc = some acc' ∧
        (∀ y, y < off → lookupEnv y acc' = lookupEnv y acc) ∧
        (∀ k (hk : k < vs.length), lookupEnv (off + k) acc' = vs[k]'hk)
  | _, [], acc => ⟨acc, rfl, fun _ _ => rfl, fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
  | off, v :: vs, acc => by
      dsimp only [List.length_cons, shiftVarPats, List.range'_succ, List.map_cons,
        matchPats, matchPat]
      rcases matchPats_shiftVarPats (off + 1) vs ((off, v) :: acc) with ⟨acc', hm, hlt, hget⟩
      refine ⟨acc', hm, fun y hy => ?_, fun k hk => ?_⟩
      · have h1 := hlt y (by omega)
        have hne : (y == off) = false := beq_false_of_ne (by omega)
        simpa [lookupEnv, hne] using h1
      · cases k with
        | zero =>
            have h1 := hlt off (by omega)
            simpa [lookupEnv] using h1
        | succ k =>
            have hk' : k < vs.length := by simp at hk; omega
            have h1 := hget k hk'
            have hadd : off + 1 + k = off + (k + 1) := by omega
            simpa [hadd] using h1

private theorem evalFOPList_shiftVarTerms (P : FOPProgram) (σ : Nat → Word) :
    ∀ (off : Nat) (vs : List Word),
      (∀ (k : Nat) (hk : k < vs.length), σ (off + k) = vs[k]'hk) →
      EvalFOPList P (shiftVarTerms off vs.length) σ vs
  | _, [], _ => .nil σ
  | off, head :: vs, hσ => by
      dsimp only [List.length_cons, shiftVarTerms, List.range'_succ, List.map_cons]
      refine .cons ?_ ?_
      · have h0 : σ (off + 0) = head := hσ 0 (by simp)
        rw [Nat.add_zero] at h0
        rw [← h0]
        exact EvalFOP.var off σ
      · apply evalFOPList_shiftVarTerms P σ (off + 1) vs
        intro k hk
        have h1 := hσ (k + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using h1

private def maskWords (off : Nat) : List Nat → (Nat → Word) → List Word
  | [], _ => []
  | t :: ts, σ => (if t == 0 then [] else σ off) :: maskWords (off + 1) ts σ

@[simp] private theorem maskWords_length (off : Nat) (σ : Nat → Word) :
    ∀ Γ : List Nat, (maskWords off Γ σ).length = Γ.length
  | [] => rfl
  | _ :: ts => congrArg Nat.succ (maskWords_length (off + 1) σ ts)

private theorem maskWords_getElem_nz (off : Nat) (σ : Nat → Word) :
    ∀ (Γ : List Nat) (k : Nat) (hk : k < Γ.length),
      Γ[k]'hk ≠ 0 →
      GetElem.getElem (maskWords off Γ σ) k (by rw [maskWords_length]; exact hk) = σ (off + k) := by
  intro Γ
  induction Γ generalizing off with
  | nil => intro k hk _; exact (Nat.not_lt_zero _ hk).elim
  | cons t ts ih =>
      intro k hk hnz
      cases k with
      | zero =>
          have hbeq : (t == 0) = false := beq_false_of_ne hnz
          simp [maskWords, hbeq]
      | succ k' =>
          have h1 := ih (off + 1) k' (by simp at hk; omega) hnz
          simpa [maskWords, Nat.add_assoc, Nat.add_comm 1 k'] using h1

private theorem evalFOPList_normOnlyVarTermsAux (P : FOPProgram) (σ : Nat → Word) :
    ∀ (off : Nat) (Γ : List Nat),
      EvalFOPList P (normOnlyVarTermsAux off Γ) σ (maskWords off Γ σ)
  | _, [] => .nil σ
  | off, t :: ts => by
      dsimp only [normOnlyVarTermsAux, maskWords]
      refine .cons ?_ (evalFOPList_normOnlyVarTermsAux P σ (off + 1) ts)
      split_ifs
      · exact .nil σ
      · exact .var off σ

private theorem evalFOP_tailIdx (fullDefs : List FOPDef) (P : FOPProgram)
    (hNum : P.numFuncs = fullDefs.length)
    (hRules : ∀ f : Fin P.numFuncs, P.rules f = (fullDefs[f.1]'(hNum ▸ f.2)).rules)
    (hBase : SliceAt fullDefs 0 baseFOPDefs)
    (idx : Nat) (hIdx : idx = 0 ∨ idx = 1) (arg : FOPTerm) (env : Nat → Word) (w : Word)
    (harg : EvalFOP P arg env w) :
    EvalFOP P (.call idx [arg]) env w.tail := by
  have hbaseLen : 2 ≤ fullDefs.length := by have := hBase.hle; simp [baseFOPDefs] at this; omega
  have hf : idx < P.numFuncs := by rw [hNum]; omega
  have hRulesIdx : P.rules ⟨idx, hf⟩ =
      [⟨[.pnil], .nil⟩, ⟨[.pcons0 (.pvar 0)], .var 0⟩, ⟨[.pcons1 (.pvar 0)], .var 0⟩] := by
    rw [hRules]
    rcases hIdx with rfl | rfl
    · have h0 := hBase.heq 0 (by simp [baseFOPDefs])
      dsimp only [Nat.zero_add, baseFOPDefs, List.getElem_cons_zero] at h0
      rw [h0]; rfl
    · have h1 := hBase.heq 1 (by simp [baseFOPDefs])
      dsimp only [Nat.zero_add, baseFOPDefs, List.getElem_cons_succ, List.getElem_cons_zero] at h1
      rw [h1]; rfl
  cases w with
  | nil =>
      have hfind : findRule (P.rules ⟨idx, hf⟩) [[]] =
          some (⟨[.pnil], .nil⟩, assocToEnv []) := by
        rw [hRulesIdx]; rfl
      exact .call hf (.cons harg (.nil env)) hfind (by simpa using EvalFOP.nil _)
  | cons b ws =>
      cases b
      · have hfind : findRule (P.rules ⟨idx, hf⟩) [false :: ws] =
            some (⟨[.pcons0 (.pvar 0)], .var 0⟩, assocToEnv [(0, ws)]) := by
          rw [hRulesIdx]; rfl
        refine .call hf (.cons harg (.nil env)) hfind ?_
        simp only [List.tail_cons]
        have hv : EvalFOP P (.var 0) (assocToEnv [(0, ws)]) ws := EvalFOP.var 0 _
        simpa [assocToEnv, lookupEnv] using hv
      · have hfind : findRule (P.rules ⟨idx, hf⟩) [true :: ws] =
            some (⟨[.pcons1 (.pvar 0)], .var 0⟩, assocToEnv [(0, ws)]) := by
          rw [hRulesIdx]; rfl
        refine .call hf (.cons harg (.nil env)) hfind ?_
        simp only [List.tail_cons]
        have hv : EvalFOP P (.var 0) (assocToEnv [(0, ws)]) ws := EvalFOP.var 0 _
        simpa [assocToEnv, lookupEnv] using hv

private theorem evalFOPList_compCallArgs (P : FOPProgram) (Γ Δ : List Nat) (eArgs : List Nat)
    (σ : Nat → Word) (out : Fin Δ.length → Word)
    (hEvalArg : ∀ (i : Fin Δ.length),
      EvalFOP P (.call (eArgs.getD i.1 0)
        (if Δ[i] == 0 then stdVarTerms Γ.length else normOnlyVarTerms Γ 0)) σ (out i)) :
    ∀ (idx : Nat) (ds : List Nat)
      (hdrop : ∀ (j : Nat) (hj : j < ds.length), ∃ hlt : idx + j < Δ.length, Δ[idx + j]'hlt = ds[j]'hj),
      EvalFOPList P (compCallArgs Γ eArgs idx ds) σ
        (List.ofFn fun j : Fin ds.length => out ⟨idx + j.1, (hdrop j.1 j.2).1⟩)
  | _, [], _ => by simpa [compCallArgs] using EvalFOPList.nil σ
  | idx, t :: ts, hdrop => by
      dsimp only [compCallArgs]
      rw [List.ofFn_succ]
      rcases hdrop 0 (by simp) with ⟨hlt0, hteq⟩
      have ha0 := hEvalArg ⟨idx, by simpa using hlt0⟩
      simp only [Fin.getElem_fin] at ha0
      have hSub := evalFOPList_compCallArgs P Γ Δ eArgs σ out hEvalArg (idx + 1) ts
        (fun j hj => by
          rcases hdrop (j + 1) (by simp; omega) with ⟨hlt, heq⟩
          exact ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 j] using heq⟩)
      have ha0' : EvalFOP P (.call (eArgs.getD idx 0)
          (if t == 0 then stdVarTerms Γ.length else normOnlyVarTerms Γ 0))
          σ (out ⟨idx, by simpa using hlt0⟩) := by
        by_cases ht0 : t = 0
        · have hdt : Δ[idx]'(by simpa using hlt0) = 0 := by simpa using hteq.trans ht0
          simpa [ht0, hdt] using ha0
        · have hdt : Δ[idx]'(by simpa using hlt0) ≠ 0 := fun h => ht0 (hteq.symm.trans (by simpa using h))
          have h1 : (t == 0) = false := beq_false_of_ne ht0
          have h2 : (Δ[idx]'(by simpa using hlt0) == 0) = false := beq_false_of_ne hdt
          simpa [h1, h2] using ha0
      have hCons := EvalFOPList.cons ha0' hSub
      have hOfFn :
          (List.ofFn fun i : Fin ts.length => out ⟨idx + i.succ.1, (hdrop i.succ.1 i.succ.2).1⟩) =
            List.ofFn fun j : Fin ts.length => out ⟨idx + 1 + j.1, by
              rcases hdrop (j.1 + 1) (by simp) with ⟨hlt, _⟩; omega⟩ := by
        refine List.ext_getElem ?_ fun k _ _ => ?_
        · simp
        · simp only [List.getElem_ofFn, Fin.succ]
          exact congrArg out (Fin.ext (by simp; omega))
      simpa only [hOfFn, Fin.val_zero, Nat.add_zero] using hCons

private theorem evalFOP_recIdx (fullDefs : List FOPDef) (P : FOPProgram)
    (hNum : P.numFuncs = fullDefs.length)
    (hRules : ∀ f : Fin P.numFuncs, P.rules f = (fullDefs[f.1]'(hNum ▸ f.2)).rules)
    {Γ : List Nat} (ρ : TierEnv Γ) (recIdx eb e0 e1 : Nat) (recDef : FOPDef)
    (hltR : recIdx < fullDefs.length) (heqR : fullDefs[recIdx]'hltR = recDef)
    (hRecDef : recDef.rules =
      [ ⟨.pnil :: shiftVarPats 1 Γ.length, .call eb (shiftVarTerms 1 Γ.length)⟩,
        ⟨.pcons0 (.pvar 0) :: shiftVarPats 1 Γ.length,
          .call e0 (.call recIdx (.var 0 :: shiftVarTerms 1 Γ.length) :: .var 0 ::
            shiftVarTerms 1 Γ.length)⟩,
        ⟨.pcons1 (.pvar 0) :: shiftVarPats 1 Γ.length,
          .call e1 (.call recIdx (.var 0 :: shiftVarTerms 1 Γ.length) :: .var 0 ::
            shiftVarTerms 1 Γ.length)⟩ ])
    (baseW : Word) (step0fn step1fn : Word → Word → Word)
    (hB : ∀ (args : List FOPTerm) (env : Nat → Word) (vs : List Word),
      EvalFOPList P args env vs → ∀ hlen : vs.length = Γ.length,
      (∀ (k : Nat) (hk : k < Γ.length), vs[k]'(by rw [hlen]; exact hk) = ρ ⟨k, hk⟩) →
      EvalFOP P (.call eb args) env baseW)
    (h0 : ∀ (prev tl : Word) (args : List FOPTerm) (env : Nat → Word) (vs : List Word),
      EvalFOPList P args env vs → ∀ hlen : vs.length = Γ.length + 2,
      vs[0]'(by omega) = prev → vs[1]'(by omega) = tl →
      (∀ (k : Nat) (hk : k < Γ.length), vs[k + 2]'(by omega) = ρ ⟨k, hk⟩) →
      EvalFOP P (.call e0 args) env (step0fn tl prev))
    (h1 : ∀ (prev tl : Word) (args : List FOPTerm) (env : Nat → Word) (vs : List Word),
      EvalFOPList P args env vs → ∀ hlen : vs.length = Γ.length + 2,
      vs[0]'(by omega) = prev → vs[1]'(by omega) = tl →
      (∀ (k : Nat) (hk : k < Γ.length), vs[k + 2]'(by omega) = ρ ⟨k, hk⟩) →
      EvalFOP P (.call e1 args) env (step1fn tl prev)) :
    ∀ (w : Word) (arg0 : FOPTerm) (args' : List FOPTerm) (env : Nat → Word) (vs' : List Word),
      EvalFOP P arg0 env w → EvalFOPList P args' env vs' → ∀ hlen : vs'.length = Γ.length,
      (∀ (k : Nat) (hk : k < Γ.length), vs'[k]'(by rw [hlen]; exact hk) = ρ ⟨k, hk⟩) →
      EvalFOP P (.call recIdx (arg0 :: args')) env (evalWordRec baseW step0fn step1fn w)
  | [], arg0, args', env, vs', harg0, hargs', hlen, hmatch => by
      have hf : recIdx < P.numFuncs := hNum ▸ hltR
      have hrl : P.rules ⟨recIdx, hf⟩ = recDef.rules := by rw [hRules, heqR]
      rcases matchPats_shiftVarPats 1 vs' [] with ⟨acc', hm, _, hget⟩
      have hfind : findRule (P.rules ⟨recIdx, hf⟩) ([] :: vs') =
          some (⟨.pnil :: shiftVarPats 1 Γ.length, .call eb (shiftVarTerms 1 Γ.length)⟩,
            assocToEnv acc') := by
        rw [hrl, hRecDef]
        simp only [findRule, matchPats, matchPat, ← hlen, hm]
      refine .call hf (.cons harg0 hargs') hfind ?_
      refine hB (shiftVarTerms 1 Γ.length) (assocToEnv acc') vs' ?_ hlen hmatch
      rw [← hlen]
      exact evalFOPList_shiftVarTerms P (assocToEnv acc') 1 vs' (fun k hk => hget k hk)
  | false :: ws, arg0, args', env, vs', harg0, hargs', hlen, hmatch => by
      have hf : recIdx < P.numFuncs := hNum ▸ hltR
      have hrl : P.rules ⟨recIdx, hf⟩ = recDef.rules := by rw [hRules, heqR]
      rcases matchPats_shiftVarPats 1 vs' [(0, ws)] with ⟨acc', hm, hltAcc, hget⟩
      have hfind : findRule (P.rules ⟨recIdx, hf⟩) ((false :: ws) :: vs') =
          some (⟨.pcons0 (.pvar 0) :: shiftVarPats 1 Γ.length,
            .call e0 (.call recIdx (.var 0 :: shiftVarTerms 1 Γ.length) :: .var 0 ::
              shiftVarTerms 1 Γ.length)⟩, assocToEnv acc') := by
        rw [hrl, hRecDef]
        simp only [findRule, matchPats, matchPat, ← hlen, hm]
      have hws : assocToEnv acc' 0 = ws := by
        simpa [assocToEnv, lookupEnv] using hltAcc 0 (by omega)
      have hshift : EvalFOPList P (shiftVarTerms 1 Γ.length) (assocToEnv acc') vs' := by
        rw [← hlen]
        exact evalFOPList_shiftVarTerms P (assocToEnv acc') 1 vs' (fun k hk => hget k hk)
      have hrec := evalFOP_recIdx fullDefs P hNum hRules ρ recIdx eb e0 e1 recDef hltR heqR hRecDef
        baseW step0fn step1fn hB h0 h1 ws (.var 0) (shiftVarTerms 1 Γ.length)
        (assocToEnv acc') vs' (by rw [← hws]; exact .var 0 _) hshift hlen hmatch
      have hArgsEval : EvalFOPList P
          (.call recIdx (.var 0 :: shiftVarTerms 1 Γ.length) :: .var 0 :: shiftVarTerms 1 Γ.length)
          (assocToEnv acc') (evalWordRec baseW step0fn step1fn ws :: ws :: vs') :=
        .cons hrec (.cons (by rw [← hws]; exact .var 0 _) hshift)
      refine .call hf (.cons harg0 hargs') hfind ?_
      exact h0 (evalWordRec baseW step0fn step1fn ws) ws _ (assocToEnv acc') _ hArgsEval
        (by simp [hlen]) rfl rfl (fun k hk => hmatch k hk)
  | true :: ws, arg0, args', env, vs', harg0, hargs', hlen, hmatch => by
      have hf : recIdx < P.numFuncs := hNum ▸ hltR
      have hrl : P.rules ⟨recIdx, hf⟩ = recDef.rules := by rw [hRules, heqR]
      rcases matchPats_shiftVarPats 1 vs' [(0, ws)] with ⟨acc', hm, hltAcc, hget⟩
      have hfind : findRule (P.rules ⟨recIdx, hf⟩) ((true :: ws) :: vs') =
          some (⟨.pcons1 (.pvar 0) :: shiftVarPats 1 Γ.length,
            .call e1 (.call recIdx (.var 0 :: shiftVarTerms 1 Γ.length) :: .var 0 ::
              shiftVarTerms 1 Γ.length)⟩, assocToEnv acc') := by
        rw [hrl, hRecDef]
        simp only [findRule, matchPats, matchPat, ← hlen, hm]
      have hws : assocToEnv acc' 0 = ws := by
        simpa [assocToEnv, lookupEnv] using hltAcc 0 (by omega)
      have hshift : EvalFOPList P (shiftVarTerms 1 Γ.length) (assocToEnv acc') vs' := by
        rw [← hlen]
        exact evalFOPList_shiftVarTerms P (assocToEnv acc') 1 vs' (fun k hk => hget k hk)
      have hrec := evalFOP_recIdx fullDefs P hNum hRules ρ recIdx eb e0 e1 recDef hltR heqR hRecDef
        baseW step0fn step1fn hB h0 h1 ws (.var 0) (shiftVarTerms 1 Γ.length)
        (assocToEnv acc') vs' (by rw [← hws]; exact .var 0 _) hshift hlen hmatch
      have hArgsEval : EvalFOPList P
          (.call recIdx (.var 0 :: shiftVarTerms 1 Γ.length) :: .var 0 :: shiftVarTerms 1 Γ.length)
          (assocToEnv acc') (evalWordRec baseW step0fn step1fn ws :: ws :: vs') :=
        .cons hrec (.cons (by rw [← hws]; exact .var 0 _) hshift)
      refine .call hf (.cons harg0 hargs') hfind ?_
      exact h1 (evalWordRec baseW step0fn step1fn ws) ws _ (assocToEnv acc') _ hArgsEval
        (by simp [hlen]) rfl rfl (fun k hk => hmatch k hk)

private theorem compileTieredDefs_eval (fullDefs : List FOPDef) (P : FOPProgram)
    (hNum : P.numFuncs = fullDefs.length)
    (hRules : ∀ f : Fin P.numFuncs, P.rules f = (fullDefs[f.1]'(hNum ▸ f.2)).rules)
    (hBase : SliceAt fullDefs 0 baseFOPDefs) :
    ∀ {Γ : List Nat} {r : Nat} (e : TieredWordProg Γ r) (off : Nat),
      e.maxTier ≤ 1 → SliceAt fullDefs off (compileTieredDefs e off).1 →
      ∀ (ρ : TierEnv Γ) (args : List FOPTerm) (env : Nat → Word) (vs : List Word),
        EvalFOPList P args env vs → ∀ hlen : vs.length = Γ.length,
        (∀ i : Fin Γ.length, r ≤ Γ[i] → vs[i.1]'(by rw [hlen]; exact i.2) = ρ i) →
        EvalFOP P (.call (compileTieredDefs e off).2 args) env (evalTiered e ρ)
  | Γ, r, .nil _ _, off, _, hs, ρ, args, env, vs, hargs, hlen, _ => by
      dsimp only [compileTieredDefs] at hs ⊢
      rcases sliceAt_single hs with ⟨hlt, heq⟩
      have hf : off < P.numFuncs := hNum ▸ hlt
      rcases matchPats_shiftVarPats 0 vs [] with ⟨acc', hm, _, _⟩
      have hfind : findRule (P.rules ⟨off, hf⟩) vs =
          some (⟨stdVarPats Γ.length, .nil⟩, assocToEnv acc') := by
        rw [hRules, heq]
        simp only [findRule, stdVarPats, ← hlen, hm]
      exact .call hf hargs hfind (by simpa using EvalFOP.nil (assocToEnv acc'))
  | Γ, r, .var i _ hr, off, _, hs, ρ, args, env, vs, hargs, hlen, hmatch => by
      dsimp only [compileTieredDefs] at hs ⊢
      rcases sliceAt_single hs with ⟨hlt, heq⟩
      have hf : off < P.numFuncs := hNum ▸ hlt
      rcases matchPats_shiftVarPats 0 vs [] with ⟨acc', hm, _, hget⟩
      have hfind : findRule (P.rules ⟨off, hf⟩) vs =
          some (⟨stdVarPats Γ.length, .var i.1⟩, assocToEnv acc') := by
        rw [hRules, heq]
        simp only [findRule, stdVarPats, ← hlen, hm]
      have hvar : assocToEnv acc' i.1 = ρ i := by
        have hgi := hget i.1 (by omega)
        simp only [Nat.zero_add] at hgi
        have hm' := hmatch i hr
        exact (by simpa [assocToEnv, hgi] using hm')
      rw [evalTiered_var, ← hvar]
      exact .call hf hargs hfind (.var i.1 (assocToEnv acc'))
  | Γ, r, .cons0 e, off, heMax, hs, ρ, args, env, vs, hargs, hlen, hmatch => by
      dsimp only [compileTieredDefs] at hs ⊢
      rcases sliceAt_cons_last hs with ⟨hsE, hltW, heqW⟩
      let ρ' : TierEnv Γ := fun k => vs[k.1]'(by rw [hlen]; exact k.2)
      have hCongr : evalTiered (.cons0 e) ρ = evalTiered (.cons0 e) ρ' := by
        simp only [evalTiered_cons0]
        exact congrArg (false :: ·)
          (evalTiered_congr_ge e fun k hk => (hmatch k hk).symm)
      rw [hCongr, evalTiered_cons0]
      have hf : off + (compileTieredDefs e off).1.length < P.numFuncs := hNum ▸ hltW
      rcases matchPats_shiftVarPats 0 vs [] with ⟨acc', hm, _, hget⟩
      have hfind : findRule (P.rules ⟨off + (compileTieredDefs e off).1.length, hf⟩) vs =
          some (⟨stdVarPats Γ.length,
            .cons0 (.call (compileTieredDefs e off).2
              (if r == 0 then stdVarTerms Γ.length else normOnlyVarTerms Γ 0))⟩,
            assocToEnv acc') := by
        rw [hRules, heqW]
        simp only [findRule, stdVarPats, ← hlen, hm]
      refine .call hf hargs hfind (.cons0 ?_)
      by_cases hr0 : r = 0
      · have hbeq : (r == 0) = true := beq_iff_eq.mpr hr0
        simp only [hbeq, ↓reduceIte]
        have hlist : EvalFOPList P (stdVarTerms Γ.length) (assocToEnv acc') vs := by
          rw [stdVarTerms, ← hlen]
          exact evalFOPList_shiftVarTerms P (assocToEnv acc') 0 vs (fun k hk => hget k hk)
        exact compileTieredDefs_eval fullDefs P hNum hRules hBase e off heMax hsE ρ'
          (stdVarTerms Γ.length) (assocToEnv acc') vs hlist hlen (fun k _ => rfl)
      · have hbeq : (r == 0) = false := beq_false_of_ne hr0
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, normOnlyVarTerms]
        refine compileTieredDefs_eval fullDefs P hNum hRules hBase e off heMax hsE ρ'
          (normOnlyVarTermsAux 0 Γ) (assocToEnv acc') (maskWords 0 Γ (assocToEnv acc'))
          (evalFOPList_normOnlyVarTermsAux P (assocToEnv acc') 0 Γ) (maskWords_length 0 _ Γ) ?_
        intro k hk
        have hkr : r ≤ Γ[k.1]'k.2 := hk
        have hnz : Γ[k.1]'k.2 ≠ 0 := by omega
        rw [maskWords_getElem_nz 0 (assocToEnv acc') Γ k.1 k.2 hnz]
        have hg := hget k.1 (by omega)
        simpa [assocToEnv, ρ'] using hg
  | Γ, r, .cons1 e, off, heMax, hs, ρ, args, env, vs, hargs, hlen, hmatch => by
      dsimp only [compileTieredDefs] at hs ⊢
      rcases sliceAt_cons_last hs with ⟨hsE, hltW, heqW⟩
      let ρ' : TierEnv Γ := fun k => vs[k.1]'(by rw [hlen]; exact k.2)
      have hCongr : evalTiered (.cons1 e) ρ = evalTiered (.cons1 e) ρ' := by
        simp only [evalTiered_cons1]
        exact congrArg (true :: ·)
          (evalTiered_congr_ge e fun k hk => (hmatch k hk).symm)
      rw [hCongr, evalTiered_cons1]
      have hf : off + (compileTieredDefs e off).1.length < P.numFuncs := hNum ▸ hltW
      rcases matchPats_shiftVarPats 0 vs [] with ⟨acc', hm, _, hget⟩
      have hfind : findRule (P.rules ⟨off + (compileTieredDefs e off).1.length, hf⟩) vs =
          some (⟨stdVarPats Γ.length,
            .cons1 (.call (compileTieredDefs e off).2
              (if r == 0 then stdVarTerms Γ.length else normOnlyVarTerms Γ 0))⟩,
            assocToEnv acc') := by
        rw [hRules, heqW]
        simp only [findRule, stdVarPats, ← hlen, hm]
      refine .call hf hargs hfind (.cons1 ?_)
      by_cases hr0 : r = 0
      · have hbeq : (r == 0) = true := beq_iff_eq.mpr hr0
        simp only [hbeq, ↓reduceIte]
        have hlist : EvalFOPList P (stdVarTerms Γ.length) (assocToEnv acc') vs := by
          rw [stdVarTerms, ← hlen]
          exact evalFOPList_shiftVarTerms P (assocToEnv acc') 0 vs (fun k hk => hget k hk)
        exact compileTieredDefs_eval fullDefs P hNum hRules hBase e off heMax hsE ρ'
          (stdVarTerms Γ.length) (assocToEnv acc') vs hlist hlen (fun k _ => rfl)
      · have hbeq : (r == 0) = false := beq_false_of_ne hr0
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, normOnlyVarTerms]
        refine compileTieredDefs_eval fullDefs P hNum hRules hBase e off heMax hsE ρ'
          (normOnlyVarTermsAux 0 Γ) (assocToEnv acc') (maskWords 0 Γ (assocToEnv acc'))
          (evalFOPList_normOnlyVarTermsAux P (assocToEnv acc') 0 Γ) (maskWords_length 0 _ Γ) ?_
        intro k hk
        have hkr : r ≤ Γ[k.1]'k.2 := hk
        have hnz : Γ[k.1]'k.2 ≠ 0 := by omega
        rw [maskWords_getElem_nz 0 (assocToEnv acc') Γ k.1 k.2 hnz]
        have hg := hget k.1 (by omega)
        simpa [assocToEnv, ρ'] using hg
  | Γ, r, .tail e, off, heMax, hs, ρ, args, env, vs, hargs, hlen, hmatch => by
      dsimp only [compileTieredDefs] at hs ⊢
      rcases sliceAt_cons_last hs with ⟨hsE, hltW, heqW⟩
      let ρ' : TierEnv Γ := fun k => vs[k.1]'(by rw [hlen]; exact k.2)
      have hCongr : evalTiered (.tail e) ρ = evalTiered (.tail e) ρ' := by
        simp only [evalTiered_tail]
        exact congrArg List.tail (evalTiered_congr_ge e fun k hk => (hmatch k hk).symm)
      rw [hCongr, evalTiered_tail]
      have hf : off + (compileTieredDefs e off).1.length < P.numFuncs := hNum ▸ hltW
      rcases matchPats_shiftVarPats 0 vs [] with ⟨acc', hm, _, hget⟩
      have hfind : findRule (P.rules ⟨off + (compileTieredDefs e off).1.length, hf⟩) vs =
          some (⟨stdVarPats Γ.length,
            .call (if r == 0 then 1 else 0)
              [.call (compileTieredDefs e off).2
                (if r == 0 then stdVarTerms Γ.length else normOnlyVarTerms Γ 0)]⟩,
            assocToEnv acc') := by
        rw [hRules, heqW]
        simp only [findRule, stdVarPats, ← hlen, hm]
      refine .call hf hargs hfind ?_
      refine evalFOP_tailIdx fullDefs P hNum hRules hBase (if r == 0 then 1 else 0)
        (by split_ifs <;> simp) _ (assocToEnv acc') (evalTiered e ρ') ?_
      by_cases hr0 : r = 0
      · have hbeq : (r == 0) = true := beq_iff_eq.mpr hr0
        simp only [hbeq, ↓reduceIte]
        have hlist : EvalFOPList P (stdVarTerms Γ.length) (assocToEnv acc') vs := by
          rw [stdVarTerms, ← hlen]
          exact evalFOPList_shiftVarTerms P (assocToEnv acc') 0 vs (fun k hk => hget k hk)
        exact compileTieredDefs_eval fullDefs P hNum hRules hBase e off heMax hsE ρ'
          (stdVarTerms Γ.length) (assocToEnv acc') vs hlist hlen (fun k _ => rfl)
      · have hbeq : (r == 0) = false := beq_false_of_ne hr0
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, normOnlyVarTerms]
        refine compileTieredDefs_eval fullDefs P hNum hRules hBase e off heMax hsE ρ'
          (normOnlyVarTermsAux 0 Γ) (assocToEnv acc') (maskWords 0 Γ (assocToEnv acc'))
          (evalFOPList_normOnlyVarTermsAux P (assocToEnv acc') 0 Γ) (maskWords_length 0 _ Γ) ?_
        intro k hk
        have hkr : r ≤ Γ[k.1]'k.2 := hk
        have hnz : Γ[k.1]'k.2 ≠ 0 := by omega
        rw [maskWords_getElem_nz 0 (assocToEnv acc') Γ k.1 k.2 hnz]
        have hg := hget k.1 (by omega)
        simpa [assocToEnv, ρ'] using hg
  | Γ, r, .cases s bN b0 b1, off, heMax, hs, ρ, args, env, vs, hargs, hlen, hmatch => by
      dsimp only [TieredWordProg.maxTier] at heMax
      have hsMax : s.maxTier ≤ 1 := le_trans (Nat.le_max_left _ _) heMax
      have hbNMax : bN.maxTier ≤ 1 :=
        le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _) heMax)
      have hb0Max : b0.maxTier ≤ 1 :=
        le_trans (Nat.le_max_left _ _)
          (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) heMax))
      have hb1Max : b1.maxTier ≤ 1 :=
        le_trans (Nat.le_max_right _ _)
          (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) heMax))
      dsimp only [compileTieredDefs] at hs ⊢
      let ds := (compileTieredDefs s off).1
      let es := (compileTieredDefs s off).2
      let offN := off + ds.length
      let dN := (compileTieredDefs bN offN).1
      let eN := (compileTieredDefs bN offN).2
      let off0 := offN + dN.length
      let d0 := (compileTieredDefs b0 off0).1
      let e0 := (compileTieredDefs b0 off0).2
      let off1 := off0 + d0.length
      let d1 := (compileTieredDefs b1 off1).1
      let e1 := (compileTieredDefs b1 off1).2
      let offAux := off1 + d1.length
      have hs1 : SliceAt fullDefs off (ds ++ dN ++ d0 ++ d1) := sliceAt_head hs
      have hsD1 : SliceAt fullDefs off1 d1 := by
        simpa [off1, off0, offN, Nat.add_assoc] using sliceAt_tail hs1
      have hs123 : SliceAt fullDefs off (ds ++ dN ++ d0) := sliceAt_head hs1
      have hsD0 : SliceAt fullDefs off0 d0 := by
        simpa [off0, offN, Nat.add_assoc] using sliceAt_tail hs123
      have hs12 : SliceAt fullDefs off (ds ++ dN) := sliceAt_head hs123
      have hsDN : SliceAt fullDefs offN dN := by
        simpa [offN, Nat.add_assoc] using sliceAt_tail hs12
      have hsS : SliceAt fullDefs off ds := sliceAt_head hs12
      have hsPair := sliceAt_pair (sliceAt_tail hs)
      rcases hsPair.1 with ⟨hltAux, heqAux⟩
      rcases hsPair.2 with ⟨hltWrap, heqWrap⟩
      have hAuxIdx : off + (ds ++ dN ++ d0 ++ d1).length = offAux := by
        simp [offAux, off1, off0, offN, List.length_append, Nat.add_assoc]
      have hltA : offAux < fullDefs.length := by rw [← hAuxIdx]; exact hltAux
      have heqA := getElem_congr_idx fullDefs hltAux hltA hAuxIdx heqAux
      have hltW' : offAux + 1 < fullDefs.length := by rw [← hAuxIdx]; exact hltWrap
      have heqW' := getElem_congr_idx fullDefs hltWrap hltW' (congrArg (· + 1) hAuxIdx) heqWrap
      let ρ' : TierEnv Γ := fun k => vs[k.1]'(by rw [hlen]; exact k.2)
      have hCongr : evalTiered (.cases s bN b0 b1) ρ = evalTiered (.cases s bN b0 b1) ρ' :=
        evalTiered_congr_ge (.cases s bN b0 b1) (fun k hk => (hmatch k hk).symm)
      rw [hCongr]
      have hfW : offAux + 1 < P.numFuncs := hNum ▸ hltW'
      have hfA : offAux < P.numFuncs := hNum ▸ hltA
      rcases matchPats_shiftVarPats 0 vs [] with ⟨acc', hm, _, hget⟩
      have hfindW : findRule (P.rules ⟨offAux + 1, hfW⟩) vs =
          some (⟨stdVarPats Γ.length,
            .call offAux (.call es (if r == 0 then stdVarTerms Γ.length else normOnlyVarTerms Γ 0) ::
              (if r == 0 then stdVarTerms Γ.length else normOnlyVarTerms Γ 0))⟩,
            assocToEnv acc') := by
        rw [hRules, heqW']
        simp only [findRule, stdVarPats, ← hlen, hm]
        rfl
      have hOffMatch : off + ds.length + dN.length + d0.length + d1.length = offAux := by
        simp [offAux, off1, off0, offN, Nat.add_assoc]
      have hEntryEq : off + ds.length + dN.length + d0.length + d1.length + 1 = offAux + 1 := by omega
      have hSubArg : ∃ (vs' : List Word) (hvl : vs'.length = Γ.length),
          EvalFOPList P (if r == 0 then stdVarTerms Γ.length else normOnlyVarTerms Γ 0)
            (assocToEnv acc') vs' ∧
          (∀ k : Fin Γ.length, r ≤ Γ[k] → vs'[k.1]'(by rw [hvl]; exact k.2) = ρ' k) := by
        by_cases hr0 : r = 0
        · have hbeq : (r == 0) = true := beq_iff_eq.mpr hr0
          refine ⟨vs, hlen, ?_, fun k _ => rfl⟩
          simp only [hbeq, ↓reduceIte, stdVarTerms]
          rw [← hlen]
          exact evalFOPList_shiftVarTerms P (assocToEnv acc') 0 vs (fun k hk => hget k hk)
        · have hbeq : (r == 0) = false := beq_false_of_ne hr0
          refine ⟨maskWords 0 Γ (assocToEnv acc'), maskWords_length 0 _ Γ, ?_, fun k hk => ?_⟩
          · simp only [hbeq, Bool.false_eq_true, ↓reduceIte, normOnlyVarTerms]
            exact evalFOPList_normOnlyVarTermsAux P (assocToEnv acc') 0 Γ
          · have hkr : r ≤ Γ[k.1]'k.2 := hk
            have hnz : Γ[k.1]'k.2 ≠ 0 := by omega
            rw [maskWords_getElem_nz 0 (assocToEnv acc') Γ k.1 k.2 hnz]
            have hg := hget k.1 (by omega)
            simpa [assocToEnv, ρ'] using hg
      rcases hSubArg with ⟨vs', hvsLen, hvsEval, hvsMatch⟩
      have hEvalS : EvalFOP P (.call es (if r == 0 then stdVarTerms Γ.length else normOnlyVarTerms Γ 0))
          (assocToEnv acc') (evalTiered s ρ') :=
        compileTieredDefs_eval fullDefs P hNum hRules hBase s off hsMax hsS ρ' _ (assocToEnv acc')
          vs' hvsEval hvsLen hvsMatch
      simp only [beq_iff_eq] at hvsEval hEvalS
      rw [hEntryEq]
      refine .call hfW hargs (by simpa [hOffMatch] using hfindW) ?_
      dsimp only
      have hRulesA : P.rules ⟨offAux, hfA⟩ =
          [ ⟨.pnil :: shiftVarPats 1 Γ.length, .call eN (shiftVarTerms 1 Γ.length)⟩,
            ⟨.pcons0 (.pvar 0) :: shiftVarPats 1 Γ.length, .call e0 (shiftVarTerms 1 Γ.length)⟩,
            ⟨.pcons1 (.pvar 0) :: shiftVarPats 1 Γ.length, .call e1 (shiftVarTerms 1 Γ.length)⟩ ] := by
        rw [hRules, heqA]
      rw [evalTiered_cases]
      cases hSVal : evalTiered s ρ' with
      | nil =>
          rcases matchPats_shiftVarPats 1 vs' [] with ⟨accA, hmA, _, hgetA⟩
          have hfindA : findRule (P.rules ⟨offAux, hfA⟩) ([] :: vs') =
              some (⟨.pnil :: shiftVarPats 1 Γ.length, .call eN (shiftVarTerms 1 Γ.length)⟩,
                assocToEnv accA) := by
            rw [hRulesA]
            simp only [findRule, matchPats, matchPat, ← hvsLen, hmA]
          refine .call hfA (.cons (hSVal ▸ hEvalS) hvsEval) hfindA ?_
          have hshiftA : EvalFOPList P (shiftVarTerms 1 Γ.length) (assocToEnv accA) vs' := by
            rw [← hvsLen]
            exact evalFOPList_shiftVarTerms P (assocToEnv accA) 1 vs' (fun k hk => hgetA k hk)
          exact compileTieredDefs_eval fullDefs P hNum hRules hBase bN offN hbNMax hsDN ρ'
            (shiftVarTerms 1 Γ.length) (assocToEnv accA) vs' hshiftA hvsLen hvsMatch
      | cons b ws =>
          cases b with
          | false =>
              rcases matchPats_shiftVarPats 1 vs' [(0, ws)] with ⟨accA, hmA, _, hgetA⟩
              have hfindA : findRule (P.rules ⟨offAux, hfA⟩) ((false :: ws) :: vs') =
                  some (⟨.pcons0 (.pvar 0) :: shiftVarPats 1 Γ.length,
                    .call e0 (shiftVarTerms 1 Γ.length)⟩, assocToEnv accA) := by
                rw [hRulesA]
                simp only [findRule, matchPats, matchPat, ← hvsLen, hmA]
              refine .call hfA (.cons (hSVal ▸ hEvalS) hvsEval) hfindA ?_
              have hshiftA : EvalFOPList P (shiftVarTerms 1 Γ.length) (assocToEnv accA) vs' := by
                rw [← hvsLen]
                exact evalFOPList_shiftVarTerms P (assocToEnv accA) 1 vs' (fun k hk => hgetA k hk)
              exact compileTieredDefs_eval fullDefs P hNum hRules hBase b0 off0 hb0Max hsD0 ρ'
                (shiftVarTerms 1 Γ.length) (assocToEnv accA) vs' hshiftA hvsLen hvsMatch
          | true =>
              rcases matchPats_shiftVarPats 1 vs' [(0, ws)] with ⟨accA, hmA, _, hgetA⟩
              have hfindA : findRule (P.rules ⟨offAux, hfA⟩) ((true :: ws) :: vs') =
                  some (⟨.pcons1 (.pvar 0) :: shiftVarPats 1 Γ.length,
                    .call e1 (shiftVarTerms 1 Γ.length)⟩, assocToEnv accA) := by
                rw [hRulesA]
                simp only [findRule, matchPats, matchPat, ← hvsLen, hmA]
              refine .call hfA (.cons (hSVal ▸ hEvalS) hvsEval) hfindA ?_
              have hshiftA : EvalFOPList P (shiftVarTerms 1 Γ.length) (assocToEnv accA) vs' := by
                rw [← hvsLen]
                exact evalFOPList_shiftVarTerms P (assocToEnv accA) 1 vs' (fun k hk => hgetA k hk)
              exact compileTieredDefs_eval fullDefs P hNum hRules hBase b1 off1 hb1Max hsD1 ρ'
                (shiftVarTerms 1 Γ.length) (assocToEnv accA) vs' hshiftA hvsLen hvsMatch
  | Γ, r, .comp (Δ := Δ) hProg argFns, off, heMax, hs, ρ, args, env, vs, hargs, hlen, hmatch => by
      rcases comp_maxTier_le_one heMax with ⟨hhMax, hargsMax⟩
      dsimp only [compileTieredDefs] at hs ⊢
      let stepFn : Fin Δ.length → Nat → List FOPDef × Nat :=
        fun i o => compileTieredDefs (argFns i) o
      let pack := packArgs Δ.length stepFn off Δ.length (Nat.le_refl _)
      let offH := off + pack.1.length
      let dh := (compileTieredDefs hProg offH).1
      let eh := (compileTieredDefs hProg offH).2
      have hsPre : SliceAt fullDefs off (pack.1 ++ dh) := sliceAt_head hs
      have hsPack : SliceAt fullDefs off pack.1 := sliceAt_head hsPre
      have hsH : SliceAt fullDefs offH dh := by
        simpa [offH] using sliceAt_tail hsPre
      rcases sliceAt_single (sliceAt_tail hs) with ⟨hltW, heqW⟩
      let ρ' : TierEnv Γ := fun k => vs[k.1]'(by omega)
      have hCongr : evalTiered (.comp hProg argFns) ρ = evalTiered (.comp hProg argFns) ρ' :=
        evalTiered_congr_ge (.comp hProg argFns) (fun k hk => (hmatch k hk).symm)
      rw [hCongr, evalTiered_comp]
      have hf : off + (pack.1 ++ dh).length < P.numFuncs := hNum ▸ hltW
      rcases matchPats_shiftVarPats 0 vs [] with ⟨acc', hm, _, hget⟩
      have hfind : findRule (P.rules ⟨off + (pack.1 ++ dh).length, hf⟩) vs =
          some (⟨stdVarPats Γ.length, .call eh (compCallArgs Γ pack.2 0 Δ)⟩, assocToEnv acc') := by
        rw [hRules, heqW]
        simp only [findRule, stdVarPats, ← hlen, hm]
        rfl
      have hpa := packArgs_spec fullDefs Δ.length stepFn off Δ.length (Nat.le_refl _)
      have hEvalArg : ∀ i : Fin Δ.length,
          EvalFOP P (.call (pack.2.getD i.1 0)
            (if Δ[i] == 0 then stdVarTerms Γ.length else normOnlyVarTerms Γ 0))
            (assocToEnv acc') (evalTiered (argFns i) ρ') := by
        intro i
        rcases hpa.2 hsPack i.1 i.2 with ⟨offI, hsI, heqI⟩
        have hilt : i.1 < pack.2.length := by rw [hpa.1]; exact i.2
        have hgetD : pack.2.getD i.1 0 = (stepFn i offI).2 := by
          simpa [List.getD, hilt] using heqI
        rw [hgetD]
        by_cases hdi0 : Δ[i] = 0
        · have hbeq : (Δ[i] == 0) = true := beq_iff_eq.mpr hdi0
          simp only [hbeq, ↓reduceIte]
          have hlist : EvalFOPList P (stdVarTerms Γ.length) (assocToEnv acc') vs := by
            rw [stdVarTerms, ← hlen]
            exact evalFOPList_shiftVarTerms P (assocToEnv acc') 0 vs (fun k hk => hget k hk)
          exact compileTieredDefs_eval fullDefs P hNum hRules hBase (argFns i) offI (hargsMax i) hsI
            ρ' (stdVarTerms Γ.length) (assocToEnv acc') vs hlist hlen (fun k _ => rfl)
        · have hbeq : (Δ[i] == 0) = false := beq_false_of_ne hdi0
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, normOnlyVarTerms]
          refine compileTieredDefs_eval fullDefs P hNum hRules hBase (argFns i) offI (hargsMax i) hsI
            ρ' (normOnlyVarTermsAux 0 Γ) (assocToEnv acc') (maskWords 0 Γ (assocToEnv acc'))
            (evalFOPList_normOnlyVarTermsAux P (assocToEnv acc') 0 Γ) (maskWords_length 0 _ Γ) ?_
          intro k hk
          have hk' : Δ[i] ≤ Γ[k.1]'k.2 := hk
          have hnz : Γ[k.1]'k.2 ≠ 0 := by omega
          rw [maskWords_getElem_nz 0 (assocToEnv acc') Γ k.1 k.2 hnz]
          have hg := hget k.1 (by omega)
          simpa [assocToEnv, ρ'] using hg
      have hCallList := evalFOPList_compCallArgs P Γ Δ pack.2 (assocToEnv acc')
        (fun i => evalTiered (argFns i) ρ') hEvalArg 0 Δ (fun j _hj => ⟨by omega, by simp⟩)
      have hCallEq :
          (List.ofFn fun j : Fin Δ.length => evalTiered (argFns ⟨0 + j.1, by omega⟩) ρ') =
            List.ofFn fun j : Fin Δ.length => evalTiered (argFns j) ρ' := by
        apply List.ext_getElem
        · simp
        · intro j _ _
          simp only [List.getElem_ofFn]
          exact congrArg (fun idx => evalTiered (argFns idx) ρ') (Fin.ext (Nat.zero_add j))
      have hCallList' : EvalFOPList P (compCallArgs Γ pack.2 0 Δ) (assocToEnv acc')
          (List.ofFn fun j : Fin Δ.length => evalTiered (argFns j) ρ') :=
        hCallEq ▸ hCallList
      have hMainEval := compileTieredDefs_eval fullDefs P hNum hRules hBase hProg offH hhMax hsH
        (fun i => evalTiered (argFns i) ρ') (compCallArgs Γ pack.2 0 Δ) (assocToEnv acc')
        (List.ofFn fun j : Fin Δ.length => evalTiered (argFns j) ρ')
        hCallList' (by simp) (fun i _ => by simp)
      have hOff : off + (pack.1 ++ dh).length = off + pack.1.length + dh.length := by
        simp [List.length_append, Nat.add_assoc]
      have hf' : off + pack.1.length + dh.length < P.numFuncs := hOff ▸ hf
      have hfind' : findRule (P.rules ⟨off + pack.1.length + dh.length, hf'⟩) vs =
          some (⟨stdVarPats Γ.length, .call eh (compCallArgs Γ pack.2 0 Δ)⟩, assocToEnv acc') := by
        simpa only [← hOff] using hfind
      exact .call hf' hargs hfind' (by simpa [offH] using hMainEval)
  | t :: Γ, r, .lift _ e, off, heMax, hs, ρ, args, env, vs, hargs, hlen, hmatch => by
      dsimp only [TieredWordProg.maxTier] at heMax
      have heMax' : e.maxTier ≤ 1 := le_trans (Nat.le_max_right _ _) heMax
      dsimp only [compileTieredDefs] at hs ⊢
      rcases sliceAt_cons_last hs with ⟨hsE, hltW, heqW⟩
      let ρ' : TierEnv (t :: Γ) := fun k => vs[k.1]'(by omega)
      have hCongr : evalTiered (.lift t e) ρ = evalTiered (.lift t e) ρ' :=
        evalTiered_congr_ge (.lift t e) (fun k hk => (hmatch k hk).symm)
      rw [hCongr, evalTiered_lift]
      have hf : off + (compileTieredDefs e off).1.length < P.numFuncs := hNum ▸ hltW
      rcases matchPats_shiftVarPats 0 vs [] with ⟨acc', hm, _, hget⟩
      have hm' : matchPats (stdVarPats (1 + Γ.length)) vs [] = some acc' := by
        rw [stdVarPats, show (1 + Γ.length : Nat) = vs.length by rw [hlen]; simp [Nat.add_comm]]
        exact hm
      have hfind : findRule (P.rules ⟨off + (compileTieredDefs e off).1.length, hf⟩) vs =
          some (⟨stdVarPats (1 + Γ.length),
            .call (compileTieredDefs e off).2
              (if r == 0 then shiftVarTerms 1 Γ.length else normOnlyVarTerms Γ 1)⟩,
            assocToEnv acc') := by
        rw [hRules, heqW]
        dsimp only [findRule]
        rw [hm']
      refine .call hf hargs hfind ?_
      by_cases hr0 : r = 0
      · have hbeq : (r == 0) = true := beq_iff_eq.mpr hr0
        simp only [hbeq, ↓reduceIte]
        let vsTail : List Word := List.ofFn fun k : Fin Γ.length => ρ' k.succ
        have hlist : EvalFOPList P (shiftVarTerms 1 Γ.length) (assocToEnv acc') vsTail := by
          have hlenT : vsTail.length = Γ.length := by simp [vsTail]
          rw [← hlenT]
          refine evalFOPList_shiftVarTerms P (assocToEnv acc') 1 vsTail (fun k hk => ?_)
          have h1k : 1 + k < (t :: Γ).length := by simp at hk ⊢; omega
          have hg := hget (1 + k) (by rw [hlen]; exact h1k)
          simp only [Nat.zero_add] at hg
          simpa [vsTail, assocToEnv, ρ', Fin.succ, Nat.add_comm] using hg
        exact compileTieredDefs_eval fullDefs P hNum hRules hBase e off heMax' hsE
          (fun i => ρ' i.succ) (shiftVarTerms 1 Γ.length) (assocToEnv acc') vsTail hlist
          (by simp [vsTail]) (fun k _ => by simp [vsTail])
      · have hbeq : (r == 0) = false := beq_false_of_ne hr0
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, normOnlyVarTerms]
        refine compileTieredDefs_eval fullDefs P hNum hRules hBase e off heMax' hsE
          (fun i => ρ' i.succ) (normOnlyVarTermsAux 1 Γ) (assocToEnv acc')
          (maskWords 1 Γ (assocToEnv acc'))
          (evalFOPList_normOnlyVarTermsAux P (assocToEnv acc') 1 Γ) (maskWords_length 1 _ Γ) ?_
        intro k hk
        have hkr : r ≤ Γ[k.1]'k.2 := hk
        have hnz : Γ[k.1]'k.2 ≠ 0 := by omega
        rw [maskWords_getElem_nz 1 (assocToEnv acc') Γ k.1 k.2 hnz]
        have h1k : 1 + k.1 < (t :: Γ).length := by simp; omega
        have hg := hget (1 + k.1) (by rw [hlen]; exact h1k)
        simp only [Nat.zero_add] at hg
        simpa [assocToEnv, ρ', Fin.succ, Nat.add_comm] using hg
  | Γ, _, .wordRec j r0 hr drv base s0 s1, off, heMax, hs, ρ, args, env, vs, hargs, hlen, hmatch => by
      rcases wordRec_maxTier_le_one heMax with ⟨hj0, hr00, drvMax, baseMax, s0Max, s1Max⟩
      dsimp only [compileTieredDefs] at hs ⊢
      let dd := (compileTieredDefs drv off).1
      let ed := (compileTieredDefs drv off).2
      let offB := off + dd.length
      let db := (compileTieredDefs base offB).1
      let eb := (compileTieredDefs base offB).2
      let off0 := offB + db.length
      let d0 := (compileTieredDefs s0 off0).1
      let e0 := (compileTieredDefs s0 off0).2
      let off1 := off0 + d0.length
      let d1 := (compileTieredDefs s1 off1).1
      let e1 := (compileTieredDefs s1 off1).2
      let recIdx := off1 + d1.length
      have hs1 : SliceAt fullDefs off (dd ++ db ++ d0 ++ d1) := sliceAt_head hs
      have hsD1 : SliceAt fullDefs off1 d1 := by
        simpa [off1, off0, offB, Nat.add_assoc] using sliceAt_tail hs1
      have hs123 : SliceAt fullDefs off (dd ++ db ++ d0) := sliceAt_head hs1
      have hsD0 : SliceAt fullDefs off0 d0 := by
        simpa [off0, offB, Nat.add_assoc] using sliceAt_tail hs123
      have hs12 : SliceAt fullDefs off (dd ++ db) := sliceAt_head hs123
      have hsDB : SliceAt fullDefs offB db := by
        simpa [offB, Nat.add_assoc] using sliceAt_tail hs12
      have hsDD : SliceAt fullDefs off dd := sliceAt_head hs12
      have hsPair := sliceAt_pair (sliceAt_tail hs)
      rcases hsPair.1 with ⟨hltRec, heqRec⟩
      rcases hsPair.2 with ⟨hltWrap, heqWrap⟩
      have hRecIdx : off + (dd ++ db ++ d0 ++ d1).length = recIdx := by
        simp [recIdx, off1, off0, offB, List.length_append, Nat.add_assoc]
      have hltR : recIdx < fullDefs.length := by rw [← hRecIdx]; exact hltRec
      have heqR := getElem_congr_idx fullDefs hltRec hltR hRecIdx heqRec
      have hltW' : recIdx + 1 < fullDefs.length := by
        rw [← hRecIdx]; exact hltWrap
      have heqW' := getElem_congr_idx fullDefs hltWrap hltW' (congrArg (· + 1) hRecIdx) heqWrap
      let ρ' : TierEnv Γ := fun k => vs[k.1]'(by rw [hlen]; exact k.2)
      have hCongr : evalTiered (.wordRec j r0 hr drv base s0 s1) ρ =
          evalTiered (.wordRec j r0 hr drv base s0 s1) ρ' :=
        evalTiered_congr_ge (.wordRec j r0 hr drv base s0 s1) (fun k hk => (hmatch k hk).symm)
      rw [hCongr, evalTiered_wordRec]
      have hfW : recIdx + 1 < P.numFuncs := hNum ▸ hltW'
      rcases matchPats_shiftVarPats 0 vs [] with ⟨acc', hm, _, hget⟩
      have hfindW : findRule (P.rules ⟨recIdx + 1, hfW⟩) vs =
          some (⟨stdVarPats Γ.length,
            .call recIdx (.call ed (normOnlyVarTerms Γ 0) :: stdVarTerms Γ.length)⟩,
            assocToEnv acc') := by
        rw [hRules, heqW']
        simp only [findRule, stdVarPats, ← hlen, hm]
        rfl
      have hDrvEval : EvalFOP P (.call ed (normOnlyVarTerms Γ 0)) (assocToEnv acc')
          (evalTiered drv ρ') := by
        refine compileTieredDefs_eval fullDefs P hNum hRules hBase drv off drvMax hsDD ρ'
          (normOnlyVarTermsAux 0 Γ) (assocToEnv acc') (maskWords 0 Γ (assocToEnv acc'))
          (evalFOPList_normOnlyVarTermsAux P (assocToEnv acc') 0 Γ) (maskWords_length 0 _ Γ) ?_
        intro k hk
        have hkr : j + 1 ≤ Γ[k.1]'k.2 := hk
        have hnz : Γ[k.1]'k.2 ≠ 0 := by omega
        rw [maskWords_getElem_nz 0 (assocToEnv acc') Γ k.1 k.2 hnz]
        have hg := hget k.1 (by omega)
        simpa [assocToEnv, ρ'] using hg
      have hStdEval : EvalFOPList P (stdVarTerms Γ.length) (assocToEnv acc') vs := by
        rw [stdVarTerms, ← hlen]
        exact evalFOPList_shiftVarTerms P (assocToEnv acc') 0 vs (fun k hk => hget k hk)
      have hEnvMatch : ∀ (prev tl : Word) (vsA : List Word)
          (hlenA : vsA.length = Γ.length + 2)
          (hp : vsA[0]'(by omega) = prev) (htl : vsA[1]'(by omega) = tl)
          (hrest : ∀ (k : Nat) (hk : k < Γ.length), vsA[k + 2]'(by omega) = ρ' ⟨k, hk⟩),
          ∀ i : Fin (r0 :: (j + 1) :: Γ).length,
            vsA[i.1]'(by simp at hlenA ⊢; omega) = consTierEnv prev (consTierEnv tl ρ') i := by
        intro prev tl vsA hlenA hp htl hrest i
        cases i using Fin.cases with
        | zero => exact hp
        | succ i' =>
            cases i' using Fin.cases with
            | zero => exact htl
            | succ k => simpa using hrest k.1 k.2
      have hRecEval := evalFOP_recIdx fullDefs P hNum hRules ρ' recIdx eb e0 e1 _ hltR heqR rfl
        (evalTiered base ρ')
        (fun tl prev => evalTiered s0 (consTierEnv prev (consTierEnv tl ρ')))
        (fun tl prev => evalTiered s1 (consTierEnv prev (consTierEnv tl ρ')))
        (fun argsB envB vsB hB hbLen hbMatch =>
          compileTieredDefs_eval fullDefs P hNum hRules hBase base offB baseMax hsDB ρ'
            argsB envB vsB hB hbLen (fun k _ => hbMatch k.1 k.2))
        (fun prev tl args0 env0 vs0 h0 h0Len h0p h0tl h0rest =>
          compileTieredDefs_eval fullDefs P hNum hRules hBase s0 off0 s0Max hsD0
            (consTierEnv prev (consTierEnv tl ρ')) args0 env0 vs0 h0
            (by simp [h0Len])
            (fun i _ => hEnvMatch prev tl vs0 h0Len h0p h0tl h0rest i))
        (fun prev tl args1 env1 vs1 h1 h1Len h1p h1tl h1rest =>
          compileTieredDefs_eval fullDefs P hNum hRules hBase s1 off1 s1Max hsD1
            (consTierEnv prev (consTierEnv tl ρ')) args1 env1 vs1 h1
            (by simp [h1Len])
            (fun i _ => hEnvMatch prev tl vs1 h1Len h1p h1tl h1rest i))
        (evalTiered drv ρ') (.call ed (normOnlyVarTerms Γ 0)) (stdVarTerms Γ.length)
        (assocToEnv acc') vs hDrvEval hStdEval hlen (fun k _ => rfl)
      have hEntryEq : off + dd.length + db.length + d0.length + d1.length + 1 = recIdx + 1 := rfl
      change EvalFOP P (.call (off + dd.length + db.length + d0.length + d1.length + 1) args) env _
      rw [hEntryEq]
      refine .call hfW hargs hfindW hRecEval

/-- **Completeness (`FP → InSupInterpFOPComputable`):**
Every `BMPolyTimeFn F` translates via `TieredWordProg [1] 0` and `compileTieredProgram` into a
certified `FOPProgram` admitting both `PolySupInterp` and `PredicativePathOrder`. -/
theorem bmPolyTimeFn_to_inSupInterpFOP {F : Word → Word} (h : BMPolyTimeFn F) :
    InSupInterpFOPComputable F := by
  rcases bmPolyTimeFn_to_inTieredWordComputable_one h with ⟨p, hpMax, hpEval⟩
  let dMain := (compileTieredDefs p 2).1
  let fullDefs := baseFOPDefs ++ dMain
  let P := compileTieredProgram p
  have hBase : SliceAt fullDefs 0 baseFOPDefs := sliceAt_append_left baseFOPDefs dMain
  have hMain : SliceAt fullDefs 2 dMain := sliceAt_append_right baseFOPDefs dMain
  refine ⟨P, compileTieredPolySupInterp p hpMax, compileTieredPredicativePathOrder p hpMax,
    fun w => ?_⟩
  have hList : EvalFOPList P [wordToTerm w] (fun _ => []) [w] :=
    .cons (evalFOP_wordToTerm P w (fun _ => [])) (.nil _)
  have hEval := compileTieredDefs_eval fullDefs P rfl (fun _ => rfl) hBase p 2 hpMax hMain
    (fun _ => w) [wordToTerm w] (fun _ => []) [w] hList rfl (fun i _ => by fin_cases i; rfl)
  rw [← hpEval w]
  exact hEval

/-- **Bonfante–Marion–Moyen Exact Characterization (`FP` Equivalence):**
A binary word function `F : Word → Word` belongs to `InSupInterpFOPComputable` if and only if
`BMPolyTimeFn F`. -/
theorem supInterp_predicative_iff_fp (F : Word → Word) :
    InSupInterpFOPComputable F ↔ BMPolyTimeFn F :=
  ⟨supInterp_predicative_to_fp, bmPolyTimeFn_to_inSupInterpFOP⟩

end OperationalCompleteness

/-! ## Section 3: Strict Witness Separations (`expTreeCountProg` & `loopIdProg`) -/

section Separations

private theorem nat_le_two_pow : ∀ n : Nat, n ≤ 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := nat_le_two_pow n
      have hpos : 1 ≤ 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
      rw [Nat.pow_succ, Nat.mul_two]
      omega

private theorem sq_lt_two_pow_of_ge5 {k : Nat} (hk : 5 ≤ k) : k * k < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hstep : (k + 1) * (k + 1) < 2 * (k * k) := by nlinarith
      rw [Nat.pow_succ, Nat.mul_comm]
      omega

private theorem exists_poly_lt_two_pow (c d : Nat) : ∃ n : Nat, c * (n + 1) ^ d < 2 ^ n := by
  let m := c + d + 5
  let k := 2 * m
  have hk5 : 5 ≤ k := by omega
  let n := 2 ^ k
  refine ⟨n, ?_⟩
  have hn1 : n + 1 ≤ 2 ^ (k + 1) := by
    have hp : 1 ≤ 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
    rw [Nat.pow_succ, Nat.mul_two]
    dsimp only [n]; omega
  have h1 : c ≤ 2 ^ c := nat_le_two_pow c
  have h2 : (n + 1) ^ d ≤ 2 ^ ((k + 1) * d) := by
    calc (n + 1) ^ d ≤ (2 ^ (k + 1)) ^ d := Nat.pow_le_pow_left hn1 d
      _ = 2 ^ ((k + 1) * d) := (Nat.pow_mul 2 (k + 1) d).symm
  have h3 : c * (n + 1) ^ d ≤ 2 ^ (c + (k + 1) * d) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul h1 h2
  have hexp : c + (k + 1) * d < n := by
    have hm1 : c ≤ m := by omega
    have hm2 : d ≤ m := by omega
    have hm5 : 5 ≤ m := by omega
    have hmul : (k + 1) * d ≤ (2 * m + 1) * m := Nat.mul_le_mul_left _ hm2
    have hsq : m + (2 * m + 1) * m < k * k := by dsimp only [k]; nlinarith
    exact Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.add_le_add hm1 hmul) hsq)
      (sq_lt_two_pow_of_ge5 hk5)
  exact Nat.lt_of_le_of_lt h3 (Nat.pow_lt_pow_right (by decide : 1 < 2) hexp)

/-- Witness program computing `List.replicate (2 ^ w.length) false` using unpredicative word
doubling: `append` (`0`) and `exp2` (`1`). Terminates by unpredicative `LMPOTerminating`, yet
admits neither `PolySupInterp` nor `PredicativePathOrder`. -/
def expTreeCountProg : FOPProgram where
  numFuncs := 2
  arity f := if f.1 = 0 then 2 else 1
  rules f :=
    if f.1 = 0 then
      [ ⟨[.pnil, .pvar 0], .var 0⟩,
        ⟨[.pcons0 (.pvar 0), .pvar 1], .cons0 (.call 0 [.var 0, .var 1])⟩,
        ⟨[.pcons1 (.pvar 0), .pvar 1], .cons1 (.call 0 [.var 0, .var 1])⟩ ]
    else
      [ ⟨[.pnil], .cons0 .nil⟩,
        ⟨[.pcons0 (.pvar 0)], .call 0 [.call 1 [.var 0], .call 1 [.var 0]]⟩,
        ⟨[.pcons1 (.pvar 0)], .call 0 [.call 1 [.var 0], .call 1 [.var 0]]⟩ ]
  main := ⟨1, by decide⟩
  main_arity := rfl
  rules_wf f r hr := by
    fin_cases f <;> simp at hr
    · rcases hr with rfl | rfl | rfl <;>
        refine ⟨rfl, ?_, ?_⟩ <;>
        simp [FOPPat.LinearList, FOPPat.listVars, FOPPat.vars, FOPTerm.WellScoped]
    · rcases hr with rfl | rfl | rfl <;>
        refine ⟨rfl, ?_, ?_⟩ <;>
        simp [FOPPat.LinearList, FOPPat.listVars, FOPPat.vars, FOPTerm.WellScoped]

/-- Operational correctness of `expTreeCountProg` symbol `0` (`append`). -/
private theorem expTreeCount_eval_append :
    ∀ (u v : Word) (a b : FOPTerm) (env : Nat → Word),
      EvalFOP expTreeCountProg a env u →
      EvalFOP expTreeCountProg b env v →
      EvalFOP expTreeCountProg (.call 0 [a, b]) env (u ++ v)
  | [], v, a, b, env, ha, hb => by
      have hfind : findRule (expTreeCountProg.rules ⟨0, by decide⟩) [[], v] =
          some (⟨[.pnil, .pvar 0], .var 0⟩, assocToEnv [(0, v)]) := by
        simp [expTreeCountProg, findRule, matchPats, matchPat]
      refine .call (by decide) (.cons ha (.cons hb (.nil env))) hfind ?_
      simpa [assocToEnv, lookupEnv] using EvalFOP.var 0 (assocToEnv [(0, v)])
  | false :: us, v, a, b, env, ha, hb => by
      have hfind : findRule (expTreeCountProg.rules ⟨0, by decide⟩) [false :: us, v] =
          some (⟨[.pcons0 (.pvar 0), .pvar 1], .cons0 (.call 0 [.var 0, .var 1])⟩,
            assocToEnv [(1, v), (0, us)]) := by
        simp [expTreeCountProg, findRule, matchPats, matchPat]
      refine .call (by decide) (.cons ha (.cons hb (.nil env))) hfind (.cons0 ?_)
      have ih := expTreeCount_eval_append us v (.var 0) (.var 1) (assocToEnv [(1, v), (0, us)])
        (by simpa [assocToEnv, lookupEnv] using EvalFOP.var 0 (assocToEnv [(1, v), (0, us)]))
        (by simpa [assocToEnv, lookupEnv] using EvalFOP.var 1 (assocToEnv [(1, v), (0, us)]))
      exact ih
  | true :: us, v, a, b, env, ha, hb => by
      have hfind : findRule (expTreeCountProg.rules ⟨0, by decide⟩) [true :: us, v] =
          some (⟨[.pcons1 (.pvar 0), .pvar 1], .cons1 (.call 0 [.var 0, .var 1])⟩,
            assocToEnv [(1, v), (0, us)]) := by
        simp [expTreeCountProg, findRule, matchPats, matchPat]
      refine .call (by decide) (.cons ha (.cons hb (.nil env))) hfind (.cons1 ?_)
      have ih := expTreeCount_eval_append us v (.var 0) (.var 1) (assocToEnv [(1, v), (0, us)])
        (by simpa [assocToEnv, lookupEnv] using EvalFOP.var 0 (assocToEnv [(1, v), (0, us)]))
        (by simpa [assocToEnv, lookupEnv] using EvalFOP.var 1 (assocToEnv [(1, v), (0, us)]))
      exact ih

private theorem expTreeCount_eval_exp2 :
    ∀ (w : Word) (a : FOPTerm) (env : Nat → Word),
      EvalFOP expTreeCountProg a env w →
      EvalFOP expTreeCountProg (.call 1 [a]) env (List.replicate (2 ^ w.length) false)
  | [], a, env, ha => by
      have hfind : findRule (expTreeCountProg.rules ⟨1, by decide⟩) [[]] =
          some (⟨[.pnil], .cons0 .nil⟩, assocToEnv []) := by
        simp [expTreeCountProg, findRule, matchPats, matchPat]
      refine .call (by decide) (.cons ha (.nil env)) hfind ?_
      simpa using EvalFOP.cons0 (.nil (assocToEnv []))
  | false :: ws, a, env, ha => by
      have hfind : findRule (expTreeCountProg.rules ⟨1, by decide⟩) [false :: ws] =
          some (⟨[.pcons0 (.pvar 0)], .call 0 [.call 1 [.var 0], .call 1 [.var 0]]⟩,
            assocToEnv [(0, ws)]) := by
        simp [expTreeCountProg, findRule, matchPats, matchPat]
      refine .call (by decide) (.cons ha (.nil env)) hfind ?_
      have ih := expTreeCount_eval_exp2 ws (.var 0) (assocToEnv [(0, ws)])
        (by simpa [assocToEnv, lookupEnv] using EvalFOP.var 0 (assocToEnv [(0, ws)]))
      have happ := expTreeCount_eval_append _ _ _ _ _ ih ih
      rw [List.length_cons, Nat.pow_succ, Nat.mul_two, List.replicate_add]
      exact happ
  | true :: ws, a, env, ha => by
      have hfind : findRule (expTreeCountProg.rules ⟨1, by decide⟩) [true :: ws] =
          some (⟨[.pcons1 (.pvar 0)], .call 0 [.call 1 [.var 0], .call 1 [.var 0]]⟩,
            assocToEnv [(0, ws)]) := by
        simp [expTreeCountProg, findRule, matchPats, matchPat]
      refine .call (by decide) (.cons ha (.nil env)) hfind ?_
      have ih := expTreeCount_eval_exp2 ws (.var 0) (assocToEnv [(0, ws)])
        (by simpa [assocToEnv, lookupEnv] using EvalFOP.var 0 (assocToEnv [(0, ws)]))
      have happ := expTreeCount_eval_append _ _ _ _ _ ih ih
      rw [List.length_cons, Nat.pow_succ, Nat.mul_two, List.replicate_add]
      exact happ

/-- Exact exponential output specification of `expTreeCountProg` on arbitrary inputs. -/
theorem expTreeCount_eval (w : Word) :
    EvalFOP expTreeCountProg (.call expTreeCountProg.main [wordToTerm w]) (fun _ => [])
      (List.replicate (2 ^ w.length) false) :=
  expTreeCount_eval_exp2 w (wordToTerm w) (fun _ => []) (evalFOP_wordToTerm _ _ _)

/-- `expTreeCountProg` terminates unconditionally under unpredicative `LMPOTerminating`. -/
def expTreeCount_lmpo : LMPOTerminating expTreeCountProg where
  prec f := f.1
  normIdxs _ := [0]
  normIdxs_lt f i hi := by
    simp only [List.mem_singleton] at hi
    subst hi
    fin_cases f <;> simp [expTreeCountProg]
  rule_lmpo f r hr := by
    fin_cases f <;> simp [expTreeCountProg] at hr
    · rcases hr with rfl | rfl | rfl
      · simp [LMPOTerm, varBoundInLHS, FOPPat.hasVar]
      · refine Or.inr ⟨rfl, rfl, ⟨⟨0, by decide⟩, fun t ht => (Nat.not_lt_zero _ ht).elim,
          Or.inr ⟨0, rfl, rfl⟩⟩, ?_⟩
        simp [LMPOTermList, LMPOTerm, varBoundInLHS, FOPPat.hasVar]
      · refine Or.inr ⟨rfl, rfl, ⟨⟨0, by decide⟩, fun t ht => (Nat.not_lt_zero _ ht).elim,
          Or.inr ⟨0, rfl, rfl⟩⟩, ?_⟩
        simp [LMPOTermList, LMPOTerm, varBoundInLHS, FOPPat.hasVar]
    · rcases hr with rfl | rfl | rfl
      · trivial
      · refine Or.inl ⟨by decide, by decide, rfl, ?_⟩
        simp only [LMPOTermList]
        refine ⟨Or.inr ⟨rfl, rfl, ⟨⟨0, by decide⟩, fun t ht => (Nat.not_lt_zero _ ht).elim,
            Or.inr ⟨0, rfl, rfl⟩⟩, ?_⟩, ?_, trivial⟩
        · simp [LMPOTermList, LMPOTerm, varBoundInLHS, FOPPat.hasVar]
        · refine Or.inr ⟨rfl, rfl, ⟨⟨0, by decide⟩, fun t ht => (Nat.not_lt_zero _ ht).elim,
            Or.inr ⟨0, rfl, rfl⟩⟩, ?_⟩
          simp [LMPOTermList, LMPOTerm, varBoundInLHS, FOPPat.hasVar]
      · refine Or.inl ⟨by decide, by decide, rfl, ?_⟩
        simp only [LMPOTermList]
        refine ⟨Or.inr ⟨rfl, rfl, ⟨⟨0, by decide⟩, fun t ht => (Nat.not_lt_zero _ ht).elim,
            Or.inr ⟨0, rfl, rfl⟩⟩, ?_⟩, ?_, trivial⟩
        · simp [LMPOTermList, LMPOTerm, varBoundInLHS, FOPPat.hasVar]
        · refine Or.inr ⟨rfl, rfl, ⟨⟨0, by decide⟩, fun t ht => (Nat.not_lt_zero _ ht).elim,
            Or.inr ⟨0, rfl, rfl⟩⟩, ?_⟩
          simp [LMPOTermList, LMPOTerm, varBoundInLHS, FOPPat.hasVar]

/-- `expTreeCountProg` admits no polynomial sup-interpretation (`PolySupInterp`). -/
theorem expTreeCount_no_polySupInterp : ¬ ∃ _ : PolySupInterp expTreeCountProg, True := by
  rintro ⟨S, _⟩
  rcases polySupInterp_main_poly_bound S with ⟨c, d, _, hc⟩
  rcases exists_poly_lt_two_pow c d with ⟨n, hn⟩
  have hlen := hc (List.replicate n false) (List.replicate (2 ^ n) false)
    (by simpa [List.length_replicate] using expTreeCount_eval (List.replicate n false))
  simp only [List.length_replicate] at hlen
  omega

/-- `expTreeCountProg` admits no predicative path ordering (`PredicativePathOrder`). -/
theorem expTreeCount_no_predicativePathOrder :
    ¬ ∃ _ : PredicativePathOrder expTreeCountProg, True := by
  rintro ⟨PO, _⟩
  let f0 : Fin expTreeCountProg.numFuncs := ⟨0, by decide⟩
  let f1 : Fin expTreeCountProg.numFuncs := ⟨1, by decide⟩
  have hr0 := (PO.rule_predicative f0 ⟨[.pcons0 (.pvar 0), .pvar 1], .cons0 (.call 0 [.var 0, .var 1])⟩
    (by simp [f0, expTreeCountProg])).1
  dsimp only [PredicativeTerm] at hr0
  rcases hr0 with ⟨_, hrank0, _⟩ | ⟨_, _, hdec0, _⟩
  · exact Nat.lt_irrefl _ hrank0
  · rcases hdec0 with ⟨idx, _, hstep⟩
    let nidxs := PO.normIdxs f0
    have hpMem : nidxs[idx.1] ∈ PO.normIdxs f0 := List.getElem_mem idx.2
    rcases (PO.normIdxs_wf f0 _).mp hpMem with ⟨hpLt, hsf⟩
    have hp2 : nidxs[idx.1] = 0 ∨ nidxs[idx.1] = 1 := by
      simp [f0, expTreeCountProg] at hpLt; omega
    have h0false : PO.isSafe f0 ⟨0, by decide⟩ = false := by
      rcases hp2 with hp0 | hp1
      · simpa [nidxs, hp0] using hsf
      · exfalso
        simp [nidxs, hp1, FOPPat.isCons, FOPPat.strictVarSubPat] at hstep
    have hr1 := (PO.rule_predicative f1 ⟨[.pcons0 (.pvar 0)], .call 0 [.call 1 [.var 0], .call 1 [.var 0]]⟩
      (by simp [f1, expTreeCountProg])).1
    dsimp only [PredicativeTerm] at hr1
    rcases hr1 with ⟨_, _, _, hcall⟩ | ⟨hne, _⟩
    · dsimp only [PredicativeCallArgs] at hcall
      have harg0 := hcall.1
      have h0lt : 0 < expTreeCountProg.arity ⟨0, by decide⟩ := by decide
      simp only [h0lt, ↓reduceDIte] at harg0
      have hsfEq : PO.isSafe ⟨0, by decide⟩ ⟨0, h0lt⟩ = false := h0false
      simp only [hsfEq, Bool.false_eq_true, ↓reduceIte, NormOnlyTerm] at harg0
      rcases harg0 with ⟨_, hlt1, _⟩
      exact Nat.lt_irrefl _ hlt1
    · simp [f1] at hne

/-- The exponential output function computed by `expTreeCountProg` lies strictly outside
`BMPolyTimeFn`. -/
theorem expTreeCount_not_bmPolyTimeFn :
    ¬ BMPolyTimeFn (fun w => List.replicate (2 ^ w.length) false) := by
  intro hfp
  rcases bmPolyTimeFn_to_inSupInterpFOP hfp with ⟨P, S, _, heval⟩
  rcases polySupInterp_main_poly_bound S with ⟨c, d, _, hc⟩
  rcases exists_poly_lt_two_pow c d with ⟨n, hn⟩
  have hlen := hc (List.replicate n false) (List.replicate (2 ^ n) false)
    (by simpa [List.length_replicate] using heval (List.replicate n false))
  simp only [List.length_replicate] at hlen
  omega

/-- Divergent identity program `loop(x) -> loop(x)` admitting a trivial constant `PolySupInterp`
(`θ 0 = 0`) while possessing neither `PredicativePathOrder` nor `LMPOTerminating`. -/
def loopIdProg : FOPProgram where
  numFuncs := 1
  arity _ := 1
  rules _ := [⟨[.pvar 0], .call 0 [.var 0]⟩]
  main := ⟨0, by decide⟩
  main_arity := rfl
  rules_wf f r hr := by
    fin_cases f
    simp at hr
    subst hr
    exact ⟨rfl, by simp [FOPPat.LinearList, FOPPat.listVars, FOPPat.vars],
      by simp [FOPTerm.WellScoped]⟩

/-- Constant zero `PolySupInterp` certificate for the divergent program `loopIdProg`. -/
def loopId_polySupInterp : PolySupInterp loopIdProg where
  theta _ := .const 0
  rule_dom f r hr σ := by
    fin_cases f
    simp [loopIdProg] at hr
    subst hr
    simp [evalSupTerm, loopIdProg, SupPoly.eval]

private theorem loopId_no_call {t : FOPTerm} {env : Nat → Word} {v : Word}
    (h : EvalFOP loopIdProg t env v) : ∀ f args, t ≠ .call f args := by
  refine @EvalFOP.rec loopIdProg
    (fun t _ _ _ => ∀ f args, t ≠ .call f args)
    (fun _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ t env v h
  · intro _ _ _ heq; cases heq
  · intro _ _ _ _ heq; cases heq
  · intro _ _ _ _ _ _ _ heq; cases heq
  · intro _ _ _ _ _ _ _ heq; cases heq
  · intro _ _ _ _ _ _ _ _ _ hfind _ _ ihRhs _ _ _
    rcases findRule_some_mem hfind with ⟨_, hmem, _, _⟩
    simp [loopIdProg] at hmem
    subst hmem
    exact ihRhs 0 [.var 0] rfl
  · intro _; trivial
  · intro _ _ _ _ _ _ _ _ _; trivial

/-- `loopIdProg` diverges on every input under big-step operational semantics `EvalFOP`. -/
theorem loopId_diverges (w v : Word) :
    ¬ EvalFOP loopIdProg (.call loopIdProg.main [wordToTerm w]) (fun _ => []) v :=
  fun h => loopId_no_call h 0 [wordToTerm w] rfl

/-- `loopIdProg` admits no predicative path ordering (`PredicativePathOrder`). -/
theorem loopId_no_predicativePathOrder :
    ¬ ∃ _ : PredicativePathOrder loopIdProg, True := by
  rintro ⟨PO, _⟩
  have hr := (PO.rule_predicative ⟨0, by decide⟩ ⟨[.pvar 0], .call 0 [.var 0]⟩
    (by simp [loopIdProg])).1
  dsimp only [PredicativeTerm] at hr
  rcases hr with ⟨_, hrank, _⟩ | ⟨_, _, hdec, _⟩
  · exact Nat.lt_irrefl _ hrank
  · rcases hdec with ⟨idx, _, hstep⟩
    let nidxs := PO.normIdxs ⟨0, by decide⟩
    have hpLt : nidxs[idx.1] < 1 := ((PO.normIdxs_wf ⟨0, by decide⟩ _).mp (List.getElem_mem idx.2)).1
    have hp0 : nidxs[idx.1] = 0 := by omega
    change ([FOPTerm.var 0][nidxs[idx.1]]? = some FOPTerm.nil ∧
        [FOPPat.pvar 0][nidxs[idx.1]]?.elim false FOPPat.isCons = true) ∨
      ∃ x, [FOPTerm.var 0][nidxs[idx.1]]? = some (FOPTerm.var x) ∧
        ([FOPPat.pvar 0][nidxs[idx.1]]?.elim false fun pat => pat.strictVarSubPat x) = true at hstep
    rw [hp0] at hstep
    simp [FOPPat.isCons, FOPPat.strictVarSubPat] at hstep

/-- `loopIdProg` admits no unpredicative `LMPOTerminating` certificate. -/
theorem loopId_no_lmpo : ¬ ∃ _ : LMPOTerminating loopIdProg, True := by
  rintro ⟨L, _⟩
  have hr := L.rule_lmpo ⟨0, by decide⟩ ⟨[.pvar 0], .call 0 [.var 0]⟩
    (by simp [loopIdProg])
  dsimp only [LMPOTerm] at hr
  rcases hr with ⟨_, hprec, _⟩ | ⟨_, _, hdec, _⟩
  · exact Nat.lt_irrefl _ hprec
  · rcases hdec with ⟨idx, _, hstep⟩
    let nidxs := L.normIdxs ⟨0, by decide⟩
    have hpLt : nidxs[idx.1] < 1 := L.normIdxs_lt ⟨0, by decide⟩ _ (List.getElem_mem idx.2)
    have hp0 : nidxs[idx.1] = 0 := by omega
    change ([FOPTerm.var 0][nidxs[idx.1]]? = some FOPTerm.nil ∧
        [FOPPat.pvar 0][nidxs[idx.1]]?.elim false FOPPat.isCons = true) ∨
      ∃ x, [FOPTerm.var 0][nidxs[idx.1]]? = some (FOPTerm.var x) ∧
        ([FOPPat.pvar 0][nidxs[idx.1]]?.elim false fun pat => pat.strictVarSubPat x) = true at hstep
    rw [hp0] at hstep
    simp [FOPPat.isCons, FOPPat.strictVarSubPat] at hstep

/-- **Bonfante–Marion–Moyen Master Synthesis:**
Exact bidirectional equivalence between `InSupInterpFOPComputable` and `BMPolyTimeFn`, paired with
strict witness separations demonstrating both `PolySupInterp` (`expTreeCountProg`) and
`PredicativePathOrder` (`loopIdProg`) are individually necessary and non-redundant. -/
theorem bonfante_marion_sup_interp_synthesis :
    (∀ F : Word → Word, InSupInterpFOPComputable F ↔ BMPolyTimeFn F) ∧
    (Nonempty (LMPOTerminating expTreeCountProg) ∧
      (∀ w : Word, EvalFOP expTreeCountProg (.call expTreeCountProg.main [wordToTerm w])
        (fun _ => []) (List.replicate (2 ^ w.length) false)) ∧
      ¬ (∃ _ : PolySupInterp expTreeCountProg, True) ∧
      ¬ (∃ _ : PredicativePathOrder expTreeCountProg, True) ∧
      ¬ BMPolyTimeFn (fun w => List.replicate (2 ^ w.length) false)) ∧
    (Nonempty (PolySupInterp loopIdProg) ∧
      (∀ w v : Word, ¬ EvalFOP loopIdProg (.call loopIdProg.main [wordToTerm w]) (fun _ => []) v) ∧
      ¬ (∃ _ : PredicativePathOrder loopIdProg, True) ∧
      ¬ (∃ _ : LMPOTerminating loopIdProg, True)) :=
  ⟨supInterp_predicative_iff_fp,
    ⟨⟨expTreeCount_lmpo⟩, expTreeCount_eval, expTreeCount_no_polySupInterp,
      expTreeCount_no_predicativePathOrder, expTreeCount_not_bmPolyTimeFn⟩,
    ⟨⟨loopId_polySupInterp⟩, loopId_diverges, loopId_no_predicativePathOrder, loopId_no_lmpo⟩⟩

end Separations

end PNP.BonfanteMarionSupInterpretations

