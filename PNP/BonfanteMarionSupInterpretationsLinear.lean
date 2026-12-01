/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BonfanteMarionSupInterpretationsCore

/-!
# Bonfante–Marion–Moyen Linear Stack Evaluator & Lexicographic Soundness
(`PNP.BonfanteMarionSupInterpretationsLinear`)

This module completes the Bonfante, Marion, & Moyen (*Theoret. Comput. Sci.* 412(25):2745–2777,
2011; Marion *LICS* 2003, *"Analysing the implicit complexity of programs"*) exact characterization
of deterministic polynomial time (`BMPolyTimeFn`, `FP`) via additive polynomial sup-interpretations
and predicative recursive path ordering (`PredicativePathOrder`), building on
`PNP.BonfanteMarionSupInterpretationsCore`:

1. **Predicative Stack & Suffix-DP Compilation (`supInterp_predicative_to_fp`, Section 3):**
   Proves by induction on symbol precedence rank `O.rank` that every first-order constructor
   program `P` certified by `PolySupInterp P` and `PredicativePathOrder P` evaluates inside
   `CorePolyTimeFn` (and hence `BMPolyTimeFn`), using a polynomial-depth bounded stack machine for
   linear symbols (`O.isLinear f = true`) and a polynomial-size suffix dynamic-programming table
   for non-linear symbols (`O.isLinear f = false`).
2. **Completeness via Leivant Tiered Word Recurrence (`bmPolyTimeFn_to_inSupInterpFOP`,
   `supInterp_predicative_iff_fp`, Section 4):**
   Compiles any normalized `TieredWordProg [1] 0` (`p.maxTier ≤ 1`) from `BMPolyTimeFn` into a
   first-order program admitting both `PolySupInterp` and `PredicativePathOrder`, yielding
   `InSupInterpFOPComputable F ↔ BMPolyTimeFn F`.
3. **Strict Necessity Separations (`expTreeCount` & `loopId`, Section 5):**
   Exhibits `expTreeCount` (`LMPOTerminating`, outputs length `2^|x|`, admits no `PolySupInterp`)
   and `loopId` (0-additive `PolySupInterp`, diverges on all inputs, admits neither
   `PredicativePathOrder` nor `LMPOTerminating`), establishing that neither condition alone
   implies `FP`.

## Prior Art & Contribution

In external proof assistants, Heraud & Nowak (*ITP* 2011) formalized Bellantoni–Cook's
two-sort function algebra against Cobham's `PV` in Coq, Férée, Hainry, Hoyrup, & Péchoux
(*CPP* 2018) formalized first-order polynomial quasi-interpretations in Coq, and Glover &
Hoffmann (*LICS* 2026) formalized Hofmann's `LFPL` in Istari. Building on
`PNP.BonfanteMarionSupInterpretationsCore` and `PNP.LeivantTieredWordRecFPEquiv`, this module
establishes `InSupInterpFOPComputable F ↔ BMPolyTimeFn F` and proves necessity of both
certificates via machine-checked counterexamples.
-/

set_option autoImplicit false

namespace PNP.BonfanteMarionSupInterpretations

open PNP.BellantoniCookSafeRecCore (Word)
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice
  (pairWord pairWord_length fstWord sndWord fstWord_pairWord sndWord_pairWord
   fstWord_length_le sndWord_length_le
   isPairWord isPairWord_pairWord encodeWordList encodeWordList_length_le
   length_le_encodeWordList listSearchRaw listSearchRaw_spec)
open PNP.LeivantTieredWordRecCore
open PNP.LeivantTieredWordRecFPEquiv

/-! ## Section 3b: Bounded Stack & Suffix-DP Evaluators (`supInterp_predicative_to_fp`) -/

section StackAndDPEvaluators

/-! ### Dynamic-Hole Term Evaluation & `lexCode` Bounds -/

mutual
/-- Evaluate `FOPTerm` like `evalTermFn`, taking the recursive-call output dynamically from
`holeMode` instead of calling a separate `recFn`. Used during stack unwinding for linear
symbols (`recCallCount ≤ 1`). -/
def evalTermDynRec (lower : Nat → Word → Word) (fIdx : Nat) (vars : List Nat) :
    FOPTerm → Word → Word → Word
  | .nil, _, _ => [true]
  | .var x, _, envPack => true :: nthWord (varIndex x vars) envPack
  | .cons0 t, holeMode, envPack =>
      let r := evalTermDynRec lower fIdx vars t holeMode envPack
      if r.head? == some true then true :: (false :: r.tail) else r
  | .cons1 t, holeMode, envPack =>
      let r := evalTermDynRec lower fIdx vars t holeMode envPack
      if r.head? == some true then true :: (true :: r.tail) else r
  | .call g args, holeMode, envPack =>
      let rArgs := evalTermListDynRec lower fIdx vars args holeMode envPack
      if rArgs.head? == some true then
        if g == fIdx then holeMode else lower g rArgs.tail
      else rArgs

/-- List-wise dynamic-hole evaluator paired with `evalTermDynRec`. -/
def evalTermListDynRec (lower : Nat → Word → Word) (fIdx : Nat) (vars : List Nat) :
    List FOPTerm → Word → Word → Word
  | [], _, _ => [true]
  | a :: as, holeMode, envPack =>
      let ra := evalTermDynRec lower fIdx vars a holeMode envPack
      if ra.head? == some true then
        let ras := evalTermListDynRec lower fIdx vars as holeMode envPack
        if ras.head? == some true then true :: pairWord ra.tail ras.tail else ras
      else ra
end

mutual
/-- `evalTermDynRec` equals `evalTermFn` with constant `fun _ => holeMode`. -/
theorem evalTermDynRec_eq_evalTermFn (lower : Nat → Word → Word) (fIdx : Nat) (vars : List Nat)
    (holeMode envPack : Word) :
    ∀ t : FOPTerm,
      evalTermDynRec lower fIdx vars t holeMode envPack =
      evalTermFn lower (fun _ => holeMode) fIdx vars t envPack
  | .nil => rfl
  | .var _ => rfl
  | .cons0 t => by
      dsimp only [evalTermDynRec, evalTermFn]
      rw [evalTermDynRec_eq_evalTermFn lower fIdx vars holeMode envPack t]
  | .cons1 t => by
      dsimp only [evalTermDynRec, evalTermFn]
      rw [evalTermDynRec_eq_evalTermFn lower fIdx vars holeMode envPack t]
  | .call g args => by
      dsimp only [evalTermDynRec, evalTermFn]
      rw [evalTermListDynRec_eq_evalTermListFn lower fIdx vars holeMode envPack args]

/-- List-wise equivalence between `evalTermListDynRec` and `evalTermListFn`. -/
theorem evalTermListDynRec_eq_evalTermListFn (lower : Nat → Word → Word) (fIdx : Nat)
    (vars : List Nat) (holeMode envPack : Word) :
    ∀ ts : List FOPTerm,
      evalTermListDynRec lower fIdx vars ts holeMode envPack =
      evalTermListFn lower (fun _ => holeMode) fIdx vars ts envPack
  | [] => rfl
  | a :: as => by
      dsimp only [evalTermListDynRec, evalTermListFn]
      rw [evalTermDynRec_eq_evalTermFn lower fIdx vars holeMode envPack a,
        evalTermListDynRec_eq_evalTermListFn lower fIdx vars holeMode envPack as]
end

mutual
/-- `CorePolyTimeFn` closure for `evalTermDynRec` with dynamic `holeFn` and `envFn`. -/
theorem core_evalTermDynRec (lower : Nat → Word → Word) (fIdx : Nat) (vars : List Nat)
    (lowerOk : Nat → Prop) (hlower : ∀ g, lowerOk g → CorePolyTimeFn (lower g)) :
    ∀ (t : FOPTerm) {holeFn envFn : Word → Word},
    CorePolyTimeFn holeFn → CorePolyTimeFn envFn → TermCallsAllowed fIdx lowerOk t →
    CorePolyTimeFn (fun u => evalTermDynRec lower fIdx vars t (holeFn u) (envFn u))
  | .nil, _, _, _, _, _ => core_const [true]
  | .var x, _, _, _, henv, _ => core_consBit_of (core_nthWord (varIndex x vars) henv) true
  | .cons0 t, _, _, hhole, henv, ht => by
      have ih := core_evalTermDynRec lower fIdx vars lowerOk hlower t hhole henv ht
      exact core_iteB (core_headBit_eq_true ih)
        (core_consBit_of (core_consBit_of (core_tailW_of ih) false) true) ih
  | .cons1 t, _, _, hhole, henv, ht => by
      have ih := core_evalTermDynRec lower fIdx vars lowerOk hlower t hhole henv ht
      exact core_iteB (core_headBit_eq_true ih)
        (core_consBit_of (core_consBit_of (core_tailW_of ih) true) true) ih
  | .call g args, _, _, hhole, henv, ⟨hg, hargs⟩ => by
      have ih := core_evalTermListDynRec lower fIdx vars lowerOk hlower args hhole henv hargs
      dsimp only [evalTermDynRec]
      by_cases hgf : g = fIdx
      · subst hgf
        simpa using core_iteB (core_headBit_eq_true ih) hhole ih
      · have hlow : lowerOk g := by
          rcases hg with rfl | h
          · exact False.elim (hgf rfl)
          · exact h
        have hbeq : (g == fIdx) = false := beq_false_of_ne hgf
        simpa [hbeq] using core_iteB (core_headBit_eq_true ih)
          (core_comp (hlower g hlow) (core_tailW_of ih)) ih

/-- `CorePolyTimeFn` closure for `evalTermListDynRec`. -/
theorem core_evalTermListDynRec (lower : Nat → Word → Word) (fIdx : Nat) (vars : List Nat)
    (lowerOk : Nat → Prop) (hlower : ∀ g, lowerOk g → CorePolyTimeFn (lower g)) :
    ∀ (ts : List FOPTerm) {holeFn envFn : Word → Word},
    CorePolyTimeFn holeFn → CorePolyTimeFn envFn → TermListCallsAllowed fIdx lowerOk ts →
    CorePolyTimeFn (fun u => evalTermListDynRec lower fIdx vars ts (holeFn u) (envFn u))
  | [], _, _, _, _, _ => core_const [true]
  | t :: ts, _, _, hhole, henv, ⟨ht, hts⟩ => by
      have ih1 := core_evalTermDynRec lower fIdx vars lowerOk hlower t hhole henv ht
      have ih2 := core_evalTermListDynRec lower fIdx vars lowerOk hlower ts hhole henv hts
      exact core_iteB (core_headBit_eq_true ih1)
        (core_iteB (core_headBit_eq_true ih2)
          (core_consBit_of (core_pair (core_tailW_of ih1) (core_tailW_of ih2)) true) ih2) ih1
end

mutual
/-- Extract the argument list `args` of the unique recursive call `.call fIdx args` in `t`. -/
def findRecArgs (fIdx : Nat) : FOPTerm → List FOPTerm
  | .nil | .var _ => []
  | .cons0 t | .cons1 t => findRecArgs fIdx t
  | .call g args => if g == fIdx then args else findRecArgsList fIdx args

/-- List-wise helper locating the unique recursive call argument list across `ts`. -/
def findRecArgsList (fIdx : Nat) : List FOPTerm → List FOPTerm
  | [] => []
  | t :: ts => if 0 < recCallCount fIdx t then findRecArgs fIdx t else findRecArgsList fIdx ts
end

mutual
/-- When `recCallCount fIdx t = 0`, `evalTermFn` ignores `recFn`. -/
theorem evalTermFn_noRec_indep (lower : Nat → Word → Word) (rec1 rec2 : Word → Word)
    (fIdx : Nat) (vars : List Nat) (envPack : Word) :
    ∀ t : FOPTerm, recCallCount fIdx t = 0 →
      evalTermFn lower rec1 fIdx vars t envPack = evalTermFn lower rec2 fIdx vars t envPack
  | .nil, _ => rfl
  | .var _, _ => rfl
  | .cons0 t, hc => by
      dsimp only [evalTermFn]
      rw [evalTermFn_noRec_indep lower rec1 rec2 fIdx vars envPack t hc]
  | .cons1 t, hc => by
      dsimp only [evalTermFn]
      rw [evalTermFn_noRec_indep lower rec1 rec2 fIdx vars envPack t hc]
  | .call g args, hc => by
      dsimp only [recCallCount] at hc
      have hne : g ≠ fIdx := by
        intro heq; subst heq; simp at hc
      have hbeq : (g == fIdx) = false := beq_false_of_ne hne
      have hargs0 : recCallCountList fIdx args = 0 := by omega
      dsimp only [evalTermFn]
      rw [evalTermListFn_noRec_indep lower rec1 rec2 fIdx vars envPack args hargs0]
      simp [hbeq]

/-- List-wise irrelevance of `recFn` when `recCallCountList fIdx ts = 0`. -/
theorem evalTermListFn_noRec_indep (lower : Nat → Word → Word) (rec1 rec2 : Word → Word)
    (fIdx : Nat) (vars : List Nat) (envPack : Word) :
    ∀ ts : List FOPTerm, recCallCountList fIdx ts = 0 →
      evalTermListFn lower rec1 fIdx vars ts envPack =
      evalTermListFn lower rec2 fIdx vars ts envPack
  | [], _ => rfl
  | t :: ts, hc => by
      dsimp only [recCallCountList] at hc
      have h1 : recCallCount fIdx t = 0 := by omega
      have h2 : recCallCountList fIdx ts = 0 := by omega
      dsimp only [evalTermListFn]
      rw [evalTermFn_noRec_indep lower rec1 rec2 fIdx vars envPack t h1,
        evalTermListFn_noRec_indep lower rec1 rec2 fIdx vars envPack ts h2]
end

/-- Injectivity of self-delimiting `encodeWordList`. -/
theorem encodeWordList_inj : ∀ {ws1 ws2 : List Word},
    encodeWordList ws1 = encodeWordList ws2 → ws1 = ws2
  | [], [], _ => rfl
  | [], w :: ws, h => by
      have hl := congrArg List.length h
      simp [encodeWordList, pairWord_length] at hl
  | w :: ws, [], h => by
      have hl := congrArg List.length h
      simp [encodeWordList, pairWord_length] at hl
  | w1 :: ws1, w2 :: ws2, h => by
      have h1 : fstWord (encodeWordList (w1 :: ws1)) = fstWord (encodeWordList (w2 :: ws2)) :=
        congrArg fstWord h
      have h2 : sndWord (encodeWordList (w1 :: ws1)) = sndWord (encodeWordList (w2 :: ws2)) :=
        congrArg sndWord h
      simp only [encodeWordList, fstWord_pairWord, sndWord_pairWord] at h1 h2
      exact congrArg₂ List.cons h1 (encodeWordList_inj h2)

mutual
/-- Every `NormOnlyTerm` of rank strictly below `r` has zero calls to any symbol of rank `≥ r`. -/
theorem normOnlyTerm_recCallCount_zero (P : FOPProgram) (rank : Fin P.numFuncs → Nat)
    (varIsSafe varBound : Nat → Bool) (f : Fin P.numFuncs) :
    ∀ t : FOPTerm, NormOnlyTerm P rank varIsSafe varBound (rank f) t →
      recCallCount f.1 t = 0
  | .nil, _ => rfl
  | .var _, _ => rfl
  | .cons0 t, h => by
      unfold NormOnlyTerm at h
      exact normOnlyTerm_recCallCount_zero P rank varIsSafe varBound f t h
  | .cons1 t, h => by
      unfold NormOnlyTerm at h
      exact normOnlyTerm_recCallCount_zero P rank varIsSafe varBound f t h
  | .call g args, h => by
      unfold NormOnlyTerm at h
      rcases h with ⟨hg, hrk, _, hargs⟩
      have hne : g ≠ f.1 := fun heq => by subst heq; exact Nat.lt_irrefl _ hrk
      have hbeq : (g == f.1) = false := beq_false_of_ne hne
      have hzero := normOnlyTermList_recCallCount_zero P rank varIsSafe varBound f args hargs
      simp [recCallCount, hbeq, hzero]

/-- List helper proving `recCallCountList = 0` for `NormOnlyTerm` arguments below rank `f`. -/
theorem normOnlyTermList_recCallCount_zero (P : FOPProgram) (rank : Fin P.numFuncs → Nat)
    (varIsSafe varBound : Nat → Bool) (f : Fin P.numFuncs) :
    ∀ ts : List FOPTerm, (∀ a ∈ ts, NormOnlyTerm P rank varIsSafe varBound (rank f) a) →
      recCallCountList f.1 ts = 0
  | [], _ => rfl
  | a :: as, h => by
      dsimp only [recCallCountList]
      have h1 := normOnlyTerm_recCallCount_zero P rank varIsSafe varBound f a
        (h a (List.mem_cons_self ..))
      have h2 := normOnlyTermList_recCallCount_zero P rank varIsSafe varBound f as
        (fun b hb => h b (List.mem_cons_of_mem _ hb))
      omega
end

/-- Every element of a `PredicativeTermList` satisfies `PredicativeTerm`. -/
theorem predicativeTermList_mem {P : FOPProgram} {f : Fin P.numFuncs} {rank : Fin P.numFuncs → Nat}
    {isSafe : ∀ g : Fin P.numFuncs, Fin (P.arity g) → Bool}
    {isLinear : Fin P.numFuncs → Bool} {normIdxs : List Nat} {lhs : List FOPPat}
    {g : Fin P.numFuncs} :
    ∀ (j : Nat) (ts : List FOPTerm),
      PredicativeTermList P f rank isSafe isLinear normIdxs lhs g j ts →
      ∀ a ∈ ts, PredicativeTerm P f rank isSafe isLinear normIdxs lhs a
  | _, [], _, _, h => by cases h
  | j, t :: ts, ⟨ht, hts⟩, a, ha => by
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact ht
      · exact predicativeTermList_mem (j + 1) ts hts a hmem

mutual
/-- `findRecArgs fIdx t` preserves `WellScoped`, `TermCallsAllowed`, `recCallCount = 0`,
and `PredicativeTerm` when `recCallCount fIdx t = 1`. -/
theorem findRecArgs_props (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (lhs : List FOPPat) :
    ∀ (t : FOPTerm),
      recCallCount f.1 t = 1 →
      t.WellScoped P.numFuncs P.arity →
      TermCallsAllowed f.1 (fun g => ∃ hg : g < P.numFuncs, O.rank ⟨g, hg⟩ < O.rank f) t →
      PredicativeTerm P f O.rank O.isSafe O.isLinear (O.normIdxs f) lhs t →
      (findRecArgs f.1 t).length = P.arity f ∧
      recCallCountList f.1 (findRecArgs f.1 t) = 0 ∧
      (∀ a ∈ findRecArgs f.1 t, a.WellScoped P.numFuncs P.arity) ∧
      TermListCallsAllowed f.1 (fun g => ∃ hg : g < P.numFuncs, O.rank ⟨g, hg⟩ < O.rank f)
        (findRecArgs f.1 t) ∧
      (∃ (args : List FOPTerm), args = findRecArgs f.1 t ∧
        DecLex lhs (O.normIdxs f) args ∧
        (∀ i : Fin (P.arity f), O.isSafe f i = false →
          i.1 ∈ O.normIdxs f ∧
          (args[i.1]? = some .nil ∨
            ∃ x : Nat, args[i.1]? = some (.var x) ∧ varBoundInLHS lhs x = true ∧
              varIsSafeInLHS lhs (fun j => if hj : j < P.arity f then O.isSafe f ⟨j, hj⟩ else true)
                x = false)) ∧
        (O.isLinear f = true →
          ∀ a ∈ args, PredicativeTerm P f O.rank O.isSafe O.isLinear (O.normIdxs f) lhs a))
  | .nil, hc, _, _, _ => by simp [recCallCount] at hc
  | .var _, hc, _, _, _ => by simp [recCallCount] at hc
  | .cons0 u, hc, hws, hca, hp => by
      unfold FOPTerm.WellScoped at hws
      dsimp only [TermCallsAllowed] at hca
      unfold PredicativeTerm at hp
      exact findRecArgs_props P O f lhs u hc hws hca hp
  | .cons1 u, hc, hws, hca, hp => by
      unfold FOPTerm.WellScoped at hws
      dsimp only [TermCallsAllowed] at hca
      unfold PredicativeTerm at hp
      exact findRecArgs_props P O f lhs u hc hws hca hp
  | .call g args, hc, hws, hca, hp => by
      unfold FOPTerm.WellScoped at hws
      unfold PredicativeTerm at hp
      dsimp only [recCallCount, findRecArgs] at hc ⊢
      dsimp only [TermCallsAllowed] at hca
      rcases hws with ⟨hg, har, hws_args⟩
      rcases hca with ⟨hcall_ok, hca_args⟩
      by_cases hgf : g = f.1
      · subst hgf
        have hbeqt : (f.1 == f.1) = true := beq_self_eq_true _
        have hrc0 : recCallCountList f.1 args = 0 := by
          rw [hbeqt] at hc; simp at hc; exact hc
        simp only [hbeqt, ↓reduceIte]
        rcases hp with ⟨_, hrk, _, _⟩ | ⟨_, _, hdec, hnorm, hrest⟩
        · exact False.elim (Nat.lt_irrefl _ hrk)
        · refine ⟨har, hrc0, hws_args, hca_args, ⟨args, rfl, hdec, hnorm, fun hlin => ?_⟩⟩
          simp only [hlin, ↓reduceIte] at hrest
          exact predicativeTermList_mem 0 args hrest
      · have hbeqf : (g == f.1) = false := beq_false_of_ne hgf
        have hrc1 : recCallCountList f.1 args = 1 := by simp [hbeqf] at hc; omega
        simp only [hbeqf, Bool.false_eq_true, ↓reduceIte]
        rcases hp with ⟨_, _, _, hpa⟩ | ⟨heq, _⟩
        · exact findRecArgsList_props P O f lhs args hrc1 hws_args hca_args ⟨g, hg⟩ 0
            (by simpa using har) hpa
        · exact False.elim (hgf heq)

/-- List-wise helper proving `findRecArgsList` properties from `PredicativeCallArgs`. -/
theorem findRecArgsList_props (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (lhs : List FOPPat) :
    ∀ (ts : List FOPTerm),
      recCallCountList f.1 ts = 1 →
      (∀ t ∈ ts, t.WellScoped P.numFuncs P.arity) →
      TermListCallsAllowed f.1 (fun g => ∃ hg : g < P.numFuncs, O.rank ⟨g, hg⟩ < O.rank f) ts →
      ∀ (g : Fin P.numFuncs) (j : Nat), j + ts.length = P.arity g →
      PredicativeCallArgs P f O.rank O.isSafe O.isLinear (O.normIdxs f) lhs g j ts →
      (findRecArgsList f.1 ts).length = P.arity f ∧
      recCallCountList f.1 (findRecArgsList f.1 ts) = 0 ∧
      (∀ a ∈ findRecArgsList f.1 ts, a.WellScoped P.numFuncs P.arity) ∧
      TermListCallsAllowed f.1 (fun g => ∃ hg : g < P.numFuncs, O.rank ⟨g, hg⟩ < O.rank f)
        (findRecArgsList f.1 ts) ∧
      (∃ (args : List FOPTerm), args = findRecArgsList f.1 ts ∧
        DecLex lhs (O.normIdxs f) args ∧
        (∀ i : Fin (P.arity f), O.isSafe f i = false →
          i.1 ∈ O.normIdxs f ∧
          (args[i.1]? = some .nil ∨
            ∃ x : Nat, args[i.1]? = some (.var x) ∧ varBoundInLHS lhs x = true ∧
              varIsSafeInLHS lhs (fun k => if hk : k < P.arity f then O.isSafe f ⟨k, hk⟩ else true)
                x = false)) ∧
        (O.isLinear f = true →
          ∀ a ∈ args, PredicativeTerm P f O.rank O.isSafe O.isLinear (O.normIdxs f) lhs a))
  | [], hc, _, _, _, _, _, _ => by simp [recCallCountList] at hc
  | t :: ts, hc, hws, hca, g, j, hlen, hpa => by
      dsimp only [recCallCountList, findRecArgsList] at hc ⊢
      dsimp only [TermListCallsAllowed] at hca
      unfold PredicativeCallArgs at hpa
      have hwt : t.WellScoped P.numFuncs P.arity := hws t (List.mem_cons_self ..)
      have hwts : ∀ a ∈ ts, a.WellScoped P.numFuncs P.arity :=
        fun a ha => hws a (List.mem_cons_of_mem _ ha)
      have hj : j < P.arity g := by simp only [List.length_cons] at hlen; omega
      by_cases hpos : 0 < recCallCount f.1 t
      · have h1 : recCallCount f.1 t = 1 := by omega
        have hp_t : PredicativeTerm P f O.rank O.isSafe O.isLinear (O.normIdxs f) lhs t := by
          rcases hpa with ⟨ht_cond, _⟩
          simp only [hj, ↓reduceDIte] at ht_cond
          cases hs : O.isSafe g ⟨j, hj⟩
          · simp only [hs, Bool.false_eq_true, ↓reduceIte] at ht_cond
            have h0 := normOnlyTerm_recCallCount_zero P O.rank
              (varIsSafeInLHS lhs (fun k => if hk : k < P.arity f then O.isSafe f ⟨k, hk⟩ else true))
              (varBoundInLHS lhs) f t ht_cond
            omega
          · simp only [hs, ↓reduceIte] at ht_cond
            exact ht_cond
        simp only [hpos, ↓reduceIte]
        exact findRecArgs_props P O f lhs t h1 hwt hca.1 hp_t
      · have h0 : recCallCount f.1 t = 0 := by omega
        have h1 : recCallCountList f.1 ts = 1 := by omega
        simp only [hpos, ↓reduceIte]
        exact findRecArgsList_props P O f lhs ts h1 hwts hca.2 g (j + 1)
          (by simp only [List.length_cons] at hlen; omega) hpa.2
end

mutual
/-- Every term with zero calls to `fIdx` vacuously satisfies `TermRecReady` for `fun _ => False`. -/
theorem termRecReady_of_noRec (P : FOPProgram) (fIdx : Nat) (ρ : Nat → Word) :
    ∀ t : FOPTerm, recCallCount fIdx t = 0 → TermRecReady P fIdx (fun _ => False) ρ t
  | .nil, _ => trivial
  | .var _, _ => trivial
  | .cons0 t, hc => termRecReady_of_noRec P fIdx ρ t hc
  | .cons1 t, hc => termRecReady_of_noRec P fIdx ρ t hc
  | .call g args, hc => by
      dsimp only [recCallCount] at hc
      have hne : g ≠ fIdx := by intro heq; subst heq; simp at hc
      have h0 : recCallCountList fIdx args = 0 := by
        have hb : (g == fIdx) = false := beq_false_of_ne hne
        simp [hb] at hc; exact hc
      exact ⟨termListRecReady_of_noRec P fIdx ρ args h0, fun heq => False.elim (hne heq)⟩

/-- List-wise helper proving `TermListRecReady` from `recCallCountList = 0`. -/
theorem termListRecReady_of_noRec (P : FOPProgram) (fIdx : Nat) (ρ : Nat → Word) :
    ∀ ts : List FOPTerm, recCallCountList fIdx ts = 0 →
      TermListRecReady P fIdx (fun _ => False) ρ ts
  | [], _ => trivial
  | t :: ts, hc => by
      dsimp only [recCallCountList] at hc
      exact ⟨termRecReady_of_noRec P fIdx ρ t (by omega),
        termListRecReady_of_noRec P fIdx ρ ts (by omega)⟩
end

/-- A `recCallCount = 0` term evaluated under `recFn = fun _ => [false]` never returns `[]`. -/
theorem evalTermFn_noRec_ne_nil (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (L : LowerSpec P O (O.rank f)) (vars : List Nat) (envPack : Word)
    (ρ : Nat → Word) (henv : ∀ x, nthWord (varIndex x vars) envPack = ρ x) (t : FOPTerm)
    (hc : recCallCount f.1 t = 0) (hws : t.WellScoped P.numFuncs P.arity)
    (hca : TermCallsAllowed f.1 (fun g => ∃ hg : g < P.numFuncs, O.rank ⟨g, hg⟩ < O.rank f) t) :
    evalTermFn L.eval (fun _ => [false]) f.1 vars t envPack ≠ [] := by
  rw [← evalTermFn_noRec_indep L.eval (fun _ => []) (fun _ => [false]) f.1 vars envPack t hc]
  exact evalTermFn_complete P O f L (fun _ => []) (fun _ => False)
    (fun _ => Or.inl rfl) (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => False.elim h) vars envPack ρ henv t hws hca
    (termRecReady_of_noRec P f.1 ρ t hc)

/-- List-wise version of `evalTermFn_noRec_ne_nil`. -/
theorem evalTermListFn_noRec_ne_nil (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (L : LowerSpec P O (O.rank f)) (vars : List Nat) (envPack : Word)
    (ρ : Nat → Word) (henv : ∀ x, nthWord (varIndex x vars) envPack = ρ x) (ts : List FOPTerm)
    (hc : recCallCountList f.1 ts = 0) (hws : ∀ t ∈ ts, t.WellScoped P.numFuncs P.arity)
    (hca : TermListCallsAllowed f.1 (fun g => ∃ hg : g < P.numFuncs, O.rank ⟨g, hg⟩ < O.rank f) ts) :
    evalTermListFn L.eval (fun _ => [false]) f.1 vars ts envPack ≠ [] := by
  rw [← evalTermListFn_noRec_indep L.eval (fun _ => []) (fun _ => [false]) f.1 vars envPack ts hc]
  exact evalTermListFn_complete P O f L (fun _ => []) (fun _ => False)
    (fun _ => Or.inl rfl) (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => False.elim h) vars envPack ρ henv ts hws hca
    (termListRecReady_of_noRec P f.1 ρ ts hc)

mutual
/-- If `findRecArgs f.1 t` fails with `[false]` (`recCallCount f.1 t = 1`), then no `EvalFOP`
derivation can succeed for `t`. -/
theorem findRecArgs_fail_not_evalFOP (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (L : LowerSpec P O (O.rank f)) (vars : List Nat) (envPack : Word)
    (ρ : Nat → Word) (henv : ∀ x, nthWord (varIndex x vars) envPack = ρ x) :
    ∀ t : FOPTerm,
      recCallCount f.1 t = 1 →
      t.WellScoped P.numFuncs P.arity →
      TermCallsAllowed f.1 (fun g => ∃ hg : g < P.numFuncs, O.rank ⟨g, hg⟩ < O.rank f) t →
      evalTermListFn L.eval (fun _ => [false]) f.1 vars (findRecArgs f.1 t) envPack = [false] →
      ∀ v, ¬ EvalFOP P t ρ v
  | .nil, hc, _, _, _, _ => by simp [recCallCount] at hc
  | .var _, hc, _, _, _, _ => by simp [recCallCount] at hc
  | .cons0 u, hc, hws, hca, hfail, v => by
      unfold FOPTerm.WellScoped at hws
      dsimp only [TermCallsAllowed] at hca
      intro hev
      cases hev with
      | cons0 hu => exact findRecArgs_fail_not_evalFOP P O f L vars envPack ρ henv u hc hws hca hfail _ hu
  | .cons1 u, hc, hws, hca, hfail, v => by
      unfold FOPTerm.WellScoped at hws
      dsimp only [TermCallsAllowed] at hca
      intro hev
      cases hev with
      | cons1 hu => exact findRecArgs_fail_not_evalFOP P O f L vars envPack ρ henv u hc hws hca hfail _ hu
  | .call g args, hc, hws, hca, hfail, v => by
      unfold FOPTerm.WellScoped at hws
      dsimp only [TermCallsAllowed] at hca
      dsimp only [recCallCount, findRecArgs] at hc hfail
      rcases hws with ⟨hg, har, hws_args⟩
      rcases hca with ⟨_, hca_args⟩
      intro hev
      cases hev with
      | call _ hargs_ev _ _ =>
          by_cases hgf : g = f.1
          · subst hgf
            have hbeqt : (f.1 == f.1) = true := beq_self_eq_true _
            have hrc0 : recCallCountList f.1 args = 0 := by simp at hc; omega
            simp only [hbeqt, ↓reduceIte] at hfail
            rw [← evalTermListFn_noRec_indep L.eval (fun _ => []) (fun _ => [false])
              f.1 vars envPack args hrc0] at hfail
            have hsnd := (evalTermListFn_sound P O f L (fun _ => [])
              (fun _ => Or.inl rfl) (fun _ _ _ h => by cases h)
              (fun _ _ h => by cases h) vars envPack ρ henv args hws_args hca_args).2
            exact hsnd hfail _ hargs_ev
          · have hbeqf : (g == f.1) = false := beq_false_of_ne hgf
            have hrc1 : recCallCountList f.1 args = 1 := by simp [hbeqf] at hc; omega
            simp only [hbeqf, Bool.false_eq_true, ↓reduceIte] at hfail
            exact findRecArgsList_fail_not_evalFOP P O f L vars envPack ρ henv args
              hrc1 hws_args hca_args hfail _ hargs_ev

/-- List-wise helper for `findRecArgs_fail_not_evalFOP`. -/
theorem findRecArgsList_fail_not_evalFOP (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (L : LowerSpec P O (O.rank f)) (vars : List Nat) (envPack : Word)
    (ρ : Nat → Word) (henv : ∀ x, nthWord (varIndex x vars) envPack = ρ x) :
    ∀ ts : List FOPTerm,
      recCallCountList f.1 ts = 1 →
      (∀ t ∈ ts, t.WellScoped P.numFuncs P.arity) →
      TermListCallsAllowed f.1 (fun g => ∃ hg : g < P.numFuncs, O.rank ⟨g, hg⟩ < O.rank f) ts →
      evalTermListFn L.eval (fun _ => [false]) f.1 vars (findRecArgsList f.1 ts) envPack = [false] →
      ∀ vs, ¬ EvalFOPList P ts ρ vs
  | [], hc, _, _, _, _ => by simp [recCallCountList] at hc
  | t :: ts, hc, hws, hca, hfail, vs => by
      dsimp only [recCallCountList, findRecArgsList] at hc hfail
      dsimp only [TermListCallsAllowed] at hca
      have hwt : t.WellScoped P.numFuncs P.arity := hws t (List.mem_cons_self ..)
      have hwts : ∀ a ∈ ts, a.WellScoped P.numFuncs P.arity :=
        fun a ha => hws a (List.mem_cons_of_mem _ ha)
      intro hevl
      cases hevl with
      | cons ht hts =>
          by_cases hpos : 0 < recCallCount f.1 t
          · have h1 : recCallCount f.1 t = 1 := by omega
            simp only [hpos, ↓reduceIte] at hfail
            exact findRecArgs_fail_not_evalFOP P O f L vars envPack ρ henv t h1 hwt hca.1 hfail _ ht
          · have h1 : recCallCountList f.1 ts = 1 := by omega
            simp only [hpos, ↓reduceIte] at hfail
            exact findRecArgsList_fail_not_evalFOP P O f L vars envPack ρ henv ts h1 hwts hca.2
              hfail _ hts
end

mutual
/-- Soundness of `evalTermDynRec` when `recCallCount f.1 t = 1`, given `findRecArgs` already
evaluated to `argVals` and `holeMode` represents `f(argVals)`. -/
theorem evalTermDynRec_unique_sound (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (L : LowerSpec P O (O.rank f)) (vars : List Nat)
    (envPack holeMode : Word) (ρ : Nat → Word) (argVals : List Word)
    (henv : ∀ x, nthWord (varIndex x vars) envPack = ρ x)
    (hhole_tag : holeMode = [false] ∨ ∃ w, holeMode = true :: w)
    (hhole_spec : ∀ w, holeMode = true :: w ↔
      EvalFOP P (.call f.1 (argVals.map wordToTerm)) (fun _ => []) w) :
    ∀ (t : FOPTerm),
      recCallCount f.1 t = 1 →
      t.WellScoped P.numFuncs P.arity →
      TermCallsAllowed f.1 (fun g => ∃ hg : g < P.numFuncs, O.rank ⟨g, hg⟩ < O.rank f) t →
      evalTermListFn L.eval (fun _ => [false]) f.1 vars (findRecArgs f.1 t) envPack =
        true :: encodeWordList argVals →
      (evalTermDynRec L.eval f.1 vars t holeMode envPack = [false] ∨
        ∃ v, evalTermDynRec L.eval f.1 vars t holeMode envPack = true :: v) ∧
      (∀ v, evalTermDynRec L.eval f.1 vars t holeMode envPack = true :: v ↔ EvalFOP P t ρ v)
  | .nil, hc, _, _, _ => by simp [recCallCount] at hc
  | .var _, hc, _, _, _ => by simp [recCallCount] at hc
  | .cons0 u, hc, hws, hca, hargs => by
      unfold FOPTerm.WellScoped at hws
      dsimp only [TermCallsAllowed] at hca
      have ih := evalTermDynRec_unique_sound P O f L vars envPack holeMode ρ argVals henv
        hhole_tag hhole_spec u hc hws hca hargs
      rcases ih.1 with hst | ⟨w, hw⟩
      · have hb : (([false] : Word).head? == some true) = false := rfl
        have hres : evalTermDynRec L.eval f.1 vars (.cons0 u) holeMode envPack = [false] := by
          dsimp only [evalTermDynRec]
          simp only [hst, hb, Bool.false_eq_true, ↓reduceIte]
        refine ⟨Or.inl hres, fun v => ?_⟩
        rw [hres]
        refine ⟨(fun h => by cases h), (fun hev => ?_)⟩
        cases hev with
        | cons0 hu =>
            have htw := (ih.2 _).mpr hu
            rw [hst] at htw; cases htw
      · have hb : ((true :: w).head? == some true) = true := rfl
        have hres : evalTermDynRec L.eval f.1 vars (.cons0 u) holeMode envPack =
            true :: (false :: w) := by
          dsimp only [evalTermDynRec]
          simp only [hw, hb, ↓reduceIte, List.tail_cons]
        refine ⟨Or.inr ⟨false :: w, hres⟩, fun v => ?_⟩
        rw [hres]
        refine ⟨(fun hv => ?_), (fun hev => ?_)⟩
        · cases hv; exact .cons0 ((ih.2 w).mp hw)
        · cases hev with
          | cons0 hu =>
              have htw := (ih.2 _).mpr hu
              rw [hw] at htw; cases htw; rfl
  | .cons1 u, hc, hws, hca, hargs => by
      unfold FOPTerm.WellScoped at hws
      dsimp only [TermCallsAllowed] at hca
      have ih := evalTermDynRec_unique_sound P O f L vars envPack holeMode ρ argVals henv
        hhole_tag hhole_spec u hc hws hca hargs
      rcases ih.1 with hst | ⟨w, hw⟩
      · have hb : (([false] : Word).head? == some true) = false := rfl
        have hres : evalTermDynRec L.eval f.1 vars (.cons1 u) holeMode envPack = [false] := by
          dsimp only [evalTermDynRec]
          simp only [hst, hb, Bool.false_eq_true, ↓reduceIte]
        refine ⟨Or.inl hres, fun v => ?_⟩
        rw [hres]
        refine ⟨(fun h => by cases h), (fun hev => ?_)⟩
        cases hev with
        | cons1 hu =>
            have htw := (ih.2 _).mpr hu
            rw [hst] at htw; cases htw
      · have hb : ((true :: w).head? == some true) = true := rfl
        have hres : evalTermDynRec L.eval f.1 vars (.cons1 u) holeMode envPack =
            true :: (true :: w) := by
          dsimp only [evalTermDynRec]
          simp only [hw, hb, ↓reduceIte, List.tail_cons]
        refine ⟨Or.inr ⟨true :: w, hres⟩, fun v => ?_⟩
        rw [hres]
        refine ⟨(fun hv => ?_), (fun hev => ?_)⟩
        · cases hv; exact .cons1 ((ih.2 w).mp hw)
        · cases hev with
          | cons1 hu =>
              have htw := (ih.2 _).mpr hu
              rw [hw] at htw; cases htw; rfl
  | .call g args, hc, hws, hca, hargs => by
      unfold FOPTerm.WellScoped at hws
      dsimp only [TermCallsAllowed] at hca
      dsimp only [recCallCount, findRecArgs] at hc hargs
      rcases hws with ⟨hg, har, hws_args⟩
      rcases hca with ⟨hcall_ok, hca_args⟩
      by_cases hgf : g = f.1
      · subst hgf
        have hbeqt : (f.1 == f.1) = true := beq_self_eq_true _
        have hrc0 : recCallCountList f.1 args = 0 := by simp at hc; omega
        simp only [hbeqt, ↓reduceIte] at hargs
        dsimp only [evalTermDynRec]
        rw [evalTermListDynRec_eq_evalTermListFn,
          evalTermListFn_noRec_indep L.eval (fun _ => holeMode) (fun _ => [false]) f.1 vars
            envPack args hrc0,
          hargs]
        have hb : ((true :: encodeWordList argVals).head? == some true) = true := rfl
        simp only [hb, ↓reduceIte, hbeqt]
        have hargs0 := hargs
        rw [← evalTermListFn_noRec_indep L.eval (fun _ => []) (fun _ => [false]) f.1 vars
          envPack args hrc0] at hargs0
        have hsnd := (evalTermListFn_sound P O f L (fun _ => [])
          (fun _ => Or.inl rfl) (fun _ _ _ h => by cases h)
          (fun _ _ h => by cases h) vars envPack ρ henv args hws_args hca_args).1
        rw [hargs0] at hsnd
        rcases hsnd with hnil | hst | ⟨vs', _, hpack', hev_vs'⟩
        · cases hnil
        · cases hst
        · have heq_args : vs' = argVals := encodeWordList_inj (List.cons.inj hpack').2.symm
          subst heq_args
          refine ⟨hhole_tag, fun v => (hhole_spec v).trans (evalFOP_call_iff_args hev_vs').symm⟩
      · have hbeqf : (g == f.1) = false := beq_false_of_ne hgf
        have hrc1 : recCallCountList f.1 args = 1 := by simp [hbeqf] at hc; omega
        simp only [hbeqf, Bool.false_eq_true, ↓reduceIte] at hargs
        have ihL := evalTermListDynRec_unique_sound P O f L vars envPack holeMode ρ argVals henv
          hhole_tag hhole_spec args hrc1 hws_args hca_args hargs
        have hlow : O.rank ⟨g, hg⟩ < O.rank f := by
          rcases hcall_ok with rfl | ⟨_, hr⟩
          · exact False.elim (hgf rfl)
          · exact hr
        rcases ihL.1 with hst | ⟨vs, hlen, hpack, hev_vs⟩
        · have hb : (([false] : Word).head? == some true) = false := rfl
          have hres : evalTermDynRec L.eval f.1 vars (.call g args) holeMode envPack = [false] := by
            dsimp only [evalTermDynRec]
            simp only [hst, hb, Bool.false_eq_true, ↓reduceIte]
          refine ⟨Or.inl hres, fun v => ?_⟩
          rw [hres]
          refine ⟨(fun h => by cases h), (fun hev => ?_)⟩
          cases hev with
          | call _ harg _ _ => exact False.elim (ihL.2 hst _ harg)
        have hb : ((true :: encodeWordList vs).head? == some true) = true := rfl
        have hres : evalTermDynRec L.eval f.1 vars (.call g args) holeMode envPack =
            L.eval g (encodeWordList vs) := by
          dsimp only [evalTermDynRec]
          simp only [hbeqf, Bool.false_eq_true, ↓reduceIte, hpack, hb, List.tail_cons]
        have hspec := L.eval_spec ⟨g, hg⟩ vs hlow (by rw [hlen, har])
        rw [hres]
        exact ⟨hspec.2, fun v => (hspec.1 v).trans (evalFOP_call_iff_args hev_vs).symm⟩

/-- List-wise soundness of `evalTermListDynRec` when `recCallCountList f.1 ts = 1`. -/
theorem evalTermListDynRec_unique_sound (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (L : LowerSpec P O (O.rank f)) (vars : List Nat)
    (envPack holeMode : Word) (ρ : Nat → Word) (argVals : List Word)
    (henv : ∀ x, nthWord (varIndex x vars) envPack = ρ x)
    (hhole_tag : holeMode = [false] ∨ ∃ w, holeMode = true :: w)
    (hhole_spec : ∀ w, holeMode = true :: w ↔
      EvalFOP P (.call f.1 (argVals.map wordToTerm)) (fun _ => []) w) :
    ∀ (ts : List FOPTerm),
      recCallCountList f.1 ts = 1 →
      (∀ t ∈ ts, t.WellScoped P.numFuncs P.arity) →
      TermListCallsAllowed f.1 (fun g => ∃ hg : g < P.numFuncs, O.rank ⟨g, hg⟩ < O.rank f) ts →
      evalTermListFn L.eval (fun _ => [false]) f.1 vars (findRecArgsList f.1 ts) envPack =
        true :: encodeWordList argVals →
      (evalTermListDynRec L.eval f.1 vars ts holeMode envPack = [false] ∨
        ∃ vs, vs.length = ts.length ∧
          evalTermListDynRec L.eval f.1 vars ts holeMode envPack = true :: encodeWordList vs ∧
          EvalFOPList P ts ρ vs) ∧
      (evalTermListDynRec L.eval f.1 vars ts holeMode envPack = [false] →
        ∀ vs, ¬ EvalFOPList P ts ρ vs)
  | [], hc, _, _, _ => by simp [recCallCountList] at hc
  | t :: ts, hc, hws, hca, hargs => by
      dsimp only [recCallCountList, findRecArgsList] at hc hargs
      dsimp only [TermListCallsAllowed] at hca
      have hwt : t.WellScoped P.numFuncs P.arity := hws t (List.mem_cons_self ..)
      have hwts : ∀ a ∈ ts, a.WellScoped P.numFuncs P.arity :=
        fun a ha => hws a (List.mem_cons_of_mem _ ha)
      by_cases hpos : 0 < recCallCount f.1 t
      · have h1 : recCallCount f.1 t = 1 := by omega
        have h0 : recCallCountList f.1 ts = 0 := by omega
        simp only [hpos, ↓reduceIte] at hargs
        have ih1 := evalTermDynRec_unique_sound P O f L vars envPack holeMode ρ argVals henv
          hhole_tag hhole_spec t h1 hwt hca.1 hargs
        have hs2 := evalTermListFn_sound P O f L (fun _ => [])
          (fun _ => Or.inl rfl) (fun _ _ _ h => by cases h)
          (fun _ _ h => by cases h) vars envPack ρ henv ts hwts hca.2
        have hs2_eq := evalTermListFn_noRec_indep L.eval (fun _ => []) (fun _ => [false]) f.1 vars
          envPack ts h0
        have hne2 := evalTermListFn_noRec_ne_nil P O f L vars envPack ρ henv ts h0 hwts hca.2
        have hts_eq : evalTermListDynRec L.eval f.1 vars ts holeMode envPack =
            evalTermListFn L.eval (fun _ => []) f.1 vars ts envPack := by
          rw [evalTermListDynRec_eq_evalTermListFn,
            evalTermListFn_noRec_indep L.eval (fun _ => holeMode) (fun _ => []) f.1 vars
              envPack ts h0]
        rcases ih1.1 with hst1 | ⟨v1, hv1⟩
        · have hb1 : (([false] : Word).head? == some true) = false := rfl
          have hres : evalTermListDynRec L.eval f.1 vars (t :: ts) holeMode envPack = [false] := by
            dsimp only [evalTermListDynRec]
            simp only [hst1, hb1, Bool.false_eq_true, ↓reduceIte]
          refine ⟨Or.inl hres, fun _ vs hevl => ?_⟩
          cases hevl with
          | cons ht _ =>
              have htw := (ih1.2 _).mpr ht
              rw [hst1] at htw; cases htw
        · have hb1 : ((true :: v1).head? == some true) = true := rfl
          rcases hs2.1 with hnil2 | hst2 | ⟨vs2, hlen2, hv2, hev2⟩
          · exact False.elim (hne2 (hs2_eq ▸ hnil2))
          · have hb2 : (([false] : Word).head? == some true) = false := rfl
            have hres : evalTermListDynRec L.eval f.1 vars (t :: ts) holeMode envPack = [false] := by
              dsimp only [evalTermListDynRec]
              rw [hts_eq]
              simp only [hv1, hb1, ↓reduceIte, hst2, hb2, Bool.false_eq_true]
            refine ⟨Or.inl hres, fun _ vs hevl => ?_⟩
            cases hevl with
            | cons _ hts => exact hs2.2 hst2 _ hts
          · have hb2 : ((true :: encodeWordList vs2).head? == some true) = true := rfl
            have hres : evalTermListDynRec L.eval f.1 vars (t :: ts) holeMode envPack =
                true :: encodeWordList (v1 :: vs2) := by
              dsimp only [evalTermListDynRec]
              rw [hts_eq]
              simp only [hv1, hb1, ↓reduceIte, List.tail_cons, hv2, hb2]
              rfl
            exact ⟨Or.inr ⟨v1 :: vs2, by simp [hlen2], hres, .cons ((ih1.2 v1).mp hv1) hev2⟩,
              fun h => by rw [hres] at h; cases h⟩
      · have h0 : recCallCount f.1 t = 0 := by omega
        have h1 : recCallCountList f.1 ts = 1 := by omega
        simp only [hpos, ↓reduceIte] at hargs
        have ih2 := evalTermListDynRec_unique_sound P O f L vars envPack holeMode ρ argVals henv
          hhole_tag hhole_spec ts h1 hwts hca.2 hargs
        have hs1 := evalTermFn_sound P O f L (fun _ => [])
          (fun _ => Or.inl rfl) (fun _ _ _ h => by cases h)
          (fun _ _ h => by cases h) vars envPack ρ henv t hwt hca.1
        have hs1_eq := evalTermFn_noRec_indep L.eval (fun _ => []) (fun _ => [false]) f.1 vars
          envPack t h0
        have hne1 := evalTermFn_noRec_ne_nil P O f L vars envPack ρ henv t h0 hwt hca.1
        have ht_eq : evalTermDynRec L.eval f.1 vars t holeMode envPack =
            evalTermFn L.eval (fun _ => []) f.1 vars t envPack := by
          rw [evalTermDynRec_eq_evalTermFn,
            evalTermFn_noRec_indep L.eval (fun _ => holeMode) (fun _ => []) f.1 vars
              envPack t h0]
        rcases hs1.1 with hnil1 | hst1 | ⟨v1, hv1⟩
        · exact False.elim (hne1 (hs1_eq ▸ hnil1))
        · have hb1 : (([false] : Word).head? == some true) = false := rfl
          have hres : evalTermListDynRec L.eval f.1 vars (t :: ts) holeMode envPack = [false] := by
            dsimp only [evalTermListDynRec]
            rw [ht_eq]
            simp only [hst1, hb1, Bool.false_eq_true, ↓reduceIte]
          refine ⟨Or.inl hres, fun _ vs hevl => ?_⟩
          cases hevl with
          | cons ht _ => exact hs1.2.2 hst1 _ ht
        · have hb1 : ((true :: v1).head? == some true) = true := rfl
          rcases ih2.1 with hst2 | ⟨vs2, hlen2, hv2, hev2⟩
          · have hb2 : (([false] : Word).head? == some true) = false := rfl
            have hres : evalTermListDynRec L.eval f.1 vars (t :: ts) holeMode envPack = [false] := by
              dsimp only [evalTermListDynRec]
              rw [ht_eq]
              simp only [hv1, hb1, ↓reduceIte, hst2, hb2, Bool.false_eq_true]
            refine ⟨Or.inl hres, fun _ vs hevl => ?_⟩
            cases hevl with
            | cons _ hts => exact ih2.2 hst2 _ hts
          · have hb2 : ((true :: encodeWordList vs2).head? == some true) = true := rfl
            have hres : evalTermListDynRec L.eval f.1 vars (t :: ts) holeMode envPack =
                true :: encodeWordList (v1 :: vs2) := by
              dsimp only [evalTermListDynRec]
              rw [ht_eq]
              simp only [hv1, hb1, ↓reduceIte, List.tail_cons, hv2, hb2]
              rfl
            exact ⟨Or.inr ⟨v1 :: vs2, by simp [hlen2], hres, .cons (hs1.2.1 v1 hv1) hev2⟩,
              fun h => by rw [hres] at h; cases h⟩
end

mutual
/-- Every `NormOnlyTerm` below rank `O.rank f` satisfies `TermCallsAllowed`. -/
theorem normOnlyTerm_callsAllowed (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (varSafe varBound : Nat → Bool) :
    ∀ t : FOPTerm, NormOnlyTerm P O.rank varSafe varBound (O.rank f) t →
      TermCallsAllowed f.1 (fun g => ∃ hg : g < P.numFuncs, O.rank ⟨g, hg⟩ < O.rank f) t
  | .nil, _ => trivial
  | .var _, _ => trivial
  | .cons0 u, hn => by
      unfold NormOnlyTerm at hn
      exact normOnlyTerm_callsAllowed P O f varSafe varBound u hn
  | .cons1 u, hn => by
      unfold NormOnlyTerm at hn
      exact normOnlyTerm_callsAllowed P O f varSafe varBound u hn
  | .call g args, hn => by
      unfold NormOnlyTerm at hn
      rcases hn with ⟨hg, hrk, _, hargs⟩
      exact ⟨Or.inr ⟨hg, hrk⟩, normOnlyTermList_callsAllowed P O f varSafe varBound args hargs⟩

/-- List-wise helper proving `TermListCallsAllowed` for `NormOnlyTerm` arguments below rank `f`. -/
theorem normOnlyTermList_callsAllowed (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (varSafe varBound : Nat → Bool) :
    ∀ ts : List FOPTerm, (∀ a ∈ ts, NormOnlyTerm P O.rank varSafe varBound (O.rank f) a) →
      TermListCallsAllowed f.1 (fun g => ∃ hg : g < P.numFuncs, O.rank ⟨g, hg⟩ < O.rank f) ts
  | [], _ => trivial
  | a :: as, h =>
      ⟨normOnlyTerm_callsAllowed P O f varSafe varBound a (h a (List.mem_cons_self ..)),
       normOnlyTermList_callsAllowed P O f varSafe varBound as
         (fun b hb => h b (List.mem_cons_of_mem _ hb))⟩
end

mutual
/-- Every `PredicativeTerm` satisfies `TermCallsAllowed`. -/
theorem predicativeTerm_callsAllowed (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (lhs : List FOPPat) :
    ∀ t : FOPTerm,
      PredicativeTerm P f O.rank O.isSafe O.isLinear (O.normIdxs f) lhs t →
      TermCallsAllowed f.1 (fun g => ∃ hg : g < P.numFuncs, O.rank ⟨g, hg⟩ < O.rank f) t
  | .nil, _ => trivial
  | .var _, _ => trivial
  | .cons0 u, hp => predicativeTerm_callsAllowed P O f lhs u hp
  | .cons1 u, hp => predicativeTerm_callsAllowed P O f lhs u hp
  | .call g args, hp => by
      unfold PredicativeTerm at hp
      dsimp only [TermCallsAllowed]
      rcases hp with ⟨hg, hrk, har, hca⟩ | ⟨rfl, har, _, hnorm, hrest⟩
      · exact ⟨Or.inr ⟨hg, hrk⟩,
          predicativeCallArgs_callsAllowed P O f lhs ⟨g, hg⟩ 0 args (by simpa using har) hca⟩
      · refine ⟨Or.inl rfl, ?_⟩
        by_cases hlin : O.isLinear f = true
        · simp only [hlin, ↓reduceIte] at hrest
          exact predicativeTermList_callsAllowed P O f lhs f 0 args hrest
        · simp only [hlin, Bool.false_eq_true, ↓reduceIte] at hrest
          have hargs_simple : ∀ (k : Nat) (a : FOPTerm), args[k]? = some a →
              TermCallsAllowed f.1 (fun g => ∃ hg : g < P.numFuncs, O.rank ⟨g, hg⟩ < O.rank f) a := by
            intro k a ha
            have hlt : k < args.length := (List.getElem?_eq_some_iff.mp ha).1
            have hk : k < P.arity f := by omega
            cases hs : O.isSafe f ⟨k, hk⟩
            · rcases (hnorm ⟨k, hk⟩ hs).2 with hnil | ⟨x, hvar, _⟩
              · rw [hnil] at ha; cases ha; trivial
              · rw [hvar] at ha; cases ha; trivial
            · rcases hrest ⟨k, hk⟩ hs with ⟨y, _, hvar⟩
              rw [hvar] at ha; cases ha; trivial
          clear hnorm hrest hlin
          have hgen : ∀ (m : Nat) (ts : List FOPTerm),
              (∀ (idx : Nat) (a : FOPTerm), ts[idx]? = some a → TermCallsAllowed f.1
                (fun g => ∃ hg : g < P.numFuncs, O.rank ⟨g, hg⟩ < O.rank f) a) →
              TermListCallsAllowed f.1 (fun g => ∃ hg : g < P.numFuncs, O.rank ⟨g, hg⟩ < O.rank f) ts := by
            intro _ ts hts
            induction ts with
            | nil => trivial
            | cons a as ih =>
                exact ⟨hts 0 a rfl, ih fun idx b hb => hts (idx + 1) b hb⟩
          exact hgen 0 args hargs_simple

/-- List-wise `TermCallsAllowed` from `PredicativeCallArgs`. -/
theorem predicativeCallArgs_callsAllowed (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (lhs : List FOPPat) (g : Fin P.numFuncs) :
    ∀ (j : Nat) (as : List FOPTerm), j + as.length = P.arity g →
      PredicativeCallArgs P f O.rank O.isSafe O.isLinear (O.normIdxs f) lhs g j as →
      TermListCallsAllowed f.1 (fun g => ∃ hg : g < P.numFuncs, O.rank ⟨g, hg⟩ < O.rank f) as
  | _, [], _, _ => trivial
  | j, a :: as, hlen, hca => by
      dsimp only [PredicativeCallArgs] at hca
      rcases hca with ⟨ha, has⟩
      have hj : j < P.arity g := by simp only [List.length_cons] at hlen; omega
      refine ⟨?_, predicativeCallArgs_callsAllowed P O f lhs g (j + 1) as
        (by simp only [List.length_cons] at hlen; omega) has⟩
      simp only [hj, ↓reduceDIte] at ha
      cases hs : O.isSafe g ⟨j, hj⟩
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at ha
        exact normOnlyTerm_callsAllowed P O f _ _ a ha
      · simp only [hs, ↓reduceIte] at ha
        exact predicativeTerm_callsAllowed P O f lhs a ha

/-- List-wise `TermCallsAllowed` from `PredicativeTermList`. -/
theorem predicativeTermList_callsAllowed (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (lhs : List FOPPat) (g : Fin P.numFuncs) :
    ∀ (j : Nat) (as : List FOPTerm),
      PredicativeTermList P f O.rank O.isSafe O.isLinear (O.normIdxs f) lhs g j as →
      TermListCallsAllowed f.1 (fun g => ∃ hg : g < P.numFuncs, O.rank ⟨g, hg⟩ < O.rank f) as
  | _, [], _ => trivial
  | j, a :: as, ⟨ha, has⟩ =>
      ⟨predicativeTerm_callsAllowed P O f lhs a ha,
       predicativeTermList_callsAllowed P O f lhs g (j + 1) as has⟩
end

mutual
/-- Base-`(M + 1)` mixed-radix code for lexicographic termination on normal-argument lengths. -/
def lexCode (M : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => a * (M + 1) ^ as.length + lexCode M as
end

/-- Any `M`-bounded list has `lexCode M xs < (M + 1) ^ xs.length`. -/
theorem lexCode_lt_pow (M : Nat) :
    ∀ xs : List Nat, (∀ a ∈ xs, a ≤ M) → lexCode M xs < (M + 1) ^ xs.length
  | [], _ => Nat.zero_lt_one
  | a :: as, h => by
      have ha : a ≤ M := h a (List.mem_cons_self ..)
      have ih := lexCode_lt_pow M as fun b hb => h b (List.mem_cons_of_mem _ hb)
      dsimp only [lexCode, List.length_cons]
      rw [Nat.pow_succ']
      calc a * (M + 1) ^ as.length + lexCode M as
          < a * (M + 1) ^ as.length + (M + 1) ^ as.length := Nat.add_lt_add_left ih _
        _ = (a + 1) * (M + 1) ^ as.length := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ (M + 1) * (M + 1) ^ as.length :=
            Nat.mul_le_mul_right _ (Nat.succ_le_succ ha)

/-- Pointwise `≤` prefix followed by strict `<` strictly decreases `lexCode M`. -/
theorem lexCode_lt_of_le_lt (M : Nat) :
    ∀ {xs ys : List Nat} (hlen : xs.length = ys.length),
      (∀ a ∈ xs, a ≤ M) → (∀ b ∈ ys, b ≤ M) →
      (∃ i : Fin xs.length,
        (∀ t : Fin xs.length, t.1 < i.1 → xs[t.1]'t.2 ≤ ys[t.1]'(hlen ▸ t.2)) ∧
        xs[i.1]'i.2 < ys[i.1]'(hlen ▸ i.2)) →
      lexCode M xs < lexCode M ys
  | [], [], _, _, _, ⟨i, _⟩ => Fin.elim0 i
  | x :: xs, y :: ys, hlen, hbx, hby, ⟨i, hle, hlt⟩ => by
      have hlen' : xs.length = ys.length := Nat.succ.inj hlen
      have hxb : ∀ a ∈ xs, a ≤ M := fun a ha => hbx a (List.mem_cons_of_mem _ ha)
      have hyb : ∀ b ∈ ys, b ≤ M := fun b hb => hby b (List.mem_cons_of_mem _ hb)
      cases i using Fin.cases with
      | zero =>
          have hxy : x < y := hlt
          have ihx := lexCode_lt_pow M xs hxb
          dsimp only [lexCode]
          rw [hlen']
          rw [hlen'] at ihx
          calc x * (M + 1) ^ ys.length + lexCode M xs
              < x * (M + 1) ^ ys.length + (M + 1) ^ ys.length := Nat.add_lt_add_left ihx _
            _ = (x + 1) * (M + 1) ^ ys.length := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ y * (M + 1) ^ ys.length := Nat.mul_le_mul_right _ hxy
            _ ≤ y * (M + 1) ^ ys.length + lexCode M ys := Nat.le_add_right _ _
      | succ i' =>
          have hle0 : x ≤ y := hle ⟨0, Nat.succ_pos _⟩ (Nat.succ_pos _)
          rcases Nat.lt_or_eq_of_le hle0 with hxy | rfl
          · have ihx := lexCode_lt_pow M xs hxb
            dsimp only [lexCode]
            rw [hlen']
            rw [hlen'] at ihx
            calc x * (M + 1) ^ ys.length + lexCode M xs
                < x * (M + 1) ^ ys.length + (M + 1) ^ ys.length := Nat.add_lt_add_left ihx _
              _ = (x + 1) * (M + 1) ^ ys.length := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ y * (M + 1) ^ ys.length := Nat.mul_le_mul_right _ hxy
              _ ≤ y * (M + 1) ^ ys.length + lexCode M ys := Nat.le_add_right _ _
          · dsimp only [lexCode]
            rw [hlen']
            apply Nat.add_lt_add_left
            exact lexCode_lt_of_le_lt M hlen' hxb hyb
              ⟨i', (fun t ht => hle t.succ (Nat.succ_lt_succ ht)), hlt⟩

/-- Extract the normal-argument length list along `O.normIdxs f`. -/
def normLengths (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (vs : List Word) : List Nat :=
  (O.normIdxs f).map fun p => (vs.getD p []).length

/-- A normal LHS variable (`varIsSafeInLHS = false`) in a linear pattern list belongs to some
normal pattern position `j` (`O.isSafe f j = false`). -/
theorem varIsSafeInLHS_false_implies_norm_idx (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) {lhs : List FOPPat} {x : Nat} (hlen : lhs.length = P.arity f)
    (hbound : varBoundInLHS lhs x = true)
    (hnsafe : varIsSafeInLHS lhs
      (fun j => if hj : j < P.arity f then O.isSafe f ⟨j, hj⟩ else true) x = false) :
    ∃ j : Fin (P.arity f), O.isSafe f j = false ∧ lhs[j.1].hasVar x = true := by
  have haux : ∀ (ps : List FOPPat) (k : Nat),
      ps.length + k = P.arity f →
      (∀ idx : Nat, ps[idx]? = lhs[idx + k]?) →
      ps.any (fun p => p.hasVar x) = true →
      varIsSafeAux (fun j => if hj : j < P.arity f then O.isSafe f ⟨j, hj⟩ else true) k x ps = false →
      ∃ j : Fin (P.arity f), O.isSafe f j = false ∧ lhs[j.1].hasVar x = true := by
    intro ps k hk hget hany hsf
    induction ps generalizing k with
    | nil => simp at hany
    | cons p ps ih =>
        dsimp only [varIsSafeAux] at hsf
        by_cases hhas : p.hasVar x = true
        · simp only [hhas, ↓reduceIte] at hsf
          have hklt : k < P.arity f := by simp only [List.length_cons] at hk; omega
          simp only [hklt, ↓reduceDIte] at hsf
          refine ⟨⟨k, hklt⟩, hsf, ?_⟩
          have heq := hget 0
          rw [Nat.zero_add, List.getElem?_cons_zero,
            List.getElem?_eq_getElem (by rw [hlen]; exact hklt), Option.some.injEq] at heq
          simpa [heq] using hhas
        · have hhasf : p.hasVar x = false := Bool.eq_false_iff.mpr hhas
          simp only [hhas, Bool.false_eq_true, ↓reduceIte] at hsf
          simp only [List.any_cons, hhasf, Bool.false_or] at hany
          exact ih (k + 1) (by simp only [List.length_cons] at hk; omega)
            (fun idx => by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hget (idx + 1))
            hany hsf
  exact haux lhs 0 (by simpa using hlen) (fun idx => by simp) hbound hnsafe

/-- Any rule step matching `vs` whose recursive call satisfies `DecLex` and normal subpattern
purity keeps `maxNormVec ≤ M` and strictly decreases `lexCode M (normLengths ...)`. -/
theorem decLex_step (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    {r : FOPRule} {vs vs' : List Word} {σ : Nat → Word} {recArgs : List FOPTerm} {M : Nat}
    (hlen : r.lhs.length = P.arity f)
    (hvs_len : vs.length = P.arity f)
    (hvs_sound : vs = r.lhs.map (evalPatWord σ))
    (hM : maxNormVec P O f vs ≤ M)
    (har : recArgs.length = P.arity f)
    (hdec : DecLex r.lhs (O.normIdxs f) recArgs)
    (hnorm_args : ∀ i : Fin (P.arity f), O.isSafe f i = false →
      i.1 ∈ O.normIdxs f ∧
      (recArgs[i.1]? = some .nil ∨
        ∃ x : Nat, recArgs[i.1]? = some (.var x) ∧ varBoundInLHS r.lhs x = true ∧
          varIsSafeInLHS r.lhs
            (fun j => if hj : j < P.arity f then O.isSafe f ⟨j, hj⟩ else true) x = false))
    (hev_args : EvalFOPList P recArgs σ vs') :
    vs'.length = P.arity f ∧
    maxNormVec P O f vs' ≤ maxNormVec P O f vs ∧
    lexCode M (normLengths P O f vs') < lexCode M (normLengths P O f vs) := by
  have hvs'_len : vs'.length = P.arity f := by
    rw [evalFOPList_length hev_args, har]
  have heval_i : ∀ (p : Nat) (t : FOPTerm), p < recArgs.length → recArgs[p]? = some t →
      EvalFOP P t σ (vs'.getD p []) := by
    have hgen : ∀ (ts : List FOPTerm) (ws : List Word) (p : Nat) (t : FOPTerm),
        EvalFOPList P ts σ ws → p < ts.length → ts[p]? = some t →
        EvalFOP P t σ (ws.getD p []) := by
      intro ts
      induction ts with
      | nil => intro _ _ _ _ hp _; cases hp
      | cons a as ih =>
          intro ws p t hev hp ht
          cases hev with
          | cons ha has =>
              cases p with
              | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at ht
                  subst ht; exact ha
              | succ p' =>
                  exact ih _ p' t has (by simp only [List.length_cons] at hp; omega) ht
    exact fun p t hp ht => hgen recArgs vs' p t hev_args hp ht
  have hnil_eq : ∀ {w : Word}, EvalFOP P .nil σ w → w = [] := by
    intro w hw; cases hw; rfl
  have hvar_eq : ∀ {x : Nat} {w : Word}, EvalFOP P (.var x) σ w → w = σ x := by
    intro x w hw; cases hw; rfl
  have hnorm_le : ∀ i : Fin (P.arity f), O.isSafe f i = false →
      (vs'.getD i.1 []).length ≤ maxNormVec P O f vs := by
    intro i hi
    rcases (hnorm_args i hi).2 with hnil | ⟨x, hvar, hbd, hns⟩
    · have hi_lt : i.1 < recArgs.length := by rw [har]; exact i.2
      rw [hnil_eq (heval_i i.1 .nil hi_lt hnil)]; simp
    · have hi_lt : i.1 < recArgs.length := by rw [har]; exact i.2
      rw [hvar_eq (heval_i i.1 (.var x) hi_lt hvar)]
      obtain ⟨j, hjS, hjHas⟩ := varIsSafeInLHS_false_implies_norm_idx P O f hlen hbd hns
      have hj_lt : j.1 < vs.length := by rw [hvs_len]; exact j.2
      have hj_lhs : j.1 < r.lhs.length := by rw [hlen]; exact j.2
      have hpat_eq : vs.getD j.1 [] = evalPatWord σ r.lhs[j.1] := by
        have hm := congrArg (fun l => l[j.1]?) hvs_sound
        rw [List.getElem?_eq_getElem hj_lt, List.getElem?_map,
          List.getElem?_eq_getElem hj_lhs, Option.map_some] at hm
        simp [List.getD, List.getElem?_eq_getElem hj_lt, Option.some.inj hm]
      have h1 := len_le_evalPatWord_of_hasVar σ hjHas
      rw [← hpat_eq] at h1
      exact Nat.le_trans h1 (norm_arg_le_maxNormVec O f vs j hjS)
  have hmax' : maxNormVec P O f vs' ≤ maxNormVec P O f vs := maxNormVec_le O f vs' _ hnorm_le
  refine ⟨hvs'_len, hmax', ?_⟩
  rcases hdec with ⟨idx, hle_pref, hlt_at⟩
  apply lexCode_lt_of_le_lt M (by simp [normLengths])
  · intro a ha
    simp only [normLengths, List.mem_map] at ha
    rcases ha with ⟨p, hp, rfl⟩
    obtain ⟨hp_lt, hpS⟩ := (O.normIdxs_wf f p).mp hp
    exact Nat.le_trans (hnorm_le ⟨p, hp_lt⟩ hpS) hM
  · intro b hb
    simp only [normLengths, List.mem_map] at hb
    rcases hb with ⟨p, hp, rfl⟩
    obtain ⟨hp_lt, hpS⟩ := (O.normIdxs_wf f p).mp hp
    exact Nat.le_trans (norm_arg_le_maxNormVec O f vs ⟨p, hp_lt⟩ hpS) hM
  · refine ⟨⟨idx.1, by simp [normLengths]⟩, ?_, ?_⟩
    · intro t ht
      have ht' : t.1 < (O.normIdxs f).length := Nat.lt_of_lt_of_eq t.2 (by simp [normLengths])
      let xs := O.normIdxs f
      let p := xs[t.1]
      have hp_mem : p ∈ O.normIdxs f := List.getElem_mem ht'
      obtain ⟨hp_lt, _⟩ := (O.normIdxs_wf f p).mp hp_mem
      have hpre := hle_pref ⟨t.1, ht'⟩ ht
      let nl1 := normLengths P O f vs'
      let nl2 := normLengths P O f vs
      have hlen2 : t.1 < nl2.length := by simp [nl2, normLengths]; exact ht'
      have hl1 : nl1[t.1]'t.2 = (vs'.getD p []).length := by
        simp [nl1, normLengths, p, xs]
      have hl2 : nl2[t.1]'hlen2 = (vs.getD p []).length := by
        simp [nl2, normLengths, p, xs]
      change nl1[t.1]'t.2 ≤ nl2[t.1]'hlen2
      rw [hl1, hl2]
      rcases hpre with hnil | ⟨x, hvar, hhas⟩
      · rw [hnil_eq (heval_i p .nil (by rw [har]; exact hp_lt) hnil)]; simp
      · rw [hvar_eq (heval_i p (.var x) (by rw [har]; exact hp_lt) hvar)]
        have hpat_eq : vs.getD p [] = evalPatWord σ (r.lhs[p]'(by rw [hlen]; exact hp_lt)) := by
          have hm := congrArg (fun l => l[p]?) hvs_sound
          rw [List.getElem?_eq_getElem (by rw [hvs_len]; exact hp_lt), List.getElem?_map,
            List.getElem?_eq_getElem (by rw [hlen]; exact hp_lt), Option.map_some] at hm
          simp [List.getD, List.getElem?_eq_getElem (by rw [hvs_len]; exact hp_lt), Option.some.inj hm]
        have hhas' : (r.lhs[p]'(by rw [hlen]; exact hp_lt)).hasVar x = true := by
          simpa [p, xs, List.getElem?_eq_getElem (by rw [hlen]; exact hp_lt)] using hhas
        rw [hpat_eq]
        exact len_le_evalPatWord_of_hasVar σ hhas'
    · let xs := O.normIdxs f
      let p := xs[idx.1]
      have hp_mem : p ∈ O.normIdxs f := List.getElem_mem idx.2
      obtain ⟨hp_lt, _⟩ := (O.normIdxs_wf f p).mp hp_mem
      let nl1 := normLengths P O f vs'
      let nl2 := normLengths P O f vs
      have hlen1 : idx.1 < nl1.length := by simp [nl1, normLengths]
      have hlen2 : idx.1 < nl2.length := by simp [nl2, normLengths]
      have hl1 : nl1[idx.1]'hlen1 = (vs'.getD p []).length := by
        simp [nl1, normLengths, p, xs]
      have hl2 : nl2[idx.1]'hlen2 = (vs.getD p []).length := by
        simp [nl2, normLengths, p, xs]
      change nl1[idx.1]'hlen1 < nl2[idx.1]'hlen2
      rw [hl1, hl2]
      have hpat_eq : vs.getD p [] = evalPatWord σ (r.lhs[p]'(by rw [hlen]; exact hp_lt)) := by
        have hm := congrArg (fun l => l[p]?) hvs_sound
        rw [List.getElem?_eq_getElem (by rw [hvs_len]; exact hp_lt), List.getElem?_map,
          List.getElem?_eq_getElem (by rw [hlen]; exact hp_lt), Option.map_some] at hm
        simp [List.getD, List.getElem?_eq_getElem (by rw [hvs_len]; exact hp_lt), Option.some.inj hm]
      rcases hlt_at with ⟨hnil, hcons⟩ | ⟨x, hvar, hsub⟩
      · rw [hnil_eq (heval_i p .nil (by rw [har]; exact hp_lt) hnil)]
        have hcons' : (r.lhs[p]'(by rw [hlen]; exact hp_lt)).isCons = true := by
          simpa [p, xs, List.getElem?_eq_getElem (by rw [hlen]; exact hp_lt)] using hcons
        rw [hpat_eq]
        exact evalPatWord_pos_of_isCons σ hcons'
      · rw [hvar_eq (heval_i p (.var x) (by rw [har]; exact hp_lt) hvar)]
        have hsub' : (r.lhs[p]'(by rw [hlen]; exact hp_lt)).strictVarSubPat x = true := by
          simpa [p, xs, List.getElem?_eq_getElem (by rw [hlen]; exact hp_lt)] using hsub
        rw [hpat_eq]
        exact len_lt_evalPatWord_of_strictVarSubPat σ hsub'

/-! ### Linear Stack Machine (`O.isLinear f = true`) inside `CorePolyTimeFn` -/

/-- Unary sum of normal-input lengths plus `1` (`|u_{i_0}| + ... + 1`), independent of safe args. -/
def sumNormWord (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs) (u : Word) :
    Word :=
  (O.normIdxs f).foldl (fun acc i => acc ++ nthWord i u) [true]

/-- `CorePolyTimeFn` closure for `sumNormWord`. -/
theorem core_sumNormWord (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs) :
    CorePolyTimeFn (sumNormWord P O f) := by
  change CorePolyTimeFn (fun u => (O.normIdxs f).foldl (fun acc i => acc ++ nthWord i u) [true])
  have hgen : ∀ (xs : List Nat) (g : Word → Word), CorePolyTimeFn g →
      CorePolyTimeFn (fun u => xs.foldl (fun acc i => acc ++ nthWord i u) (g u)) := by
    intro xs g hg
    induction xs generalizing g with
    | nil => exact hg
    | cons i is ih =>
        exact ih (fun u => g u ++ nthWord i u) (core_append hg (core_nthWord i core_id))
  exact hgen (O.normIdxs f) (fun _ => [true]) (core_const [true])

/-- Exact length formula for `sumNormWord` on `encodeWordList vs`. -/
theorem sumNormWord_length (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (vs : List Word) :
    (sumNormWord P O f (encodeWordList vs)).length =
      (O.normIdxs f).foldl (fun acc i => acc + (vs.getD i []).length) 1 := by
  dsimp only [sumNormWord]
  have hgen : ∀ (xs : List Nat) (a : Word),
      (xs.foldl (fun acc i => acc ++ nthWord i (encodeWordList vs)) a).length =
      xs.foldl (fun acc i => acc + (vs.getD i []).length) a.length := by
    intro xs a
    induction xs generalizing a with
    | nil => rfl
    | cons i is ih =>
        dsimp only [List.foldl_cons]
        rw [ih (a ++ nthWord i (encodeWordList vs)), List.length_append, nthWord_encodeWordList]
  simpa using hgen (O.normIdxs f) [true]

/-- `sumNormWord` length dominates `maxNormVec P O f vs + 1` and is bounded by
`((O.normIdxs f).length + 1) * (maxNormVec P O f vs + 1)`. -/
theorem sumNormWord_bounds (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (vs : List Word) :
    maxNormVec P O f vs + 1 ≤ (sumNormWord P O f (encodeWordList vs)).length ∧
    (sumNormWord P O f (encodeWordList vs)).length ≤
      ((O.normIdxs f).length + 1) * (maxNormVec P O f vs + 1) := by
  rw [sumNormWord_length]
  have hfold_eq : ∀ (xs : List Nat) (a : Nat),
      xs.foldl (fun acc i => acc + (vs.getD i []).length) a =
      a + xs.foldl (fun acc i => acc + (vs.getD i []).length) 0 := by
    intro xs a
    induction xs generalizing a with
    | nil => simp
    | cons i is ih =>
        dsimp only [List.foldl_cons]
        rw [ih (a + (vs.getD i []).length), ih (0 + (vs.getD i []).length)]
        omega
  have hle_sum : ∀ (xs : List Nat) (p : Nat), p ∈ xs →
      (vs.getD p []).length ≤ xs.foldl (fun acc i => acc + (vs.getD i []).length) 0 := by
    intro xs p hp
    induction xs with
    | nil => cases hp
    | cons i is ih =>
        dsimp only [List.foldl_cons]
        rw [hfold_eq is, Nat.zero_add]
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact Nat.le_add_right _ _
        · exact Nat.le_trans (ih hmem) (Nat.le_add_left _ _)
  have hsum_le : ∀ xs : List Nat, (∀ p ∈ xs, (vs.getD p []).length ≤ maxNormVec P O f vs) →
      xs.foldl (fun acc i => acc + (vs.getD i []).length) 0 ≤ xs.length * maxNormVec P O f vs := by
    intro xs hb
    induction xs with
    | nil => simp
    | cons i is ih =>
        dsimp only [List.foldl_cons, List.length_cons]
        rw [hfold_eq is, Nat.zero_add, Nat.succ_mul, Nat.add_comm (is.length * _)]
        exact Nat.add_le_add (hb i (List.mem_cons_self ..))
          (ih fun q hq => hb q (List.mem_cons_of_mem _ hq))
  constructor
  · have hmx : maxNormVec P O f vs ≤
        (O.normIdxs f).foldl (fun acc i => acc + (vs.getD i []).length) 0 := by
      apply maxNormVec_le
      intro i hi
      exact hle_sum (O.normIdxs f) i.1 ((O.normIdxs_wf f i.1).mpr ⟨i.2, hi⟩)
    rw [hfold_eq]; omega
  · have hsum := hsum_le (O.normIdxs f) fun p hp => by
      obtain ⟨hp_lt, hpS⟩ := (O.normIdxs_wf f p).mp hp
      exact norm_arg_le_maxNormVec O f vs ⟨p, hp_lt⟩ hpS
    rw [hfold_eq, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega

/-- Unary power clock `List.replicate (f u).length ^ m` in `CorePolyTimeFn`. -/
def powUnaryWord (f : Word → Word) : Nat → Word → Word
  | 0, _ => [true]
  | m + 1, u => List.replicate ((powUnaryWord f m u).length * (f u).length) true

/-- `CorePolyTimeFn` closure for `powUnaryWord`. -/
theorem core_powUnaryWord {f : Word → Word} (hf : CorePolyTimeFn f) :
    ∀ m : Nat, CorePolyTimeFn (powUnaryWord f m)
  | 0 => core_const [true]
  | m + 1 => core_unaryLenMul (core_powUnaryWord hf m) hf

/-- Length formula `(powUnaryWord f m u).length = (f u).length ^ m`. -/
theorem powUnaryWord_length (f : Word → Word) (u : Word) :
    ∀ m : Nat, (powUnaryWord f m u).length = (f u).length ^ m
  | 0 => by simp [powUnaryWord]
  | m + 1 => by simp [powUnaryWord, powUnaryWord_length f u m, Nat.pow_succ]

/-- Unary fuel clock of length `5 * (sumNormWord P O f u).length ^ (O.normIdxs f).length`
strictly exceeding `2 * (M + 1)^m + 3`, depending solely on normal inputs. -/
def linearClockWord (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (u : Word) : Word :=
  let b := powUnaryWord (sumNormWord P O f) (O.normIdxs f).length u
  b ++ b ++ b ++ b ++ b

/-- `CorePolyTimeFn` closure for `linearClockWord`. -/
theorem core_linearClockWord (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs) :
    CorePolyTimeFn (linearClockWord P O f) := by
  let hb := core_powUnaryWord (core_sumNormWord P O f) (O.normIdxs f).length
  exact core_append (core_append (core_append (core_append hb hb) hb) hb) hb

/-- Length of `linearClockWord` equals `5 * (sumNormWord P O f u).length ^ m`. -/
theorem linearClockWord_length (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (u : Word) :
    (linearClockWord P O f u).length =
      5 * (sumNormWord P O f u).length ^ (O.normIdxs f).length := by
  dsimp only [linearClockWord]
  simp only [List.length_append, powUnaryWord_length]
  omega

/-- Descending step dispatching over ordered rewrite rules `rs` for linear symbol `f`. -/
def pushDispatch (P : FOPProgram) (f : Fin P.numFuncs) (lower : Nat → Word → Word)
    (idx : Nat) : List FOPRule → Word → Word → Word
  | [], _, _ => pairWord [false] (pairWord [] [])
  | r :: rest, cur, stk =>
      if checkPatsAt r.lhs 0 cur then
        let vars := FOPPat.listVars r.lhs
        let envPack := extractVarsPack r.lhs vars cur
        if recCallCount f.1 r.rhs == 0 then
          let res := evalTermFn lower (fun _ => [false]) f.1 vars r.rhs envPack
          if res.head? == some true then pairWord res (pairWord [] stk)
          else pairWord [false] (pairWord [] [])
        else
          let recArgs := findRecArgs f.1 r.rhs
          let rArgs := evalTermListFn lower (fun _ => [false]) f.1 vars recArgs envPack
          if rArgs.head? == some true then
            let frame := pairWord (List.replicate idx true) envPack
            pairWord [] (pairWord rArgs.tail (pairWord frame stk))
          else pairWord [false] (pairWord [] [])
      else pushDispatch P f lower (idx + 1) rest cur stk

/-- Ascending step dispatching on saved rule tag `tag` to unwind `r.rhs` via `evalTermDynRec`. -/
def popDispatch (P : FOPProgram) (f : Fin P.numFuncs) (lower : Nat → Word → Word) :
    List FOPRule → Word → Word → Word → Word
  | [], _, _, _ => [false]
  | r :: rest, tag, envPack, holeMode =>
      if tag.isEmpty then
        evalTermDynRec lower f.1 (FOPPat.listVars r.lhs) r.rhs holeMode envPack
      else popDispatch P f lower rest tag.tail envPack holeMode

/-- Single transition step of the linear bounded-stack evaluator (`st = pairWord mode (pairWord cur stk)`). -/
def linearStep (P : FOPProgram) (f : Fin P.numFuncs) (lower : Nat → Word → Word)
    (st : Word) : Word :=
  let mode := fstWord st
  let cur := fstWord (sndWord st)
  let stk := sndWord (sndWord st)
  if mode.head? == some true then
    if stk.isEmpty then st
    else
      let topFrame := fstWord stk
      let restStk := sndWord stk
      let res := popDispatch P f lower (P.rules f) (fstWord topFrame) (sndWord topFrame) mode
      if res.head? == some true then pairWord res (pairWord [] restStk)
      else pairWord [false] (pairWord [] [])
  else if mode.head? == some false then st
  else pushDispatch P f lower 0 (P.rules f) cur stk

/-- `CorePolyTimeFn` closure for `pushDispatch`. -/
theorem core_pushDispatch (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (L : LowerSpec P O (O.rank f)) (hlin : O.isLinear f = true) (idx : Nat) :
    ∀ (rs : List FOPRule), (∀ r ∈ rs, r ∈ P.rules f) →
    ∀ {curFn stkFn : Word → Word}, CorePolyTimeFn curFn → CorePolyTimeFn stkFn →
    CorePolyTimeFn (fun u => pushDispatch P f L.eval idx rs (curFn u) (stkFn u)) := by
  intro rs hrs
  induction rs generalizing idx with
  | nil =>
      intro curFn stkFn _ _
      exact core_const (pairWord [false] (pairWord [] []))
  | cons r rest ih =>
      intro curFn stkFn hcur hstk
      have hr : r ∈ P.rules f := hrs r (List.mem_cons_self ..)
      have hrest : ∀ r' ∈ rest, r' ∈ P.rules f := fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')
      have hwf := P.rules_wf f r hr
      have hpred := (O.rule_predicative f r hr).1
      have hle1 := (O.rule_predicative f r hr).2 hlin
      have hcalls := predicativeTerm_callsAllowed P O f r.lhs r.rhs hpred
      dsimp only [pushDispatch]
      have henv := core_extractVarsPack r.lhs (FOPPat.listVars r.lhs) hcur
      apply core_iteB (core_checkPatsAt r.lhs 0 hcur)
      · by_cases hrc : recCallCount f.1 r.rhs == 0
        · simp only [hrc, ↓reduceIte]
          have heval := core_evalTermFn L.eval (fun _ => [false]) f.1 (FOPPat.listVars r.lhs)
            (fun g => ∃ hg : g < P.numFuncs, O.rank ⟨g, hg⟩ < O.rank f)
            (fun g ⟨hg, hrk⟩ => L.eval_core ⟨g, hg⟩ hrk) (core_const [false]) r.rhs henv hcalls
          exact core_iteB (core_headBit_eq_true heval)
            (core_pair heval (core_pair (core_const []) hstk))
            (core_const (pairWord [false] (pairWord [] [])))
        · simp only [hrc, Bool.false_eq_true, ↓reduceIte]
          have hrc0 : recCallCount f.1 r.rhs ≠ 0 := by simpa using hrc
          have hrc1 : recCallCount f.1 r.rhs = 1 := by omega
          have hfprops := findRecArgs_props P O f r.lhs r.rhs hrc1 hwf.2.2 hcalls hpred
          have hevalA := core_evalTermListFn L.eval (fun _ => [false]) f.1 (FOPPat.listVars r.lhs)
            (fun g => ∃ hg : g < P.numFuncs, O.rank ⟨g, hg⟩ < O.rank f)
            (fun g ⟨hg, hrk⟩ => L.eval_core ⟨g, hg⟩ hrk) (core_const [false])
            (findRecArgs f.1 r.rhs) henv hfprops.2.2.2.1
          exact core_iteB (core_headBit_eq_true hevalA)
            (core_pair (core_const [])
              (core_pair (core_tailW_of hevalA)
                (core_pair (core_pair (core_const (List.replicate idx true)) henv) hstk)))
            (core_const (pairWord [false] (pairWord [] [])))
      · exact ih (idx + 1) hrest hcur hstk

/-- `CorePolyTimeFn` closure for `popDispatch`. -/
theorem core_popDispatch (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (L : LowerSpec P O (O.rank f)) :
    ∀ (rs : List FOPRule), (∀ r ∈ rs, r ∈ P.rules f) →
    ∀ {tagFn envFn holeFn : Word → Word},
    CorePolyTimeFn tagFn → CorePolyTimeFn envFn → CorePolyTimeFn holeFn →
    CorePolyTimeFn (fun u => popDispatch P f L.eval rs (tagFn u) (envFn u) (holeFn u)) := by
  intro rs hrs
  induction rs with
  | nil =>
      intro tagFn envFn holeFn _ _ _
      exact core_const [false]
  | cons r rest ih =>
      intro tagFn envFn holeFn htag henv hhole
      have hr : r ∈ P.rules f := hrs r (List.mem_cons_self ..)
      have hrest : ∀ r' ∈ rest, r' ∈ P.rules f := fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')
      have hcalls := predicativeTerm_callsAllowed P O f r.lhs r.rhs (O.rule_predicative f r hr).1
      dsimp only [popDispatch]
      exact core_iteB (core_isNil_of htag)
        (core_evalTermDynRec L.eval f.1 (FOPPat.listVars r.lhs)
          (fun g => ∃ hg : g < P.numFuncs, O.rank ⟨g, hg⟩ < O.rank f)
          (fun g ⟨hg, hrk⟩ => L.eval_core ⟨g, hg⟩ hrk) r.rhs hhole henv hcalls)
        (ih hrest (core_tailW_of htag) henv hhole)

/-- `CorePolyTimeFn` closure for `linearStep`. -/
theorem core_linearStep (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (L : LowerSpec P O (O.rank f)) (hlin : O.isLinear f = true)
    {stFn : Word → Word} (hst : CorePolyTimeFn stFn) :
    CorePolyTimeFn (fun u => linearStep P f L.eval (stFn u)) := by
  dsimp only [linearStep]
  have hmode := core_fst_of hst
  have hsnd := core_snd_of hst
  have hcur := core_fst_of hsnd
  have hstk := core_snd_of hsnd
  have htop := core_fst_of hstk
  have hrest := core_snd_of hstk
  have hpop := core_popDispatch P O f L (P.rules f) (fun _ h => h)
    (core_fst_of htop) (core_snd_of htop) hmode
  have hpush := core_pushDispatch P O f L hlin 0 (P.rules f) (fun _ h => h) hcur hstk
  exact core_iteB (core_headBit_eq_true hmode)
    (core_iteB (core_isNil_of hstk) hst
      (core_iteB (core_headBit_eq_true hpop)
        (core_pair hpop (core_pair (core_const []) hrest))
        (core_const (pairWord [false] (pairWord [] [])))))
    (core_iteB (core_isHeadFalse hmode) hst hpush)

/-- `EvalFOP` on `vs.map wordToTerm` determines the value list to be `vs`. -/
theorem evalFOPList_map_wordToTerm_eq {P : FOPProgram} {ρ : Nat → Word} {vs vs' : List Word}
    (h : EvalFOPList P (vs.map wordToTerm) ρ vs') : vs' = vs :=
  evalFOPList_det h (evalFOPList_map_wordToTerm P ρ vs)

/-- Exact characterization of `EvalFOP P (.call f.1 (vs.map wordToTerm)) ρ v` via `findRule`. -/
theorem evalFOP_call_wordToTerm_iff {P : FOPProgram} {f : Fin P.numFuncs} {vs : List Word}
    {ρ : Nat → Word} {v : Word} :
    EvalFOP P (.call f.1 (vs.map wordToTerm)) ρ v ↔
      ∃ r σ, findRule (P.rules f) vs = some (r, σ) ∧ EvalFOP P r.rhs σ v := by
  constructor
  · intro hev
    cases hev with
    | call _ hargs hfind hrhs =>
        have hvs := evalFOPList_map_wordToTerm_eq hargs
        rw [hvs] at hfind
        exact ⟨_, _, hfind, hrhs⟩
  · rintro ⟨r, σ, hfind, hrhs⟩
    exact .call f.2 (evalFOPList_map_wordToTerm P ρ vs) hfind hrhs

/-- `findRule` yields `none` iff no rule in `rs` has `checkPats r.lhs vs = true`. -/
theorem findRule_none_iff_forall_checkPats {vs : List Word} :
    ∀ {rs : List FOPRule},
      findRule rs vs = none ↔ ∀ r ∈ rs, checkPats r.lhs vs = false
  | [] => by simp [findRule]
  | r :: rs => by
      dsimp only [findRule]
      cases hm : matchPats r.lhs vs [] with
      | some acc =>
          have hc : checkPats r.lhs vs = true :=
            (checkPats_iff_matchPats r.lhs vs []).mpr ⟨acc, hm⟩
          constructor
          · intro h; cases h
          · intro hall
            have h1 := hall r (List.mem_cons_self ..)
            rw [hc] at h1; cases h1
      | none =>
          have hnc : checkPats r.lhs vs = false := Bool.eq_false_iff.mpr fun hc => by
            obtain ⟨acc, hm'⟩ := (checkPats_iff_matchPats r.lhs vs []).mp hc
            rw [hm] at hm'; cases hm'
          constructor
          · intro h r' hr'
            rcases List.mem_cons.mp hr' with rfl | hmem
            · exact hnc
            · exact (findRule_none_iff_forall_checkPats.mp h) r' hmem
          · intro hall
            exact findRule_none_iff_forall_checkPats.mpr fun r' hr' =>
              hall r' (List.mem_cons_of_mem _ hr')

/-- List-wise membership-bound version of `evalTermListFn` with `recFn = fun _ => [false]`:
every emitted element comes from evaluating one term in `ts`. -/
theorem evalTermListFn_mem_of_noRec (lower : Nat → Word → Word) (fIdx : Nat) (vars : List Nat)
    (envPack : Word) :
    ∀ (ts : List FOPTerm) (rest : Word),
      evalTermListFn lower (fun _ => [false]) fIdx vars ts envPack = true :: rest →
      ∃ vs, vs.length = ts.length ∧ rest = encodeWordList vs ∧
        ∀ v ∈ vs, ∃ a ∈ ts, evalTermFn lower (fun _ => [false]) fIdx vars a envPack = true :: v
  | [], rest, h => by
      cases h
      exact ⟨[], rfl, rfl, fun _ hv => by cases hv⟩
  | t :: ts, rest, h => by
      dsimp only [evalTermListFn] at h
      cases ht : evalTermFn lower (fun _ => [false]) fIdx vars t envPack with
      | nil =>
          have hb : (([] : Word).head? == some true) = false := rfl
          simp only [ht, hb, Bool.false_eq_true, ↓reduceIte] at h
          cases h
      | cons b1 bs1 =>
          cases b1 with
          | false =>
              have hb : ((false :: bs1).head? == some true) = false := rfl
              simp only [ht, hb, Bool.false_eq_true, ↓reduceIte] at h
              cases h
          | true =>
              cases hts : evalTermListFn lower (fun _ => [false]) fIdx vars ts envPack with
              | nil =>
                  have hb1 : ((true :: bs1).head? == some true) = true := rfl
                  have hb2 : (([] : Word).head? == some true) = false := rfl
                  simp only [ht, hts, hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h
                  cases h
              | cons b2 bs2 =>
                  cases b2 with
                  | false =>
                      have hb1 : ((true :: bs1).head? == some true) = true := rfl
                      have hb2 : ((false :: bs2).head? == some true) = false := rfl
                      simp only [ht, hts, hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h
                      cases h
                  | true =>
                      have hb1 : ((true :: bs1).head? == some true) = true := rfl
                      have hb2 : ((true :: bs2).head? == some true) = true := rfl
                      simp only [ht, hts, hb1, hb2, ↓reduceIte, List.tail_cons,
                        List.cons.injEq, true_and] at h
                      subst h
                      obtain ⟨vs, hlen, rfl, hmem⟩ :=
                        evalTermListFn_mem_of_noRec lower fIdx vars envPack ts bs2 hts
                      refine ⟨bs1 :: vs, by simp [hlen], rfl, fun v hv => ?_⟩
                      rcases List.mem_cons.mp hv with rfl | hv'
                      · exact ⟨t, List.mem_cons_self .., ht⟩
                      · obtain ⟨a, ha, ha_ev⟩ := hmem v hv'
                        exact ⟨a, List.mem_cons_of_mem _ ha, ha_ev⟩

/-- Canonical `k`-tuple constructor extracting `k` words via `nthWord` from arbitrary input `u`.
Preserves `encodeWordList vs` whenever `vs.length = k`, and ensures `canonArgs k i u` is always
a valid `encodeWordList` whose components have length at most `u.length`. -/
def canonArgs : Nat → Nat → Word → Word
  | 0, _, _ => []
  | k + 1, i, u => pairWord (nthWord i u) (canonArgs k (i + 1) u)

/-- `CorePolyTimeFn` closure for `canonArgs k i`. -/
theorem core_canonArgs : ∀ k i : Nat, CorePolyTimeFn (canonArgs k i)
  | 0, _ => core_const []
  | k + 1, i => core_pair (core_nthWord i core_id) (core_canonArgs k (i + 1))

/-- Projecting `nthWord` never increases word length. -/
theorem nthWord_length_le : ∀ (i : Nat) (u : Word), (nthWord i u).length ≤ u.length
  | 0, u => fstWord_length_le u
  | i + 1, u => Nat.le_trans (nthWord_length_le i (sndWord u)) (sndWord_length_le u)

/-- Explicit `encodeWordList` representation of `canonArgs k i u`. -/
theorem canonArgs_eq_encodeWordList : ∀ (k i : Nat) (u : Word),
    canonArgs k i u = encodeWordList ((List.range' i k).map fun j => nthWord j u)
  | 0, _, _ => rfl
  | k + 1, i, u => by
      simp only [canonArgs, List.range'_succ, List.map_cons, encodeWordList]
      exact congrArg (pairWord (nthWord i u)) (canonArgs_eq_encodeWordList k (i + 1) u)

/-- On valid `encodeWordList vs` (`i + k = vs.length`), `canonArgs k i` equals `encodeWordList (vs.drop i)`. -/
theorem canonArgs_encodeWordList : ∀ (k i : Nat) (vs : List Word),
    i + k = vs.length → canonArgs k i (encodeWordList vs) = encodeWordList (vs.drop i)
  | 0, i, vs, h => by
      have hge : vs.length ≤ i := by omega
      simp [canonArgs, List.drop_of_length_le hge, encodeWordList]
  | k + 1, i, vs, h => by
      have hi : i < vs.length := by omega
      rw [List.drop_eq_getElem_cons hi]
      simp only [canonArgs, encodeWordList, nthWord_encodeWordList, List.getD,
        List.getElem?_eq_getElem hi, Option.getD_some]
      exact congrArg (pairWord vs[i]) (canonArgs_encodeWordList k (i + 1) vs (by omega))

/-- Every `extractPatsVarAt` extraction has length bounded by `max` component length in `vs`. -/
theorem extractPatsVarAt_len_le (x B : Nat) :
    ∀ (ps : List FOPPat) (idx : Nat) (vs : List Word),
      (∀ w ∈ vs, w.length ≤ B) →
      (extractPatsVarAt x ps idx (encodeWordList vs)).length ≤ B
  | [], _, _, _ => Nat.zero_le _
  | p :: ps, idx, vs, hB => by
      dsimp only [extractPatsVarAt]
      split
      · have hnth : (nthWord idx (encodeWordList vs)).length ≤ B := by
          rw [nthWord_encodeWordList]
          cases h : vs[idx]? with
          | none => simp [List.getD, h]
          | some w =>
              have hw : w ∈ vs := List.mem_of_getElem? h
              simp [List.getD, h, hB w hw]
        exact Nat.le_trans (extractPatVar_len_le x p _) hnth
      · exact extractPatsVarAt_len_le x B ps (idx + 1) vs hB

/-- `extractVarsPack` over `encodeWordList vs` has length bounded linearly in `B` (`≤ vars.length * (2 * B + 1)`). -/
theorem extractVarsPack_length_le (lhs : List FOPPat) (vars : List Nat) (vs : List Word)
    (B : Nat) (hB : ∀ w ∈ vs, w.length ≤ B) :
    (extractVarsPack lhs vars (encodeWordList vs)).length ≤ vars.length * (2 * B + 1) := by
  dsimp only [extractVarsPack]
  refine Nat.le_trans (encodeWordList_length_le B _ ?_) (by simp)
  intro w hw
  simp only [List.mem_map] at hw
  rcases hw with ⟨x, _, rfl⟩
  exact extractPatsVarAt_len_le x B lhs 0 vs hB

/-- Uniform polynomial bound across all rules `r ∈ rs` for both `r.rhs` and `findRecArgs f.1 r.rhs`. -/
theorem rules_uniform_step_poly (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (L : LowerSpec P O (O.rank f)) :
    ∀ rs : List FOPRule, ∃ c d : Nat, 1 ≤ c ∧ ∀ r ∈ rs, ∀ M : Nat,
      predTermAdd P O L.c0 L.d0 r.rhs M ≤ c * (M + 1) ^ d ∧
      ∀ a ∈ findRecArgs f.1 r.rhs, predTermAdd P O L.c0 L.d0 a M ≤ c * (M + 1) ^ d := by
  let termMax : List FOPTerm → Nat → Nat := fun ts M =>
    ts.foldl (fun acc a => max acc (predTermAdd P O L.c0 L.d0 a M)) 0
  have hfold_mono : ∀ (ts : List FOPTerm) (a M : Nat),
      a ≤ ts.foldl (fun acc x => max acc (predTermAdd P O L.c0 L.d0 x M)) a := by
    intro ts
    induction ts with
    | nil => intro a _; exact le_rfl
    | cons x xs ih =>
        intro a M
        exact le_trans (le_max_left _ _) (ih (max a (predTermAdd P O L.c0 L.d0 x M)) M)
  have htermMax_mem : ∀ (ts : List FOPTerm) (a : FOPTerm) (M : Nat),
      a ∈ ts → predTermAdd P O L.c0 L.d0 a M ≤ termMax ts M := by
    have hgen : ∀ (ts : List FOPTerm) (b : Nat) (a : FOPTerm) (M : Nat), a ∈ ts →
        predTermAdd P O L.c0 L.d0 a M ≤
          ts.foldl (fun acc x => max acc (predTermAdd P O L.c0 L.d0 x M)) b := by
      intro ts
      induction ts with
      | nil => intro _ _ _ h; cases h
      | cons x xs ih =>
          intro b a M ha
          dsimp only [List.foldl_cons]
          rcases List.mem_cons.mp ha with rfl | hmem
          · exact le_trans (le_max_right _ _) (hfold_mono xs _ M)
          · exact ih _ a M hmem
    exact fun ts a M ha => hgen ts 0 a M ha
  have htermMax_poly : ∀ ts : List FOPTerm, ∃ c d : Nat, 1 ≤ c ∧ ∀ M : Nat,
      termMax ts M ≤ c * (M + 1) ^ d := by
    intro ts
    induction ts with
    | nil => exact ⟨1, 0, Nat.le_refl _, fun _ => Nat.zero_le _⟩
    | cons t ts ih =>
        have hstep : ∀ (a : Nat) (xs : List FOPTerm) (M : Nat),
            xs.foldl (fun acc x => max acc (predTermAdd P O L.c0 L.d0 x M)) a =
              max a (xs.foldl (fun acc x => max acc (predTermAdd P O L.c0 L.d0 x M)) 0) := by
          intro a xs
          induction xs generalizing a with
          | nil => intro _; simp
          | cons y ys ihy =>
              intro M
              dsimp only [List.foldl_cons]
              rw [ihy (max a _), ihy (max 0 _)]
              simp [Nat.max_assoc]
        obtain ⟨c1, d1, hc1, ht1⟩ := predTermAdd_poly P O L.c0 L.d0 L.hc0 t
        obtain ⟨c2, d2, hc2, hts2⟩ := ih
        obtain ⟨c, d, hc, hm⟩ := nat_poly_max hc1 hc2 ht1 hts2
        refine ⟨c, d, hc, fun M => ?_⟩
        dsimp only [termMax, List.foldl_cons]
        rw [hstep, Nat.zero_max]
        exact hm M
  intro rs
  induction rs with
  | nil => exact ⟨1, 0, Nat.le_refl _, fun _ h => by cases h⟩
  | cons r rs ih =>
      obtain ⟨c0, d0, hc0, hr0⟩ := predTermAdd_poly P O L.c0 L.d0 L.hc0 r.rhs
      obtain ⟨c1, d1, hc1, hr1⟩ := htermMax_poly (findRecArgs f.1 r.rhs)
      obtain ⟨c12, d12, hc12, hm12⟩ := nat_poly_max hc0 hc1 hr0 hr1
      obtain ⟨c2, d2, hc2, hrs⟩ := ih
      obtain ⟨c, d, hc, hm⟩ := nat_poly_max hc12 hc2
        (fun M => Nat.le_refl (c12 * (M + 1) ^ d12)) (fun M => Nat.le_refl (c2 * (M + 1) ^ d2))
      refine ⟨c, d, hc, fun r' hr' M => ?_⟩
      rcases List.mem_cons.mp hr' with rfl | hmem
      · refine ⟨le_trans (le_trans (le_max_left (predTermAdd P O L.c0 L.d0 r'.rhs M)
            (termMax (findRecArgs f.1 r'.rhs) M)) (hm12 M)) (le_trans (le_max_left _ _) (hm M)),
          fun a ha => le_trans (le_trans (htermMax_mem _ a M ha)
            (le_trans (le_max_right (predTermAdd P O L.c0 L.d0 r'.rhs M)
              (termMax (findRecArgs f.1 r'.rhs) M)) (hm12 M))) (le_trans (le_max_left _ _) (hm M))⟩
      · exact ⟨le_trans (hrs r' hmem M).1 (le_trans (le_max_right _ _) (hm M)),
          fun a ha => le_trans ((hrs r' hmem M).2 a ha) (le_trans (le_max_right _ _) (hm M))⟩

/-- `FOPPat.listVars` maximum length across a rule list `rs`. -/
def maxRuleVarsLen : List FOPRule → Nat
  | [] => 0
  | r :: rs => max (FOPPat.listVars r.lhs).length (maxRuleVarsLen rs)

/-- Every rule in `rs` has `(FOPPat.listVars r.lhs).length ≤ maxRuleVarsLen rs`. -/
theorem listVars_length_le_maxRuleVarsLen : ∀ {rs : List FOPRule} {r : FOPRule},
    r ∈ rs → (FOPPat.listVars r.lhs).length ≤ maxRuleVarsLen rs
  | _ :: _, _, .head _ => Nat.le_max_left _ _
  | _ :: _, _, .tail _ h => Nat.le_trans (listVars_length_le_maxRuleVarsLen h) (Nat.le_max_right _ _)

/-- Variables absent from `vars` receive index `vars.length`. -/
theorem varIndex_not_mem (x : Nat) : ∀ vars : List Nat, x ∉ vars → varIndex x vars = vars.length
  | [], _ => rfl
  | y :: ys, h => by
      have hne : x ≠ y := fun hxy => h (hxy ▸ List.mem_cons_self ..)
      have hbeq : (x == y) = false := beq_false_of_ne hne
      simp [varIndex, hbeq, varIndex_not_mem x ys fun hm => h (List.mem_cons_of_mem _ hm)]

/-- Indexing `nthWord ws.length` past the end of `encodeWordList ws` returns `[]`. -/
theorem nthWord_encodeWordList_len (ws : List Word) :
    nthWord ws.length (encodeWordList ws) = [] := by
  rw [nthWord_encodeWordList, List.getD, List.getElem?_eq_none (Nat.le_refl _)]; rfl

/-- Complete variable environment agreement for `extractVarsPack` over `matchPats r.lhs vs [] = some acc`. -/
theorem nthWord_extractVarsPack_all {r : FOPRule} {vs : List Word} {acc : List (Nat × Word)}
    (hlen : r.lhs.length = vs.length) (hlin : FOPPat.LinearList r.lhs)
    (hm : matchPats r.lhs vs [] = some acc) :
    ∀ x, nthWord (varIndex x (FOPPat.listVars r.lhs))
      (extractVarsPack r.lhs (FOPPat.listVars r.lhs) (encodeWordList vs)) = assocToEnv acc x := by
  have hσ : vs = r.lhs.map (evalPatWord (assocToEnv acc)) :=
    matchPats_sound hlin (fun _ hp => False.elim (List.not_mem_nil hp)) hm
  intro x
  by_cases hx : x ∈ FOPPat.listVars r.lhs
  · exact nthWord_extractVarsPack hlen hσ hlin (FOPPat.listVars r.lhs) hx fun _ h => h
  · rw [extractVarsPack, varIndex_not_mem x _ hx]
    have hlen_m : (FOPPat.listVars r.lhs).length =
        ((FOPPat.listVars r.lhs).map fun y =>
          extractPatsVarAt y r.lhs 0 (encodeWordList vs)).length := by simp
    rw [hlen_m, nthWord_encodeWordList_len]
    exact (matchPats_preserves_old hm hx).symm

/-- Variables bound in `r.lhs` whose LHS occurrences match `vs` satisfy the normal/safe bounds
required by `evalTermFn_safe_bound`. -/
theorem assocToEnv_bounds_of_match {P : FOPProgram} (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) {r : FOPRule} {vs : List Word} {acc : List (Nat × Word)} {M S : Nat}
    (hlen : r.lhs.length = P.arity f) (hvs_len : vs.length = P.arity f)
    (hlin : FOPPat.LinearList r.lhs) (hm : matchPats r.lhs vs [] = some acc)
    (hM : maxNormVec P O f vs ≤ M) (hS : maxSafeVec P O f vs ≤ S) :
    (∀ x, varBoundInLHS r.lhs x = true →
      varIsSafeInLHS r.lhs (fun j => if hj : j < P.arity f then O.isSafe f ⟨j, hj⟩ else true) x = false →
      (assocToEnv acc x).length ≤ M) ∧
    (∀ x, varBoundInLHS r.lhs x = true → (assocToEnv acc x).length ≤ max M S) := by
  have hσ : vs = r.lhs.map (evalPatWord (assocToEnv acc)) :=
    matchPats_sound hlin (fun _ hp => False.elim (List.not_mem_nil hp)) hm
  have hnorm : ∀ x, varBoundInLHS r.lhs x = true →
      varIsSafeInLHS r.lhs (fun j => if hj : j < P.arity f then O.isSafe f ⟨j, hj⟩ else true) x = false →
      (assocToEnv acc x).length ≤ M := by
    intro x hbd hns
    obtain ⟨j, hjS, hjHas⟩ := varIsSafeInLHS_false_implies_norm_idx P O f hlen hbd hns
    have hj_lt : j.1 < vs.length := by rw [hvs_len]; exact j.2
    have hj_lhs : j.1 < r.lhs.length := by rw [hlen]; exact j.2
    have hpat_eq : vs.getD j.1 [] = evalPatWord (assocToEnv acc) r.lhs[j.1] := by
      have hm_eq := congrArg (fun l => l[j.1]?) hσ
      rw [List.getElem?_eq_getElem hj_lt, List.getElem?_map,
        List.getElem?_eq_getElem hj_lhs, Option.map_some] at hm_eq
      simp [List.getD, List.getElem?_eq_getElem hj_lt, Option.some.inj hm_eq]
    have h1 := len_le_evalPatWord_of_hasVar (assocToEnv acc) hjHas
    rw [← hpat_eq] at h1
    exact le_trans h1 (le_trans (norm_arg_le_maxNormVec O f vs j hjS) hM)
  have hall : ∀ x, varBoundInLHS r.lhs x = true → (assocToEnv acc x).length ≤ max M S := by
    intro x hbd
    have hmem : x ∈ FOPPat.listVars r.lhs := (varBoundInLHS_iff_mem_listVars x).mp hbd
    have hex_j : ∃ j : Fin r.lhs.length, r.lhs[j.1].hasVar x = true := by
      have haux : ∀ ps : List FOPPat, x ∈ FOPPat.listVars ps →
          ∃ j : Fin ps.length, ps[j.1].hasVar x = true := by
        intro ps
        induction ps with
        | nil => intro hx; simp [FOPPat.listVars] at hx
        | cons p ps ih =>
            intro hx
            simp only [FOPPat.listVars, List.mem_append] at hx
            rcases hx with hp | hps
            · exact ⟨⟨0, Nat.succ_pos _⟩, hasVar_of_mem_vars hp⟩
            · obtain ⟨j, hj⟩ := ih hps
              exact ⟨j.succ, hj⟩
      exact haux r.lhs hmem
    obtain ⟨j, hjHas⟩ := hex_j
    let j' : Fin (P.arity f) := ⟨j.1, by rw [← hlen]; exact j.2⟩
    have hj_lt : j.1 < vs.length := by rw [hvs_len, ← hlen]; exact j.2
    have hpat_eq : vs.getD j.1 [] = evalPatWord (assocToEnv acc) r.lhs[j.1] := by
      have hm_eq := congrArg (fun l => l[j.1]?) hσ
      rw [List.getElem?_eq_getElem hj_lt, List.getElem?_map,
        List.getElem?_eq_getElem j.2, Option.map_some] at hm_eq
      simp [List.getD, List.getElem?_eq_getElem hj_lt, Option.some.inj hm_eq]
    have h1 := len_le_evalPatWord_of_hasVar (assocToEnv acc) hjHas
    rw [← hpat_eq] at h1
    cases hs : O.isSafe f j'
    · exact le_trans h1 (le_trans (norm_arg_le_maxNormVec O f vs j' hs)
        (le_trans hM (le_max_left _ _)))
    · exact le_trans h1 (le_trans (safe_arg_le_maxSafeVec O f vs j' hs)
        (le_trans hS (le_max_right _ _)))
  exact ⟨hnorm, hall⟩

mutual
/-- Call-by-value strictness for linear recursion: if `t` has `recCallCount f.1 t = 1` and its
recursive argument list `findRecArgs f.1 t` evaluates to `argVals`, then any `EvalFOP` derivation
for `t` requires a valid `EvalFOP` derivation for `.call f.1 (argVals.map wordToTerm)`. -/
theorem recCallCount_one_requires_recCall (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (L : LowerSpec P O (O.rank f)) (vars : List Nat) (envPack : Word)
    (ρ : Nat → Word) (argVals : List Word)
    (henv : ∀ x, nthWord (varIndex x vars) envPack = ρ x) :
    ∀ (t : FOPTerm) (v : Word),
      recCallCount f.1 t = 1 →
      t.WellScoped P.numFuncs P.arity →
      TermCallsAllowed f.1 (fun g => ∃ hg : g < P.numFuncs, O.rank ⟨g, hg⟩ < O.rank f) t →
      evalTermListFn L.eval (fun _ => [false]) f.1 vars (findRecArgs f.1 t) envPack =
        true :: encodeWordList argVals →
      EvalFOP P t ρ v →
      ∃ w, EvalFOP P (.call f.1 (argVals.map wordToTerm)) (fun _ => []) w
  | .nil, _, hc, _, _, _, _ => by simp [recCallCount] at hc
  | .var _, _, hc, _, _, _, _ => by simp [recCallCount] at hc
  | .cons0 u, _, hc, hws, hca, hargs, hev => by
      unfold FOPTerm.WellScoped at hws
      dsimp only [TermCallsAllowed] at hca
      cases hev with
      | cons0 hu =>
          exact recCallCount_one_requires_recCall P O f L vars envPack ρ argVals henv
            u _ hc hws hca hargs hu
  | .cons1 u, _, hc, hws, hca, hargs, hev => by
      unfold FOPTerm.WellScoped at hws
      dsimp only [TermCallsAllowed] at hca
      cases hev with
      | cons1 hu =>
          exact recCallCount_one_requires_recCall P O f L vars envPack ρ argVals henv
            u _ hc hws hca hargs hu
  | .call g args, v, hc, hws, hca, hargs, hev => by
      unfold FOPTerm.WellScoped at hws
      dsimp only [TermCallsAllowed] at hca
      dsimp only [recCallCount, findRecArgs] at hc hargs
      rcases hws with ⟨hg, har, hws_args⟩
      rcases hca with ⟨_, hca_args⟩
      cases hev with
      | call _ hargs_ev hfind hrhs =>
          by_cases hgf : g = f.1
          · subst hgf
            have hbeqt : (f.1 == f.1) = true := beq_self_eq_true _
            have hrc0 : recCallCountList f.1 args = 0 := by simp at hc; omega
            simp only [hbeqt, ↓reduceIte] at hargs
            rw [← evalTermListFn_noRec_indep L.eval (fun _ => []) (fun _ => [false])
              f.1 vars envPack args hrc0] at hargs
            have hsnd := (evalTermListFn_sound P O f L (fun _ => [])
              (fun _ => Or.inl rfl) (fun _ _ _ h => by cases h)
              (fun _ _ h => by cases h) vars envPack ρ henv args hws_args hca_args).1
            rw [hargs] at hsnd
            rcases hsnd with hnil | hst | ⟨vs', _, hpack', hev_vs'⟩
            · cases hnil
            · cases hst
            · have heq_a : vs' = argVals := encodeWordList_inj (List.cons.inj hpack').2.symm
              have heq_v : _ = vs' := evalFOPList_det hargs_ev hev_vs'
              rw [heq_v, heq_a] at hfind
              exact ⟨v, .call f.2 (evalFOPList_map_wordToTerm P (fun _ => []) argVals) hfind hrhs⟩
          · have hbeqf : (g == f.1) = false := beq_false_of_ne hgf
            have hrc1 : recCallCountList f.1 args = 1 := by simp [hbeqf] at hc; omega
            simp only [hbeqf, Bool.false_eq_true, ↓reduceIte] at hargs
            exact recCallCountList_one_requires_recCall P O f L vars envPack ρ argVals henv
              args _ hrc1 hws_args hca_args hargs hargs_ev

/-- List-wise helper for `recCallCount_one_requires_recCall`. -/
theorem recCallCountList_one_requires_recCall (P : FOPProgram) (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) (L : LowerSpec P O (O.rank f)) (vars : List Nat) (envPack : Word)
    (ρ : Nat → Word) (argVals : List Word)
    (henv : ∀ x, nthWord (varIndex x vars) envPack = ρ x) :
    ∀ (ts : List FOPTerm) (vs : List Word),
      recCallCountList f.1 ts = 1 →
      (∀ t ∈ ts, t.WellScoped P.numFuncs P.arity) →
      TermListCallsAllowed f.1 (fun g => ∃ hg : g < P.numFuncs, O.rank ⟨g, hg⟩ < O.rank f) ts →
      evalTermListFn L.eval (fun _ => [false]) f.1 vars (findRecArgsList f.1 ts) envPack =
        true :: encodeWordList argVals →
      EvalFOPList P ts ρ vs →
      ∃ w, EvalFOP P (.call f.1 (argVals.map wordToTerm)) (fun _ => []) w
  | [], _, hc, _, _, _, _ => by simp [recCallCountList] at hc
  | t :: ts, _, hc, hws, hca, hargs, hevl => by
      dsimp only [recCallCountList, findRecArgsList] at hc hargs
      dsimp only [TermListCallsAllowed] at hca
      have hwt : t.WellScoped P.numFuncs P.arity := hws t (List.mem_cons_self ..)
      have hwts : ∀ a ∈ ts, a.WellScoped P.numFuncs P.arity :=
        fun a ha => hws a (List.mem_cons_of_mem _ ha)
      cases hevl with
      | cons ht hts =>
          by_cases hpos : 0 < recCallCount f.1 t
          · have h1 : recCallCount f.1 t = 1 := by omega
            simp only [hpos, ↓reduceIte] at hargs
            exact recCallCount_one_requires_recCall P O f L vars envPack ρ argVals henv
              t _ h1 hwt hca.1 hargs ht
          · have h1 : recCallCountList f.1 ts = 1 := by omega
            simp only [hpos, ↓reduceIte] at hargs
            exact recCallCountList_one_requires_recCall P O f L vars envPack ρ argVals henv
              ts _ h1 hwts hca.2 hargs hts
end

/-- Safe rule-list lookup wrapper avoiding `)[` indexing precedence ambiguity. -/
def nthRule (rs : List FOPRule) (i : Nat) : Option FOPRule := rs[i]?

/-- `nthRule` coincides with list indexing `rs[i]?`. -/
@[simp] theorem nthRule_eq (rs : List FOPRule) (i : Nat) : nthRule rs i = rs[i]? := rfl

/-- `pushDispatch` exact specification relative to `findRule`, `EvalFOP`, `decLex_step`, and
safe-size bounds. -/
theorem pushDispatch_spec (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (L : LowerSpec P O (O.rank f)) (hlin : O.isLinear f = true)
    (M S c_s d_s : Nat)
    (hc_s : ∀ r ∈ P.rules f, ∀ M', predTermAdd P O L.c0 L.d0 r.rhs M' ≤ c_s * (M' + 1) ^ d_s ∧
      ∀ a ∈ findRecArgs f.1 r.rhs, predTermAdd P O L.c0 L.d0 a M' ≤ c_s * (M' + 1) ^ d_s)
    {vs : List Word} (hvs_len : vs.length = P.arity f)
    (hM : maxNormVec P O f vs ≤ M) (hS : maxSafeVec P O f vs ≤ S) :
    ∀ (idx : Nat) (rs : List FOPRule),
      (∀ r ∈ rs, r ∈ P.rules f) →
      (∀ k r, rs[k]? = some r → nthRule (P.rules f) (idx + k) = some r) →
      ∀ (stk : Word),
      (findRule rs vs = none →
        pushDispatch P f L.eval idx rs (encodeWordList vs) stk = pairWord [false] (pairWord [] [])) ∧
      (∀ r σ, findRule rs vs = some (r, σ) →
        r ∈ P.rules f ∧
        ((recCallCount f.1 r.rhs = 0 ∧
          ((pushDispatch P f L.eval idx rs (encodeWordList vs) stk =
              pairWord [false] (pairWord [] []) ∧
            ∀ v, ¬ EvalFOP P r.rhs σ v) ∨
           (∃ v, pushDispatch P f L.eval idx rs (encodeWordList vs) stk =
              pairWord (true :: v) (pairWord [] stk) ∧
            EvalFOP P r.rhs σ v ∧
            v.length ≤ S + c_s * (M + 1) ^ d_s))) ∨
         (recCallCount f.1 r.rhs = 1 ∧ ∃ idx' : Nat, nthRule (P.rules f) idx' = some r ∧
          ((pushDispatch P f L.eval idx rs (encodeWordList vs) stk =
              pairWord [false] (pairWord [] []) ∧
            ∀ v, ¬ EvalFOP P r.rhs σ v) ∨
           (∃ vs', vs'.length = P.arity f ∧
            pushDispatch P f L.eval idx rs (encodeWordList vs) stk =
              pairWord [] (pairWord (encodeWordList vs')
                (pairWord (pairWord (List.replicate idx' true)
                  (extractVarsPack r.lhs (FOPPat.listVars r.lhs) (encodeWordList vs))) stk)) ∧
            maxNormVec P O f vs' ≤ M ∧
            lexCode M (normLengths P O f vs') < lexCode M (normLengths P O f vs) ∧
            maxSafeVec P O f vs' ≤ S + c_s * (M + 1) ^ d_s ∧
            evalTermListFn L.eval (fun _ => [false]) f.1 (FOPPat.listVars r.lhs)
              (findRecArgs f.1 r.rhs)
              (extractVarsPack r.lhs (FOPPat.listVars r.lhs) (encodeWordList vs)) =
              true :: encodeWordList vs')))))
  | idx, [], _, _, stk => ⟨fun _ => rfl, fun _ _ hf => by cases hf⟩
  | idx, r :: rs, hrs, hidx, stk => by
      have hr : r ∈ P.rules f := hrs r (List.mem_cons_self ..)
      have hwf := P.rules_wf f r hr
      have hpred := (O.rule_predicative f r hr).1
      have hle1 := (O.rule_predicative f r hr).2 hlin
      have hcalls := predicativeTerm_callsAllowed P O f r.lhs r.rhs hpred
      have hchk : checkPatsAt r.lhs 0 (encodeWordList vs) = checkPats r.lhs vs :=
        checkPatsAt_encodeWordList (by rw [hwf.1, hvs_len])
      cases hm : matchPats r.lhs vs [] with
      | none =>
          have hnc : checkPats r.lhs vs = false := Bool.eq_false_iff.mpr fun hc => by
            obtain ⟨acc, hm'⟩ := (checkPats_iff_matchPats r.lhs vs []).mp hc
            rw [hm] at hm'; cases hm'
          dsimp only [pushDispatch, findRule]
          rw [hchk, hm]
          simp only [hnc, Bool.false_eq_true, ↓reduceIte]
          exact pushDispatch_spec P O f L hlin M S c_s d_s hc_s hvs_len hM hS (idx + 1) rs
            (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr'))
            (fun k r' hk => by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hidx (k + 1) r' hk)
            stk
      | some acc =>
          have hc : checkPats r.lhs vs = true :=
            (checkPats_iff_matchPats r.lhs vs []).mpr ⟨acc, hm⟩
          have hσ : vs = r.lhs.map (evalPatWord (assocToEnv acc)) :=
            matchPats_sound hwf.2.1 (fun _ hp => False.elim (List.not_mem_nil hp)) hm
          let vars := FOPPat.listVars r.lhs
          let envPack := extractVarsPack r.lhs vars (encodeWordList vs)
          have henv : ∀ x, nthWord (varIndex x vars) envPack = assocToEnv acc x :=
            nthWord_extractVarsPack_all (by rw [hwf.1, hvs_len]) hwf.2.1 hm
          obtain ⟨hbN, hbS⟩ := assocToEnv_bounds_of_match O f hwf.1 hvs_len hwf.2.1 hm hM hS
          have hvarN : ∀ x, varBoundInLHS r.lhs x = true →
              varIsSafeInLHS r.lhs (fun j => if hj : j < P.arity f then O.isSafe f ⟨j, hj⟩ else true) x = false →
              (nthWord (varIndex x vars) envPack).length ≤ M := fun x h1 h2 => by
            rw [henv x]; exact hbN x h1 h2
          have hvarS : ∀ x, varBoundInLHS r.lhs x = true →
              (nthWord (varIndex x vars) envPack).length ≤ max M S := fun x h1 => by
            rw [henv x]; exact hbS x h1
          constructor
          · intro hnone
            dsimp only [findRule] at hnone
            rw [hm] at hnone
            cases hnone
          · intro r' σ hsome
            dsimp only [findRule] at hsome
            rw [hm] at hsome
            cases Option.some.inj hsome
            refine ⟨hr, ?_⟩
            by_cases hrc : recCallCount f.1 r.rhs == 0
            · have hrc0 : recCallCount f.1 r.rhs = 0 := by simpa using hrc
              refine Or.inl ⟨hrc0, ?_⟩
              have hsnd := evalTermFn_sound P O f L (fun _ => [])
                (fun _ => Or.inl rfl) (fun _ _ _ h => by cases h)
                (fun _ _ h => by cases h) vars envPack (assocToEnv acc) henv
                r.rhs hwf.2.2 hcalls
              have hne := evalTermFn_noRec_ne_nil P O f L vars envPack (assocToEnv acc) henv
                r.rhs hrc0 hwf.2.2 hcalls
              have heq_rec := evalTermFn_noRec_indep L.eval (fun _ => []) (fun _ => [false])
                f.1 vars envPack r.rhs hrc0
              rw [heq_rec] at hsnd
              rcases hsnd.1 with hnil | hst | ⟨v, hv⟩
              · exact False.elim (hne hnil)
              · have hb : (([false] : Word).head? == some true) = false := rfl
                have hpush_eq : pushDispatch P f L.eval idx (r :: rs) (encodeWordList vs) stk =
                    pairWord [false] (pairWord [] []) := by
                  dsimp only [pushDispatch]
                  rw [hchk]
                  simp only [hc, ↓reduceIte, hrc, vars, envPack, hst, hb, Bool.false_eq_true]
                exact Or.inl ⟨hpush_eq, hsnd.2.2 hst⟩
              · have hb : ((true :: v).head? == some true) = true := rfl
                have hpush_eq : pushDispatch P f L.eval idx (r :: rs) (encodeWordList vs) stk =
                    pairWord (true :: v) (pairWord [] stk) := by
                  dsimp only [pushDispatch]
                  rw [hchk]
                  simp only [hc, ↓reduceIte, hrc, vars, envPack, hv, hb]
                have hbd := evalTermFn_safe_bound P O f L (fun _ => [false]) vars envPack r.lhs
                  M S 0 hvarN hvarS (fun _ _ h => by cases h) r.rhs v hpred hv
                have hstep := (hc_s r hr M).1
                exact Or.inr ⟨v, hpush_eq, hsnd.2.1 v hv, by omega⟩
            · have hrc1 : recCallCount f.1 r.rhs = 1 := by
                have hne0 : recCallCount f.1 r.rhs ≠ 0 := by simpa using hrc
                omega
              have hidx0 : nthRule (P.rules f) idx = some r := by
                simpa using hidx 0 r rfl
              refine Or.inr ⟨hrc1, idx, hidx0, ?_⟩
              have hfprops := findRecArgs_props P O f r.lhs r.rhs hrc1 hwf.2.2 hcalls hpred
              have hsnd := evalTermListFn_sound P O f L (fun _ => [])
                (fun _ => Or.inl rfl) (fun _ _ _ h => by cases h)
                (fun _ _ h => by cases h) vars envPack (assocToEnv acc) henv
                (findRecArgs f.1 r.rhs) hfprops.2.2.1 hfprops.2.2.2.1
              have hne := evalTermListFn_noRec_ne_nil P O f L vars envPack (assocToEnv acc) henv
                (findRecArgs f.1 r.rhs) hfprops.2.1 hfprops.2.2.1 hfprops.2.2.2.1
              have heq_rec := evalTermListFn_noRec_indep L.eval (fun _ => []) (fun _ => [false])
                f.1 vars envPack (findRecArgs f.1 r.rhs) hfprops.2.1
              rw [heq_rec] at hsnd
              rcases hsnd.1 with hnil | hst | ⟨vs', hlen', hpack, hev_vs'⟩
              · exact False.elim (hne hnil)
              · have hb : (([false] : Word).head? == some true) = false := rfl
                have hpush_eq : pushDispatch P f L.eval idx (r :: rs) (encodeWordList vs) stk =
                    pairWord [false] (pairWord [] []) := by
                  dsimp only [pushDispatch]
                  rw [hchk]
                  simp only [hc, ↓reduceIte, hrc, Bool.false_eq_true, vars, envPack, hst, hb]
                exact Or.inl ⟨hpush_eq, findRecArgs_fail_not_evalFOP P O f L vars envPack
                  (assocToEnv acc) henv r.rhs hrc1 hwf.2.2 hcalls hst⟩
              · have hb : ((true :: encodeWordList vs').head? == some true) = true := rfl
                have hpush_eq : pushDispatch P f L.eval idx (r :: rs) (encodeWordList vs) stk =
                    pairWord [] (pairWord (encodeWordList vs')
                      (pairWord (pairWord (List.replicate idx true) envPack) stk)) := by
                  dsimp only [pushDispatch]
                  rw [hchk]
                  simp only [hc, ↓reduceIte, hrc, Bool.false_eq_true, vars, envPack, hpack, hb,
                    List.tail_cons]
                obtain ⟨args, hargs_eq, hdec, hnorm_args, hlin_args⟩ := hfprops.2.2.2.2
                rw [hargs_eq] at hdec hnorm_args
                have hdec_res := decLex_step P O f hwf.1 hvs_len hσ hM hfprops.1 hdec hnorm_args hev_vs'
                obtain ⟨vs_mem_len, _, hpack_mem_len, hmem_ev⟩ :=
                  evalTermListFn_mem_of_noRec L.eval f.1 vars envPack (findRecArgs f.1 r.rhs)
                    (encodeWordList vs') hpack
                have vs_eq : vs_mem_len = vs' := encodeWordList_inj hpack_mem_len.symm
                rw [vs_eq] at hmem_ev
                have hsafe' : maxSafeVec P O f vs' ≤ S + c_s * (M + 1) ^ d_s := by
                  apply maxSafeVec_le O f vs' _
                  intro i hi
                  have hlt_a : i.1 < (findRecArgs f.1 r.rhs).length := by rw [hfprops.1]; exact i.2
                  cases hq : vs'[i.1]? with
                  | none =>
                      have : i.1 < vs'.length := by rw [hdec_res.1]; exact i.2
                      simp_all
                  | some w =>
                      have hw_mem : w ∈ vs' := List.mem_of_getElem? hq
                      obtain ⟨a, ha_mem, ha_ev⟩ := hmem_ev w hw_mem
                      have ha_pred := hlin_args hlin a (by rw [hargs_eq]; exact ha_mem)
                      have hbd := evalTermFn_safe_bound P O f L (fun _ => [false]) vars envPack r.lhs
                        M S 0 hvarN hvarS (fun _ _ h => by cases h) a w ha_pred ha_ev
                      have hstep := (hc_s r hr M).2 a ha_mem
                      simp only [List.getD, hq, Option.getD_some]
                      omega
                exact Or.inr ⟨vs', hdec_res.1, hpush_eq, le_trans hdec_res.2.1 hM,
                  hdec_res.2.2, hsafe', hpack⟩

/-- `popDispatch` matches `evalTermDynRec` of the `idx`-th rule when `tag = List.replicate idx true`. -/
theorem popDispatch_replicate_eq (P : FOPProgram) (f : Fin P.numFuncs) (lower : Nat → Word → Word) :
    ∀ (idx : Nat) (rs : List FOPRule) (r : FOPRule) (envPack holeMode : Word),
      rs[idx]? = some r →
      popDispatch P f lower rs (List.replicate idx true) envPack holeMode =
        evalTermDynRec lower f.1 (FOPPat.listVars r.lhs) r.rhs holeMode envPack
  | 0, r₀ :: _, r, _, _, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [popDispatch]
  | idx + 1, _ :: rs, r, envPack, holeMode, h => by
      simp only [List.getElem?_cons_succ] at h
      simp only [popDispatch, List.replicate_succ, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte, List.tail_cons]
      exact popDispatch_replicate_eq P f lower idx rs r envPack holeMode h

/-- Active stack frame for linear recursive evaluation of symbol `f`. -/
structure LinearFrame (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (L : LowerSpec P O (O.rank f)) where
  -- Matched rule from `P.rules f`.
  r : FOPRule
  -- Rule index in `P.rules f`.
  idx : Nat
  -- Index validity witness `nthRule (P.rules f) idx = some r`.
  hidx : nthRule (P.rules f) idx = some r
  -- Witness that `r.rhs` makes exactly one recursive self-call.
  hrc : recCallCount f.1 r.rhs = 1
  -- Variable binding list produced by `matchPats r.lhs vs [] = some acc`.
  acc : List (Nat × Word)
  -- Argument tuple matched against `r.lhs`.
  vs : List Word
  -- Output argument tuple for the unique recursive call in `r.rhs`.
  argVals : List Word
  -- Arity witness on caller tuple `vs`.
  hvs_len : vs.length = P.arity f
  -- Arity witness on recursive-call argument tuple `argVals`.
  harg_len : argVals.length = P.arity f
  -- Pattern-matching witness validating `acc` and `findRule`.
  hm : matchPats r.lhs vs [] = some acc
  -- First-match witness proving `findRule (P.rules f) vs = some (r, assocToEnv acc)`.
  hfind : findRule (P.rules f) vs = some (r, assocToEnv acc)
  -- Exact evaluation of `findRecArgs f.1 r.rhs` to `argVals`.
  hargs_ev : evalTermListFn L.eval (fun _ => [false]) f.1 (FOPPat.listVars r.lhs)
    (findRecArgs f.1 r.rhs)
    (extractVarsPack r.lhs (FOPPat.listVars r.lhs) (encodeWordList vs)) =
    true :: encodeWordList argVals

/-- Word representation of a stack frame `(List.replicate idx true, envPack)`. -/
def encodeLinearFrame {P : FOPProgram} {O : PredicativePathOrder P} {f : Fin P.numFuncs}
    {L : LowerSpec P O (O.rank f)} (fr : LinearFrame P O f L) : Word :=
  pairWord (List.replicate fr.idx true)
    (extractVarsPack fr.r.lhs (FOPPat.listVars fr.r.lhs) (encodeWordList fr.vs))

/-- Word representation of a list of linear stack frames. -/
def encodeLinearFrames {P : FOPProgram} {O : PredicativePathOrder P} {f : Fin P.numFuncs}
    {L : LowerSpec P O (O.rank f)} : List (LinearFrame P O f L) → Word
  | [] => []
  | fr :: fs => pairWord (encodeLinearFrame fr) (encodeLinearFrames fs)

/-- Every frame in `fs` satisfies the normal bound `M` and step-indexed safe bound `S_cur`. -/
def FramesBound {P : FOPProgram} (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    {L : LowerSpec P O (O.rank f)} (M S_cur : Nat) (fs : List (LinearFrame P O f L)) : Prop :=
  ∀ fr ∈ fs, maxNormVec P O f fr.vs ≤ M ∧ maxSafeVec P O f fr.vs ≤ S_cur

/-- Upward chain invariant connecting `childVs` back through `fs` to root tuple `vs0`. -/
def FramesChain {P : FOPProgram} {O : PredicativePathOrder P} {f : Fin P.numFuncs}
    {L : LowerSpec P O (O.rank f)} (vs0 childVs : List Word) :
    List (LinearFrame P O f L) → Prop
  | [] => childVs = vs0
  | fr :: fs => fr.argVals = childVs ∧ FramesChain vs0 fr.vs fs

/-- Length of `encodeLinearFrame fr` bounded explicitly in terms of `P.rules f`,
`maxRuleVarsLen (P.rules f)`, `M`, and `S_cur`. -/
theorem encodeLinearFrame_length_le {P : FOPProgram} (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) {L : LowerSpec P O (O.rank f)} {M S_cur : Nat}
    (fr : LinearFrame P O f L) (hM : maxNormVec P O f fr.vs ≤ M)
    (hS : maxSafeVec P O f fr.vs ≤ S_cur) :
    (encodeLinearFrame fr).length ≤
      2 * (P.rules f).length + maxRuleVarsLen (P.rules f) * (2 * max M S_cur + 1) + 1 := by
  have hr : fr.r ∈ P.rules f := List.mem_of_getElem? fr.hidx
  have hidx_lt : fr.idx < (P.rules f).length := (List.getElem?_eq_some_iff.mp fr.hidx).1
  have hvars : (FOPPat.listVars fr.r.lhs).length ≤ maxRuleVarsLen (P.rules f) :=
    listVars_length_le_maxRuleVarsLen hr
  have hw_le : ∀ w ∈ fr.vs, w.length ≤ max M S_cur := by
    intro w hw
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hw
    let k' : Fin (P.arity f) := ⟨k, by rw [← fr.hvs_len]; exact hk⟩
    have hgd : fr.vs.getD k'.1 [] = w := by
      simp [k', List.getD, List.getElem?_eq_getElem hk, hget]
    cases hs : O.isSafe f k'
    · rw [← hgd]
      exact le_trans (norm_arg_le_maxNormVec O f fr.vs k' hs) (le_trans hM (le_max_left _ _))
    · rw [← hgd]
      exact le_trans (safe_arg_le_maxSafeVec O f fr.vs k' hs) (le_trans hS (le_max_right _ _))
  have hex_le := extractVarsPack_length_le fr.r.lhs (FOPPat.listVars fr.r.lhs) fr.vs (max M S_cur) hw_le
  dsimp only [encodeLinearFrame]
  rw [pairWord_length, List.length_replicate]
  have hmul : (FOPPat.listVars fr.r.lhs).length * (2 * max M S_cur + 1) ≤
      maxRuleVarsLen (P.rules f) * (2 * max M S_cur + 1) :=
    Nat.mul_le_mul_right _ hvars
  omega

/-- Length of `encodeLinearFrames fs` bounded by `(fs.length + 1) * (2 * frameBound + 1)`. -/
theorem encodeLinearFrames_length_le {P : FOPProgram} (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) {L : LowerSpec P O (O.rank f)} {M S_cur : Nat} :
    ∀ fs : List (LinearFrame P O f L), FramesBound O f M S_cur fs →
    (encodeLinearFrames fs).length ≤
      fs.length * (2 * (2 * (P.rules f).length + maxRuleVarsLen (P.rules f) * (2 * max M S_cur + 1) + 1) + 1)
  | [], _ => Nat.zero_le _
  | fr :: fs, hbd => by
      have hfr := hbd fr (List.mem_cons_self ..)
      have hfs := encodeLinearFrames_length_le O f fs fun fr' h => hbd fr' (List.mem_cons_of_mem _ h)
      have hfl := encodeLinearFrame_length_le O f fr hfr.1 hfr.2
      dsimp only [encodeLinearFrames]
      rw [pairWord_length, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- Failure propagation along `FramesChain`: if the leaf call `childVs` has no `EvalFOP`
derivation, then the root call `vs0` has no `EvalFOP` derivation either. -/
theorem framesChain_fail_up {P : FOPProgram} {O : PredicativePathOrder P} {f : Fin P.numFuncs}
    {L : LowerSpec P O (O.rank f)} {vs0 : List Word} :
    ∀ {childVs : List Word} {fs : List (LinearFrame P O f L)},
      FramesChain vs0 childVs fs →
      (∀ w, ¬ EvalFOP P (.call f.1 (childVs.map wordToTerm)) (fun _ => []) w) →
      ∀ w, ¬ EvalFOP P (.call f.1 (vs0.map wordToTerm)) (fun _ => []) w
  | childVs, [], hch, hfail, w => by rw [← hch]; exact hfail w
  | childVs, fr :: fs, ⟨harg, hrest⟩, hfail, w => by
      refine framesChain_fail_up hrest (fun w' hev => ?_) w
      rw [evalFOP_call_wordToTerm_iff] at hev
      rcases hev with ⟨r', σ', hfind', hrhs'⟩
      rw [fr.hfind, Option.some.injEq] at hfind'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfind'
      have hr := List.mem_of_getElem? fr.hidx
      have hwf := P.rules_wf f fr.r hr
      have hpred := (O.rule_predicative f fr.r hr).1
      have hcalls := predicativeTerm_callsAllowed P O f fr.r.lhs fr.r.rhs hpred
      have henv := nthWord_extractVarsPack_all (by rw [hwf.1, fr.hvs_len]) hwf.2.1 fr.hm
      have hreq := recCallCount_one_requires_recCall P O f L (FOPPat.listVars fr.r.lhs)
        (extractVarsPack fr.r.lhs (FOPPat.listVars fr.r.lhs) (encodeWordList fr.vs))
        (assocToEnv fr.acc) fr.argVals henv fr.r.rhs w' fr.hrc hwf.2.2 hcalls fr.hargs_ev hrhs'
      rcases hreq with ⟨w0, hw0⟩
      rw [harg] at hw0
      exact hfail w0 hw0

/-- Step invariant for `linearStep` starting from root tuple `vs0`: tracks current phase (`Down`,
`Up`, or `Stuck`), step budget `steps`, strictly decreasing measure `meas`, and `EvalFOP` correspondence. -/
def LinearStepInv (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (L : LowerSpec P O (O.rank f)) (M S c_s d_s : Nat) (vs0 : List Word)
    (steps meas : Nat) (st : Word) : Prop :=
  (∃ (vs : List Word) (fs : List (LinearFrame P O f L)),
    st = pairWord [] (pairWord (encodeWordList vs) (encodeLinearFrames fs)) ∧
    vs.length = P.arity f ∧
    maxNormVec P O f vs ≤ M ∧
    maxSafeVec P O f vs ≤ S + steps * (c_s * (M + 1) ^ d_s) ∧
    FramesBound O f M (S + steps * (c_s * (M + 1) ^ d_s)) fs ∧
    FramesChain vs0 vs fs ∧
    meas = 2 * lexCode M (normLengths P O f vs) + fs.length + 1) ∨
  (∃ (w : Word) (childVs : List Word) (fs : List (LinearFrame P O f L)),
    st = pairWord (true :: w) (pairWord [] (encodeLinearFrames fs)) ∧
    w.length ≤ S + steps * (c_s * (M + 1) ^ d_s) ∧
    EvalFOP P (.call f.1 (childVs.map wordToTerm)) (fun _ => []) w ∧
    FramesBound O f M (S + steps * (c_s * (M + 1) ^ d_s)) fs ∧
    FramesChain vs0 childVs fs ∧
    meas = fs.length) ∨
  (st = pairWord [false] (pairWord [] []) ∧
    (∀ w, ¬ EvalFOP P (.call f.1 (vs0.map wordToTerm)) (fun _ => []) w) ∧
    meas = 0)

/-- Advancing `steps` relaxes `FramesBound` monotonically. -/
theorem framesBound_mono {P : FOPProgram} {O : PredicativePathOrder P} {f : Fin P.numFuncs}
    {L : LowerSpec P O (O.rank f)} {M S₁ S₂ : Nat} (h : S₁ ≤ S₂)
    {fs : List (LinearFrame P O f L)} (hbd : FramesBound O f M S₁ fs) :
    FramesBound O f M S₂ fs :=
  fun fr hmem => ⟨(hbd fr hmem).1, le_trans (hbd fr hmem).2 h⟩

/-- Single-step preservation for `linearStep`: either `meas = 0` (fixed point) or `meas' < meas`
with `steps' = steps + 1`. -/
theorem linearStep_preserves (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (L : LowerSpec P O (O.rank f)) (hlin : O.isLinear f = true)
    (M S c_s d_s : Nat)
    (hc_s : ∀ r ∈ P.rules f, ∀ M', predTermAdd P O L.c0 L.d0 r.rhs M' ≤ c_s * (M' + 1) ^ d_s ∧
      ∀ a ∈ findRecArgs f.1 r.rhs, predTermAdd P O L.c0 L.d0 a M' ≤ c_s * (M' + 1) ^ d_s)
    {vs0 : List Word} {steps meas : Nat} {st : Word}
    (hinv : LinearStepInv P O f L M S c_s d_s vs0 steps meas st) :
    (meas = 0 ∧ LinearStepInv P O f L M S c_s d_s vs0 steps 0 st ∧
      linearStep P f L.eval st = st) ∨
    (0 < meas ∧ ∃ meas', meas' < meas ∧
      LinearStepInv P O f L M S c_s d_s vs0 (steps + 1) meas' (linearStep P f L.eval st)) := by
  let stepB := c_s * (M + 1) ^ d_s
  rcases hinv with ⟨vs, fs, rfl, hvs_len, hM, hS, hfs_bd, hfs_ch, rfl⟩ |
      ⟨w, childVs, fs, rfl, hw_len, hev_ch, hfs_bd, hfs_ch, rfl⟩ |
      ⟨rfl, hfail, rfl⟩
  · refine Or.inr ⟨Nat.succ_pos _, ?_⟩
    have hstep_eq : linearStep P f L.eval
        (pairWord [] (pairWord (encodeWordList vs) (encodeLinearFrames fs))) =
        pushDispatch P f L.eval 0 (P.rules f) (encodeWordList vs) (encodeLinearFrames fs) := by
      simp [linearStep]
    rw [hstep_eq]
    have hpush := pushDispatch_spec P O f L hlin M (S + steps * stepB) c_s d_s hc_s
      hvs_len hM hS 0 (P.rules f) (fun _ h => h) (fun k r hk => by simp [nthRule, hk])
      (encodeLinearFrames fs)
    cases hf : findRule (P.rules f) vs with
    | none =>
        have hp0 := hpush.1 hf
        have hnone_fail : ∀ w, ¬ EvalFOP P (.call f.1 (vs.map wordToTerm)) (fun _ => []) w := by
          intro w hev
          rw [evalFOP_call_wordToTerm_iff] at hev
          rcases hev with ⟨_, _, hfind, _⟩
          rw [hf] at hfind; cases hfind
        exact ⟨0, Nat.succ_pos _, Or.inr (Or.inr
          ⟨hp0, framesChain_fail_up hfs_ch hnone_fail, rfl⟩)⟩
    | some rsPair =>
        obtain ⟨r, σ⟩ := rsPair
        obtain ⟨hr_mem, hcases⟩ := hpush.2 r σ hf
        have hf_fail_of_rhs : (∀ v, ¬ EvalFOP P r.rhs σ v) →
            ∀ w, ¬ EvalFOP P (.call f.1 (vs.map wordToTerm)) (fun _ => []) w := by
          intro hno w hev
          rw [evalFOP_call_wordToTerm_iff] at hev
          rcases hev with ⟨r', σ', hfind', hrhs'⟩
          rw [hf, Option.some.injEq] at hfind'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfind'
          exact hno w hrhs'
        rcases hcases with ⟨hrc0, hbase⟩ | ⟨hrc1, idx', hidx', hrec⟩
        · rcases hbase with ⟨hp0, hno⟩ | ⟨v, hp0, hev_r, hv_len⟩
          · exact ⟨0, Nat.succ_pos _, Or.inr (Or.inr
              ⟨hp0, framesChain_fail_up hfs_ch (hf_fail_of_rhs hno), rfl⟩)⟩
          · have hev_call : EvalFOP P (.call f.1 (vs.map wordToTerm)) (fun _ => []) v :=
              evalFOP_call_wordToTerm_iff.mpr ⟨r, σ, hf, hev_r⟩
            have hstep_le : S + steps * (c_s * (M + 1) ^ d_s) ≤
                S + (steps + 1) * (c_s * (M + 1) ^ d_s) := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            have hfs_bd' : FramesBound O f M (S + (steps + 1) * (c_s * (M + 1) ^ d_s)) fs :=
              framesBound_mono hstep_le hfs_bd
            have hv' : v.length ≤ S + (steps + 1) * (c_s * (M + 1) ^ d_s) := by
              rw [Nat.add_mul, Nat.one_mul]; dsimp only [stepB] at hv_len; omega
            exact ⟨fs.length, by omega, Or.inr (Or.inl ⟨v, vs, fs, hp0, hv', hev_call,
              hfs_bd', hfs_ch, rfl⟩)⟩
        · rcases hrec with ⟨hp0, hno⟩ | ⟨vs', hvs'_len, hp0, hM', hlex', hS', hargs_ev⟩
          · exact ⟨0, Nat.succ_pos _, Or.inr (Or.inr
              ⟨hp0, framesChain_fail_up hfs_ch (hf_fail_of_rhs hno), rfl⟩)⟩
          · obtain ⟨acc, _, hm, rfl⟩ := findRule_some_mem hf
            let fr : LinearFrame P O f L :=
              ⟨r, idx', hidx', hrc1, acc, vs, vs', hvs_len, hvs'_len, hm, hf, hargs_ev⟩
            have hp0' : pushDispatch P f L.eval 0 (P.rules f) (encodeWordList vs)
                (encodeLinearFrames fs) =
                pairWord [] (pairWord (encodeWordList vs') (encodeLinearFrames (fr :: fs))) :=
              hp0
            have hstep_le : S + steps * (c_s * (M + 1) ^ d_s) ≤
                S + (steps + 1) * (c_s * (M + 1) ^ d_s) := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            have hfs_bd' : FramesBound O f M (S + (steps + 1) * (c_s * (M + 1) ^ d_s)) (fr :: fs) := by
              intro fr' hmem
              rcases List.mem_cons.mp hmem with rfl | hmem'
              · exact ⟨hM, le_trans hS hstep_le⟩
              · exact framesBound_mono hstep_le hfs_bd fr' hmem'
            have hS'' : maxSafeVec P O f vs' ≤ S + (steps + 1) * (c_s * (M + 1) ^ d_s) := by
              rw [Nat.add_mul, Nat.one_mul]; dsimp only [stepB] at hS'; omega
            have hlt_m : 2 * lexCode M (normLengths P O f vs') + (fr :: fs).length + 1 <
                2 * lexCode M (normLengths P O f vs) + fs.length + 1 := by
              simp only [List.length_cons]
              omega
            exact ⟨2 * lexCode M (normLengths P O f vs') + (fr :: fs).length + 1, hlt_m,
              Or.inl ⟨vs', fr :: fs, hp0', hvs'_len, hM', hS'', hfs_bd',
                ⟨rfl, hfs_ch⟩, rfl⟩⟩
  · cases fs with
    | nil =>
        have hfix : linearStep P f L.eval (pairWord (true :: w) (pairWord [] [])) =
            pairWord (true :: w) (pairWord [] []) := by
          simp [linearStep]
        exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨w, childVs, [], rfl, hw_len, hev_ch,
          hfs_bd, hfs_ch, rfl⟩), hfix⟩
    | cons fr fs' =>
        refine Or.inr ⟨Nat.succ_pos _, ?_⟩
        have hne_nil : (pairWord (encodeLinearFrame fr) (encodeLinearFrames fs')).isEmpty = false := by
          cases h : pairWord (encodeLinearFrame fr) (encodeLinearFrames fs') with
          | nil =>
              have hl := congrArg List.length h
              rw [pairWord_length, List.length_nil] at hl; omega
          | cons _ _ => rfl
        have hstep_eq : linearStep P f L.eval
            (pairWord (true :: w) (pairWord [] (encodeLinearFrames (fr :: fs')))) =
            let res := popDispatch P f L.eval (P.rules f) (List.replicate fr.idx true)
              (extractVarsPack fr.r.lhs (FOPPat.listVars fr.r.lhs) (encodeWordList fr.vs))
              (true :: w)
            if res.head? == some true then pairWord res (pairWord [] (encodeLinearFrames fs'))
            else pairWord [false] (pairWord [] []) := by
          dsimp only [linearStep, encodeLinearFrames]
          have hb_w : ((true :: w : Word).head? == some true) = true := rfl
          simp only [fstWord_pairWord, sndWord_pairWord, hb_w, ↓reduceIte, hne_nil,
            Bool.false_eq_true]
          simp only [encodeLinearFrame, fstWord_pairWord, sndWord_pairWord]
        have hpop_eq := popDispatch_replicate_eq P f L.eval fr.idx (P.rules f) fr.r
          (extractVarsPack fr.r.lhs (FOPPat.listVars fr.r.lhs) (encodeWordList fr.vs))
          (true :: w) fr.hidx
        rw [hpop_eq] at hstep_eq
        have hr := List.mem_of_getElem? (by simpa [nthRule] using fr.hidx)
        have hwf := P.rules_wf f fr.r hr
        have hpred := (O.rule_predicative f fr.r hr).1
        have hcalls := predicativeTerm_callsAllowed P O f fr.r.lhs fr.r.rhs hpred
        have henv := nthWord_extractVarsPack_all (by rw [hwf.1, fr.hvs_len]) hwf.2.1 fr.hm
        have hfr_bd := hfs_bd fr (List.mem_cons_self ..)
        obtain ⟨hbN, hbS⟩ := assocToEnv_bounds_of_match O f hwf.1 fr.hvs_len hwf.2.1 fr.hm
          hfr_bd.1 hfr_bd.2
        have hvarN : ∀ x, varBoundInLHS fr.r.lhs x = true →
            varIsSafeInLHS fr.r.lhs (fun j => if hj : j < P.arity f then O.isSafe f ⟨j, hj⟩ else true)
              x = false →
            (nthWord (varIndex x (FOPPat.listVars fr.r.lhs))
              (extractVarsPack fr.r.lhs (FOPPat.listVars fr.r.lhs)
                (encodeWordList fr.vs))).length ≤ M := fun x h1 h2 => by
          rw [henv x]; exact hbN x h1 h2
        have hvarS : ∀ x, varBoundInLHS fr.r.lhs x = true →
            (nthWord (varIndex x (FOPPat.listVars fr.r.lhs))
              (extractVarsPack fr.r.lhs (FOPPat.listVars fr.r.lhs)
                (encodeWordList fr.vs))).length ≤ max M (S + steps * stepB) := fun x h1 => by
          rw [henv x]; exact hbS x h1
        have hhole_spec : ∀ u, (true :: w : Word) = true :: u ↔
            EvalFOP P (.call f.1 (fr.argVals.map wordToTerm)) (fun _ => []) u := by
          intro u
          constructor
          · intro hu; cases hu; rw [hfs_ch.1]; exact hev_ch
          · intro hevu
            rw [← hfs_ch.1] at hev_ch
            rw [evalFOP_det hevu hev_ch]
        have hsnd := evalTermDynRec_unique_sound P O f L (FOPPat.listVars fr.r.lhs)
          (extractVarsPack fr.r.lhs (FOPPat.listVars fr.r.lhs) (encodeWordList fr.vs))
          (true :: w) (assocToEnv fr.acc) fr.argVals henv (Or.inr ⟨w, rfl⟩)
          hhole_spec fr.r.rhs fr.hrc hwf.2.2 hcalls fr.hargs_ev
        rcases hsnd.1 with hst_f | ⟨w', hw'⟩
        · have hb : (([false] : Word).head? == some true) = false := rfl
          rw [hst_f] at hstep_eq
          dsimp only at hstep_eq
          rw [hb] at hstep_eq
          simp only [Bool.false_eq_true, ↓reduceIte] at hstep_eq
          have hno_rhs : ∀ v, ¬ EvalFOP P fr.r.rhs (assocToEnv fr.acc) v := fun v hv => by
            have := (hsnd.2 v).mpr hv
            rw [hst_f] at this; cases this
          have hno_call : ∀ v, ¬ EvalFOP P (.call f.1 (fr.vs.map wordToTerm)) (fun _ => []) v := by
            intro v hev
            rw [evalFOP_call_wordToTerm_iff] at hev
            rcases hev with ⟨r', σ', hfind', hrhs'⟩
            rw [fr.hfind, Option.some.injEq] at hfind'
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfind'
            exact hno_rhs v hrhs'
          exact ⟨0, Nat.succ_pos _, Or.inr (Or.inr
            ⟨hstep_eq, framesChain_fail_up hfs_ch.2 hno_call, rfl⟩)⟩
        · have hb : ((true :: w').head? == some true) = true := rfl
          rw [hw'] at hstep_eq
          dsimp only at hstep_eq
          rw [hb] at hstep_eq
          simp only [↓reduceIte] at hstep_eq
          have hev_rhs := (hsnd.2 w').mp hw'
          have hev_fr : EvalFOP P (.call f.1 (fr.vs.map wordToTerm)) (fun _ => []) w' :=
            evalFOP_call_wordToTerm_iff.mpr ⟨fr.r, assocToEnv fr.acc, fr.hfind, hev_rhs⟩
          have hw'_dyn : evalTermFn L.eval (fun _ => true :: w) f.1 (FOPPat.listVars fr.r.lhs)
              fr.r.rhs (extractVarsPack fr.r.lhs (FOPPat.listVars fr.r.lhs)
                (encodeWordList fr.vs)) = true :: w' := by
            rw [← evalTermDynRec_eq_evalTermFn]; exact hw'
          have hbd := evalTermFn_safe_bound P O f L (fun _ => true :: w)
            (FOPPat.listVars fr.r.lhs)
            (extractVarsPack fr.r.lhs (FOPPat.listVars fr.r.lhs) (encodeWordList fr.vs))
            fr.r.lhs M (S + steps * stepB) (S + steps * stepB) hvarN hvarS
            (fun _ v hv => by cases hv; exact hw_len) fr.r.rhs w' hpred hw'_dyn
          have hstep := (hc_s fr.r hr M).1
          have hw'_len : w'.length ≤ S + (steps + 1) * (c_s * (M + 1) ^ d_s) := by
            rw [Nat.add_mul, Nat.one_mul]
            have hmx : max (S + steps * stepB) (S + steps * stepB) = S + steps * stepB := max_self _
            dsimp only [stepB] at hbd hmx
            omega
          have hstep_le : S + steps * (c_s * (M + 1) ^ d_s) ≤
              S + (steps + 1) * (c_s * (M + 1) ^ d_s) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have hfs_bd' : FramesBound O f M (S + (steps + 1) * (c_s * (M + 1) ^ d_s)) fs' :=
            framesBound_mono hstep_le fun fr' h => hfs_bd fr' (List.mem_cons_of_mem _ h)
          exact ⟨fs'.length, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨w', fr.vs, fs', hstep_eq, hw'_len, hev_fr, hfs_bd', hfs_ch.2, rfl⟩)⟩
  · have hfix : linearStep P f L.eval (pairWord [false] (pairWord [] [])) =
        pairWord [false] (pairWord [] []) := by
      simp [linearStep]
    exact Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, hfail, rfl⟩), hfix⟩

/-- Iteration closure for `linearStep`: bounds both accumulated `steps` and remaining `meas`,
reaching `meas = 0` once `t ≥ 2 * lexCode M (normLengths P O f vs0) + 1`. -/
theorem linearStep_iterate_inv (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (L : LowerSpec P O (O.rank f)) (hlin : O.isLinear f = true)
    (M S c_s d_s : Nat)
    (hc_s : ∀ r ∈ P.rules f, ∀ M', predTermAdd P O L.c0 L.d0 r.rhs M' ≤ c_s * (M' + 1) ^ d_s ∧
      ∀ a ∈ findRecArgs f.1 r.rhs, predTermAdd P O L.c0 L.d0 a M' ≤ c_s * (M' + 1) ^ d_s)
    {vs0 : List Word} (hvs_len : vs0.length = P.arity f)
    (hM : maxNormVec P O f vs0 ≤ M) (hS : maxSafeVec P O f vs0 ≤ S) :
    ∀ t : Nat, ∃ steps meas,
      steps + meas ≤ 2 * lexCode M (normLengths P O f vs0) + 1 ∧
      meas ≤ (2 * lexCode M (normLengths P O f vs0) + 1) - t ∧
      LinearStepInv P O f L M S c_s d_s vs0 steps meas
        (Nat.iterate (linearStep P f L.eval) t (pairWord [] (pairWord (encodeWordList vs0) [])))
  | 0 => by
      refine ⟨0, 2 * lexCode M (normLengths P O f vs0) + 1, by omega, by omega, ?_⟩
      exact Or.inl ⟨vs0, [], rfl, hvs_len, hM, by simpa using hS,
        (fun _ h => by cases h), rfl, by simp⟩
  | t + 1 => by
      obtain ⟨steps, meas, hsum, hm_t, hinv⟩ :=
        linearStep_iterate_inv P O f L hlin M S c_s d_s hc_s hvs_len hM hS t
      rw [Function.iterate_succ_apply']
      rcases linearStep_preserves P O f L hlin M S c_s d_s hc_s hinv with
        ⟨rfl, hinv0, hfix⟩ | ⟨hpos, meas', hlt, hinv'⟩
      · rw [hfix]
        exact ⟨steps, 0, by omega, Nat.zero_le _, hinv0⟩
      · exact ⟨steps + 1, meas', by omega, by omega, hinv'⟩

/-- Evaluates a linear predicative symbol `f` via polynomial-clock stack iteration. -/
def evalLinearFn (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (lower : Nat → Word → Word) (u : Word) : Word :=
  let u0 := canonArgs (P.arity f) 0 u
  let init := pairWord [] (pairWord u0 [])
  let fin := (linearClockWord P O f u0).foldl (fun st _ => linearStep P f lower st) init
  fstWord fin

/-- Word-length upper bound for any `LinearStepInv` state reachable within `B_steps` steps. -/
theorem linearStepInv_word_len_le {P : FOPProgram} (O : PredicativePathOrder P)
    (f : Fin P.numFuncs) {L : LowerSpec P O (O.rank f)} {M S c_s d_s B_steps : Nat}
    {vs0 : List Word} {steps meas : Nat} {st : Word}
    (hsteps : steps + meas ≤ B_steps)
    (hinv : LinearStepInv P O f L M S c_s d_s vs0 steps meas st) :
    st.length ≤
      2 * (S + B_steps * (c_s * (M + 1) ^ d_s) +
        (P.arity f) * (2 * max M (S + B_steps * (c_s * (M + 1) ^ d_s)) + 1) + 2) +
      B_steps * (2 * (2 * (P.rules f).length +
        maxRuleVarsLen (P.rules f) * (2 * max M (S + B_steps * (c_s * (M + 1) ^ d_s)) + 1) + 1) + 1) + 6 := by
  let S_max := S + B_steps * (c_s * (M + 1) ^ d_s)
  let F_max := B_steps * (2 * (2 * (P.rules f).length +
    maxRuleVarsLen (P.rules f) * (2 * max M S_max + 1) + 1) + 1)
  have hS_le : S + steps * (c_s * (M + 1) ^ d_s) ≤ S_max := by
    dsimp only [S_max]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) S
  rcases hinv with ⟨vs, fs, rfl, hvs_len, hM, hS, hfs_bd, _, hmeas⟩ |
      ⟨w, _, fs, rfl, hw_len, _, hfs_bd, _, hmeas⟩ |
      ⟨rfl, _, _⟩
  · have hw_vs : ∀ x ∈ vs, x.length ≤ max M S_max := by
      intro x hx
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hx
      let k' : Fin (P.arity f) := ⟨k, by rw [← hvs_len]; exact hk⟩
      have hgd : vs.getD k'.1 [] = x := by simp [k', List.getD, List.getElem?_eq_getElem hk, hget]
      cases hs : O.isSafe f k'
      · rw [← hgd]
        exact le_trans (norm_arg_le_maxNormVec O f vs k' hs) (le_trans hM (le_max_left _ _))
      · rw [← hgd]
        exact le_trans (safe_arg_le_maxSafeVec O f vs k' hs) (le_trans (le_trans hS hS_le) (le_max_right _ _))
    have hvs_pack := le_trans (encodeWordList_length_le (max M S_max) vs hw_vs)
      (by rw [hvs_len])
    have hfs_len : fs.length ≤ B_steps := by omega
    have hfs_pack := le_trans (encodeLinearFrames_length_le O f fs (framesBound_mono hS_le hfs_bd))
      (Nat.mul_le_mul_right _ hfs_len)
    simp only [pairWord_length, List.length_nil]
    dsimp only [S_max, F_max] at hvs_pack hfs_pack ⊢
    omega
  · have hfs_len : fs.length ≤ B_steps := by omega
    have hfs_pack := le_trans (encodeLinearFrames_length_le O f fs (framesBound_mono hS_le hfs_bd))
      (Nat.mul_le_mul_right _ hfs_len)
    simp only [pairWord_length, List.length_cons, List.length_nil]
    dsimp only [S_max, F_max] at hw_len hS_le hfs_pack ⊢
    omega
  · simp [pairWord_length]

/-- Folding a constant-state update `fun a _ => stepFn a` equals `Nat.iterate stepFn xs.length`. -/
theorem foldl_ignore_elem_eq_iterate {α β : Type} (stepFn : α → α) :
    ∀ (xs : List β) (acc : α), xs.foldl (fun a _ => stepFn a) acc = Nat.iterate stepFn xs.length acc
  | [], _ => rfl
  | _ :: xs, acc => by
      dsimp only [List.foldl_cons, List.length_cons]
      rw [foldl_ignore_elem_eq_iterate stepFn xs (stepFn acc), Function.iterate_succ_apply]

/-- `canonArgs (P.arity f) 0 u` encodes an `P.arity f`-tuple whose entries each have length `≤ u.length`. -/
theorem canonArgs_props (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs) (u : Word) :
    ∃ vs, canonArgs (P.arity f) 0 u = encodeWordList vs ∧
      vs.length = P.arity f ∧
      maxNormVec P O f vs ≤ u.length ∧
      maxSafeVec P O f vs ≤ u.length := by
  let vs := (List.range' 0 (P.arity f)).map fun j => nthWord j u
  refine ⟨vs, canonArgs_eq_encodeWordList (P.arity f) 0 u, by simp [vs], ?_, ?_⟩
  · apply maxNormVec_le O f vs u.length
    intro i _
    cases h : vs[i.1]? with
    | none => simp [List.getD, h]
    | some w =>
        have hw : w ∈ vs := List.mem_of_getElem? h
        simp only [vs, List.mem_map] at hw
        rcases hw with ⟨j, _, rfl⟩
        simp [List.getD, h, nthWord_length_le]
  · apply maxSafeVec_le O f vs u.length
    intro i _
    cases h : vs[i.1]? with
    | none => simp [List.getD, h]
    | some w =>
        have hw : w ∈ vs := List.mem_of_getElem? h
        simp only [vs, List.mem_map] at hw
        rcases hw with ⟨j, _, rfl⟩
        simp [List.getD, h, nthWord_length_le]

/-- `CorePolyTimeFn` closure for `evalLinearFn`. -/
theorem core_evalLinearFn (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (L : LowerSpec P O (O.rank f)) (hlin : O.isLinear f = true) :
    CorePolyTimeFn (evalLinearFn P O f L.eval) := by
  obtain ⟨c_s, d_s, hc_s0, hc_s⟩ := rules_uniform_step_poly P O f L (P.rules f)
  let m := (O.normIdxs f).length
  let u0Fn := canonArgs (P.arity f) 0
  let xsFn : Word → Word := fun u => linearClockWord P O f (u0Fn u)
  let initFn : Word → Word := fun u => pairWord [] (pairWord (u0Fn u) [])
  let stepFn : Bool → Word → Word → Word := fun _ st _ => linearStep P f L.eval st
  let Inv : Word → Word → Prop := fun u st =>
    ∃ vs0 steps meas,
      u0Fn u = encodeWordList vs0 ∧ vs0.length = P.arity f ∧
      maxNormVec P O f vs0 ≤ u.length ∧ maxSafeVec P O f vs0 ≤ u.length ∧
      steps + meas ≤ 2 * (u.length + 1) ^ m + 1 ∧
      LinearStepInv P O f L u.length u.length c_s d_s vs0 steps meas st
  have hu0 : CorePolyTimeFn u0Fn := core_canonArgs (P.arity f) 0
  have hxs : CorePolyTimeFn xsFn := core_comp (core_linearClockWord P O f) hu0
  have hinit : CorePolyTimeFn initFn := core_pair (core_const []) (core_pair hu0 (core_const []))
  have hstep : CorePolyTimeFn (fun p =>
      stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_linearStep P O f L hlin (core_fst_of core_snd)
  let deg1 := m + d_s + 1
  let degB := m + deg1
  let C_w := 2 * (1 + 3 * c_s) + 1
  let C_fr := 2 * (P.rules f).length + maxRuleVarsLen (P.rules f) * C_w + 1
  let coeffB := 2 * ((1 + 3 * c_s) + (P.arity f) * C_w + 2) + 3 * (2 * C_fr + 1) + 6
  have hP0 : ∀ u, Inv u (initFn u) := by
    intro u
    obtain ⟨vs0, henc, hlen0, hM0, hS0⟩ := canonArgs_props P O f u
    refine ⟨vs0, 0, 2 * lexCode u.length (normLengths P O f vs0) + 1, henc, hlen0, hM0, hS0, ?_, ?_⟩
    · have hlen_nl : (normLengths P O f vs0).length = m := by simp [normLengths, m]
      have hlex := lexCode_lt_pow u.length (normLengths P O f vs0) fun a ha => by
        simp only [normLengths, List.mem_map] at ha
        rcases ha with ⟨p, hp, rfl⟩
        obtain ⟨hp_lt, hpS⟩ := (O.normIdxs_wf f p).mp hp
        exact le_trans (norm_arg_le_maxNormVec O f vs0 ⟨p, hp_lt⟩ hpS) hM0
      rw [hlen_nl] at hlex
      omega
    · refine Or.inl ⟨vs0, [], ?_, hlen0, hM0, by simpa using hS0,
        (fun _ h => by cases h), rfl, by simp⟩
      dsimp only [initFn, encodeLinearFrames, u0Fn]
      rw [henc]
  have hPstep : ∀ u b st, Inv u st →
      st.length ≤ coeffB * (u.length + 1) ^ degB ∧ Inv u (stepFn b st u) := by
    intro u _ st ⟨vs0, steps, meas, henc, hlen0, hM0, hS0, hsum, hinv⟩
    have hlen_inv := linearStepInv_word_len_le O f hsum hinv
    let n := u.length + 1
    have hn : 1 ≤ n := Nat.succ_pos _
    have hpow_ge1 : ∀ k, 1 ≤ n ^ k := fun k => Nat.pow_pos hn
    have hpow_m : n ^ m ≤ n ^ deg1 := Nat.pow_le_pow_right hn (by omega)
    have hpow_deg1 : n ^ deg1 ≤ n ^ degB := Nat.pow_le_pow_right hn (by omega)
    have hpow_mds : n ^ m * n ^ d_s ≤ n ^ deg1 := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right hn (by omega)
    have hpow_1 : u.length ≤ n ^ deg1 := le_trans (by rw [Nat.pow_one]; dsimp only [n]; omega)
      (Nat.pow_le_pow_right hn (by omega))
    have hbound_st : st.length ≤ coeffB * n ^ degB := by
      have hm1 : 2 * n ^ m + 1 ≤ 3 * n ^ m := by
        have := hpow_ge1 m; omega
      have hmul : (2 * n ^ m + 1) * (c_s * n ^ d_s) ≤ (3 * c_s) * n ^ deg1 := by
        calc (2 * n ^ m + 1) * (c_s * n ^ d_s)
            ≤ (3 * n ^ m) * (c_s * n ^ d_s) := Nat.mul_le_mul_right _ hm1
          _ = (3 * c_s) * (n ^ m * n ^ d_s) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm (n ^ m), Nat.mul_assoc]
          _ ≤ (3 * c_s) * n ^ deg1 := Nat.mul_le_mul_left _ hpow_mds
      have hS_max_le : u.length + (2 * n ^ m + 1) * (c_s * n ^ d_s) ≤
          (1 + 3 * c_s) * n ^ deg1 := by
        calc u.length + (2 * n ^ m + 1) * (c_s * n ^ d_s)
            ≤ 1 * n ^ deg1 + (3 * c_s) * n ^ deg1 := by
              rw [Nat.one_mul]; exact Nat.add_le_add hpow_1 hmul
          _ = (1 + 3 * c_s) * n ^ deg1 := (Nat.add_mul _ _ _).symm
      have hmx_le : max u.length (u.length + (2 * n ^ m + 1) * (c_s * n ^ d_s)) ≤
          (1 + 3 * c_s) * n ^ deg1 := max_le (le_trans hpow_1 (by
            have := Nat.mul_le_mul_right (n ^ deg1) (show 1 ≤ 1 + 3 * c_s by omega)
            simpa using this)) hS_max_le
      have h2m : 2 * max u.length (u.length + (2 * n ^ m + 1) * (c_s * n ^ d_s)) + 1 ≤
          C_w * n ^ deg1 := by
        have h1d := hpow_ge1 deg1
        calc 2 * max u.length (u.length + (2 * n ^ m + 1) * (c_s * n ^ d_s)) + 1
            ≤ 2 * ((1 + 3 * c_s) * n ^ deg1) + 1 * n ^ deg1 := by
              rw [Nat.one_mul]; exact Nat.add_le_add (Nat.mul_le_mul_left 2 hmx_le) h1d
          _ = C_w * n ^ deg1 := by
              dsimp only [C_w]; rw [← Nat.mul_assoc, ← Nat.add_mul]
      have hp1 : (P.arity f) * (2 * max u.length
          (u.length + (2 * n ^ m + 1) * (c_s * n ^ d_s)) + 1) ≤ ((P.arity f) * C_w) * n ^ deg1 := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h2m
      have hblk : 2 * (2 * (P.rules f).length + maxRuleVarsLen (P.rules f) *
          (2 * max u.length (u.length + (2 * n ^ m + 1) * (c_s * n ^ d_s)) + 1) + 1) + 1 ≤
          (2 * C_fr + 1) * n ^ deg1 := by
        have h1d := hpow_ge1 deg1
        have hmr : maxRuleVarsLen (P.rules f) * (2 * max u.length
            (u.length + (2 * n ^ m + 1) * (c_s * n ^ d_s)) + 1) ≤
            (maxRuleVarsLen (P.rules f) * C_w) * n ^ deg1 := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h2m
        have h2r : 2 * (P.rules f).length ≤ (2 * (P.rules f).length) * n ^ deg1 :=
          Nat.le_mul_of_pos_right _ h1d
        have hsum1 : 2 * (P.rules f).length + maxRuleVarsLen (P.rules f) *
            (2 * max u.length (u.length + (2 * n ^ m + 1) * (c_s * n ^ d_s)) + 1) + 1 ≤
            C_fr * n ^ deg1 := by
          calc _ ≤ (2 * (P.rules f).length) * n ^ deg1 +
                (maxRuleVarsLen (P.rules f) * C_w) * n ^ deg1 + 1 * n ^ deg1 := by
                rw [Nat.one_mul]; exact Nat.add_le_add (Nat.add_le_add h2r hmr) h1d
            _ = C_fr * n ^ deg1 := by
                dsimp only [C_fr]; rw [← Nat.add_mul, ← Nat.add_mul]
        calc 2 * (2 * (P.rules f).length + maxRuleVarsLen (P.rules f) *
              (2 * max u.length (u.length + (2 * n ^ m + 1) * (c_s * n ^ d_s)) + 1) + 1) + 1
            ≤ 2 * (C_fr * n ^ deg1) + 1 * n ^ deg1 := by
              rw [Nat.one_mul]; exact Nat.add_le_add (Nat.mul_le_mul_left 2 hsum1) h1d
          _ = (2 * C_fr + 1) * n ^ deg1 := by rw [← Nat.mul_assoc, ← Nat.add_mul]
      have hf1 : (2 * n ^ m + 1) * (2 * (2 * (P.rules f).length + maxRuleVarsLen (P.rules f) *
          (2 * max u.length (u.length + (2 * n ^ m + 1) * (c_s * n ^ d_s)) + 1) + 1) + 1) ≤
          (3 * (2 * C_fr + 1)) * n ^ degB := by
        calc (2 * n ^ m + 1) * _
            ≤ (3 * n ^ m) * _ := Nat.mul_le_mul_right _ hm1
          _ ≤ (3 * n ^ m) * ((2 * C_fr + 1) * n ^ deg1) := Nat.mul_le_mul_left _ hblk
          _ = (3 * (2 * C_fr + 1)) * (n ^ m * n ^ deg1) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm (n ^ m), Nat.mul_assoc]
          _ = (3 * (2 * C_fr + 1)) * n ^ degB := by
              rw [← Nat.pow_add]
      have hhead0 : 2 * (u.length + (2 * n ^ m + 1) * (c_s * n ^ d_s) +
          (P.arity f) * (2 * max u.length (u.length + (2 * n ^ m + 1) * (c_s * n ^ d_s)) + 1) + 2) ≤
          (2 * ((1 + 3 * c_s) + (P.arity f) * C_w + 2)) * n ^ degB := by
        have h1d := hpow_ge1 deg1
        have h2c : 2 ≤ 2 * n ^ deg1 := Nat.le_mul_of_pos_right 2 h1d
        have h1b : u.length + (2 * n ^ m + 1) * (c_s * n ^ d_s) +
            (P.arity f) * (2 * max u.length (u.length + (2 * n ^ m + 1) * (c_s * n ^ d_s)) + 1) + 2 ≤
            ((1 + 3 * c_s) + (P.arity f) * C_w + 2) * n ^ deg1 := by
          calc _ ≤ (1 + 3 * c_s) * n ^ deg1 + ((P.arity f) * C_w) * n ^ deg1 + 2 * n ^ deg1 :=
                Nat.add_le_add (Nat.add_le_add hS_max_le hp1) h2c
            _ = ((1 + 3 * c_s) + (P.arity f) * C_w + 2) * n ^ deg1 := by
                rw [← Nat.add_mul, ← Nat.add_mul]
        calc 2 * (u.length + (2 * n ^ m + 1) * (c_s * n ^ d_s) +
              (P.arity f) * (2 * max u.length (u.length + (2 * n ^ m + 1) * (c_s * n ^ d_s)) + 1) + 2)
            ≤ 2 * (((1 + 3 * c_s) + (P.arity f) * C_w + 2) * n ^ deg1) := Nat.mul_le_mul_left 2 h1b
          _ = (2 * ((1 + 3 * c_s) + (P.arity f) * C_w + 2)) * n ^ deg1 := (Nat.mul_assoc _ _ _).symm
          _ ≤ (2 * ((1 + 3 * c_s) + (P.arity f) * C_w + 2)) * n ^ degB :=
              Nat.mul_le_mul_left _ hpow_deg1
      have h6c : 6 ≤ 6 * n ^ degB := Nat.le_mul_of_pos_right 6 (hpow_ge1 degB)
      have hlen_inv' : st.length ≤
          2 * (u.length + (2 * n ^ m + 1) * (c_s * n ^ d_s) +
            (P.arity f) * (2 * max u.length (u.length + (2 * n ^ m + 1) * (c_s * n ^ d_s)) + 1) + 2) +
          (2 * n ^ m + 1) * (2 * (2 * (P.rules f).length +
            maxRuleVarsLen (P.rules f) * (2 * max u.length
              (u.length + (2 * n ^ m + 1) * (c_s * n ^ d_s)) + 1) + 1) + 1) + 6 := hlen_inv
      calc st.length
          ≤ (2 * ((1 + 3 * c_s) + (P.arity f) * C_w + 2)) * n ^ degB +
              (3 * (2 * C_fr + 1)) * n ^ degB + 6 * n ^ degB :=
            le_trans hlen_inv' (Nat.add_le_add (Nat.add_le_add hhead0 hf1) h6c)
        _ = coeffB * n ^ degB := by
            dsimp only [coeffB]; rw [← Nat.add_mul, ← Nat.add_mul]
    refine ⟨hbound_st, ?_⟩
    rcases linearStep_preserves P O f L hlin u.length u.length c_s d_s hc_s hinv with
      ⟨_, hinv0, hfix⟩ | ⟨_, meas', hlt, hinv'⟩
    · refine ⟨vs0, steps, 0, henc, hlen0, hM0, hS0, by omega, ?_⟩
      dsimp only [stepFn]; rw [hfix]; exact hinv0
    · exact ⟨vs0, steps + 1, meas', henc, hlen0, hM0, hS0, by omega, hinv'⟩
  have hloop := core_loopBits_bounded hxs hinit hstep Inv coeffB degB hP0 hPstep
  exact (core_fst_of hloop).of_eq fun _ => rfl

/-- Exact functional correctness and additive safe-size polynomial bound for `evalLinearFn`. -/
theorem evalLinearFn_spec (P : FOPProgram) (O : PredicativePathOrder P) (f : Fin P.numFuncs)
    (L : LowerSpec P O (O.rank f)) (hlin : O.isLinear f = true) :
    ∃ c d : Nat, 1 ≤ c ∧ ∀ (vs : List Word), vs.length = P.arity f →
      (∀ v, evalLinearFn P O f L.eval (encodeWordList vs) = true :: v ↔
        EvalFOP P (.call f.1 (vs.map wordToTerm)) (fun _ => []) v) ∧
      (evalLinearFn P O f L.eval (encodeWordList vs) = [false] ∨
        ∃ v, evalLinearFn P O f L.eval (encodeWordList vs) = true :: v) ∧
      (∀ v, evalLinearFn P O f L.eval (encodeWordList vs) = true :: v →
        v.length ≤ maxSafeVec P O f vs + c * (maxNormVec P O f vs + 1) ^ d) := by
  obtain ⟨c_s, d_s, hc_s0, hc_s⟩ := rules_uniform_step_poly P O f L (P.rules f)
  let m := (O.normIdxs f).length
  refine ⟨3 * c_s, m + d_s, by omega, fun vs hvs_len => ?_⟩
  let M := maxNormVec P O f vs
  let S := maxSafeVec P O f vs
  have hu0 : canonArgs (P.arity f) 0 (encodeWordList vs) = encodeWordList vs := by
    simpa using canonArgs_encodeWordList (P.arity f) 0 vs (by simpa using hvs_len.symm)
  have hclock_ge : 2 * lexCode M (normLengths P O f vs) + 1 ≤
      (linearClockWord P O f (encodeWordList vs)).length := by
    have hlex := lexCode_lt_pow M (normLengths P O f vs) fun a ha => by
      simp only [normLengths, List.mem_map] at ha
      rcases ha with ⟨p, hp, rfl⟩
      obtain ⟨hp_lt, hpS⟩ := (O.normIdxs_wf f p).mp hp
      exact norm_arg_le_maxNormVec O f vs ⟨p, hp_lt⟩ hpS
    have hlen_nl : (normLengths P O f vs).length = m := by simp [normLengths, m]
    rw [hlen_nl] at hlex
    have hsum_lo := (sumNormWord_bounds P O f vs).1
    have hpow_lo : (M + 1) ^ m ≤ (sumNormWord P O f (encodeWordList vs)).length ^ m :=
      Nat.pow_le_pow_left hsum_lo m
    rw [linearClockWord_length]
    have h1m : 1 ≤ (M + 1) ^ m := Nat.pow_pos (Nat.succ_pos M)
    change 2 * lexCode M (normLengths P O f vs) + 1 ≤
      5 * (sumNormWord P O f (encodeWordList vs)).length ^ m
    omega
  obtain ⟨steps, meas, hsum, hm_t, hinv⟩ :=
    linearStep_iterate_inv P O f L hlin M S c_s d_s hc_s hvs_len (le_refl M) (le_refl S)
      (linearClockWord P O f (encodeWordList vs)).length
  have hmeas0 : meas = 0 := by omega
  subst hmeas0
  have hev_eq : evalLinearFn P O f L.eval (encodeWordList vs) =
      fstWord (Nat.iterate (linearStep P f L.eval)
        (linearClockWord P O f (encodeWordList vs)).length
        (pairWord [] (pairWord (encodeWordList vs) []))) := by
    dsimp only [evalLinearFn]
    rw [hu0, foldl_ignore_elem_eq_iterate]
  rw [hev_eq]
  rcases hinv with ⟨_, _, _, _, _, _, _, _, hbad⟩ |
      ⟨w, childVs, fs, hst, hw_len, hev_ch, _, hch, hfs_len⟩ |
      ⟨hst, hfail, _⟩
  · omega
  · have hfs0 : fs = [] := List.eq_nil_of_length_eq_zero hfs_len.symm
    rw [hfs0] at hch
    have hch_eq : childVs = vs := hch
    rw [hch_eq] at hev_ch
    rw [hst, fstWord_pairWord]
    refine ⟨fun v => ⟨fun hv => by cases hv; exact hev_ch, fun hv => by rw [evalFOP_det hv hev_ch]⟩,
      Or.inr ⟨w, rfl⟩, fun v hv => ?_⟩
    cases hv
    have hlex := lexCode_lt_pow M (normLengths P O f vs) fun a ha => by
      simp only [normLengths, List.mem_map] at ha
      rcases ha with ⟨p, hp, rfl⟩
      obtain ⟨hp_lt, hpS⟩ := (O.normIdxs_wf f p).mp hp
      exact norm_arg_le_maxNormVec O f vs ⟨p, hp_lt⟩ hpS
    have hlen_nl : (normLengths P O f vs).length = m := by simp [normLengths, m]
    rw [hlen_nl] at hlex
    have h1m : 1 ≤ (M + 1) ^ m := Nat.pow_pos (Nat.succ_pos M)
    have hsteps_le : steps ≤ 3 * (M + 1) ^ m := by omega
    calc w.length
        ≤ S + steps * (c_s * (M + 1) ^ d_s) := hw_len
      _ ≤ S + (3 * (M + 1) ^ m) * (c_s * (M + 1) ^ d_s) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hsteps_le) S
      _ = S + (3 * c_s) * ((M + 1) ^ m * (M + 1) ^ d_s) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm ((M + 1) ^ m), Nat.mul_assoc]
      _ = maxSafeVec P O f vs + (3 * c_s) * (maxNormVec P O f vs + 1) ^ (m + d_s) := by
          rw [← Nat.pow_add]
  · rw [hst, fstWord_pairWord]
    exact ⟨fun v => ⟨(fun h => by cases h), (fun hv => False.elim (hfail v hv))⟩,
      Or.inl rfl, fun v h => by cases h⟩

end StackAndDPEvaluators

end PNP.BonfanteMarionSupInterpretations
