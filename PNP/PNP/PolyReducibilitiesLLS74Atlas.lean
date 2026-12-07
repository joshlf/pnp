/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LLS74PolyReducibilityLatticeCore
import PNP.LLS74ExpDiagonalSeparationCore
import PNP.LLS74CompleteLatticeAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Atlas of Ladner–Lynch–Selman (1974) Polynomial-Time Reducibilities

This atlas unites the concrete Ladner–Lynch–Selman (1974) polynomial-time reducibility lattice
(`PNP.LLS74PolyReducibilityLatticeCore`, `PNP.LLS74ExpDiagonalSeparationCore`,
`PNP.LLS74CompleteLatticeAndSharpnessTheorem`) with five live modules of the `PNP` library via
explicit, non-vacuous structural bridges:

1. **Regular Languages & Finite Automata (`PNP.FiniteAutomata`):** Every finite-list DFA decider
   `PNP.FiniteAutomata.decideWord words` lies in concrete clocked `InP` (`decideWord_inP`), so its
   accepted regular language collapses all eight polynomial-time reducibilities into `RedM` on any
   non-trivial target (`finiteAutomata_decideWord_collapses_lls_lattice`), contrasting finite-prefix
   regular diagonal languages (`diagonal_language_regular`) with infinite `E`-diagonalization.
2. **Effective Reduction Enumeration & Proof Verification (`PNP.ComputablePeanoProof`):** Pairs the
   injective binary transducer codec (`decodeProg_encodeProg`) and computable stage enumeration
   (`exists_stage_code_pair`) with primitive-recursive Peano proof verification
   (`primrecRel_proof_peano`, `primrecPred_badCode`), encoding `checkProofPeanoNat` as a concrete
   binary language `peanoProofLang` whose complement `1-tt`-reduces to itself.
3. **Adaptive `≤_T^p` Pointer-Chasing Compiled into Alternating Machines
   (`PNP.CKSAPTimeEqPSPACETheorem`):** Compiles the adaptive `≤_T^p` pointer-chase language
   `chaseLang A` directly into a configuration-graph `CKSAlternatingTMCore.ATM` (`chaseATM`),
   proving exact agreement with both `ATM.eval` and the path-replay space evaluator `dfsEval` at
   depth `|x|`, paired with `sigma_in_dspace`.
4. **`TQBF` Downward Self-Reduction as Concrete `≤_{2-tt}^p` / `≤_{pos}^p` / `≤_T^p`
   (`PNP.SelfReduciblePSPACE`):** Realizes the 2-call downward Bellman step of `evalQBF`
   (`passesQBFLocalTests_iff_correct`) via a clocked `RedKTT 2` and `RedPosTT` (hence `RedT`)
   reduction `qbfBranchLang ≤ qbfWord` (`qbfBranchLang_redKTT2_and_redPosTT`), linking the monotone
   positive branch of the LLS lattice to self-reducible `PSPACE`.
5. **Grand Barrier & Unconditional Separation Synthesis (`PNP.GrandBarrierSynthesis`):** Unites the
   complete LLS 1974 `E`-lattice, `P`-collapse, `NP`-closure contrast, and sharpness witnesses with
   the clean unconditional constructive circuit lower bounds (`unconditional_constructive_separations_choice_free`)
   and the four-barrier panorama (`four_barrier_and_escape_route_synthesis`).

**Scope.** Every bridge is proved constructively or within standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`), using only concrete clocked transducers, DFAs,
configuration-graph alternating machines, and prenex `QBF` evaluators. Open complexity-class
separations (`P ≠ NP`, `NP ≠ co-NP`, `P ≠ PSPACE`) remain open and are not claimed.
-/

namespace PNP.PolyReducibilitiesLLS74Atlas

open PNP.LLS74PolyReducibilityLatticeCore
open PNP.LLS74ExpDiagonalSeparationCore
open PNP.LLS74CompleteLatticeAndSharpnessTheorem

/-! ## Bridge 1: `PNP.FiniteAutomata` — Regular Languages Collapse the LLS Lattice into `P` -/

/-- Every finite-list DFA decision function `PNP.FiniteAutomata.decideWord words` lies in concrete
clocked polynomial time `InP`. -/
theorem decideWord_inP (words : List Word) : InP (PNP.FiniteAutomata.decideWord words) := by
  refine ⟨fun x => [(decodeWordList (encodeWordList words)).contains x],
    polyFn_wordListContains (polyFn_const (encodeWordList words)) polyFn_id, fun x => ?_⟩
  rw [wordToBool_singleton, decodeWordList_encodeWordList]
  cases h : PNP.FiniteAutomata.decideWord words x with
  | true =>
      have hmem : x ∈ words := (PNP.FiniteAutomata.decideWord_iff words x).mp h
      exact List.elem_eq_true_of_mem hmem
  | false =>
      cases hc : words.contains x with
      | false => rfl
      | true =>
          have hmem : x ∈ words := List.mem_of_elem_eq_true hc
          have hdec := (PNP.FiniteAutomata.decideWord_iff words x).mpr hmem
          rw [h] at hdec; cases hdec

/-- **Atlas Bridge 1 (`PNP.FiniteAutomata`):** Any finite-list regular language decided by
`PNP.FiniteAutomata.decideWord words` is simultaneously regular (`list_language_regular`) and in
`InP`, collapsing all eight LLS reducibilities into `RedM` on any non-trivial target `B`, while
finite-prefix diagonalizations (`diagonal_language_regular`) stay regular in contrast to the
unconditional `E`-separations of LLS 1974. -/
theorem finiteAutomata_decideWord_collapses_lls_lattice (words : List Word)
    (B : Lang) (hB : ∃ b₀ b₁ : Word, B b₀ = false ∧ B b₁ = true) :
    InP (PNP.FiniteAutomata.decideWord words) ∧
    (RedM (PNP.FiniteAutomata.decideWord words) B ∧
     Red1TT (PNP.FiniteAutomata.decideWord words) B ∧
     RedCTT (PNP.FiniteAutomata.decideWord words) B ∧
     RedDTT (PNP.FiniteAutomata.decideWord words) B ∧
     RedBTT (PNP.FiniteAutomata.decideWord words) B ∧
     RedPosTT (PNP.FiniteAutomata.decideWord words) B ∧
     RedTT (PNP.FiniteAutomata.decideWord words) B ∧
     RedT (PNP.FiniteAutomata.decideWord words) B) ∧
    Language.IsRegular {w : Word | w ∈ words} ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({input | PNP.FiniteDiagonal.language run p input = true} : Language Bool)) := by
  have hP := decideWord_inP words
  exact ⟨hP, (all_poly_reducibilities_collapse_on_P hP hB).1,
    PNP.FiniteAutomata.list_language_regular words,
    fun run p => PNP.FiniteAutomata.diagonal_language_regular run p⟩

/-! ## Bridge 2: `PNP.ComputablePeanoProof` — Effective Enumeration & Proof Verification -/

/-- Binary-word encoding of the primitive-recursive Peano proof checker `checkProofPeanoNat`:
accepts `pairWord (natToWord d) (natToWord φ)` iff `d` encodes a `Peano` derivation of `φ`. -/
def peanoProofLang : Lang := fun w =>
  match unpairWord w with
  | none => false
  | some (dW, fW) => PNP.ComputablePeanoProof.checkProofPeanoNat (wordToNat dW) (wordToNat fW)

/-- Exact correspondence between `peanoProofLang` on encoded numeral pairs and `Peano` proofs. -/
theorem peanoProofLang_iff (d φ : Nat) :
    peanoProofLang (pairWord (natToWord d) (natToWord φ)) = true ↔
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat) FFL.FirstOrder.Arithmetic.Peano d φ := by
  simp only [peanoProofLang, unpairWord_pairWord, wordToNat_natToWord]
  exact PNP.ComputablePeanoProof.checkProofPeanoNat_iff d φ

/-- **Atlas Bridge 2 (`PNP.ComputablePeanoProof`):** Unites the injective binary transducer codec
(`decodeProg_encodeProg`) and effective reduction-pair enumeration (`exists_stage_code_pair`) with
the primitive-recursive Peano proof verifier (`primrecRel_proof_peano`, `primrecPred_badCode`) and
`1-tt` complement self-reducibility of `peanoProofLang`. -/
theorem effective_reduction_enumeration_and_peano_proof_bridge :
    (∀ p : LLSProg, decodeProg (encodeProg p) = p) ∧
    (∀ d φ : Nat, peanoProofLang (pairWord (natToWord d) (natToWord φ)) = true ↔
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat) FFL.FirstOrder.Arithmetic.Peano d φ) ∧
    Red1TT (complLang peanoProofLang) peanoProofLang ∧
    PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat) FFL.FirstOrder.Arithmetic.Peano) ∧
    PrimrecPred PNP.FiniteObstruction.badCode :=
  ⟨decodeProg_encodeProg, peanoProofLang_iff, red1TT_compl_self peanoProofLang,
   PNP.ComputablePeanoProof.primrecRel_proof_peano,
   PNP.ComputablePeanoProof.primrecPred_badCode⟩

/-! ## Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` — Adaptive `≤_T^p` Compiled into `ATM` & `dfsEval` -/

/-- Compile the adaptive `≤_T^p` pointer-chasing oracle tree (`chasePath A x`) into a
configuration-graph alternating machine `CKSAlternatingTMCore.ATM (Nat × Word)` whose state
`(rem, pref)` holds the remaining chase depth `rem` and current pointer prefix `pref`. -/
def chaseATM (A : Lang) (x : Word) : PNP.CKSAlternatingTMCore.ATM (Nat × Word) where
  mode
    | (0, pref) => if A (pairWord x pref) then .acc else .rej
    | (_ + 1, _) => .exist
  next
    | (0, _) => []
    | (rem + 1, pref) => [(rem, pref ++ [A (pairWord x pref)])]

/-- Exact simulation invariant: evaluating `chaseATM A x` for `m` steps from `(m, chasePath A x k)`
computes `A (pairWord x (chasePath A x (k + m)))`. -/
theorem chaseATM_eval_eq (A : Lang) (x : Word) :
    ∀ (m k : Nat),
      (chaseATM A x).eval m (m, chasePath A x k) = A (pairWord x (chasePath A x (k + m))) := by
  intro m; induction m with
  | zero =>
      intro k
      simp only [Nat.add_zero]
      cases hA : A (pairWord x (chasePath A x k)) with
      | true =>
          exact (PNP.CKSAlternatingTMCore.ATM.eval_zero_iff (chaseATM A x) (0, chasePath A x k)).mpr
            (by simp [chaseATM, hA])
      | false =>
          cases hev : (chaseATM A x).eval 0 (0, chasePath A x k) with
          | false => rfl
          | true =>
              have := (PNP.CKSAlternatingTMCore.ATM.eval_zero_iff (chaseATM A x) (0, chasePath A x k)).mp hev
              simp [chaseATM, hA] at this
  | succ m ih =>
      intro k
      have hm : (chaseATM A x).mode (m + 1, chasePath A x k) = .exist := rfl
      have hsucc := PNP.CKSAlternatingTMCore.ATM.eval_succ_exist (M := chaseATM A x)
        (c := (m + 1, chasePath A x k)) m hm
      have hstep : chasePath A x k ++ [A (pairWord x (chasePath A x k))] = chasePath A x (k + 1) := rfl
      have hadd : k + (m + 1) = (k + 1) + m := by omega
      rw [hadd]
      cases hev : (chaseATM A x).eval (m + 1) (m + 1, chasePath A x k) with
      | true =>
          obtain ⟨d, hd, hdt⟩ := hsucc.mp hev
          simp only [chaseATM, List.mem_singleton] at hd
          rw [hd, hstep, ih (k + 1)] at hdt
          exact hdt.symm
      | false =>
          cases hA : A (pairWord x (chasePath A x ((k + 1) + m))) with
          | false => rfl
          | true =>
              have hmem : (m, chasePath A x (k + 1)) ∈ (chaseATM A x).next (m + 1, chasePath A x k) := by
                simp [chaseATM, hstep]
              have ht := hsucc.mpr ⟨(m, chasePath A x (k + 1)), hmem, by rw [ih (k + 1)]; exact hA⟩
              rw [hev] at ht; cases ht

/-- **Atlas Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** The adaptive `≤_T^p` pointer-chase language
`chaseLang A` compiles directly into `chaseATM A x`, agreeing with both `ATM.eval` and the CKS
path-replay space evaluator `dfsEval` at stack depth `|x|`, paired with `sigma_in_dspace` and the
`≤_{tt}^p ⊊ ≤_T^p` separation in `E`. -/
theorem adaptive_turing_chase_cks_atm_bridge :
    (∀ (A : Lang) (x : Word),
      (chaseATM A x).eval x.length (x.length, []) = chaseLang A x ∧
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (chaseATM A x) (x.length, []) x.length [] = chaseLang A x) ∧
    (∃ A B : Lang, InE A ∧ InE B ∧ RedT B A ∧ ¬ RedTT B A) ∧
    (∀ (m : Nat) (V : List (List Bool) → Bool) (k : Nat) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex [])) := by
  refine ⟨fun A x => ?_, sep_tt_strict_T_in_E, fun m V k ex =>
    (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩
  have h1 := chaseATM_eval_eq A x x.length 0
  simp only [Nat.zero_add, chasePath] at h1
  refine ⟨h1, ?_⟩
  rw [PNP.CKSAlternatingTimeVsSpaceCore.dfsEval_eq_eval]
  exact h1

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` — `TQBF` Downward Self-Reduction as `≤_{2-tt}^p` / `≤_{pos}^p` -/

/-- One-step `TQBF` branching language combining two `qbfWord` sub-instances via `||` (for `∃`,
tag `[true]`) or `&&` (for `∀`, tag `[false]`). -/
def qbfBranchLang : Lang := fun w =>
  match unpairWord w with
  | none => false
  | some (qW, rest) =>
      if wordToBool qW then
        PNP.SelfReduciblePSPACE.qbfWord (fstWord rest) ||
          PNP.SelfReduciblePSPACE.qbfWord (sndWord rest)
      else
        PNP.SelfReduciblePSPACE.qbfWord (fstWord rest) &&
          PNP.SelfReduciblePSPACE.qbfWord (sndWord rest)

/-- On any quantified formula `(q :: qs, f)`, `qbfBranchLang` evaluated on the quantifier tag `q`
paired with the two single-variable restrictions equals `evalQBF (q :: qs) f` (and strictly shrinks
both queried word lengths via `encodeQBF_restrict_length_lt`). -/
theorem qbfBranchLang_eq_evalQBF (q : Bool) (qs : List Bool)
    (f : PNP.FiniteSearch.Formula (q :: qs).length) :
    qbfBranchLang (pairWord [q]
      (pairWord (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict false))
        (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict true)))) =
      PNP.SelfReduciblePSPACE.evalQBF (q :: qs) f := by
  simp only [qbfBranchLang, unpairWord_pairWord, fstWord_pairWord, sndWord_pairWord,
    wordToBool_singleton, PNP.SelfReduciblePSPACE.qbfWord_encode_eq_evalQBF]
  cases q <;> rfl

/-- `qbfBranchLang` reduces to `PNP.SelfReduciblePSPACE.qbfWord` via BOTH a clocked `2`-query
truth-table reduction (`RedKTT 2`) AND a positive monotone reduction (`RedPosTT`, hence `RedT`). -/
theorem qbfBranchLang_redKTT2_and_redPosTT :
    RedKTT 2 qbfBranchLang PNP.SelfReduciblePSPACE.qbfWord ∧
    RedPosTT qbfBranchLang PNP.SelfReduciblePSPACE.qbfWord ∧
    RedT qbfBranchLang PNP.SelfReduciblePSPACE.qbfWord := by
  let Q : Word → Word := fun w =>
    if isValidPair w then
      encodeWordList [fstWord (sndWord w), sndWord (sndWord w)]
    else []
  let E : Word → Word := fun p =>
    let w := fstWord p; let ans := sndWord p
    if isValidPair w then
      let b₀ := ans.headD false
      let b₁ := (ans.tail).headD false
      if wordToBool (fstWord w) then [b₀ || b₁] else [b₀ && b₁]
    else []
  have hQ : PolyFn Q := by
    have hrest := polyFn_snd polyFn_id
    have hl := polyFn_pair (polyFn_fst hrest) (polyFn_pair (polyFn_snd hrest) (polyFn_const []))
    have h := polyFn_ite (polyFn_isValidPair polyFn_id) hl (polyFn_const [])
    convert h using 1; funext w
    cases hc : isValidPair w <;> simp [Q, encodeWordList, hc]
  have hE : PolyFn E := by
    have hw := polyFn_fst polyFn_id; have hans := polyFn_snd polyFn_id
    have hb₀ := polyFn_unary .headBit hans
    have hb₁ := polyFn_unary .headBit (polyFn_unary .tailW hans)
    have hbr := polyFn_ite (polyFn_fst hw) (polyFn_boolOr hb₀ hb₁) (polyFn_boolAnd hb₀ hb₁)
    have h := polyFn_ite (polyFn_isValidPair hw) hbr (polyFn_const [])
    convert h using 1; funext p
    have hhd : ∀ v : Word, wordToBool (evalUnaryOp .headBit v) = v.headD false := by
      intro v; cases v with | nil => rfl | cons b _ => simp [evalUnaryOp, wordToBool_singleton]
    have htl : ∀ v : Word, evalUnaryOp .tailW v = v.tail := fun _ => rfl
    simp only [E, wordToBool_singleton, hhd, htl]
  have hqlen : ∀ w : Word, (decodeWordList (Q w)).length ≤ 2 := by
    intro w; dsimp only [Q]
    split_ifs
    · rw [decodeWordList_encodeWordList]; simp
    · simp
  have hmono : ∀ (w : Word) (v₁ v₂ : List Bool), BitwiseLe v₁ v₂ →
      wordToBool (E (pairWord w v₁)) = true → wordToBool (E (pairWord w v₂)) = true := by
    intro w v₁ v₂ hle h1
    simp only [E, fstWord_pairWord, sndWord_pairWord] at h1 ⊢
    cases hc : isValidPair w with
    | false => simp [hc] at h1
    | true =>
        simp only [hc, ↓reduceIte] at h1 ⊢
        have h0 : v₁.headD false = true → v₂.headD false = true := by
          cases hle with
          | nil => intro h; cases h
          | cons hab _ => intro ha; exact hab ha
        have h1' : v₁.tail.headD false = true → v₂.tail.headD false = true := by
          cases hle with
          | nil => intro h; cases h
          | cons _ hrest =>
              cases hrest with
              | nil => intro h; cases h
              | cons hab' _ => intro ha; exact hab' ha
        cases hq : wordToBool (fstWord w) with
        | true =>
            simp only [hq, ↓reduceIte, wordToBool_singleton, Bool.or_eq_true] at h1 ⊢
            rcases h1 with ha | hb
            · exact Or.inl (h0 ha)
            · exact Or.inr (h1' hb)
        | false =>
            simp only [hq, Bool.false_eq_true, ↓reduceIte, wordToBool_singleton, Bool.and_eq_true] at h1 ⊢
            exact ⟨h0 h1.1, h1' h1.2⟩
  have hred : ∀ w : Word, qbfBranchLang w =
      wordToBool (E (pairWord w ((decodeWordList (Q w)).map PNP.SelfReduciblePSPACE.qbfWord))) := by
    intro w
    simp only [qbfBranchLang, Q, E, fstWord_pairWord, sndWord_pairWord]
    cases hu : unpairWord w with
    | none =>
        have hvp : isValidPair w = false := by
          cases hc : isValidPair w with
          | false => rfl
          | true => obtain ⟨a, b, hab⟩ := (isValidPair_eq_true_iff w).mp hc; rw [hu] at hab; cases hab
        simp [hvp]
    | some ab =>
        rcases ab with ⟨qW, rest⟩
        have hw_eq : w = pairWord qW rest := unpairWord_sound hu
        have hvp : isValidPair w = true := (isValidPair_eq_true_iff w).mpr ⟨qW, rest, hu⟩
        have hfst : fstWord w = qW := by rw [hw_eq, fstWord_pairWord]
        have hsnd : sndWord w = rest := by rw [hw_eq, sndWord_pairWord]
        simp only [hvp, ↓reduceIte, hfst, hsnd]
        rw [decodeWordList_encodeWordList]
        simp only [List.map_cons, List.map_nil, List.headD_cons, List.tail_cons]
        cases wordToBool qW <;> simp [wordToBool_singleton]
  have hk2 : RedKTT 2 qbfBranchLang PNP.SelfReduciblePSPACE.qbfWord := ⟨Q, E, hQ, hE, hqlen, hred⟩
  have hpos : RedPosTT qbfBranchLang PNP.SelfReduciblePSPACE.qbfWord := ⟨Q, E, hQ, hE, hmono, hred⟩
  exact ⟨hk2, hpos, redTT_to_redT (redPosTT_to_redTT hpos)⟩

/-- **Atlas Bridge 4 (`PNP.SelfReduciblePSPACE`):** Unites the concrete `RedKTT 2` / `RedPosTT` /
`RedT` downward self-reduction of `TQBF` (`qbfBranchLang_redKTT2_and_redPosTT`), strict bit-length
shrinkage (`encodeQBF_restrict_length_lt`), and the Bellman local-test characterization
(`passesQBFLocalTests_iff_correct`). -/
theorem tqbf_self_reducible_lls_bridge :
    (RedKTT 2 qbfBranchLang PNP.SelfReduciblePSPACE.qbfWord ∧
     RedPosTT qbfBranchLang PNP.SelfReduciblePSPACE.qbfWord ∧
     RedT qbfBranchLang PNP.SelfReduciblePSPACE.qbfWord) ∧
    (∀ (q : Bool) (qs : List Bool) (f : PNP.FiniteSearch.Formula (q :: qs).length),
      qbfBranchLang (pairWord [q]
        (pairWord (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict false))
          (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict true)))) =
        PNP.SelfReduciblePSPACE.evalQBF (q :: qs) f ∧
      (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict false)).length <
        (PNP.SelfReduciblePSPACE.encodeQBF (q :: qs) f).length ∧
      (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict true)).length <
        (PNP.SelfReduciblePSPACE.encodeQBF (q :: qs) f).length) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) :=
  ⟨qbfBranchLang_redKTT2_and_redPosTT,
   fun q qs f => ⟨qbfBranchLang_eq_evalQBF q qs f,
     PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt q qs f false,
     PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt q qs f true⟩,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Grand Structural Complexity Atlas -/

/-- **Atlas Bridge 5 (`PNP.GrandBarrierSynthesis`):** Grand synthesis uniting the complete
Ladner–Lynch–Selman 1974 reducibility lattice in `E`, `2-tt` non-transitivity and depth-3 adaptive
pointer-chasing sharpness, regular/automata collapse, `TQBF` self-reduction, the clean constructive
circuit lower bounds from `unconditional_constructive_separations_choice_free`, and the four-barrier
panorama from `four_barrier_and_escape_route_synthesis`. -/
theorem grand_lls74_and_barrier_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) LLS 1974 complete unconditional E-lattice & structural contrasts:
    ((∃ A B : Lang, InE A ∧ InE B ∧ Red1TT A B ∧ ¬ RedPosTT A B ∧ ¬ RedM A B) ∧
     (∃ A₁ B₁ A₂ B₂ : Lang, InE A₁ ∧ InE B₁ ∧ InE A₂ ∧ InE B₂ ∧
       RedCTT A₁ B₁ ∧ ¬ RedDTT A₁ B₁ ∧ RedDTT A₂ B₂ ∧ ¬ RedCTT A₂ B₂) ∧
     (∀ k : Nat, 1 ≤ k → ∃ A B : Lang, InE A ∧ InE B ∧ RedKTT (k + 1) A B ∧ ¬ RedKTT k A B) ∧
     (∃ A B : Lang, InE A ∧ InE B ∧ RedTT A B ∧ ¬ RedBTT A B) ∧
     (∃ A B : Lang, InE A ∧ InE B ∧ RedT A B ∧ ¬ RedTT A B) ∧
     (∃ A B C : Lang, InE A ∧ InE B ∧ InE C ∧
       RedKTT 2 A B ∧ RedKTT 2 B C ∧ ¬ RedKTT 2 A C ∧ ¬ RedKTT 3 A C) ∧
     ((∀ A B : Lang, Red1TT A B → InNP B → InNP A) ↔
       (∀ L : Lang, InNP L → InNP (complLang L)))) ∧
    -- (2) Clean constructive circuit lower bounds from `GrandBarrierSynthesis`:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
       PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     (∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
       ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
           (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) ∧
     (∀ c k N₀ : Nat,
       let n := PNP.KannanTheorem.constructiveKannanIoWitness c k N₀
       N₀ ≤ n ∧ n ≤ PNP.KannanTheorem.kannanWindowTop c k N₀ ∧
         ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
             (PNP.KannanTheorem.singleKannanLang c k) n (c * (n + 1) ^ k))) ∧
    -- (3) Four-barrier & escape-route synthesis (relativization, natural proofs, quartic ceiling, Williams/meta):
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (p : PNP.BinaryMachine.Program) (x : Word) (m T : Nat),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False))) := by
  have hL := lls74_complete_reducibility_lattice_in_E
  have hC := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hB := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  obtain ⟨A1, B1, hA1, hB1, h1tt, hnpos, _, _, hnm⟩ := hL.2.1.1
  obtain ⟨A2, B2, hA2, hB2, hctt2, hndtt2, _⟩ := hL.2.1.2.1
  obtain ⟨A2', B2', hA2', hB2', hdtt2, hnctt2, _⟩ := hL.2.1.2.2.1
  obtain ⟨Ad4, Bd4, hAd4, hBd4, _, _, htt4, hnbtt4, _⟩ := hL.2.1.2.2.2.2.1
  refine ⟨⟨⟨A1, B1, hA1, hB1, h1tt, hnpos, hnm⟩,
      ⟨A2, B2, A2', B2', hA2, hB2, hA2', hB2', hctt2, hndtt2, hdtt2, hnctt2⟩,
      sep_ktt_strict_succ_in_E,
      ⟨Ad4, Bd4, hAd4, hBd4, htt4, hnbtt4⟩,
      hL.2.1.2.2.2.2.2.2.2,
      ktt_not_transitive_for_2,
      np_closed_1tt_iff_np_eq_conp⟩,
    ⟨hC.1, hC.2.1, fun c k => (hC.2.2.1 c k).2, fun c k => (hC.2.2.2 c k).2⟩,
    ⟨hB.1.1.1, hB.2.1.1, hB.2.2.1.1, hB.2.2.2.1⟩⟩

end PNP.PolyReducibilitiesLLS74Atlas
