/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Parikh66ParikhTheorem
import PNP.FiniteAutomata
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.ComputablePeanoProof
import PNP.GrandBarrierSynthesis

/-!
# Parikh's Theorem on Context-Free Languages Atlas: Parikh (1966)

This capstone atlas assembles the four-module formalization of Rohit J. Parikh, *On Context-Free
Languages*, Journal of the ACM 13(4):570–581 (October 1966), `doi:10.1145/321356.321364`, along
the chain `Parikh66CFGSemilinearCore` → `Parikh66TreeDecompositionCore` → `Parikh66ParikhTheorem`
→ `ParikhTheoremParikh66Atlas`, and connects it via five verified cross-module bridges to
automata, alternation/PSPACE, self-reducible QBF, primitive-recursive proof checking, and
barrier-synthesis modules in this repository.

## Four-Module Architecture

1. **`PNP.Parikh66CFGSemilinearCore`:**
   - Concrete context-free grammars (`ParikhCFG`), mutual inductive derivation trees (`ParseTree`,
     `ParseForest`) with computable `yield`, `height`, `size`, and `interiorNTs : Finset V`, and
     Parikh letter-count vectors (`parikhVec`, `canonicalWord`, `parikhVec_unary_injective`).
   - Linear and semilinear sets (`LinearSet`, `SemilinearSet`, `IsSemilinear`), proved closed
     under finite union, Minkowski sum, additive Kleene star, general additive monoid
     homomorphisms, coordinate projections, and coordinate permutations.
   - One-hole tree contexts (`TreeCtx`, `ForestCtx`) and proper pump trees (`PumpTree`) with
     exact grafting (`graftPump`, `graftAt`) and excision (`excisePump`) preserving Parikh-vector
     additivity and interior-nonterminal union laws.
2. **`PNP.Parikh66TreeDecompositionCore`:**
   - Parikh's Tree Decomposition Lemma (`parikh66_tree_decomposition`): every parse tree with
     `interiorNTs = U` decomposes into a base tree of height `≤ (|U| + 1) · |U|` with the exact
     same `interiorNTs = U` plus finitely many bounded `U`-pumps of height `≤ 2 · |U|`, and
     conversely grafting any finite list of `U`-pumps preserves `interiorNTs = U` and adds their
     Parikh vectors.
   - Computable finite linear-set basis (`cfgSemilinearBasis G`) with exact identity
     `parikhImage G = (cfgSemilinearBasis G).toSet`.
3. **`PNP.Parikh66ParikhTheorem`:**
   - **Flagship Theorem 1 (`parikh66_parikh_theorem`):** Every CFG over `Fin k` has a semilinear
     Parikh image witnessed by `cfgSemilinearBasis G`.
   - **Flagship Theorem 2 (`parikh66_letter_equivalent_regular`):** Every CFG is letter-equivalent
     to an explicit finite-state NFA (`cfgLetterEquivNFA G`) and determinized DFA
     (`cfgLetterEquivDFA G`) built from the finite union of linear-set period loops.
   - **Flagship Theorem 3 (`parikh66_unary_cfl_is_regular`):** Every unary (`k = 1`) CFL is
     regular, realized as an explicit finite union of arithmetic progressions compiled into a
     finite-state DFA (`arithProgListDFA`).
   - **Flagship Theorem 4 (`parikh66_non_cfl_separations` & Sharpness Contrasts):** Unconditional
     non-context-freeness of `{ a^{n²} }` and `{ a^{2^n} }`, non-regularity yet regular
     letter-equivalence of `{ a^n b^n }`, linear Parikh image yet non-context-freeness of
     `{ a^n b^n c^n }` (via the Bar-Hillel pumping lemma `parikh66_cfl_pumping_lemma`), and
     concrete kernel-checked witnesses for Dyck-1, `{ a^n b^n }`, and unary `a^{2n+3}`.
4. **Five Live Cross-Module Bridges (Sections 1–5 of this module):**
   - **Section 1 (`PNP.FiniteAutomata`):** Exact CFG compilation `finiteWordsCFG` matching
     `FiniteAutomata.compile`, proving binary semilinearity of `FiniteAutomata.diagonalDFA` and
     juxtaposing finite-list product-union DFAs with unary-CFL `arithProgListDFA`.
   - **Section 2 (`PNP.CKSAPTimeEqPSPACETheorem`):** Compiles any finite-state NFA (including
     Parikh's `cfgLetterEquivNFA G`) into a nondeterministic configuration-graph machine
     `nfaRunATM` and invokes `accepts_iff_savitch` to decide Parikh letter-equivalent acceptance
     by CKS's Savitch alternating machine at `O(W²)` alternation depth.
   - **Section 3 (`PNP.SelfReduciblePSPACE`):** Proves primitive recursiveness of binary Parikh
     counting on `Word = List Bool` and of `(ab)^*` / binary-coded arithmetic-progression
     deciders, contrasting unconditional Chomsky-hierarchy separations (`REG ⊊ CFL ⊊ P`) with
     `SelfReduciblePSPACE`'s `Primrec qbfWord`, `bstarQBF_collapsing`, and
     `no_uniform_qbf_collapsing_solver`.
   - **Section 4 (`PNP.ComputablePeanoProof`):** Proves every unary CFL length predicate is
     primitive recursive (`PrimrecPred`) via `decideArithProgList`, juxtaposing periodic unary
     CFL decidability with `ComputablePeanoProof.primrecPred_proof_peano`.
   - **Section 5 (`PNP.GrandBarrierSynthesis`):** Establishes exact Parikh-count conservation on
     `GrandBarrierSynthesis.tautBits` and assembles a unified panorama combining Parikh's
     unconditional formal-language separations with the repository's unconditional circuit lower
     bounds and barrier synthesis.

## Prior Art and Scope Notes

- **Prior formalizations:** Context-free grammars and Parikh's theorem have established prior
  mechanizations in interactive theorem provers, including Isabelle's Archive of Formal Proofs
  (`Context_Free_Grammar` and Parikh-theorem AFP entries) as well as Lean 4 formal-language
  libraries such as `cslib-frontier`'s `ContextFreeGrammar.lean` and
  `DeterministicContextFree.lean`. The present modules provide a self-contained Lean 4
  mechanization tailored to explicit `Finset`-computable semilinear bases, explicit period-loop
  automata, and direct cross-module bridges within this complexity-theory repository.
- **Distinct companion theorem (out of scope here):** Ginsburg and Spanier (1966) proved that a
  subset of `ℕ^k` is semilinear if and only if it is definable in Presburger arithmetic (first-order
  arithmetic with addition). That logical characterization is a distinct companion theorem and is
  not formalized in these modules.
-/

namespace PNP.ParikhTheoremParikh66Atlas

open PNP.Parikh66CFGSemilinearCore
open PNP.Parikh66TreeDecompositionCore
open PNP.Parikh66ParikhTheorem
open scoped BigOperators

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` -/

/-- Conversion from `Fin 2` terminals to Boolean bits (`0 ↦ false`, `1 ↦ true`). -/
def fin2ToBool : Fin 2 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true

/-- Conversion from Boolean bits to `Fin 2` terminals (`false ↦ 0`, `true ↦ 1`). -/
def boolToFin2 : Bool → Fin 2
  | false => 0
  | true => 1

/-- `boolToFin2` is a left inverse to `fin2ToBool`. -/
@[simp] theorem boolToFin2_fin2ToBool (a : Fin 2) : boolToFin2 (fin2ToBool a) = a := by
  fin_cases a <;> rfl

/-- `fin2ToBool` is a left inverse to `boolToFin2`. -/
@[simp] theorem fin2ToBool_boolToFin2 (b : Bool) : fin2ToBool (boolToFin2 b) = b := by
  cases b <;> rfl

/-- Concrete parse forest consisting purely of terminal leaves for a word `w`. -/
def terminalForest {k : ℕ} {V : Type} (G : ParikhCFG k V) :
    (w : List (Fin k)) → ParseForest G (w.map GrammarSymbol.term)
  | [] => .nil
  | a :: w => .consTerm (a := a) (terminalForest G w)

/-- The yield of `terminalForest G w` is identically `w`. -/
theorem terminalForest_yield {k : ℕ} {V : Type} (G : ParikhCFG k V) (w : List (Fin k)) :
    (terminalForest G w).yield = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [terminalForest, ParseForest.yield, ih]

/-- Every parse forest matching a pure terminal right-hand side `w.map GrammarSymbol.term`
yields `w`. -/
theorem yield_of_terminal_rhs {k : ℕ} {V : Type} {G : ParikhCFG k V} :
    ∀ (w : List (Fin k)) (f : ParseForest G (w.map GrammarSymbol.term)), f.yield = w
  | [], .nil => rfl
  | a :: w, .consTerm tl => by
      simp only [ParseForest.yield, yield_of_terminal_rhs w tl]

/-- Concrete context-free grammar generating the exact finite word list `words`. -/
def finiteWordsCFG {k : ℕ} (words : List (List (Fin k))) : ParikhCFG k Unit where
  start := ()
  prods := words.map (fun w => ⟨(), w.map GrammarSymbol.term⟩)

/-- `finiteWordsCFG words` generates the exact same language as `PNP.FiniteAutomata.compile words`. -/
theorem finiteWordsCFG_eq_compile_accepts {k : ℕ} (words : List (List (Fin k))) :
    cfgLanguage (finiteWordsCFG words) = (PNP.FiniteAutomata.compile words).accepts := by
  ext w
  change w ∈ cfgLanguage (finiteWordsCFG words) ↔ w ∈ (PNP.FiniteAutomata.compile words).accepts
  rw [PNP.FiniteAutomata.compile_accepts]
  constructor
  · rintro ⟨t, rfl⟩
    cases t with
    | node hrule ch =>
        simp only [finiteWordsCFG, List.mem_map] at hrule
        rcases hrule with ⟨u, huMem, huEq⟩
        cases huEq
        rw [ParseTree.yield, yield_of_terminal_rhs u ch]
        exact huMem
  · intro hw
    have hrule : CFGProd.mk () (w.map GrammarSymbol.term) ∈ (finiteWordsCFG words).prods :=
      List.mem_map.mpr ⟨w, hw, rfl⟩
    exact ⟨.node hrule (terminalForest (finiteWordsCFG words) w),
      terminalForest_yield (finiteWordsCFG words) w⟩

/-- The Parikh image of any finite-list DFA `PNP.FiniteAutomata.compile words` equals the
Parikh image of `finiteWordsCFG words` and is therefore semilinear. -/
theorem finiteAutomata_compile_semilinear {k : ℕ} (words : List (List (Fin k))) :
    langParikhImage (PNP.FiniteAutomata.compile words).accepts =
      parikhImage (finiteWordsCFG words) ∧
    IsSemilinear (langParikhImage (PNP.FiniteAutomata.compile words).accepts) := by
  have hlang := finiteWordsCFG_eq_compile_accepts words
  have hpar : langParikhImage (PNP.FiniteAutomata.compile words).accepts =
      parikhImage (finiteWordsCFG words) := by
    rw [← hlang, parikhImage_eq_langParikhImage]
  exact ⟨hpar, hpar ▸ parikh66_parikh_theorem (finiteWordsCFG words)⟩

/-- Binary `Fin 2`-alphabet reindexing of `PNP.FiniteAutomata.diagonalDFA run p`. -/
noncomputable def diagonalDFAFin2 (run : PNP.FiniteDiagonal.Runs) (p : ℕ) :
    DFA (Fin 2)
      (PNP.FiniteAutomata.ListState ((PNP.FiniteDiagonal.support run p).map PNP.FiniteDiagonal.encode)) :=
  (PNP.FiniteAutomata.diagonalDFA run p).comap fin2ToBool

/-- Bridge 1 (`PNP.FiniteAutomata`): the binary diagonal DFA `diagonalDFAFin2 run p` accepts
the exact same language as a concrete finite-words CFG and therefore has a semilinear Parikh
image, standing alongside `parikh66_unary_cfl_is_regular` as a second product-union DFA
regularity family. -/
theorem bridge1_finiteAutomata_diagonal_semilinear (run : PNP.FiniteDiagonal.Runs) (p : ℕ) :
    IsSemilinear (langParikhImage (diagonalDFAFin2 run p).accepts) ∧
    (∀ w : List (Fin 2), w ∈ (diagonalDFAFin2 run p).accepts ↔
      PNP.FiniteDiagonal.language run p (w.map fin2ToBool) = true) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : ParikhCFG 1 V),
      Language.IsRegular (cfgLanguage G)) := by
  let encodedWords : List (List (Fin 2)) :=
    (PNP.FiniteDiagonal.support run p).map (fun x => (PNP.FiniteDiagonal.encode x).map boolToFin2)
  have hacc : ∀ w : List (Fin 2), w ∈ (diagonalDFAFin2 run p).accepts ↔
      PNP.FiniteDiagonal.language run p (w.map fin2ToBool) = true := by
    intro w
    rw [diagonalDFAFin2, DFA.accepts_comap]
    exact PNP.FiniteAutomata.diagonalDFA_accepts run p (w.map fin2ToBool)
  have hEq : (diagonalDFAFin2 run p).accepts = (PNP.FiniteAutomata.compile encodedWords).accepts := by
    ext w
    rw [hacc, PNP.FiniteAutomata.compile_accepts, PNP.FiniteDiagonal.language_support]
    simp only [encodedWords, List.mem_map]
    constructor
    · rintro ⟨x, hx, hmap⟩
      refine ⟨x, hx, ?_⟩
      have := congr_arg (List.map boolToFin2) hmap
      simp only [List.map_map] at this
      have hcomp : boolToFin2 ∘ fin2ToBool = id := funext boolToFin2_fin2ToBool
      simpa [hcomp] using this
    · rintro ⟨x, hx, hmap⟩
      refine ⟨x, hx, ?_⟩
      have := congr_arg (List.map fin2ToBool) hmap
      simp only [List.map_map] at this
      have hcomp : fin2ToBool ∘ boolToFin2 = id := funext fin2ToBool_boolToFin2
      simpa [hcomp] using this
  refine ⟨?_, hacc, fun G => parikh66_unary_cfl_is_regular G⟩
  rw [hEq]
  exact (finiteAutomata_compile_semilinear encodedWords).2

/-! ## Section 2: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` -/

open PNP.CKSAlternatingTMCore PNP.CKSAlternatingTimeVsSpaceCore PNP.CKSAPTimeEqPSPACETheorem

section Bridge2CKS

open Classical

/-- Nondeterministic configuration-graph ATM simulating a finite-state NFA `M` on a fixed input
word `w`: `none` branches existentially over `M.start`, and `some (s, i)` steps existentially
along `M.step s w[i]` until `i = w.length`, where it accepts iff `s ∈ M.accept`. -/
noncomputable def nfaRunATM {k : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (M : NFA (Fin k) σ) (w : List (Fin k)) : ATM (Option (σ × Fin (w.length + 1))) where
  mode
    | none => .exist
    | some (s, i) =>
        if i.val < w.length then .exist
        else if s ∈ M.accept then .acc else .rej
  next
    | none =>
        (Finset.univ.filter (fun s : σ => s ∈ M.start)).toList.map
          (fun s => some (s, ⟨0, Nat.succ_pos _⟩))
    | some (s, i) =>
        if hi : i.val < w.length then
          (Finset.univ.filter (fun t : σ => t ∈ M.step s w[i.val])).toList.map
            (fun t => some (t, ⟨i.val + 1, Nat.succ_lt_succ hi⟩))
        else []

/-- `nfaRunATM M w` has no universal configurations (it is purely nondeterministic). -/
theorem nfaRunATM_isNondet {k : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (M : NFA (Fin k) σ) (w : List (Fin k)) : (nfaRunATM M w).IsNondet := by
  intro c
  cases c with
  | none => simp [nfaRunATM]
  | some si =>
      rcases si with ⟨s, i⟩
      simp only [nfaRunATM]
      split_ifs <;> decide

/-- From configuration `some (s, i)`, `nfaRunATM M w` accepts iff `M` reaches an accepting state
from `{s}` on the remaining suffix `w.drop i.val`. -/
theorem nfaRunATM_accepts_some {k : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (M : NFA (Fin k) σ) (w : List (Fin k)) :
    ∀ (r : ℕ) (s : σ) (i : Fin (w.length + 1)), w.length - i.val = r →
      ((nfaRunATM M w).Accepts (some (s, i)) ↔
        ∃ t ∈ M.accept, t ∈ M.evalFrom {s} (w.drop i.val)) := by
  intro r
  induction r with
  | zero =>
      intro s i hr
      have hge : ¬ (i.val < w.length) := by omega
      have hnil : w.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      rw [hnil, NFA.evalFrom_nil]
      constructor
      · intro hacc
        cases hacc with
        | acc hm =>
            simp only [nfaRunATM, hge, ↓reduceIte] at hm
            by_cases hs : s ∈ M.accept
            · exact ⟨s, hs, Set.mem_singleton s⟩
            · simp [hs] at hm
        | exist hm _ _ =>
            simp only [nfaRunATM, hge, ↓reduceIte] at hm
            split_ifs at hm
        | univ hm _ =>
            simp only [nfaRunATM, hge, ↓reduceIte] at hm
            split_ifs at hm
      · rintro ⟨t, htAcc, htEq⟩
        rw [Set.mem_singleton_iff] at htEq
        subst htEq
        apply ATM.Accepts.acc
        simp [nfaRunATM, hge, htAcc]
  | succ r ih =>
      intro s i hr
      have hi : i.val < w.length := by omega
      have hdrop : w.drop i.val = w[i.val] :: w.drop (i.val + 1) :=
        List.drop_eq_getElem_cons hi
      rw [hdrop, NFA.evalFrom_cons, NFA.stepSet_singleton]
      constructor
      · intro hacc
        cases hacc with
        | acc hm => simp [nfaRunATM, hi] at hm
        | univ hm _ => simp [nfaRunATM, hi] at hm
        | @exist _ d _ hdMem hdAcc =>
            simp only [nfaRunATM, hi, ↓reduceDIte, List.mem_map, Finset.mem_toList,
              Finset.mem_filter, Finset.mem_univ, true_and] at hdMem
            rcases hdMem with ⟨t, htStep, rfl⟩
            rcases (ih t ⟨i.val + 1, Nat.succ_lt_succ hi⟩ (by dsimp; omega)).mp hdAcc with
              ⟨u, huAcc, huReach⟩
            refine ⟨u, huAcc, (NFA.mem_evalFrom_iff_exists).mpr ⟨t, htStep, huReach⟩⟩
      · rintro ⟨u, huAcc, huReach⟩
        rw [NFA.mem_evalFrom_iff_exists] at huReach
        rcases huReach with ⟨t, htStep, htReach⟩
        apply ATM.Accepts.exist (d := some (t, ⟨i.val + 1, Nat.succ_lt_succ hi⟩))
        · simp [nfaRunATM, hi]
        · simp only [nfaRunATM, hi, ↓reduceDIte, List.mem_map, Finset.mem_toList,
            Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨t, htStep, rfl⟩
        · exact (ih t ⟨i.val + 1, Nat.succ_lt_succ hi⟩ (by dsimp; omega)).mpr ⟨u, huAcc, htReach⟩

/-- Root acceptance of `nfaRunATM M w` at `none` is equivalent to `w ∈ M.accepts`. -/
theorem nfaRunATM_accepts_iff {k : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (M : NFA (Fin k) σ) (w : List (Fin k)) :
    (nfaRunATM M w).Accepts none ↔ w ∈ M.accepts := by
  rw [NFA.mem_accepts]
  constructor
  · intro hacc
    cases hacc with
    | acc hm => simp [nfaRunATM] at hm
    | univ hm _ => simp [nfaRunATM] at hm
    | @exist _ d _ hdMem hdAcc =>
        simp only [nfaRunATM, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
          true_and] at hdMem
        rcases hdMem with ⟨s, hsStart, rfl⟩
        rcases (nfaRunATM_accepts_some M w w.length s ⟨0, Nat.succ_pos _⟩ (by simp)).mp hdAcc with
          ⟨t, htAcc, htReach⟩
        exact ⟨t, htAcc, (NFA.mem_evalFrom_iff_exists).mpr ⟨s, hsStart, by simpa using htReach⟩⟩
  · rintro ⟨t, htAcc, htReach⟩
    rw [NFA.mem_evalFrom_iff_exists] at htReach
    rcases htReach with ⟨s, hsStart, htReach⟩
    apply ATM.Accepts.exist (d := some (s, ⟨0, Nat.succ_pos _⟩))
    · rfl
    · simp only [nfaRunATM, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨s, hsStart, rfl⟩
    · exact (nfaRunATM_accepts_some M w w.length s ⟨0, Nat.succ_pos _⟩ (by simp)).mpr
        ⟨t, htAcc, by simpa using htReach⟩

/-- General Savitch simulation theorem for any finite-state NFA `M` on a fixed input word `w`. -/
theorem nfa_accepts_iff_savitch {k : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (M : NFA (Fin k) σ) (w : List (Fin k)) :
    let C := Option (σ × Fin (w.length + 1))
    let A := nfaRunATM M w
    let U : Finset C := Finset.univ
    let W := Nat.size U.card
    w ∈ M.accepts ↔
      (savitchATM (encEdge A U) (encGoal A U) W).eval (W * (W + 2) + W + 1)
        (.target (encode U W none) W []) = true := by
  intro C A U W
  rw [← nfaRunATM_accepts_iff M w]
  exact accepts_iff_savitch A (nfaRunATM_isNondet M w) U none
    (fun _ _ _ => Finset.mem_univ _) W (card_le_two_pow_size U)

/-- Bridge 2 (`PNP.CKSAPTimeEqPSPACETheorem`): word acceptance in Parikh's letter-equivalent
finite-state NFA `cfgLetterEquivNFA G` is decided by CKS's Savitch midpoint-splitting alternating
machine `savitchATM` at quadratic bit-width depth `W * (W + 2) + W + 1`, where
`W = Nat.size |Option (SemilinearNFAState (cfgSemilinearBasis G) × Fin (w.length + 1))|`. -/
theorem bridge2_cks_savitch_decides_parikh_nfa {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (G : ParikhCFG k V) (w : List (Fin k)) :
    let σ := SemilinearNFAState (cfgSemilinearBasis G)
    let M : NFA (Fin k) σ := cfgLetterEquivNFA G
    let A := @nfaRunATM k σ inferInstance (Classical.decEq σ) M w
    let U : Finset (Option (σ × Fin (w.length + 1))) := Finset.univ
    let W := Nat.size U.card
    w ∈ M.accepts ↔
      (@savitchATM (encEdge A U) (encGoal A U) W).eval (W * (W + 2) + W + 1)
        (.target (@encode _ (Classical.decEq _) U W none) W []) = true := by
  intro σ M A U W
  let _ : DecidableEq σ := Classical.decEq σ
  let _ : DecidableEq (Option (σ × Fin (w.length + 1))) := Classical.decEq _
  rw [← nfaRunATM_accepts_iff M w]
  exact accepts_iff_savitch A (nfaRunATM_isNondet M w) U none
    (fun _ _ _ => Finset.mem_univ _) W (card_le_two_pow_size U)

end Bridge2CKS

/-! ## Section 3: Bridge to `PNP.SelfReduciblePSPACE` -/

/-- Executable binary Parikh counter on `Word = List Bool`, returning `(zeros, ones)`. -/
def parikhCountWord : PNP.SATCertificate.Word → ℕ × ℕ
  | [] => (0, 0)
  | false :: ws =>
      let p := parikhCountWord ws
      (p.1 + 1, p.2)
  | true :: ws =>
      let p := parikhCountWord ws
      (p.1, p.2 + 1)

/-- `parikhCountWord w` matches `parikhVec (w.map boolToFin2)` on both coordinates. -/
theorem parikhCountWord_eq_parikhVec (w : PNP.SATCertificate.Word) :
    (parikhCountWord w).1 = parikhVec (w.map boolToFin2) 0 ∧
    (parikhCountWord w).2 = parikhVec (w.map boolToFin2) 1 := by
  induction w with
  | nil => simp [parikhCountWord]
  | cons b ws ih =>
      cases b
      · simp only [parikhCountWord, List.map_cons, boolToFin2, parikhVec_cons, Pi.add_apply,
          singleVec_self, ih.1, ih.2]
        refine ⟨by omega, ?_⟩
        simp [singleVec]
      · simp only [parikhCountWord, List.map_cons, boolToFin2, parikhVec_cons, Pi.add_apply,
          singleVec_self, ih.1, ih.2]
        refine ⟨?_, by omega⟩
        simp [singleVec]

/-- The binary Parikh counter `parikhCountWord` is primitive recursive (`Primrec`). -/
theorem parikhCountWord_primrec : Primrec parikhCountWord := by
  have hb : Primrec (fun x : List Bool × Bool × List Bool × ℕ × ℕ => x.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hp1 : Primrec (fun x : List Bool × Bool × List Bool × ℕ × ℕ => x.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hp2 : Primrec (fun x : List Bool × Bool × List Bool × ℕ × ℕ => x.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have htrue : Primrec (fun x : List Bool × Bool × List Bool × ℕ × ℕ =>
      (x.2.2.2.1, x.2.2.2.2 + 1)) :=
    Primrec.pair hp1 (Primrec.succ.comp hp2)
  have hfalse : Primrec (fun x : List Bool × Bool × List Bool × ℕ × ℕ =>
      (x.2.2.2.1 + 1, x.2.2.2.2)) :=
    Primrec.pair (Primrec.succ.comp hp1) hp2
  have hstep : Primrec₂ (fun (_ : List Bool) (p : Bool × List Bool × ℕ × ℕ) =>
      cond p.1 (p.2.2.1, p.2.2.2 + 1) (p.2.2.1 + 1, p.2.2.2)) :=
    Primrec.cond hb htrue hfalse
  have hrec := Primrec.list_rec (α := List Bool) (β := Bool) (σ := ℕ × ℕ)
    Primrec.id (Primrec.const (0, 0)) hstep
  refine hrec.of_eq fun w => ?_
  induction w with
  | nil => rfl
  | cons b ws ih =>
      cases b <;> dsimp only [parikhCountWord] <;> rw [← ih] <;> rfl

/-- Bridge 3 (`PNP.SelfReduciblePSPACE`): binary Parikh counting on `Word` is primitive recursive
alongside `qbfWord_primrec` and `bstarQBF_primrec`, contrasting unconditional Chomsky-hierarchy
separations (`REG ⊊ CFL ⊊ P`) with the uniform `QBF`-collapsing oracle impossibility
`no_uniform_qbf_collapsing_solver`. -/
theorem bridge3_selfReduciblePSPACE_chomsky_contrast :
    Primrec parikhCountWord ∧
    Primrec PNP.SelfReduciblePSPACE.qbfWord ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ Language.IsRegular anbnLang ∧
      langParikhImage anbnLang = langParikhImage abStarDFA.accepts) ∧
    (¬ ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : ParikhCFG 3 V),
      cfgLanguage G = anbncnLang) ∧
    (¬ ∃ e : Nat, ∀ A : PNP.SATCertificate.Word → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : PNP.SATCertificate.Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨parikhCountWord_primrec,
   PNP.SelfReduciblePSPACE.qbfWord_primrec,
   PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   ⟨anbnLang_not_regular, by rw [anbnLang_parikhImage, abStarDFA_parikhImage]⟩,
   anbncn_not_cfl,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Section 4: Bridge to `PNP.ComputablePeanoProof` -/

/-- Executable Boolean decider for membership in a single 1D arithmetic progression `ap`. -/
def decideArithProg (ap : ArithProg) (n : ℕ) : Bool :=
  if ap.period == 0 then
    decide (n = ap.base)
  else
    decide (ap.base ≤ n) && decide ((n - ap.base) % ap.period = 0)

/-- `decideArithProg ap n = true` iff `n ∈ ap.toSet`. -/
theorem decideArithProg_iff (ap : ArithProg) (n : ℕ) :
    decideArithProg ap n = true ↔ n ∈ ap.toSet := by
  unfold decideArithProg ArithProg.toSet
  by_cases hq : ap.period = 0
  · simp [hq]
  · simp only [beq_iff_eq, hq, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hle, hmod⟩
      rcases Nat.dvd_of_mod_eq_zero hmod with ⟨t, ht⟩
      exact ⟨t, by omega⟩
    · rintro ⟨t, rfl⟩
      exact ⟨by omega, by simp⟩

/-- `decideArithProg ap` is primitive recursive (`Primrec`). -/
theorem decideArithProg_primrec (ap : ArithProg) : Primrec (decideArithProg ap) := by
  unfold decideArithProg
  by_cases hq : ap.period = 0
  · simp only [beq_iff_eq, hq, ↓reduceIte]
    exact Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const ap.base))
      (Primrec.const true) (Primrec.const false) |>.of_eq fun n => by
        by_cases h : n = ap.base <;> simp [h]
  · simp only [beq_iff_eq, hq, ↓reduceIte]
    have hle : PrimrecPred (fun n : ℕ => ap.base ≤ n) :=
      PrimrecRel.comp Primrec.nat_le (Primrec.const ap.base) Primrec.id
    have hsub : Primrec (fun n : ℕ => n - ap.base) :=
      Primrec.nat_sub.comp Primrec.id (Primrec.const ap.base)
    have hmod : Primrec (fun n : ℕ => (n - ap.base) % ap.period) :=
      Primrec.nat_mod.comp hsub (Primrec.const ap.period)
    have hmod0 : PrimrecPred (fun n : ℕ => (n - ap.base) % ap.period = 0) :=
      Primrec.eq.comp hmod (Primrec.const 0)
    have hboth : PrimrecPred (fun n : ℕ => ap.base ≤ n ∧ (n - ap.base) % ap.period = 0) :=
      hle.and hmod0
    exact (Primrec.ite hboth (Primrec.const true) (Primrec.const false)).of_eq fun n => by
      by_cases h1 : ap.base ≤ n <;> by_cases h2 : (n - ap.base) % ap.period = 0 <;> simp [h1, h2]

/-- Executable Boolean decider for membership in a finite union of arithmetic progressions. -/
def decideArithProgList : List ArithProg → ℕ → Bool
  | [], _ => false
  | ap :: aps, n => decideArithProg ap n || decideArithProgList aps n

/-- `decideArithProgList aps n = true` iff `List.replicate n 0 ∈ (arithProgListDFA aps).accepts`. -/
theorem decideArithProgList_iff (aps : List ArithProg) (n : ℕ) :
    decideArithProgList aps n = true ↔ List.replicate n (0 : Fin 1) ∈ (arithProgListDFA aps).accepts := by
  rw [arithProgListDFA_accepts, List.length_replicate]
  induction aps with
  | nil => simp [decideArithProgList]
  | cons ap aps ih =>
      simp only [decideArithProgList, Bool.or_eq_true, decideArithProg_iff, ih, List.mem_cons,
        exists_eq_or_imp]

/-- `decideArithProgList aps` is primitive recursive (`Primrec`). -/
theorem decideArithProgList_primrec (aps : List ArithProg) : Primrec (decideArithProgList aps) := by
  induction aps with
  | nil => exact Primrec.const false
  | cons ap aps ih =>
      have hor : Primrec (fun p : Bool × Bool => p.1 || p.2) :=
        Primrec.cond Primrec.fst (Primrec.const true) Primrec.snd |>.of_eq fun p => by
          cases p.1 <;> rfl
      exact hor.comp (Primrec.pair (decideArithProg_primrec ap) ih)

/-- Every unary context-free grammar `G : ParikhCFG 1 V` has a primitive-recursive length
membership predicate (`PrimrecPred`), directly from Parikh's arithmetic-progression theorem. -/
theorem unary_cfl_length_primrecPred {V : Type} [Fintype V] [DecidableEq V]
    (G : ParikhCFG 1 V) :
    PrimrecPred (fun n : ℕ => List.replicate n (0 : Fin 1) ∈ cfgLanguage G) := by
  rcases parikh66_unary_cfl_arithProg_dfa G with ⟨aps, hdfa⟩
  have hpred : PrimrecPred (fun n : ℕ => decideArithProgList aps n = true) :=
    Primrec.eq.comp (decideArithProgList_primrec aps) (Primrec.const true)
  refine hpred.of_eq fun n => ?_
  rw [decideArithProgList_iff, ← hdfa]
  rfl

/-- Bridge 4 (`PNP.ComputablePeanoProof`): every unary CFL length predicate lies in `PrimrecPred`
via Parikh's theorem and `decideArithProgList`, juxtaposed with `ComputablePeanoProof`'s
primitive-recursive PA proof-checking predicate `primrecPred_proof_peano`. -/
theorem bridge4_computablePeanoProof_primrec_hierarchy :
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : ParikhCFG 1 V),
      PrimrecPred (fun n : ℕ => List.replicate n (0 : Fin 1) ∈ cfgLanguage G)) ∧
    Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
    PrimrecPred (fun p : Nat × Nat =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano p.1 p.2) :=
  ⟨fun G => unary_cfl_length_primrecPred G,
   PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
   PNP.ComputablePeanoProof.primrecPred_proof_peano⟩

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` -/

/-- Exact Parikh-count conservation on `GrandBarrierSynthesis.tautBits N₀`: the sum of `0`-bit
and `1`-bit counts equals the word length and is therefore at least `N₀`. -/
theorem tautBits_parikh_length_conservation (N₀ : ℕ) :
    parikhVec ((PNP.GrandBarrierSynthesis.tautBits N₀).map boolToFin2) 0 +
      parikhVec ((PNP.GrandBarrierSynthesis.tautBits N₀).map boolToFin2) 1 =
        (PNP.GrandBarrierSynthesis.tautBits N₀).length ∧
    N₀ ≤ parikhVec ((PNP.GrandBarrierSynthesis.tautBits N₀).map boolToFin2) 0 +
      parikhVec ((PNP.GrandBarrierSynthesis.tautBits N₀).map boolToFin2) 1 := by
  have hsum := parikhVec_sum_eq_length ((PNP.GrandBarrierSynthesis.tautBits N₀).map boolToFin2)
  have hfin2 : ∑ i : Fin 2,
      parikhVec ((PNP.GrandBarrierSynthesis.tautBits N₀).map boolToFin2) i =
        parikhVec ((PNP.GrandBarrierSynthesis.tautBits N₀).map boolToFin2) 0 +
        parikhVec ((PNP.GrandBarrierSynthesis.tautBits N₀).map boolToFin2) 1 := by
    change ((List.finRange 2).map _).sum = _
    simp [List.finRange]
  rw [hfin2, List.length_map] at hsum
  exact ⟨hsum, hsum.symm ▸ PNP.GrandBarrierSynthesis.tautBits_length_ge N₀⟩

/-- Bridge 5 (`PNP.GrandBarrierSynthesis`): unified formal-language and complexity-barrier
synthesis combining Parikh's (1966) four flagship results (semilinearity of all CFL Parikh images,
letter-equivalent regular automata, unary CFL regularity, and unconditional non-CFL / sharpness
separations) with `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`
and `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`. -/
theorem bridge5_parikh66_grand_barrier_synthesis :
    -- (1) Parikh (1966) Flagship Theorems 1–3:
    (∀ {k : ℕ} {V : Type} [Fintype V] [DecidableEq V] (G : ParikhCFG k V),
      IsSemilinear (parikhImage G) ∧
      (∃ L : Language (Fin k), L.IsRegular ∧ langParikhImage L = parikhImage G)) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : ParikhCFG 1 V),
      Language.IsRegular (cfgLanguage G)) ∧
    -- (2) Parikh (1966) Flagship Theorem 4 — unconditional non-CFL & sharpness separations:
    (¬ ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : ParikhCFG 1 V),
        cfgLanguage G = squaresLang) ∧
    (¬ ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : ParikhCFG 1 V),
        cfgLanguage G = powersOfTwoLang) ∧
    (¬ Language.IsRegular anbnLang ∧
      langParikhImage anbnLang = langParikhImage abStarDFA.accepts) ∧
    (IsSemilinear (langParikhImage anbncnLang) ∧
      ¬ ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : ParikhCFG 3 V),
          cfgLanguage G = anbncnLang) ∧
    -- (3) Concrete kernel-checked witnesses (Dyck-1, unary a^{2n+3}):
    ([(0 : Fin 2), 1, 0, 1] ∈ cfgLanguage dyck1CFG ∧
      cfgLanguage unary2n3CFG = unary2n3DFA.accepts) ∧
    -- (4) Repository unconditional Shannon / Kannan separations & seven-way P vs NP equivalence:
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) :=
  ⟨fun G => ⟨parikh66_parikh_theorem G, parikh66_letter_equivalent_regular G⟩,
   fun G => parikh66_unary_cfl_is_regular G,
   squares_not_cfl,
   powers_of_two_not_cfl,
   ⟨anbnLang_not_regular, by rw [anbnLang_parikhImage, abStarDFA_parikhImage]⟩,
   ⟨anbncn_linear_parikh_not_cfl.1, anbncn_not_cfl⟩,
   ⟨dyck1_concrete_witnesses.1, unary2n3_cfg_eq_dfa.1⟩,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩

end PNP.ParikhTheoremParikh66Atlas
