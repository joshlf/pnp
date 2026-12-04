/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Greib65CFGAndLeftRecCore
import PNP.Greib65GreibachTransformCore
import PNP.Greib65RealTimePDATheorem
import PNP.FiniteAutomata
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SATTimeSpaceTradeoff
import PNP.GrandBarrierSynthesis
import Mathlib.Data.Fintype.Powerset

/-!
# Greibach (1965) Normal Form & Real-Time PDA Atlas

This atlas integrates the formalization of Sheila A. Greibach, *"A New Normal-Form Theorem
for Context-Free Phrase Structure Grammars"*, *Journal of the ACM* **12**(1):42–52
(January 1965), `doi:10.1145/321250.321254` (`PNP.Greib65CFGAndLeftRecCore`,
`PNP.Greib65GreibachTransformCore`, `PNP.Greib65RealTimePDATheorem`), across five live
cross-module bridges in the repository:

1. **`PNP.FiniteAutomata` (Right-Linear `|α| ≤ 1` GNF Fragment = Regular Languages):**
   Defines right-linear GNF (`IsRightLinearGNF`, rules `A → a` or `A → a B`), proves every
   compiled real-time PDA stays within stack depth `≤ 1` (`rightLinearGNF_pda_stack_le_one`),
   compiles any finite-state `DFA` (and specifically `PNP.FiniteAutomata.compile words`) into
   a right-linear GNF grammar (`dfaToRightLinearGNF`, `finiteList_compiled_to_rightLinearGNF`),
   and proves the converse regularity theorem (`rightLinearGNF_isRegular`) via an explicit
   powerset `DFA` over `Finset N × Bool`.
2. **`PNP.SelfReduciblePSPACE` (Exact-`|w|`-Step Existential Certificates vs. Universal QBF):**
   Proves exact equivalence between real-time PDA acceptance and existence of a deterministic
   linear-length transition trace (`pdaLang_iff_exists_linear_trace`), connecting one-branch
   existential CFL recognition with `PNP.SelfReduciblePSPACE.sat_one_branch_witness` in sharp
   contrast to `PNP.SelfReduciblePSPACE.universal_one_sided_spoofing_barrier`.
3. **`PNP.CKSAPTimeEqPSPACETheorem` (Live `ATM` & Linear-Space Path-Replay Simulation):**
   Compiles any `RealTimePDA Γ T` directly into a purely existential configuration-graph
   alternating machine `realTimePDAToATM M : ATM (List Γ × List T)`, proving exact depth-`|w|`
   acceptance (`realTimePDAToATM_eval_iff`), zero alternations (`realTimePDAToATM_isNondet`),
   and linear-space `dfsEval` path-replay evaluation (`realTimePDAToATM_dfsEval_in_linear_space`)
   coupled with `PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace`.
4. **`PNP.SATTimeSpaceTradeoff` (Linear Stack-Space Growth vs. Indirect-Diagonalization Barriers):**
   Proves that strict `2`-GNF real-time PDAs (`toGNF2 G`) grow their stack by at most `+1` per
   input symbol (`gnf2_pda_stack_growth_bound`: stack depth `≤ t + 1 ≤ |w| + 1`), contrasting
   linear-time, linear-space real-time stack computation with Fortnow–Lipton–van Melkebeek
   indirect-diagonalization time-space barriers (`one_round_c_squared_lt_two`,
   `two_round_c_cubed_lt_two`, `indirect_diag_barrier_model`).
5. **`PNP.GrandBarrierSynthesis` (Master Atlas Synthesis):**
   Unites the complete Greibach (1965) formalization (`toGNF`, `toGNF2`, `RealTimePDA`,
   regular fragment, CKS linear-space `dfsEval`, and strict `2`-GNF stack bounds) with
   `PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` and
   `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## Prior Art and Scope Notes

- **Prior formalizations:** Formalizations of context-free grammars, Chomsky Normal Form,
  and pushdown automata exist in the Lean ecosystem in `cslib-frontier`'s
  `ContextFreeGrammar.lean`, `ChomskyNormalForm.lean`, and `DPDA`/`MPDA` modules, as well as
  in the Isabelle Archive of Formal Proofs (`Context_Free_Grammar`, which includes Greibach
  Normal Form). This development is a self-contained Lean 4 formalization tailored to the
  repository's `PNP` complexity-theory bridges and concrete kernel-verified witnesses.
- **Grammar-size blowup note:** Greibach (1965)'s textbook ordered-nonterminal elimination
  (`toGNF`) exhibits exponential worst-case grammar-size blowup in the number of nonterminals
  because Phase 1/2 unfolding can multiply rule counts across nonterminal layers. Achieving
  polynomial `O(|G|⁴)` GNF size requires Rosenkrantz (1967)'s matrix-equation / right-linear
  inversion construction (our strict `2`-GNF path `toGNF2` via CNF and left-corner unfolding
  already avoids Phase-1 unfolding blowup and yields a polynomial-size `|α| ≤ 2` grammar).
-/

namespace PNP.GreibachNormalForm65Atlas

open PNP.Greib65CFGAndLeftRecCore
open PNP.Greib65GreibachTransformCore
open PNP.Greib65RealTimePDATheorem
open PNP.CKSAlternatingTMCore
open PNP.CKSAlternatingTimeVsSpaceCore
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Bridge 1 — `PNP.FiniteAutomata` (Right-Linear `|α| ≤ 1` GNF = Regular) -/

/-- A rule is in right-linear Greibach Normal Form if it has the form `A → a` or `A → a B`
(i.e., `IsGNFRule` with tail length `|α| ≤ 1`). -/
def IsRightLinearGNFRule {N T : Type} (r : Rule N T) : Prop :=
  ∃ (a : T) (α : List N), r.rhs = Sym.tm a :: α.map Sym.nt ∧ α.length ≤ 1

/-- A grammar is in right-linear Greibach Normal Form (`IsRightLinearGNF`) if every rule has
tail length `≤ 1`. -/
def IsRightLinearGNF {N T : Type} (G : GreibCFG N T) : Prop :=
  ∀ r ∈ G.rules, IsRightLinearGNFRule r

/-- Every right-linear GNF grammar is in strict `2`-GNF. -/
theorem IsRightLinearGNF.toIsGNF2 {N T : Type} {G : GreibCFG N T}
    (h : IsRightLinearGNF G) : IsGNF2 G := by
  intro r hr
  obtain ⟨a, α, hα, hlen⟩ := h r hr
  exact ⟨a, α, hα, by omega⟩

/-- Every right-linear GNF grammar is in Greibach Normal Form. -/
theorem IsRightLinearGNF.toIsGNF {N T : Type} {G : GreibCFG N T}
    (h : IsRightLinearGNF G) : IsGNF G :=
  h.toIsGNF2.toIsGNF

/-- Along any run of `gnfToRealTimePDA G` for a right-linear GNF grammar `G`, stack depth
never exceeds `1` (reducing the pushdown store to finite-state control). -/
theorem rightLinearGNF_pda_stack_le_one {N T : Type} {G : GreibCFG N T}
    (hrl : IsRightLinearGNF G) :
    ∀ {k : Nat} {γ₁ γ₂ : List N} {w₁ w₂ : List T},
      PDARunN (gnfToRealTimePDA G) k (γ₁, w₁) (γ₂, w₂) →
      γ₁.length ≤ 1 → γ₂.length ≤ 1 := by
  intro k γ₁ γ₂ w₁ w₂ h
  generalize hc₁ : (γ₁, w₁) = c₁ at h
  generalize hc₂ : (γ₂, w₂) = c₂ at h
  induction h generalizing γ₁ w₁ γ₂ w₂ with
  | zero _ =>
      subst hc₁
      injection hc₂ with hγ _
      subst hγ
      exact id
  | step hs _ ih =>
      subst hc₁ hc₂
      intro hle
      obtain ⟨X, rest, a, w', β, h1, h2, hmem⟩ := hs
      injection h1 with hγ₁ _
      subst hγ₁
      rcases h2 with rfl
      have hrule : Rule.mk X (Sym.tm a :: β.map Sym.nt) ∈ G.rules :=
        mem_gnfToRealTimePDA_transitions_iff.mp hmem
      obtain ⟨a', β', hβeq, hβlen⟩ := hrl _ hrule
      injection hβeq with _ hmap
      have hβeq' : β = β' := List.map_injective_iff.mpr (fun _ _ h => Sym.nt.inj h) hmap
      subst hβeq'
      have hrest0 : rest.length = 0 := by
        simp only [List.length_cons] at hle
        omega
      have hnext_le : (β ++ rest).length ≤ 1 := by simp [List.length_append, hrest0]; exact hβlen
      exact ih rfl rfl hnext_le

/-- Compiles any finite-state `DFA T Q` (with decidable acceptance) into an equivalent
right-linear Greibach Normal Form grammar generating `M.accepts \ {[]}`. -/
noncomputable def dfaToRightLinearGNF {Q T : Type} [Fintype Q] [Fintype T]
    (M : DFA T Q) [DecidablePred (· ∈ M.accept)] : GreibCFG Q T where
  start := M.start
  rules :=
    (Finset.univ.toList.flatMap fun q : Q =>
      Finset.univ.toList.flatMap fun a : T =>
        let q' := M.step q a
        Rule.mk q [Sym.tm a, Sym.nt q'] ::
          if q' ∈ M.accept then [Rule.mk q [Sym.tm a]] else [])

/-- `dfaToRightLinearGNF M` is always in right-linear Greibach Normal Form. -/
theorem dfaToRightLinearGNF_isRightLinearGNF {Q T : Type} [Fintype Q] [Fintype T]
    (M : DFA T Q) [DecidablePred (· ∈ M.accept)] :
    IsRightLinearGNF (dfaToRightLinearGNF M) := by
  intro r hr
  simp only [dfaToRightLinearGNF, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
    true_and, List.mem_cons] at hr
  obtain ⟨q, a, rfl | hacc⟩ := hr
  · exact ⟨a, [M.step q a], rfl, by simp⟩
  · split_ifs at hacc with h
    · simp only [List.mem_singleton] at hacc
      subst hacc
      exact ⟨a, [], rfl, by simp⟩
    · simp at hacc

/-- Exact yields characterization of `dfaToRightLinearGNF M` from any state `q` on nonempty words. -/
private theorem dfaToRightLinearGNF_yields_iff {Q T : Type} [Fintype Q] [Fintype T]
    (M : DFA T Q) [DecidablePred (· ∈ M.accept)] :
    ∀ (w : List T) (q : Q),
      Yields (dfaToRightLinearGNF M) [Sym.nt q] w ↔
        M.evalFrom q w ∈ M.accept ∧ w ≠ [] := by
  intro w
  induction w with
  | nil =>
      intro q
      simp only [ne_eq, not_true_eq_false, and_false, iff_false]
      rintro ⟨k, hk⟩
      exact yieldsN_ne_nil_of_isEpsFree
        (dfaToRightLinearGNF_isRightLinearGNF M).toIsGNF.isEpsFree_and_isUnitFree.1
        hk (List.cons_ne_nil _ _) rfl
  | cons a rest ih =>
      intro q
      cases rest with
      | nil =>
          simp only [DFA.evalFrom_singleton, ne_eq, reduceCtorEq, not_false_eq_true, and_true]
          constructor
          · rintro ⟨k, hk⟩
            obtain ⟨r, k', hr, hlhs, _, hk'⟩ := yieldsN_single_nt_iff.mp hk
            simp only [dfaToRightLinearGNF, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
              true_and, List.mem_cons] at hr
            obtain ⟨q₀, a₀, rfl | hacc⟩ := hr
            · obtain ⟨w', hw', hq'⟩ := yieldsN_cons_tm_iff.mp hk'
              injection hw' with _ hnil
              subst hnil
              exact False.elim (yieldsN_ne_nil_of_isEpsFree
                (dfaToRightLinearGNF_isRightLinearGNF M).toIsGNF.isEpsFree_and_isUnitFree.1
                hq' (List.cons_ne_nil _ _) rfl)
            · split_ifs at hacc with hmem
              · simp only [List.mem_singleton] at hacc
                subst hacc
                dsimp only at hlhs
                subst hlhs
                obtain ⟨w', hw', _⟩ := yieldsN_cons_tm_iff.mp hk'
                injection hw' with ha _
                subst ha
                exact hmem
              · simp at hacc
          · intro hmem
            have hr : Rule.mk q [Sym.tm a] ∈ (dfaToRightLinearGNF M).rules := by
              simp only [dfaToRightLinearGNF, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
                true_and, List.mem_cons]
              exact ⟨q, a, Or.inr (by simp [hmem])⟩
            exact ⟨1, yieldsN_single_nt_iff.mpr ⟨_, 0, hr, rfl, rfl, .cons_tm a .nil⟩⟩
      | cons b rest' =>
          simp only [DFA.evalFrom_cons, ne_eq, reduceCtorEq, not_false_eq_true, and_true]
          constructor
          · rintro ⟨k, hk⟩
            obtain ⟨r, k', hr, hlhs, _, hk'⟩ := yieldsN_single_nt_iff.mp hk
            simp only [dfaToRightLinearGNF, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
              true_and, List.mem_cons] at hr
            obtain ⟨q₀, a₀, rfl | hacc⟩ := hr
            · dsimp only at hlhs
              subst hlhs
              obtain ⟨w', hw', hq'⟩ := yieldsN_cons_tm_iff.mp hk'
              injection hw' with ha hrest
              subst ha hrest
              exact ((ih (M.step q₀ a)).mp ⟨k', hq'⟩).1
            · split_ifs at hacc with hmem
              · simp only [List.mem_singleton] at hacc
                subst hacc
                obtain ⟨w', hw', hnil⟩ := yieldsN_cons_tm_iff.mp hk'
                rcases yieldsN_nil_iff.mp hnil with ⟨_, rfl⟩
                cases hw'
              · simp at hacc
          · intro hmem
            have hsub : Yields (dfaToRightLinearGNF M) [Sym.nt (M.step q a)] (b :: rest') :=
              (ih (M.step q a)).mpr ⟨hmem, List.cons_ne_nil _ _⟩
            obtain ⟨k', hk'⟩ := hsub
            have hr : Rule.mk q [Sym.tm a, Sym.nt (M.step q a)] ∈ (dfaToRightLinearGNF M).rules := by
              simp only [dfaToRightLinearGNF, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
                true_and, List.mem_cons]
              exact ⟨q, a, Or.inl rfl⟩
            exact ⟨k' + 1, yieldsN_single_nt_iff.mpr ⟨_, k', hr, rfl, rfl, .cons_tm a hk'⟩⟩

/-- Exact language theorem for `dfaToRightLinearGNF`: generates `M.accepts \ {[]}`. -/
theorem lang_dfaToRightLinearGNF {Q T : Type} [Fintype Q] [Fintype T]
    (M : DFA T Q) [DecidablePred (· ∈ M.accept)] :
    lang (dfaToRightLinearGNF M) = { w | w ∈ M.accepts ∧ w ≠ [] } := by
  ext w
  rw [mem_lang_iff_yields]
  exact dfaToRightLinearGNF_yields_iff M w M.start

/-- **Live `PNP.FiniteAutomata` Compiler Bridge:** Any finite list of words `words : List (List T)`
compiled via `PNP.FiniteAutomata.compile words` compiles directly into a right-linear GNF
grammar and depth-`≤ 1` real-time PDA accepting `{ w | w ∈ words ∧ w ≠ [] }`. -/
theorem finiteList_compiled_to_rightLinearGNF {T : Type} [Fintype T] [DecidableEq T]
    (words : List (List T)) :
    let M := PNP.FiniteAutomata.compile words
    letI : DecidablePred (· ∈ M.accept) := fun s =>
      decidable_of_iff (PNP.FiniteAutomata.acceptState words s = true)
        (PNP.FiniteAutomata.acceptState_iff words s)
    let G := dfaToRightLinearGNF M
    IsRightLinearGNF G ∧
    lang G = { w | w ∈ words ∧ w ≠ [] } ∧
    pdaLang (gnfToRealTimePDA G) = { w | w ∈ words ∧ w ≠ [] } := by
  let M := PNP.FiniteAutomata.compile words
  let _ : DecidablePred (· ∈ M.accept) := fun s =>
    decidable_of_iff (PNP.FiniteAutomata.acceptState words s = true)
      (PNP.FiniteAutomata.acceptState_iff words s)
  let G := dfaToRightLinearGNF M
  have hrl : IsRightLinearGNF G := dfaToRightLinearGNF_isRightLinearGNF M
  have hlang : lang G = { w | w ∈ words ∧ w ≠ [] } := by
    rw [lang_dfaToRightLinearGNF M]
    ext w
    change (w ∈ M.accepts ∧ w ≠ []) ↔ (w ∈ words ∧ w ≠ [])
    rw [PNP.FiniteAutomata.compile_accepts]
  exact ⟨hrl, hlang, by rw [lang_gnfToRealTimePDA hrl.toIsGNF, hlang]⟩

/-- One-step nonterminal transition set for powerset determinization of a right-linear GNF grammar. -/
def rlNextNTs {N T : Type} [Fintype N] [DecidableEq N] [DecidableEq T]
    (G : GreibCFG N T) (S : Finset N) (a : T) : Finset N :=
  Finset.univ.filter fun B => ∃ A ∈ S, Rule.mk A [Sym.tm a, Sym.nt B] ∈ G.rules

/-- Boolean test checking whether some active nonterminal in `S` has terminal rule `A → a`. -/
def rlHasTermRule {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : GreibCFG N T) (S : Finset N) (a : T) : Bool :=
  decide (∃ A ∈ S, Rule.mk A [Sym.tm a] ∈ G.rules)

/-- Explicit powerset DFA recognizing any right-linear GNF grammar `G` over finite `N`. -/
def rlGNFToDFA {N T : Type} [Fintype N] [DecidableEq N] [DecidableEq T]
    (G : GreibCFG N T) : DFA T (Finset N × Bool) where
  step st a := (rlNextNTs G st.1 a, rlHasTermRule G st.1 a)
  start := ({G.start}, false)
  accept := { st | st.2 = true }

/-- Powerset evaluation invariant: on every nonempty word `w`, `rlGNFToDFA G` accepts from
`(S, b)` iff some `A ∈ S` derives `w` in `G`. -/
private theorem rlGNFToDFA_evalFrom_iff {N T : Type} [Fintype N] [DecidableEq N] [DecidableEq T]
    {G : GreibCFG N T} (hrl : IsRightLinearGNF G) :
    ∀ (w : List T) (S : Finset N) (b : Bool),
      w ≠ [] →
      (((rlGNFToDFA G).evalFrom (S, b) w).2 = true ↔ ∃ A ∈ S, Yields G [Sym.nt A] w) := by
  intro w
  induction w with
  | nil => intro _ _ h; exact absurd rfl h
  | cons a rest ih =>
      intro S b _
      cases rest with
      | nil =>
          simp only [DFA.evalFrom_singleton, rlGNFToDFA, rlHasTermRule, decide_eq_true_eq]
          constructor
          · rintro ⟨A, hA, hr⟩
            exact ⟨A, hA, 1, yieldsN_single_nt_iff.mpr ⟨_, 0, hr, rfl, rfl, .cons_tm a .nil⟩⟩
          · rintro ⟨A, hA, k, hk⟩
            obtain ⟨r, k', hr, hlhs, _, hk'⟩ := yieldsN_single_nt_iff.mp hk
            obtain ⟨a', α, hα, hlen⟩ := hrl r hr
            rw [hα] at hk'
            obtain ⟨w', hw', hαy⟩ := yieldsN_cons_tm_iff.mp hk'
            injection hw' with ha hnil
            subst ha hnil
            cases α with
            | nil =>
                refine ⟨A, hA, ?_⟩
                cases r; dsimp only at hlhs hα; subst hlhs hα; exact hr
            | cons B _ =>
                exact False.elim (yieldsN_ne_nil_of_isEpsFree
                  hrl.toIsGNF.isEpsFree_and_isUnitFree.1 hαy (List.cons_ne_nil _ _) rfl)
      | cons c rest' =>
          rw [DFA.evalFrom_cons]
          change (((rlGNFToDFA G).evalFrom (rlNextNTs G S a, rlHasTermRule G S a)
            (c :: rest')).2 = true) ↔ _
          rw [ih (rlNextNTs G S a) (rlHasTermRule G S a) (List.cons_ne_nil _ _)]
          constructor
          · rintro ⟨B, hB, k', hk'⟩
            simp only [rlNextNTs, Finset.mem_filter, Finset.mem_univ, true_and] at hB
            obtain ⟨A, hA, hr⟩ := hB
            exact ⟨A, hA, k' + 1, yieldsN_single_nt_iff.mpr ⟨_, k', hr, rfl, rfl, .cons_tm a hk'⟩⟩
          · rintro ⟨A, hA, k, hk⟩
            obtain ⟨r, k', hr, hlhs, _, hk'⟩ := yieldsN_single_nt_iff.mp hk
            obtain ⟨a', α, hα, hlen⟩ := hrl r hr
            rw [hα] at hk'
            obtain ⟨w', hw', hαy⟩ := yieldsN_cons_tm_iff.mp hk'
            injection hw' with ha hrest
            subst ha hrest
            cases α with
            | nil =>
                rcases yieldsN_nil_iff.mp hαy with ⟨_, hnil⟩
                cases hnil
            | cons B α' =>
                cases α' with
                | nil =>
                    have hr' : Rule.mk A [Sym.tm a, Sym.nt B] ∈ G.rules := by
                      cases r; dsimp only at hlhs hα; subst hlhs hα; exact hr
                    refine ⟨B, ?_, k', hαy⟩
                    simp only [rlNextNTs, Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨A, hA, hr'⟩
                | cons _ _ => simp at hlen

/-- **Converse Regularity Theorem (`rightLinearGNF_isRegular`):** Every right-linear GNF grammar
over a finite nonterminal type generates a `Language.IsRegular` language, witnessed by the
explicit powerset DFA `rlGNFToDFA G`. -/
theorem rightLinearGNF_isRegular {N T : Type} [Fintype N] [DecidableEq N] [DecidableEq T]
    {G : GreibCFG N T} (hrl : IsRightLinearGNF G) :
    Language.IsRegular (lang G) := by
  refine ⟨Finset N × Bool, inferInstance, rlGNFToDFA G, ?_⟩
  ext w
  change (((rlGNFToDFA G).evalFrom ({G.start}, false) w).2 = true) ↔ w ∈ lang G
  by_cases hw : w = []
  · subst hw
    simp only [DFA.evalFrom_nil, Bool.false_eq_true, false_iff]
    exact nil_not_mem_lang_of_isEpsFree hrl.toIsGNF.isEpsFree_and_isUnitFree.1
  · rw [rlGNFToDFA_evalFrom_iff hrl w {G.start} false hw, mem_lang_iff_yields]
    simp

/-! ## Section 2: Bridge 2 — `PNP.SelfReduciblePSPACE` (Linear Existential Certificates vs. QBF) -/

/-- Deterministic `|w|`-step trace verifier for a real-time PDA: given stack `γ`, input `w`, and
a sequence of candidate push strings `trace`, verifies each transition in lockstep and accepts
iff both input and stack end empty. -/
def validPDATrace {Γ T : Type} [DecidableEq Γ] [DecidableEq T]
    (M : RealTimePDA Γ T) : List Γ → List T → List (List Γ) → Bool
  | [], [], [] => true
  | X :: rest, a :: w, β :: tr =>
      decide ((X, a, β) ∈ M.transitions) && validPDATrace M (β ++ rest) w tr
  | _, _, _ => false

/-- Exact equivalence between `PDARunN` acceptance and existence of a deterministic `|w|`-step
witness trace `trace`. -/
theorem pdaRunN_iff_exists_validTrace {Γ T : Type} [DecidableEq Γ] [DecidableEq T]
    (M : RealTimePDA Γ T) :
    ∀ (w : List T) (γ : List Γ),
      (∃ k, PDARunN M k (γ, w) ([], [])) ↔
        ∃ trace : List (List Γ), trace.length = w.length ∧ validPDATrace M γ w trace = true := by
  intro w
  induction w with
  | nil =>
      intro γ
      cases γ with
      | nil =>
          constructor
          · intro _; exact ⟨[], rfl, rfl⟩
          · intro _; exact ⟨0, .zero _⟩
      | cons X rest =>
          constructor
          · rintro ⟨k, hk⟩
            have hle := pdaRunN_empty_stack_le hk
            simp at hle
          · rintro ⟨tr, hlen, hval⟩
            cases tr with
            | nil => simp [validPDATrace] at hval
            | cons _ _ => simp at hlen
  | cons a w ih =>
      intro γ
      cases γ with
      | nil =>
          constructor
          · rintro ⟨k, hk⟩
            cases hk with
            | step hs _ =>
                obtain ⟨_, _, _, _, _, h1, _, _⟩ := hs
                cases h1
          · rintro ⟨tr, hlen, hval⟩
            cases tr with
            | nil => simp at hlen
            | cons _ _ => simp [validPDATrace] at hval
      | cons X rest =>
          constructor
          · rintro ⟨k, hk⟩
            cases hk with
            | step hs hrest =>
                obtain ⟨X', rest', a', w', β, h1, h2, hmem⟩ := hs
                injection h1 with hγ hw
                injection hγ with hX hrest'
                injection hw with ha hw'
                subst hX hrest' ha hw'
                rcases h2 with rfl
                obtain ⟨tr, hlen, hval⟩ := (ih (β ++ rest)).mp ⟨_, hrest⟩
                refine ⟨β :: tr, by simp [hlen], ?_⟩
                simp [validPDATrace, hmem, hval]
          · rintro ⟨tr, hlen, hval⟩
            cases tr with
            | nil => simp at hlen
            | cons β tr' =>
                simp only [validPDATrace, Bool.and_eq_true, decide_eq_true_eq] at hval
                obtain ⟨hmem, hrest_val⟩ := hval
                have hlen' : tr'.length = w.length := by simpa using hlen
                obtain ⟨k, hk⟩ := (ih (β ++ rest)).mpr ⟨tr', hlen', hrest_val⟩
                exact ⟨k + 1, .step ⟨X, rest, a, w, β, rfl, rfl, hmem⟩ hk⟩

/-- **Exact Linear-Certificate Theorem:** A word `w` is accepted by `M : RealTimePDA Γ T` iff
there exists a length-`|w|` transition trace verified deterministically by `validPDATrace`. -/
theorem pdaLang_iff_exists_linear_trace {Γ T : Type} [DecidableEq Γ] [DecidableEq T]
    (M : RealTimePDA Γ T) (w : List T) :
    w ∈ pdaLang M ↔
      ∃ trace : List (List Γ), trace.length = w.length ∧
        validPDATrace M [M.start] w trace = true :=
  pdaRunN_iff_exists_validTrace M w [M.start]

/-- **Live `PNP.SelfReduciblePSPACE` Bridge:** Unites exact `|w|`-step one-branch existential
certification of real-time PDAs (`pdaLang_iff_exists_linear_trace`) and purely existential
`QBF`/`SAT` (`PNP.SelfReduciblePSPACE.sat_one_branch_witness`) in sharp contrast with
`PNP.SelfReduciblePSPACE.universal_one_sided_spoofing_barrier` for universal `QBF`. -/
theorem greib65_self_reducible_pspace_bridge {Γ T : Type} [DecidableEq Γ] [DecidableEq T]
    (M : RealTimePDA Γ T) :
    (∀ w : List T, w ∈ pdaLang M ↔
      ∃ trace : List (List Γ), trace.length = w.length ∧
        validPDATrace M [M.start] w trace = true) ∧
    (∀ (qs : List Bool), (∀ q ∈ qs, q = true) →
      ∀ (f : PNP.FiniteSearch.Formula qs.length) (a : PNP.FiniteSearch.Assignment qs.length),
        f.eval a = true → PNP.SelfReduciblePSPACE.evalQBF qs f = true) ∧
    (∀ (qs : List Bool), (∀ q ∈ qs, q = false) →
      ∀ (Q : List (PNP.FiniteSearch.Assignment qs.length)), Q.length < 2 ^ qs.length →
        ∃ s : PNP.FiniteSearch.Assignment qs.length,
          PNP.SelfReduciblePSPACE.evalQBF qs (PNP.SelfReduciblePSPACE.avoidSecret s) = false ∧
          PNP.SelfReduciblePSPACE.evalQBF qs (PNP.SelfReduciblePSPACE.tautFormula qs.length) = true) := by
  refine ⟨pdaLang_iff_exists_linear_trace M,
    fun qs hq f a ha => PNP.SelfReduciblePSPACE.sat_one_branch_witness qs hq f a ha,
    fun qs hq Q hQ => ?_⟩
  obtain ⟨s, hf, ht, _, _, _⟩ :=
    PNP.SelfReduciblePSPACE.universal_one_sided_spoofing_barrier qs hq Q hQ
  exact ⟨s, hf, ht⟩

/-! ## Section 3: Bridge 3 — `PNP.CKSAPTimeEqPSPACETheorem` (Live `ATM` & Linear-Space `dfsEval`) -/

/-- Compiles any `RealTimePDA Γ T` into a configuration-graph alternating machine
`ATM (List Γ × List T)` whose configurations are `(stack, remainingInput)`, with purely
existential active states and exact `|w|`-depth acceptance. -/
def realTimePDAToATM {Γ T : Type} [DecidableEq Γ] [DecidableEq T]
    (M : RealTimePDA Γ T) : ATM (List Γ × List T) where
  mode c :=
    match c with
    | ([], []) => .acc
    | ([], _ :: _) => .rej
    | (_ :: _, []) => .rej
    | (_ :: _, _ :: _) => .exist
  next c :=
    match c with
    | (X :: rest, a :: w) => (M.trans X a).map fun β => (β ++ rest, w)
    | _ => []

/-- `realTimePDAToATM M` is purely nondeterministic (zero universal states / zero alternations). -/
theorem realTimePDAToATM_isNondet {Γ T : Type} [DecidableEq Γ] [DecidableEq T]
    (M : RealTimePDA Γ T) : (realTimePDAToATM M).IsNondet := by
  rintro ⟨γ, w⟩
  cases γ <;> cases w <;> simp [realTimePDAToATM]

/-- Every configuration of `realTimePDAToATM M` has branching factor at most `M.transitions.length`. -/
theorem realTimePDAToATM_branching_le {Γ T : Type} [DecidableEq Γ] [DecidableEq T]
    (M : RealTimePDA Γ T) (c : List Γ × List T) :
    ((realTimePDAToATM M).next c).length ≤ M.transitions.length := by
  rcases c with ⟨γ, w⟩
  cases γ with
  | nil => simp [realTimePDAToATM]
  | cons X rest =>
      cases w with
      | nil => simp [realTimePDAToATM]
      | cons a w' =>
          simp only [realTimePDAToATM, List.length_map, RealTimePDA.trans]
          exact List.length_filterMap_le _ _

/-- Depth-`|w|` game-tree evaluation of `realTimePDAToATM M` matches `PDARunN` acceptance exactly. -/
theorem realTimePDAToATM_eval_iff_run {Γ T : Type} [DecidableEq Γ] [DecidableEq T]
    (M : RealTimePDA Γ T) :
    ∀ (w : List T) (γ : List Γ),
      (realTimePDAToATM M).eval w.length (γ, w) = true ↔ ∃ k, PDARunN M k (γ, w) ([], []) := by
  intro w
  induction w with
  | nil =>
      intro γ
      cases γ with
      | nil =>
          simp only [List.length_nil, ATM.eval_zero_iff, realTimePDAToATM, true_iff]
          exact ⟨0, .zero _⟩
      | cons X rest =>
          simp only [List.length_nil, ATM.eval_zero_iff, realTimePDAToATM, reduceCtorEq, false_iff]
          rintro ⟨k, hk⟩
          have hle := pdaRunN_empty_stack_le hk
          simp at hle
  | cons a w ih =>
      intro γ
      cases γ with
      | nil =>
          simp only [List.length_cons, ATM.eval, realTimePDAToATM, Bool.false_eq_true, false_iff]
          rintro ⟨k, hk⟩
          cases hk with
          | step hs _ =>
              obtain ⟨_, _, _, _, _, h1, _, _⟩ := hs
              cases h1
      | cons X rest =>
          simp only [List.length_cons, ATM.eval, realTimePDAToATM, List.any_map, List.any_eq_true,
            Function.comp_apply, RealTimePDA.mem_trans_iff]
          constructor
          · rintro ⟨β, hmem, hev⟩
            obtain ⟨k, hk⟩ := (ih (β ++ rest)).mp hev
            exact ⟨k + 1, .step ⟨X, rest, a, w, β, rfl, rfl, hmem⟩ hk⟩
          · rintro ⟨k, hk⟩
            cases hk with
            | step hs hrest =>
                obtain ⟨X', rest', a', w', β, h1, h2, hmem⟩ := hs
                injection h1 with hγ hw
                injection hγ with hX hrest'
                injection hw with ha hw'
                subst hX hrest' ha hw'
                rcases h2 with rfl
                exact ⟨β, hmem, (ih (β ++ rest)).mpr ⟨_, hrest⟩⟩

/-- **Exact Depth-`|w|` ATM Acceptance:** `(realTimePDAToATM M).eval w.length ([M.start], w) = true`
iff `w ∈ pdaLang M`. -/
theorem realTimePDAToATM_eval_iff {Γ T : Type} [DecidableEq Γ] [DecidableEq T]
    (M : RealTimePDA Γ T) (w : List T) :
    (realTimePDAToATM M).eval w.length ([M.start], w) = true ↔ w ∈ pdaLang M :=
  realTimePDAToATM_eval_iff_run M w [M.start]

/-- **Linear-Space Path-Replay Theorem (`NTIME(n) ⊆ DSPACE(O(n))` via CKS `dfsEval`):**
For any `RealTimePDA M` and word `w`, the CKS path-replay evaluator `dfsEval` decides
`w ∈ pdaLang M` with recursion stack depth `≤ |w|` and branch indices `< |M.transitions|`. -/
theorem realTimePDAToATM_dfsEval_in_linear_space {Γ T : Type} [DecidableEq Γ] [DecidableEq T]
    (M : RealTimePDA Γ T) (w : List T) :
    (dfsEval (realTimePDAToATM M) ([M.start], w) w.length [] = true ↔ w ∈ pdaLang M) ∧
    (∀ t' q, Calls (realTimePDAToATM M) ([M.start], w) w.length [] t' q →
      q.length ≤ w.length ∧ ∀ i ∈ q, i < M.transitions.length) := by
  refine ⟨by rw [dfsEval_eq_eval]; exact realTimePDAToATM_eval_iff M w, fun t' q hc => ?_⟩
  obtain ⟨h1, h2, -⟩ :=
    dfs_calls_bound (realTimePDAToATM M) ([M.start], w) (fun _ => 0) M.transitions.length
      w.length 0 (realTimePDAToATM_branching_le M) (fun _ _ _ => le_refl 0) hc
  exact ⟨h1, h2⟩

/-- **Live `PNP.CKSAPTimeEqPSPACETheorem` Bridge:** Couples the zero-alternation linear-depth,
linear-space `dfsEval` simulation of every CFG (via `toGNF` → `gnfToRealTimePDA` →
`realTimePDAToATM`) with CKS's bounded-alternation `Σ_k ⊆ APTIME ⊆ PSPACE` theorem
(`PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace`). -/
theorem greib65_cks_aptime_pspace_bridge {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : GreibCFG N T) :
    let M := gnfToRealTimePDA (toGNF G)
    let A := realTimePDAToATM M
    A.IsNondet ∧
    (∀ w : List T,
      (dfsEval A ([M.start], w) w.length [] = true ↔ w ∈ lang G \ {[]}) ∧
      (∀ t' q, Calls A ([M.start], w) w.length [] t' q →
        q.length ≤ w.length ∧ ∀ i ∈ q, i < M.transitions.length)) ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      (dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex [])) := by
  let M := gnfToRealTimePDA (toGNF G)
  have hlang : pdaLang M = lang G \ {[]} := by
    rw [lang_gnfToRealTimePDA (greib65_toGNF_isGNF G), greib65_toGNF_lang_eq]
  refine ⟨realTimePDAToATM_isNondet M, fun w => ?_,
    fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩
  have h := realTimePDAToATM_dfsEval_in_linear_space M w
  rw [hlang] at h
  exact h

/-! ## Section 4: Bridge 4 — `PNP.SATTimeSpaceTradeoff` (Strict `2`-GNF Stack Space vs. Barriers) -/

/-- Every transition of the real-time PDA compiled from a strict `2`-GNF grammar pushes at most
`2` symbols, so stack depth increases by at most `+1` per input symbol (`γ₂.length ≤ γ₁.length + t`). -/
theorem gnf2_pda_stack_growth_bound {N T : Type} {G : GreibCFG N T} (h2 : IsGNF2 G) :
    ∀ {t : Nat} {γ₁ γ₂ : List N} {w₁ w₂ : List T},
      PDARunN (gnfToRealTimePDA G) t (γ₁, w₁) (γ₂, w₂) →
      γ₂.length ≤ γ₁.length + t ∧ γ₂.length ≤ γ₁.length + w₁.length := by
  intro t γ₁ γ₂ w₁ w₂ h
  have hstep : ∀ {k : Nat} {α₁ α₂ : List N} {u₁ u₂ : List T},
      PDARunN (gnfToRealTimePDA G) k (α₁, u₁) (α₂, u₂) → α₂.length ≤ α₁.length + k := by
    intro k α₁ α₂ u₁ u₂ hr
    generalize hc₁ : (α₁, u₁) = c₁ at hr
    generalize hc₂ : (α₂, u₂) = c₂ at hr
    induction hr generalizing α₁ u₁ α₂ u₂ with
    | zero _ =>
        subst hc₁
        injection hc₂ with hα _
        subst hα
        simp
    | step hs _ ih =>
        subst hc₁ hc₂
        obtain ⟨X, rest, a, u', β, h1, h2, hmem⟩ := hs
        injection h1 with hα₁ _
        subst hα₁
        rcases h2 with rfl
        have hrule : Rule.mk X (Sym.tm a :: β.map Sym.nt) ∈ G.rules :=
          mem_gnfToRealTimePDA_transitions_iff.mp hmem
        obtain ⟨_, β', hβeq, hβlen⟩ := h2 _ hrule
        injection hβeq with _ hmap
        have hβeq' : β = β' := List.map_injective_iff.mpr (fun _ _ h => Sym.nt.inj h) hmap
        subst hβeq'
        have hih := ih rfl rfl
        simp only [List.length_append] at hih
        simp only [List.length_cons]
        omega
  have hlen_t := hstep h
  have hlen_w := pdaRunN_input_length h
  exact ⟨hlen_t, by omega⟩

/-- **Live `PNP.SATTimeSpaceTradeoff` Bridge:** Contrasts the unconditional linear-time,
linear-stack-space (`|w|` steps, stack depth `≤ |w| + 1`) real-time PDA execution of every
CFG (via `toGNF2`) against Fortnow–Lipton–van Melkebeek indirect-diagonalization barriers for
sub-quadratic-time, small-space `SAT` (`one_round_c_squared_lt_two`, `two_round_c_cubed_lt_two`,
`indirect_diag_barrier_model`). -/
theorem greib65_sat_time_space_tradeoff_bridge {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : GreibCFG N T) :
    (∀ {t : Nat} {γ : List (LC2NT (BinNT (CNFWrapNT N T)))} {w₁ w₂ : List T},
      PDARunN (gnfToRealTimePDA (toGNF2 G)) t ([(toGNF2 G).start], w₁) (γ, w₂) →
        γ.length ≤ t + 1 ∧ γ.length ≤ w₁.length + 1) ∧
    (∀ {Lang : Type} (sys : PNP.SATTimeSpaceTradeoff.TimeSpaceSystem Lang),
      sys.D = 1 → ∀ {c : ℚ}, 0 ≤ c →
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace sys c 0 → c ^ 2 < 2 → False) ∧
    (∀ {Lang : Type} (sys : PNP.SATTimeSpaceTradeoff.TimeSpaceSystem Lang),
      sys.D = 1 → ∀ {c : ℚ}, 0 ≤ c →
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace sys c 0 → c ^ 3 < 2 → False) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 := by
  refine ⟨fun h => ?_,
    fun {_} sys hD1 {_} hc hsat hc2 =>
      PNP.SATTimeSpaceTradeoff.one_round_c_squared_lt_two sys hD1 hc hsat hc2,
    fun {_} sys hD1 {_} hc hsat hc3 =>
      PNP.SATTimeSpaceTradeoff.two_round_c_cubed_lt_two sys hD1 hc hsat hc3,
    PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model⟩
  have hb := gnf2_pda_stack_growth_bound (greib65_toGNF2_isGNF2 G) h
  simpa [Nat.add_comm] using hb

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` (Master Atlas Integration) -/

/-- **Master Atlas Synthesis (`greib65_grand_barrier_atlas_synthesis`):**
Integrates the complete Greibach (1965) formalization (`toGNF`, `toGNF2`, `RealTimePDA`,
regular right-linear fragment, CKS linear-space `dfsEval`, and strict `2`-GNF linear stack
growth) into the repository's grand complexity and barrier synthesis
(`PNP.GrandBarrierSynthesis`). -/
theorem greib65_grand_barrier_atlas_synthesis [Entailment.Consistent Peano] :
    -- (1) Greibach (1965) Normal Form & exact `|w|`-step derivation bound for every CFG:
    (∀ {N T : Type} [DecidableEq N] [DecidableEq T] (G : GreibCFG N T),
      IsGNF (toGNF G) ∧ lang (toGNF G) = lang G \ {[]} ∧
      (∀ (k : Nat) (w : List T),
        LeftDerivesN (toGNF G) k [Sym.nt (toGNF G).start] (w.map Sym.tm) → k = w.length) ∧
      (IsGNF2 (toGNF2 G) ∧ lang (toGNF2 G) = lang G \ {[]})) ∧
    -- (2) Real-time (`ε`-move-free) single-state empty-stack PDA characterization:
    (∀ {T : Type} [DecidableEq T] (L : Set (List T)),
      (∃ (N : Type) (_ : DecidableEq N) (G : GreibCFG N T), L = lang G \ {[]}) ↔
      (∃ (Γ : Type) (_ : DecidableEq Γ) (M : RealTimePDA Γ T), L = pdaLang M)) ∧
    -- (3) Right-linear (`|α| ≤ 1`) GNF fragment equals regular languages (`PNP.FiniteAutomata`):
    (∀ {N T : Type} [Fintype N] [DecidableEq N] [DecidableEq T] {G : GreibCFG N T},
      IsRightLinearGNF G → Language.IsRegular (lang G)) ∧
    -- (4) Linear-space CKS `dfsEval` simulation of every real-time PDA:
    (∀ {Γ T : Type} [DecidableEq Γ] [DecidableEq T] (M : RealTimePDA Γ T) (w : List T),
      (dfsEval (realTimePDAToATM M) ([M.start], w) w.length [] = true ↔ w ∈ pdaLang M) ∧
      (∀ t' q, Calls (realTimePDAToATM M) ([M.start], w) w.length [] t' q →
        q.length ≤ w.length ∧ ∀ i ∈ q, i < M.transitions.length)) ∧
    -- (5) Grand Barrier Synthesis constructive lower bounds & four-barrier panorama:
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) := by
  refine ⟨fun G => ?_, fun L => (greib65_realtime_epfree_pda_equiv L).1,
    fun hrl => rightLinearGNF_isRegular hrl,
    fun M w => realTimePDAToATM_dfsEval_in_linear_space M w, ?_⟩
  · have h := greib65_greibach_normal_form G
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
  · exact ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
      PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.1.2.2⟩

end PNP.GreibachNormalForm65Atlas
