/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Kozen83CTLEmbeddingAndBisimTheorem
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.FiniteAutomata
import PNP.SelfReduciblePSPACE
import PNP.ComputablePeanoProof
import PNP.GrandBarrierSynthesis

/-!
# Propositional Modal μ-Calculus (Kozen 1983): Cross-Module Atlas

This capstone bundles the formalization of Dexter Kozen, *"Results on the propositional
μ-calculus"*, *Theoretical Computer Science* 27(3):333–354 (December 1983,
`doi:10.1016/0304-3975(82)90125-6`), developed across `PNP.Kozen83MuCalcSyntaxKripkeCore`,
`PNP.Kozen83FixedPointParityGameCore`, and `PNP.Kozen83CTLEmbeddingAndBisimTheorem`, and connects
it through five structural bridges to live modules of this repository:

1. **Bridge 1 (`PNP.CKSAPTimeEqPSPACETheorem` / `PNP.CKSAlternatingTMCore`):**
   fixpoint-free modal `μ`-calculus (`HML`) model checking on any finite `FinMuLTS` is an exact
   Chandra–Kozen–Stockmeyer alternating machine (`hmlATM`), halting within depth `φ.size`,
   agreeing identically with `decideMuSat` (`hmlATM_eval_eq_decideMuSat`), and matching CKS
   machine duality `ATM.dual` with Kozen's De Morgan negation duality `MuForm.dual`
   (`hmlATM_dual_eq_decideMuSat_dual`).
2. **Bridge 2 (`PNP.FiniteAutomata`):**
   lifting any `DFA` (and specifically `FiniteAutomata.compile words`) to a deterministic
   `MuLTS` (`dfaToMuLTS`) equates word membership `input ∈ words` both to iterated `L_μ`
   diamond satisfaction (`finiteAutomata_compile_iff_muDenote`) and to `PDL` sequential-program
   satisfaction (`finiteAutomata_compile_iff_pdlSat`).
3. **Bridge 3 (`PNP.SelfReduciblePSPACE`):**
   prenex `QBF` evaluation (`evalQBF` and raw-word `qbfWord (encodeQBF qs f)`) is exact modal
   `μ`-calculus model checking (`qbfPrefixToMu qs`, alternation depth `0`) over the concrete
   Boolean restriction transition system `qbfRestrictionLTS` (`qbf_eval_iff_muDenote`,
   `qbfWord_iff_muDenote`).
4. **Bridge 4 (`PNP.ComputablePeanoProof`):**
   the primitive-recursive Peano proof checker `checkProofPeanoNat` induces a concrete proof-search
   Kripke structure `peanoProofLTS` whose atomic valuation is `PrimrecPred` and in which the
   least-fixed-point reachability formula `reachMu () = μX. p ∨ ⟨•⟩X` characterizes Peano
   provability (`peanoProofLTS_reach_iff_provable`).
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`):**
   synthesizes the full Kozen (1983) modal `μ`-calculus package (`kozen83_modal_mu_calculus_atlas`)
   alongside the repository's unconditional constructive separation suite
   (`kozen83_grand_barrier_synthesis_bridge`).

## Prior-Art Credit and Honest Scope Notes

This formalization credits Dexter Kozen (1983), Emerson & Jutla (1991 parity-game
characterization), Walukiewicz (1995/2000 completeness of Kozen's axiom system), Bradfield &
Stirling (2007 *Modal Mu-Calculi*), and prior Coq/Isabelle/Lean formalizations of the modal
`μ`-calculus.

**Scope boundaries:**
* This development formalizes Knaster–Tarski semantics, De Morgan complementation, unfolding and
  Park induction/coinduction, the executable finite-state Kleene decider `decideMuSat`, full
  bisimulation invariance on arbitrary LTSs, the general `k`-priority finite-state model-checking
  parity-game characterization (`kozen83_mc_parity_game_iff`) and determinacy, exact embeddings
  of `CTL` and `PDL`, Kozen axiom soundness, the strict separations `HML ⊊ L_μ` and `CTL ⊊ L_μ`,
  and alternation-depth-2 Büchi fairness (`infOftenMu`).
* Walukiewicz's (1995/2000) syntactic completeness of Kozen's axiom system (for all valid `L_μ`
  formulas) and Bradfield's strict alternation-depth hierarchy for arbitrary depth `k ≥ 3` are
  substantial external results not formalized here.
* All bridges are direct structural semantic theorems without complexity wrapper predicates.
-/

namespace PNP.ModalMuCalculusKozen83Atlas

open PNP.Kozen83MuCalcSyntaxKripkeCore
open PNP.Kozen83FixedPointParityGameCore
open PNP.Kozen83CTLEmbeddingAndBisimTheorem
open PNP.CKSAlternatingTMCore

/-! ## Bridge 1: `PNP.CKSAlternatingTMCore` / `PNP.CKSAPTimeEqPSPACETheorem` (`HML` as `ATM`) -/

/-- The Chandra–Kozen–Stockmeyer alternating configuration-graph machine `hmlATM M` evaluating
fixpoint-free modal `μ`-calculus (`HML`) formulas on a finite transition system `M : FinMuLTS`:
`∨`/`⟨a⟩` are existential, `∧`/`[a]` are universal, and literals halt accepting or rejecting. -/
def hmlATM {n : Nat} {AP Act : Type} (M : FinMuLTS n AP Act) :
    ATM (Fin n × MuForm AP Act) where
  mode
    | (_, .tt) => .acc
    | (_, .ff) => .rej
    | (s, .atom p) => if M.val p s then .acc else .rej
    | (s, .negAtom p) => if M.val p s then .rej else .acc
    | (_, .or _ _) => .exist
    | (_, .and _ _) => .univ
    | (_, .dia _ _) => .exist
    | (_, .box _ _) => .univ
    | (_, .fvar _) => .rej
    | (_, .mu _ _) => .rej
    | (_, .nu _ _) => .rej
  next
    | (s, .and φ ψ) => [(s, φ), (s, ψ)]
    | (s, .or φ ψ) => [(s, φ), (s, ψ)]
    | (s, .dia a φ) => (M.succs a s).map fun t => (t, φ)
    | (s, .box a φ) => (M.succs a s).map fun t => (t, φ)
    | _ => []

/-- Every `HML` formula halts on `hmlATM M` within depth `φ.size`. -/
theorem hmlATM_halts {n : Nat} {AP Act : Type} (M : FinMuLTS n AP Act)
    (φ : MuForm AP Act) (hHML : IsHML φ) :
    ∀ s : Fin n, (hmlATM M).HaltsIn φ.size (s, φ) := by
  induction φ with
  | tt => intro s; exact Or.inl rfl
  | ff => intro s; exact Or.inr (Or.inl rfl)
  | atom p =>
      intro s
      change (if M.val p s = true then Mode.acc else Mode.rej) = .acc ∨
        (if M.val p s = true then Mode.acc else Mode.rej) = .rej ∨ _
      cases M.val p s <;> simp
  | negAtom p =>
      intro s
      change (if M.val p s = true then Mode.rej else Mode.acc) = .acc ∨
        (if M.val p s = true then Mode.rej else Mode.acc) = .rej ∨ _
      cases M.val p s <;> simp
  | fvar _ | mu _ _ | nu _ _ => exact False.elim hHML
  | and φ₁ φ₂ ih₁ ih₂ =>
      intro s
      have hs : (MuForm.and φ₁ φ₂).size = (φ₁.size + φ₂.size) + 1 := by simp [MuForm.size]; omega
      rw [hs]
      refine Or.inr (Or.inr fun d hd => ?_)
      simp only [hmlATM, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact (hmlATM M).haltsIn_mono_le (Nat.le_add_right _ _) (ih₁ hHML.1 s)
      · exact (hmlATM M).haltsIn_mono_le (Nat.le_add_left _ _) (ih₂ hHML.2 s)
  | or φ₁ φ₂ ih₁ ih₂ =>
      intro s
      have hs : (MuForm.or φ₁ φ₂).size = (φ₁.size + φ₂.size) + 1 := by simp [MuForm.size]; omega
      rw [hs]
      refine Or.inr (Or.inr fun d hd => ?_)
      simp only [hmlATM, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact (hmlATM M).haltsIn_mono_le (Nat.le_add_right _ _) (ih₁ hHML.1 s)
      · exact (hmlATM M).haltsIn_mono_le (Nat.le_add_left _ _) (ih₂ hHML.2 s)
  | dia a φ₁ ih =>
      intro s
      have hs : (MuForm.dia a φ₁).size = φ₁.size + 1 := by simp [MuForm.size]; omega
      rw [hs]
      refine Or.inr (Or.inr fun d hd => ?_)
      simp only [hmlATM, List.mem_map] at hd
      obtain ⟨t, _, rfl⟩ := hd
      exact ih hHML t
  | box a φ₁ ih =>
      intro s
      have hs : (MuForm.box a φ₁).size = φ₁.size + 1 := by simp [MuForm.size]; omega
      rw [hs]
      refine Or.inr (Or.inr fun d hd => ?_)
      simp only [hmlATM, List.mem_map] at hd
      obtain ⟨t, _, rfl⟩ := hd
      exact ih hHML t

/-- Exact agreement between CKS alternating game-tree evaluation `(hmlATM M).eval t (s, φ)` and
the finite-state `L_μ` model checker `decideMuSat M φ s` for all `HML` formulas and `t ≥ φ.size`. -/
theorem hmlATM_eval_eq_decideMuSat {n : Nat} {AP Act : Type} (M : FinMuLTS n AP Act)
    (φ : MuForm AP Act) (hHML : IsHML φ) :
    ∀ {t : Nat}, φ.size ≤ t → ∀ s : Fin n,
      (hmlATM M).eval t (s, φ) = decideMuSat M φ s := by
  induction φ with
  | tt =>
      intro t ht s
      cases t with
      | zero => simp [MuForm.size] at ht
      | succ t => rfl
  | ff =>
      intro t ht s
      cases t with
      | zero => simp [MuForm.size] at ht
      | succ t => rfl
  | atom p =>
      intro t ht s
      cases t with
      | zero => simp [MuForm.size] at ht
      | succ t =>
          simp only [ATM.eval, hmlATM, decideMuSat, muEvalFin]
          cases M.val p s <;> rfl
  | negAtom p =>
      intro t ht s
      cases t with
      | zero => simp [MuForm.size] at ht
      | succ t =>
          simp only [ATM.eval, hmlATM, decideMuSat, muEvalFin]
          cases M.val p s <;> rfl
  | fvar _ | mu _ _ | nu _ _ => exact False.elim hHML
  | and φ₁ φ₂ ih₁ ih₂ =>
      intro t ht s
      cases t with
      | zero => simp [MuForm.size] at ht
      | succ t =>
          simp only [MuForm.size] at ht
          change ([(s, φ₁), (s, φ₂)].all ((hmlATM M).eval t)) =
            (muEvalFin M (fun _ _ => false) φ₁ s && muEvalFin M (fun _ _ => false) φ₂ s)
          simp only [List.all_cons, List.all_nil, Bool.and_true]
          rw [ih₁ hHML.1 (by omega) s, ih₂ hHML.2 (by omega) s]
          rfl
  | or φ₁ φ₂ ih₁ ih₂ =>
      intro t ht s
      cases t with
      | zero => simp [MuForm.size] at ht
      | succ t =>
          simp only [MuForm.size] at ht
          change ([(s, φ₁), (s, φ₂)].any ((hmlATM M).eval t)) =
            (muEvalFin M (fun _ _ => false) φ₁ s || muEvalFin M (fun _ _ => false) φ₂ s)
          simp only [List.any_cons, List.any_nil, Bool.or_false]
          rw [ih₁ hHML.1 (by omega) s, ih₂ hHML.2 (by omega) s]
          rfl
  | dia a φ₁ ih =>
      intro t ht s
      cases t with
      | zero => simp [MuForm.size] at ht
      | succ t =>
          simp only [MuForm.size] at ht
          change (((M.succs a s).map (fun x => (x, φ₁))).any ((hmlATM M).eval t)) =
            ((M.succs a s).any (muEvalFin M (fun _ _ => false) φ₁))
          rw [List.any_map]
          congr 1
          funext x
          exact ih hHML (by omega) x
  | box a φ₁ ih =>
      intro t ht s
      cases t with
      | zero => simp [MuForm.size] at ht
      | succ t =>
          simp only [MuForm.size] at ht
          change (((M.succs a s).map (fun x => (x, φ₁))).all ((hmlATM M).eval t)) =
            ((M.succs a s).all (muEvalFin M (fun _ _ => false) φ₁))
          rw [List.all_map]
          congr 1
          funext x
          exact ih hHML (by omega) x

/-- Exact equivalence between CKS inductive `ATM.Accepts` on `hmlATM M` and Knaster–Tarski
`L_μ` satisfaction on `M.toMuLTS`. -/
theorem hmlATM_accepts_iff_muDenote {n : Nat} {AP Act : Type} (M : FinMuLTS n AP Act)
    (φ : MuForm AP Act) (hHML : IsHML φ) (s : Fin n) :
    (hmlATM M).Accepts (s, φ) ↔ s ∈ muDenote M.toMuLTS (fun _ => ∅) φ := by
  rw [(hmlATM M).accepts_iff_eval_of_haltsIn (hmlATM_halts M φ hHML s),
      hmlATM_eval_eq_decideMuSat M φ hHML le_rfl s, decideMuSat_iff]

/-- CKS alternating-machine duality (`ATM.dual`) on `hmlATM M` coincides identically with Kozen's
De Morgan negation duality (`MuForm.dual`) under `decideMuSat`. -/
theorem hmlATM_dual_eq_decideMuSat_dual {n : Nat} {AP Act : Type} (M : FinMuLTS n AP Act)
    (φ : MuForm AP Act) (hHML : IsHML φ) (s : Fin n) :
    (hmlATM M).dual.eval φ.size (s, φ) = decideMuSat M φ.dual s := by
  rw [ATM.eval_dual (hmlATM M) (hmlATM_halts M φ hHML s),
      hmlATM_eval_eq_decideMuSat M φ hHML le_rfl s]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, decideMuSat_iff, decideMuSat_iff,
      kozen83_dual_complement_closed M.toMuLTS (isClosed_of_isHML φ hHML)]
  rfl

/-! ## Bridge 2: `PNP.FiniteAutomata` (Compiled DFAs as `MuLTS` + Exact `PDL`/`L_μ` Acceptance) -/

/-- Lift any deterministic finite automaton `D : DFA α σ` to a deterministic `MuLTS σ Unit α`
where atom `()` marks accepting states and action `a` follows `D.step`. -/
def dfaToMuLTS {α σ : Type} (D : DFA α σ) : MuLTS σ Unit α where
  val _ := D.accept
  step a s := {D.step s a}

/-- Compile a finite word `w : List α` into a sequential `L_μ` diamond chain `⟨a₁⟩⋯⟨aₖ⟩ψ`. -/
def wordDiaMu {α : Type} : List α → MuForm Unit α → MuForm Unit α
  | [], ψ => ψ
  | a :: as, ψ => .dia a (wordDiaMu as ψ)

/-- Compile a finite word `w : List α` into a sequential `PDL` program `a₁ ; ⋯ ; aₖ`. -/
def wordToPDLProg {α : Type} : List α → PDLProg Unit α
  | [] => .test .tt
  | a :: as => .seq (.atomAct a) (wordToPDLProg as)

/-- Evaluating `wordDiaMu w (.atom ())` on `dfaToMuLTS D` characterizes `DFA.evalFrom`. -/
theorem dfaToMuLTS_wordDia_iff {α σ : Type} (D : DFA α σ) (ρ : Nat → Set σ)
    (w : List α) : ∀ s : σ,
    D.evalFrom s w ∈ D.accept ↔ s ∈ muDenote (dfaToMuLTS D) ρ (wordDiaMu w (.atom ())) := by
  induction w with
  | nil => intro s; simp [wordDiaMu, dfaToMuLTS]
  | cons a as ih =>
      intro s
      rw [DFA.evalFrom_cons, ih (D.step s a)]
      change D.step s a ∈ muDenote (dfaToMuLTS D) ρ (wordDiaMu as (.atom ())) ↔
        ∃ t ∈ ({D.step s a} : Set σ), t ∈ muDenote (dfaToMuLTS D) ρ (wordDiaMu as (.atom ()))
      simp

/-- **Bridge 2A (`PNP.FiniteAutomata` → `L_μ`):**
an input word belongs to `words` iff the start state of `FiniteAutomata.compile words` satisfies
the `L_μ` formula `wordDiaMu input (.atom ())` in `dfaToMuLTS`. -/
theorem finiteAutomata_compile_iff_muDenote {α : Type} [DecidableEq α]
    (words : List (List α)) (input : List α) (ρ : Nat → Set (FiniteAutomata.ListState words)) :
    input ∈ words ↔
      (FiniteAutomata.compile words).start ∈
        muDenote (dfaToMuLTS (FiniteAutomata.compile words)) ρ (wordDiaMu input (.atom ())) := by
  rw [← FiniteAutomata.compile_accepts words input]
  exact dfaToMuLTS_wordDia_iff (FiniteAutomata.compile words) ρ input _

/-- **Bridge 2B (`PNP.FiniteAutomata` → `PDL` → `L_μ`):**
`wordToPDLProg` matches `DFA.evalFrom` exactly under `pdlRel`, so `input ∈ words` iff the
compiled DFA satisfies the `PDL` existential program formula `⟨wordToPDLProg input⟩⊤_acc`. -/
theorem finiteAutomata_compile_iff_pdlSat {α : Type} [DecidableEq α]
    (words : List (List α)) (input : List α) :
    input ∈ words ↔
      pdlSat (dfaToMuLTS (FiniteAutomata.compile words)) (FiniteAutomata.compile words).start
        (.dia (wordToPDLProg input) (.atom ())) := by
  have hrel : ∀ {σ : Type} (D : DFA α σ) (w : List α) (s t : σ),
      pdlRel (dfaToMuLTS D) (wordToPDLProg w) s t ↔ t = D.evalFrom s w := by
    intro σ D w
    induction w with
    | nil =>
        intro s t
        simp [wordToPDLProg, pdlRel, pdlSat, eq_comm]
    | cons a as ih =>
        intro s t
        simp only [wordToPDLProg, pdlRel, dfaToMuLTS, Set.mem_singleton_iff, DFA.evalFrom_cons]
        constructor
        · rintro ⟨u, rfl, hu⟩; exact (ih (D.step s a) t).mp hu
        · intro h; exact ⟨D.step s a, rfl, (ih (D.step s a) t).mpr h⟩
  rw [← FiniteAutomata.compile_accepts words input, DFA.mem_accepts]
  simp only [DFA.eval, pdlSat, dfaToMuLTS]
  constructor
  · intro hacc
    exact ⟨_, (hrel (FiniteAutomata.compile words) input _ _).mpr rfl, hacc⟩
  · rintro ⟨t, ht, hacc⟩
    rw [(hrel (FiniteAutomata.compile words) input _ _).mp ht] at hacc
    exact hacc

/-! ## Bridge 3: `PNP.SelfReduciblePSPACE` (Prenex `QBF` as Modal `μ`-Calculus Model Checking) -/

/-- State space of the `QBF` restriction transition system: dependent pairs `⟨n, f⟩` of an
arity `n` and a propositional `Formula n`. -/
abbrev QBFState := (n : Nat) × PNP.FiniteSearch.Formula n

/-- The `QBF` restriction Labeled Transition System: action `b : Bool` steps `⟨n + 1, f⟩` to
`⟨n, f.restrict b⟩`, and atom `()` holds at closed formulas `⟨0, f⟩` evaluating to `true`. -/
def qbfRestrictionLTS : MuLTS QBFState Unit Bool where
  val _ := {x | match x with | ⟨0, f⟩ => f.eval Fin.elim0 = true | ⟨_ + 1, _⟩ => False}
  step b x := match x with
    | ⟨0, _⟩ => ∅
    | ⟨_ + 1, f⟩ => {⟨_, f.restrict b⟩}

/-- Compile a prenex quantifier prefix `qs : List Bool` (`true` = `∃`, `false` = `∀`) into a
fixpoint-free `L_μ` formula over Boolean restriction actions. -/
def qbfPrefixToMu : List Bool → MuForm Unit Bool
  | [] => .atom ()
  | true :: qs => .or (.dia false (qbfPrefixToMu qs)) (.dia true (qbfPrefixToMu qs))
  | false :: qs => .and (.box false (qbfPrefixToMu qs)) (.box true (qbfPrefixToMu qs))

/-- Every compiled prenex `QBF` formula `qbfPrefixToMu qs` lies in `HML` (`altDepth = 0`). -/
theorem qbfPrefixToMu_isHML (qs : List Bool) : IsHML (qbfPrefixToMu qs) := by
  induction qs with
  | nil => trivial
  | cons q qs ih => cases q <;> exact ⟨ih, ih⟩

/-- **Bridge 3A (`PNP.SelfReduciblePSPACE.evalQBF` ↔ `L_μ`):**
exact semantic equivalence between prenex `QBF` evaluation and `L_μ` satisfaction on
`qbfRestrictionLTS`. -/
theorem qbf_eval_iff_muDenote (ρ : Nat → Set QBFState) :
    ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.SelfReduciblePSPACE.evalQBF qs f = true ↔
        (⟨qs.length, f⟩ : QBFState) ∈ muDenote qbfRestrictionLTS ρ (qbfPrefixToMu qs)
  | [], f => by simp [PNP.SelfReduciblePSPACE.evalQBF, qbfPrefixToMu, qbfRestrictionLTS]
  | true :: qs, f => by
      simp only [PNP.SelfReduciblePSPACE.evalQBF, Bool.or_eq_true, qbfPrefixToMu, muDenote_or,
        Set.mem_union]
      rw [qbf_eval_iff_muDenote ρ qs (f.restrict false),
          qbf_eval_iff_muDenote ρ qs (f.restrict true)]
      change _ ∨ _ ↔
        (∃ t ∈ ({⟨qs.length, f.restrict false⟩} : Set QBFState),
          t ∈ muDenote qbfRestrictionLTS ρ (qbfPrefixToMu qs)) ∨
        (∃ t ∈ ({⟨qs.length, f.restrict true⟩} : Set QBFState),
          t ∈ muDenote qbfRestrictionLTS ρ (qbfPrefixToMu qs))
      simp
  | false :: qs, f => by
      simp only [PNP.SelfReduciblePSPACE.evalQBF, Bool.and_eq_true, qbfPrefixToMu, muDenote_and,
        Set.mem_inter_iff]
      rw [qbf_eval_iff_muDenote ρ qs (f.restrict false),
          qbf_eval_iff_muDenote ρ qs (f.restrict true)]
      change _ ∧ _ ↔
        (∀ t ∈ ({⟨qs.length, f.restrict false⟩} : Set QBFState),
          t ∈ muDenote qbfRestrictionLTS ρ (qbfPrefixToMu qs)) ∧
        (∀ t ∈ ({⟨qs.length, f.restrict true⟩} : Set QBFState),
          t ∈ muDenote qbfRestrictionLTS ρ (qbfPrefixToMu qs))
      simp

/-- **Bridge 3B (`PNP.SelfReduciblePSPACE.qbfWord` ↔ `L_μ`):**
raw-word `TQBF` acceptance on canonical encodings equals `L_μ` model checking on
`qbfRestrictionLTS`. -/
theorem qbfWord_iff_muDenote (ρ : Nat → Set QBFState) (qs : List Bool)
    (f : PNP.FiniteSearch.Formula qs.length) :
    PNP.SelfReduciblePSPACE.qbfWord (PNP.SelfReduciblePSPACE.encodeQBF qs f) = true ↔
      (⟨qs.length, f⟩ : QBFState) ∈ muDenote qbfRestrictionLTS ρ (qbfPrefixToMu qs) := by
  rw [PNP.SelfReduciblePSPACE.qbfWord_encode_eq_evalQBF]
  exact qbf_eval_iff_muDenote ρ qs f

/-! ## Bridge 4: `PNP.ComputablePeanoProof` (Peano Provability as `L_μ` Reachability) -/

/-- The proof-search Kripke structure `peanoProofLTS` over `(d, φ) : Nat × Nat`: atom `()` holds
iff `checkProofPeanoNat d φ = true` (a primitive-recursive predicate), and the single action
advances the candidate proof Gödel code `(d, φ) ↦ (d + 1, φ)`. -/
def peanoProofLTS : MuLTS (Nat × Nat) Unit Unit where
  val _ := {p | PNP.ComputablePeanoProof.checkProofPeanoNat p.1 p.2 = true}
  step _ p := {(p.1 + 1, p.2)}

/-- Atomic valuation in `peanoProofLTS` coincides with `Foundation`'s `Bootstrapping.Proof Peano`
and is primitive recursive (`ComputablePeanoProof.primrecPred_proof_peano`). -/
theorem peanoProofLTS_atom_iff_proof (ρ : Nat → Set (Nat × Nat)) (d φ : Nat) :
    (d, φ) ∈ muDenote peanoProofLTS ρ (.atom ()) ↔
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano d φ := by
  change PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔ _
  exact PNP.ComputablePeanoProof.checkProofPeanoNat_iff d φ

/-- **Bridge 4 (`PNP.ComputablePeanoProof` ↔ `L_μ` Least Fixed Point):**
Peano arithmetic provability `∃ d, Proof Peano d φ` is identically least-fixed-point reachability
`reachMu () = μX. p ∨ ⟨•⟩X` from `(0, φ)` in `peanoProofLTS` (paired with `PrimrecPred` for the
atomic proof relation). -/
theorem peanoProofLTS_reach_iff_provable (ρ : Nat → Set (Nat × Nat)) (φ : Nat) :
    (0, φ) ∈ muDenote peanoProofLTS ρ (reachMu ()) ↔
      ∃ d : Nat, FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano d φ := by
  let L := muDenote peanoProofLTS ρ (reachMu ())
  have hunf : ∀ p, p ∈ L ↔
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano p.1 p.2 ∨ (p.1 + 1, p.2) ∈ L := by
    intro p
    change p ∈ muDenote peanoProofLTS ρ (.mu 0 (.or (.atom ()) (.dia () (.fvar 0)))) ↔ _
    rw [kozen83_mu_unfold]
    simp only [muDenote_or, muDenote_atom, muDenote_dia, muDenote_fvar, Set.mem_union,
      diaOp, peanoProofLTS, Set.mem_singleton_iff, exists_eq_left, updateEnv, ↓reduceIte]
    exact or_congr_left (PNP.ComputablePeanoProof.checkProofPeanoNat_iff p.1 p.2)
  constructor
  · intro h0
    let B : Set (Nat × Nat) :=
      {p | ∃ k, FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano (p.1 + k) p.2}
    have hpre : muDenote peanoProofLTS (updateEnv ρ 0 B)
        (.or (.atom ()) (.dia () (.fvar 0))) ⊆ B := by
      intro p hp
      simp only [muDenote_or, muDenote_atom, muDenote_dia, muDenote_fvar, Set.mem_union,
        diaOp, peanoProofLTS, Set.mem_singleton_iff, exists_eq_left, updateEnv, ↓reduceIte] at hp
      rcases hp with hchk | ⟨k, hk⟩
      · exact ⟨0, by simpa using (PNP.ComputablePeanoProof.checkProofPeanoNat_iff p.1 p.2).mp hchk⟩
      · exact ⟨k + 1, by rwa [show p.1 + (k + 1) = p.1 + 1 + k by omega]⟩
    obtain ⟨d, hd⟩ := kozen83_mu_park_induction peanoProofLTS ρ 0 _ B hpre h0
    exact ⟨d, by simpa using hd⟩
  · rintro ⟨d, hd⟩
    have hup : ∀ k : Nat, ∀ m : Nat,
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
          FFL.FirstOrder.Arithmetic.Peano (m + k) φ → (m, φ) ∈ L := by
      intro k
      induction k with
      | zero =>
          intro m hm
          exact (hunf (m, φ)).mpr (Or.inl (by simpa using hm))
      | succ k ih =>
          intro m hm
          refine (hunf (m, φ)).mpr (Or.inr (ih (m + 1) ?_))
          rwa [show m + 1 + k = m + (k + 1) by omega]
    exact hup d 0 (by simpa using hd)

/-! ## Bridge 5: Unified Kozen (1983) Atlas & `PNP.GrandBarrierSynthesis` Pairing -/

/-- **Capstone 1 (`kozen83_modal_mu_calculus_atlas`):**
bundles Kozen's (1983) core modal `μ`-calculus theorems, Emerson–Jutla parity-game equivalence
and determinacy, full bisimulation invariance, exact `CTL`/`PDL` embeddings, Kozen axiom
soundness, strict expressiveness separations (`HML ⊊ L_μ` and `CTL ⊊ L_μ`), alternation-depth-2
Büchi fairness (`infOftenMu`), and the finite Kleene decider into one verified statement. -/
theorem kozen83_modal_mu_calculus_atlas :
    -- (1) Exact De Morgan dual-negation complementation
    (∀ {S AP Act : Type} (M : MuLTS S AP Act) (φ : MuForm AP Act) (ρ : Nat → Set S),
      muDenote M (complEnv ρ) φ.dual = (muDenote M ρ φ)ᶜ) ∧
    -- (2) Finite-state Kleene decider soundness and completeness
    (∀ {n : Nat} {AP Act : Type} (M : FinMuLTS n AP Act) (φ : MuForm AP Act) (s : Fin n),
      decideMuSat M φ s = true ↔ s ∈ muDenote M.toMuLTS (fun _ => ∅) φ) ∧
    -- (3) Full bisimulation invariance across arbitrary (possibly infinite) LTSs
    (∀ {S₁ S₂ AP Act : Type} (M₁ : MuLTS S₁ AP Act) (M₂ : MuLTS S₂ AP Act)
      {s₁ : S₁} {s₂ : S₂}, Bisimilar M₁ M₂ s₁ s₂ →
      ∀ (φ : MuForm AP Act), φ.IsClosed →
      ∀ (ρ₁ : Nat → Set S₁) (ρ₂ : Nat → Set S₂),
        s₁ ∈ muDenote M₁ ρ₁ φ ↔ s₂ ∈ muDenote M₂ ρ₂ φ) ∧
    -- (4) General k-priority finite-state model-checking parity-game equivalence
    (∀ {S AP Act : Type} [Fintype S] (M : MuLTS S AP Act) (φ₀ : MuForm AP Act),
      φ₀.IsClosed → UniqueBinders φ₀ → ∀ s : S,
        s ∈ muDenote M (fun _ => ∅) φ₀ ↔ EvenWins (mcParityGame M φ₀) (.pos s .here)) ∧
    -- (5) Exact faithful embedding of CTL into L_μ on serial Kripke structures
    (∀ {S AP : Type} (M : MuLTS S AP Unit), IsSerial M →
      ∀ (ρ : Nat → Set S) (φ : CTLForm AP) (s : S),
        ctlSat M s φ ↔ s ∈ muDenote M ρ (ctlToMu φ)) ∧
    -- (6) Exact faithful embedding of PDL into L_μ on arbitrary LTSs
    (∀ {S AP Act : Type} (M : MuLTS S AP Act) (ρ : Nat → Set S) (φ : PDLForm AP Act) (s : S),
      pdlSat M s φ ↔ s ∈ muDenote M ρ (pdlToMu φ)) ∧
    -- (7) Soundness of Kozen's 1983 axiom system
    (∀ {AP Act : Type} {φ ψ : MuForm AP Act}, KozenEntails φ ψ →
      ∀ {S : Type} (M : MuLTS S AP Act) (ρ : Nat → Set S),
        muDenote M ρ φ ⊆ muDenote M ρ ψ) ∧
    -- (8) Strict expressiveness separations HML ⊊ L_μ and CTL ⊊ L_μ
    (¬ ∃ φ : MuForm Unit Unit, IsHML φ ∧
      ∀ (n : Nat) (M : MuLTS (Fin n) Unit Unit) (s : Fin n),
        s ∈ muDenote M (fun _ => ∅) φ ↔ s ∈ muDenote M (fun _ => ∅) (reachMu ())) ∧
    (¬ ∃ φ : CTLForm Unit,
      ∀ (n : Nat) (M : MuLTS (Fin n) Unit Unit), IsSerial M →
        ∀ s : Fin n, ctlSat M s φ ↔ s ∈ muDenote M (fun _ => ∅) (evenStepP ())) ∧
    -- (9) Alternation-depth-2 Büchi fairness characterization
    (∀ {S AP : Type} (M : MuLTS S AP Unit) (ρ : Nat → Set S) (p : AP) (s : S),
      s ∈ muDenote M ρ (infOftenMu p) ↔
        ∃ π : Nat → S, π 0 = s ∧ IsPath M π ∧ InfOften (fun i => π i ∈ M.val p)) :=
  ⟨fun M φ ρ => kozen83_dual_complement M φ ρ,
   fun M φ s => decideMuSat_iff M φ s,
   by
     intro S₁ S₂ AP Act M₁ M₂ s₁ s₂ hbis φ hc ρ₁ ρ₂
     exact kozen83_bisimulation_invariant M₁ M₂ hbis φ hc ρ₁ ρ₂,
   fun M φ₀ hc hu s => kozen83_mc_parity_game_iff M φ₀ hc hu s,
   fun M hser ρ φ s => kozen83_ctl_embedding_exact M hser ρ φ s,
   fun M ρ φ s => kozen83_pdl_embedding_exact M ρ φ s,
   by
     intro AP Act φ ψ h S M ρ
     exact kozen83_axioms_sound h M ρ,
   kozen83_hml_strict_subset_mu,
   kozen83_ctl_strict_subset_mu,
   fun M ρ p s => kozen83_infOften_exact M ρ p s⟩

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):**
pairs the unconditional modal `μ`-calculus expressiveness separations (`HML ⊊ L_μ` and
`CTL ⊊ L_μ`) and the `QBF` / `ATM` / `DFA` / `Peano` structural bridges with the repository's
active-variable SAT equivalence and constructive non-uniform circuit lower bound from
`PNP.GrandBarrierSynthesis`. -/
theorem kozen83_grand_barrier_synthesis_bridge :
    -- (A) Unconditional HML ⊊ L_μ and CTL ⊊ L_μ separations
    (¬ ∃ φ : MuForm Unit Unit, IsHML φ ∧
      ∀ (n : Nat) (M : MuLTS (Fin n) Unit Unit) (s : Fin n),
        s ∈ muDenote M (fun _ => ∅) φ ↔ s ∈ muDenote M (fun _ => ∅) (reachMu ())) ∧
    (¬ ∃ φ : CTLForm Unit,
      ∀ (n : Nat) (M : MuLTS (Fin n) Unit Unit), IsSerial M →
        ∀ s : Fin n, ctlSat M s φ ↔ s ∈ muDenote M (fun _ => ∅) (evenStepP ())) ∧
    -- (B) Live CKS ATM + SelfReduciblePSPACE QBF + ComputablePeanoProof bridges
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.SelfReduciblePSPACE.qbfWord (PNP.SelfReduciblePSPACE.encodeQBF qs f) = true ↔
        (⟨qs.length, f⟩ : QBFState) ∈ muDenote qbfRestrictionLTS (fun _ => ∅) (qbfPrefixToMu qs)) ∧
    PrimrecPred (fun p : Nat × Nat =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano p.1 p.2) ∧
    -- (C) Active-variable SAT equivalence and Shannon non-uniform lower bound from GrandBarrierSynthesis
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨kozen83_hml_strict_subset_mu,
   kozen83_ctl_strict_subset_mu,
   fun qs f => qbfWord_iff_muDenote (fun _ => ∅) qs f,
   PNP.ComputablePeanoProof.primrecPred_proof_peano,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩

end PNP.ModalMuCalculusKozen83Atlas
