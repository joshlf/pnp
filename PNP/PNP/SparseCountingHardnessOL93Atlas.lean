/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.

Mitsunori Ogiwara & Antoni Lozano (1993),
"On sparse hard sets for counting classes",
Theoretical Computer Science 112(2):255–275 (doi:10.1016/0304-3975(93)90020-t).

Unified public atlas bridging the Ogiwara–Lozano (1993) counting-class sparse-hardness collapse
theorems into five live public `PNP` modules: `FiniteAutomata`, `ComputablePeanoProof`,
`CKSAPTimeEqPSPACETheorem`, `SelfReduciblePSPACE`, and `GrandBarrierSynthesis`.
-/
import PNP.OL93CountingSparseHardnessAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Ogiwara–Lozano (1993): Sparse Hard Sets for Counting Classes Atlas

This module integrates the formalized counting-class sparse-hardness collapse theorems of
Mitsunori Ogiwara and Antoni Lozano, *"On sparse hard sets for counting classes"*
(*Theoretical Computer Science* **112**(2):255–275, 1993, `doi:10.1016/0304-3975(93)90020-t`),
into the public `PNP` complexity-theory atlas via five structural bridges:

1. **Finite Automata (`PNP.FiniteAutomata`):** Every finite-list DFA language
   `FiniteAutomata.decideWord ws` is regular and lies in
   `InP ⊆ InNP ∩ InCeqP ∩ InPP ∩ InPSPACE ∩ (∀ k ≥ 2, InModP k)`.
2. **Computable Peano Proof Checking (`PNP.ComputablePeanoProof`):** Every polynomial-time bounded
   proof-verification language `boundedProofLang V m` lies concretely in `InNP ⊆ InPP ∩ InPSPACE`
   (and hence collapses into `InP` under `k`-tt sparse hardness of `NP`, `PP`, or `PSPACE`), paired
   with primitive-recursive Peano proof checking (`checkProofPeanoNat_iff`,
   `primrecPred_proof_peano`, `checkProofBlueprint_eval_nat`).
3. **Alternating Time/Space & Deterministic DFS Space (`PNP.CKSAPTimeEqPSPACETheorem`):**
   Embeds `InSigmaP2` directly into `CKSAPTimeEqPSPACETheorem.QPred` and deterministic DFS
   evaluation `sigmaATM`/`sigma_in_dspace` with polynomial stack depth `2 * (m(|x|) + 1)`, pairing
   `PSPACE ≤_{k-tt}^p SPARSE ⇒ PSPACE = P ∧ NP = P` and `Mod_m P ≤_{k-tt}^p SPARSE ⇒ Mod_m P ⊆ Σ_2^P`
   with `CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations`.
4. **Downward Self-Reducibility & `TQBF` (`PNP.SelfReduciblePSPACE`):**
   Pairs the Ogiwara–Lozano downward self-reducible `PSPACE`, `PP`, `C=P`, and `Mod_m P` sparse
   collapse theorems with unbounded-alternation `TQBF` self-reducibility
   (`passesQBFLocalTests_iff_correct`, `encodeQBF_restrict_length_lt`, `decodeQBF_encodeQBF`,
   `no_uniform_qbf_collapsing_solver`).
5. **Grand Barrier & Constructive Separation Synthesis (`PNP.GrandBarrierSynthesis`):**
   Unites the Ogiwara–Lozano flagship collapses (`NP`, `PP`, `C=P`, `PSPACE` for all `k`-tt arities;
   unconditional `Mod_m P ≤_c^p` and `≤_m^p` collapses for all `m ≥ 2`; unconditional
   `Mod_m P ≤_{k-tt}^p SPARSE ⇒ Mod_m P ⊆ Σ_2^P`; and joint `(Mod_m P ∧ NP) ≤_{k-tt}^p SPARSE ⇒
   Mod_m P = P`), the three `decide`-verified sharpness witnesses, choice-free active-variable SAT
   equivalence and Shannon non-uniform circuit lower bounds, and the four-barrier escape-route
   synthesis.

## Scope Note

All collapse implications and upper bounds are proved unconditionally in the clocked polynomial-time
word model (`InP` proven equivalent to `InBM_P` in `OL93CountingClassesAndSelfReducibleCore`);
unrelativized separations such as `P ≠ NP`, `P ≠ PP`, `P ≠ Mod_k P`, and `P ≠ PSPACE` remain open.
-/

set_option autoImplicit false

namespace PNP.SparseCountingHardnessOL93Atlas

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open PNP.HeytingRefutationLattice (Word pairWord pairWord_length)
open PNP.HeytingFPBinaryBridge (core_id core_const core_eq)
open PNP.CKSAlternatingTMCore PNP.CKSAlternatingTimeVsSpaceCore
open PNP.OL93CountingClassesAndSelfReducibleCore
open PNP.OL93MonotoneErrorPruningAndCollapseCore
open PNP.OL93OneWordDecreasingAndSigma2CollapseCore
open PNP.OL93CountingSparseHardnessAndSharpnessTheorem

/-! ## Bridge 1: Finite Automata Inside `P ⊆ NP ∩ C=P ∩ PP ∩ PSPACE ∩ Mod_k P` (`PNP.FiniteAutomata`) -/

/-- Every finite-list DFA language `FiniteAutomata.decideWord ws` lies in `InP`. -/
theorem finite_list_language_in_inP (ws : List Word) :
    InP (PNP.FiniteAutomata.decideWord ws) := by
  induction ws with
  | nil =>
      refine (core_const [false]).of_eq fun x => ?_
      have hf : PNP.FiniteAutomata.decideWord ([] : List Word) x = false := by
        cases h : PNP.FiniteAutomata.decideWord ([] : List Word) x with
        | false => rfl
        | true =>
            have hm := (PNP.FiniteAutomata.decideWord_iff ([] : List Word) x).mp h
            cases hm
      rw [hf]
  | cons w rest ih =>
      refine (core_orBool (core_eq core_id (core_const w)) ih).of_eq fun x => ?_
      congr 1
      cases h : PNP.FiniteAutomata.decideWord (w :: rest) x with
      | true =>
          have hm := (PNP.FiniteAutomata.decideWord_iff (w :: rest) x).mp h
          rcases List.mem_cons.mp hm with rfl | hrest
          · simp
          · have hr := (PNP.FiniteAutomata.decideWord_iff rest x).mpr hrest
            simp [hr]
      | false =>
          have hnot : x ∉ w :: rest := fun hm => by
            have ht := (PNP.FiniteAutomata.decideWord_iff (w :: rest) x).mpr hm
            rw [h] at ht; cases ht
          have hne : (x == w) = false := by
            cases heq : (x == w) with
            | false => rfl
            | true =>
                exfalso
                exact hnot (List.mem_cons.mpr (Or.inl (eq_of_beq heq)))
          have hr : PNP.FiniteAutomata.decideWord rest x = false := by
            cases hrest : PNP.FiniteAutomata.decideWord rest x with
            | false => rfl
            | true =>
                exfalso
                exact hnot (List.mem_cons.mpr
                  (Or.inr ((PNP.FiniteAutomata.decideWord_iff rest x).mp hrest)))
          simp [hne, hr]

/-- **Bridge 1 — Finite Automata Inside `P ⊆ NP ∩ C=P ∩ PP ∩ PSPACE ∩ Mod_k P` (`PNP.FiniteAutomata`):**
Every finite word list `ws` yields a regular DFA language in `InP`, hence in `InNP`, `InCeqP`,
`InPP`, `InPSPACE`, and `InModP modK` for every modulus `modK ≥ 2`. -/
theorem ol93_finite_automata_bridge (ws : List Word) :
    Language.IsRegular ({w | w ∈ ws} : Language Bool) ∧
    InP (PNP.FiniteAutomata.decideWord ws) ∧
    InNP (PNP.FiniteAutomata.decideWord ws) ∧
    InCeqP (PNP.FiniteAutomata.decideWord ws) ∧
    InPP (PNP.FiniteAutomata.decideWord ws) ∧
    InPSPACE (PNP.FiniteAutomata.decideWord ws) ∧
    (∀ modK : Nat, 2 ≤ modK → InModP modK (PNP.FiniteAutomata.decideWord ws)) ∧
    (∀ w : Word, PNP.FiniteAutomata.decideWord ws w = true ↔ w ∈ ws) := by
  have hP := finite_list_language_in_inP ws
  have hNP := inP_subset_np hP
  exact ⟨PNP.FiniteAutomata.list_language_regular ws,
    hP,
    hNP,
    inP_subset_ceqP hP,
    inP_subset_pp hP,
    inNP_subset_pspace hNP,
    fun _ hk => inP_subset_modP hk hP,
    PNP.FiniteAutomata.decideWord_iff ws⟩

/-! ## Bridge 2: Bounded Peano Proof Verification & Sparse Collapse (`PNP.ComputablePeanoProof`) -/

/-- Computable bounded polynomial-length proof-existence language for a verifier `V : Lang` and
proof length bound `m : PolyExpr`, searching over `Fin (2 ^ m(|x|))`. -/
def boundedProofLang (V : Lang) (m : PolyExpr) : Lang :=
  fun x =>
    decide (∃ i : Fin (2 ^ m.eval x.length), V (pairWord x (wordOfFin (m.eval x.length) i)) = true)

/-- Every polynomial-time bounded proof-verification language lies in `NP ⊆ PP ∩ PSPACE`, and
collapses into `InP` whenever `NP`, `PP`, or `PSPACE` has a `k`-tt hard sparse oracle. -/
theorem boundedProofLang_in_counting_and_sparse_collapse {V : Lang} (hV : InP V) (m : PolyExpr) :
    InNP (boundedProofLang V m) ∧
    InPP (boundedProofLang V m) ∧
    InPSPACE (boundedProofLang V m) ∧
    (∀ (k : Nat) (S : Lang), IsSparse S →
      (∀ L : Lang, InPP L → ReducesBTT k L S) → InP (boundedProofLang V m)) ∧
    (∀ (k : Nat) (S : Lang), IsSparse S →
      (∀ L : Lang, InPSPACE L → ReducesBTT k L S) → InP (boundedProofLang V m)) := by
  have hNP : InNP (boundedProofLang V m) :=
    ⟨m, V, hV, fun x => by simp [boundedProofLang]⟩
  have hPP : InPP (boundedProofLang V m) := inNP_subset_pp hNP
  have hPS : InPSPACE (boundedProofLang V m) := inNP_subset_pspace hNP
  exact ⟨hNP, hPP, hPS,
    fun k _ hS hHard => ol93_pp_btt_sparse_implies_eq_P k hS hHard _ hPP,
    fun k _ hS hHard => (ol93_pspace_btt_sparse_implies_eq_P k hS hHard).1 _ hPS⟩

/-- **Bridge 2 — Bounded Proof Verification & Computable Peano Proof Checking:**
Pairs concrete polynomial-length proof verification inside `NP ⊆ PP ∩ PSPACE` and its collapse into
`P` under sparse `k`-tt hardness with primitive-recursive Peano proof checking
(`checkProofPeanoNat_iff`, `primrecPred_proof_peano`, and `checkProofBlueprint_eval_nat`). -/
theorem ol93_computable_peano_proof_bridge :
    (∀ (V : Lang) (m : PolyExpr), InP V →
      InNP (boundedProofLang V m) ∧
      InPP (boundedProofLang V m) ∧
      InPSPACE (boundedProofLang V m) ∧
      (∀ (k : Nat) (S : Lang), IsSparse S →
        (∀ L : Lang, InPP L → ReducesBTT k L S) → InP (boundedProofLang V m)) ∧
      (∀ (k : Nat) (S : Lang), IsSparse S →
        (∀ L : Lang, InPSPACE L → ReducesBTT k L S) → InP (boundedProofLang V m))) ∧
    (∀ d φ : Nat,
      PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔ Proof Peano d φ) ∧
    PrimrecPred (fun p : Nat × Nat => Proof Peano p.1 p.2) ∧
    (∀ d φ : Nat,
      PNP.ComputablePeanoProof.checkProofBlueprint.resultDef.val.Evalb ![1, (⟪d, φ⟫ : Nat)] ↔
        Proof Peano d φ) :=
  ⟨fun _ m hV => boundedProofLang_in_counting_and_sparse_collapse hV m,
   PNP.ComputablePeanoProof.checkProofPeanoNat_iff,
   PNP.ComputablePeanoProof.primrecPred_proof_peano,
   PNP.ComputablePeanoProof.checkProofBlueprint_eval_nat⟩

/-! ## Bridge 3: `Σ_2^P` CKS Alternating DFS Space & `PSPACE` Collapse (`PNP.CKSAPTimeEqPSPACETheorem`) -/

/-- Direct embedding of `InSigmaP2` into `CKSAPTimeEqPSPACETheorem.QPred` and deterministic DFS
evaluation `sigmaATM` (`sigma_in_dspace`) with polynomial stack depth `2 * (m(|x|) + 1)`. -/
theorem inSigmaP2_to_cks_dspace {L : Lang} (hL : InSigmaP2 L) :
    ∃ (m : PolyExpr) (V : Word → List (List Bool) → Bool),
      ∀ x : Word,
        (dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m.eval x.length) (V x))
            ⟨2, true, [], []⟩ (2 * (m.eval x.length + 1)) [] = true ↔ L x = true) ∧
        ∀ t' q,
          Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m.eval x.length) (V x))
            ⟨2, true, [], []⟩ (2 * (m.eval x.length + 1)) [] t' q →
          q.length ≤ 2 * (m.eval x.length + 1) ∧ ∀ i ∈ q, i < 2 := by
  rcases hL with ⟨m₁, F, ⟨m₂, A, _, hFnot⟩, hLspec⟩
  let m₂Hat : PolyExpr := m₂.comp (PolyExpr.pairLen m₁)
  let m : PolyExpr := .add m₁ m₂Hat
  let V : Word → List (List Bool) → Bool := fun x ys =>
    match ys with
    | [w₁, w₂] =>
        let y₁ := w₁.take (m₁.eval x.length)
        let y₂ := w₂.take (m₂.eval (pairWord x y₁).length)
        !A (pairWord (pairWord x y₁) y₂)
    | _ => false
  refine ⟨m, V, fun x => ?_⟩
  have hFspec : ∀ z : Word, F z = true ↔
      ∀ i : Fin (2 ^ m₂.eval z.length),
        (!A (pairWord z (wordOfFin (m₂.eval z.length) i))) = true := by
    intro z
    have hnot := hFnot z
    constructor
    · intro hFz i
      by_contra hAi
      have hAt : A (pairWord z (wordOfFin (m₂.eval z.length) i)) = true := by
        cases h : A (pairWord z (wordOfFin (m₂.eval z.length) i)) with
        | true => rfl
        | false => exfalso; exact hAi (by simp [h])
      have hneg := hnot.mpr ⟨i, hAt⟩
      simp [hFz] at hneg
    · intro hall
      cases hFz : F z with
      | true => rfl
      | false =>
          have hneg : (!F z) = true := by simp [hFz]
          rcases hnot.mp hneg with ⟨i, hAi⟩
          have hfi := hall i
          rw [hAi] at hfi; cases hfi
  have hcks := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace (m.eval x.length) (V x) 2 true
  have hm1_le : m₁.eval x.length ≤ m.eval x.length := by
    simp only [m, PolyExpr.eval]; omega
  have hiff : PNP.CKSAPTimeEqPSPACETheorem.QPred (m.eval x.length) (V x) 2 true [] ↔ L x = true := by
    rw [hLspec x]
    simp only [PNP.CKSAPTimeEqPSPACETheorem.QPred, List.nil_append, List.cons_append]
    constructor
    · rintro ⟨w₁, hw₁len, hall⟩
      let y₁ := w₁.take (m₁.eval x.length)
      have hy₁len : y₁.length = m₁.eval x.length := by
        simp only [y₁, List.length_take, hw₁len, Nat.min_eq_left hm1_le]
      let i₁ : Fin (2 ^ m₁.eval x.length) := finOfWord (m₁.eval x.length) y₁ hy₁len
      have hi₁ : wordOfFin (m₁.eval x.length) i₁ = y₁ := wordOfFin_finOfWord _ _ _
      refine ⟨i₁, (hFspec (pairWord x (wordOfFin (m₁.eval x.length) i₁))).mpr fun i₂ => ?_⟩
      have hm2_le : m₂.eval (pairWord x y₁).length ≤ m.eval x.length := by
        have hlen : (pairWord x y₁).length = (PolyExpr.pairLen m₁).eval x.length := by
          simp only [PolyExpr.eval_pairLen, pairWord_length, hy₁len]
        rw [hlen]
        simp only [m, m₂Hat, PolyExpr.eval, PolyExpr.eval_comp]; omega
      let y₂ := wordOfFin (m₂.eval (pairWord x (wordOfFin (m₁.eval x.length) i₁)).length) i₂
      have hy₂len : y₂.length = m₂.eval (pairWord x y₁).length := by
        rw [wordOfFin_length, hi₁]
      let w₂ := y₂ ++ List.replicate (m.eval x.length - m₂.eval (pairWord x y₁).length) false
      have hw₂len : w₂.length = m.eval x.length := by
        simp only [w₂, List.length_append, List.length_replicate, hy₂len]; omega
      have hV := hall w₂ hw₂len
      simpa only [V, y₁, w₂, List.take_left' hy₂len, hi₁] using hV
    · rintro ⟨i₁, hFy₁⟩
      let y₁ := wordOfFin (m₁.eval x.length) i₁
      have hy₁len : y₁.length = m₁.eval x.length := wordOfFin_length _ _
      have hall := (hFspec (pairWord x y₁)).mp hFy₁
      let w₁ := y₁ ++ List.replicate (m.eval x.length - m₁.eval x.length) false
      have hw₁len : w₁.length = m.eval x.length := by
        simp only [w₁, List.length_append, List.length_replicate, hy₁len]; omega
      refine ⟨w₁, hw₁len, fun w₂ hw₂len => ?_⟩
      have htake1 : w₁.take (m₁.eval x.length) = y₁ := List.take_left' hy₁len
      have hm2_le : m₂.eval (pairWord x y₁).length ≤ m.eval x.length := by
        have hlen : (pairWord x y₁).length = (PolyExpr.pairLen m₁).eval x.length := by
          simp only [PolyExpr.eval_pairLen, pairWord_length, hy₁len]
        rw [hlen]
        simp only [m, m₂Hat, PolyExpr.eval, PolyExpr.eval_comp]; omega
      have htake2_len : (w₂.take (m₂.eval (pairWord x y₁).length)).length =
          m₂.eval (pairWord x y₁).length := by
        rw [List.length_take, hw₂len, Nat.min_eq_left hm2_le]
      let i₂ := finOfWord (m₂.eval (pairWord x y₁).length)
        (w₂.take (m₂.eval (pairWord x y₁).length)) htake2_len
      have hi₂ : wordOfFin (m₂.eval (pairWord x y₁).length) i₂ =
          w₂.take (m₂.eval (pairWord x y₁).length) := wordOfFin_finOfWord _ _ _
      simp only [V, htake1]
      rw [← hi₂]
      exact hall i₂
  exact ⟨hcks.1.trans hiff, hcks.2⟩

/-- **Bridge 3 — `PSPACE` / `Mod_k P` Sparse Hardness, `Σ_2^P` CKS DFS Space, and `APTIME`–`PSPACE`:**
Unites `PSPACE ≤_{k-tt}^p SPARSE ⇒ PSPACE = P ∧ NP = P` and `Mod_m P ≤_{k-tt}^p SPARSE ⇒ Mod_m P ⊆
Σ_2^P` with deterministic DFS-space evaluations of `InSigmaP2` and
`CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations`. -/
theorem ol93_cks_aptime_pspace_bridge :
    (∀ (k : Nat) (S : Lang), IsSparse S →
      (∀ L : Lang, InPSPACE L → ReducesBTT k L S) →
      (∀ L : Lang, InPSPACE L → InP L) ∧ (∀ L : Lang, InNP L → InP L)) ∧
    (∀ (modK : Nat) (_ : 2 ≤ modK) (k : Nat) (S : Lang), IsSparse S →
      (∀ L : Lang, InModP modK L → ReducesBTT k L S) →
      ∀ L : Lang, InModP modK L → InSigmaP2 L) ∧
    (∀ L : Lang, InSigmaP2 L →
      ∃ (m : PolyExpr) (V : Word → List (List Bool) → Bool), ∀ x : Word,
        (dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m.eval x.length) (V x))
            ⟨2, true, [], []⟩ (2 * (m.eval x.length + 1)) [] = true ↔ L x = true) ∧
        ∀ t' q, Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m.eval x.length) (V x))
            ⟨2, true, [], []⟩ (2 * (m.eval x.length + 1)) [] t' q →
          q.length ≤ 2 * (m.eval x.length + 1) ∧ ∀ i ∈ q, i < 2) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) :=
  ⟨fun k _ hS hHard => ol93_pspace_btt_sparse_implies_eq_P k hS hHard,
   fun _ hmodK k _ hS hHard => ol93_modk_btt_sparse_in_sigma2 hmodK k hS hHard,
   fun _ h => inSigmaP2_to_cks_dspace h,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2⟩

/-! ## Bridge 4: Downward Self-Reducibility & `TQBF` (`PNP.SelfReduciblePSPACE`) -/

/-- **Bridge 4 — Downward Self-Reducibility & `TQBF` (`PNP.SelfReduciblePSPACE`):**
Pairs Ogiwara–Lozano's downward self-reducible `PSPACE`, `PP`, `C=P`, and `Mod_m P` sparse-hardness
collapses with unbounded-alternation `TQBF` local self-reduction verification
(`passesQBFLocalTests_iff_correct`, `encodeQBF_restrict_length_lt`, `decodeQBF_encodeQBF`,
and `no_uniform_qbf_collapsing_solver`). -/
theorem ol93_self_reducible_pspace_bridge :
    (∀ (k : Nat) (S : Lang), IsSparse S →
      ((∀ L : Lang, InPP L → ReducesBTT k L S) → ∀ L : Lang, InPP L → InP L) ∧
      ((∀ L : Lang, InCeqP L → ReducesBTT k L S) → ∀ L : Lang, InCeqP L → InP L) ∧
      ((∀ L : Lang, InPSPACE L → ReducesBTT k L S) →
        (∀ L : Lang, InPSPACE L → InP L) ∧ (∀ L : Lang, InNP L → InP L))) ∧
    (∀ (modK : Nat) (_ : 2 ≤ modK) (S : Lang), IsSparse S →
      (∀ L : Lang, InModP modK L → ReducesCTT L S) → ∀ L : Lang, InModP modK L → InP L) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∀ (q : Bool) (qs : List Bool) (f : PNP.FiniteSearch.Formula (q :: qs).length) (b : Bool),
      (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict b)).length <
        (PNP.SelfReduciblePSPACE.encodeQBF (q :: qs) f).length) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.SelfReduciblePSPACE.decodeQBF (PNP.SelfReduciblePSPACE.encodeQBF qs f) = some ⟨qs, f⟩) ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨fun k _ hS => ⟨ol93_pp_btt_sparse_implies_eq_P k hS,
     ol93_ceqp_btt_sparse_implies_eq_P k hS,
     ol93_pspace_btt_sparse_implies_eq_P k hS⟩,
   fun _ hmodK _ hS => ol93_modk_ctt_sparse_implies_eq_P hmodK hS,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt,
   PNP.SelfReduciblePSPACE.decodeQBF_encodeQBF,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Bridge 5: Grand Barrier & Constructive Separation Atlas Synthesis (`PNP.GrandBarrierSynthesis`) -/

/-- **Bridge 5 — Ogiwara–Lozano (1993) Grand Barrier & Constructive Separation Atlas Synthesis:**
Unites:
1. Ogiwara–Lozano (1993) flagship sparse-hardness collapses (`NP`, `PP`, `C=P`, and `PSPACE` for
   all `k`-tt arities; unconditional `Mod_m P ≤_c^p` and `≤_m^p` collapses for all `m ≥ 2`;
   unconditional `Mod_m P ≤_{k-tt}^p SPARSE ⇒ Mod_m P ⊆ Σ_2^P`; and joint `(Mod_m P ∧ NP)
   ≤_{k-tt}^p SPARSE ⇒ Mod_m P = P`);
2. Three concrete `decide`-verified sharpness witnesses (composite modulus `k = 6` scaling, raw
   `Mod_2` prefix-count non-monotonicity, and `r = 6`, `D = 2` monotone error-jump location);
3. Choice-free active-variable SAT equivalence and Shannon non-uniform circuit lower bound
   (`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`);
4. The four-barrier and escape-route synthesis
   (`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem ol93_grand_barrier_atlas_synthesis [Entailment.Consistent Peano] :
    -- (1) Ogiwara–Lozano (1993) flagship counting-class sparse-hardness collapses:
    ((∀ (k : Nat) (S : Lang), IsSparse S →
        ((∀ L : Lang, InNP L → ReducesBTT k L S) → ∀ L : Lang, InNP L → InP L) ∧
        ((∀ L : Lang, InPP L → ReducesBTT k L S) → ∀ L : Lang, InPP L → InP L) ∧
        ((∀ L : Lang, InCeqP L → ReducesBTT k L S) → ∀ L : Lang, InCeqP L → InP L) ∧
        ((∀ L : Lang, InPSPACE L → ReducesBTT k L S) →
          (∀ L : Lang, InPSPACE L → InP L) ∧ (∀ L : Lang, InNP L → InP L)) ∧
        (∀ modK : Nat, 2 ≤ modK →
          (∀ L : Lang, InModP modK L → ReducesCTT L S) → ∀ L : Lang, InModP modK L → InP L) ∧
        (∀ modK : Nat, 2 ≤ modK →
          (∀ L : Lang, InModP modK L → ReducesBTT k L S) → ∀ L : Lang, InModP modK L → InSigmaP2 L)) ∧
      (∀ (modK : Nat) (_ : 2 ≤ modK) (k : Nat) (S : Lang), IsSparse S →
        (∀ L : Lang, InModP modK L → ReducesBTT k L S) →
        (∀ L : Lang, InNP L → ReducesBTT k L S) →
        ∀ L : Lang, InModP modK L → InP L)) ∧
    -- (2) Concrete `decide`-verified sharpness witnesses:
    (((∀ w : Fin 24, (3 * w.val % 6 ≠ 0) ↔ (w.val % 2 ≠ 0)) ∧
        (∀ w : Fin 24, (2 * w.val % 6 ≠ 0) ↔ (w.val % 3 ≠ 0)) ∧
        (2 % 2 = 0 ∧ 2 % 6 ≠ 0)) ∧
      (nonMonotoneMod2Count [false] =
          nonMonotoneMod2Count [false, false] + nonMonotoneMod2Count [false, true] ∧
        nonMonotoneMod2Count [true] =
          nonMonotoneMod2Count [true, false] + nonMonotoneMod2Count [true, true] ∧
        nonMonotoneMod2Count [] = nonMonotoneMod2Count [false] + nonMonotoneMod2Count [true] ∧
        nonMonotoneMod2Count [false] % 2 = 1 ∧
        nonMonotoneMod2Count [true] % 2 = 1 ∧
        nonMonotoneMod2Count [] % 2 = 0) ∧
      ((∀ j : Fin 6, errorJumpPrefixCount j.val ≤ errorJumpPrefixCount (j.val + 1)) ∧
        errorJumpPrefixCount 0 = 0 ∧
        errorJumpPrefixCount 1 = 0 ∧
        errorJumpPrefixCount 2 = 1 ∧
        errorJumpPrefixCount 4 = 1 ∧
        errorJumpPrefixCount 5 = 2 ∧
        errorJumpPrefixCount 6 = 2)) ∧
    -- (3) Choice-free active-variable SAT equivalence & Shannon non-uniform lower bound:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (4) Four-barrier & escape-route synthesis:
    (((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
        (∀ q : Word,
          PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
        (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
        (∃ p₁ p₂ : PNP.BinaryMachine.Program,
          (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
            PNP.BinaryMachine.evaluate p₁ (x ++ w) T =
              PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
          (∀ (x : Word) (m T : Nat),
            PNP.SATCertificate.compileTableauWord p₁ x m T ≠
              PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
      ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
          PNP.NaturalProofsBarrier.PRFSecure F invDenom →
          ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
            ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
              PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
              PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
        (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize
            (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
          (∀ n : Nat, S n + 1 ≤ 2 ^ n →
            PNP.NaturalProofsBarrier.uniformHits
              (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) ∧
      ((∀ (p : PNP.BinaryMachine.Program) (x : Word) (m T : Nat),
          20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
            (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
          200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
        (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
          ¬(D ^ 2 * c * (c + ε) < 2) ∧ ¬(D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
        PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
      ((∀ {B S D_bound T_fast : Nat → Nat},
          PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
            False) ∧
        (∀ {M : Nat} (f : PNP.FiniteSearch.Formula M) (n : Nat),
          PNP.WhiteBoxTableauDiagonal.evalOverVarsCount
            (PNP.WhiteBoxTableauDiagonal.activeVarsList f) < 2 ^ n ↔
            (PNP.WhiteBoxTableauDiagonal.usedVars f).card < n) ∧
        (∀ n S : Nat, S + 1 ≤ 2 ^ n →
          PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
            (PNP.ConstructiveKarpLipton.firstHardTable n S)) ∧
        (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
          PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]))) :=
  ⟨⟨fun k _ hS => ol93_counting_sparse_hardness_flagship k hS,
    fun _ hmodK k _ hS => ol93_modk_and_np_btt_sparse_implies_eq_P hmodK k hS⟩,
   ⟨ol93_witness_composite_scaling_mod6,
    ol93_witness_mod2_prefix_nonmonotone,
    ol93_witness_error_jump_location⟩,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.SparseCountingHardnessOL93Atlas
