/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license.
See LICENSE for details.

Seinosuke Toda & Mitsunori Ogiwara (1992),
"Counting Classes Are at Least as Hard as the Polynomial-Time Hierarchy",
SIAM Journal on Computing 21(2):316–328 (doi:10.1137/0221023);
conference version in 6th IEEE Structure in Complexity Theory Conference (SCT '91),
pp. 2–12 (doi:10.1109/sct.1991.160238).

Unified public atlas bridging the Toda–Ogiwara (1992) counting-class hardness theorems into
five live public `PNP` modules: `FiniteAutomata`, `ComputablePeanoProof`,
`CKSAPTimeEqPSPACETheorem`, `SelfReduciblePSPACE`, and `GrandBarrierSynthesis`.
-/
import PNP.TO92MainCountingHierarchyAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Toda–Ogiwara (1992): Counting-Class Hardness Atlas

This module integrates the formalized counting-class hardness theorems of Seinosuke Toda and
Mitsunori Ogiwara, *"Counting Classes Are at Least as Hard as the Polynomial-Time Hierarchy"*
(*SIAM Journal on Computing* **21**(2):316–328, 1992, `doi:10.1137/0221023`; 6th IEEE SCT '91,
pp. 2–12, `doi:10.1109/sct.1991.160238`), into the public `PNP` complexity-theory atlas via five
structural bridges:

1. **Finite Automata (`PNP.FiniteAutomata`):** Every finite-list DFA language
   `FiniteAutomata.decideWord ws` is regular and lies in `InP ⊆ InCeqP ∩ InPP ∩ (∀ p ≥ 2, InModP p)`
   as well as their `BP` closures.
2. **Computable Peano Proof Checking (`PNP.ComputablePeanoProof`):** Every polynomial-time bounded
   proof-verification language lies concretely in `InNP ⊆ InR InCeqP ⊆ InBP InCeqP ⊆ InBP InPP`
   and `InBP (InModP p)` for every prime `p`, paired with primitive-recursive Peano proof checking
   (`checkProofPeanoNat_iff`, `primrecPred_proof_peano`, `checkProofBlueprint_eval_nat`).
3. **Alternating Time/Space & Deterministic DFS Space (`PNP.CKSAPTimeEqPSPACETheorem`):**
   Embeds `InSigmaP 2` and `InPiP 2` directly into `CKSAPTimeEqPSPACETheorem.QPred` and
   `sigmaATM`/`sigma_in_dspace`, pairing `PH ⊆ BP·C=P ⊆ BP·PP` with the Chandra–Kozen–Stockmeyer
   `APTIME`–`PSPACE` simulations.
4. **`PH` Counting Hardness vs. Unbounded-Alternation `TQBF` (`PNP.SelfReduciblePSPACE`):**
   Contrasts `PH ⊆ BP·Mod_p P ∩ BP·C=P ∩ BP·PP` and `Π_2^P ⊆ R·C=P` against unbounded-alternation
   `TQBF` self-reducibility (`passesQBFLocalTests_iff_correct`, `encodeQBF_restrict_length_lt`,
   `decodeQBF_encodeQBF`, `no_uniform_qbf_collapsing_solver`).
5. **Grand Barrier & Constructive Separation Synthesis (`PNP.GrandBarrierSynthesis`):**
   Unites the Toda–Ogiwara (1992) flagship theorems (`PH ⊆ BP·Mod_p P` for every prime `p`,
   `PH ⊆ BP·C=P ⊆ BP·PP`, `∃ · co-C=P ⊆ R · co-C=P`, `Π_2^P ⊆ R·C=P`), sharpness witnesses
   (composite modulus `p = 4` failure and unisolated cancellation), choice-free active-variable SAT
   equivalence and Shannon non-uniform circuit lower bounds, and the four-barrier escape-route
   synthesis.

## Scope Note

All inclusions are proved unconditionally in the clocked polynomial-time word model (`InP` proven
equivalent to `InBM_P` and `ClockedAlternationCore.InBM_P`); unrelativized separations such as
`P ≠ NP`, `PH ≠ PSPACE`, and `PH ≠ PP` remain open.
-/

set_option autoImplicit false

namespace PNP.CountingHardnessTodaOgiwara92Atlas

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open PNP.HeytingRefutationLattice (pairWord pairWord_length)
open PNP.HeytingFPBinaryBridge (core_id core_const core_eq)
open PNP.CKSAlternatingTMCore PNP.CKSAlternatingTimeVsSpaceCore
open PNP.TO92CountingOperatorsAndAmplificationCore
open PNP.TO92UnifiedIsolationAndPHCollapseCore
open PNP.TO92MainCountingHierarchyAndSharpnessTheorem

/-! ## Bridge 1: Finite Automata Inside `P ⊆ C=P ∩ PP ∩ Mod_p P` (`PNP.FiniteAutomata`) -/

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

/-- **Bridge 1 — Finite Automata Inside `P ⊆ C=P ∩ PP ∩ Mod_p P` (`PNP.FiniteAutomata`):**
Every finite word list `ws` yields a regular DFA language in `InP`, hence in `InCeqP`, `InCoCeqP`,
`InPP`, `InModP p` for every `p ≥ 2`, and their `BP` closures. -/
theorem to92_finite_automata_bridge (ws : List Word) :
    Language.IsRegular ({w | w ∈ ws} : Language Bool) ∧
    InP (PNP.FiniteAutomata.decideWord ws) ∧
    InCeqP (PNP.FiniteAutomata.decideWord ws) ∧
    InCoCeqP (PNP.FiniteAutomata.decideWord ws) ∧
    InPP (PNP.FiniteAutomata.decideWord ws) ∧
    (∀ p : Nat, 2 ≤ p → InModP p (PNP.FiniteAutomata.decideWord ws)) ∧
    InBP InCeqP (PNP.FiniteAutomata.decideWord ws) ∧
    InBP InPP (PNP.FiniteAutomata.decideWord ws) ∧
    (∀ p : Nat, Nat.Prime p → InBP (InModP p) (PNP.FiniteAutomata.decideWord ws)) ∧
    (∀ w : Word, PNP.FiniteAutomata.decideWord ws w = true ↔ w ∈ ws) := by
  have hP := finite_list_language_in_inP ws
  have hPH : InPH (PNP.FiniteAutomata.decideWord ws) := ⟨0, hP⟩
  exact ⟨PNP.FiniteAutomata.list_language_regular ws,
    hP,
    inP_subset_ceqP hP,
    inP_subset_coCeqP hP,
    inP_subset_pp hP,
    fun _ hp => inP_subset_modP hp hP,
    (to92_ph_subset_bp_ceqP_and_bp_PP.2 _ hPH).1,
    (to92_ph_subset_bp_ceqP_and_bp_PP.2 _ hPH).2,
    fun p hp => to92_ph_subset_bp_modP_all_primes.2 p hp _ hPH,
    PNP.FiniteAutomata.decideWord_iff ws⟩

/-! ## Bridge 2: Bounded Peano Proof Verification (`PNP.ComputablePeanoProof`) -/

/-- Computable bounded polynomial-length proof-existence language for a verifier `V : Lang` and
proof length bound `m : PolyExpr`, searching over `Fin (2 ^ m(|x|))`. -/
def boundedProofLang (V : Lang) (m : PolyExpr) : Lang :=
  fun x =>
    decide (∃ i : Fin (2 ^ m.eval x.length), V (pairWord x (wordOfFin (m.eval x.length) i)) = true)

/-- Every polynomial-time bounded proof-verification language lies in `NP ⊆ R·C=P ⊆ BP·C=P ⊆ BP·PP`
and in `BP·Mod_p P` for every prime `p`. -/
theorem boundedProofLang_in_counting_classes {V : Lang} (hV : InP V) (m : PolyExpr) :
    InNP (boundedProofLang V m) ∧
    InR InCeqP (boundedProofLang V m) ∧
    InBP InCeqP (boundedProofLang V m) ∧
    InBP InPP (boundedProofLang V m) ∧
    (∀ p : Nat, Nat.Prime p → InBP (InModP p) (boundedProofLang V m)) := by
  have hNP : InNP (boundedProofLang V m) :=
    ⟨m, V, hV, fun x => by simp [boundedProofLang]⟩
  have hR : InR InCeqP (boundedProofLang V m) := to92_np_subset_r_ceqP hNP
  have hBP : InBP InCeqP (boundedProofLang V m) := inR_subset_bp hR
  have hPP : InBP InPP (boundedProofLang V m) :=
    bp_mono (fun _ hC => ceqP_subset_pp hC) hBP
  have hMod : ∀ p : Nat, Nat.Prime p → InBP (InModP p) (boundedProofLang V m) :=
    fun p hp => to92_ph_subset_bp_modP_all_primes.2 p hp _ ⟨1, hNP⟩
  exact ⟨hNP, hR, hBP, hPP, hMod⟩

/-- **Bridge 2 — Bounded Proof Verification & Computable Peano Proof Checking:**
Pairs concrete polynomial-length proof verification inside `NP ⊆ R·C=P ⊆ BP·C=P ⊆ BP·PP` and
`BP·Mod_p P` with primitive-recursive Peano proof checking (`checkProofPeanoNat_iff`,
`primrecPred_proof_peano`, and `checkProofBlueprint_eval_nat`). -/
theorem to92_computable_peano_proof_bridge :
    (∀ (V : Lang) (m : PolyExpr), InP V →
      InNP (boundedProofLang V m) ∧
      InR InCeqP (boundedProofLang V m) ∧
      InBP InCeqP (boundedProofLang V m) ∧
      InBP InPP (boundedProofLang V m) ∧
      (∀ p : Nat, Nat.Prime p → InBP (InModP p) (boundedProofLang V m))) ∧
    (∀ d φ : Nat,
      PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔ Proof Peano d φ) ∧
    PrimrecPred (fun p : Nat × Nat => Proof Peano p.1 p.2) ∧
    (∀ d φ : Nat,
      PNP.ComputablePeanoProof.checkProofBlueprint.resultDef.val.Evalb ![1, (⟪d, φ⟫ : Nat)] ↔
        Proof Peano d φ) :=
  ⟨fun _ m hV => boundedProofLang_in_counting_classes hV m,
   PNP.ComputablePeanoProof.checkProofPeanoNat_iff,
   PNP.ComputablePeanoProof.primrecPred_proof_peano,
   PNP.ComputablePeanoProof.checkProofBlueprint_eval_nat⟩

/-! ## Bridge 3: `PH ⊆ BP·C=P ⊆ BP·PP` and CKS Alternating DFS Space (`PNP.CKSAPTimeEqPSPACETheorem`) -/

/-- Direct embedding of `InSigmaP 2` into `CKSAPTimeEqPSPACETheorem.QPred` and deterministic DFS
evaluation `sigmaATM` (`sigma_in_dspace`) with polynomial stack depth `2 * (m(|x|) + 1)`. -/
theorem inSigmaP_two_to_cks_dspace {L : Lang} (hL : InSigmaP 2 L) :
    ∃ (m : PolyExpr) (V : Word → List (List Bool) → Bool),
      ∀ x : Word,
        (dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m.eval x.length) (V x))
            ⟨2, true, [], []⟩ (2 * (m.eval x.length + 1)) [] = true ↔ L x = true) ∧
        ∀ t' q,
          Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m.eval x.length) (V x))
            ⟨2, true, [], []⟩ (2 * (m.eval x.length + 1)) [] t' q →
          q.length ≤ 2 * (m.eval x.length + 1) ∧ ∀ i ∈ q, i < 2 := by
  rcases hL with ⟨m₁, F, ⟨m₂, A, _, hFspec⟩, hLspec⟩
  let m₂Hat : PolyExpr := m₂.comp (PolyExpr.pairLen m₁)
  let m : PolyExpr := .add m₁ m₂Hat
  let V : Word → List (List Bool) → Bool := fun x ys =>
    match ys with
    | [w₁, w₂] =>
        let y₁ := w₁.take (m₁.eval x.length)
        let y₂ := w₂.take (m₂.eval (pairWord x y₁).length)
        A (pairWord (pairWord x y₁) y₂)
    | _ => false
  refine ⟨m, V, fun x => ?_⟩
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

/-- Direct embedding of `InPiP 2` into `CKSAPTimeEqPSPACETheorem.QPred` and deterministic DFS
evaluation `sigmaATM` (`sigma_in_dspace`) with polynomial stack depth `2 * (m(|x|) + 1)`. -/
theorem inPiP_two_to_cks_dspace {L : Lang} (hL : InPiP 2 L) :
    ∃ (m : PolyExpr) (V : Word → List (List Bool) → Bool),
      ∀ x : Word,
        (dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m.eval x.length) (V x))
            ⟨2, false, [], []⟩ (2 * (m.eval x.length + 1)) [] = true ↔ L x = true) ∧
        ∀ t' q,
          Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m.eval x.length) (V x))
            ⟨2, false, [], []⟩ (2 * (m.eval x.length + 1)) [] t' q →
          q.length ≤ 2 * (m.eval x.length + 1) ∧ ∀ i ∈ q, i < 2 := by
  rcases hL with ⟨m₁, E, ⟨m₂, A, _, hEspec⟩, hLspec⟩
  let m₂Hat : PolyExpr := m₂.comp (PolyExpr.pairLen m₁)
  let m : PolyExpr := .add m₁ m₂Hat
  let V : Word → List (List Bool) → Bool := fun x ys =>
    match ys with
    | [w₁, w₂] =>
        let y₁ := w₁.take (m₁.eval x.length)
        let y₂ := w₂.take (m₂.eval (pairWord x y₁).length)
        A (pairWord (pairWord x y₁) y₂)
    | _ => false
  refine ⟨m, V, fun x => ?_⟩
  have hcks := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace (m.eval x.length) (V x) 2 false
  have hm1_le : m₁.eval x.length ≤ m.eval x.length := by
    simp only [m, PolyExpr.eval]; omega
  have hiff : PNP.CKSAPTimeEqPSPACETheorem.QPred (m.eval x.length) (V x) 2 false [] ↔ L x = true := by
    rw [hLspec x]
    simp only [PNP.CKSAPTimeEqPSPACETheorem.QPred, List.nil_append, List.cons_append]
    constructor
    · intro hall i₁
      let y₁ := wordOfFin (m₁.eval x.length) i₁
      have hy₁len : y₁.length = m₁.eval x.length := wordOfFin_length _ _
      let w₁ := y₁ ++ List.replicate (m.eval x.length - m₁.eval x.length) false
      have hw₁len : w₁.length = m.eval x.length := by
        simp only [w₁, List.length_append, List.length_replicate, hy₁len]; omega
      rcases hall w₁ hw₁len with ⟨w₂, hw₂len, hV⟩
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
      refine (hEspec (pairWord x y₁)).mpr ⟨i₂, ?_⟩
      rw [hi₂]
      simpa only [V, htake1] using hV
    · intro hall w₁ hw₁len
      let y₁ := w₁.take (m₁.eval x.length)
      have hy₁len : y₁.length = m₁.eval x.length := by
        simp only [y₁, List.length_take, hw₁len, Nat.min_eq_left hm1_le]
      let i₁ : Fin (2 ^ m₁.eval x.length) := finOfWord (m₁.eval x.length) y₁ hy₁len
      have hi₁ : wordOfFin (m₁.eval x.length) i₁ = y₁ := wordOfFin_finOfWord _ _ _
      rcases (hEspec (pairWord x y₁)).mp (by simpa [hi₁] using hall i₁) with ⟨i₂, hAy⟩
      let y₂ := wordOfFin (m₂.eval (pairWord x y₁).length) i₂
      have hy₂len : y₂.length = m₂.eval (pairWord x y₁).length := wordOfFin_length _ _
      have hm2_le : m₂.eval (pairWord x y₁).length ≤ m.eval x.length := by
        have hlen : (pairWord x y₁).length = (PolyExpr.pairLen m₁).eval x.length := by
          simp only [PolyExpr.eval_pairLen, pairWord_length, hy₁len]
        rw [hlen]
        simp only [m, m₂Hat, PolyExpr.eval, PolyExpr.eval_comp]; omega
      let w₂ := y₂ ++ List.replicate (m.eval x.length - m₂.eval (pairWord x y₁).length) false
      have hw₂len : w₂.length = m.eval x.length := by
        simp only [w₂, List.length_append, List.length_replicate, hy₂len]; omega
      refine ⟨w₂, hw₂len, ?_⟩
      simpa only [V, y₁, w₂, List.take_left' hy₂len] using hAy
  exact ⟨hcks.1.trans hiff, hcks.2⟩

/-- **Bridge 3 — `PH ⊆ BP·C=P ⊆ BP·PP`, `Σ_2^P`/`Π_2^P` CKS DFS Space, and `APTIME`–`PSPACE`:**
Unites `PH ⊆ BP·C=P ⊆ BP·PP` and `Π_2^P ⊆ R·C=P` with deterministic DFS-space evaluations of
`InSigmaP 2` and `InPiP 2` and `CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations`. -/
theorem to92_cks_aptime_pspace_bridge :
    (∀ L : Lang, InPH L → InBP InCeqP L ∧ InBP InPP L) ∧
    (∀ L : Lang, InSigmaP 2 L →
      ∃ (m : PolyExpr) (V : Word → List (List Bool) → Bool), ∀ x : Word,
        (dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m.eval x.length) (V x))
            ⟨2, true, [], []⟩ (2 * (m.eval x.length + 1)) [] = true ↔ L x = true) ∧
        ∀ t' q, Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m.eval x.length) (V x))
            ⟨2, true, [], []⟩ (2 * (m.eval x.length + 1)) [] t' q →
          q.length ≤ 2 * (m.eval x.length + 1) ∧ ∀ i ∈ q, i < 2) ∧
    (∀ L : Lang, InPiP 2 L →
      InR InCeqP L ∧
      ∃ (m : PolyExpr) (V : Word → List (List Bool) → Bool), ∀ x : Word,
        (dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m.eval x.length) (V x))
            ⟨2, false, [], []⟩ (2 * (m.eval x.length + 1)) [] = true ↔ L x = true) ∧
        ∀ t' q, Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m.eval x.length) (V x))
            ⟨2, false, [], []⟩ (2 * (m.eval x.length + 1)) [] t' q →
          q.length ≤ 2 * (m.eval x.length + 1) ∧ ∀ i ∈ q, i < 2) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) :=
  ⟨to92_ph_subset_bp_ceqP_and_bp_PP.2,
   fun _ h => inSigmaP_two_to_cks_dspace h,
   fun _ h => ⟨to92_pi2_subset_r_ceqP h, inPiP_two_to_cks_dspace h⟩,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2⟩

/-! ## Bridge 4: `PH` Counting Reductions vs. Unbounded-Alternation `TQBF` (`PNP.SelfReduciblePSPACE`) -/

/-- **Bridge 4 — `PH` Counting Reductions vs. `TQBF` Self-Reducibility:**
Contrasts Toda–Ogiwara's randomized counting reductions for every fixed level of `PH`
(`PH ⊆ BP·Mod_p P` for every prime `p` and `PH ⊆ BP·C=P ⊆ BP·PP`) with unbounded-alternation
`TQBF` self-reducibility (`passesQBFLocalTests_iff_correct`, `encodeQBF_restrict_length_lt`,
`decodeQBF_encodeQBF`, and `no_uniform_qbf_collapsing_solver`). -/
theorem to92_ph_counting_vs_tqbf_pspace_bridge :
    (∀ p : Nat, Nat.Prime p → ∀ L : Lang, InPH L → InBP (InModP p) L) ∧
    (∀ L : Lang, InPH L → InBP InCeqP L ∧ InBP InPP L) ∧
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
  ⟨to92_ph_subset_bp_modP_all_primes.2,
   to92_ph_subset_bp_ceqP_and_bp_PP.2,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt,
   PNP.SelfReduciblePSPACE.decodeQBF_encodeQBF,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Bridge 5: Grand Barrier & Constructive Separation Atlas Synthesis (`PNP.GrandBarrierSynthesis`) -/

/-- **Bridge 5 — Toda–Ogiwara (1992) Grand Barrier & Constructive Separation Atlas Synthesis:**
Unites:
1. Toda–Ogiwara (1992) unified counting-class hardness (`∀ prime p, PH ⊆ BP·Mod_p P`,
   `PH ⊆ BP·C=P ⊆ BP·PP`, `∃ · co-C=P ⊆ R · co-C=P`, `∀ · C=P ⊆ C=P`, `NP ⊆ R·C=P`,
   `Π_2^P ⊆ R·C=P`, and `BP · (BP · Mod_p P) = BP · Mod_p P`);
2. Sharpness counterexamples (composite modulus `p = 4` Fermat failure and unisolated cancellation
   `[1, -1]`);
3. Choice-free active-variable SAT equivalence and Shannon non-uniform circuit lower bound
   (`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`);
4. The four-barrier and escape-route synthesis
   (`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem to92_grand_barrier_atlas_synthesis [Entailment.Consistent Peano] :
    -- (1) Toda–Ogiwara (1992) flagship counting-class hardness theorems:
    ((∀ p : Nat, Nat.Prime p → ∀ L : Lang, InPH L → InBP (InModP p) L) ∧
      (∀ L : Lang, InPH L → InBP InCeqP L ∧ InBP InPP L) ∧
      (∀ L : Lang, ExistsOp InCoCeqP L → InR InCoCeqP L) ∧
      (∀ L : Lang, ForallOp InCeqP L → InCeqP L) ∧
      (∀ L : Lang, InNP L → InR InCeqP L) ∧
      (∀ L : Lang, InPiP 2 L → InR InCeqP L) ∧
      (∀ p : Nat, Nat.Prime p → ∀ L : Lang, InBP (InBP (InModP p)) L ↔ InBP (InModP p) L)) ∧
    -- (2) Sharpness counterexamples (composite modulus `p = 4` and unisolated sum cancellation):
    ((¬Nat.Prime 4 ∧ 2 % 4 ≠ 0 ∧ (2 ^ (4 - 1)) % 4 = 0 ∧ (2 * 2) % 4 = 0) ∧
      (∃ f : Fin 2 → Int,
        (∃ y : Fin 2, f y ≠ 0) ∧ (∑ y : Fin 2, f y = 0) ∧
        (∑ y : Fin 2, (f y) ^ 2 ≠ 0) ∧
        (∀ y : Fin 2, (∑ z : Fin 2, if z = y then f z else 0) ≠ 0))) ∧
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
  ⟨⟨to92_ph_subset_bp_modP_all_primes.2,
    to92_ph_subset_bp_ceqP_and_bp_PP.2,
    to92_bp_ceqP_subset_bp_PP_and_one_sided_coCeqP.2.2.2.1,
    to92_bp_ceqP_subset_bp_PP_and_one_sided_coCeqP.2.2.2.2.1,
    to92_bp_ceqP_subset_bp_PP_and_one_sided_coCeqP.2.2.2.2.2.1,
    to92_bp_ceqP_subset_bp_PP_and_one_sided_coCeqP.2.2.2.2.2.2.1,
    to92_bp_ceqP_subset_bp_PP_and_one_sided_coCeqP.2.2.2.2.2.2.2⟩,
   ⟨composite_modulus_four_fermat_failure, unisolated_sum_cancellation_witness⟩,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.CountingHardnessTodaOgiwara92Atlas
