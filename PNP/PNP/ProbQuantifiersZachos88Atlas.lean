/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Zachos88CollapseAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Zachos (1988) Probabilistic Quantifiers and Games Atlas

This module integrates the formalized probabilistic quantifier calculus of Stathis Zachos,
*"Probabilistic quantifiers and games"* (*Journal of Computer and System Sciences*
**36**(3):433–451, June 1988, `doi:10.1016/0022-0000(88)90037-2`), into the public `PNP`
complexity-theory atlas via five structural bridges:

1. **Finite Automata (`PNP.FiniteAutomata`):** Every finite-list DFA language
   `FiniteAutomata.decideWord ws` is regular and lies in `PClass ⊆ BPPClass ⊆ MAClass ⊆ AMClass`
   (and `Σ_2^P ∩ Π_2^P ⊆ PH`) with exact zero-error coin independence (`acceptFrac = 1` on YES
   and `0` on NO for every coin length `r`).
2. **Computable Peano Proof Checking (`PNP.ComputablePeanoProof`):** Every polynomial-time
   bounded proof-verification language lies concretely in `NPClass ⊆ MAClass ⊆ AMClass`, paired
   with primitive-recursive Peano proof checking (`checkProofPeanoNat_iff`,
   `primrecPred_proof_peano`, `checkProofBlueprint_eval_nat`).
3. **Alternating Time/Space & Deterministic DFS Space (`PNP.CKSAPTimeEqPSPACETheorem`):**
   Embeds `SigmaK 2` and `PiK 2` directly into `CKSAPTimeEqPSPACETheorem.QPred` and
   `sigmaATM`/`sigma_in_dspace`, yielding explicit deterministic DFS-space evaluations for every
   `L ∈ BPPClass` (via both `Σ_2^P` and `Π_2^P`) and every `L ∈ AMClass` (via `Π_2^P`), paired
   with the Chandra–Kozen–Stockmeyer `APTIME`–`PSPACE` simulations.
4. **Constant-Round `AM[k]` Collapse vs. Unbounded-Alternation `TQBF` (`PNP.SelfReduciblePSPACE`):**
   Contrasts Zachos's constant-round collapse `AM[k] = AM[2] = BP·NP` (`k ≥ 2`) and `AM ⊆ Π_2^P`
   against unbounded-alternation `TQBF` self-reducibility (`passesQBFLocalTests_iff_correct`,
   `encodeQBF_restrict_length_lt`, `decodeQBF_encodeQBF`, `no_uniform_qbf_collapsing_solver`).
5. **Grand Barrier & Constructive Separation Synthesis (`PNP.GrandBarrierSynthesis`):**
   Unites Zachos's amplification (`BP·𝒞 = ∃⁺·𝒞`), swapping (`∃·∃⁺ ⊆ ∃⁺·∃`, `∀·∃⁺ ⊆ ∃⁺·∀`,
   `BP·BP = BP`), Arthur–Merlin collapse (`MA ⊆ AM`, `AM[k] = AM[2]`), `BPP ⊆ Σ_2^P ∩ Π_2^P`,
   conditional `PH` collapses (`NP ⊆ BPP → PH = BPP`, `NP ⊆ co-AM → PH = AM`), and unamplified
   `4 × 3` swap-failure sharpness with active-variable SAT equivalence, constructive Shannon
   non-uniform circuit lower bounds, and the four-barrier escape-route synthesis.

## Scope Note

All collapses (`NP ⊆ BPP → PH = BPP`, `NP ⊆ co-AM → PH = AM`) are proved as exact conditional
theorems; unrelativized `P =? NP`, `P =? BPP`, and `PH =? PSPACE` remain open.
-/

set_option autoImplicit false

namespace PNP.ProbQuantifiersZachos88Atlas

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open PNP.HeytingRefutationLattice (pairWord fstWord sndWord pairWord_length
  fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge (CorePolyTimeFn core_id core_const core_eq)
open PNP.CKSAlternatingTMCore PNP.CKSAlternatingTimeVsSpaceCore
open PNP.Zachos88ProbQuantifierCore
open PNP.Zachos88SwappingAndAmplifyCore
open PNP.Zachos88CollapseAndSharpnessTheorem

/-! ## Bridge 1: Finite Automata Inside `P ⊆ BPP ⊆ MA ⊆ AM` (`PNP.FiniteAutomata`) -/

/-- Every finite-list DFA language `FiniteAutomata.decideWord ws` lies in `PClass`. -/
theorem finite_list_language_in_pClass (ws : List Word) :
    PClass (PNP.FiniteAutomata.decideWord ws) := by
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

/-- Every finite-list DFA language has exact coin-independent acceptance fraction (`1` on YES,
`0` on NO) for every coin length `r : Nat`. -/
theorem finite_list_language_coin_independent (ws : List Word) (x : Word) (r : Nat) :
    acceptFrac (fun u _ => PNP.FiniteAutomata.decideWord ws u) x r =
      if PNP.FiniteAutomata.decideWord ws x = true then 1 else 0 :=
  acceptFrac_independent_of_coin (fun _ _ => rfl)

/-- **Bridge 1 — Finite Automata Inside `P ⊆ BPP ⊆ MA ⊆ AM` (`PNP.FiniteAutomata`):**
Every finite word list `ws` yields a regular DFA language in `PClass`, hence in `BPPClass`,
`MAClass`, `AMClass`, `SigmaK 2 ∩ PiK 2`, and `PHClass`, with exact zero-error coin-independent
acceptance fraction over every finite coin space `Fin (2 ^ r)`. -/
theorem zachos88_finite_automata_bridge (ws : List Word) :
    Language.IsRegular ({w | w ∈ ws} : Language Bool) ∧
    PClass (PNP.FiniteAutomata.decideWord ws) ∧
    BPPClass (PNP.FiniteAutomata.decideWord ws) ∧
    MAClass (PNP.FiniteAutomata.decideWord ws) ∧
    AMClass (PNP.FiniteAutomata.decideWord ws) ∧
    (SigmaK 2 (PNP.FiniteAutomata.decideWord ws) ∧ PiK 2 (PNP.FiniteAutomata.decideWord ws)) ∧
    PHClass (PNP.FiniteAutomata.decideWord ws) ∧
    (∀ w : Word, PNP.FiniteAutomata.decideWord ws w = true ↔ w ∈ ws) ∧
    (∀ (x : Word) (r : Nat),
      acceptFrac (fun u _ => PNP.FiniteAutomata.decideWord ws u) x r =
        if PNP.FiniteAutomata.decideWord ws x = true then 1 else 0) := by
  have hP := finite_list_language_in_pClass ws
  have hBPP := pClass_subset_bpp hP
  have hMA := bpp_subset_ma hBPP
  have hAM := zachos_ma_subset_am hMA
  have hSP2 := zachos_bpp_subset_sigma2_inter_pi2 hBPP
  exact ⟨PNP.FiniteAutomata.list_language_regular ws, hP, hBPP, hMA, hAM, hSP2,
    ⟨2, hSP2.1⟩, PNP.FiniteAutomata.decideWord_iff ws,
    finite_list_language_coin_independent ws⟩

/-! ## Bridge 2: Bounded Peano Proof Verification (`PNP.ComputablePeanoProof`) -/

/-- Computable bounded polynomial-length proof-existence language for a verifier `V : Lang` and
proof length bound `m : PolyExpr`, searching over `Fin (2 ^ m(|x|))`. -/
def boundedVerifyLang (V : Lang) (m : PolyExpr) : Lang :=
  fun x =>
    decide (∃ i : Fin (2 ^ m.eval x.length), V (pairWord x (wordOfFin (m.eval x.length) i)) = true)

/-- Every polynomial-time bounded proof-verification language lies in `NP ⊆ MA ⊆ AM`. -/
theorem boundedVerifyLang_in_np_ma_am {V : Lang} (hV : PClass V) (m : PolyExpr) :
    NPClass (boundedVerifyLang V m) ∧
    MAClass (boundedVerifyLang V m) ∧
    AMClass (boundedVerifyLang V m) := by
  have hNP : NPClass (boundedVerifyLang V m) := by
    refine ⟨m, V, hV, fun x => ?_⟩
    simp only [boundedVerifyLang, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨wordOfFin (m.eval x.length) i, wordOfFin_length _ i, hi⟩
    · rintro ⟨pf, hplen, hVpf⟩
      refine ⟨finOfWord (m.eval x.length) pf hplen, ?_⟩
      rw [wordOfFin_finOfWord]
      exact hVpf
  have hMA : MAClass (boundedVerifyLang V m) := np_subset_ma hNP
  have hAM : AMClass (boundedVerifyLang V m) := zachos_ma_subset_am hMA
  exact ⟨hNP, hMA, hAM⟩

/-- **Bridge 2 — Bounded Proof Verification & Computable Peano Proof Checking:**
Pairs concrete polynomial-length proof verification inside `NP ⊆ MA ⊆ AM` with primitive-recursive
Peano proof checking (`checkProofPeanoNat_iff`, `primrecPred_proof_peano`, and
`checkProofBlueprint_eval_nat`). -/
theorem zachos88_computable_peano_proof_bridge :
    (∀ (V : Lang) (m : PolyExpr), PClass V →
      NPClass (boundedVerifyLang V m) ∧
      MAClass (boundedVerifyLang V m) ∧
      AMClass (boundedVerifyLang V m)) ∧
    (∀ d φ : Nat,
      PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔ Proof Peano d φ) ∧
    PrimrecPred (fun p : Nat × Nat => Proof Peano p.1 p.2) ∧
    (∀ d φ : Nat,
      PNP.ComputablePeanoProof.checkProofBlueprint.resultDef.val.Evalb ![1, (⟪d, φ⟫ : Nat)] ↔
        Proof Peano d φ) :=
  ⟨fun _ m hV => boundedVerifyLang_in_np_ma_am hV m,
   PNP.ComputablePeanoProof.checkProofPeanoNat_iff,
   PNP.ComputablePeanoProof.primrecPred_proof_peano,
   PNP.ComputablePeanoProof.checkProofBlueprint_eval_nat⟩

/-! ## Bridge 3: `BPP ⊆ Σ_2^P ∩ Π_2^P` and `AM ⊆ Π_2^P` in CKS Alternating DFS Space -/

/-- Direct embedding of `SigmaK 2` into `CKSAPTimeEqPSPACETheorem.QPred` and deterministic DFS
evaluation `sigmaATM` (`sigma_in_dspace`) with polynomial stack depth `2 * (m(|x|) + 1)`. -/
theorem sigmaK_two_to_cks_dspace {L : Lang} (hL : SigmaK 2 L) :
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
      refine ⟨y₁, hy₁len, (hFspec (pairWord x y₁)).mpr fun y₂ hy₂len => ?_⟩
      have hm2_le : m₂.eval (pairWord x y₁).length ≤ m.eval x.length := by
        have hlen : (pairWord x y₁).length = (PolyExpr.pairLen m₁).eval x.length := by
          simp only [PolyExpr.eval_pairLen, pairWord_length, hy₁len]
        rw [hlen]
        simp only [m, m₂Hat, PolyExpr.eval, PolyExpr.eval_comp]; omega
      let w₂ := y₂ ++ List.replicate (m.eval x.length - m₂.eval (pairWord x y₁).length) false
      have hw₂len : w₂.length = m.eval x.length := by
        simp only [w₂, List.length_append, List.length_replicate, hy₂len]; omega
      have hV := hall w₂ hw₂len
      simpa only [V, y₁, w₂, List.take_left' hy₂len] using hV
    · rintro ⟨y₁, hy₁len, hFy₁⟩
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
      simp only [V, htake1]
      exact hall (w₂.take (m₂.eval (pairWord x y₁).length)) htake2_len
  exact ⟨hcks.1.trans hiff, hcks.2⟩

/-- Direct embedding of `PiK 2` into `CKSAPTimeEqPSPACETheorem.QPred` and deterministic DFS
evaluation `sigmaATM` (`sigma_in_dspace`) with polynomial stack depth `2 * (m(|x|) + 1)`. -/
theorem piK_two_to_cks_dspace {L : Lang} (hL : PiK 2 L) :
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
    · intro hall y₁ hy₁len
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
      refine (hEspec (pairWord x y₁)).mpr ⟨w₂.take (m₂.eval (pairWord x y₁).length),
        by rw [List.length_take, hw₂len, Nat.min_eq_left hm2_le], ?_⟩
      simpa only [V, htake1] using hV
    · intro hall w₁ hw₁len
      let y₁ := w₁.take (m₁.eval x.length)
      have hy₁len : y₁.length = m₁.eval x.length := by
        simp only [y₁, List.length_take, hw₁len, Nat.min_eq_left hm1_le]
      rcases (hEspec (pairWord x y₁)).mp (hall y₁ hy₁len) with ⟨y₂, hy₂len, hAy⟩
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

/-- **Bridge 3 — `BPP ⊆ Σ_2^P ∩ Π_2^P`, `AM ⊆ Π_2^P`, and CKS `APTIME`–`PSPACE` Simulations:**
Places every `BPP` language into both `Σ_2^P` and `Π_2^P` deterministic DFS-space `sigmaATM`
evaluations, places every `AM` language into `Π_2^P` deterministic DFS-space evaluation, and pairs
these inclusions with `CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations`. -/
theorem zachos88_cks_aptime_pspace_bridge :
    (∀ L : Lang, BPPClass L →
      (∃ (m : PolyExpr) (V : Word → List (List Bool) → Bool), ∀ x : Word,
        (dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m.eval x.length) (V x))
            ⟨2, true, [], []⟩ (2 * (m.eval x.length + 1)) [] = true ↔ L x = true) ∧
        ∀ t' q, Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m.eval x.length) (V x))
            ⟨2, true, [], []⟩ (2 * (m.eval x.length + 1)) [] t' q →
          q.length ≤ 2 * (m.eval x.length + 1) ∧ ∀ i ∈ q, i < 2) ∧
      (∃ (m : PolyExpr) (V : Word → List (List Bool) → Bool), ∀ x : Word,
        (dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m.eval x.length) (V x))
            ⟨2, false, [], []⟩ (2 * (m.eval x.length + 1)) [] = true ↔ L x = true) ∧
        ∀ t' q, Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m.eval x.length) (V x))
            ⟨2, false, [], []⟩ (2 * (m.eval x.length + 1)) [] t' q →
          q.length ≤ 2 * (m.eval x.length + 1) ∧ ∀ i ∈ q, i < 2)) ∧
    (∀ L : Lang, AMClass L →
      ∃ (m : PolyExpr) (V : Word → List (List Bool) → Bool), ∀ x : Word,
        (dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m.eval x.length) (V x))
            ⟨2, false, [], []⟩ (2 * (m.eval x.length + 1)) [] = true ↔ L x = true) ∧
        ∀ t' q, Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (m.eval x.length) (V x))
            ⟨2, false, [], []⟩ (2 * (m.eval x.length + 1)) [] t' q →
          q.length ≤ 2 * (m.eval x.length + 1) ∧ ∀ i ∈ q, i < 2) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) :=
  ⟨fun _ hL =>
     let ⟨hS2, hP2⟩ := zachos_bpp_subset_sigma2_inter_pi2 hL
     ⟨sigmaK_two_to_cks_dspace hS2, piK_two_to_cks_dspace hP2⟩,
   fun _ hL => piK_two_to_cks_dspace (zachos_am_subset_pi2 hL),
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2⟩

/-! ## Bridge 4: Constant-Round `AM[k]` Collapse vs. Unbounded-Alternation `TQBF` -/

/-- **Bridge 4 — Constant-Round `AM[k] = AM[2]` Collapse vs. `TQBF` Self-Reducibility:**
Contrasts Zachos's constant-round Arthur–Merlin collapse (`AMRound k = AM = BP·NP` for every
`k ≥ 2`, sitting inside bounded 2-alternation `Π_2^P`) with unbounded-alternation `TQBF` in
`PSPACE` (`passesQBFLocalTests_iff_correct`, `encodeQBF_restrict_length_lt`, `decodeQBF_encodeQBF`,
and `no_uniform_qbf_collapsing_solver`). -/
theorem zachos88_am_collapse_vs_tqbf_pspace_bridge :
    (∀ k : Nat, 2 ≤ k → ∀ L : Lang, AMRound k L ↔ AMClass L) ∧
    (∀ L : Lang, AMClass L → PiK 2 L) ∧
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
  ⟨zachos_am_constant_round_collapse,
   fun _ => zachos_am_subset_pi2,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt,
   PNP.SelfReduciblePSPACE.decodeQBF_encodeQBF,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Bridge 5: Grand Barrier & Constructive Separation Atlas Synthesis -/

/-- **Bridge 5 — Zachos (1988) Grand Barrier & Constructive Separation Atlas Synthesis:**
Unites:
1. Zachos (1988) Probabilistic Quantifier Calculus (`BP·𝒞 = ∃⁺·𝒞` amplification, `∃·∃⁺ ⊆ ∃⁺·∃`
   and `∀·∃⁺ ⊆ ∃⁺·∀` swapping, `BP·BP = BP` idempotence, `MA ⊆ AM`, and `AM[k] = AM[2]`);
2. `BPP ⊆ Σ_2^P ∩ Π_2^P`, `AM ⊆ Π_2^P`, `NP ⊆ BPP → PH = BPP`, and
   `NP ⊆ co-AM → PH = AM = co-AM = Σ_2^P = Π_2^P`;
3. Unamplified `4 × 3` swap-failure sharpness (`unamplified_swap_fails_sharpness`);
4. Choice-free active-variable SAT equivalence and Shannon non-uniform lower bound
   (`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`);
5. The four-barrier and escape-route synthesis
   (`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem zachos88_grand_barrier_atlas_synthesis [Entailment.Consistent Peano] :
    -- (1) Zachos (1988) amplification, swapping, idempotence, `MA ⊆ AM`, and `AM[k] = AM[2]`:
    ((∀ {𝒞 : CompClass}, ClosedUnderPolyOddMaj 𝒞 → ∀ L : Lang, BPOp 𝒞 L ↔ OverwhelmingOp 𝒞 L) ∧
      (∀ {𝒞 : CompClass}, ClosedUnderPolyPullback 𝒞 → ∀ {L : Lang},
        ExistsOp (OverwhelmingOp 𝒞) L → OverwhelmingOp (ExistsOp 𝒞) L) ∧
      (∀ {𝒞 : CompClass}, ClosedUnderPolyPullback 𝒞 → ∀ {L : Lang},
        ForallOp (OverwhelmingOp 𝒞) L → OverwhelmingOp (ForallOp 𝒞) L) ∧
      (∀ {𝒞 : CompClass}, ClosedUnderPolyPullback 𝒞 → ClosedUnderPolyOddMaj 𝒞 → ∀ L : Lang,
        BPOp (BPOp 𝒞) L ↔ BPOp 𝒞 L) ∧
      (∀ L : Lang, MAClass L → AMClass L) ∧
      (∀ k : Nat, 2 ≤ k → ∀ L : Lang, AMRound k L ↔ AMClass L)) ∧
    -- (2) `BPP ⊆ Σ_2^P ∩ Π_2^P`, `AM ⊆ Π_2^P`, and `PH` collapse theorems:
    ((∀ L : Lang, BPPClass L → SigmaK 2 L ∧ PiK 2 L) ∧
      (∀ L : Lang, AMClass L → PiK 2 L) ∧
      ((∀ L : Lang, NPClass L → BPPClass L) → ∀ L : Lang, PHClass L ↔ BPPClass L) ∧
      ((∀ L : Lang, NPClass L → CoAMClass L) →
        (∀ L : Lang, PHClass L ↔ AMClass L) ∧
        (∀ L : Lang, AMClass L ↔ CoAMClass L) ∧
        (∀ L : Lang, SigmaK 2 L ↔ AMClass L) ∧
        (∀ L : Lang, PiK 2 L ↔ AMClass L))) ∧
    -- (3) Unamplified `4 × 3` swap-failure sharpness:
    ((∀ y : Fin 4,
        ((Finset.univ.filter (fun r : Fin 3 => sharpMatrix4x3 y r = true)).card : ℚ) / 3 =
          (1 : ℚ) / 3) ∧
      ((Finset.univ.filter (fun r : Fin 3 => ∃ y : Fin 4, sharpMatrix4x3 y r = true)).card : ℚ) /
        3 = 1 ∧
      ¬ (((Finset.univ.filter (fun r : Fin 3 => ∃ y : Fin 4, sharpMatrix4x3 y r = true)).card : ℚ) /
          3 ≤ (1 : ℚ) / 3)) ∧
    -- (4) Choice-free active-variable SAT equivalence & Shannon non-uniform lower bound:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (5) Four-barrier & escape-route synthesis:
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
  ⟨⟨fun hM => zachos_bp_amplification hM,
    fun hP => zachos_exists_swap_overwhelming hP,
    fun hP => zachos_forall_swap_overwhelming hP,
    fun hP hM => zachos_bp_idempotent hP hM,
    fun _ => zachos_ma_subset_am,
    zachos_am_constant_round_collapse⟩,
   ⟨fun _ => zachos_bpp_subset_sigma2_inter_pi2,
    fun _ => zachos_am_subset_pi2,
    zachos_np_in_bpp_implies_ph_eq_bpp,
    zachos_np_in_coam_implies_ph_eq_am⟩,
   unamplified_swap_fails_sharpness,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.ProbQuantifiersZachos88Atlas
