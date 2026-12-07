/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SFM78SharpnessAndWitnessTheorem
import PNP.FiniteAutomata
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Seiferas–Fischer–Meyer (1978) Nondeterministic Time Hierarchy: Five-Bridge Atlas

This capstone module unites our formalization of Joel I. Seiferas, Michael J. Fischer, and
Albert R. Meyer, *"Separating Nondeterministic Time Complexity Classes"* (*Journal of the ACM*
**25**(1):146–167, January 1978, `doi:10.1145/322047.322061`) across five live public `PNP`
bridges:

1. **`PNP.FiniteAutomata` (`Section 1`):**
   - Compiles every finite-state automaton `DFA Bool Q` (`[Fintype Q]`) into a concrete
     `NTProg.dfaProg` executing in `|x| + 1` steps, proving every regular language (including
     every finite word list compiled by `PNP.FiniteAutomata.compile`) lies in
     `DTIME(n + 2) ⊆ UP(n + 2) ⊆ NTIME(n + 2) ⊊ NTIME((n + 2)^2)`.
   - Deduces unconditionally that the SFM78 quadratic nondeterministic diagonal language is
     provably non-regular.
2. **`PNP.ConstructiveKarpLipton` (`Section 2`):**
   - Connects SFM78's `t₁(n + 1) = o(t₂(n))` separation, `NP ⊊ NEXP`, and translational padding
     with non-uniform circuit advice (`InPPoly`), Shannon's `¬ InPPoly diagonalHardLang`,
     `inP_implies_inPPoly`, and the Karp–Lipton `NP ⊆ P/poly → Π₂ = Σ₂` collapse trigger.
3. **`PNP.SelfReduciblePSPACE` (`Section 3`):**
   - Places every polynomial level `NTIME((n + 2)^k) ⊆ NP ⊊ NEXP` alongside QBF existential-vs.-
     universal witness asymmetry (`sat_one_branch_witness`, `universal_one_sided_spoofing_barrier`)
     and the uniform oracle-QBF non-collapse theorem (`no_uniform_qbf_collapsing_solver`).
4. **`PNP.CKSAPTimeEqPSPACETheorem` (`Section 4`):**
   - Constructs an explicit purely-existential alternating configuration-graph machine
     `ntprogATM p x T` whose depth-`(T + 1)` evaluation equals `AcceptsIn p x T`, and applies
     CKS's path-replay depth-first evaluator `dfsEval` (`ATIME(T) ⊆ DSPACE(O(T))`) to decide
     every `L ∈ InNTIME t` in deterministic stack depth `≤ c * t(|x|) + 1` with branching `≤ 3`,
     paired with `aptime_pspace_simulations`.
5. **`PNP.GrandBarrierSynthesis` (`Section 5`):**
   - Unites the SFM78 hierarchy, `NP ⊊ NEXP`, translational padding, sharpness contrasts, and
     five `decide` witnesses with the choice-free constructive core of
     `unconditional_constructive_separations_choice_free` (active-variable SAT equivalence and
     Shannon `¬ InPPoly diagonalHardLang`) and `four_barrier_and_escape_route_synthesis`,
     isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this
     bridge and the unified atlas theorem `nondet_time_hierarchy_sfm78_atlas`.
-/

set_option autoImplicit false

namespace PNP.SFM78.Atlas

open PNP.SFM78

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` (Regular Languages in `DTIME(n+2) ⊊ NTIME((n+2)^2)`) -/

/-- Helper: exact transition simulation of any `Fin m`-indexed `DFA` by `runDFA`. -/
private theorem runDFA_equiv_evalFrom {Q : Type} [Fintype Q] (M : DFA Bool Q)
    (e : Q ≃ Fin (Fintype.card Q)) :
    let m := Fintype.card Q
    let s0 := (List.finRange m).map (fun i => (e (M.step (e.symm i) false)).val)
    let s1 := (List.finRange m).map (fun i => (e (M.step (e.symm i) true)).val)
    ∀ (x : Word) (q : Q), runDFA s0 s1 (e q).val x = (e (M.evalFrom q x)).val := by
  intro m s0 s1 x
  induction x with
  | nil => intro q; rfl
  | cons b bs ih =>
    intro q
    have hlt : (e q).val < m := (e q).isLt
    have hlen0 : (e q).val < s0.length := by simp [s0, hlt]
    have hlen1 : (e q).val < s1.length := by simp [s1, hlt]
    cases b with
    | false =>
      simp only [runDFA, DFA.evalFrom_cons]
      have hget : s0.getD (e q).val 0 = (e (M.step q false)).val := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen0, Option.getD_some]
        simp [s0, e.symm_apply_apply]
      rw [hget]
      exact ih (M.step q false)
    | true =>
      simp only [runDFA, DFA.evalFrom_cons]
      have hget : s1.getD (e q).val 0 = (e (M.step q true)).val := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen1, Option.getD_some]
        simp [s1, e.symm_apply_apply]
      rw [hget]
      exact ih (M.step q true)

/-- Every regular language over `Bool` is decided by a concrete `NTProg.dfaProg` in
`InDTIME (fun n => n + 2)` (with constant `c = 1`, exact step count `|x| + 1`). -/
theorem regular_subset_inDTIME_linear {L : Language}
    (hreg : _root_.Language.IsRegular ({x | L x = true} : _root_.Language Bool)) :
    InDTIME (fun n => n + 2) L := by
  classical
  rcases hreg with ⟨Q, hfin, M, hM⟩
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let m := Fintype.card Q
  let s0 := (List.finRange m).map (fun i => (e (M.step (e.symm i) false)).val)
  let s1 := (List.finRange m).map (fun i => (e (M.step (e.symm i) true)).val)
  let acc := (List.finRange m).map (fun i => decide (e.symm i ∈ M.accept))
  refine ⟨.dfaProg (e M.start).val s0 s1 acc, 1, by omega, fun x => ?_⟩
  unfold evalOut
  conv => lhs; unfold evalNT
  simp only [Nat.one_mul, show x.length + 2 ≠ 0 by omega, ↓reduceDIte,
    show x.length + 1 ≤ x.length + 2 by omega, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [runDFA_equiv_evalFrom M e x M.start]
  have hlt : (e (M.evalFrom M.start x)).val < acc.length := by
    simp [acc, m, (e (M.evalFrom M.start x)).isLt]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  simp only [acc, List.getElem_map, List.getElem_finRange]
  have hcast : e.symm (Fin.cast rfl ⟨(e (M.evalFrom M.start x)).val, (e (M.evalFrom M.start x)).isLt⟩) =
      M.evalFrom M.start x := by
    simp [e.symm_apply_apply]
  have hmem : M.evalFrom M.start x ∈ M.accept ↔ L x = true := by
    change x ∈ M.accepts ↔ x ∈ ({y | L y = true} : _root_.Language Bool)
    rw [hM]
    rfl
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simpa [m, hcast] using hmem

/-- Every regular language belongs to `InNTIME (fun n => n + 2)` and `InP`. -/
theorem regular_subset_inNTIME_linear {L : Language}
    (hreg : _root_.Language.IsRegular ({x | L x = true} : _root_.Language Bool)) :
    InNTIME (fun n => n + 2) L :=
  inDTIME_subset_inNTIME (fun _ => by omega) (regular_subset_inDTIME_linear hreg)

/-- Every finite word list compiled by `PNP.FiniteAutomata.decideWord` belongs to
`DTIME(n + 2) ⊆ UP(n + 2) ⊆ NTIME(n + 2)`. -/
theorem finiteAutomata_decideWord_inDTIME_linear (words : List Word) :
    InDTIME (fun n => n + 2) (PNP.FiniteAutomata.decideWord words) ∧
    InUP (fun n => n + 2) (PNP.FiniteAutomata.decideWord words) ∧
    InNTIME (fun n => n + 2) (PNP.FiniteAutomata.decideWord words) := by
  have hreg : _root_.Language.IsRegular
      ({x | PNP.FiniteAutomata.decideWord words x = true} : _root_.Language Bool) := by
    have heq : ({x | PNP.FiniteAutomata.decideWord words x = true} : _root_.Language Bool) =
        {input | input ∈ words} := by
      ext u
      exact PNP.FiniteAutomata.decideWord_iff words u
    rw [heq]
    exact PNP.FiniteAutomata.list_language_regular words
  have hd := regular_subset_inDTIME_linear hreg
  have hu := inDTIME_subset_inUP (fun _ => by omega) hd
  exact ⟨hd, hu, inUP_subset_inNTIME hu⟩

/-- **Bridge 1 (`PNP.FiniteAutomata`):**
Places every regular language (and every `PNP.FiniteAutomata.decideWord words`) inside
`DTIME(n + 2) ⊆ UP(n + 2) ⊆ NTIME(n + 2) ⊊ NTIME((n + 2)^2)`, and yields an explicit
computable language in `NTIME((n + 2)^2)` that is provably non-regular. -/
theorem sfm78_finiteAutomata_bridge :
    (∀ L : Language, _root_.Language.IsRegular ({x | L x = true} : _root_.Language Bool) →
      InDTIME (fun n => n + 2) L ∧ InNTIME (fun n => n + 2) L) ∧
    (∀ words : List Word,
      InDTIME (fun n => n + 2) (PNP.FiniteAutomata.decideWord words) ∧
      InUP (fun n => n + 2) (PNP.FiniteAutomata.decideWord words) ∧
      InNTIME (fun n => n + 2) (PNP.FiniteAutomata.decideWord words)) ∧
    (∃ L : Language, InNTIME (fun n => (n + 2) ^ 2) L ∧
      ¬ InNTIME (fun n => n + 2) L ∧
      ¬ _root_.Language.IsRegular ({x | L x = true} : _root_.Language Bool)) := by
  obtain ⟨L, hL2, hL1⟩ := (sfm78_poly_hierarchy (k := 1) (by omega)).2
  have hL1' : ¬ InNTIME (fun n => n + 2) L := by simpa using hL1
  refine ⟨fun _ hr => ⟨regular_subset_inDTIME_linear hr, regular_subset_inNTIME_linear hr⟩,
    finiteAutomata_decideWord_inDTIME_linear,
    ⟨L, hL2, hL1', fun hreg => hL1' (regular_subset_inNTIME_linear hreg)⟩⟩

/-! ## Section 2: Bridge to `PNP.ConstructiveKarpLipton` (`NP ⊊ NEXP` & Circuit Advice Triggers) -/

/-- **Bridge 2 (`PNP.ConstructiveKarpLipton`):**
Connects SFM78's tight `NTIME` hierarchy (`t₁(n + 1) = o(t₂(n))`), unconditional `NP ⊊ NEXP`,
and translational padding with `PNP.ConstructiveKarpLipton`'s non-uniform circuit lower bound
(`¬ InPPoly diagonalHardLang`), `inP_implies_inPPoly`, and the Karp–Lipton `NP ⊆ P/poly → Π₂ = Σ₂`
collapse trigger (`inPPoly_satWord_imp_pi2_iff_sigma2`). -/
theorem sfm78_constructiveKarpLipton_bridge :
    ((∀ t1 t2 : ℕ → ℕ, TimeConstructible t2 → TranslationalLittleO t1 t2 →
        ∃ L : Language, InNTIME t2 L ∧ ¬ InNTIME t1 L) ∧
      (∀ L : Language, InNP L → InNEXP L) ∧
      (∃ L : Language, InNEXP L ∧ ¬ InNP L) ∧
      (InNP ≠ InNEXP)) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ¬ PNP.SATCertificate.InP PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (∀ L : Word → Bool, PNP.SATCertificate.InP L → PNP.ConstructiveKarpLipton.InPPoly L) ∧
    (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
      ∃ c k : ℕ, ∀ (n1 n2 : ℕ) (φ : PNP.FiniteSearch.Formula (n1 + n2)),
        PNP.ConstructiveKarpLipton.evalPi2 n1 n2 φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : ℕ) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : Word) (hu : u.length = n1),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) :=
  ⟨⟨fun _ _ ht2 ho => sfm78_nondet_time_hierarchy ht2 ho,
    sfm78_np_strict_subset_nexp.1, sfm78_np_strict_subset_nexp.2.1,
    sfm78_np_strict_subset_nexp.2.2⟩,
   ⟨PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
    PNP.ConstructiveKarpLipton.diagonalHardLang_not_inP⟩,
   fun _ h => PNP.ConstructiveKarpLipton.inP_implies_inPPoly h,
   PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2⟩

/-! ## Section 3: Bridge to `PNP.SelfReduciblePSPACE` (Polynomial `NTIME ⊆ NP` & QBF Asymmetry) -/

/-- Every polynomial nondeterministic level `NTIME((n + 2)^k)` (`k ≥ 1`) sits strictly inside
`NP`, and `NP` sits strictly inside `NEXP`. -/
theorem poly_ntime_chain_inside_np (k : ℕ) (hk : 1 ≤ k) :
    (∀ L : Language, InNTIME (fun n => (n + 2) ^ k) L → InNP L) ∧
    (∃ L : Language, InNP L ∧ ¬ InNTIME (fun n => (n + 2) ^ k) L) ∧
    (∃ L : Language, InNEXP L ∧ ¬ InNP L) := by
  obtain ⟨L, hLk1, hnotLk⟩ := (sfm78_poly_hierarchy hk).2
  exact ⟨fun _ hL => ⟨k, hk, hL⟩,
    ⟨L, ⟨k + 1, by omega, hLk1⟩, hnotLk⟩,
    sfm78_np_strict_subset_nexp.2.1⟩

/-- **Bridge 3 (`PNP.SelfReduciblePSPACE`):**
Unites SFM78's polynomial `NTIME` ladder inside `NP ⊊ NEXP` and existential-vs.-universal
witness complementation sharpness with `PNP.SelfReduciblePSPACE`'s `∃`-vs.-`∀` QBF witness
asymmetry (`sat_one_branch_witness`, `universal_one_sided_spoofing_barrier`) and uniform
oracle-QBF non-collapse (`no_uniform_qbf_collapsing_solver`). -/
theorem sfm78_selfReduciblePSPACE_bridge :
    (∀ k : ℕ, 1 ≤ k →
      (∀ L : Language, InNTIME (fun n => (n + 2) ^ k) L → InNP L) ∧
      (∃ L : Language, InNP L ∧ ¬ InNTIME (fun n => (n + 2) ^ k) L)) ∧
    (∀ x : Word, AcceptsIn twoBitBranchProg x 2 ∧ AcceptsIn (.notP twoBitBranchProg) x 3) ∧
    (∀ (qs : List Bool), (∀ q ∈ qs, q = true) →
      ∀ (f : PNP.FiniteSearch.Formula qs.length) (a : PNP.FiniteSearch.Assignment qs.length),
        f.eval a = true → PNP.SelfReduciblePSPACE.evalQBF qs f = true) ∧
    (∀ (qs : List Bool), (∀ q ∈ qs, q = false) →
      ∀ (Q : List (PNP.FiniteSearch.Assignment qs.length)), Q.length < 2 ^ qs.length →
        ∃ s : PNP.FiniteSearch.Assignment qs.length,
          PNP.SelfReduciblePSPACE.evalQBF qs (PNP.SelfReduciblePSPACE.avoidSecret s) = false ∧
          PNP.SelfReduciblePSPACE.evalQBF qs (PNP.SelfReduciblePSPACE.tautFormula qs.length) = true) ∧
    (¬ ∃ e : ℕ, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : ℕ, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) := by
  refine ⟨fun k hk => ⟨(poly_ntime_chain_inside_np k hk).1, (poly_ntime_chain_inside_np k hk).2.1⟩,
    twoBitBranchProg_notP_fails_complement,
    fun qs hq f a ha => PNP.SelfReduciblePSPACE.sat_one_branch_witness qs hq f a ha,
    fun qs hq Q hQ => ?_,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩
  obtain ⟨s, h1, h2, _, _, _⟩ :=
    PNP.SelfReduciblePSPACE.universal_one_sided_spoofing_barrier qs hq Q hQ
  exact ⟨s, h1, h2⟩

/-! ## Section 4: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` (`NTIME ⊆ ATIME ⊆ DSPACE ⊆ PSPACE`) -/

/-- Purely-existential CKS alternating configuration-graph machine simulating a clocked
`NTProg` `p` on input `x` with step/witness budget `T`: configurations `(w, rem)` either
stop early to test `evalOut p x w T == some true` or extend witness prefix `w` by `false`/`true`. -/
def ntprogATM (p : NTProg) (x : Word) (T : ℕ) : PNP.CKSAlternatingTMCore.ATM (Word × ℕ) where
  mode
    | (w, 0) => if evalOut p x w T == some true then .acc else .rej
    | (_, _ + 1) => .exist
  next
    | (_, 0) => []
    | (w, r + 1) => [(w, 0), (w ++ [false], r), (w ++ [true], r)]

/-- `ntprogATM p x T` has zero universal configurations (`IsNondet`). -/
theorem ntprogATM_isNondet (p : NTProg) (x : Word) (T : ℕ) :
    (ntprogATM p x T).IsNondet := by
  intro c
  rcases c with ⟨w, r⟩
  cases r with
  | zero =>
    change (if evalOut p x w T == some true then PNP.CKSAlternatingTMCore.Mode.acc else .rej) ≠ .univ
    split <;> simp
  | succ r' =>
    change PNP.CKSAlternatingTMCore.Mode.exist ≠ .univ
    simp

/-- Every configuration of `ntprogATM p x T` has branching degree at most `3`. -/
theorem ntprogATM_branch_le (p : NTProg) (x : Word) (T : ℕ) (c : Word × ℕ) :
    ((ntprogATM p x T).next c).length ≤ 3 := by
  rcases c with ⟨w, r⟩
  cases r <;> simp [ntprogATM]

/-- Exact simulation invariant of `ntprogATM p x T`: evaluating at depth `r + 1` from `(w, r)`
returns `true` iff some suffix `suf` of length `≤ r` makes `evalOut p x (w ++ suf) T = some true`. -/
theorem ntprogATM_eval_iff (p : NTProg) (x : Word) (T : ℕ) :
    ∀ (r : ℕ) (w : Word),
      (ntprogATM p x T).eval (r + 1) (w, r) = true ↔
        ∃ suf : Word, suf.length ≤ r ∧ evalOut p x (w ++ suf) T = some true := by
  intro r
  induction r with
  | zero =>
    intro w
    simp only [PNP.CKSAlternatingTMCore.ATM.eval, ntprogATM]
    by_cases h : (evalOut p x w T == some true) = true
    · simp only [h, ↓reduceIte, true_iff]
      exact ⟨[], by simp, by simpa [beq_iff_eq] using h⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Bool.false_eq_true, false_iff]
      rintro ⟨suf, hsuf, hout⟩
      have hnil : suf = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      simp only [List.append_nil] at hout
      exact h (beq_iff_eq.mpr hout)
  | succ k ih =>
    intro w
    have hstep : (ntprogATM p x T).eval (k + 1 + 1) (w, k + 1) = true ↔
        (ntprogATM p x T).eval (k + 1) (w, 0) = true ∨
        (ntprogATM p x T).eval (k + 1) (w ++ [false], k) = true ∨
        (ntprogATM p x T).eval (k + 1) (w ++ [true], k) = true := by
      rw [PNP.CKSAlternatingTMCore.ATM.eval_succ_exist (k + 1) rfl]
      simp [ntprogATM]
    have hleaf : (ntprogATM p x T).eval (k + 1) (w, 0) = true ↔ evalOut p x w T = some true := by
      simp only [PNP.CKSAlternatingTMCore.ATM.eval, ntprogATM]
      by_cases h : (evalOut p x w T == some true) = true
      · simp [beq_iff_eq.mp h]
      · simp only [h, Bool.false_eq_true, ↓reduceIte, false_iff]
        intro hout
        exact h (beq_iff_eq.mpr hout)
    rw [hstep, hleaf, ih (w ++ [false]), ih (w ++ [true])]
    constructor
    · rintro (h0 | ⟨suf, hsuf, hout⟩ | ⟨suf, hsuf, hout⟩)
      · exact ⟨[], by simp, by simpa using h0⟩
      · refine ⟨false :: suf, by simp; omega, ?_⟩
        simpa [List.append_assoc] using hout
      · refine ⟨true :: suf, by simp; omega, ?_⟩
        simpa [List.append_assoc] using hout
    · rintro ⟨suf, hsuf, hout⟩
      cases suf with
      | nil => exact Or.inl (by simpa using hout)
      | cons b bs =>
        cases b with
        | false =>
          exact Or.inr (Or.inl ⟨bs, by simp at hsuf; omega, by simpa [List.append_assoc] using hout⟩)
        | true =>
          exact Or.inr (Or.inr ⟨bs, by simp at hsuf; omega, by simpa [List.append_assoc] using hout⟩)

/-- Root equivalence: `(ntprogATM p x T).eval (T + 1) ([], T) = true ↔ AcceptsIn p x T`. -/
theorem ntprogATM_root_iff (p : NTProg) (x : Word) (T : ℕ) :
    (ntprogATM p x T).eval (T + 1) ([], T) = true ↔ AcceptsIn p x T := by
  rw [ntprogATM_eval_iff]
  simp [AcceptsIn, AcceptsWithIn]

/-- Space bound of `ntprogATM p x T`: every configuration `(w, r)` reachable from `([], T)`
satisfies `w.length + r ≤ T`. -/
theorem ntprogATM_spaceBound (p : NTProg) (x : Word) (T : ℕ) :
    (ntprogATM p x T).SpaceBound (fun c => c.1.length + c.2) T ([], T) := by
  have hone : ∀ (c1 c2 : Word × ℕ),
      c2 ∈ (ntprogATM p x T).next c1 → c2.1.length + c2.2 ≤ c1.1.length + c1.2 := by
    rintro ⟨w, r⟩ c2 hmem
    cases r with
    | zero => simp [ntprogATM] at hmem
    | succ r' =>
      simp only [ntprogATM, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl <;> simp <;> omega
  have hstep : ∀ (n : ℕ) (c d : Word × ℕ),
      (ntprogATM p x T).Reach n c d → d.1.length + d.2 ≤ c.1.length + c.2 := by
    intro n c d hr
    induction hr with
    | refl _ => exact Nat.le_refl _
    | step _ hmem _ ih => exact Nat.le_trans ih (hone _ _ hmem)
  intro n d hr
  have hle := hstep n ([], T) d hr
  simpa using hle

/-- **`NTIME(t) ⊆ ATIME(t + 1) ⊆ DSPACE(O(t))` via CKS's Path-Replay Evaluator:**
For every `L ∈ InNTIME t`, there exist `p` and `c > 0` such that on every input `x`, CKS's
path-replay depth-first evaluator `dfsEval (ntprogATM p x (c * t |x|)) ([], c * t |x|)
(c * t |x| + 1) []` decides `L x` exactly while maintaining stack depth `≤ c * t |x| + 1`,
branch indices `< 3`, and configuration size `w.length + r ≤ c * t |x|` across every call. -/
theorem inNTIME_to_cks_dfs_space {t : ℕ → ℕ} {L : Language} (hL : InNTIME t L) :
    ∃ (p : NTProg) (c : ℕ), 0 < c ∧ ∀ x : Word,
      let T := c * t x.length
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (ntprogATM p x T) ([], T) (T + 1) [] = L x ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (ntprogATM p x T) ([], T) (T + 1) [] t' q →
        q.length ≤ T + 1 ∧ (∀ i ∈ q, i < 3) ∧
          ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (ntprogATM p x T) ([], T) q = some d ∧
            d.1.length + d.2 ≤ T := by
  rcases hL with ⟨p, c, hc, hsound, hcomp⟩
  refine ⟨p, c, hc, fun x => ?_⟩
  set T := c * t x.length
  refine ⟨?_, fun t' q hcall => ?_⟩
  · rw [PNP.CKSAlternatingTimeVsSpaceCore.dfsEval_eq_eval]
    apply Bool.eq_iff_iff.mpr
    rw [ntprogATM_root_iff]
    exact inNTIME_acceptsIn_iff hsound hcomp (Nat.le_refl T)
  · exact PNP.CKSAlternatingTimeVsSpaceCore.dfs_calls_bound (ntprogATM p x T)
      ([], T) (fun c => c.1.length + c.2) 3 (T + 1) T
      (ntprogATM_branch_le p x T) (ntprogATM_spaceBound p x T) hcall

/-- **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Connects SFM78's `InNTIME` directly into CKS's alternating machine & path-replay space
simulation (`NTIME(t) ⊆ ATIME(t + 1) ⊆ DSPACE(O(t))`, in particular `NP ⊆ PSPACE` path-replay
depth) alongside `PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations` (`APTIME ⊆ PSPACE`,
`PSPACE ⊆ NPSPACE`, and `APTIME` complement closure). -/
theorem sfm78_cks_aptime_pspace_bridge :
    (∀ (t : ℕ → ℕ) (L : Language), InNTIME t L →
      ∃ (p : NTProg) (c : ℕ), 0 < c ∧ ∀ x : Word,
        let T := c * t x.length
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (ntprogATM p x T) ([], T) (T + 1) [] = L x ∧
        ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (ntprogATM p x T) ([], T) (T + 1) [] t' q →
          q.length ≤ T + 1 ∧ (∀ i ∈ q, i < 3) ∧
            ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (ntprogATM p x T) ([], T) q = some d ∧
              d.1.length + d.2 ≤ T) ∧
    (∀ L : Language, InNP L →
      ∃ (p : NTProg) (c k : ℕ), 0 < c ∧ 1 ≤ k ∧ ∀ x : Word,
        let T := c * (x.length + 2) ^ k
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (ntprogATM p x T) ([], T) (T + 1) [] = L x) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) := by
  refine ⟨fun _ _ hL => inNTIME_to_cks_dfs_space hL,
    fun L hNP => ?_,
    ⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
     PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2⟩⟩
  rcases hNP with ⟨k, hk, hnt⟩
  obtain ⟨p, c, hc, hsim⟩ := inNTIME_to_cks_dfs_space hnt
  exact ⟨p, c, k, hc, hk, fun x => (hsim x).1⟩

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` and Unified SFM78 Atlas -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):**
Unites Seiferas–Fischer–Meyer (1978)'s tight `t₁(n + 1) = o(t₂(n))` nondeterministic time
hierarchy, `NP ⊊ NEXP`, and direct-negation vs. translational-chain sharpness with the clean
constructive conjuncts of `unconditional_constructive_separations_choice_free` (active-variable
SAT equivalence and Shannon `¬ InPPoly diagonalHardLang`) and
`four_barrier_and_escape_route_synthesis` (Peano consistency isolated strictly here and in
`nondet_time_hierarchy_sfm78_atlas`). -/
theorem sfm78_grand_barrier_synthesis_bridge
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) SFM78 tight `t₁(n + 1) = o(t₂(n))` NTIME hierarchy, `NP ⊊ NEXP`, & translational padding:
    ((∀ t1 t2 : ℕ → ℕ, TimeConstructible t2 → TranslationalLittleO t1 t2 →
        ∃ L : Language, InNTIME t2 L ∧ ¬ InNTIME t1 L) ∧
      (∀ k : ℕ, 1 ≤ k →
        ∃ L : Language, InNTIME (fun n => (n + 2) ^ (k + 1)) L ∧
          ¬ InNTIME (fun n => (n + 2) ^ k) L) ∧
      (∃ L : Language, InNEXP L ∧ ¬ InNP L) ∧
      (InNP ≠ InNEXP)) ∧
    -- (2) Direct-negation vs. translational-chain & Borodin gap sharpness:
    ((∀ x : Word, AcceptsIn twoBitBranchProg x 2 ∧ AcceptsIn (.notP twoBitBranchProg) x 3) ∧
      (SameLengthLittleO (fun n => 2 ^ (2 ^ n)) (fun n => 2 ^ (2 ^ n + n)) ∧
        ¬ TranslationalLittleO (fun n => 2 ^ (2 ^ n)) (fun n => 2 ^ (2 ^ n + n))) ∧
      (∃ t_gap : ℕ → ℕ, (∀ n, n + 1 ≤ t_gap n) ∧
        (∀ L : Language, InNTIME t_gap L ↔ InNTIME (fun n => 2 ^ t_gap n) L))) ∧
    -- (3) Choice-free constructive separations (`satActiveVars = sat` & Shannon `¬ InPPoly`):
    ((∀ {n : ℕ} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (4) Four-barrier and escape-route synthesis (relativization, natural proofs, Williams):
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {B S D_bound T_fast : ℕ → ℕ},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have hunc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun _ _ ht2 ho => sfm78_nondet_time_hierarchy ht2 ho,
      fun _ hk => (sfm78_poly_hierarchy hk).2,
      sfm78_np_strict_subset_nexp.2.1,
      sfm78_np_strict_subset_nexp.2.2⟩,
    ⟨twoBitBranchProg_notP_fails_complement,
      ⟨doubleExp_sameLengthLittleO_but_not_translational.1,
       doubleExp_sameLengthLittleO_but_not_translational.2.2⟩,
      sfm78_gap_with_nonconstructible.2.2.1⟩,
    ⟨hunc.1, hunc.2.1⟩,
    ⟨hfour.1.1.1, hfour.1.1.2.1, hfour.2.1.1, hfour.2.2.2.1⟩⟩

/-- **Unified Seiferas–Fischer–Meyer (1978) Nondeterministic Time Hierarchy Atlas
(`nondet_time_hierarchy_sfm78_atlas`):**
Master capstone theorem assembling:
1. Flagship Theorem 1 (`sfm78_nondet_time_hierarchy`): tight `t₁(n + 1) = o(t₂(n))` separation;
2. Flagship Theorem 2 (`sfm78_poly_exp_hierarchies`): all polynomial exponents, linear-to-
   quasilinear / linear-to-`n^{1 + 2^{-d}}`, exponential ladder, `NP ⊊ NEXP`, and translational
   padding `NTIME(f) = NTIME(g) → NTIME(f ∘ p) = NTIME(g ∘ p)`;
3. Sharpness Contrasts (`sfm78_same_bound_collapses`, `sfm78_gap_with_nonconstructible`) and
   all five kernel-checked (`decide`) executable witnesses;
4. All five live public `PNP` bridges (`FiniteAutomata`, `ConstructiveKarpLipton`,
   `SelfReduciblePSPACE`, `CKSAPTimeEqPSPACETheorem`, and `GrandBarrierSynthesis`). -/
theorem nondet_time_hierarchy_sfm78_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Flagship Theorem 1 — Tight SFM78 Nondeterministic Time Hierarchy:
    (∀ t1 t2 : ℕ → ℕ, TimeConstructible t2 → TranslationalLittleO t1 t2 →
      ∃ L : Language, InNTIME t2 L ∧ ¬ InNTIME t1 L) ∧
    -- (2) Flagship Theorem 2 — Polynomial/Exponential Hierarchies, `NP ⊊ NEXP`, & Padding:
    ((∀ k : ℕ, 1 ≤ k →
        ∃ L : Language, InNTIME (fun n => (n + 2) ^ (k + 1)) L ∧
          ¬ InNTIME (fun n => (n + 2) ^ k) L) ∧
      (∀ d : ℕ, ∃ L : Language, InNTIME (fun n => (n + 2) * (iterSqrt d (n + 2) + 1)) L ∧
        ¬ InNTIME (fun n => n + 2) L) ∧
      (∀ L : Language, InNP L → InNEXP L) ∧
      (∃ L : Language, InNEXP L ∧ ¬ InNP L) ∧
      (∀ (f g p : ℕ → ℕ), TimeConstructible p →
        (∀ m, m + 1 ≤ f m) → (∀ m, m + 1 ≤ g m) →
        (∀ L : Language, InNTIME f L ↔ InNTIME g L) →
        (∀ L : Language, InNTIME (fun n => f (p n)) L ↔ InNTIME (fun n => g (p n)) L))) ∧
    -- (3) Sharpness Contrasts & Kernel-Checked (`decide`) Witnesses:
    ((SameLengthLittleO (fun n => 2 ^ (2 ^ n)) (fun n => 2 ^ (2 ^ n + n)) ∧
        ¬ TranslationalLittleO (fun n => 2 ^ (2 ^ n)) (fun n => 2 ^ (2 ^ n + n))) ∧
      (∀ t1 t2 : ℕ → ℕ, TranslationalLittleO t1 t2 →
        (∀ L : Language, InNTIME t1 L ↔ InNTIME t2 L) → ¬ TimeConstructible t2) ∧
      (∀ c0 c1 c2 c3 c4 : Bool,
        ¬ (c0 = c1 ∧ c1 = c2 ∧ c2 = c3 ∧ c3 = c4 ∧ c4 = !c0))) ∧
    -- (4) Bridge 1 (`FiniteAutomata`) + Bridge 4 (`CKS` path-replay space):
    ((∃ L : Language, InNTIME (fun n => (n + 2) ^ 2) L ∧
        ¬ _root_.Language.IsRegular ({x | L x = true} : _root_.Language Bool)) ∧
      (∀ L : Language, InNP L →
        ∃ (p : NTProg) (c k : ℕ), 0 < c ∧ 1 ≤ k ∧ ∀ x : Word,
          let T := c * (x.length + 2) ^ k
          PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (ntprogATM p x T) ([], T) (T + 1) [] = L x)) ∧
    -- (5) Bridge 2 (`ConstructiveKarpLipton`) + Bridge 3 (`SelfReduciblePSPACE`) +
    --     Bridge 5 (`GrandBarrierSynthesis`):
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (¬ ∃ e : ℕ, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : ℕ, ∀ x : Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
      (∀ {B S D_bound T_fast : ℕ → ℕ},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have hpe := sfm78_poly_exp_hierarchies
  have hfa := sfm78_finiteAutomata_bridge
  have hcks := sfm78_cks_aptime_pspace_bridge
  have hgb := sfm78_grand_barrier_synthesis_bridge
  refine ⟨fun _ _ ht2 ho => sfm78_nondet_time_hierarchy ht2 ho,
    ⟨fun k hk => (hpe.1 k hk).2, hpe.2.1.2, hpe.2.2.1.2.1, hpe.2.2.1.2.2.1, hpe.2.2.2⟩,
    ⟨⟨doubleExp_sameLengthLittleO_but_not_translational.1,
      doubleExp_sameLengthLittleO_but_not_translational.2.2⟩,
      sfm78_gap_with_nonconstructible.2.2.2,
      sfm78_witness_band_contradiction_chain⟩,
    ⟨let ⟨L, hL2, _, hnotreg⟩ := hfa.2.2; ⟨L, hL2, hnotreg⟩, hcks.2.1⟩,
    ⟨hgb.2.2.1.2, sfm78_selfReduciblePSPACE_bridge.2.2.2.2, hgb.2.2.2.2.2.2⟩⟩

end PNP.SFM78.Atlas
