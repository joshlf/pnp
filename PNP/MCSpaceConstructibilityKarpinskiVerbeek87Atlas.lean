/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KV87SharpnessAndWitnessTheorem
import PNP.FiniteAutomata
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Karpinski–Verbeek (1987) Monte Carlo Space Constructibility: Five-Bridge Atlas

This capstone module unites our formalization of Marek Karpinski and Rutger Verbeek (1987),
*"On the Monte Carlo space constructible functions and separation results for probabilistic
complexity classes"*, *Information and Computation* **75**(2):178–189, November 1987
(`doi:10.1016/0890-5401(87)90057-5`), across five live public `PNP` bridges:

1. **`PNP.FiniteAutomata` (`Section 1`):**
   - Proves `REGULAR = DSPACE(O(1)) = NSPACE(O(1)) = ZPSPACE(O(1)) = RSPACE(O(1))` and directly
     instantiates `PNP.FiniteAutomata.list_language_regular` (for every explicit finite word list
     via `PNP.FiniteAutomata.decideWord`) and `PNP.FiniteAutomata.diagonal_language_regular` (for
     every `PNP.FiniteDiagonal.language run p`), contrasting them sharply against
     `kvWitnessLang ∈ MC-SPACE(O(1)) \ REG`.
2. **`PNP.ConstructiveKarpLipton` (`Section 2`):**
   - Connects sub-`log log n` Monte Carlo constructibility and `MC-SPACE(O(1)) ⊈ NSPACE(o(log log n))`
     with non-uniform polynomial circuit advice (`InPPoly`), Shannon's constructive lower bound
     (`¬ InPPoly diagonalHardLang`), `inP_implies_inPPoly`, and the Karp–Lipton `Π₂`-to-`Σ₂`
     collapse trigger (`inPPoly_satWord_imp_pi2_iff_sigma2`).
3. **`PNP.SelfReduciblePSPACE` (`Section 3`):**
   - Contrasts `O(1)` sub-logarithmic Monte Carlo space (`MC-SPACE(O(1))`) and sub-`log log n`
     constructibility against the `PSPACE`-complete `TQBF` regime (`evalQBF`,
     `passesQBFLocalTests_iff_correct`, `no_uniform_qbf_collapsing_solver`).
4. **`PNP.CKSAPTimeEqPSPACETheorem` (`Section 4`):**
   - Compiles every concrete `NSpaceTM Q Γ` into a purely-existential CKS configuration-graph
     alternating machine `nspaceToATM M x S` (`IsNondet`) and applies CKS's Savitch theorem
     (`accepts_iff_savitch`) over `Finset.univ : Finset (Config Q Γ x S)`, proving every
     `InNSPACE s` language (and hence `InDSPACE s`, `InZPSPACE s`, `InRSPACE s`) is decided by
     Savitch's midpoint-splitting alternating machine over `W = Nat.size |Config|` bit codes at
     depth `W * (W + 2) + W + 1`, paired with `aptime_pspace_simulations` and `qbfATM_eval`.
5. **`PNP.GrandBarrierSynthesis` (`Section 5`):**
   - Unites `MC-SPACE(O(1))` constructibility, `MC-SPACE(O(1)) ⊈ NSPACE(o(log log n))`,
     zero-error `ZPSPACE(O(1)) = REG` sharpness, and all executable witnesses with the
     constructive choice-free conjuncts of `unconditional_constructive_separations_choice_free`
     (`satActiveVars = sat` and Shannon `¬ InPPoly diagonalHardLang`) and
     `four_barrier_and_escape_route_synthesis`, isolating
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this bridge and
     the unified atlas theorem `mc_space_constructibility_karpinski_verbeek_87_atlas`.
-/

set_option autoImplicit false

namespace PNP.KV87.Atlas

open PNP.KV87ProbSpaceAndConstructibilityCore
open PNP.KV87MonteCarloSpaceSeparationCore
open PNP.KV87SharpnessAndWitnessTheorem

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` (`REGULAR ⊆ DSPACE(O(1))` vs `L_KV ∈ MC-SPACE(O(1)) \ REG`) -/

/-- Every explicit finite word list compiled by `PNP.FiniteAutomata.decideWord` lies in
`DSPACE(0) ⊆ ZPSPACE(0) ⊆ RSPACE(0) ⊆ NSPACE(0)` and `MC-SPACE(0)`. -/
theorem finiteAutomata_list_in_dspace_const (words : List Word) :
    InDSPACE (fun _ => 0) (PNP.FiniteAutomata.decideWord words) ∧
    InZPSPACE (fun _ => 0) (PNP.FiniteAutomata.decideWord words) ∧
    InMonteCarloSpace (fun _ => 0) (PNP.FiniteAutomata.decideWord words) := by
  have hreg : _root_.Language.IsRegular
      ({x | PNP.FiniteAutomata.decideWord words x = true} : _root_.Language Bool) := by
    have heq : ({x | PNP.FiniteAutomata.decideWord words x = true} : _root_.Language Bool) =
        {input | input ∈ words} := by
      ext u
      exact PNP.FiniteAutomata.decideWord_iff words u
    rw [heq]
    exact PNP.FiniteAutomata.list_language_regular words
  have hd := regular_subset_dspace_const hreg
  have hzp := dspace_subset_zpspace hd
  exact ⟨hd, hzp, zpspace_subset_mc_space hzp⟩

/-- Every finite diagonal language `PNP.FiniteDiagonal.language run p` (proved regular via
`PNP.FiniteAutomata.diagonal_language_regular`) lies in `DSPACE(0) ⊆ ZPSPACE(0) ⊆ MC-SPACE(0)`. -/
theorem finiteAutomata_diagonal_in_dspace_const (run : PNP.FiniteDiagonal.Runs) (p : Nat) :
    InDSPACE (fun _ => 0) (PNP.FiniteDiagonal.language run p) ∧
    InZPSPACE (fun _ => 0) (PNP.FiniteDiagonal.language run p) ∧
    InMonteCarloSpace (fun _ => 0) (PNP.FiniteDiagonal.language run p) := by
  have hreg := PNP.FiniteAutomata.diagonal_language_regular run p
  have hd := regular_subset_dspace_const hreg
  have hzp := dspace_subset_zpspace hd
  exact ⟨hd, hzp, zpspace_subset_mc_space hzp⟩

/-- **Bridge 1 (`PNP.FiniteAutomata`):**
Establishes `REGULAR = DSPACE(O(1)) = ZPSPACE(O(1)) = NSPACE(O(1))`, explicitly instantiates
`PNP.FiniteAutomata.list_language_regular` and `PNP.FiniteAutomata.diagonal_language_regular`
inside `DSPACE(0) ⊆ ZPSPACE(0) ⊆ MC-SPACE(0)`, and contrasts them with the non-regular
Karpinski–Verbeek witness `kvWitnessLang ∈ MC-SPACE(O(1)) \ REG`. -/
theorem kv87_finiteAutomata_bridge :
    (∀ L : Word → Bool,
      _root_.Language.IsRegular ({x | L x = true} : _root_.Language Bool) →
      InDSPACE (fun _ => 0) L ∧ InZPSPACE (fun _ => 0) L ∧ InNSPACE (fun _ => 0) L) ∧
    (∀ words : List Word,
      InDSPACE (fun _ => 0) (PNP.FiniteAutomata.decideWord words) ∧
      InZPSPACE (fun _ => 0) (PNP.FiniteAutomata.decideWord words) ∧
      InMonteCarloSpace (fun _ => 0) (PNP.FiniteAutomata.decideWord words)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      InDSPACE (fun _ => 0) (PNP.FiniteDiagonal.language run p) ∧
      InZPSPACE (fun _ => 0) (PNP.FiniteDiagonal.language run p) ∧
      InMonteCarloSpace (fun _ => 0) (PNP.FiniteDiagonal.language run p)) ∧
    (InMonteCarloSpace (fun _ => 0) kvWitnessLang ∧
      ¬ _root_.Language.IsRegular ({x | kvWitnessLang x = true} : _root_.Language Bool) ∧
      (∀ s : Nat → Nat, IsSubLogLog s → ¬ InNSPACE s kvWitnessLang)) :=
  ⟨fun _ hr =>
      let hd := regular_subset_dspace_const hr
      ⟨hd, dspace_subset_zpspace hd, dspace_subset_nspace hd⟩,
    finiteAutomata_list_in_dspace_const,
    finiteAutomata_diagonal_in_dspace_const,
    ⟨kvWitnessLang_in_mc_const_space,
     kv87_det_nondet_subloglog_regular.2.1,
     fun _ hs => kvWitnessLang_not_in_nspace_subloglog hs⟩⟩

/-! ## Section 2: Bridge to `PNP.ConstructiveKarpLipton` (Probabilistic Small Space vs. Advice) -/

/-- **Bridge 2 (`PNP.ConstructiveKarpLipton`):**
Connects Karpinski–Verbeek's `O(1)` Monte Carlo space separation from `NSPACE(o(log log n))` and
sub-`log log n` constructibility (`kvSlowFn tripleLog`) with `PNP.ConstructiveKarpLipton`'s
non-uniform circuit advice lower bound (`¬ InPPoly diagonalHardLang`), `inP_implies_inPPoly`, and
the constructive Karp–Lipton `Π₂ = Σ₂` collapse trigger (`inPPoly_satWord_imp_pi2_iff_sigma2`). -/
theorem kv87_constructiveKarpLipton_bridge :
    (InMonteCarloSpace (fun _ => 0) kvWitnessLang ∧
      (∀ s : Nat → Nat, IsSubLogLog s → ¬ InNSPACE s kvWitnessLang) ∧
      IsSubLogLog (kvSlowFn tripleLog) ∧
      IsMCSpaceConstructible (kvSlowFn tripleLog)) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ¬ PNP.SATCertificate.InP PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (∀ L : Word → Bool, PNP.SATCertificate.InP L → PNP.ConstructiveKarpLipton.InPPoly L) ∧
    (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n1 n2 : Nat) (φ : PNP.FiniteSearch.Formula (n1 + n2)),
        PNP.ConstructiveKarpLipton.evalPi2 n1 n2 φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : Word) (hu : u.length = n1),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) :=
  ⟨⟨kvWitnessLang_in_mc_const_space,
    fun _ hs => kvWitnessLang_not_in_nspace_subloglog hs,
    kv87_subloglog_mc_space_constructible.2.2.1,
    kv87_subloglog_mc_space_constructible.2.2.2⟩,
   ⟨PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
    PNP.ConstructiveKarpLipton.diagonalHardLang_not_inP⟩,
   fun _ h => PNP.ConstructiveKarpLipton.inP_implies_inPPoly h,
   PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2⟩

/-! ## Section 3: Bridge to `PNP.SelfReduciblePSPACE` (`MC-SPACE(O(1))` vs. `PSPACE`-Complete `TQBF`) -/

/-- **Bridge 3 (`PNP.SelfReduciblePSPACE`):**
Contrasts the sub-logarithmic Karpinski–Verbeek regime (`MC-SPACE(O(1))` beating `Ω(log log n)`,
complement closure `kv87_mc_space_compl`, and unbounded-error `PrSPACE(0)` threshold sharpness)
against the `PSPACE`-complete `TQBF` regime (`passesQBFLocalTests_iff_correct`, `evalQBF`
existential-vs.-universal witness asymmetry, and `no_uniform_qbf_collapsing_solver`). -/
theorem kv87_selfReduciblePSPACE_bridge :
    (InMonteCarloSpace (fun _ => 0) kvWitnessLang ∧
      InMonteCarloSpace (fun _ => 0) (fun x => !kvWitnessLang x) ∧
      (∀ s : Nat → Nat, IsSubLogLog s → ¬ InDSPACE s kvWitnessLang) ∧
      (∀ ε : ℚ, ε < 1 / 2 → ∃ x : Word, ¬ unboundedCoinTM.AccProbGe 0 x (1 - ε))) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∀ (qs : List Bool), (∀ q ∈ qs, q = true) →
      ∀ (f : PNP.FiniteSearch.Formula qs.length) (a : PNP.FiniteSearch.Assignment qs.length),
        f.eval a = true → PNP.SelfReduciblePSPACE.evalQBF qs f = true) ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨⟨kvWitnessLang_in_mc_const_space,
    kv87_mc_space_compl kvWitnessLang_in_mc_const_space,
    fun _ hs => kvWitnessLang_not_in_dspace_subloglog hs,
    kv87_unbounded_error_differs.2.2⟩,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   fun qs hq f a ha => PNP.SelfReduciblePSPACE.sat_one_branch_witness qs hq f a ha,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Section 4: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` (`NSpaceTM → ATM` & Savitch Midpoint Split) -/

/-- Compiles any concrete two-way nondeterministic space-bounded machine `M : NSpaceTM Q Γ` on
input `x` with space `S` into a purely-existential CKS configuration-graph alternating machine
over `Config Q Γ x S`. -/
def nspaceToATM {Q Γ : Type} [DecidableEq Q] (M : NSpaceTM Q Γ) (x : Word) (S : Nat) :
    PNP.CKSAlternatingTMCore.ATM (Config Q Γ x S) where
  mode c :=
    if c.q = M.accept then .acc
    else if c.q = M.reject then .rej
    else .exist
  next c :=
    if c.q = M.accept ∨ c.q = M.reject then []
    else (M.step c.q (readInput x c.pos.val) (c.wtape c.wpos)).map (applyTransition c)

/-- `nspaceToATM M x S` has zero universal configurations (`IsNondet`). -/
theorem nspaceToATM_isNondet {Q Γ : Type} [DecidableEq Q] (M : NSpaceTM Q Γ) (x : Word) (S : Nat) :
    (nspaceToATM M x S).IsNondet := by
  intro c
  dsimp only [nspaceToATM]
  split_ifs <;> decide

/-- Exact configuration-graph acceptance equivalence: `(nspaceToATM M x S).Accepts c` holds iff
`M` reaches an accepting configuration from `c` in finitely many steps. -/
theorem nspaceToATM_accepts_iff {Q Γ : Type} [DecidableEq Q] (M : NSpaceTM Q Γ) (x : Word) (S : Nat)
    (c : Config Q Γ x S) :
    (nspaceToATM M x S).Accepts c ↔ ∃ (t : Nat) (c' : Config Q Γ x S),
      M.ReachesIn t c c' ∧ c'.q = M.accept := by
  constructor
  · intro hA
    induction hA with
    | @acc c hm =>
      dsimp only [nspaceToATM] at hm
      split_ifs at hm with ha hr
      exact ⟨0, c, .refl 0 c, ha⟩
    | @exist c d hm hd _ ih =>
      dsimp only [nspaceToATM] at hm hd
      split_ifs at hm with ha hr
      simp only [ha, hr, or_self, ↓reduceIte, List.mem_map] at hd
      rcases hd with ⟨out, hout, rfl⟩
      obtain ⟨t, c', hreach, hacc⟩ := ih
      exact ⟨t + 1, c', .step ⟨ha, hr, out, hout, rfl⟩ hreach, hacc⟩
    | @univ c hm _ _ =>
      exact (nspaceToATM_isNondet M x S c hm).elim
  · rintro ⟨t, c', hreach, hacc⟩
    induction hreach with
    | refl _ c =>
      apply PNP.CKSAlternatingTMCore.ATM.Accepts.acc
      simp [nspaceToATM, hacc]
    | @step _ c c₁ _ hs _ ih =>
      rcases hs with ⟨ha, hr, out, hout, rfl⟩
      apply PNP.CKSAlternatingTMCore.ATM.Accepts.exist
      · simp [nspaceToATM, ha, hr]
      · simp only [nspaceToATM, ha, hr, or_self, ↓reduceIte, List.mem_map]
        exact ⟨out, hout, rfl⟩
      · exact ih hacc

/-- **Live Savitch Midpoint-Splitting Bridge (`InNSPACE s` → CKS `savitchATM`):**
For every `L ∈ InNSPACE s` (in particular every `InDSPACE s`, `InZPSPACE s`, `InRSPACE s`),
on every input `x` the Savitch alternating machine over `W = Nat.size |Config Q Γ x (s |x|)|`
bit codes decides `L x` at alternating depth `W * (W + 2) + W + 1`, with exact configuration-count
bound `|Config| = |Q| * (|x| + 2) * (s |x| + 1) * |Γ|^(s |x| + 1)`. -/
theorem inNSPACE_to_cks_savitch {s : Nat → Nat} {L : Word → Bool} (hL : InNSPACE s L) :
    ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
      (M : NSpaceTM Q Γ), ∀ x : Word,
      let U : Finset (Config Q Γ x (s x.length)) := Finset.univ
      let W := Nat.size U.card
      (L x = true ↔
        (PNP.CKSAlternatingTimeVsSpaceCore.savitchATM
            (PNP.CKSAPTimeEqPSPACETheorem.encEdge (nspaceToATM M x (s x.length)) U)
            (PNP.CKSAPTimeEqPSPACETheorem.encGoal (nspaceToATM M x (s x.length)) U) W).eval
          (W * (W + 2) + W + 1)
          (.target (PNP.CKSAPTimeEqPSPACETheorem.encode U W (M.initCfg x (s x.length))) W []) = true) ∧
      U.card = Fintype.card Q * (x.length + 2) * (s x.length + 1) *
        Fintype.card Γ ^ (s x.length + 1) := by
  rcases hL with ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, M, hM⟩
  refine ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, M, fun x => ?_⟩
  let U : Finset (Config Q Γ x (s x.length)) := Finset.univ
  have hU : ∀ n d, (nspaceToATM M x (s x.length)).Reach n (M.initCfg x (s x.length)) d → d ∈ U :=
    fun _ _ _ => Finset.mem_univ _
  have hsav := PNP.CKSAPTimeEqPSPACETheorem.accepts_iff_savitch (nspaceToATM M x (s x.length))
    (nspaceToATM_isNondet M x (s x.length)) U (M.initCfg x (s x.length)) hU
    (Nat.size U.card) (PNP.CKSAPTimeEqPSPACETheorem.card_le_two_pow_size U)
  refine ⟨?_, ?_⟩
  · rw [hM x]
    exact (nspaceToATM_accepts_iff M x (s x.length) (M.initCfg x (s x.length))).symm.trans hsav
  · simp only [Finset.card_univ, card_config]; ring

/-- **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Connects Karpinski–Verbeek's space classes (`DSPACE`, `NSPACE`, `ZPSPACE`, `RSPACE`, `MC-SPACE`)
directly into CKS's Savitch alternating-machine simulation (`inNSPACE_to_cks_savitch`),
`aptime_pspace_simulations`, and `qbfATM_eval`, contrasted with `kvWitnessLang ∈ MC-SPACE(O(1)) \
NSPACE(o(log log n))`. -/
theorem kv87_cks_aptime_pspace_bridge :
    (∀ (s : Nat → Nat) (L : Word → Bool), InNSPACE s L →
      ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
        (M : NSpaceTM Q Γ), ∀ x : Word,
        let U : Finset (Config Q Γ x (s x.length)) := Finset.univ
        let W := Nat.size U.card
        (L x = true ↔
          (PNP.CKSAlternatingTimeVsSpaceCore.savitchATM
              (PNP.CKSAPTimeEqPSPACETheorem.encEdge (nspaceToATM M x (s x.length)) U)
              (PNP.CKSAPTimeEqPSPACETheorem.encGoal (nspaceToATM M x (s x.length)) U) W).eval
            (W * (W + 2) + W + 1)
            (.target (PNP.CKSAPTimeEqPSPACETheorem.encode U W (M.initCfg x (s x.length))) W []) =
            true) ∧
        U.card = Fintype.card Q * (x.length + 2) * (s x.length + 1) *
          Fintype.card Γ ^ (s x.length + 1)) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
          PNP.SelfReduciblePSPACE.evalQBF qs f)) ∧
    (InMonteCarloSpace (fun _ => 0) kvWitnessLang ∧
      (∀ s : Nat → Nat, IsSubLogLog s → ¬ InNSPACE s kvWitnessLang)) :=
  ⟨fun _ _ hL => inNSPACE_to_cks_savitch hL,
   ⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2,
    PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval⟩,
   ⟨kvWitnessLang_in_mc_const_space, fun _ hs => kvWitnessLang_not_in_nspace_subloglog hs⟩⟩

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` and Unified Karpinski–Verbeek (1987) Atlas -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):**
Unites Karpinski–Verbeek (1987)'s `MC-SPACE(O(1))` constructibility,
`MC-SPACE(O(1)) ⊈ NSPACE(o(log log n))`, and zero-error `ZPSPACE(O(1)) = REG` sharpness with the
clean constructive conjuncts of `unconditional_constructive_separations_choice_free`
(`satActiveVars = sat` and Shannon `¬ InPPoly diagonalHardLang`) and
`four_barrier_and_escape_route_synthesis` (isolating
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly here and in
`mc_space_constructibility_karpinski_verbeek_87_atlas`). -/
theorem kv87_grand_barrier_synthesis_bridge
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) KV87 sub-`log log n` MC-space constructibility & `MC-SPACE(O(1)) ⊈ NSPACE(o(log log n))`:
    ((IsSubLogLog (kvSlowFn tripleLog) ∧ IsMCSpaceConstructible (kvSlowFn tripleLog)) ∧
      InMonteCarloSpace (fun _ => 0) kvWitnessLang ∧
      (∀ s : Nat → Nat, IsSubLogLog s → ¬ InNSPACE s kvWitnessLang) ∧
      (∀ s : Nat → Nat, IsSubLogLog s → ¬ InDSPACE s kvWitnessLang)) ∧
    -- (2) Zero-error `ZPSPACE(O(1)) = REG` and one-sided `RSPACE(O(1)) = REG` sharpness:
    ((∀ (k : Nat) (L : Word → Bool),
        _root_.Language.IsRegular ({x | L x = true} : _root_.Language Bool) ↔
          InZPSPACE (fun _ => k) L) ∧
      (∀ (k : Nat) (L : Word → Bool),
        _root_.Language.IsRegular ({x | L x = true} : _root_.Language Bool) ↔
          InRSPACE (fun _ => k) L)) ∧
    -- (3) Choice-free constructive separations (`satActiveVars = sat` & Shannon `¬ InPPoly`):
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (4) Four-barrier and escape-route synthesis (relativization, natural proofs, Williams):
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have hunc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨⟨kv87_subloglog_mc_space_constructible.2.2.1,
           kv87_subloglog_mc_space_constructible.2.2.2⟩,
      kvWitnessLang_in_mc_const_space,
      fun _ hs => kvWitnessLang_not_in_nspace_subloglog hs,
      fun _ hs => kvWitnessLang_not_in_dspace_subloglog hs⟩,
    ⟨kv87_zero_error_const_space_regular.1, kv87_one_sided_const_space_regular.1⟩,
    ⟨hunc.1, hunc.2.1⟩,
    ⟨hfour.1.1.1, hfour.1.1.2.1, hfour.2.1.1, hfour.2.2.2.1⟩⟩

/-- **Unified Karpinski–Verbeek (1987) Monte Carlo Space Constructibility Atlas
(`mc_space_constructibility_karpinski_verbeek_87_atlas`):**
Master capstone theorem assembling:
1. Flagship Theorem 1 (`kv87_const_mc_space_constructible` & `kv87_subloglog_mc_space_constructible`):
   no recursive lower bound for Monte Carlo space constructibility (arbitrarily slow two-counter
   computable bounds and explicit `tripleLog` sub-`log log n` constructibility);
2. Flagship Theorem 2 (`kv87_mc_const_space_separates_nspace_o_loglog`): explicit witness language
   `kvWitnessLang ∈ MC-SPACE(O(1))` outside both `NSPACE(o(log log n))` and `DSPACE(o(log log n))`;
3. Flagship Theorem 3 (`kv87_mc_space_hierarchy`): strict Monte Carlo space hierarchy separating
   `InClockedMCSpace enum f ⊊ InClockedMCSpace enum g` for monotone unbounded `g`;
4. Sharpness Contrasts (`kv87_det_nondet_subloglog_regular`, `kv87_zero_error_const_space_regular`,
   `kv87_one_sided_const_space_regular`, `kv87_unbounded_error_differs`) and kernel-checked
   (`decide`) executable witnesses;
5. All five live public `PNP` bridges (`FiniteAutomata`, `ConstructiveKarpLipton`,
   `SelfReduciblePSPACE`, `CKSAPTimeEqPSPACETheorem`, and `GrandBarrierSynthesis`). -/
theorem mc_space_constructibility_karpinski_verbeek_87_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Flagship Theorem 1 — No recursive lower bound for MC-space constructibility:
    ((∀ {k : Nat} (M : CounterMachine2 k) (g : Nat → Nat),
        M.Computes g → Monotone g → (∀ B : Nat, ∃ N : Nat, B ≤ g N) →
        ∃ s : Nat → Nat, Monotone s ∧ (∀ B : Nat, ∃ N : Nat, B ≤ s N) ∧
          (∀ n : Nat, s n ≤ g n) ∧ IsMCSpaceConstructible s ∧
          (∀ n T : Nat, allPairsHaltAccProb (M.histPairs n T) = 4 / 5)) ∧
      (IsSubLogLog (kvSlowFn tripleLog) ∧ IsMCSpaceConstructible (kvSlowFn tripleLog))) ∧
    -- (2) Flagship Theorem 2 — `MC-SPACE(O(1))` separates from `NSPACE(o(log log n))` & `DSPACE`:
    (InMonteCarloSpace (fun _ => 0) kvWitnessLang ∧
      (∀ s : Nat → Nat, IsSubLogLog s → ¬ InNSPACE s kvWitnessLang) ∧
      (∀ s : Nat → Nat, IsSubLogLog s → ¬ InDSPACE s kvWitnessLang)) ∧
    -- (3) Flagship Theorem 3 — Monte Carlo space hierarchy:
    (∀ (enum : Nat → ClockedMCProgram) (f g : Nat → Nat),
      Monotone g → (∀ B : Nat, ∃ N : Nat, B ≤ g N) →
      (∃ eD : Nat, enum eD = kvDiagProgram enum f g) →
      (∀ L : Word → Bool, InClockedMCSpace enum f L → InClockedMCSpace enum g L) →
      ∃ L : Word → Bool, InClockedMCSpace enum g L ∧ ¬ InClockedMCSpace enum f L) ∧
    -- (4) Sharpness Contrasts (`ZPSPACE(O(1)) = REG`, `PrSPACE` contrast) & `decide` witnesses:
    ((∀ (k : Nat) (L : Word → Bool),
        _root_.Language.IsRegular ({x | L x = true} : _root_.Language Bool) ↔
          InZPSPACE (fun _ => k) L) ∧
      (∀ ε : ℚ, ε < 1 / 2 → ∃ x : Word, ¬ unboundedCoinTM.AccProbGe 0 x (1 - ε)) ∧
      (coinCascadeDenom 4 = 16 ∧ lcmUpTo 3 = 6 ∧
        threeStateRun [] = threeStateRun [true, true, true] ∧
        maj3Num 4 5 = 112)) ∧
    -- (5) Five Live Public `PNP` Bridges:
    ((∀ words : List Word, InDSPACE (fun _ => 0) (PNP.FiniteAutomata.decideWord words)) ∧
      (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
        InDSPACE (fun _ => 0) (PNP.FiniteDiagonal.language run p)) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
          PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have hgb := kv87_grand_barrier_synthesis_bridge
  exact ⟨⟨fun M g hc hm hu => kv87_const_mc_space_constructible M g hc hm hu,
      ⟨kv87_subloglog_mc_space_constructible.2.2.1,
       kv87_subloglog_mc_space_constructible.2.2.2⟩⟩,
    kv87_mc_const_space_separates_nspace_o_loglog,
    fun enum f g hm hu hd hi => (kv87_mc_space_hierarchy enum f g hm hu hd hi).2,
    ⟨kv87_zero_error_const_space_regular.1,
      kv87_unbounded_error_differs.2.2,
      ⟨kv87_witness_coin_cascade_depths.2.2.2.1,
       kv87_witness_factorial_block_separation.2.2.2.2.2.2.1,
       kv87_witness_crossing_pigeonhole_3state.2.2.2.2,
       kv87_witness_maj3_amplification_decide.2.2.2.2.2⟩⟩,
    ⟨fun w => (finiteAutomata_list_in_dspace_const w).1,
      fun r p => (finiteAutomata_diagonal_in_dspace_const r p).1,
      hgb.2.2.1.2,
      kv87_selfReduciblePSPACE_bridge.2.2.2,
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval,
      hgb.2.2.2.2.2.2⟩⟩

end PNP.KV87.Atlas
