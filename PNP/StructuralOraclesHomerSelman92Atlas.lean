/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license; see LICENSE for details.
-/
import PNP.HS92CryptoNoPKCAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Structural Oracles Atlas: Homer–Selman (1992) and Live Public Complexity Bridges

This atlas file unites the complete formalization of Steven Homer and Alan L. Selman (1992),
*"Oracles for Structural Properties: The Isomorphism Problem and Public-Key Cryptography"*,
*Journal of Computer and System Sciences* **44**(2):287–301 (`doi:10.1016/0022-0000(92)90023-c`;
preliminary SCT '89, pp. 3–11, `doi:10.1109/sct.1989.41809`), with five live public modules of the
complexity-theory formalization:

1. **Bridge 1 (`PNP.FiniteAutomata`):** Compiles any finite-state `DFA Bool Q` via
   `Fintype.equivFin Q` into `OracleWordProg.runDFA` (`dfa_accepts_inP`), proving that every
   regular language lies in `InP A` for every oracle `A`, that disjoint finite word-list languages
   compiled by `PNP.FiniteAutomata.compile` form `P^A`-separable disjoint `NP^A` pairs with
   `O(1)`-state DFA separators, and that `PNP.FiniteAutomata.diagonalDFA` places every finite
   diagonal language in `InP A`.

2. **Bridge 2 (`PNP.ComputablePeanoProof`):** Connects the total primitive-recursive Peano proof
   checker `checkProofPeanoNat` (`checkProofPeanoNat_iff`, `checkProofPeanoNat_primrec`,
   `checkProofPeanoCode_eval`) with relativized disjoint `NP`-proof-pair separability under
   `hs92Oracle`, showing that every pair of disjoint polynomially verifiable proof-existence
   languages is `P^{hs92Oracle}`-separable.

3. **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Specializes the bounded-alternation machine
   `sigmaATM` to `K = 2` (`∃ u, ∀ v`, at most `1` alternation) and connects `qbfATM_eval`
   (`TQBF ∈ ATIME(n)`) and `aptime_pspace_simulations` (`APTIME = PSPACE`) with Homer–Selman's
   relativized `EXP^{hs92Oracle} = Σ_2^{P,hs92Oracle}` collapse and `Σ_2^{P,hs92Oracle}`-complete
   `P^{hs92Oracle}`-isomorphism.

4. **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Defines a recursively tagged padded `QBF` language
   `paddedQBF` built over `PNP.SelfReduciblePSPACE.qbfWord`, proves `IsPaddable A paddedQBF` for
   every oracle `A` together with a linear-time many-one embedding from `qbfWord`, and unites
   self-reducible `QBF` local Bellman testing (`passesQBFLocalTests_iff_correct`) and canonical
   encoding (`encodeQBF_injective`) with Berman–Hartmanis `p`-isomorphism.

5. **Bridge 5 (`PNP.GrandBarrierSynthesis`) and Unified Grand Atlas
   (`homer_selman_1992_grand_atlas`):** Isolates `[FFL.Entailment.Consistent Peano]` strictly to
   this final bridge and the grand atlas theorem, uniting Homer–Selman's simultaneous
   `P^A ≠ NP^A` + `Σ_2^{P,A}`-isomorphism + no-PKC oracle and its `upSepOracle` sharpness witness
   with the constructive circuit-separation core (`satActiveVars = sat` and
   `¬ InPPoly diagonalHardLang`) and `four_barrier_and_escape_route_synthesis`.
-/

namespace PNP.HS92

/-! ## Bridge 1: `PNP.FiniteAutomata` — Regular Languages as `O(1)`-State `P^A`-Separators -/

-- Helper: `getD` on `(List.finRange n).map f` at an in-bounds index `i < n`.
private theorem getD_map_finRange {α : Type} (n : Nat) (f : Fin n → α) (d : α) (i : Nat)
    (hi : i < n) : ((List.finRange n).map f).getD i d = f ⟨i, hi⟩ := by
  have hlen : i < ((List.finRange n).map f).length := by simp [hi]
  rw [List.getD_eq_getElem _ _ hlen, List.getElem_map, List.getElem_finRange]
  rfl

-- Helper: `runDFALoop` over the compiled transition tables tracks `DFA.evalFrom` exactly.
private theorem runDFALoop_compiled_dfa {Q : Type} [Fintype Q] (M : DFA Bool Q)
    (e : Q ≃ Fin (Fintype.card Q)) (q : Q) (w : Word) :
    let n := Fintype.card Q
    let tf := (List.finRange n).map (fun i => (e (M.step (e.symm i) false)).val)
    let tt := (List.finRange n).map (fun i => (e (M.step (e.symm i) true)).val)
    runDFALoop tf tt (e q).val w = (e (M.evalFrom q w)).val := by
  induction w generalizing q with
  | nil => simp [runDFALoop, DFA.evalFrom]
  | cons b bs ih =>
    cases b
    · simp only [runDFALoop, DFA.evalFrom_cons]
      have hstep : ((List.finRange (Fintype.card Q)).map
          (fun i => (e (M.step (e.symm i) false)).val)).getD (e q).val 0 =
          (e (M.step q false)).val := by
        rw [getD_map_finRange (Fintype.card Q) _ 0 (e q).val (e q).isLt]
        simp
      rw [hstep]
      exact ih (M.step q false)
    · simp only [runDFALoop, DFA.evalFrom_cons]
      have hstep : ((List.finRange (Fintype.card Q)).map
          (fun i => (e (M.step (e.symm i) true)).val)).getD (e q).val 0 =
          (e (M.step q true)).val := by
        rw [getD_map_finRange (Fintype.card Q) _ 0 (e q).val (e q).isLt]
        simp
      rw [hstep]
      exact ih (M.step q true)

/-- **Bridge 1A (Regular Languages Lie in `InP A` for Every Oracle `A`):**
Every finite-state `DFA Bool Q` compiles via `Fintype.equivFin Q` into a single `OracleWordProg.runDFA`
instruction deciding `w ∈ M.accepts` in linear time `|w| + 1` with zero oracle queries. -/
theorem dfa_accepts_inP (A : Oracle) {Q : Type} [Fintype Q] (M : DFA Bool Q)
    [DecidablePred (· ∈ M.accept)] :
    InP A (fun w => decide (M.eval w ∈ M.accept)) := by
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let n := Fintype.card Q
  let start := (e M.start).val
  let acc := (List.finRange n).map (fun i => decide (e.symm i ∈ M.accept))
  let tf := (List.finRange n).map (fun i => (e (M.step (e.symm i) false)).val)
  let tt := (List.finRange n).map (fun i => (e (M.step (e.symm i) true)).val)
  refine ⟨OracleWordProg.runDFA start acc tf tt, 0, 1, fun w => ?_⟩
  have hle : w.length + 1 ≤ polyBound 0 1 w.length := by unfold polyBound; simp
  simp only [runProg, hle, ↓reduceIte]
  have hloop := runDFALoop_compiled_dfa M e M.start w
  dsimp only [start, tf, tt] at hloop ⊢
  rw [hloop]
  have hget := getD_map_finRange n (fun i => decide (e.symm i ∈ M.accept)) false
    (e (M.evalFrom M.start w)).val (e (M.evalFrom M.start w)).isLt
  dsimp only [acc]
  rw [hget]
  simp only [Fin.eta, Equiv.symm_apply_apply]
  rfl

/-- **Bridge 1B (Compiled Finite Word-List Languages and `O(1)`-State `P^A`-Separators):**
For every oracle `A` and finite word lists `ws₁, ws₂ : List Word`, `PNP.FiniteAutomata.decideWord`
belongs to `InP A`; whenever `ws₁` and `ws₂` are disjoint, `(decideWord ws₁, decideWord ws₂)` is
a `DisjointNPPair A` separated in `P^A` by the compiled finite-state automaton `compile ws₁`. -/
theorem bridge_finiteAutomata_regular_separators (A : Oracle) (ws₁ ws₂ : List Word)
    (hdisj : ∀ w : Word, ¬ (w ∈ ws₁ ∧ w ∈ ws₂)) :
    InP A (PNP.FiniteAutomata.decideWord ws₁) ∧
    DisjointNPPair A (PNP.FiniteAutomata.decideWord ws₁) (PNP.FiniteAutomata.decideWord ws₂) ∧
    IsPSeparator A (PNP.FiniteAutomata.decideWord ws₁) (PNP.FiniteAutomata.decideWord ws₂)
      (PNP.FiniteAutomata.decideWord ws₁) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat), InP A (PNP.FiniteDiagonal.language run p)) := by
  have hdecInP : ∀ ws : List Word, InP A (PNP.FiniteAutomata.decideWord ws) := by
    intro ws
    classical
    have hdfa := dfa_accepts_inP A (PNP.FiniteAutomata.compile ws)
    refine inP_of_eq hdfa (fun w => ?_)
    by_cases hw : w ∈ ws
    · have h1 : (PNP.FiniteAutomata.compile ws).eval w ∈ (PNP.FiniteAutomata.compile ws).accept :=
        (PNP.FiniteAutomata.compile_accepts ws w).mpr hw
      have h2 : PNP.FiniteAutomata.decideWord ws w = true :=
        (PNP.FiniteAutomata.decideWord_iff ws w).mpr hw
      simp [h1, h2]
    · have h1 : (PNP.FiniteAutomata.compile ws).eval w ∉ (PNP.FiniteAutomata.compile ws).accept :=
        fun h => hw ((PNP.FiniteAutomata.compile_accepts ws w).mp h)
      have h2 : PNP.FiniteAutomata.decideWord ws w = false := by
        cases h : PNP.FiniteAutomata.decideWord ws w
        · rfl
        · exact absurd ((PNP.FiniteAutomata.decideWord_iff ws w).mp h) hw
      simp [h1, h2]
  have h1 := hdecInP ws₁
  have h2 := hdecInP ws₂
  have hDisjPair : DisjointNPPair A (PNP.FiniteAutomata.decideWord ws₁)
      (PNP.FiniteAutomata.decideWord ws₂) := by
    refine ⟨inP_subset_inNP h1, inP_subset_inNP h2, ?_⟩
    rintro w ⟨hw1, hw2⟩
    exact hdisj w ⟨(PNP.FiniteAutomata.decideWord_iff ws₁ w).mp hw1,
      (PNP.FiniteAutomata.decideWord_iff ws₂ w).mp hw2⟩
  have hSep : IsPSeparator A (PNP.FiniteAutomata.decideWord ws₁)
      (PNP.FiniteAutomata.decideWord ws₂) (PNP.FiniteAutomata.decideWord ws₁) := by
    refine ⟨h1, fun _ hw => hw, fun w hw2 => ?_⟩
    cases h : PNP.FiniteAutomata.decideWord ws₁ w
    · rfl
    · exact absurd ⟨h, hw2⟩ (hDisjPair.2.2 w)
  have hDiag : ∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      InP A (PNP.FiniteDiagonal.language run p) := by
    intro run p
    classical
    have hdfa := dfa_accepts_inP A (PNP.FiniteAutomata.diagonalDFA run p)
    refine inP_of_eq hdfa (fun w => ?_)
    by_cases hw : PNP.FiniteDiagonal.language run p w = true
    · have h1' : (PNP.FiniteAutomata.diagonalDFA run p).eval w ∈
          (PNP.FiniteAutomata.diagonalDFA run p).accept :=
        (PNP.FiniteAutomata.diagonalDFA_accepts run p w).mpr hw
      simp [h1', hw]
    · have hwf : PNP.FiniteDiagonal.language run p w = false := by
        cases h : PNP.FiniteDiagonal.language run p w <;> simp_all
      have h1' : (PNP.FiniteAutomata.diagonalDFA run p).eval w ∉
          (PNP.FiniteAutomata.diagonalDFA run p).accept := fun h =>
        hw ((PNP.FiniteAutomata.diagonalDFA_accepts run p w).mp h)
      simp [h1', hwf]
  exact ⟨h1, hDisjPair, hSep, hDiag⟩

/-! ## Bridge 2: `PNP.ComputablePeanoProof` — Peano Proof Checking & Disjoint `NP` Proof Pairs -/

/-- Language of sentences admitting a bounded-length witness accepted by a `P^A`-verifiable proof
checker `V` within polynomial length bound `polyBound cw dw |x|`. -/
noncomputable def boundedProofLang (V : Word → Bool) (cw dw : Nat) (x : Word) : Bool := by
  classical
  exact decide (∃ w : Word, w.length ≤ polyBound cw dw x.length ∧ V (pairWord x w) = true)

/-- Any `P^A`-verifiable bounded proof-existence language lies in `NP^A`. -/
theorem boundedProofLang_inNP {A : Oracle} {V : Word → Bool} {cw dw : Nat} (hV : InP A V) :
    InNP A (boundedProofLang V cw dw) := by
  refine ⟨V, cw, dw, hV, fun x => ?_⟩
  classical
  unfold boundedProofLang
  simp only [decide_eq_true_eq]

/-- **Bridge 2 (`PNP.ComputablePeanoProof` & Homer–Selman Disjoint Proof-Pair Separability):**
Unites the total primitive-recursive Peano proof checker `checkProofPeanoNat` (and its compiled
`Partrec.Code` evaluator `checkProofPeanoCode`) with Homer–Selman's theorem that relative to
`hs92Oracle`, every pair of disjoint `P^{hs92Oracle}`-verifiable bounded proof-existence languages
is `P^{hs92Oracle}`-separable. -/
theorem bridge_computablePeanoProof_and_hs92_separability :
    Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
    (∀ d φ : Nat,
      (PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
          FFL.FirstOrder.Arithmetic.Peano d φ) ∧
      PNP.ComputablePeanoProof.checkProofPeanoCode.eval (Nat.pair d φ) =
        Part.some (PNP.ComputablePeanoProof.checkProofPeanoNat d φ).toNat) ∧
    (∀ (V₁ V₂ : Word → Bool) (c1 d1 c2 d2 : Nat),
      InP hs92Oracle V₁ → InP hs92Oracle V₂ →
      (∀ x : Word, ¬ (boundedProofLang V₁ c1 d1 x = true ∧
        boundedProofLang V₂ c2 d2 x = true)) →
      IsPSeparable hs92Oracle (boundedProofLang V₁ c1 d1) (boundedProofLang V₂ c2 d2)) := by
  refine ⟨PNP.ComputablePeanoProof.checkProofPeanoNat_primrec, fun d φ =>
    ⟨PNP.ComputablePeanoProof.checkProofPeanoNat_iff d φ,
      PNP.ComputablePeanoProof.checkProofPeanoCode_eval d φ⟩, ?_⟩
  intro V₁ V₂ c1 d1 c2 d2 hV1 hV2 hDisj
  exact hs92_no_pInseparable_disjoint_np_pairs
    (boundedProofLang V₁ c1 d1) (boundedProofLang V₂ c2 d2)
    ⟨boundedProofLang_inNP hV1, boundedProofLang_inNP hV2, hDisj⟩

/-! ## Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` — Bounded Alternation `Σ_2` and `EXP = Σ_2^P` -/

/-- Exact 2-block existential-universal characterization of `sigmaATM` at depth `2 * (m + 1)`. -/
theorem sigmaATM_two_block_iff_exists_forall (m : Nat) (V : List Word → Bool) (x : Word) :
    (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V).eval (2 * (m + 1)) ⟨2, true, [x], []⟩ = true ↔
    ∃ u : Word, u.length = m ∧ ∀ v : Word, v.length = m → V [x, u, v] = true := by
  rw [PNP.CKSAPTimeEqPSPACETheorem.sigmaATM_eval m V 2 true [x]]
  simp [PNP.CKSAPTimeEqPSPACETheorem.QPred]

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem` & `Σ_2^{P,hs92Oracle}` Collapse/Isomorphism):**
Unites Chandra–Kozen–Stockmeyer's alternating-time `TQBF` evaluator (`qbfATM_eval`), two-way
`APTIME = PSPACE` simulation (`aptime_pspace_simulations`), and `K = 2` bounded-alternation
machine (`sigmaATM_two_block_iff_exists_forall` and `sigmaATM_levels`) with Homer–Selman's
relativized collapse `EXP^{hs92Oracle} = Σ_2^{P,hs92Oracle}` and `P^{hs92Oracle}`-isomorphism of
all `Σ_2^{P,hs92Oracle}`-complete sets. -/
theorem bridge_cks_aptime_sigma2_and_hs92_collapse :
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
        PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∀ (m : Nat) (V : List Word → Bool) (x : Word),
      (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V).eval (2 * (m + 1)) ⟨2, true, [x], []⟩ = true ↔
        ∃ u : Word, u.length = m ∧ ∀ v : Word, v.length = m → V [x, u, v] = true) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    (∀ L : Word → Bool, InEXP hs92Oracle L ↔ InSigma2 hs92Oracle L) ∧
    (∀ L₁ L₂ : Word → Bool, IsSigma2Complete hs92Oracle L₁ → IsSigma2Complete hs92Oracle L₂ →
      PIsomorphic hs92Oracle L₁ L₂) := by
  exact ⟨PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval,
    sigmaATM_two_block_iff_exists_forall,
    ⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
      PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2⟩,
    hs92_EXP_eq_Sigma2,
    fun _ _ h1 h2 => hs92_all_sigma2_complete_pIsomorphic h1 h2⟩

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` — Self-Reducible `QBF` Padding & Berman–Hartmanis -/

-- Helper: first component of `unpairWord` is strictly shorter than the paired word.
private theorem unpairWord_fst_len_lt {z x y : Word} (h : unpairWord z = some (x, y)) :
    x.length < z.length := by
  have hz := unpairWord_sound h
  rw [hz, pairWord_length]
  omega

/-- Recursively strips `true`-tagged `pairWord` padding shells from a padded `QBF` word, returning
the underlying raw word once the unpadded `false`-tag is reached. -/
def stripQBFPad (w : Word) : Word :=
  match w with
  | [] => []
  | false :: rest => rest
  | true :: rest =>
    match h : unpairWord rest with
    | none => []
    | some (x, _) =>
      have _ : x.length < (true :: rest).length :=
        Nat.lt_trans (unpairWord_fst_len_lt h) (Nat.lt_succ_self rest.length)
      stripQBFPad x
termination_by w.length
decreasing_by
  exact Nat.lt_trans (unpairWord_fst_len_lt h) (Nat.lt_succ_self rest.length)

/-- Recursively padded `QBF` language over `PNP.SelfReduciblePSPACE.qbfWord`. -/
def paddedQBF (w : Word) : Bool :=
  PNP.SelfReduciblePSPACE.qbfWord (stripQBFPad w)

/-- Unpadded `false`-tagged words evaluate directly to `PNP.SelfReduciblePSPACE.qbfWord`. -/
@[simp] theorem paddedQBF_false (x : Word) :
    paddedQBF (false :: x) = PNP.SelfReduciblePSPACE.qbfWord x := by
  simp [paddedQBF, stripQBFPad]

/-- Stripping a `true`-tagged `pairWord x y` shell preserves `stripQBFPad`. -/
@[simp] theorem stripQBFPad_true_pairWord (x y : Word) :
    stripQBFPad (true :: pairWord x y) = stripQBFPad x := by
  rw [stripQBFPad]
  split
  · rename_i h; rw [unpairWord_pairWord] at h; cases h
  · rename_i x' y' h; rw [unpairWord_pairWord] at h; cases h; rfl

/-- `paddedQBF` is Berman–Hartmanis `P^A`-paddable relative to every oracle `A`. -/
theorem paddedQBF_isPaddable (A : Oracle) : IsPaddable A paddedQBF := by
  refine ⟨fun z => true :: z, fun z => z.tail, inFP_consBit A true, inFP_tail A, ?_, ?_, ?_⟩
  · intro x y; rfl
  · intro x y; rw [List.length_cons, pairWord_length]; omega
  · intro x y; simp [paddedQBF]

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE` & Berman–Hartmanis `p`-Isomorphism):**
Unites self-reducible `QBF` local Bellman testing (`passesQBFLocalTests_iff_correct`), injective
canonical encoding (`encodeQBF_injective`), and fast evaluation (`qbfWordFast_eq_qbfWord`) with
`paddedQBF_isPaddable`, the polynomial-time reduction `qbfWord ≤_m^{P,A} paddedQBF`, and
Berman–Hartmanis `p`-isomorphism (`paddable_interRed_implies_pIsomorphic`). -/
theorem bridge_selfReduciblePSPACE_padding_and_iso (A : Oracle) :
    IsPaddable A paddedQBF ∧
    PolyManyOneRed A PNP.SelfReduciblePSPACE.qbfWord paddedQBF ∧
    (∀ (L : Word → Bool), IsPaddable A L →
      PolyManyOneRed A L paddedQBF → PolyManyOneRed A paddedQBF L →
      PIsomorphic A L paddedQBF) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∀ xs : Word, PNP.SelfReduciblePSPACE.qbfWordFast xs = PNP.SelfReduciblePSPACE.qbfWord xs) := by
  refine ⟨paddedQBF_isPaddable A,
    ⟨fun x => false :: x, inFP_consBit A false, fun x => (paddedQBF_false x).symm⟩,
    fun L hPadL h1 h2 => paddable_interRed_implies_pIsomorphic h1 h2 hPadL (paddedQBF_isPaddable A),
    PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.qbfWordFast_eq_qbfWord⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` & Unified Homer–Selman (1992) Grand Atlas -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis` — Choice-Free Separations & Four-Barrier Synthesis):**
Unites the constructive circuit-separation core (`satActiveVars = sat` and
`¬ InPPoly diagonalHardLang`) and `four_barrier_and_escape_route_synthesis` (under
`[FFL.Entailment.Consistent Peano]`) with Homer–Selman's simultaneous `P^A ≠ NP^A` +
`Σ_2^{P,A}`-isomorphism + no-PKC oracle and its `upSepOracle` sharpness witness. -/
theorem bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Constructive active-variable SAT equivalence & Shannon non-uniform lower bound:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (2) Relativization counterexample & Peano unprovability from four-barrier synthesis:
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
    -- (3) Homer–Selman (1992) unified oracle + Grollmann–Selman no-PKC + sharpness contrast:
    ((∃ L : Word → Bool, InNP hs92Oracle L ∧ ¬ InP hs92Oracle L) ∧
      NoPInseparableDisjointNPPairs hs92Oracle ∧
      ¬ HasSecurePKC hs92Oracle ∧
      (∀ L₁ L₂ : Word → Bool, IsSigma2Complete hs92Oracle L₁ → IsSigma2Complete hs92Oracle L₂ →
        PIsomorphic hs92Oracle L₁ L₂) ∧
      (hs92Oracle ≠ upSepOracle ∧ HasSecurePKC upSepOracle)) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have hsh := hs92_vs_upSep_sharpness
  exact ⟨⟨hcf.1, hcf.2.1⟩,
    ⟨hfb.1.1.1, hfb.1.1.2.2.2.2.2.2⟩,
    ⟨⟨diagLang hs92Oracle, hs92_P_ne_NP⟩, hs92_no_pInseparable_disjoint_np_pairs,
      noInsep_implies_no_secure_pkc hs92_no_pInseparable_disjoint_np_pairs,
      fun _ _ h1 h2 => hs92_all_sigma2_complete_pIsomorphic h1 h2,
      ⟨hsh.1, hsh.2.2.2.2.2⟩⟩⟩

/-- **Unified Homer–Selman (1992) Grand Atlas Theorem:**
Master theorem combining all core results of Homer and Selman (1992), the bi-directional
Grollmann–Selman public-key cryptography equivalence, the `upSepOracle` relativization sharpness
separation, and all five live public complexity-theory bridges (`FiniteAutomata`,
`ComputablePeanoProof`, `CKSAPTimeEqPSPACETheorem`, `SelfReduciblePSPACE`, and
`GrandBarrierSynthesis`). -/
theorem homer_selman_1992_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Homer–Selman Unified Oracle (`P ≠ NP`, no inseparable `NP` pairs, `EXP = Σ_2^P`,
    --     `NP ∩ coNP = P`, `UP = P`, all `Σ_2^P`-complete sets `P`-isomorphic, `NP`-complete
    --     closed under disjoint union):
    ((InNP hs92Oracle (diagLang hs92Oracle) ∧ ¬ InP hs92Oracle (diagLang hs92Oracle)) ∧
      NoPInseparableDisjointNPPairs hs92Oracle ∧
      (∀ L : Word → Bool, InEXP hs92Oracle L ↔ InSigma2 hs92Oracle L) ∧
      (∀ L : Word → Bool, InNP hs92Oracle L → InCoNP hs92Oracle L → InP hs92Oracle L) ∧
      (∀ L : Word → Bool, InUP hs92Oracle L → InP hs92Oracle L) ∧
      (∀ L₁ L₂ : Word → Bool, IsSigma2Complete hs92Oracle L₁ → IsSigma2Complete hs92Oracle L₂ →
        PIsomorphic hs92Oracle L₁ L₂) ∧
      (∀ A₁ A₂ : Word → Bool, DisjointNPPair hs92Oracle A₁ A₂ →
        IsNPComplete hs92Oracle A₁ → IsNPComplete hs92Oracle (fun x => A₁ x || A₂ x))) ∧
    -- (2) Bi-directional Grollmann–Selman PKC equivalence, no-PKC collapse, and `upSepOracle`
    --     sharpness separation:
    ((∀ A : Oracle, HasSecurePKC A ↔
        ∃ L₁ L₂ : Word → Bool, DisjointNPPair A L₁ L₂ ∧ ¬ IsPSeparable A L₁ L₂) ∧
      ¬ HasSecurePKC hs92Oracle ∧
      (hs92Oracle ≠ upSepOracle ∧
        (∃ L : Word → Bool, InUP upSepOracle L ∧ ¬ InP upSepOracle L) ∧
        HasSecurePKC upSepOracle)) ∧
    -- (3) Five live public bridges (`FiniteAutomata`, `ComputablePeanoProof`,
    --     `CKSAPTimeEqPSPACETheorem`, `SelfReduciblePSPACE`, `GrandBarrierSynthesis`):
    ((∀ (A : Oracle) (ws : List Word), InP A (PNP.FiniteAutomata.decideWord ws)) ∧
      Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
          PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
      (∀ A : Oracle, IsPaddable A paddedQBF) ∧
      (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
        (FFL.FirstOrder.Arithmetic.Peano ⊬
          PNP.OracleCounterexample.counterexampleWordwiseEqBstar))) := by
  have hsh := hs92_vs_upSep_sharpness
  have hB5 := bridge_grand_barrier_synthesis
  refine ⟨⟨hs92_P_ne_NP, hs92_no_pInseparable_disjoint_np_pairs, hs92_EXP_eq_Sigma2,
      hs92_np_inter_conp_eq_p, hs92_up_eq_p,
      fun _ _ h1 h2 => hs92_all_sigma2_complete_pIsomorphic h1 h2,
      fun _ _ hd hc => hs92_npComplete_closed_disjoint_union hd hc⟩,
    ⟨hasSecurePKC_iff_exists_pInseparable_disjoint_np_pair,
      hsh.2.1.2.2.2,
      ⟨hsh.1, hsh.2.2.2.1, hsh.2.2.2.2.2⟩⟩,
    ⟨fun A ws => (bridge_finiteAutomata_regular_separators A ws [] (by simp)).1,
      PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval,
      paddedQBF_isPaddable,
      ⟨hB5.1.2, hB5.2.1.2⟩⟩⟩

end PNP.HS92
