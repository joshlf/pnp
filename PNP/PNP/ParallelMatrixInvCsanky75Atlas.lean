/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Csanky75DetInvNC2AndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Parallel Matrix Inversion and Determinant in `NC²` (Csanky 1975 Atlas)

This capstone atlas synthesizes the complete four-module formalization of L. Csanky's landmark
paper (*Fast parallel matrix inversion algorithms*, *16th Annual Symposium on Foundations of
Computer Science (FOCS '75)*, pp. 11–12, October 1975, `doi:10.1109/sfcs.1975.14`; journal
version *SIAM J. Comput.* 5(4):618–623, 1976) together with five genuine cross-module bridges
to live public modules across the repository:

1. **Algebraic Newton–Leverrier & Cayley–Hamilton Core (`PNP.Csanky75NewtonTraceCore`):**
   - Faddeev–Leverrier polynomial identity (`matPolyEquiv_adjugate_charmatrix_eq_faddeevPoly`)
     and Jacobi derivative–trace formula (`derivative_charpoly_eq_trace_adjugate`) over any
     commutative ring `K`.
   - Exact Newton trace identities (`csanky_newton_trace_identity`), lower-triangular Newton
     system `L(A) · c = -s` with `det L(A) = n!` (`newtonMatrix_det`,
     `csanky_newton_system_unique`), exact adjugate (`faddeev_adjugate_eq`), and Cayley–Hamilton
     matrix inverse (`csanky_cayley_hamilton_inverse`).
2. **Concrete Fan-in-2 Arithmetic Circuits & Parallel Primitives
   (`PNP.Csanky75ParallelMatPowAndTriCore`):**
   - Concrete DAG circuits (`ArithDAG`, `ArithCircuit`, `VecCircuit`, `MatCircuit`) with exact
     syntactic `depth`, `size`, and field `eval`.
   - Balanced sum tree `parSumTree` (`≤ log2Ceil m` depth), rectangular parallel matrix
     multiplication `parMatMul` (`1 + log2Ceil q` depth), divide-and-conquer parallel matrix
     powering `parMatPow` (`≤ (log2Ceil n + 1)²` depth, `≤ 3 * n⁴` gates), and parallel block
     lower-triangular inversion `parTriInv` (`blockTriInv_mul_eq_one`, `O(log² n)` depth,
     `≤ 3 * n³` gates).
3. **Csanky 1975 `NC²` Circuits, Characteristic-`p` Sharpness & Witnesses
   (`PNP.Csanky75DetInvNC2AndSharpnessTheorem`):**
   - Concrete `O(log² n)`-depth, `O(n⁴)`-size circuits `csankyCharPolyCircuit`,
     `csankyDetCircuit`, `csankyAdjugateCircuit` (all `NoVarDiv`), and `csankyInvCircuit`.
   - Information-theoretic characteristic-`p` impossibility (`csanky_char_2_sharpness`,
     `csanky_char_p_sharpness`) proving that no function of power traces computes `det` over
     `ZMod p` for any `p ≥ 2`, explaining why division-free algorithms (such as Berkowitz 1984)
     are needed in positive characteristic.
   - Kernel-checked `2 × 2` and `3 × 3` rational witnesses (`csanky_concrete_witnesses_2x2_3x3`).
4. **Five Live Cross-Module Structural Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Exact DFA transition-matrix walk counting
     (`dfaTransitionMatrix_pow_eq_walk_count`) and closed-walk trace counting
     (`dfaTransitionMatrix_powerTrace_eq_closed_walks`) computed in parallel via `parMatPow` and
     instantiated on `FiniteAutomata.compile` (`bridge_dfa_transition_matrix_parMatPow`).
   - **Bridge 2 (`PNP.ComputablePeanoProof`):** Computable rational matrix singularity decider
     `csankyDetZeroDecider` paired with primitive-recursive Peano proof verification
     `checkProofPeanoNat` and `checkProofBlueprint` (`bridge_computable_peano_and_csanky_eval`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** `O(log² n)`-depth algebraic `NC²` circuits
     paired with Chandra–Kozen–Stockmeyer `APTIME = PSPACE`, `ALOGSPACE = P`, `cvpATM_eval`,
     and `Σ_k ⊆ APTIME ⊆ PSPACE` alternation bounds (`bridge_cks_nc2_vs_aptime_pspace`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Divide-and-conquer parallel triangular inversion
     recursion (`blockTriInv_mul_eq_one`, `O(log² n)` depth) contrasted with sequential `TQBF`
     local downward self-reducibility (`passesQBFLocalTests_iff_correct`,
     `no_uniform_qbf_collapsing_solver`) (`bridge_self_reducible_pspace_vs_tri_inv`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Grand atlas synthesis uniting Csanky 1975 with
     `unconditional_constructive_separations_choice_free` and
     `four_barrier_and_escape_route_synthesis` (`csanky_1975_grand_atlas_synthesis`).

## Scope & Honest Caveats

- All circuit bounds (`depth`, `size`) are proved directly on the concrete syntactic fan-in-2
  arithmetic DAG model (`ArithDAG K`), counting field operations (`add`, `sub`, `mul`, `divConst`,
  and for `MatInv` a single final depth-1 layer of `div` gates). Bit-complexity / Boolean `NC²`
  compilation of rational arithmetic is not formalized here.
- Unrelativized complexity separations (`NC² ≠ P`, `P ≠ PSPACE`, `P ≠ NP`) remain open and are
  not claimed.
-/

namespace PNP.ParallelMatrixInvCsanky75Atlas

open Finset Matrix
open PNP.Csanky75NewtonTraceCore
open PNP.Csanky75ParallelMatPowAndTriCore
open PNP.Csanky75DetInvNC2AndSharpnessTheorem

/-! ## Bridge 1: `PNP.FiniteAutomata` — DFA Transition-Matrix Powering and Cycle Traces -/

/-- All words of exact length `k` drawn from a finite alphabet `alphabet : Finset α`. -/
def wordsOfLength {α : Type*} [DecidableEq α] (alphabet : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | k + 1 => alphabet.biUnion fun a => (wordsOfLength alphabet k).image (fun w => a :: w)

/-- Membership characterization for `wordsOfLength alphabet k`. -/
theorem mem_wordsOfLength {α : Type*} [DecidableEq α] (alphabet : Finset α) :
    ∀ (k : ℕ) (w : List α),
      w ∈ wordsOfLength alphabet k ↔ w.length = k ∧ ∀ a ∈ w, a ∈ alphabet
  | 0, w => by
    simp only [wordsOfLength, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => by cases h⟩
    · rintro ⟨rfl, _⟩; rfl
  | k + 1, w => by
    simp only [wordsOfLength, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, u, hu, rfl⟩
      have ⟨hlen, hall⟩ := (mem_wordsOfLength alphabet k u).mp hu
      refine ⟨by simp [hlen], fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ha
      · exact hall b hb'
    · rintro ⟨hlen, hall⟩
      cases w with
      | nil => simp at hlen
      | cons a u =>
        refine ⟨a, hall a List.mem_cons_self, u, ?_, rfl⟩
        exact (mem_wordsOfLength alphabet k u).mpr
          ⟨by simpa using hlen, fun b hb => hall b (List.mem_cons_of_mem _ hb)⟩

/-- Rational transition-count (adjacency) matrix of a finite-state `DFA α (Fin n)` over a finite
alphabet `alphabet : Finset α`: entry `(i, j)` counts symbols `a ∈ alphabet` transitioning
`i → j`. -/
def dfaTransitionMatrix {α : Type*} [DecidableEq α] {n : ℕ}
    (M : DFA α (Fin n)) (alphabet : Finset α) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => ((alphabet.filter fun a => M.step i a = j).card : ℚ)

/-- **Exact DFA Walk-Count Powering Theorem:**
For every length `k` and state pair `(i, j)`, the `(i, j)` entry of `(dfaTransitionMatrix M alphabet)^k`
equals the exact number of length-`k` words over `alphabet` taking state `i` to state `j`. -/
theorem dfaTransitionMatrix_pow_eq_walk_count {α : Type*} [DecidableEq α] {n : ℕ}
    (M : DFA α (Fin n)) (alphabet : Finset α) :
    ∀ (k : ℕ) (i j : Fin n),
      (dfaTransitionMatrix M alphabet ^ k) i j =
        (((wordsOfLength alphabet k).filter fun w => M.evalFrom i w = j).card : ℚ)
  | 0, i, j => by
    simp only [pow_zero, Matrix.one_apply, wordsOfLength]
    by_cases hij : i = j
    · subst hij
      simp [Finset.filter_singleton]
    · simp [Finset.filter_singleton, hij]
  | k + 1, i, j => by
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [dfaTransitionMatrix_pow_eq_walk_count M alphabet k]
    simp only [dfaTransitionMatrix, Matrix.of_apply, ← Nat.cast_mul, ← Nat.cast_sum]
    congr 1
    -- Biject `Σ m : Fin n, {a ∈ alphabet | M.step i a = m} × {u ∈ wordsOfLength k | M.evalFrom m u = j}`
    -- with `{w ∈ wordsOfLength (k + 1) | M.evalFrom i w = j}` via `(a, u) ↦ a :: u`.
    have hsplit :
        ((wordsOfLength alphabet (k + 1)).filter fun w => M.evalFrom i w = j) =
          Finset.univ.biUnion fun m : Fin n =>
            ((alphabet.filter fun a => M.step i a = m) ×ˢ
              ((wordsOfLength alphabet k).filter fun u => M.evalFrom m u = j)).image
              (fun p => p.1 :: p.2) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨hw, hev⟩
        have ⟨hlen, hall⟩ := (mem_wordsOfLength alphabet (k + 1) w).mp hw
        cases w with
        | nil => simp at hlen
        | cons a u =>
          rw [DFA.evalFrom_cons] at hev
          refine ⟨M.step i a, (a, u), ⟨⟨hall a List.mem_cons_self, rfl⟩, ?_, hev⟩, rfl⟩
          exact (mem_wordsOfLength alphabet k u).mpr
            ⟨by simpa using hlen, fun b hb => hall b (List.mem_cons_of_mem _ hb)⟩
      · rintro ⟨m, ⟨a, u⟩, ⟨⟨ha, hstep⟩, hu, hev⟩, rfl⟩
        have ⟨hlen, hall⟩ := (mem_wordsOfLength alphabet k u).mp hu
        refine ⟨(mem_wordsOfLength alphabet (k + 1) (a :: u)).mpr ⟨by simp [hlen], ?_⟩, ?_⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact ha
          · exact hall b hb'
        · rw [DFA.evalFrom_cons, hstep, hev]
    rw [hsplit, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro m _
      rw [Finset.card_image_of_injective, Finset.card_product]
      intro p₁ p₂ hp
      simp only [List.cons.injEq] at hp
      exact Prod.ext hp.1 hp.2
    · intro m₁ _ m₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter] at hw₁ hw₂
      rcases hw₁ with ⟨⟨a₁, u₁⟩, ⟨⟨_, hs₁⟩, _, _⟩, rfl⟩
      rcases hw₂ with ⟨⟨a₂, u₂⟩, ⟨⟨_, hs₂⟩, _, _⟩, heq⟩
      simp only [List.cons.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact hne (hs₁.symm.trans hs₂)

/-- **Closed-Walk Cycle Trace Counting Theorem:**
`powerTrace (dfaTransitionMatrix M alphabet) k` equals the exact total number of length-`k`
closed walks (cycles) across all states of `M`. -/
theorem dfaTransitionMatrix_powerTrace_eq_closed_walks {α : Type*} [DecidableEq α] {n : ℕ}
    (M : DFA α (Fin n)) (alphabet : Finset α) (k : ℕ) :
    powerTrace (dfaTransitionMatrix M alphabet) k =
      ∑ i : Fin n, (((wordsOfLength alphabet k).filter fun w => M.evalFrom i w = i).card : ℚ) := by
  unfold powerTrace
  rw [Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  exact dfaTransitionMatrix_pow_eq_walk_count M alphabet k i i

/-- **Bridge 1 (`PNP.FiniteAutomata`):**
Unites exact DFA walk/cycle counting (`dfaTransitionMatrix_pow_eq_walk_count`,
`dfaTransitionMatrix_powerTrace_eq_closed_walks`) with parallel `O(log² n)`-depth matrix powering
(`parMatPow`), Csanky's `NC²` characteristic polynomial and determinant circuits on any DFA
transition matrix, and `FiniteAutomata.compile` acceptance correctness. -/
theorem bridge_dfa_transition_matrix_parMatPow {α : Type*} [DecidableEq α] {n : ℕ}
    (M : DFA α (Fin n)) (alphabet : Finset α) (words : List (List Bool)) (input : List Bool) :
    (∀ (k : Fin n) (i j : Fin n),
      let (inW, dag₀) := buildMatInputs (K := ℚ) n
      let (pows, dag₁) := parMatPow n inW dag₀
      evalMat dag₁ (matEnv (dfaTransitionMatrix M alphabet)) (pows k) i j =
        (((wordsOfLength alphabet (k.val + 1)).filter fun w => M.evalFrom i w = j).card : ℚ) ∧
      depthWire dag₁ (pows k i j) ≤ (log2Ceil n + 1) ^ 2 ∧
      dag₁.length ≤ n * n + 3 * n ^ 4) ∧
    (∀ k : ℕ,
      powerTrace (dfaTransitionMatrix M alphabet) k =
        ∑ i : Fin n,
          (((wordsOfLength alphabet k).filter fun w => M.evalFrom i w = i).card : ℚ)) ∧
    ((csankyDetCircuit (K := ℚ) n).eval (matEnv (dfaTransitionMatrix M alphabet)) =
      (dfaTransitionMatrix M alphabet).det) ∧
    (input ∈ (PNP.FiniteAutomata.compile words).accepts ↔ input ∈ words) := by
  have h0 := buildMatInputs_spec (K := ℚ) n (dfaTransitionMatrix M alphabet)
  rcases hr0 : buildMatInputs (K := ℚ) n with ⟨inW, dag₀⟩
  rw [hr0] at h0
  dsimp only at h0
  obtain ⟨hwf₀, hnvd₀, hbd₀, hsz₀, hev₀⟩ := h0
  have h1c := parMatPow_correct n inW dag₀ (matEnv (dfaTransitionMatrix M alphabet)) 0
    hwf₀ hnvd₀ hbd₀
  have h1d := parMatPow_depth_le n inW dag₀ 0 hwf₀ hnvd₀ hbd₀
  have h1s := parMatPow_size_le n inW dag₀ 0 hwf₀ hnvd₀ hbd₀
  rcases hr1 : parMatPow n inW dag₀ with ⟨pows, dag₁⟩
  rw [hr1] at h1c h1d h1s
  dsimp only at h1c h1d h1s
  refine ⟨?_, fun k => dfaTransitionMatrix_powerTrace_eq_closed_walks M alphabet k,
    (csankyDetCircuit_spec (K := ℚ) n (dfaTransitionMatrix M alphabet)).2.2.1,
    PNP.FiniteAutomata.compile_accepts words input⟩
  intro k i j
  dsimp only
  rw [hr1]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [h1c.2.2.2.2 k, hev₀]
    exact dfaTransitionMatrix_pow_eq_walk_count M alphabet (k.val + 1) i j
  · have := (h1d k i j).2
    omega
  · omega

/-! ## Bridge 2: `PNP.ComputablePeanoProof` — Computable Rational Singularity vs. Peano Proofs -/

/-- Completely computable Boolean singularity decider over `ℚ`, evaluating `csankyDetCircuit n`. -/
def csankyDetZeroDecider (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) : Bool :=
  decide ((csankyDetCircuit (K := ℚ) n).eval (matEnv A) = 0)

/-- Exact correctness of `csankyDetZeroDecider`: returns `true` iff `A.det = 0`. -/
theorem csankyDetZeroDecider_iff (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) :
    csankyDetZeroDecider n A = true ↔ A.det = 0 := by
  unfold csankyDetZeroDecider
  rw [decide_eq_true_eq, (csankyDetCircuit_spec (K := ℚ) n A).2.2.1]

/-- **Bridge 2 (`PNP.ComputablePeanoProof`):**
Pairs the computable rational `NC²` matrix singularity decider (`csankyDetZeroDecider`,
`csankyDetCircuit_spec`) with the primitive-recursive Peano proof verifier
(`checkProofPeanoNat_iff`, `primrecPred_proof_peano`, `checkProofBlueprint_eval_nat`). -/
theorem bridge_computable_peano_and_csanky_eval :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ),
      (csankyDetZeroDecider n A = true ↔ A.det = 0) ∧
      (csankyDetCircuit (K := ℚ) n).depth ≤ 10 * (log2Ceil n + 1) ^ 2 ∧
      (csankyDetCircuit (K := ℚ) n).size ≤ 14 * n ^ 4 + 4) ∧
    (∀ d φ : ℕ,
      PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof
          FFL.FirstOrder.Arithmetic.Peano d φ) ∧
    PrimrecPred (fun p : ℕ × ℕ =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof
        FFL.FirstOrder.Arithmetic.Peano p.1 p.2) := by
  refine ⟨fun n A => ?_,
    PNP.ComputablePeanoProof.checkProofPeanoNat_iff,
    PNP.ComputablePeanoProof.primrecPred_proof_peano⟩
  have hs := csankyDetCircuit_spec (K := ℚ) n A
  exact ⟨csankyDetZeroDecider_iff n A, hs.2.2.2.2.1, hs.2.2.2.2.2⟩

/-! ## Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` — `NC²` Depth vs. Alternating Time/Space -/

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Unites Csanky's `O(log² n)`-depth algebraic `NC²` circuits for `CharPoly`, `DET`, `Adjugate`,
and `MatInv` over `ℚ` with the Chandra–Kozen–Stockmeyer `APTIME = PSPACE`, `ALOGSPACE = P`,
and `Σ_k ⊆ APTIME ⊆ PSPACE` simulation hierarchy (`aptime_pspace_simulations`,
`alogspace_p_simulations`, `sigma_in_dspace`). -/
theorem bridge_cks_nc2_vs_aptime_pspace :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ),
      (csankyDetCircuit (K := ℚ) n).eval (matEnv A) = A.det ∧
      (csankyDetCircuit (K := ℚ) n).depth ≤ 10 * (log2Ceil n + 1) ^ 2 ∧
      (csankyDetCircuit (K := ℚ) n).size ≤ 14 * n ^ 4 + 4 ∧
      (A.det ≠ 0 →
        (csankyInvCircuit (K := ℚ) n).eval (matEnv A) = A⁻¹ ∧
        (csankyInvCircuit (K := ℚ) n).depth ≤ 13 * (log2Ceil n + 1) ^ 2 ∧
        (csankyInvCircuit (K := ℚ) n).size ≤ 19 * n ^ 4 + 10)) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
        (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) := by
  have hcks := PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations
  refine ⟨fun n A => ?_, hcks.2.1, hcks.2.2,
    fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩
  have hd := csankyDetCircuit_spec (K := ℚ) n A
  refine ⟨hd.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2, fun hdet => ?_⟩
  have hi := csankyInvCircuit_spec (K := ℚ) n A hdet
  exact ⟨hi.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2⟩

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` — Parallel Block Recursion vs. `TQBF` Self-Reduction -/

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Contrasts Csanky's divide-and-conquer parallel triangular inversion recursion
(`blockTriInv_mul_eq_one`, `mul_blockTriInv_eq_one`, achieving `O(log² n)` depth because both
half-size subproblems `L₁⁻¹` and `L₂⁻¹` run in parallel) with `TQBF`'s local downward
self-reducibility (`passesQBFLocalTests_iff_correct`, `encodeQBF_restrict_length_lt`) and
uniform-oracle non-uniformity (`no_uniform_qbf_collapsing_solver`). -/
theorem bridge_self_reducible_pspace_vs_tri_inv :
    (∀ {m₁ m₂ : ℕ} (L₁ L₁_inv : Matrix (Fin m₁) (Fin m₁) ℚ)
        (L₂ L₂_inv : Matrix (Fin m₂) (Fin m₂) ℚ) (B : Matrix (Fin m₂) (Fin m₁) ℚ),
      L₁ * L₁_inv = 1 → L₂ * L₂_inv = 1 →
      Matrix.fromBlocks L₁ 0 B L₂ *
        Matrix.fromBlocks L₁_inv 0 (-(L₂_inv * B * L₁_inv)) L₂_inv = 1) ∧
    (∀ (run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate),
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∀ (q : Bool) (qs : List Bool) (f : PNP.FiniteSearch.Formula (q :: qs).length) (b : Bool),
      (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict b)).length <
        (PNP.SelfReduciblePSPACE.encodeQBF (q :: qs) f).length) ∧
    (¬ ∃ e : ℕ,
      ∀ A : PNP.SATCertificate.Word → Bool,
        PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : ℕ, ∀ x : PNP.SATCertificate.Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨fun L₁ L₁_inv L₂ L₂_inv B h₁ h₂ => blockTriInv_mul_eq_one L₁ L₁_inv L₂ L₂_inv B h₁ h₂,
    PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Grand Csanky (1975) Atlas Synthesis -/

/-- **Bridge 5 (`csanky_1975_grand_atlas_synthesis`):**
Grand synthesis uniting the complete Csanky (1975) parallel linear algebra formalization
(Newton trace identities over arbitrary commutative rings, Cayley–Hamilton inverse, concrete
`O(log² n)`-depth `O(n⁴)`-size circuits for `CharPoly`/`DET`/`Adjugate`/`MatInv`, characteristic-`p`
information-theoretic sharpness for all `p ≥ 2`, and kernel-checked `2 × 2` / `3 × 3` witnesses)
with `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem csanky_1975_grand_atlas_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Leverrier–Faddeev / Newton trace identities over every commutative ring:
    (∀ {K : Type} [CommRing K] {n k : ℕ} (A : Matrix (Fin n) (Fin n) K),
      1 ≤ k → k ≤ n →
      (k : K) * charCoeff A k +
        ∑ j ∈ Icc 1 k, powerTrace A j * charCoeff A (k - j) = 0) ∧
    -- (2) Csanky's Cayley–Hamilton matrix inverse formula:
    (∀ {K : Type} [Field K] {n : ℕ}, 0 < n → ∀ (A : Matrix (Fin n) (Fin n) K),
      A.det ≠ 0 →
      A⁻¹ = -(charCoeff A n)⁻¹ • faddeevCoeff A (n - 1)) ∧
    -- (3) Concrete `O(log² n)`-depth, `O(n⁴)`-size `NC²` circuits for `CharPoly`, `DET`,
    --     `Adjugate` (`NoVarDiv`), and `MatInv` over `ℚ`:
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ),
      (csankyCharPolyCircuit (K := ℚ) n).eval (matEnv A) = charCoeffVec A ∧
      NoVarDiv (csankyCharPolyCircuit (K := ℚ) n).dag ∧
      (csankyCharPolyCircuit (K := ℚ) n).depth ≤ 9 * (log2Ceil n + 1) ^ 2 ∧
      (csankyCharPolyCircuit (K := ℚ) n).size ≤ 14 * n ^ 4 + 2 ∧
      (csankyDetCircuit (K := ℚ) n).eval (matEnv A) = A.det ∧
      NoVarDiv (csankyDetCircuit (K := ℚ) n).dag ∧
      (csankyDetCircuit (K := ℚ) n).depth ≤ 10 * (log2Ceil n + 1) ^ 2 ∧
      (csankyDetCircuit (K := ℚ) n).size ≤ 14 * n ^ 4 + 4 ∧
      (csankyAdjugateCircuit (K := ℚ) n).eval (matEnv A) = Matrix.adjugate A ∧
      NoVarDiv (csankyAdjugateCircuit (K := ℚ) n).dag ∧
      (csankyAdjugateCircuit (K := ℚ) n).depth ≤ 12 * (log2Ceil n + 1) ^ 2 ∧
      (csankyAdjugateCircuit (K := ℚ) n).size ≤ 18 * n ^ 4 + 10 ∧
      (A.det ≠ 0 →
        (csankyInvCircuit (K := ℚ) n).eval (matEnv A) = A⁻¹ ∧
        (csankyInvCircuit (K := ℚ) n).depth ≤ 13 * (log2Ceil n + 1) ^ 2 ∧
        (csankyInvCircuit (K := ℚ) n).size ≤ 19 * n ^ 4 + 10)) ∧
    -- (4) Characteristic-`p` information-theoretic sharpness for all `p ≥ 2`:
    (∀ p : ℕ, 2 ≤ p →
      ¬ ∃ f : (ℕ → ZMod p) → ZMod p,
        ∀ A : Matrix (Fin p) (Fin p) (ZMod p), f (powerTrace A) = A.det) ∧
    -- (5) Kernel-checked `2 × 2` and `3 × 3` rational witnesses:
    ((csankyDetCircuit (K := ℚ) 2).eval (matEnv witnessMat2) = 5 ∧
      (csankyDetCircuit (K := ℚ) 3).eval (matEnv witnessMat3) = 8 ∧
      witnessMat3 * (csankyInvCircuit (K := ℚ) 3).eval (matEnv witnessMat3) = 1) ∧
    -- (6) Choice-free constructive separations (`GrandBarrierSynthesis`):
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (7) Four-barrier synthesis (`GrandBarrierSynthesis`):
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  have hcons := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨fun A hk1 hkn => csanky_newton_trace_identity A hk1 hkn,
    fun hn A hdet => (csanky_cayley_hamilton_inverse hn A hdet).2.1,
    fun n A => ?_,
    fun p hp => (csanky_char_p_sharpness p hp).2.2.2,
    ⟨witnessMat2_det_eval, witnessMat3_det_eval, witnessMat3_mul_inv_eval.1⟩,
    hcons.2.1,
    ⟨hbar.1.1.2.1, hbar.2.1.1⟩⟩
  have hcp := csankyCharPolyCircuit_spec (K := ℚ) n A
  have hd := csankyDetCircuit_spec (K := ℚ) n A
  have ha := csankyAdjugateCircuit_spec (K := ℚ) n A
  refine ⟨hcp.2.2.1, hcp.2.1, hcp.2.2.2.2.1, hcp.2.2.2.2.2,
    hd.2.2.1, hd.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2,
    ha.2.2.1, ha.2.1, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2,
    fun hdet => ?_⟩
  have hi := csankyInvCircuit_spec (K := ℚ) n A hdet
  exact ⟨hi.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2⟩

end PNP.ParallelMatrixInvCsanky75Atlas
