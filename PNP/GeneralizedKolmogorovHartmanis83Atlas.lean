/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PNP.Hartmanis83TimeBoundedKolmCore
import PNP.Hartmanis83SparseKolmCompressCore
import PNP.Hartmanis83RelativizedAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Generalized Time-Bounded Kolmogorov Complexity Atlas (Hartmanis 1983)

This atlas connects the formalization of Juris Hartmanis's generalized time-bounded Kolmogorov
complexity (*"Generalized Kolmogorov complexity and the structure of feasible computations"*,
FOCS '83, pp. 439–445, `doi:10.1109/sfcs.1983.21`) across the three core modules
(`Hartmanis83TimeBoundedKolmCore`, `Hartmanis83SparseKolmCompressCore`,
`Hartmanis83RelativizedAndSharpnessTheorem`) to five structural complexity modules in `PNP`:

1. **Bridge 1 — `PNP.FiniteAutomata`:**
   * Periodic strings lie in `K[O(log n), O(n)]` via `hasTimeBoundedK_periodic`.
   * Every finite list compiled by `PNP.FiniteAutomata.compile` yields a regular language that is
     unconditionally sparse (`compiled_dfa_language_sparse`).
   * Compiling the `< 2^n` compressible `n`-bit words `compressibleWords [] n n t` yields an
     executable DFA (`PNP.FiniteAutomata.decideWord`) that accepts every `(n - 1)`-compressible
     word while rejecting every incompressible word—including the diagonal hard word
     `diagHardWord n c`.
2. **Bridge 2 — `PNP.ComputablePeanoProof`:**
   * Pairs primitive-recursive Peano proof verification (`primrecRel_proof_peano`,
     `checkProofPeanoNat_iff`, `primrecPred_badCode`) and decidability of time-bounded Kolmogorov
     complexity (`decideKBounded_iff`, `hprog_decides_KBounded`) against the unconditional
     undecidability of unbounded `K` (`unbounded_K_undecidable`).
3. **Bridge 3 — `PNP.CKSAPTimeEqPSPACETheorem` (`CKSAlternatingTMCore`):**
   * Constructs a concrete depth-1 existential alternating Turing machine `kolmBoundedATM t k`
     branching over all `2^(k + 1) - 1` seeds `p ∈ allWordsLeLen k`, proves
     `(kolmBoundedATM t k).Accepts (.query aux x) ↔ HasTimeBoundedCondK aux x k t`, proves its
     dual `(kolmBoundedATM t k).dual` decides incompressibility `¬ HasTimeBoundedCondK aux x k t`,
     verifies exact agreement with CKS path-replay `dfsEval`, and pairs with `qbf_in_dspace` and
     `sigma_in_dspace`.
4. **Bridge 4 — `PNP.SelfReduciblePSPACE`:**
   * Connects Hartmanis's exact `P`-printable and sparse characterization
     (`inP_and_K_log_poly_iff_pPrintable`, `subset_K_log_poly_is_sparse`) to the primitive-recursive
     prenex `TQBF` word predicate `qbfWord_primrec`, 3-call Bellman local downward
     self-reducibility `passesQBFLocalTests_iff_correct`, and strict bit-length shrinkage under
     restriction `encodeQBF_restrict_length_lt`.
5. **Bridge 5 — `PNP.GrandBarrierSynthesis`:**
   * Unites the complete Hartmanis (1983) theorem suite (invariance, exact counting, sparse and
     `P`-printable characterization, `K^t` decidability vs. `K` undecidability, `+1`-bit length
     hierarchy, `O(log n)` vs. `Ω(n)` time-bounded compression gap, super-logarithmic non-sparsity
     sharpness, and `decide`-verified witnesses) with the constructive circuit lower bounds and
     barrier syntheses of `GrandBarrierSynthesis`.
-/

namespace PNP.GeneralizedKolmogorovHartmanis83Atlas

open PNP.Hartmanis83TimeBoundedKolmCore
open PNP.Hartmanis83SparseKolmCompressCore
open PNP.Hartmanis83RelativizedAndSharpnessTheorem
open PNP.CKSAlternatingTMCore
open PNP.CKSAlternatingTimeVsSpaceCore
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` -/

/-- Every finite binary language compiled via `PNP.FiniteAutomata.compile words` is both regular
and unconditionally sparse (with constant bound `words.length` and degree `0`). -/
theorem compiled_dfa_language_sparse (words : List Word) :
    Language.IsRegular ({x : Word | x ∈ (PNP.FiniteAutomata.compile words).accepts} : Language Bool) ∧
    IsSparse {x : Word | x ∈ (PNP.FiniteAutomata.compile words).accepts} := by
  have heqSet : ({x : Word | x ∈ (PNP.FiniteAutomata.compile words).accepts} : Set Word) =
      {x : Word | x ∈ words} := by
    ext x
    exact PNP.FiniteAutomata.compile_accepts words x
  refine ⟨?_, ?_⟩
  · rw [heqSet]
    exact PNP.FiniteAutomata.list_language_regular words
  · refine ⟨words.length, 0, fun n L hnd hsub => ?_⟩
    have hLsub : ∀ x ∈ L, x ∈ words := fun x hx =>
      (PNP.FiniteAutomata.compile_accepts words x).mp (hsub x hx).1
    have hle := nodup_length_le_of_subset hnd hLsub
    exact Nat.le_trans hle (Nat.le_add_left words.length (words.length * n ^ 0))

/-- Compiling `compressibleWords [] n n t` produces a concrete executable DFA that accepts every
`n`-bit word compressible to `< n` bits in time `t`, has strictly `< 2^n` accepted words, and
rejects every `n`-incompressible word—in particular `diagHardWord n c` when `t = n^c + c`. -/
theorem compressible_dfa_rejects_diagHardWord {n : ℕ} (hn : 1 ≤ n) (c : ℕ) :
    let comp := compressibleWords [] n n (n ^ c + c)
    comp.length < 2 ^ n ∧
    (∀ x : Word, PNP.FiniteAutomata.decideWord comp x = true ↔
      x.length = n ∧ ∃ p : Word, p.length < n ∧ evalU (n ^ c + c) p [] = some x) ∧
    PNP.FiniteAutomata.decideWord comp (diagHardWord n c) = false := by
  intro comp
  refine ⟨compressible_count_lt [] n n (n ^ c + c), fun x => ?_, ?_⟩
  · exact (PNP.FiniteAutomata.decideWord_iff comp x).trans
      (mem_compressibleWords_iff [] n n (n ^ c + c) x)
  · cases hdec : PNP.FiniteAutomata.decideWord comp (diagHardWord n c) with
    | false => rfl
    | true =>
        exfalso
        have hmem := (PNP.FiniteAutomata.decideWord_iff comp (diagHardWord n c)).mp hdec
        obtain ⟨_, p, hplen, hev⟩ := (mem_compressibleWords_iff [] n n (n ^ c + c) _).mp hmem
        exact (diagHardWord_incompressible hn c).2 ⟨p, by omega, hev⟩

/-- **Bridge 1 (`hartmanis83_finite_automata_bridge`):**
Unites periodic-string compression in `K[O(log n), O(n)]`, regularity and sparsity of every
`PNP.FiniteAutomata.compile` DFA, and the concrete compressible-slice DFA separating compressible
strings from `diagHardWord n c`. -/
theorem hartmanis83_finite_automata_bridge :
    (∀ (pat : Word) (r : ℕ),
      HasTimeBoundedK (List.replicate r pat).flatten
        (2 * pat.length + Nat.log 2 (r + 1) + 5)
        ((List.replicate r pat).flatten.length + 2 * pat.length + Nat.log 2 (r + 1) + 3)) ∧
    (∀ words : List Word,
      Language.IsRegular ({x : Word | x ∈ (PNP.FiniteAutomata.compile words).accepts} : Language Bool) ∧
      IsSparse {x : Word | x ∈ (PNP.FiniteAutomata.compile words).accepts}) ∧
    (∀ (n c : ℕ), 1 ≤ n →
      PNP.FiniteAutomata.decideWord (compressibleWords [] n n (n ^ c + c)) (diagHardWord n c) =
        false) :=
  ⟨hasTimeBoundedK_periodic, compiled_dfa_language_sparse,
   fun _ c hn => (compressible_dfa_rejects_diagHardWord hn c).2.2⟩

/-! ## Section 2: Bridge to `PNP.ComputablePeanoProof` -/

/-- **Bridge 2 (`hartmanis83_computable_peano_bridge`):**
Contrasts the primitive-recursive / decidable finite-bound regime (Peano proof verification via
`PNP.ComputablePeanoProof.checkProofPeanoNat` and time-bounded Kolmogorov complexity `K^t` via
`decideKBounded` / `kBoundedDeciderProg`) with the unconditional undecidability of unbounded
Kolmogorov complexity `HasK` (`unbounded_K_undecidable`). -/
theorem hartmanis83_computable_peano_bridge :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
      Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
      (∀ d φ : Nat, PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔
        Proof (V := Nat) Peano d φ) ∧
      PrimrecPred PNP.FiniteObstruction.badCode) ∧
    (∀ x k t, decideKBounded x k t = true ↔ HasTimeBoundedK x k t) ∧
    (∀ (TProg : HProg) (t : ℕ → ℕ),
      (∀ n, ∃ B r, runHProg B TProg (natToWord n) [] = some (natToWord (t n), r)) →
      ∀ (x : Word) (k : ℕ), ∃ B out r,
        runHProg B (kBoundedDeciderProg TProg) (pairWords x (natToWord k)) [] = some (out, r) ∧
        (out = [true] ↔ HasTimeBoundedK x k (t x.length))) ∧
    (¬ ∃ f : Word × ℕ → Bool, Computable f ∧ ∀ x k, f (x, k) = true ↔ HasK x k) :=
  ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
    PNP.ComputablePeanoProof.checkProofPeanoNat_iff,
    PNP.ComputablePeanoProof.primrecPred_badCode⟩,
   decideKBounded_iff, hprog_decides_KBounded, unbounded_K_undecidable⟩

/-! ## Section 3: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` (`CKSAlternatingTMCore`) -/

/-- Configuration space for the concrete depth-1 existential alternating machine deciding
`HasTimeBoundedCondK aux x k t`. -/
inductive KolmATMCfg : Type
  -- Initial existential query asking whether some seed `|p| ≤ k` generates `x` from `aux`.
  | query (aux x : Word)
  -- Leaf verification state testing whether a specific seed `p` generates `x` in `t` steps.
  | check (aux x p : Word)
  deriving DecidableEq, Repr

/-- Concrete alternating Turing machine (in the `PNP.CKSAlternatingTMCore.ATM` model) deciding
`HasTimeBoundedCondK aux x k t` in alternation depth `1`: from `.query aux x` it existentially
branches over all `2^(k + 1) - 1` candidate seeds `p ∈ allWordsLeLen k`, and each leaf `.check`
accepts iff `evalU t p aux == some x`. -/
def kolmBoundedATM (t k : ℕ) : ATM KolmATMCfg where
  mode
    | .query _ _ => .exist
    | .check aux x p => if evalU t p aux == some x then .acc else .rej
  next
    | .query aux x => (allWordsLeLen k).map (fun p => .check aux x p)
    | .check _ _ _ => []

/-- Every query configuration of `kolmBoundedATM t k` halts within depth `1`. -/
theorem kolmBoundedATM_haltsIn (t k : ℕ) (aux x : Word) :
    (kolmBoundedATM t k).HaltsIn 1 (.query aux x) := by
  refine Or.inr (Or.inr fun d hd => ?_)
  rcases List.mem_map.mp hd with ⟨p, _, rfl⟩
  simp only [ATM.HaltsIn, kolmBoundedATM]
  cases h : evalU t p aux == some x <;> simp

/-- Exact depth-1 evaluation identity: `(kolmBoundedATM t k).eval 1 (.query aux x)` equals
`decideCondKBounded aux x k t`. -/
theorem kolmBoundedATM_eval_eq_decideCondKBounded (t k : ℕ) (aux x : Word) :
    (kolmBoundedATM t k).eval 1 (.query aux x) = decideCondKBounded aux x k t := by
  unfold decideCondKBounded
  simp only [ATM.eval, kolmBoundedATM, List.any_map]
  have hfn : (fun p => decide ((if evalU t p aux == some x then Mode.acc else Mode.rej) = Mode.acc)) =
      (fun p => evalU t p aux == some x) := by
    funext p
    cases evalU t p aux == some x <;> rfl
  exact congrArg (fun g => (allWordsLeLen k).any g) hfn

/-- Least-fixed-point acceptance of `kolmBoundedATM t k` coincides exactly with
`HasTimeBoundedCondK aux x k t`. -/
theorem kolmBoundedATM_accepts_iff (t k : ℕ) (aux x : Word) :
    (kolmBoundedATM t k).Accepts (.query aux x) ↔ HasTimeBoundedCondK aux x k t := by
  rw [(kolmBoundedATM t k).accepts_iff_eval_of_haltsIn (kolmBoundedATM_haltsIn t k aux x),
    kolmBoundedATM_eval_eq_decideCondKBounded, decideCondKBounded_iff]

/-- By CKS duality (`ATM.eval_dual`), the dual universal machine `(kolmBoundedATM t k).dual` accepts
`.query aux x` in depth `1` iff `x` is `(k, t)`-incompressible given `aux`. -/
theorem kolmBoundedATM_dual_incompressible (t k : ℕ) (aux x : Word) :
    (kolmBoundedATM t k).dual.eval 1 (.query aux x) = true ↔ ¬ HasTimeBoundedCondK aux x k t := by
  rw [ATM.eval_dual (kolmBoundedATM t k) (kolmBoundedATM_haltsIn t k aux x),
    kolmBoundedATM_eval_eq_decideCondKBounded, Bool.not_eq_true',
    ← decideCondKBounded_iff]
  cases decideCondKBounded aux x k t <;> simp

/-- CKS path-replay space-bounded evaluation (`dfsEval`) of `kolmBoundedATM t k` agrees with
`decideCondKBounded` and uses stack depth at most `1` with branch indices `< 2^(k + 1) - 1`. -/
theorem kolmBoundedATM_dfsEval_eq (t k : ℕ) (aux x : Word) :
    dfsEval (kolmBoundedATM t k) (.query aux x) 1 [] = decideCondKBounded aux x k t ∧
    ∀ t' q, Calls (kolmBoundedATM t k) (.query aux x) 1 [] t' q →
      q.length ≤ 1 ∧ ∀ i ∈ q, i < 2 ^ (k + 1) - 1 := by
  refine ⟨?_, fun t' q hc => ?_⟩
  · rw [dfsEval_eq_eval, kolmBoundedATM_eval_eq_decideCondKBounded]
  · obtain ⟨h1, h2, -⟩ := dfs_calls_bound (kolmBoundedATM t k) (.query aux x) (fun _ => 0)
      (2 ^ (k + 1) - 1) 1 0
      (fun c => by
        cases c with
        | query _ _ =>
            simp only [kolmBoundedATM, List.length_map, allWordsLeLen_length]
            exact Nat.le_refl _
        | check _ _ _ => simp [kolmBoundedATM])
      (fun _ _ _ => Nat.le_refl 0) hc
    exact ⟨h1, h2⟩

/-- **Bridge 3 (`hartmanis83_cks_aptime_pspace_bridge`):**
Unites the concrete depth-1 alternating seed-search machine `kolmBoundedATM` (acceptance, dual
incompressibility, and path-replay `dfsEval`) with the CKS `TQBF ∈ PSPACE` (`qbf_in_dspace`)
and `Σ_k ⊆ APTIME ⊆ PSPACE` (`sigma_in_dspace`) theorems. -/
theorem hartmanis83_cks_aptime_pspace_bridge :
    (∀ t k aux x,
      ((kolmBoundedATM t k).Accepts (.query aux x) ↔ HasTimeBoundedCondK aux x k t) ∧
      ((kolmBoundedATM t k).dual.eval 1 (.query aux x) = true ↔
        ¬ HasTimeBoundedCondK aux x k t) ∧
      dfsEval (kolmBoundedATM t k) (.query aux x) 1 [] = decideCondKBounded aux x k t) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      dfsEval PNP.CKSAPTimeEqPSPACETheorem.qbfATM ⟨qs, f⟩ qs.length [] =
        PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) :=
  ⟨fun t k aux x =>
    ⟨kolmBoundedATM_accepts_iff t k aux x,
     kolmBoundedATM_dual_incompressible t k aux x,
     (kolmBoundedATM_dfsEval_eq t k aux x).1⟩,
   fun qs f => (PNP.CKSAPTimeEqPSPACETheorem.qbf_in_dspace qs f).1,
   fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩

/-! ## Section 4: Bridge to `PNP.SelfReduciblePSPACE` -/

/-- Any set of true `QBF` encodings contained in `K[c log n + c, g(n)]` is unconditionally sparse,
and whenever it is in `InP` with polynomial decompression bound `n^c + c` it is `P`-printable. -/
theorem qbf_subset_K_log_poly_sparse_and_pPrintable {S : Set Word}
    (_hQBF : ∀ x ∈ S, PNP.SelfReduciblePSPACE.qbfWord x = true)
    {c : ℕ} {g : ℕ → ℕ}
    (hsub : S ⊆ KClass (fun n => c * Nat.log 2 (n + 1) + c) g) :
    IsSparse S ∧
    (InP S → (∃ c' : ℕ, S ⊆ KClass (fun n => c' * Nat.log 2 (n + 1) + c') (fun n => n ^ c' + c')) →
      IsPPrintable S) :=
  ⟨subset_K_log_poly_is_sparse hsub, fun hP hK => inP_and_K_log_poly_imp_pPrintable hP hK⟩

/-- **Bridge 4 (`hartmanis83_self_reducible_pspace_bridge`):**
Unites Hartmanis's exact `P`-printable characterization (`inP_and_K_log_poly_iff_pPrintable`) and
unconditional sparsity of `K[c log n + c, g(n)]` with `PNP.SelfReduciblePSPACE`'s primitive-recursive
`TQBF` word predicate (`qbfWord_primrec`), Bellman 3-call local downward self-reducibility
(`passesQBFLocalTests_iff_correct`), and strict bit-length shrinkage under single-variable
restriction (`encodeQBF_restrict_length_lt`). -/
theorem hartmanis83_self_reducible_pspace_bridge :
    (∀ S : Set Word,
      IsPPrintable S ↔
        (InP S ∧ ∃ c : ℕ, S ⊆ KClass (fun n => c * Nat.log 2 (n + 1) + c) (fun n => n ^ c + c))) ∧
    (∀ (S : Set Word) (c : ℕ) (g : ℕ → ℕ),
      S ⊆ KClass (fun n => c * Nat.log 2 (n + 1) + c) g → IsSparse S) ∧
    Primrec PNP.SelfReduciblePSPACE.qbfWord ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∀ (q : Bool) (qs : List Bool) (f : PNP.FiniteSearch.Formula (q :: qs).length) (b : Bool),
      (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict b)).length <
        (PNP.SelfReduciblePSPACE.encodeQBF (q :: qs) f).length) :=
  ⟨inP_and_K_log_poly_iff_pPrintable,
   fun _ _ _ hsub => subset_K_log_poly_is_sparse hsub,
   PNP.SelfReduciblePSPACE.qbfWord_primrec,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt⟩

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` (Grand Atlas Capstone) -/

/-- **Bridge 5 (`hartmanis83_grand_barrier_atlas`):**
Grand atlas capstone uniting all four Hartmanis (1983) pillars:
1. Universal time-bounded invariance (`timeBounded_invariance_log`) and exact counting /
   incompressibility lower bounds (`incompressible_count_lower_bound`);
2. Exact sparse and `P`-printable characterization (`inP_and_K_log_poly_iff_pPrintable`,
   `subset_K_log_poly_is_sparse`) and the `K^t`-decidable vs. `K`-undecidable contrast
   (`hartmanis83_decidable_Kt_vs_undecidable_K`);
3. Exact `+1`-bit length hierarchy (`K_length_strict_separation`), `O(log n)` vs. `Ω(n)`
   time-bounded compression gap (`hartmanis83_time_vs_unbounded_gap`), super-logarithmic
   non-sparsity sharpness (`half_linear_KLenClass_not_sparse`, `half_linear_KClass_not_sparse`),
   and kernel-checked `decide` witnesses (`hartmanis83_concrete_decide_witnesses`);
4. Constructive circuit lower bounds (`unconditional_constructive_separations_choice_free`
   non-wrapper projections) and barrier syntheses (`four_barrier_and_escape_route_synthesis`:
   white-box non-extensionality, Razborov–Rudich natural-proofs barrier, anti-large
   `firstHardTable`, and `TimeBoundedIncompressible` hard truth tables). -/
theorem hartmanis83_grand_barrier_atlas
    [Entailment.Consistent Peano] :
    -- (1) Invariance & Exact Counting / Incompressibility:
    ((∀ (M : ClockedMachine) (aux x : Word) (k t : ℕ),
        HasMachineTimeBoundedK M aux x k t →
        HasTimeBoundedCondK aux x (k + simConst M)
          (simConst M * t * (Nat.log 2 (t + 2) + 1) + simConst M)) ∧
      (∀ (aux : Word) (n k t : ℕ), k ≤ n →
        (compressibleWords aux n (n - k) t).length ≤ 2 ^ (n - k) - 1 ∧
        (compressibleWords aux n (n - k) t).length < 2 ^ (n - k) ∧
        2 ^ n - (2 ^ (n - k) - 1) ≤ (incompressibleWords aux n (n - k) t).length)) ∧
    -- (2) Sparse / P-Printable Characterization & `K^t` vs. `K` Decidability Contrast:
    ((∀ S : Set Word,
        IsPPrintable S ↔
          (InP S ∧ ∃ c : ℕ, S ⊆ KClass (fun n => c * Nat.log 2 (n + 1) + c) (fun n => n ^ c + c))) ∧
      (∀ (S : Set Word) (c : ℕ) (g : ℕ → ℕ),
        S ⊆ KClass (fun n => c * Nat.log 2 (n + 1) + c) g → IsSparse S) ∧
      (∀ x k t, decideKBounded x k t = true ↔ HasTimeBoundedK x k t) ∧
      (¬ ∃ f : Word × ℕ → Bool, Computable f ∧ ∀ x k, f (x, k) = true ↔ HasK x k)) ∧
    -- (3) Strict Hierarchy, Time-Bounded Gap, Sharpness, & `decide` Witnesses:
    ((∀ (f g t : ℕ → ℕ) (n : ℕ), f n + 1 ≤ g n → g n ≤ n → n + 1 ≤ t n →
        ∃ x : Word, x.length = n ∧ x ∈ KLenClass g t ∧ x ∉ KLenClass f t) ∧
      (∀ (c n : ℕ), 1 ≤ n →
        (diagHardWord n c).length = n ∧
        HasTimeBoundedK (diagHardWord n c) (Nat.log 2 (n + 1) + diagDescConst c) (diagExpTime c n) ∧
        HasK (diagHardWord n c) (Nat.log 2 (n + 1) + diagDescConst c) ∧
        ¬ HasTimeBoundedK (diagHardWord n c) (n - 1) (n ^ c + c)) ∧
      ¬ IsSparse (KLenClass (fun n => n / 2) (fun n => n + 1)) ∧
      ¬ IsSparse (KClass (fun n => n / 2 + dupDescConst) (fun n => dupTimeConst * (n + 1))) ∧
      (HasTimeBoundedK [false, false, false] 2 4 ∧
        HasTimeBoundedK [false, false, false, false] 3 5 ∧
        ¬ HasTimeBoundedK (diagHardWord 3 1) 2 4 ∧
        ¬ HasTimeBoundedK (diagHardWord 4 1) 3 5)) ∧
    -- (4) GrandBarrierSynthesis Constructive Separations & Four-Barrier Escape Routes:
    (((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
          PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
        ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
        (∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
          ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) ∧
        (∀ c k : Nat, ∀ N₀ : Nat,
          let n := PNP.KannanTheorem.constructiveKannanIoWitness c k N₀
          N₀ ≤ n ∧ n ≤ PNP.KannanTheorem.kannanWindowTop c k N₀ ∧
            ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
              (PNP.KannanTheorem.singleKannanLang c k) n (c * (n + 1) ^ k))) ∧
      ((∃ p₁ p₂ : BinaryMachine.Program,
          (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
            BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
          (∀ (x : Word) (m T : Nat),
            SATCertificate.compileTableauWord p₁ x m T ≠
              SATCertificate.compileTableauWord p₂ x m T)) ∧
        (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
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
              (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)) ∧
        (∀ n S : Nat, S + 1 ≤ 2 ^ n →
          PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
            (PNP.ConstructiveKarpLipton.firstHardTable n S)))) := by
  have hunc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨⟨fun M _ _ _ _ h => timeBounded_invariance_log M h,
      fun aux n k t hk => incompressible_count_lower_bound aux n k t hk⟩,
    ⟨inP_and_K_log_poly_iff_pPrintable,
      fun _ _ _ hsub => subset_K_log_poly_is_sparse hsub,
      decideKBounded_iff, unbounded_K_undecidable⟩,
    ⟨fun _ _ _ _ hfg hgn ht => K_length_strict_separation hfg hgn ht,
      fun c _ hn => hartmanis83_time_vs_unbounded_gap c hn,
      half_linear_KLenClass_not_sparse, half_linear_KClass_not_sparse,
      hartmanis83_concrete_decide_witnesses⟩,
    ⟨⟨hunc.1, hunc.2.1, fun c k => (hunc.2.2.1 c k).2, fun c k => (hunc.2.2.2 c k).2⟩,
      ⟨hbar.1.2, hbar.2.1.1, hbar.2.1.2, hbar.2.2.2.2.2.1⟩⟩⟩

end PNP.GeneralizedKolmogorovHartmanis83Atlas
