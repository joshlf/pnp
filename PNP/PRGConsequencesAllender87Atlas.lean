/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PNP.Allender87PRGAndKolmDistCore
import PNP.Allender87SparsePPrintableCore
import PNP.Allender87PRGConsequencesAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Allender (1987) Consequences of Pseudorandom Generators Capstone Atlas

This capstone module unifies the formalization of Eric W. Allender, *Some consequences of the
existence of pseudorandom generators* (STOC 1987, pp. 151–159, `doi:10.1145/28395.28412`;
*J. Comput. System Sci.* 39(1):101–124, 1989) across `PNP.Allender87PRGAndKolmDistCore`,
`PNP.Allender87SparsePPrintableCore`, and `PNP.Allender87PRGConsequencesAndSharpnessTheorem`, and
builds five genuine structural bridges to existing modules:

1. **Bridge 1 — Finite-State Automata as Concrete Bounded Distinguishers (`PNP.FiniteAutomata`):**
   - Compiles any finite sparse subset `S ⊆ Fin (2 ^ n)` into a concrete regular DFA via
     `FiniteAutomata.compile` (`dfaDistinguisher`, `dfaDistinguisher_setWords_eq_setTest`).
   - Proves every PRG fooling the compiled DFA avoids its accepted language
     (`allender87_prg_avoids_compiled_dfa_sparse_set`), while conversely every stretching generator
     `G : PRG s n` (`s < n`) is distinguished with exact advantage `1 - |G.image| / 2 ^ n ≥ 1 / 2`
     by the compiled regular DFA recognizing `G.image`
     (`allender87_compiled_dfa_distinguishes_prg_range`).
2. **Bridge 2 — Primitive-Recursive Peano Proof Verification (`PNP.ComputablePeanoProof`):**
   - Pairs `prgHittingTest` / `prgMajority` and Allender's sparse-set avoidance directly with
     `ComputablePeanoProof.checkProofPeanoNat` (`peanoProofDist`,
     `allender87_prg_peano_proof_hitting_and_sparse_avoidance`,
     `allender87_prg_avoids_peano_falsum_proofs`).
3. **Bridge 3 — Alternating Time vs. Space (`PNP.CKSAPTimeEqPSPACETheorem`):**
   - Proves exact pointwise equality between our bit-string codec and CKS's `bitsOf` / `bitsVal`
     (`bitsOfFin_eq_cks_bitsOf`, `natOfBits_eq_cks_bitsVal`).
   - Unites Allender's `O(log n)`-seed `BPP = P` and sub-polynomial-seed `BPP ⊆ SUBEXP`
     derandomizations with CKS's two-way `APTIME = PSPACE` simulation (`aptime_pspace_simulations`),
     `TQBF ∈ PSPACE` (`qbf_in_dspace`), and `Σ_k ⊆ APTIME ⊆ PSPACE` (`sigma_in_dspace`).
4. **Bridge 4 — `TQBF` Local Downward Self-Reducibility (`PNP.SelfReduciblePSPACE`):**
   - Proves that any PRG-majority derandomized `QBF` verifier (with `2 / 3` vs `1 / 3` gap and
     fooling error `< 1 / 6`) passes the 3-call Bellman local test `SelfReduciblePSPACE.qbfLocalTest`
     globally (`allender87_prg_derand_qbf_passes_local_test`), pairs sparse `TQBF`-slice avoidance
     with `SelfReduciblePSPACE.qbfWord` (`allender87_prg_avoids_sparse_qbf_slice`), and joins with
     `SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver`.
5. **Bridge 5 — Grand Barrier & Constructive Separation Atlas (`PNP.GrandBarrierSynthesis`):**
   - Unites Allender's sparse-PRG dichotomy, `P`-printability equivalence, `BPP` derandomization,
     `K^t` incompressibility, range-distinguisher sharpness, and kernel-checked `decide` witnesses
     with `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` and
     `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (highlighting the structural
     duality between Allender's PRG avoidance of sparse sets and Razborov–Rudich's largeness
     condition vs. `firstHardTable`'s `1`-sparse anti-largeness).

## Honest Scope & Modeling Boundaries

- **Uniformity & resource compilation:** Our `PRGFamily`, `PPrinter`, `BoolCircuit`, and
  `Decompressor` models are concrete finite-domain objects with explicit step/size bounds and exact
  rational probability accounting over `Fin (2 ^ k)`. Compiling arbitrary uniform multi-tape Turing
  machines into these circuit/decompressor families is orthogonal to the statistical discrepancy,
  binary-search ranking, majority-derandomization, and range-separation arguments formalized here.
- **Conditional vs. unconditional consequences:** Unconditional theorems include sparse-set
  discrepancy, `P`-printability ↔ sparse + index-compressible, rankable + sparse ⇒ `P`-printable,
  range-distinguisher sharpness (`≥ 1 / 2`), the `Fin 4 → Fin 16` pairwise-independence obstruction,
  and all kernel-checked `decide` witnesses. `BPP = P`, `BPP ⊆ SUBEXP`, and `E ⊄ SIZE(poly)` remain
  open unconditionally and are formalized as explicit conditional consequences of PRG hypotheses.
-/

set_option autoImplicit false

namespace PNP.PRGConsequencesAllender87Atlas

open PNP.Allender87PRGAndKolmDistCore
open PNP.Allender87SparsePPrintableCore
open PNP.Allender87PRGConsequencesAndSharpnessTheorem

/-! ## Section 1: Bridge 1 — Compiled DFAs (`PNP.FiniteAutomata`) as Bounded Distinguishers -/

/-- Converts a finite subset `S ⊆ Fin (2 ^ n)` into its explicit list of length-`n` bitstrings. -/
noncomputable def setWords {n : ℕ} (S : Finset (Fin (2 ^ n))) : List (List Bool) :=
  S.toList.map (bitsOfFin n)

/-- Concrete executable DFA distinguisher induced by `FiniteAutomata.compile words`. -/
def dfaDistinguisher (words : List (List Bool)) (n : ℕ) : Fin (2 ^ n) → Bool :=
  fun x => PNP.FiniteAutomata.decideWord words (bitsOfFin n x)

/-- Pointwise agreement between the compiled DFA decider for `setWords S` and `setTest S`. -/
theorem dfaDistinguisher_setWords_eq_setTest {n : ℕ} (S : Finset (Fin (2 ^ n)))
    (x : Fin (2 ^ n)) :
    dfaDistinguisher (setWords S) n x = setTest S x := by
  unfold dfaDistinguisher setWords setTest
  apply Bool.eq_iff_iff.mpr
  rw [PNP.FiniteAutomata.decideWord_iff, decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨y, hy, hbits⟩
    have hyx : y = x := bitsOfFin_injective n hbits
    subst hyx
    exact Finset.mem_toList.mp hy
  · intro hx
    exact ⟨x, Finset.mem_toList.mpr hx, rfl⟩

/-- **Bridge 1A (`allender87_prg_avoids_compiled_dfa_sparse_set`):**
If `G : PRG s n` fools the compiled finite automaton `FiniteAutomata.compile (setWords S)` to error
`ε` satisfying `ε + |S| / 2 ^ n < 1 / 2 ^ s`, then every pseudorandom string `bitsOfFin n (G.eval z)`
is rejected by the compiled DFA. -/
theorem allender87_prg_avoids_compiled_dfa_sparse_set {s n : ℕ}
    (G : PRG s n) (S : Finset (Fin (2 ^ n))) (ε : ℚ)
    (hFool : Fools G (dfaDistinguisher (setWords S) n) ε)
    (hGap : ε + (S.card : ℚ) / (2 ^ n : ℚ) < (1 : ℚ) / (2 ^ s : ℚ)) :
    ∀ z : Fin (2 ^ s),
      bitsOfFin n (G.eval z) ∉ (PNP.FiniteAutomata.compile (setWords S)).accepts := by
  have hFoolSet : Fools G (setTest S) ε := by
    unfold Fools
    rw [← distAdv_congr G (dfaDistinguisher_setWords_eq_setTest S)]
    exact hFool
  have hDisj := fools_sparse_test_implies_disjoint G S ε hFoolSet hGap
  intro z hAcc
  rw [PNP.FiniteAutomata.compile_accepts] at hAcc
  unfold setWords at hAcc
  rcases List.mem_map.mp hAcc with ⟨y, hy, hbits⟩
  have hyEq : y = G.eval z := bitsOfFin_injective n hbits
  subst hyEq
  exact Finset.disjoint_left.mp hDisj (G.eval_mem_image z) (Finset.mem_toList.mp hy)

/-- **Bridge 1B (`allender87_compiled_dfa_distinguishes_prg_range`):**
Conversely, for every stretching generator `G : PRG s n` (`s < n`), `FiniteAutomata.compile`
produces a regular finite automaton whose language is `{bitsOfFin n x | x ∈ G.image}` and whose
executable decider `dfaDistinguisher (setWords G.image) n` distinguishes `G` from uniform with
exact advantage `1 - |G.image| / 2 ^ n ≥ 1 / 2`. -/
theorem allender87_compiled_dfa_distinguishes_prg_range {s n : ℕ}
    (G : PRG s n) (hStretch : s < n) :
    Language.IsRegular ({w : List Bool | w ∈ setWords G.image} : Language Bool) ∧
    distAdv G (dfaDistinguisher (setWords G.image) n) = 1 - (G.image.card : ℚ) / (2 ^ n : ℚ) ∧
    (1 : ℚ) / 2 ≤ distAdv G (dfaDistinguisher (setWords G.image) n) := by
  have hReg := PNP.FiniteAutomata.list_language_regular (setWords G.image)
  have hEq : distAdv G (dfaDistinguisher (setWords G.image) n) = distAdv G (setTest G.image) :=
    distAdv_congr G (dfaDistinguisher_setWords_eq_setTest G.image)
  have hSharp := prg_cannot_fool_own_range G hStretch
  rw [hEq]
  exact ⟨hReg, hSharp.2.1, hSharp.2.2.2⟩

/-! ## Section 2: Bridge 2 — Primitive-Recursive Peano Proof Verification (`PNP.ComputablePeanoProof`) -/

/-- Concrete `n`-bit Peano proof-checker distinguisher: accepts `x : Fin (2 ^ n)` iff `x.val` is a
valid `Peano` derivation code of sentence code `φ`. -/
def peanoProofDist (φ n : ℕ) : Fin (2 ^ n) → Bool :=
  fun x => PNP.ComputablePeanoProof.checkProofPeanoNat x.val φ

/-- Exact `n`-bit slice of valid `Peano` proof codes for sentence code `φ`. -/
def peanoProofSlice (φ n : ℕ) : Finset (Fin (2 ^ n)) :=
  Finset.univ.filter (fun x => peanoProofDist φ n x = true)

/-- Pointwise agreement between `setTest (peanoProofSlice φ n)` and `peanoProofDist φ n`. -/
theorem setTest_peanoProofSlice_eq (φ n : ℕ) (x : Fin (2 ^ n)) :
    setTest (peanoProofSlice φ n) x = peanoProofDist φ n x := by
  unfold setTest peanoProofSlice
  cases h : peanoProofDist φ n x <;> simp [h]

/-- **Bridge 2A (`allender87_prg_peano_proof_hitting_and_sparse_avoidance`):**
Unites Allender's PRG hitting-set / majority derandomization and sparse-set avoidance with
`ComputablePeanoProof`'s primitive-recursive `Peano` proof verifier:
1. `PrimrecPred` holds for `Peano` provability (`ComputablePeanoProof.primrecPred_proof_peano`).
2. If `G : PRG s n` fools `peanoProofDist φ n` to error `< 1 / 2` and at least half of all `n`-bit
   codes prove `φ`, then `prgHittingTest G (peanoProofDist φ n) = true` and yields an explicit
   seed `z` with `Proof Peano (G.eval z).val φ`.
3. If `G` fools `peanoProofDist φ n` to error `ε < 1 / 6` and at least `2 / 3` of `n`-bit codes
   prove `φ`, then `prgMajority G (peanoProofDist φ n) = true`.
4. If `G` fools `peanoProofDist φ n` to error `ε` with
   `ε + |peanoProofSlice φ n| / 2 ^ n < 1 / 2 ^ s`, then NO output `G.eval z` proves `φ`. -/
theorem allender87_prg_peano_proof_hitting_and_sparse_avoidance {s n : ℕ}
    (G : PRG s n) (φ : ℕ) (ε : ℚ)
    (hFool : Fools G (peanoProofDist φ n) ε) :
    PrimrecPred (fun p : Nat × Nat =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano p.1 p.2) ∧
    (ε < (1 : ℚ) / 2 → (1 : ℚ) / 2 ≤ probAccept (peanoProofDist φ n) →
      prgHittingTest G (peanoProofDist φ n) = true ∧
      ∃ z : Fin (2 ^ s),
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof
          FFL.FirstOrder.Arithmetic.Peano (G.eval z).val φ) ∧
    (ε < (1 : ℚ) / 6 → (2 : ℚ) / 3 ≤ probAccept (peanoProofDist φ n) →
      prgMajority G (peanoProofDist φ n) = true) ∧
    (ε + ((peanoProofSlice φ n).card : ℚ) / (2 ^ n : ℚ) < (1 : ℚ) / (2 ^ s : ℚ) →
      ∀ z : Fin (2 ^ s),
        ¬ FFL.FirstOrder.Arithmetic.Bootstrapping.Proof
            FFL.FirstOrder.Arithmetic.Peano (G.eval z).val φ) := by
  refine ⟨PNP.ComputablePeanoProof.primrecPred_proof_peano, ?_, ?_, ?_⟩
  · intro hEps hHalf
    have hRP := (allender87_prg_rp_hitting_set G (peanoProofDist φ n) ε hFool hEps).1 hHalf
    rcases hRP with ⟨hHit, z, hz⟩
    exact ⟨hHit, z, (PNP.ComputablePeanoProof.checkProofPeanoNat_iff (G.eval z).val φ).mp hz⟩
  · intro hEps hTwoThirds
    exact ((allender87_prg_hitting_set_derand G (peanoProofDist φ n) ε hFool hEps).1 hTwoThirds).2
  · intro hGap z hProof
    have hFoolSlice : Fools G (setTest (peanoProofSlice φ n)) ε := by
      unfold Fools
      rw [distAdv_congr G (setTest_peanoProofSlice_eq φ n)]
      exact hFool
    have hDisj := fools_sparse_test_implies_disjoint G (peanoProofSlice φ n) ε hFoolSlice hGap
    have hMem : G.eval z ∈ peanoProofSlice φ n := by
      unfold peanoProofSlice peanoProofDist
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,
          (PNP.ComputablePeanoProof.checkProofPeanoNat_iff (G.eval z).val φ).mpr hProof⟩
    exact Finset.disjoint_left.mp hDisj (G.eval_mem_image z) hMem

/-- **Bridge 2B (`allender87_prg_peano_falsum_badCode_bridge`):**
For falsum (`φ = 13 = ⌜⊥⌝`), `peanoProofDist 13 n x = true` iff `FiniteObstruction.badCode x.val`;
hence if `peanoProofSlice 13 n` is empty (`probAccept = 0`), any PRG fooling it with `ε < 1 / 2`
satisfies `prgHittingTest G (peanoProofDist 13 n) = false` and avoids `badCode` on every seed. -/
theorem allender87_prg_peano_falsum_badCode_bridge {s n : ℕ}
    (G : PRG s n) (ε : ℚ)
    (hFool : Fools G (peanoProofDist 13 n) ε)
    (hEps : ε < (1 : ℚ) / 2)
    (hNoFalsum : probAccept (peanoProofDist 13 n) = 0) :
    prgHittingTest G (peanoProofDist 13 n) = false ∧
    ∀ z : Fin (2 ^ s), ¬ PNP.FiniteObstruction.badCode (G.eval z).val := by
  have hRP := (allender87_prg_rp_hitting_set G (peanoProofDist 13 n) ε hFool hEps).2 hNoFalsum
  refine ⟨hRP.1, fun z hBad => ?_⟩
  have hTrue : peanoProofDist 13 n (G.eval z) = true :=
    (PNP.ComputablePeanoProof.checkProofPeanoNat_thirteen_iff (G.eval z).val).mpr hBad
  have hFalse := hRP.2 z
  rw [hTrue] at hFalse
  cases hFalse

/-! ## Section 3: Bridge 3 — CKS `APTIME = PSPACE` (`PNP.CKSAPTimeEqPSPACETheorem`) -/

/-- Exact bit-codec identity: `bitsOfFin n x` coincides identically with
`CKSAPTimeEqPSPACETheorem.bitsOf n x.val`. -/
theorem bitsOfFin_eq_cks_bitsOf :
    ∀ (n : ℕ) (x : Fin (2 ^ n)),
      bitsOfFin n x = PNP.CKSAPTimeEqPSPACETheorem.bitsOf n x.val
  | 0, _ => rfl
  | n + 1, x => by
      simp only [bitsOfFin, PNP.CKSAPTimeEqPSPACETheorem.bitsOf]
      congr 1
      exact bitsOfFin_eq_cks_bitsOf n _

/-- Exact value-codec identity: `natOfBits l` coincides identically with
`CKSAPTimeEqPSPACETheorem.bitsVal l`. -/
theorem natOfBits_eq_cks_bitsVal :
    ∀ (l : List Bool), natOfBits l = PNP.CKSAPTimeEqPSPACETheorem.bitsVal l
  | [] => rfl
  | b :: bs => by
      simp only [natOfBits, PNP.CKSAPTimeEqPSPACETheorem.bitsVal, natOfBits_eq_cks_bitsVal bs]

/-- **Bridge 3 (`allender87_prg_derand_and_cks_aptime_pspace_bridge`):**
Unites Allender's PRG derandomization (`BPP ⊆ DTIME(2 ^ s(n) · poly)` via `prgMajority`, giving
`BPP = P` for `O(log n)` seeds) with CKS's concrete `APTIME = PSPACE` simulations,
`TQBF ∈ PSPACE` path-replay evaluator, and `Σ_k ⊆ APTIME ⊆ PSPACE` bounded-alternation hierarchy. -/
theorem allender87_prg_derand_and_cks_aptime_pspace_bridge
    (G : PRGFamily) (c : ℕ) (hLog : G.HasLogSeed c)
    (P : ℕ → Bool) (V : ∀ n, Fin (2 ^ n) → Bool) (timeV : ℕ → ℕ) (ε : ℕ → ℚ)
    (hBPP : ∀ n ≥ 2,
      (P n = true → (2 : ℚ) / 3 ≤ probAccept (V n)) ∧
      (P n = false → probAccept (V n) ≤ (1 : ℚ) / 3))
    (hFool : ∀ n ≥ 2, Fools (G.gen n) (V n) (ε n))
    (hEps : ∀ n ≥ 2, ε n < (1 : ℚ) / 6) :
    -- (1) Allender `O(log n)`-seed PRG deterministic polynomial-time `BPP` simulation:
    (∀ n ≥ 2,
      prgMajority (G.gen n) (V n) = P n ∧
      2 ^ G.seedLen n * (G.timeBound n + timeV n) ≤
        2 ^ c * n ^ c * (G.timeBound n + timeV n)) ∧
    -- (2) Exact bit-string codec agreement with CKS configuration encodings:
    (∀ (n : ℕ) (x : Fin (2 ^ n)),
      bitsOfFin n x = PNP.CKSAPTimeEqPSPACETheorem.bitsOf n x.val) ∧
    -- (3) CKS `APTIME = PSPACE` two-way simulation:
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ),
          ∀ x : List Bool,
            PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init (x.length ^ k + k) [] =
              L x ∧
            ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
              (M.toATM x) M.init (x.length ^ k + k) [] t' q →
              q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
              ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
                d.size ≤ x.length ^ k + k + 1) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    -- (4) CKS `TQBF ∈ PSPACE` path-replay evaluation:
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
        PNP.CKSAPTimeEqPSPACETheorem.qbfATM ⟨qs, f⟩ qs.length [] =
        PNP.SelfReduciblePSPACE.evalQBF qs f) :=
  ⟨allender87_log_seed_bpp_in_p G c hLog P V timeV ε hBPP hFool hEps,
   bitsOfFin_eq_cks_bitsOf,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations,
   fun qs f => (PNP.CKSAPTimeEqPSPACETheorem.qbf_in_dspace qs f).1⟩

/-! ## Section 4: Bridge 4 — `TQBF` Local Downward Self-Reducibility (`PNP.SelfReduciblePSPACE`) -/

/-- Concrete `n`-bit `TQBF` membership distinguisher via `SelfReduciblePSPACE.qbfWord`. -/
def qbfDist (n : ℕ) : Fin (2 ^ n) → Bool :=
  fun x => PNP.SelfReduciblePSPACE.qbfWord (bitsOfFin n x)

/-- Exact `n`-bit slice of true encoded `QBF` words inside `Fin (2 ^ n)`. -/
def qbfSlice (n : ℕ) : Finset (Fin (2 ^ n)) :=
  Finset.univ.filter (fun x => qbfDist n x = true)

/-- Pointwise agreement between `setTest (qbfSlice n)` and `qbfDist n`. -/
theorem setTest_qbfSlice_eq (n : ℕ) (x : Fin (2 ^ n)) :
    setTest (qbfSlice n) x = qbfDist n x := by
  unfold setTest qbfSlice
  cases h : qbfDist n x <;> simp [h]

/-- **Bridge 4A (`allender87_prg_derand_qbf_passes_local_test`):**
If a randomized verifier family `V qs f : Fin (2 ^ n) → Bool` decides `evalQBF qs f` with `2 / 3`
vs `1 / 3` `BPP` margin and `G : PRG s n` fools every `V qs f` to error `ε < 1 / 6`, then the
deterministic PRG-majority candidate `fun qs f => some (prgMajority G (V qs f))` passes the
3-call Bellman local downward self-reducibility test `SelfReduciblePSPACE.qbfLocalTest` on EVERY
quantified formula `(qs, f)`. -/
theorem allender87_prg_derand_qbf_passes_local_test {s n : ℕ}
    (G : PRG s n) (ε : ℚ)
    (V : ∀ (qs : List Bool), PNP.FiniteSearch.Formula qs.length → Fin (2 ^ n) → Bool)
    (hBPP : ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      (PNP.SelfReduciblePSPACE.evalQBF qs f = true → (2 : ℚ) / 3 ≤ probAccept (V qs f)) ∧
      (PNP.SelfReduciblePSPACE.evalQBF qs f = false → probAccept (V qs f) ≤ (1 : ℚ) / 3))
    (hFool : ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length), Fools G (V qs f) ε)
    (hEps : ε < (1 : ℚ) / 6) :
    ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.SelfReduciblePSPACE.qbfLocalTest
        (fun qs' f' => some (prgMajority G (V qs' f'))) qs f = true := by
  rw [PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct]
  intro qs f
  apply congrArg some
  have hD := allender87_prg_hitting_set_derand G (V qs f) ε (hFool qs f) hEps
  cases hEv : PNP.SelfReduciblePSPACE.evalQBF qs f with
  | true => exact (hD.1 ((hBPP qs f).1 hEv)).2
  | false => exact (hD.2 ((hBPP qs f).2 hEv)).2

/-- **Bridge 4B (`allender87_prg_avoids_sparse_qbf_slice`):**
If `G : PRG s n` fools `qbfDist n` to error `ε` with `ε + |qbfSlice n| / 2 ^ n < 1 / 2 ^ s`, then
every pseudorandom output `bitsOfFin n (G.eval z)` is rejected by `SelfReduciblePSPACE.qbfWord`,
paired with strict downward self-reduction shrinkage (`encodeQBF_restrict_length_lt`) and
non-existence of a uniform `QBF`-collapsing oracle solver (`no_uniform_qbf_collapsing_solver`). -/
theorem allender87_prg_avoids_sparse_qbf_slice {s n : ℕ}
    (G : PRG s n) (ε : ℚ)
    (hFool : Fools G (qbfDist n) ε)
    (hGap : ε + ((qbfSlice n).card : ℚ) / (2 ^ n : ℚ) < (1 : ℚ) / (2 ^ s : ℚ)) :
    (∀ z : Fin (2 ^ s), PNP.SelfReduciblePSPACE.qbfWord (bitsOfFin n (G.eval z)) = false) ∧
    (∀ (q : Bool) (qs : List Bool) (f : PNP.FiniteSearch.Formula (q :: qs).length) (b : Bool),
      (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict b)).length <
        (PNP.SelfReduciblePSPACE.encodeQBF (q :: qs) f).length) ∧
    (¬ ∃ e : Nat, ∀ A : List Bool → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) := by
  have hFoolSlice : Fools G (setTest (qbfSlice n)) ε := by
    unfold Fools
    rw [distAdv_congr G (setTest_qbfSlice_eq n)]
    exact hFool
  have hDisj := fools_sparse_test_implies_disjoint G (qbfSlice n) ε hFoolSlice hGap
  refine ⟨fun z => ?_, PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩
  have hNotMem : G.eval z ∉ qbfSlice n := Finset.disjoint_left.mp hDisj (G.eval_mem_image z)
  unfold qbfSlice qbfDist at hNotMem
  rw [Finset.mem_filter] at hNotMem
  cases h : PNP.SelfReduciblePSPACE.qbfWord (bitsOfFin n (G.eval z)) with
  | false => rfl
  | true => exact False.elim (hNotMem ⟨Finset.mem_univ _, h⟩)

/-! ## Section 5: Bridge 5 — Grand Barrier & Constructive Separation Atlas (`PNP.GrandBarrierSynthesis`) -/

/-- **Bridge 5A (`allender87_constructive_and_witness_atlas`):**
Choice-free-friendly unconditional synthesis uniting Allender (1987)'s core theorems and
kernel-checked witnesses with `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`. -/
theorem allender87_constructive_and_witness_atlas :
    -- (1) Allender 1987 Flagship Theorem 1 (Sparse-PRG Dichotomy):
    (∀ (G : PRGFamily) (𝒞 : DistClass) (ε : ℕ → ℚ) (p : ℕ → ℕ) (n : ℕ),
      (∀ D : Fin (2 ^ n) → Bool, 𝒞 n D → Fools (G.gen n) D (ε n)) →
      ε n + (p n : ℚ) / (2 ^ n : ℚ) < (1 : ℚ) / (2 ^ G.seedLen n : ℚ) →
      ∀ L : BitLang, 𝒞 n (L n) → (slice L n).card ≤ p n →
        Disjoint (PRGImageSet G n) (slice L n) ∧
        ∀ z : Fin (2 ^ G.seedLen n), L n ((G.gen n).eval z) = false) ∧
    -- (2) Allender 1987 `P`-Printability ↔ Sparse + Index-Compressible & Rankable + Sparse ⇒ `P`-Printable:
    ((∀ L : BitLang, IsPPrintable L ↔ IsSparseAndIndexCompressible L) ∧
      (∀ L : BitLang, IsPolySparse L → IsPPrintable L)) ∧
    -- (3) Allender 1987 Range-Distinguisher Sharpness & `P/poly` Separation Mechanism:
    ((∀ {s n : ℕ} (G : PRG s n), s < n →
        distAdv G (setTest G.image) = 1 - (G.image.card : ℚ) / (2 ^ n : ℚ) ∧
        (1 : ℚ) / 2 ≤ distAdv G (setTest G.image)) ∧
      (∀ G : PRGFamily,
        (∀ c k : ℕ, ∃ (n : ℕ) (ε : ℚ),
          G.seedLen n < n ∧ ε < (1 : ℚ) / 2 ∧
          ∀ C : BoolCircuit n, C.size ≤ c * (n + 1) ^ k + c → Fools (G.gen n) C.eval ε) →
        ¬ HasPolyCircuits (prgRangeLang G))) ∧
    -- (4) Concrete Kernel-Checked `decide` Witnesses & Orthogonal-Array Sharpness:
    ((parityPRG2to3.image.card = 4 ∧
        distAdv parityPRG2to3 (setTest parityPRG2to3.image) = (1 : ℚ) / 2) ∧
      (linearPRG2to4.image.card = 4 ∧
        distAdv linearPRG2to4 (setTest linearPRG2to4.image) = (3 : ℚ) / 4 ∧
        distAdv linearPRG2to4 (setTest {linearPRG2to4.eval ⟨0, by omega⟩}) = (3 : ℚ) / 16) ∧
      (hadamardPRG3to5.image.card = 8 ∧
        (∀ i j : Fin 5, i ≠ j → distAdv hadamardPRG3to5 (parity2Test i j) = 0) ∧
        distAdv hadamardPRG3to5 (setTest hadamardPRG3to5.image) = (3 : ℚ) / 4) ∧
      (prgMajority linearPRG2to4 bppYesPred4 = true ∧
        prgMajority linearPRG2to4 bppNoPred4 = false) ∧
      (∀ G : PRG 2 4,
        (∀ i : Fin 4, distAdv G (projTest i) = 0) →
        (∀ i j : Fin 4, i ≠ j → distAdv G (parity2Test i j) = 0) → False)) ∧
    -- (5) GrandBarrierSynthesis Constructive Separations (`unconditional_constructive_separations_choice_free`):
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  have hGB := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  refine ⟨fun G 𝒞 ε p n hF hGap => allender87_prg_misses_every_easy_sparse_set G 𝒞 ε p n hF hGap,
    ⟨pPrintable_iff_sparse_and_compressible, fun _ h => rankable_sparse_isPPrintable h⟩,
    ⟨fun G hS => ⟨(prg_cannot_fool_own_range G hS).2.1, (prg_cannot_fool_own_range G hS).2.2.2⟩,
      fun G hF => allender87_prg_implies_not_in_ppoly G hF⟩,
    ⟨⟨parityPRG2to3_witness.1, parityPRG2to3_witness.2.2.2.1⟩,
      ⟨linearPRG2to4_witness.1, linearPRG2to4_witness.2.2.2.2.1,
        linearPRG2to4_witness.2.2.2.2.2⟩,
      ⟨hadamardPRG3to5_witness.1, hadamardPRG3to5_witness.2.2.2.1,
        hadamardPRG3to5_witness.2.2.2.2.1⟩,
      ⟨bpp_majority_derand_decide_witness.2.2.2.2.1,
        bpp_majority_derand_decide_witness.2.2.2.2.2⟩,
      no_fin4_to_fin16_zero_bias_all_pairs⟩,
    ⟨hGB.1, hGB.2.1⟩⟩

/-- **Bridge 5B (`allender87_grand_barrier_and_consequences_synthesis`):**
Full grand-atlas synthesis uniting Allender (1987)'s PRG consequences (`BPP` majority
derandomization, sparse-set avoidance, `K^t` incompressibility, range-distinguisher sharpness) with
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` — contrasting Allender's PRG
avoidance of *sparse* sets against Razborov–Rudich's Natural Proofs *largeness* barrier and the
`1`-sparse anti-large `firstHardTable` escape route (`uniformHits = 1`). -/
theorem allender87_grand_barrier_and_consequences_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Allender 1987 `BPP` Majority Derandomization & `RP` Hitting Sets:
    ((∀ {s n : ℕ} (G : PRG s n) (D : Fin (2 ^ n) → Bool) (ε : ℚ),
        Fools G D ε → ε < (1 : ℚ) / 6 →
        ((2 : ℚ) / 3 ≤ probAccept D → prgMajority G D = true) ∧
        (probAccept D ≤ (1 : ℚ) / 3 → prgMajority G D = false)) ∧
      (∀ {s n : ℕ} (G : PRG s n) (D : Fin (2 ^ n) → Bool) (ε : ℚ),
        Fools G D ε → ε < (1 : ℚ) / 2 →
        (1 : ℚ) / 2 ≤ probAccept D → ∃ z : Fin (2 ^ s), D (G.eval z) = true)) ∧
    -- (2) Allender 1987 Constructive High-`K^t` Incompressibility from PRGs:
    (∀ (G : PRGFamily) (U : Decompressor) (k t : ℕ → ℕ) (ε : ℕ → ℚ) (n : ℕ),
      Fools (G.gen n) (setTest (ktCompressibleSet U n (k n) (t n))) (ε n) →
      ε n ≤ (1 : ℚ) / (2 * (2 ^ G.seedLen n : ℚ)) →
      k n + G.seedLen n + 2 ≤ n →
      ∀ z : Fin (2 ^ G.seedLen n), ¬ IsKtCompressible U (k n) (t n) ((G.gen n).eval z)) ∧
    -- (3) Razborov–Rudich Natural Proofs Barrier vs. `1`-Sparse Anti-Large `firstHardTable`
    --     (from `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`):
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)) ∧
      (∀ n S : Nat, S + 1 ≤ 2 ^ n →
        PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
          (PNP.ConstructiveKarpLipton.firstHardTable n S))) := by
  have hFour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨⟨fun G D ε hF hE =>
        ⟨fun hY => ((allender87_prg_hitting_set_derand G D ε hF hE).1 hY).2,
         fun hN => ((allender87_prg_hitting_set_derand G D ε hF hE).2 hN).2⟩,
      fun G D ε hF hE hH => ((allender87_prg_rp_hitting_set G D ε hF hE).1 hH).2⟩,
    fun G U k t ε n hF hE hExp => allender87_prg_incompressible_of_exponent_gap G U k t ε n hF hE hExp,
    ⟨hFour.2.1.1, hFour.2.1.2, hFour.2.2.2.2.2.1⟩⟩

end PNP.PRGConsequencesAllender87Atlas
