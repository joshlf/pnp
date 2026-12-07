/-
Copyright (c) 2026 Josh Liebow-Feeser.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import PNP.DvM14OracleCommProtocolCore
import PNP.DvM14BlockPackingHittingSetAndSATCore
import PNP.DvM14SparsificationLowerBoundsAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Sparsification Barrier Atlas (Dell & van Melkebeek 2014)

This module unifies the formalization of the Dell–van Melkebeek sparsification and kernelization
lower bounds—Holger Dell and Dieter van Melkebeek, *"Satisfiability Allows No Nontrivial
Sparsification Unless the Polynomial-Time Hierarchy Collapses"*, *Journal of the ACM* 61(4):Art. 24
(2014, `doi:10.1145/2629620`; conference version in *42nd ACM STOC '10*, pp. 251–260,
`doi:10.1145/1806689.1806725`)—and bridges those theorems to five live modules of the surrounding
`PNP` library:

1. **`PNP.FiniteAutomata`**: Every finite-support regular language recognized by a compiled DFA
   belongs to `InP` and therefore admits a `0`-bit `OracleCommProtocol`, contrasting directly with
   the `Ω(n ^ (d - ε))` protocol barrier for `d`-CNF-SAT (`d ≥ 3`) and the `Ω(N ^ (d - ε))`
   barrier for `d`-Hitting Set (`d ≥ 2`).
2. **`PNP.ComputablePeanoProof`**: Pairs the primitive-recursive Peano proof checker
   (`primrecPred_proof_peano`, `primrecRel_proof_peano`, `checkProofPeanoNat_iff`) with the
   `co-NP ⊆ NP/poly` and `PH = Σ_3^P = Π_3^P` collapse triggered by nontrivial sparsification or
   subquadratic Vertex Cover kernelization.
3. **`PNP.CKSAPTimeEqPSPACETheorem`**: Proves a direct compilation theorem
   (`inSigmaP3_compiles_to_sigmaATM_dspace`) sending every `InSigmaP 3` language (and hence every
   `InPH` language under the Yap collapse) to the bounded-alternation machine `sigmaATM` and its
   `PSPACE` depth-first path-replay evaluator `dfsEval` with polynomial stack depth `≤ 3 * (m + 1)`.
4. **`PNP.SelfReduciblePSPACE`**: Contrasts the downward self-reducibility of `QBF`
   (`passesQBFLocalTests_iff_correct`) and one-branch existential witnessing (`sat_one_branch_witness`)
   against the universal one-sided spoofing barrier (`universal_one_sided_spoofing_barrier`),
   uniform `QBF`-collapsing oracle non-existence (`no_uniform_qbf_collapsing_solver`), and
   `d`-CNF-SAT / `d`-Hitting Set sparsification infeasibility.
5. **`PNP.GrandBarrierSynthesis`**: Unites the sparsification barrier with the seven-way
   equivalence for `¬ SATCertificate.InP SATCertificate.satWord`
   (`seven_way_not_inP_satWord_equivalence`).

## Honest Scope Notes

- `inNP_threeCNFSATLang` and the unconditional implication `compLang threeCNFSATLang ∈ InNPPoly`
  from any sub-`n ^ (d - 1 / q)` protocol or sparsifier are proved with zero additional hypotheses.
  The full universal collapse `(∀ Q, InCoNP Q → InNPPoly Q) ∧ PH = Σ_3^P = Π_3^P` takes
  `NPHard threeCNFSATLang` (Cook–Levin `NP`-hardness in the `WordProg` model) as an explicit
  hypothesis.
- Sub-`n ^ (d - ε)` bounds are formalized in pure natural-number form
  `(costFn N) ^ q ≤ C * N ^ (q * d - 1)` for `q ≥ 1` (`ε = 1 / q`), with slice-uniform cost
  depending on `dCNFVarCount w` (respectively `dHSVertCount w`) and polynomial-time clocked
  `WordProg` Player 1.
- One-round sparsification `Sparsifies L L' sizeBound` allows any target language `L'`; its
  compilation `sparsifies_to_protocol` adds `1` sentinel bit (`sizeBound w + 1`), absorbed into
  `2 ^ q * (C + 1)` by `sparsify_bound_add_one`.
- The four executable `decide` witnesses verify concrete finite instances of `d = 2` Vertex Cover
  packing (SAT and exhaustive UNSAT), `d = 3` `3`-CNF-SAT Tseitin OR-chain packing, and product-set
  transcript halving.
-/

namespace PNP.SparsificationBarrierDellVanMelkebeek14Atlas

open PNP.DvM14OracleCommProtocolCore
open PNP.DvM14BlockPackingHittingSetAndSATCore
open PNP.DvM14SparsificationLowerBoundsAndSharpnessTheorem

/-! ## Section 1: Bridge 1 (`PNP.FiniteAutomata`) — Regular Languages Have `0`-Bit Protocols -/

/-- Concrete `WordProg` testing exact membership in an explicit finite list of binary words. -/
def memListProg : List Word → WordProg
  | [] => .const [false]
  | u :: tl => (WordProg.eqW .id (.const u)).orB (memListProg tl)

/-- `memListProg words` accepts `w` if and only if `w ∈ words`. -/
theorem accepts_memListProg (words : List Word) (w : Word) :
    (memListProg words).accepts w = true ↔ w ∈ words := by
  induction words with
  | nil =>
    simp [memListProg, WordProg.accepts, WordProg.eval, wordToBool]
  | cons u tl ih =>
    simp only [memListProg, WordProg.accepts_orB, Bool.or_eq_true, List.mem_cons]
    have heq : (WordProg.eqW .id (.const u)).accepts w = true ↔ w = u := by
      by_cases h : w = u <;> simp [WordProg.accepts, WordProg.eval, wordToBool_singleton, h]
    rw [heq, ih]

/-- Every finite-support regular language recognized by `PNP.FiniteAutomata.compile words`
belongs to `InP`. -/
theorem finiteAutomata_list_lang_inP (words : List Word) :
    InP (fun w => w ∈ (PNP.FiniteAutomata.compile words).accepts) := by
  obtain ⟨T, hT⟩ := (memListProg words).exists_clock
  refine ⟨memListProg words, T, hT, fun w => ?_⟩
  dsimp only
  rw [PNP.FiniteAutomata.compile_accepts, accepts_memListProg]

/-- Every finite-support regular language recognized by `PNP.FiniteAutomata.compile words` admits
a `0`-bit clocked `OracleCommProtocol`. -/
noncomputable def finiteAutomata_list_lang_zero_cost_protocol (words : List Word) :
    OracleCommProtocol (fun w => w ∈ (PNP.FiniteAutomata.compile words).accepts) (fun _ => 0) :=
  inP_admits_zero_cost_protocol (finiteAutomata_list_lang_inP words)

/-- **Bridge 1 (`PNP.FiniteAutomata`)**: Finite-support DFA languages are regular, executable via
`decideWord`, belong to `InP`, and possess `0`-bit oracle communication protocols (and every finite
diagonal language is regular), contrasting directly with the `Ω(n ^ (d - 1 / q))` protocol lower
bound for `d`-CNF-SAT (`d ≥ 3`) and `Ω(N ^ (d - 1 / q))` for `d`-Hitting Set (`d ≥ 2`). -/
theorem bridge_finiteAutomata_regular_vs_sparsification :
    (∀ words : List Word,
      Language.IsRegular ({w | w ∈ words} : Language Bool) ∧
      InP (fun w => w ∈ (PNP.FiniteAutomata.compile words).accepts) ∧
      Nonempty (OracleCommProtocol (fun w => w ∈ (PNP.FiniteAutomata.compile words).accepts)
        (fun _ => 0)) ∧
      ∀ w : Word, PNP.FiniteAutomata.decideWord words w = true ↔ w ∈ words) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({w | PNP.FiniteDiagonal.language run p w = true} : Language Bool)) := by
  refine ⟨fun words => ?_, fun run p => PNP.FiniteAutomata.diagonal_language_regular run p⟩
  exact ⟨PNP.FiniteAutomata.list_language_regular words,
    finiteAutomata_list_lang_inP words,
    ⟨finiteAutomata_list_lang_zero_cost_protocol words⟩,
    fun w => PNP.FiniteAutomata.decideWord_iff words w⟩

/-! ## Section 2: Bridge 2 (`PNP.ComputablePeanoProof`) — Proof Checking & Collapse Contrast -/

/-- **Bridge 2 (`PNP.ComputablePeanoProof`)**: Primitive-recursive Peano proof checking
(`checkProofPeanoNat`, `primrecPred_proof_peano`, `primrecRel_proof_peano`, `primrecPred_badCode`)
paired with the Dell–van Melkebeek collapse: any `O(n ^ (d - 1 / q))`-bit sparsification for
`d`-CNF-SAT (`d ≥ 3`) or `O(N ^ (2 - 1 / q))`-bit kernel for Vertex Cover collapses
`co-NP ⊆ NP/poly` and `PH = Σ_3^P = Π_3^P` (under `NPHard threeCNFSATLang`). -/
theorem bridge_computablePeanoProof_and_sparsification_collapse :
    PrimrecPred (fun p : Nat × Nat => FFL.FirstOrder.Arithmetic.Bootstrapping.Proof
      FFL.FirstOrder.Arithmetic.Peano p.1 p.2) ∧
    PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
      FFL.FirstOrder.Arithmetic.Peano) ∧
    PrimrecPred PNP.FiniteObstruction.badCode ∧
    (∀ d φ : Nat, PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ) ∧
    (∀ {d q C : Nat}, 3 ≤ d → 1 ≤ q → NPHard threeCNFSATLang →
      ∀ {L' : Lang} {sizeFn : Nat → Nat},
        Sparsifies (dCNFSATLang d) L' (fun w => sizeFn (dCNFVarCount w)) →
        (∀ N : Nat, 1 ≤ N → (sizeFn N) ^ q ≤ C * N ^ (q * d - 1)) →
        InNPPoly (compLang threeCNFSATLang) ∧
        (∀ Q : Lang, InCoNP Q → InNPPoly Q) ∧
        (∀ Q : Lang, InPH Q ↔ InSigmaP 3 Q) ∧
        (∀ Q : Lang, InSigmaP 3 Q ↔ InPiP 3 Q)) :=
  ⟨PNP.ComputablePeanoProof.primrecPred_proof_peano,
   PNP.ComputablePeanoProof.primrecRel_proof_peano,
   PNP.ComputablePeanoProof.primrecPred_badCode,
   fun d φ => PNP.ComputablePeanoProof.checkProofPeanoNat_iff d φ,
   fun {_ _ _} hd hq hHard {_ _} S hsub =>
     dvm14_dCNFSAT_no_nontrivial_sparsification hd hq hHard S hsub⟩

/-! ## Section 3: Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`) — `Σ_3^P` to `sigmaATM` (`PSPACE`) -/

/-- Fixed-length `(B + 1)`-bit prefix-padded encoding of a word `y` with `y.length ≤ B`, inverted
by `decodeSparsifyStream`. -/
def encodeFixedBlock (B : Nat) (y : Word) : Word :=
  List.replicate (B - y.length) false ++ true :: y.reverse

/-- If `y.length ≤ B`, then `encodeFixedBlock B y` has exact length `B + 1` and decodes back to
`y` via `decodeSparsifyStream`. -/
theorem encodeFixedBlock_spec {B : Nat} {y : Word} (hy : y.length ≤ B) :
    (encodeFixedBlock B y).length = B + 1 ∧
    decodeSparsifyStream (encodeFixedBlock B y) = y := by
  unfold encodeFixedBlock
  refine ⟨?_, decodeSparsifyStream_spec (B - y.length) y⟩
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_reverse]
  omega

/-- Concrete `Σ_3^P` block verifier translating `3` fixed-length witness blocks `[z₁, z₂, z₃]`
into `WordProg` evaluation with exact intermediate length guards. -/
def sigma3BlockVerifier (M : WordProg) (p₁ p₂ p₃ : PolyBound) (x : Word) :
    List Word → Bool
  | [z₁, z₂, z₃] =>
    let y₁ := decodeSparsifyStream z₁
    let y₂ := decodeSparsifyStream z₂
    let y₃ := decodeSparsifyStream z₃
    let u₁ := pairWord x y₁
    let u₂ := pairWord u₁ y₂
    decide (y₁.length ≤ p₁.eval x.length) &&
      (!decide (y₂.length ≤ p₂.eval u₁.length) ||
        (decide (y₃.length ≤ p₃.eval u₂.length) && M.accepts (pairWord u₂ y₃)))
  | _ => false

/-- **Compilation Theorem (`InSigmaP 3 → sigmaATM / PSPACE`)**: Every language `L` in `InSigmaP 3`
admits a uniform polynomial block-length bound `mBound : PolyBound` and a per-input Boolean
verifier `V : Word → List Word → Bool` such that for every input `x : Word` with
`m = mBound.eval x.length`, the `3`-block alternating machine `sigmaATM m (V x)` and its
depth-first `PSPACE` path-replay evaluator `dfsEval` decide `L x` with stack depth at most
`3 * (m + 1)` and binary branching (`< 2`). -/
theorem inSigmaP3_compiles_to_sigmaATM_dspace {L : Lang} (hL : InSigmaP 3 L) :
    ∃ (mBound : PolyBound) (V : Word → List Word → Bool),
      ∀ x : Word,
        let m := mBound.eval x.length
        (PNP.CKSAPTimeEqPSPACETheorem.QPred m (V x) 3 true [] ↔ L x) ∧
        (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m (V x)) ⟨3, true, [], []⟩ (3 * (m + 1)) [] =
            true ↔ L x) ∧
        (∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m (V x)) ⟨3, true, [], []⟩ (3 * (m + 1)) [] t' q →
          q.length ≤ 3 * (m + 1) ∧ ∀ i ∈ q, i < 2) := by
  obtain ⟨B₂, p₁, hB₂, hL_iff⟩ := hL
  obtain ⟨B₁, p₂, hB₁, hB₂_iff⟩ := hB₂
  obtain ⟨B₀, p₃, hB₀, hB₁_iff⟩ := hB₁
  obtain ⟨M, _, _, hB₀_iff⟩ := hB₀
  let len₁ : PolyBound := ((PolyBound.linear 2).add p₁).add (PolyBound.const 2)
  let p₂X : PolyBound := p₂.comp len₁
  let len₂ : PolyBound := ((len₁.scale 2).add p₂X).add (PolyBound.const 2)
  let p₃X : PolyBound := p₃.comp len₂
  let bMax : PolyBound := (p₁.add p₂X).add p₃X
  let mBound : PolyBound := bMax.add (PolyBound.const 1)
  refine ⟨mBound, sigma3BlockVerifier M p₁ p₂ p₃, fun x => ?_⟩
  set m := mBound.eval x.length
  have hm_ge_bMax : bMax.eval x.length + 1 ≤ m := by
    have h1 := bMax.le_add (PolyBound.const 1) x.length
    have hc : 1 ≤ (PolyBound.const 1).eval x.length := by simp [PolyBound.const, PolyBound.eval]
    change bMax.eval x.length + 1 ≤ (bMax.add (PolyBound.const 1)).eval x.length
    omega
  have hm_ge_one : 1 ≤ m := by omega
  have hp1_le : p₁.eval x.length ≤ m - 1 := by
    have h2 : (p₁.add p₂X).eval x.length + p₃X.eval x.length ≤ bMax.eval x.length :=
      (p₁.add p₂X).le_add p₃X x.length
    have h3 : p₁.eval x.length + p₂X.eval x.length ≤ (p₁.add p₂X).eval x.length :=
      p₁.le_add p₂X x.length
    omega
  have hp2_le : ∀ {y₁ : Word}, y₁.length ≤ p₁.eval x.length →
      p₂.eval (pairWord x y₁).length ≤ m - 1 := by
    intro y₁ hy₁
    have hlen_u1 : (pairWord x y₁).length ≤ len₁.eval x.length := by
      have hpair : (pairWord x y₁).length = 2 * x.length + 2 + y₁.length := by
        simp [pairWord, encWord_length]
      have ha1 := (PolyBound.linear 2).le_add p₁ x.length
      have ha2 : ((PolyBound.linear 2).add p₁).eval x.length + (PolyBound.const 2).eval x.length ≤
          len₁.eval x.length :=
        ((PolyBound.linear 2).add p₁).le_add (PolyBound.const 2) x.length
      have hl : 2 * x.length ≤ (PolyBound.linear 2).eval x.length := by
        simp [PolyBound.linear, PolyBound.eval]; omega
      have hc2 : 2 ≤ (PolyBound.const 2).eval x.length := by simp [PolyBound.const, PolyBound.eval]
      omega
    have hp2_comp : p₂.eval (pairWord x y₁).length ≤ p₂X.eval x.length :=
      le_trans (p₂.eval_mono hlen_u1) (p₂.le_comp len₁ x.length)
    have h2 : (p₁.add p₂X).eval x.length + p₃X.eval x.length ≤ bMax.eval x.length :=
      (p₁.add p₂X).le_add p₃X x.length
    have h3 : p₁.eval x.length + p₂X.eval x.length ≤ (p₁.add p₂X).eval x.length :=
      p₁.le_add p₂X x.length
    omega
  have hp3_le : ∀ {y₁ y₂ : Word}, y₁.length ≤ p₁.eval x.length →
      y₂.length ≤ p₂.eval (pairWord x y₁).length →
      p₃.eval (pairWord (pairWord x y₁) y₂).length ≤ m - 1 := by
    intro y₁ y₂ hy₁ hy₂
    have hlen_u1 : (pairWord x y₁).length ≤ len₁.eval x.length := by
      have hpair : (pairWord x y₁).length = 2 * x.length + 2 + y₁.length := by
        simp [pairWord, encWord_length]
      have ha1 := (PolyBound.linear 2).le_add p₁ x.length
      have ha2 : ((PolyBound.linear 2).add p₁).eval x.length + (PolyBound.const 2).eval x.length ≤
          len₁.eval x.length :=
        ((PolyBound.linear 2).add p₁).le_add (PolyBound.const 2) x.length
      have hl : 2 * x.length ≤ (PolyBound.linear 2).eval x.length := by
        simp [PolyBound.linear, PolyBound.eval]; omega
      have hc2 : 2 ≤ (PolyBound.const 2).eval x.length := by simp [PolyBound.const, PolyBound.eval]
      omega
    have hy2_le : y₂.length ≤ p₂X.eval x.length :=
      le_trans hy₂ (le_trans (p₂.eval_mono hlen_u1) (p₂.le_comp len₁ x.length))
    have hlen_u2 : (pairWord (pairWord x y₁) y₂).length ≤ len₂.eval x.length := by
      have hpair : (pairWord (pairWord x y₁) y₂).length =
          2 * (pairWord x y₁).length + 2 + y₂.length := by
        simp [pairWord, encWord_length]
      have hs := len₁.eval_scale 2 x.length
      have ha1 := (len₁.scale 2).le_add p₂X x.length
      have ha2 : ((len₁.scale 2).add p₂X).eval x.length + (PolyBound.const 2).eval x.length ≤
          len₂.eval x.length :=
        ((len₁.scale 2).add p₂X).le_add (PolyBound.const 2) x.length
      have hc2 : 2 ≤ (PolyBound.const 2).eval x.length := by simp [PolyBound.const, PolyBound.eval]
      omega
    have hp3_comp : p₃.eval (pairWord (pairWord x y₁) y₂).length ≤ p₃X.eval x.length :=
      le_trans (p₃.eval_mono hlen_u2) (p₃.le_comp len₂ x.length)
    have h2 : (p₁.add p₂X).eval x.length + p₃X.eval x.length ≤ bMax.eval x.length :=
      (p₁.add p₂X).le_add p₃X x.length
    omega
  have hQPred : PNP.CKSAPTimeEqPSPACETheorem.QPred m (sigma3BlockVerifier M p₁ p₂ p₃ x) 3 true [] ↔
      L x := by
    simp only [PNP.CKSAPTimeEqPSPACETheorem.QPred, List.nil_append, List.cons_append]
    rw [hL_iff x]
    constructor
    · rintro ⟨z₁, _, hz₁⟩
      set y₁ := decodeSparsifyStream z₁
      obtain ⟨z₃₀, _, hv₀⟩ := hz₁ (List.replicate m false) (List.length_replicate)
      simp only [sigma3BlockVerifier, Bool.and_eq_true, decide_eq_true_eq] at hv₀
      refine ⟨y₁, hv₀.1, (hB₂_iff (pairWord x y₁)).mpr ?_⟩
      intro y₂ hy₂
      have hy₂_le : y₂.length ≤ m - 1 := le_trans hy₂ (hp2_le hv₀.1)
      have hz₂_spec := encodeFixedBlock_spec hy₂_le
      obtain ⟨z₃, _, hv⟩ := hz₁ (encodeFixedBlock (m - 1) y₂) (by omega)
      simp only [sigma3BlockVerifier, hz₂_spec.2, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hv
      rcases hv.2 with hnot | ⟨hy₃, hM⟩
      · exact absurd hy₂ hnot
      · exact (hB₁_iff _).mpr ⟨decodeSparsifyStream z₃, hy₃, (hB₀_iff _).mpr hM⟩
    · rintro ⟨y₁, hy₁, hB₂y⟩
      have hy₁_le : y₁.length ≤ m - 1 := le_trans hy₁ hp1_le
      have hz₁_spec := encodeFixedBlock_spec hy₁_le
      refine ⟨encodeFixedBlock (m - 1) y₁, by omega, fun z₂ _ => ?_⟩
      set y₂ := decodeSparsifyStream z₂
      by_cases hy₂ : y₂.length ≤ p₂.eval (pairWord x y₁).length
      · obtain ⟨y₃, hy₃, hB₀y⟩ := (hB₁_iff _).mp ((hB₂_iff _).mp hB₂y y₂ hy₂)
        have hy₃_le : y₃.length ≤ m - 1 := le_trans hy₃ (hp3_le hy₁ hy₂)
        have hz₃_spec := encodeFixedBlock_spec hy₃_le
        refine ⟨encodeFixedBlock (m - 1) y₃, by omega, ?_⟩
        simp only [sigma3BlockVerifier, hz₁_spec.2, hz₃_spec.2, Bool.and_eq_true, Bool.or_eq_true,
          decide_eq_true_eq]
        exact ⟨hy₁, Or.inr ⟨hy₃, (hB₀_iff _).mp hB₀y⟩⟩
      · refine ⟨List.replicate m false, List.length_replicate, ?_⟩
        simp only [sigma3BlockVerifier, hz₁_spec.2, Bool.and_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
        exact ⟨hy₁, Or.inl hy₂⟩
  have hdspace :=
    PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m (sigma3BlockVerifier M p₁ p₂ p₃ x) 3 true
  exact ⟨hQPred, hdspace.1.trans hQPred, hdspace.2⟩

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`)**: Under any nontrivial `d`-CNF-SAT sparsification
(`d ≥ 3`) or `d`-Hitting Set kernelization (`d ≥ 2`, assuming `NPHard threeCNFSATLang`), every
language `Q ∈ InPH` collapses to `InSigmaP 3 Q` and therefore compiles directly into a `3`-block
`sigmaATM` / `dfsEval` (`PSPACE`) decider with polynomial stack depth `≤ 3 * (m + 1)`. -/
theorem bridge_cks_ph_collapse_to_sigmaATM_dspace {d q C : Nat}
    (hd : 2 ≤ d) (hq : 1 ≤ q) (hHard : NPHard threeCNFSATLang)
    {L' : Lang} {sizeFn : Nat → Nat}
    (S : Sparsifies (dHSLang d) L' (fun w => sizeFn (dHSVertCount w)))
    (hsub : ∀ N : Nat, 1 ≤ N → (sizeFn N) ^ q ≤ C * N ^ (q * d - 1)) :
    ∀ Q : Lang, InPH Q →
      ∃ (mBound : PolyBound) (V : Word → List Word → Bool),
        ∀ x : Word,
          let m := mBound.eval x.length
          (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
            (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m (V x)) ⟨3, true, [], []⟩ (3 * (m + 1)) [] =
              true ↔ Q x) ∧
          (∀ t' p, PNP.CKSAlternatingTimeVsSpaceCore.Calls
            (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m (V x)) ⟨3, true, [], []⟩ (3 * (m + 1)) [] t'
              p → p.length ≤ 3 * (m + 1) ∧ ∀ i ∈ p, i < 2) := by
  have hcol := dvm14_dHittingSet_and_vertexCover_no_nontrivial_kernel hd hq hHard S hsub
  intro Q hQ
  have hSig3 : InSigmaP 3 Q := (hcol.2.2.1 Q).mp hQ
  obtain ⟨mBound, V, hspec⟩ := inSigmaP3_compiles_to_sigmaATM_dspace hSig3
  exact ⟨mBound, V, fun x => ⟨(hspec x).2.1, (hspec x).2.2⟩⟩

/-! ## Section 4: Bridge 4 (`PNP.SelfReduciblePSPACE`) — `QBF` Self-Reducibility vs. Sparsification -/

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`)**: Contrasts downward self-reducibility of `QBF`
(`passesQBFLocalTests_iff_correct`) and one-branch existential witnessing (`sat_one_branch_witness`)
with the universal one-sided spoofing barrier (`universal_one_sided_spoofing_barrier`), the
non-existence of a uniform solver across `QBF`-collapsing oracles (`no_uniform_qbf_collapsing_solver`),
and the Dell–van Melkebeek Vertex Cover subquadratic kernelization barrier. -/
theorem bridge_selfReduciblePSPACE_vs_sparsification :
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∀ (qs : List Bool), (∀ q ∈ qs, q = true) →
      ∀ (f : PNP.FiniteSearch.Formula qs.length) (a : PNP.FiniteSearch.Assignment qs.length),
        f.eval a = true → PNP.SelfReduciblePSPACE.evalQBF qs f = true) ∧
    (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (∀ {q C : Nat}, 1 ≤ q → NPHard threeCNFSATLang →
      ∀ {L' : Lang} {sizeFn : Nat → Nat},
        Sparsifies vertexCoverLang L' (fun w => sizeFn (dHSVertCount w)) →
        (∀ N : Nat, 1 ≤ N → (sizeFn N) ^ q ≤ C * N ^ (2 * q - 1)) →
        InNPPoly (compLang threeCNFSATLang) ∧
        (∀ Q : Lang, InCoNP Q → InNPPoly Q) ∧
        (∀ Q : Lang, InPH Q ↔ InSigmaP 3 Q) ∧
        (∀ Q : Lang, InSigmaP 3 Q ↔ InPiP 3 Q)) :=
  ⟨fun run => PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct run,
   fun qs hq f a ha => PNP.SelfReduciblePSPACE.sat_one_branch_witness qs hq f a ha,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
   fun {_ _} hq hHard {_ _} S hsub => dvm14_vertexCover_no_subquadratic_kernel hq hHard S hsub⟩

/-! ## Section 5: Bridge 5 (`PNP.GrandBarrierSynthesis`) — Unified Barrier Synthesis -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`)**: Combines the seven-way equivalence for
`¬ SATCertificate.InP SATCertificate.satWord` (`seven_way_not_inP_satWord_equivalence`) with the
exact Dell–van Melkebeek sharpness dichotomy: `2`-CNF-SAT belongs to `InP` (with a `0`-bit
protocol) whereas `d`-CNF-SAT (`d ≥ 3`) admits no `O(n ^ (d - 1 / q))`-bit sparsification unless
`co-NP ⊆ NP/poly` and `PH = Σ_3^P = Π_3^P` (matching the exact `((2 * n + 1) ^ d + 1)`-bit
protocol upper bound). -/
theorem bridge_grandBarrierSynthesis_and_dvm14_sharpness :
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
    ((¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]) ↔
      PNP.CounterexampleSearch.HasComputableBound PNP.SATPerturbation.satCheck) ∧
    (PNP.CounterexampleSearch.HasComputableBound PNP.SATPerturbation.satCheck ↔
      ComputablePred (PNP.CounterexampleSearch.Correct PNP.SATPerturbation.satCheck)) ∧
    InP (dCNFSATLang 2) ∧
    Nonempty (OracleCommProtocol (dCNFSATLang 2) (fun _ => 0)) ∧
    (∀ d : Nat, 1 ≤ d →
      Nonempty (OracleCommProtocol (dCNFSATLang d)
        (fun w => (2 * dCNFVarCount w + 1) ^ d + 1))) ∧
    (∀ (L : Lang) (t : Nat), 1 ≤ t →
      Nonempty (OracleCommProtocol (orLang L (fun _ => t))
        (fun w => (fstWord w).length * t + 1))) := by
  have h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  exact ⟨h7.1, h7.2.1, h7.2.2.1,
    twoCNFSATLang_inP,
    ⟨twoCNFSATLang_zero_cost_protocol⟩,
    fun d hd => ⟨dCNFSAT_trivial_upper_bound_protocol hd⟩,
    fun L t ht => ⟨orLang_full_slice_protocol L ht⟩⟩

/-! ## Section 6: Unified Dell–van Melkebeek (2014) Sparsification Barrier Atlas -/

/-- **Unified Atlas (`dell_van_melkebeek_2014_sparsification_barrier_atlas`)**:
Packages all components of the Dell–van Melkebeek (2014, `doi:10.1145/2629620`; STOC 2010,
`doi:10.1145/1806689.1806725`) sparsification and kernelization lower-bound theory together with
its sharpness theorems, concrete `decide` witnesses, and five public `PNP` library bridges:
1. Product-set transcript halving (`product_set_transcript_halves_uncovered`) and covering
   collapse (`dvm14_or_protocol_implies_coNP_in_NPPoly`) + Yap (1983) collapse
   (`dvm14_coNP_in_NPPoly_implies_ph_eq_sigma3`);
2. `threeCNFSATLang ∈ InNP`, exact `d`-partite block packing for `d`-Hitting Set (`d ≥ 2`) and
   `d`-CNF-SAT (`d ≥ 3`);
3. Flagship lower bounds: no `O(n ^ (d - 1 / q))`-bit protocol or sparsification for `d`-CNF-SAT
   (`d ≥ 3`), and no `O(N ^ (d - 1 / q))`-bit protocol or kernelization for `d`-Hitting Set
   (`d ≥ 2`), including Vertex Cover (`d = 2`), unless `co-NP ⊆ NP/poly` and `PH = Σ_3^P = Π_3^P`;
4. Exact sharpness: `(2 * n + 1) ^ d + 1`-bit protocol for `d`-CNF-SAT, `2`-CNF-SAT ∈ `InP`
   (`0`-bit protocol), product-set halving threshold at `M = |S| ^ t`, and `m * t + 1`-bit
   full-slice protocol for `OR_t(L)`;
5. All four concrete `decide` witnesses and all five live public `PNP` bridges (`FiniteAutomata`,
   `ComputablePeanoProof`, `CKSAPTimeEqPSPACETheorem`, `SelfReduciblePSPACE`,
   `GrandBarrierSynthesis`). -/
theorem dell_van_melkebeek_2014_sparsification_barrier_atlas :
    -- (1) Core membership & Yap collapse:
    InNP threeCNFSATLang ∧
    ((∀ Q : Lang, InCoNP Q → InNPPoly Q) →
      (∀ Q : Lang, InPH Q ↔ InSigmaP 3 Q) ∧ (∀ Q : Lang, InSigmaP 3 Q ↔ InPiP 3 Q)) ∧
    -- (2) Flagship `d`-CNF-SAT (`∀ d ≥ 3`) protocol & sparsification lower bounds:
    (∀ {d q C : Nat}, 3 ≤ d → 1 ≤ q → NPHard threeCNFSATLang →
      ∀ {L' : Lang} {sizeFn : Nat → Nat},
        Sparsifies (dCNFSATLang d) L' (fun w => sizeFn (dCNFVarCount w)) →
        (∀ N : Nat, 1 ≤ N → (sizeFn N) ^ q ≤ C * N ^ (q * d - 1)) →
        InNPPoly (compLang threeCNFSATLang) ∧
        (∀ Q : Lang, InCoNP Q → InNPPoly Q) ∧
        (∀ Q : Lang, InPH Q ↔ InSigmaP 3 Q) ∧
        (∀ Q : Lang, InSigmaP 3 Q ↔ InPiP 3 Q)) ∧
    -- (3) Flagship `d`-Hitting Set (`∀ d ≥ 2`) & Vertex Cover (`d = 2`) kernel lower bounds:
    (∀ {d q C : Nat}, 2 ≤ d → 1 ≤ q → NPHard threeCNFSATLang →
      ∀ {L' : Lang} {sizeFn : Nat → Nat},
        Sparsifies (dHSLang d) L' (fun w => sizeFn (dHSVertCount w)) →
        (∀ N : Nat, 1 ≤ N → (sizeFn N) ^ q ≤ C * N ^ (q * d - 1)) →
        InNPPoly (compLang threeCNFSATLang) ∧
        (∀ Q : Lang, InCoNP Q → InNPPoly Q) ∧
        (∀ Q : Lang, InPH Q ↔ InSigmaP 3 Q) ∧
        (∀ Q : Lang, InSigmaP 3 Q ↔ InPiP 3 Q)) ∧
    (∀ {q C : Nat}, 1 ≤ q → NPHard threeCNFSATLang →
      ∀ {L' : Lang} {sizeFn : Nat → Nat},
        Sparsifies vertexCoverLang L' (fun w => sizeFn (dHSVertCount w)) →
        (∀ N : Nat, 1 ≤ N → (sizeFn N) ^ q ≤ C * N ^ (2 * q - 1)) →
        InNPPoly (compLang threeCNFSATLang) ∧
        (∀ Q : Lang, InCoNP Q → InNPPoly Q) ∧
        (∀ Q : Lang, InPH Q ↔ InSigmaP 3 Q) ∧
        (∀ Q : Lang, InSigmaP 3 Q ↔ InPiP 3 Q)) ∧
    -- (4) Exact sharpness (deduplication bound, `O(n^d)` protocol, `2`-CNF-SAT ∈ `P`, halving):
    (∀ {d : Nat} (φ : DCNF d), φ.Valid →
      ∃ φ' : DCNF d, φ'.numVars = φ.numVars ∧ φ'.Valid ∧
        (∀ α : Nat → Bool, φ'.eval α = φ.eval α) ∧
        φ'.clauses.length ≤ (2 * φ.numVars + 1) ^ d) ∧
    (∀ {d : Nat} (H : DHypergraph d), H.Uniform →
      ∃ H' : DHypergraph d, H'.numVerts = H.numVerts ∧ H'.Uniform ∧
        (∀ B : Nat, HasHittingSet H' B ↔ HasHittingSet H B) ∧
        H'.edges.length ≤ H.numVerts ^ d) ∧
    InP (dCNFSATLang 2) ∧
    (∀ d : Nat, 1 ≤ d →
      Nonempty (OracleCommProtocol (dCNFSATLang d)
        (fun w => (2 * dCNFVarCount w + 1) ^ d + 1))) ∧
    (∀ t : Nat, ∃ (tr : (Fin t → Fin 3) → Fin (3 ^ t)),
      Function.Bijective tr ∧
      let S : Finset (Fin 3) := Finset.univ
      let Dom : Finset (Fin t → Fin 3) := Fintype.piFinset (fun _ : Fin t => S)
      let τ₀ := tr (fun _ => 0)
      let A := Dom.filter (fun v => tr v = τ₀)
      let U := S.filter (fun x => ∀ v ∈ A, ∀ j : Fin t, v j ≠ x)
      A.card = 1 ∧ 2 * U.card > S.card) ∧
    -- (5) Executable `decide` witnesses:
    (hsPackVertCount 2 2 1 1 = 10 ∧ hsPackBudget 2 2 1 1 = 8 ∧
      (dCNFSATPackFormula 3 2 1 1 wit3SATInsts).eval wit3SATAssign = true) ∧
    -- (6) Five live public `PNP` bridges:
    ((∀ words : List Word,
        Language.IsRegular ({w | w ∈ words} : Language Bool) ∧
        InP (fun w => w ∈ (PNP.FiniteAutomata.compile words).accepts)) ∧
      PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano) ∧
      (∀ L : Lang, InSigmaP 3 L →
        ∃ (mBound : PolyBound) (V : Word → List Word → Bool),
          ∀ x : Word,
            let m := mBound.eval x.length
            PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
              (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m (V x)) ⟨3, true, [], []⟩ (3 * (m + 1)) [] =
              true ↔ L x) ∧
      (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
      ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]))) := by
  refine ⟨inNP_threeCNFSATLang,
    dvm14_coNP_in_NPPoly_implies_ph_eq_sigma3,
    fun {_ _ _} hd hq hHard {_ _} S hsub =>
      dvm14_dCNFSAT_no_nontrivial_sparsification hd hq hHard S hsub,
    fun {_ _ _} hd hq hHard {_ _} S hsub =>
      dvm14_dHittingSet_and_vertexCover_no_nontrivial_kernel hd hq hHard S hsub,
    fun {_ _} hq hHard {_ _} S hsub =>
      dvm14_vertexCover_no_subquadratic_kernel hq hHard S hsub,
    fun φ hval => dCNF_dedup_card_le φ hval,
    fun H hunif => dHypergraph_dedup_edges_le H hunif,
    twoCNFSATLang_inP,
    fun d hd => ⟨dCNFSAT_trivial_upper_bound_protocol hd⟩,
    product_set_halving_sharp_at_exact_cardinality,
    ⟨dvm14_witness_vertexCover_packing_sat.1,
     dvm14_witness_vertexCover_packing_sat.2.1,
     dvm14_witness_3CNFSAT_packing.2.2⟩,
    ⟨fun words => ⟨PNP.FiniteAutomata.list_language_regular words,
        finiteAutomata_list_lang_inP words⟩,
     PNP.ComputablePeanoProof.primrecRel_proof_peano,
     fun L hL => by
       obtain ⟨mBound, V, hspec⟩ := inSigmaP3_compiles_to_sigmaATM_dspace hL
       exact ⟨mBound, V, fun x => (hspec x).2.1⟩,
     fun run => PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct run,
     PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩⟩

end PNP.SparsificationBarrierDellVanMelkebeek14Atlas
