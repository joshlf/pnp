/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.McM56UniqueDecodabilityCore
import PNP.McM56McMillanAndSardinasCore
import PNP.McM56EntropyOptimalityTheorem
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.SATTimeSpaceTradeoff
import PNP.GrandBarrierSynthesis
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Atlas: McMillan (1956) Unique Decodability, Kraft–McMillan Equivalence, and Shannon Bounds

This capstone atlas assembles the three McMillan (1956) variable-length coding modules
(`PNP.McM56UniqueDecodabilityCore`, `PNP.McM56McMillanAndSardinasCore`,
`PNP.McM56EntropyOptimalityTheorem`) and connects them through five live cross-module bridges
across the automata, alternation, `PSPACE`, time–space tradeoff, and barrier-synthesis modules
of this repository:

1. **Finite-Automata Codeword Compilation (`mcm56_finite_automata_codebook_bridge`):**
   Bridges `PNP.FiniteAutomata`, proving that for any finite codebook `c : CodeBook S Γ`,
   `FiniteAutomata.compile` produces an explicit finite-state DFA recognizing the exact codeword
   language `codewordSet c` (decided by `FiniteAutomata.decideWord`), and characterizing unique
   decodability of `c` directly via unambiguous factorization over `(compile L).accepts`.
2. **Sardinas–Patterson Suffix Reachability in `NL ⊆ ATIME(O(log² N)) ⊆ PSPACE`
   (`mcm56_sardinas_patterson_cks_savitch_bridge`):**
   Bridges `PNP.CKSAPTimeEqPSPACETheorem`, compiling the Sardinas–Patterson dangling-suffix graph
   of any finite codebook `c` into a nondeterministic configuration-graph machine `spATM` on a
   finite universe `U` of size `≤ 1 + ∑ a, (c.encode a).length`, and applying
   `CKSAPTimeEqPSPACETheorem.accepts_iff_savitch` directly to decide ambiguity via `savitchATM`
   over `W = Nat.size U.card` bits in alternating depth `W * (W + 2) + W + 1`, alongside the CKS
   class inclusions (`PSPACE ⊆ NPSPACE`, `APTIME` complement closure).
3. **Decidable Unique Decodability vs. `PSPACE`-Complete `QBF`
   (`mcm56_sardinas_vs_self_reducible_qbf_bridge`):**
   Bridges `PNP.SelfReduciblePSPACE`, contrasting the computable Sardinas–Patterson decider
   (`decideUniquelyDecodable_iff`) and McMillan–Kraft length equivalence
   (`mcm56_ud_length_iff_prefix_length`) against `qbfWord_primrec`, `bstarQBF_collapsing`, and
   `no_uniform_qbf_collapsing_solver`.
4. **Prefix-Free Self-Delimiting Tape Codecs and Counting Limits
   (`mcm56_kraft_vs_sat_timespace_codec_bridge`):**
   Bridges `PNP.SATTimeSpaceTradeoff`, proving directly that `SATTimeSpaceTradeoff.encSym`
   (`none ↦ 00`, `some false ↦ 01`, `some true ↦ 10`) forms a zero-delay binary prefix-free
   (hence uniquely decodable) codebook with exact Kraft sum `3 / 4 < 1`—leaving exact slack
   `1 / 4` for the reserved `[true, true]` list delimiter in `SATTimeSpaceTradeoff.encSymList`—and
   pairing Kraft–McMillan counting bounds with `encodeSpaceConfig_injective` and
   `indirect_diag_barrier_model`.
5. **Grand Barrier Synthesis (`mcm56_unique_decodability_grand_atlas`):**
   Bridges `PNP.GrandBarrierSynthesis`, uniting McMillan's inequality, McMillan–Kraft equivalence,
   Sardinas–Patterson soundness/completeness/decidability, Gibbs & Shannon noiseless source-coding
   bounds with Shannon–Fano upper bound and dyadic attainment, strict code-class and decoding-delay
   separations with kernel-verified witnesses, and the repository's `¬ InP satWord` equivalence and
   four-barrier synthesis.

## Prior Art and Honest Scope

- **Prior-art credit:** Formalizations of prefix-free codes, Huffman coding, and information-theoretic
  entropy exist in the Isabelle/HOL Archive of Formal Proofs (`Huffman`, `Prefix_Free_Code`) and in
  Coq (`infotheo`). This development provides a self-contained Lean 4 formalization of Kraft's
  inequality and constructive converse, Brockway McMillan's 1956 polynomial-power theorem for
  arbitrary uniquely decodable codes, the Sardinas–Patterson dangling-suffix algorithm and
  kernel-verified computable decider, Gibbs' inequality and Shannon's noiseless source-coding
  bounds with dyadic attainment, unbounded decoding delay witnesses, and live bridges to the
  repository's automata and complexity infrastructure.
- **Honest scope:**
  - McMillan's inequality (`mcm56_mcmillan_inequality`), Kraft's characterization, and the
    Sardinas–Patterson decider are proved purely over `ℕ` and `ℚ` with elementary algebraic
    arguments and zero real analysis.
  - Gibbs' inequality and Shannon's noiseless source-coding bounds
    (`mcm56_gibbs_and_shannon_noiseless_bound`) use `Real.log` / `Real.logb` over `ℝ`.
  - Optimal Huffman tree construction minimizing expected length among integer-length prefix codes
    is a natural next-step extension not included in this four-module development.

## References

- Brockway McMillan (1956), *Two inequalities implied by unique decipherability*,
  IRE Transactions on Information Theory 2(4):115–116 (`doi:10.1109/tit.1956.1056818`).
- Leon G. Kraft (1949), *A device for quantizing, grouping, and coding amplitude-modulated pulses*,
  M.S. thesis, MIT.
- August A. Sardinas and George W. Patterson (1953), *A necessary and sufficient condition for
  unique decomposition of coded messages*, IRE Convention Record, Part 8, pp. 104–108.
- Claude E. Shannon (1948), *A mathematical theory of communication*, Bell System Technical
  Journal 27(3):379–423 and 27(4):623–656.
-/

namespace PNP
namespace UniqueDecodabilityMcMillan56Atlas

open McM56UniqueDecodabilityCore
open McM56McMillanAndSardinasCore
open McM56EntropyOptimalityTheorem
open FiniteAutomata
open CKSAlternatingTMCore
open CKSAlternatingTimeVsSpaceCore
open CKSAPTimeEqPSPACETheorem
open SelfReduciblePSPACE
open SATTimeSpaceTradeoff
open GrandBarrierSynthesis
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-! ## Bridge 1: `PNP.FiniteAutomata` Codeword Compilation and Unambiguous Concatenation -/

/-- **Live Bridge 1 (`mcm56_finite_automata_codebook_bridge`):**
Connects `PNP.FiniteAutomata.compile`, `decideWord`, and `list_language_regular` directly to
finite variable-length codebooks:
1. For any finite codebook `c : CodeBook S Γ`, `FiniteAutomata.compile (codewordSet c).toList`
   is an explicit finite-state DFA whose accepted language equals `{w | w ∈ codewordSet c}`,
   decided by `FiniteAutomata.decideWord`, and the codeword language is regular.
2. `IsUniquelyDecodable c` holds iff `IsNonSingular c` and every string in the Kleene closure of
   the compiled DFA's accepted language has a unique factorization into accepted codewords. -/
theorem mcm56_finite_automata_codebook_bridge {S Γ : Type} [Fintype S] [DecidableEq Γ]
    (c : CodeBook S Γ) :
    let L := (codewordSet c).toList
    ((∀ w : List Γ, w ∈ (FiniteAutomata.compile L).accepts ↔ w ∈ codewordSet c) ∧
      (∀ w : List Γ, FiniteAutomata.decideWord L w = true ↔ w ∈ codewordSet c) ∧
      ∃ (Q : Type) (_ : Fintype Q) (M : DFA Γ Q),
        ∀ w : List Γ, w ∈ M.accepts ↔ w ∈ codewordSet c) ∧
    (IsUniquelyDecodable c ↔
      IsNonSingular c ∧
      ∀ xs ys : List (List Γ),
        (∀ x ∈ xs, x ∈ (FiniteAutomata.compile L).accepts) →
        (∀ y ∈ ys, y ∈ (FiniteAutomata.compile L).accepts) →
        xs.flatten = ys.flatten → xs = ys) := by
  intro L
  have hacc : ∀ w : List Γ, w ∈ (FiniteAutomata.compile L).accepts ↔ w ∈ codewordSet c := by
    intro w
    rw [FiniteAutomata.compile_accepts]
    exact Finset.mem_toList
  refine ⟨⟨hacc, ?_, ?_⟩, ?_⟩
  · intro w
    rw [FiniteAutomata.decideWord_iff]
    exact Finset.mem_toList
  · obtain ⟨Q, hF, M, hM⟩ := FiniteAutomata.list_language_regular L
    refine ⟨Q, hF, M, fun w => ?_⟩
    rw [hM]
    exact Finset.mem_toList
  · rw [isUniquelyDecodable_iff_nonSingular_and_udSet c]
    unfold IsUDSet
    constructor
    · rintro ⟨hns, hud⟩
      refine ⟨hns, fun xs ys hxs hys hflat => hud xs ys ?_ ?_ hflat⟩
      · intro x hx; exact (hacc x).mp (hxs x hx)
      · intro y hy; exact (hacc y).mp (hys y hy)
    · rintro ⟨hns, hud⟩
      refine ⟨hns, fun xs ys hxs hys hflat => hud xs ys ?_ ?_ hflat⟩
      · intro x hx; exact (hacc x).mpr (hxs x hx)
      · intro y hy; exact (hacc y).mpr (hys y hy)

/-! ## Bridge 2: Sardinas–Patterson Suffix Graph in `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- Nondeterministic configuration-graph machine `spATM C` for Sardinas–Patterson ambiguity
detection over `Option (List Γ)`: `none` launches nondeterministically into `spSet C 1`;
`some w` accepts if `w ∈ C`, and otherwise transitions nondeterministically along `spStep C {w}`. -/
noncomputable def spATM {Γ : Type} [DecidableEq Γ] (C : Finset (List Γ)) :
    ATM (Option (List Γ)) where
  mode
    | none => .exist
    | some w => if w ∈ C then .acc else .exist
  next
    | none => (spSet C 1).toList.map some
    | some w => (spStep C {w}).toList.map some

/-- Finite configuration universe of `spATM C`: `{none}` together with all proper nonempty
suffixes of codewords in `C`. -/
def spUniverse {Γ : Type} [DecidableEq Γ] (C : Finset (List Γ)) : Finset (Option (List Γ)) :=
  insert none ((properSuffixes C).image some)

/-- The Sardinas–Patterson configuration machine `spATM C` has no universal states. -/
theorem spATM_isNondet {Γ : Type} [DecidableEq Γ] (C : Finset (List Γ)) :
    (spATM C).IsNondet := by
  intro q
  cases q with
  | none =>
    change Mode.exist ≠ Mode.univ
    decide
  | some w =>
    dsimp only [spATM]
    split_ifs <;> decide

/-- Cardinality bound on `spUniverse (codewordSet c)`: at most `1 + ∑ a, (c.encode a).length`. -/
theorem card_spUniverse_le {S Γ : Type} [Fintype S] [DecidableEq Γ] (c : CodeBook S Γ) :
    (spUniverse (codewordSet c)).card ≤ 1 + ∑ a : S, (c.encode a).length := by
  have h1 : (spUniverse (codewordSet c)).card ≤ ((properSuffixes (codewordSet c)).image some).card + 1 :=
    Finset.card_insert_le _ _
  have h2 : ((properSuffixes (codewordSet c)).image some).card ≤ (properSuffixes (codewordSet c)).card :=
    Finset.card_image_le
  have h3 := card_properSuffixes_codewordSet_le c
  omega

/-- Every configuration reachable from `none` in `spATM C` lies inside `spUniverse C`. -/
theorem spATM_reach_mem_universe {Γ : Type} [DecidableEq Γ] (C : Finset (List Γ)) :
    ∀ (n : ℕ) (d : Option (List Γ)), (spATM C).Reach n none d → d ∈ spUniverse C := by
  have hclosed : ∀ (n : ℕ) (c d : Option (List Γ)),
      c ∈ spUniverse C → (spATM C).Reach n c d → d ∈ spUniverse C := by
    intro n c d hc hr
    induction hr with
    | refl _ => exact hc
    | @step c d' e n _ hd _ ih =>
      apply ih
      cases c with
      | none =>
        simp only [spATM, List.mem_map, Finset.mem_toList] at hd
        rcases hd with ⟨w, hw, rfl⟩
        exact Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem some (spSet_subset_properSuffixes C le_rfl hw))
      | some u =>
        simp only [spATM, List.mem_map, Finset.mem_toList] at hd
        rcases hd with ⟨w, hw, rfl⟩
        exact Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem some (Finset.mem_filter.mp hw).1)
  intro n d hr
  exact hclosed n none d (Finset.mem_insert_self none _) hr

/-- `spATM C` accepts `none` iff some dangling-suffix layer `spSet C k` (`k ≥ 1`) intersects `C`. -/
theorem spATM_accepts_iff {Γ : Type} [DecidableEq Γ] (C : Finset (List Γ)) :
    (spATM C).Accepts none ↔ ∃ k : ℕ, 1 ≤ k ∧ ¬ Disjoint C (spSet C k) := by
  constructor
  · intro hacc
    have hfrom : ∀ (c : Option (List Γ)), (spATM C).Accepts c →
        ∀ (w : List Γ) (k : ℕ), 1 ≤ k → c = some w → w ∈ spSet C k →
          ∃ m : ℕ, 1 ≤ m ∧ ¬ Disjoint C (spSet C m) := by
      intro c hc
      induction hc with
      | @acc c hm =>
        intro w k hk hEq hwS
        subst hEq
        dsimp only [spATM] at hm
        split_ifs at hm with hwC
        exact ⟨k, hk, Finset.not_disjoint_iff.mpr ⟨w, hwC, hwS⟩⟩
      | @exist c d hm hd _ ih =>
        intro w k hk hEq hwS
        subst hEq
        simp only [spATM, List.mem_map, Finset.mem_toList] at hd
        rcases hd with ⟨v, hvStep, rfl⟩
        have hvNext : v ∈ spSet C (k + 1) :=
          spStep_mono C (Finset.singleton_subset_iff.mpr hwS) hvStep
        exact ih v (k + 1) (by omega) rfl hvNext
      | @univ c hm _ _ =>
        exact absurd hm (spATM_isNondet C c)
    cases hacc with
    | acc hm => cases hm
    | univ hm _ => cases hm
    | exist _ hd hsub =>
      simp only [spATM, List.mem_map, Finset.mem_toList] at hd
      rcases hd with ⟨w, hw1, rfl⟩
      exact hfrom (some w) hsub w 1 le_rfl rfl hw1
  · rintro ⟨k, hk, hndisj⟩
    -- Any accepted dangling suffix at layer `k ≥ 1` pulls back to acceptance at `none`.
    have hpull : ∀ (j : ℕ), 1 ≤ j → ∀ (w : List Γ),
        w ∈ spSet C j → (spATM C).Accepts (some w) → (spATM C).Accepts none := by
      intro j
      induction j with
      | zero => intro hj; omega
      | succ j ih =>
        intro _ w hw hjAcc
        cases j with
        | zero =>
          refine ATM.Accepts.exist rfl ?_ hjAcc
          simp only [spATM, List.mem_map, Finset.mem_toList]
          exact ⟨w, hw, rfl⟩
        | succ j' =>
          -- `w ∈ spStep C (spSet C (j' + 1))` comes from some single `u ∈ spSet C (j' + 1)`.
          change w ∈ spStep C (spSet C (j' + 1)) at hw
          rw [spStep, Finset.mem_filter] at hw
          rcases hw with ⟨hwP, ⟨c₀, hc₀C, hc₀w⟩ | ⟨s, hsS, hswC⟩⟩
          · have hwFrom : w ∈ spStep C {c₀ ++ w} := by
              simp only [spStep, Finset.mem_filter, Finset.mem_singleton]
              exact ⟨hwP, Or.inl ⟨c₀, hc₀C, rfl⟩⟩
            have huAcc : (spATM C).Accepts (some (c₀ ++ w)) := by
              by_cases huC : c₀ ++ w ∈ C
              · exact ATM.Accepts.acc (by simp [spATM, huC])
              · refine ATM.Accepts.exist (by simp [spATM, huC]) ?_ hjAcc
                simp only [spATM, List.mem_map, Finset.mem_toList]
                exact ⟨w, hwFrom, rfl⟩
            exact ih (Nat.succ_le_succ (Nat.zero_le j')) (c₀ ++ w) hc₀w huAcc
          · have hwFrom : w ∈ spStep C {s} := by
              simp only [spStep, Finset.mem_filter, Finset.mem_singleton]
              exact ⟨hwP, Or.inr ⟨s, rfl, hswC⟩⟩
            have hsAcc : (spATM C).Accepts (some s) := by
              by_cases hsC : s ∈ C
              · exact ATM.Accepts.acc (by simp [spATM, hsC])
              · refine ATM.Accepts.exist (by simp [spATM, hsC]) ?_ hjAcc
                simp only [spATM, List.mem_map, Finset.mem_toList]
                exact ⟨w, hwFrom, rfl⟩
            exact ih (Nat.succ_le_succ (Nat.zero_le j')) s hsS hsAcc
    rcases Finset.not_disjoint_iff.mp hndisj with ⟨w, hwC, hwS⟩
    have hwAcc : (spATM C).Accepts (some w) := ATM.Accepts.acc (by simp [spATM, hwC])
    exact hpull k hk w hwS hwAcc

/-- **Live Bridge 2 (`mcm56_sardinas_patterson_cks_savitch_bridge`):**
Connects the Sardinas–Patterson suffix graph directly to `PNP.CKSAPTimeEqPSPACETheorem`:
1. For any non-singular codebook `c : CodeBook S Γ` with nonempty codewords, non-unique
   decodability (`¬ IsUniquelyDecodable c`) is decided by Savitch's alternating midpoint-splitting
   machine `savitchATM` over `W = Nat.size |U|`-bit configuration codes at alternating depth
   `W * (W + 2) + W + 1`, where `|U| ≤ 1 + ∑ a, (c.encode a).length`.
2. Paired with the CKS complexity-class simulations (`PSPACE ⊆ NPSPACE` and `APTIME` complement
   closure). -/
theorem mcm56_sardinas_patterson_cks_savitch_bridge :
    (∀ {S Γ : Type} [Fintype S] [DecidableEq Γ] (c : CodeBook S Γ),
      (∀ a : S, c.encode a ≠ []) → IsNonSingular c →
      let C := codewordSet c
      let U := spUniverse C
      let W := Nat.size U.card
      U.card ≤ 1 + ∑ a : S, (c.encode a).length ∧
      (¬ IsUniquelyDecodable c ↔
        (savitchATM (encEdge (spATM C) U) (encGoal (spATM C) U) W).eval
          (W * (W + 2) + W + 1) (.target (encode U W none) W []) = true)) ∧
    (∀ L : List Bool → Bool, CKSAPTimeEqPSPACETheorem.PSPACE L →
      CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L : List Bool → Bool, CKSAPTimeEqPSPACETheorem.APTIME L →
      CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) := by
  refine ⟨?_, CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
    CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2⟩
  intro S Γ _ _ c hne hns C U W
  refine ⟨card_spUniverse_le c, ?_⟩
  have hsav := CKSAPTimeEqPSPACETheorem.accepts_iff_savitch (spATM C) (spATM_isNondet C) U none
    (spATM_reach_mem_universe C) W (CKSAPTimeEqPSPACETheorem.card_le_two_pow_size U)
  rw [← hsav, spATM_accepts_iff C, mcm56_sardinas_patterson_iff c]
  constructor
  · intro hnot
    by_contra hno
    push Not at hno
    exact hnot ⟨hne, hns, hno⟩
  · rintro ⟨k, hk, hndisj⟩ ⟨-, -, hall⟩
    exact hndisj (hall k hk)

/-! ## Bridge 3: Decidable Unique Decodability vs. `PNP.SelfReduciblePSPACE` -/

/-- **Live Bridge 3 (`mcm56_sardinas_vs_self_reducible_qbf_bridge`):**
Contrasts the computable Sardinas–Patterson unique-decodability decider
(`decideUniquelyDecodable_iff`) and McMillan–Kraft length-profile equivalence
(`mcm56_ud_length_iff_prefix_length`) against `PSPACE`-complete `qbfWord` (`qbfWord_primrec`),
the collapsing oracle `bstarQBF_collapsing`, and the impossibility of uniform polynomial-time
QBF-collapsing oracle solvers (`no_uniform_qbf_collapsing_solver`) from `PNP.SelfReduciblePSPACE`. -/
theorem mcm56_sardinas_vs_self_reducible_qbf_bridge :
    (∀ {S Γ : Type} [Fintype S] [DecidableEq S] [DecidableEq Γ] (c : CodeBook S Γ),
      decideUniquelyDecodable c = true ↔ IsUniquelyDecodable c) ∧
    (∀ {S Γ : Type} [Fintype S] [Fintype Γ], 0 < Fintype.card Γ → ∀ (ℓ : S → ℕ),
      (∃ c : CodeBook S Γ, IsUniquelyDecodable c ∧ ∀ a, (c.encode a).length = ℓ a) ↔
      (∃ c : CodeBook S Γ, IsPrefixFree c ∧ ∀ a, (c.encode a).length = ℓ a)) ∧
    Primrec SelfReduciblePSPACE.qbfWord ∧
    SelfReduciblePSPACE.QBFCollapsingOracle SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
      SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
        OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ OracleQBF.Sat A x)) :=
  ⟨fun c => decideUniquelyDecodable_iff c,
   fun hΓ ℓ => mcm56_ud_length_iff_prefix_length hΓ ℓ,
   SelfReduciblePSPACE.qbfWord_primrec,
   SelfReduciblePSPACE.bstarQBF_collapsing,
   SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Bridge 4: Prefix-Free Self-Delimiting Tape Codecs in `PNP.SATTimeSpaceTradeoff` -/

/-- The 3-symbol binary tape-symbol codebook induced by `SATTimeSpaceTradeoff.encSym`
(`none ↦ 00`, `some false ↦ 01`, `some true ↦ 10`, reserving `11` as list delimiter). -/
def satSymCodeBook : CodeBook (Fin 3) Bool where
  encode
    | ⟨0, _⟩ => SATTimeSpaceTradeoff.encSym none
    | ⟨1, _⟩ => SATTimeSpaceTradeoff.encSym (some false)
    | ⟨2, _⟩ => SATTimeSpaceTradeoff.encSym (some true)

/-- `satSymCodeBook` is prefix-free (hence instantaneous with zero decoding delay). -/
theorem satSymCodeBook_isPrefixFree : IsPrefixFree satSymCodeBook := by
  refine ⟨fun a => by fin_cases a <;> simp [satSymCodeBook, SATTimeSpaceTradeoff.encSym],
    fun a b h => ?_⟩
  fin_cases a <;> fin_cases b <;>
    first | rfl | (rcases h with ⟨r, hr⟩; simp [satSymCodeBook, SATTimeSpaceTradeoff.encSym] at hr)

/-- `satSymCodeBook` has exact Kraft sum `3 / 4 < 1`, leaving `1 / 4` of the length-2 binary
codeword space free for the `[true, true]` delimiter of `SATTimeSpaceTradeoff.encSymList`. -/
theorem satSymCodeBook_kraftSum : kraftSum satSymCodeBook = 3 / 4 := by
  unfold kraftSum kraftSumLen
  rw [Fintype.card_bool, Fin.sum_univ_three]
  norm_num [satSymCodeBook, SATTimeSpaceTradeoff.encSym]

/-- **Live Bridge 4 (`mcm56_kraft_vs_sat_timespace_codec_bridge`):**
Connects Kraft–McMillan coding limits and Shannon entropy directly to `PNP.SATTimeSpaceTradeoff`:
1. `satSymCodeBook` (`SATTimeSpaceTradeoff.encSym`) is prefix-free, uniquely decodable, has zero
   decoding delay, satisfies `kraftSum satSymCodeBook = 3 / 4`, and bounds binary Shannon entropy
   by `shannonEntropyD 2 p ≤ 2` for every distribution `p : Fin 3 → ℝ`.
2. Paired with `SATTimeSpaceTradeoff.encodeSpaceConfig_injective` (injective space-bounded
   configuration coding) and `SATTimeSpaceTradeoff.indirect_diag_barrier_model`. -/
theorem mcm56_kraft_vs_sat_timespace_codec_bridge :
    (IsPrefixFree satSymCodeBook ∧
      IsUniquelyDecodable satSymCodeBook ∧
      HasBoundedDecodingDelay satSymCodeBook 0 ∧
      kraftSum satSymCodeBook = 3 / 4 ∧
      (∀ p : Fin 3 → ℝ, IsProbDist p → shannonEntropyD 2 p ≤ 2)) ∧
    (∀ pLen S : Nat, Function.Injective (SATTimeSpaceTradeoff.encodeSpaceConfig pLen S)) ∧
    (SATTimeSpaceTradeoff.SATInDTIMESpace SATTimeSpaceTradeoff.barrierModel 2 0 ∧
      (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
        ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2))) := by
  refine ⟨⟨satSymCodeBook_isPrefixFree, satSymCodeBook_isPrefixFree.isUniquelyDecodable,
      IsPrefixFree.zero_decoding_delay satSymCodeBook_isPrefixFree, satSymCodeBook_kraftSum, ?_⟩,
    SATTimeSpaceTradeoff.encodeSpaceConfig_injective,
    ⟨SATTimeSpaceTradeoff.indirect_diag_barrier_model, fun D c ε a₀ hD hc hε ha =>
      ⟨(SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier D c ε a₀ hD hc hε ha).2.2.1,
       (SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier D c ε a₀ hD hc hε ha).2.2.2.1⟩⟩⟩
  intro p hp
  have hlb := shannon_source_coding_lower_bound (by decide : 2 ≤ Fintype.card Bool) hp
    satSymCodeBook satSymCodeBook_isPrefixFree.isUniquelyDecodable
  have hexp : expectedLength p satSymCodeBook = 2 := by
    unfold expectedLength
    have hlen : ∀ i : Fin 3, ((satSymCodeBook.encode i).length : ℝ) = 2 := by
      intro i; fin_cases i <;> norm_num [satSymCodeBook, SATTimeSpaceTradeoff.encSym]
    calc
      ∑ i : Fin 3, p i * ((satSymCodeBook.encode i).length : ℝ)
        = ∑ i : Fin 3, p i * 2 := Finset.sum_congr rfl fun i _ => by rw [hlen i]
      _ = (∑ i : Fin 3, p i) * 2 := (Finset.sum_mul _ _ _).symm
      _ = 2 := by rw [hp.2, one_mul]
  rw [Fintype.card_bool, hexp] at hlb
  exact hlb

/-! ## Bridge 5: Master Atlas Synthesis with `PNP.GrandBarrierSynthesis` -/

/-- **Live Bridge 5 & Master Atlas (`mcm56_unique_decodability_grand_atlas`):**
Unites all flagship results of the McMillan (1956) unique-decodability formalization—McMillan's
inequality, McMillan–Kraft length equivalence, Sardinas–Patterson soundness/completeness/decider,
Gibbs' inequality, Shannon's noiseless source-coding lower/upper bounds with dyadic attainment,
and sharpness separations with unbounded decoding delay and kernel-verified concrete witnesses—
with `PNP.GrandBarrierSynthesis` (`seven_way_not_inP_satWord_equivalence` and
`four_barrier_and_escape_route_synthesis`). -/
theorem mcm56_unique_decodability_grand_atlas [Entailment.Consistent Peano] :
    -- (1) McMillan (1956) Inequality & McMillan–Kraft Length Equivalence
    ((∀ {S Γ : Type} [Fintype S] [Fintype Γ], 0 < Fintype.card Γ →
        ∀ (c : CodeBook S Γ), IsUniquelyDecodable c → kraftSum c ≤ 1) ∧
      (∀ {S Γ : Type} [Fintype S] [Fintype Γ], 0 < Fintype.card Γ → ∀ (ℓ : S → ℕ),
        (∃ c : CodeBook S Γ, IsUniquelyDecodable c ∧ ∀ a, (c.encode a).length = ℓ a) ↔
        (∃ c : CodeBook S Γ, IsPrefixFree c ∧ ∀ a, (c.encode a).length = ℓ a))) ∧
    -- (2) Sardinas–Patterson Characterization & Verified Computable Decider
    ((∀ {S Γ : Type} [Fintype S] [DecidableEq Γ] (c : CodeBook S Γ),
        IsUniquelyDecodable c ↔
          (∀ a : S, c.encode a ≠ []) ∧ IsNonSingular c ∧
          (∀ k : ℕ, 1 ≤ k → Disjoint (codewordSet c) (spSet (codewordSet c) k))) ∧
      (∀ {S Γ : Type} [Fintype S] [DecidableEq S] [DecidableEq Γ] (c : CodeBook S Γ),
        decideUniquelyDecodable c = true ↔ IsUniquelyDecodable c)) ∧
    -- (3) Gibbs' Inequality, Shannon Lower/Upper Bounds, and Dyadic Attainment
    ((∀ {m : ℕ} {Γ : Type} [Fintype Γ], 2 ≤ Fintype.card Γ → ∀ {p : Fin m → ℝ},
        IsProbDist p → ∀ (c : CodeBook (Fin m) Γ), IsUniquelyDecodable c →
        shannonEntropyD (Fintype.card Γ) p ≤ expectedLength p c) ∧
      (∀ {m : ℕ} {Γ : Type} [Fintype Γ], 2 ≤ m → 2 ≤ Fintype.card Γ → ∀ {p : Fin m → ℝ},
        IsProbDist p →
        ∃ c : CodeBook (Fin m) Γ, IsPrefixFree c ∧
          expectedLength p c < shannonEntropyD (Fintype.card Γ) p + 1) ∧
      (∀ {m : ℕ} (k : Fin m → ℕ), (∀ i, 1 ≤ k i) →
        (∑ i : Fin m, (1 / (2 : ℝ)) ^ (k i) = 1) →
        ∃ c : CodeBook (Fin m) Bool, IsPrefixFree c ∧
          (∀ i, (c.encode i).length = k i) ∧
          expectedLength (fun i => (1 / (2 : ℝ)) ^ (k i)) c =
            shannonEntropyD 2 (fun i => (1 / (2 : ℝ)) ^ (k i)))) ∧
    -- (4) Strict Hierarchy, Unbounded Decoding Delay, and Kernel-Verified Witnesses
    ((IsPrefixFree prefixCode01011 ∧
        (IsUniquelyDecodable suffixCode01 ∧ ¬ IsPrefixFree suffixCode01) ∧
        (IsNonSingular nonUDCode0101 ∧ ¬ IsUniquelyDecodable nonUDCode0101)) ∧
      (IsUniquelyDecodable delayCode ∧ ¬ IsPrefixFree delayCode ∧
        ¬ ∃ d : ℕ, HasBoundedDecodingDelay delayCode d) ∧
      (decideUniquelyDecodable prefixCode01011 = true ∧
        decideUniquelyDecodable suffixCode01 = true ∧
        decideUniquelyDecodable delayCode = true ∧
        decideUniquelyDecodable udFourCode = true ∧
        decideUniquelyDecodable nonUDCode0101 = false ∧
        decideUniquelyDecodable overKraftCode = false ∧
        decideUniquelyDecodable ambiguousFourCode = false)) ∧
    -- (5) Grand Barrier Synthesis (`¬ InP satWord` equivalence and indirect-diag ceiling)
    (((¬ SATCertificate.InP SATCertificate.satWord) ↔
        (¬ SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
        ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
      SATTimeSpaceTradeoff.SATInDTIMESpace SATTimeSpaceTradeoff.barrierModel 2 0) := by
  have hgrand := GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have h7 := GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  have hshannon := mcm56_gibbs_and_shannon_noiseless_bound
  have hsharp := mcm56_sharpness_and_concrete_witnesses
  refine ⟨⟨fun hΓ c hud => mcm56_mcmillan_inequality hΓ c hud,
      fun hΓ ℓ => mcm56_ud_length_iff_prefix_length hΓ ℓ⟩,
    ⟨fun c => mcm56_sardinas_patterson_iff c, fun c => decideUniquelyDecodable_iff c⟩,
    ⟨hshannon.2.1, hshannon.2.2.1, hshannon.2.2.2⟩,
    ⟨hsharp.1, hsharp.2.2.1.2, hsharp.2.2.2⟩,
    ⟨h7.1, hgrand.2.2.1.2.1, hgrand.2.2.1.2.2⟩⟩

end UniqueDecodabilityMcMillan56Atlas
end PNP
