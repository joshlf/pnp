/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AK06ParityModPAndLownessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Arvind–Kurur (2006) `GI ∈ SPP` Grand Atlas and Five Public Complexity Bridges

This module integrates the complete Arvind–Kurur (2006) `GI ∈ SPP` formalization stack from
V. Arvind and Piyush P. Kurur, *Graph Isomorphism is in SPP*, *Information and Computation*
204(5):835–852 (2006), `doi:10.1016/j.ic.2006.02.002` (conference version: *FOCS 2002*,
pp. 743–750, `doi:10.1109/sfcs.2002.1181999`) with five live cross-module bridges across the
repository's public complexity-theory library:

1. **Core Arvind–Kurur Stack (`ArvindKurur06CorePackage`):**
   - Strong Generating Transversal Tables (`SGSTable n`), deterministic polynomial-time Sims
     sifting (`siftFrom`), Furst–Hopcroft–Luks subgroup closure (`isClosedSGS_subgroup_spec`),
     and greedy `O(n²)` canonical left-coset minimization (`unique_isCosetMin_in_left_coset`).
   - Existence and uniqueness of `trueCanonicalSGS G` (`ak06_unique_full_canonical_sgs`),
     exact `{0, 1}` completeness indicator `cFull` (`ak06_C_full_dichotomy`), concrete signed-leaf
     `GapP` witness family `ak06GIGapFamily` (`ak06_acc_sub_rej_eq_F_SPP`), and Flagship
     Theorem 1 **`GI ∈ SPP`** (`ak06_gi_in_SPP`).
   - Flagship Theorem 2 **`GI, co-GI ∈ SPP ∩ ⊕P ∩ (⋂_{k ≥ 2} Mod_k P) ∩ C=P ∩ PP`**
     (`ak06_gi_in_parityP_and_all_modkP`), Flagship Theorem 3 **adaptive `SPP` / `GI`
     self-lowness** (`ak06_SPP_low_for_SPP_ParityP_CEqP_PP`), `NP`-hardness collapse
     consequences (`ak06_np_reduces_gi_implies_ph_in_spp`), `LWPP` vs. `SPP` & unreduced
     multiplicity sharpness separations, and kernel-checked `n = 3, 4` `decide` witnesses
     (`K_3`, `P_3`, `E_3`, `C_4` dihedral `|Aut(C_4)| = 8`, `K_{1,3}`).
2. **Bridge 1 — Finite Automata (`PNP.FiniteAutomata`):**
   - Embeds every finite-state `DFA` language (and in particular every compiled finite word list
     from `PNP.FiniteAutomata.compile`) into `InP ⊆ InSPP` via a single-path `{0, 1}` witness
     family (`dfa_language_in_SPP`, `compiled_list_in_SPP`), contrasting fixed-size finite-word
     regularity with uniform `GI ∈ SPP` across all vertex counts `n : ℕ`.
3. **Bridge 2 — Peano Proof Checking (`PNP.ComputablePeanoProof`):**
   - Constructs an unambiguous `{0, 1}` `GapPWitnessFamily` for bounded Peano proof checking
     (`peano_badCode_in_SPP`), pairing `primrecRel_proof_peano`, `primrecPred_badCode`, and
     `checkProofPeanoNat_thirteen_iff` with Arvind–Kurur's `{0, 1}` canonical-certificate
     `GapP` verifier.
4. **Bridge 3 — CKS Alternation & `PSPACE = APTIME` (`PNP.CKSAPTimeEqPSPACETheorem`):**
   - Encodes Graph Isomorphism on `GraphPair n` as a nondeterministic alternating machine
     `giPermATM G₀ G₁` over `Option (Equiv.Perm (Fin n))` and applies `accepts_iff_savitch`
     live to place `GI` inside CKS's Savitch midpoint-splitting alternating machine `savitchATM`
     over `O(n log n)`-bit configuration codes at polynomial alternating depth
     `w * (w + 2) + w + 1`, paired with `aptime_pspace_simulations` and `sigma_in_dspace`
     (`GI ∈ SPP ⊆ PP ⊆ PSPACE = APTIME`).
5. **Bridge 4 — Self-Reducible `PSPACE` (`PNP.SelfReduciblePSPACE`):**
   - Characterizes `trueCanonicalSGS G` via local level-by-level downward canonical consistency
     (`ak06_local_row_consistency_iff_trueCanonicalSGS`) and pairs it with prenex `QBF` local
     Bellman self-reducibility (`passesQBFLocalTests_iff_correct`) and uniform `QBF`-collapsing
     oracle non-uniformity (`no_uniform_qbf_collapsing_solver`).
6. **Bridge 5 — Master Barrier Synthesis (`PNP.GrandBarrierSynthesis`):**
   - Integrates `ArvindKurur06CorePackage` and all bridges with
     `unconditional_constructive_separations_choice_free` and
     `four_barrier_and_escape_route_synthesis` into `GraphIsomorphismSPPAK06AtlasPackage`.
-/

namespace PNP.GraphIsomorphismSPPAK06Atlas

open PNP.AK06SchreierSimsCosetMinCore
open PNP.AK06UniqueSGSTableAndSPPCore
open PNP.AK06ParityModPAndLownessTheorem
open PNP.CKSAlternatingTMCore
open PNP.CKSAlternatingTimeVsSpaceCore
open PNP.CKSAPTimeEqPSPACETheorem

/-! ## Section 1: Bridge 1 — Regular DFA Languages inside `P ⊆ SPP` (`PNP.FiniteAutomata`) -/

/-- Sized input family of length-`n` words over alphabet `α`. -/
abbrev SizedWord (α : Type) (n : ℕ) : Type := {w : List α // w.length = n}

/-- Sized language induced by a `DFA α Q` on length-`n` words. -/
def dfaSizedLang {α Q : Type} (D : DFA α Q) (n : ℕ) (w : SizedWord α n) : Prop :=
  w.val ∈ D.accepts

/-- Single-path `{0, 1}` `GapPWitnessFamily` deciding any `DFA α Q` with decidable acceptance. -/
def dfaGapFamily {α Q : Type} (D : DFA α Q) [DecidablePred (· ∈ D.accept)] :
    GapPWitnessFamily (SizedWord α) where
  Witness := fun _ => Unit
  fintypeWitness := fun _ => inferInstance
  polyC := 0
  polyD := 0
  card_le := fun _ => by simp
  acc := fun w _ => decide (D.eval w.val ∈ D.accept)
  rej := fun _ _ => false

/-- Exact `{0, 1}` gap identity for `dfaGapFamily D`. -/
theorem dfaGapFamily_gap {α Q : Type} (D : DFA α Q) [DecidablePred (· ∈ D.accept)]
    {n : ℕ} (w : SizedWord α n) :
    (w.val ∈ D.accepts → (dfaGapFamily D).gap w = 1) ∧
    (w.val ∉ D.accepts → (dfaGapFamily D).gap w = 0) := by
  unfold GapPWitnessFamily.gap dfaGapFamily
  dsimp only
  have hmem : D.eval w.val ∈ D.accept ↔ w.val ∈ D.accepts := Iff.rfl
  constructor
  · intro h
    have h' : D.eval w.val ∈ D.accept := hmem.mpr h
    simp [h']
  · intro h
    have h' : D.eval w.val ∉ D.accept := fun ha => h (hmem.mp ha)
    simp [h']

/-- **Regular-to-`SPP` Containment (`dfa_language_in_SPP`):**
Every finite-state `DFA` language (with decidable acceptance) belongs to `InSPP`, and hence
automatically to `InParityP`, `InModkP k` (`∀ k ≥ 2`), `InCEqP`, and `InPP`. -/
theorem dfa_language_in_SPP {α Q : Type} (D : DFA α Q) [DecidablePred (· ∈ D.accept)] :
    InSPP (dfaSizedLang D) ∧
    InParityP (dfaSizedLang D) ∧
    (∀ k : ℕ, 2 ≤ k → InModkP k (dfaSizedLang D)) := by
  have hspp : InSPP (dfaSizedLang D) :=
    ⟨dfaGapFamily D, fun _ w => dfaGapFamily_gap D w⟩
  exact ⟨hspp, spp_subset_parityP hspp, fun k hk => spp_subset_modkP hspp hk⟩

/-- Compiled finite word-list language on length-`n` Boolean words. -/
def compiledListSizedLang (words : List (List Bool)) (n : ℕ) (w : SizedWord Bool n) : Prop :=
  w.val ∈ (PNP.FiniteAutomata.compile words).accepts

/-- Every finite word list compiled by `PNP.FiniteAutomata.compile` lies in `InP ⊆ InSPP`
and is recognized by an executable finite automaton (`PNP.FiniteAutomata.decideWord`). -/
theorem compiled_list_in_SPP (words : List (List Bool)) :
    InP (compiledListSizedLang words) ∧
    InSPP (compiledListSizedLang words) ∧
    Language.IsRegular ({input | input ∈ words} : Language Bool) := by
  have hP : InP (compiledListSizedLang words) := by
    refine ⟨fun _ w => PNP.FiniteAutomata.decideWord words w.val, fun _ w => ?_⟩
    unfold compiledListSizedLang
    rw [PNP.FiniteAutomata.decideWord_iff, PNP.FiniteAutomata.compile_accepts]
  exact ⟨hP, inP_subset_inSPP hP, PNP.FiniteAutomata.list_language_regular words⟩

/-- **Bridge 1 (`bridge1_finite_automata_to_spp`):**
Combines `dfa_language_in_SPP`, `compiled_list_in_SPP`, and `PNP.FiniteAutomata.compile_accepts`
with Arvind–Kurur's uniform `GI ∈ SPP` across all graph sizes `n : ℕ`. -/
theorem bridge1_finite_automata_to_spp :
    (∀ (words : List (List Bool)),
      InSPP (compiledListSizedLang words) ∧
      Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
      ∀ input, input ∈ (PNP.FiniteAutomata.compile words).accepts ↔ input ∈ words) ∧
    InSPP GraphIsomorphismLang ∧
    InParityP GraphIsomorphismLang :=
  ⟨fun words =>
      ⟨(compiled_list_in_SPP words).2.1,
       (compiled_list_in_SPP words).2.2,
       PNP.FiniteAutomata.compile_accepts words⟩,
   ak06_gi_in_SPP,
   ak06_gi_in_parityP_and_all_modkP.2.2.1⟩

/-! ## Section 2: Bridge 2 — Bounded Peano Proof Checking & `{0, 1}` Gap Certificates -/

/-- Sized input family of natural numbers `m ≤ n` for bounded Peano proof verification. -/
abbrev BoundedCode (n : ℕ) : Type := {m : ℕ // m ≤ n}

/-- Bounded `badCode` language over `BoundedCode n`. -/
def boundedBadCodeLang (n : ℕ) (c : BoundedCode n) : Prop :=
  PNP.FiniteObstruction.badCode c.val

/-- Unambiguous `{0, 1}` `GapPWitnessFamily` checking `PNP.ComputablePeanoProof.checkProofPeanoNat`
at bound `13`. -/
def peanoBadCodeGapFamily : GapPWitnessFamily BoundedCode where
  Witness := fun _ => Unit
  fintypeWitness := fun _ => inferInstance
  polyC := 0
  polyD := 0
  card_le := fun _ => by simp
  acc := fun c _ => PNP.ComputablePeanoProof.checkProofPeanoNat c.val 13
  rej := fun _ _ => false

/-- Bounded Peano proof verification (`badCode`) lies in `InP ⊆ InSPP` with exact `{0, 1}`
unambiguous gap certificates. -/
theorem peano_badCode_in_SPP :
    InP boundedBadCodeLang ∧
    InSPP boundedBadCodeLang ∧
    ∀ {n : ℕ} (c : BoundedCode n),
      (PNP.FiniteObstruction.badCode c.val → peanoBadCodeGapFamily.gap c = 1) ∧
      (¬ PNP.FiniteObstruction.badCode c.val → peanoBadCodeGapFamily.gap c = 0) := by
  have hP : InP boundedBadCodeLang := by
    refine ⟨fun _ c => PNP.ComputablePeanoProof.checkProofPeanoNat c.val 13, fun _ c => ?_⟩
    exact PNP.ComputablePeanoProof.checkProofPeanoNat_thirteen_iff c.val
  have hgap : ∀ {n : ℕ} (c : BoundedCode n),
      (PNP.FiniteObstruction.badCode c.val → peanoBadCodeGapFamily.gap c = 1) ∧
      (¬ PNP.FiniteObstruction.badCode c.val → peanoBadCodeGapFamily.gap c = 0) := by
    intro n c
    unfold GapPWitnessFamily.gap peanoBadCodeGapFamily
    dsimp only
    have hiff := PNP.ComputablePeanoProof.checkProofPeanoNat_thirteen_iff c.val
    constructor
    · intro h
      have ht : PNP.ComputablePeanoProof.checkProofPeanoNat c.val 13 = true := hiff.mpr h
      simp [ht]
    · intro h
      have hf : PNP.ComputablePeanoProof.checkProofPeanoNat c.val 13 ≠ true :=
        fun ht => h (hiff.mp ht)
      simp [hf]
  exact ⟨hP, ⟨peanoBadCodeGapFamily, fun _ c => hgap c⟩, hgap⟩

/-- **Bridge 2 (`bridge2_peano_proof_and_ak06_unambiguous_gap`):**
Pairs primitive-recursive Peano proof checking (`primrecRel_proof_peano`, `primrecPred_badCode`,
`checkProofPeanoNat_thirteen_iff`) and its `{0, 1}` unambiguous gap family `peanoBadCodeGapFamily`
with Arvind–Kurur's `{0, 1}` canonical-certificate `GapP` functional `F_SPP` for `GI`. -/
theorem bridge2_peano_proof_and_ak06_unambiguous_gap :
    (PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano) ∧
      PrimrecPred PNP.FiniteObstruction.badCode ∧
      ∀ m : Nat,
        PNP.ComputablePeanoProof.checkProofPeanoNat m 13 = true ↔
          PNP.FiniteObstruction.badCode m) ∧
    InSPP boundedBadCodeLang ∧
    (∀ {n : ℕ} (G₀ G₁ : Graph n),
      ak06GIGapFamily.gap (G₀, G₁) = if Isomorphic G₀ G₁ then 1 else 0) :=
  ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode,
    PNP.ComputablePeanoProof.checkProofPeanoNat_thirteen_iff⟩,
   peano_badCode_in_SPP.2.1,
   fun G₀ G₁ => (ak06GIGapFamily_gap_eq (G₀, G₁)).trans (ak06_F_SPP_exact_zero_one G₀ G₁)⟩

/-! ## Section 3: Bridge 3 — `GI` in CKS Savitch `ATIME(O(n² log² n))` & `PSPACE = APTIME` -/

/-- Nondeterministic alternating machine (`ATM (Option (Equiv.Perm (Fin n)))`) deciding
`Isomorphic G₀ G₁`: from initial state `none`, existentially guesses `σ ∈ allPermsList n`
and accepts at `some σ` iff `isIso G₀ G₁ σ = true`. -/
def giPermATM {n : ℕ} (G₀ G₁ : Graph n) : ATM (Option (Equiv.Perm (Fin n))) where
  mode
    | none => .exist
    | some σ => if isIso G₀ G₁ σ = true then .acc else .rej
  next
    | none => (allPermsList n).map some
    | some _ => []

/-- `giPermATM G₀ G₁` is purely nondeterministic (no universal states). -/
theorem giPermATM_isNondet {n : ℕ} (G₀ G₁ : Graph n) :
    (giPermATM G₀ G₁).IsNondet := by
  intro c h
  cases c with
  | none => simp [giPermATM] at h
  | some σ =>
    simp only [giPermATM] at h
    split_ifs at h

/-- Acceptance of `giPermATM G₀ G₁` from `none` is exact graph isomorphism `Isomorphic G₀ G₁`. -/
theorem giPermATM_accepts_iff {n : ℕ} (G₀ G₁ : Graph n) :
    (giPermATM G₀ G₁).Accepts none ↔ Isomorphic G₀ G₁ := by
  constructor
  · intro hacc
    cases hacc with
    | acc hmode => simp [giPermATM] at hmode
    | @exist _ d _ hd hacc_d =>
      simp only [giPermATM, List.mem_map] at hd
      rcases hd with ⟨σ, _, rfl⟩
      cases hacc_d with
      | acc hmode =>
        simp only [giPermATM] at hmode
        split_ifs at hmode with hiso
        exact ⟨σ, hiso⟩
      | exist hmode _ _ =>
        simp only [giPermATM] at hmode
        split_ifs at hmode
      | univ hmode _ =>
        simp only [giPermATM] at hmode
        split_ifs at hmode
    | univ hmode _ => simp [giPermATM] at hmode
  · rintro ⟨σ, hσ⟩
    refine ATM.Accepts.exist (d := some σ) rfl ?_ (ATM.Accepts.acc (by simp [giPermATM, hσ]))
    simp only [giPermATM, List.mem_map]
    exact ⟨σ, mem_allPermsList σ, rfl⟩

/-- Bit-width bound for `Option (Equiv.Perm (Fin n))`:
`Nat.size (|Option (Perm (Fin n))|) ≤ n * Nat.size (n + 1) + 2`. -/
theorem giPermATM_state_width_bound (n : ℕ) :
    let U : Finset (Option (Equiv.Perm (Fin n))) := Finset.univ
    Nat.size U.card ≤ n * Nat.size (n + 1) + 2 := by
  dsimp only
  have hcard : (Finset.univ : Finset (Option (Equiv.Perm (Fin n)))).card =
      Fintype.card (Equiv.Perm (Fin n)) + 1 := by
    rw [Finset.card_univ, Fintype.card_option]
  have hle : Fintype.card (Equiv.Perm (Fin n)) + 1 ≤ (n + 1) ^ n + 1 :=
    Nat.add_le_add_right (card_perm_le_pow n) 1
  have hsz1 : Nat.size ((n + 1) ^ n + 1) ≤ max (Nat.size ((n + 1) ^ n)) (Nat.size 1) + 1 :=
    size_add_le ((n + 1) ^ n) 1
  have hsz2 : Nat.size ((n + 1) ^ n) ≤ n * Nat.size (n + 1) + 1 := size_pow_le (n + 1) n
  have hsz_one : Nat.size 1 = 1 := by decide
  rw [hcard]
  have hmono : Nat.size (Fintype.card (Equiv.Perm (Fin n)) + 1) ≤ Nat.size ((n + 1) ^ n + 1) :=
    Nat.size_le_size hle
  omega

/-- **Bridge 3 (`bridge3_gi_savitch_cks_aptime_pspace`):**
Places every `n`-vertex Graph Isomorphism instance `(G₀, G₁)` inside CKS's Savitch
midpoint-splitting alternating machine `savitchATM` over `w = Nat.size (n! + 1) ≤
n * Nat.size (n + 1) + 2`-bit configuration codes at alternating depth `w * (w + 2) + w + 1`,
paired live with `aptime_pspace_simulations` and `sigma_in_dspace` (`GI ∈ SPP ⊆ PP ⊆
PSPACE = APTIME`). -/
theorem bridge3_gi_savitch_cks_aptime_pspace :
    (∀ {n : ℕ} (G₀ G₁ : Graph n),
      let U : Finset (Option (Equiv.Perm (Fin n))) := Finset.univ
      let w : ℕ := Nat.size U.card
      w ≤ n * Nat.size (n + 1) + 2 ∧
      (Isomorphic G₀ G₁ ↔
        (savitchATM (encEdge (giPermATM G₀ G₁) U) (encGoal (giPermATM G₀ G₁) U) w).eval
          (w * (w + 2) + w + 1)
          (.target (encode U w none) w []) = true)) ∧
    InPP GraphIsomorphismLang ∧
    (∀ L, APTIME L → ∃ (Q Γ : Type) (M : TapeATM Q Γ) (k b : ℕ), ∀ x : List Bool,
      dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
      ∀ t' q, Calls (M.toATM x) M.init (x.length ^ k + k) [] t' q →
        q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
          ∃ d, follow (M.toATM x) M.init q = some d ∧ d.size ≤ x.length ^ k + k + 1) ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      dfsEval (sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔ QPred m V k ex []) := by
  refine ⟨?_, ak06_gi_in_parityP_and_all_modkP.2.2.2.2.2.2.2.1,
    aptime_pspace_simulations.1, fun m V k ex => (sigma_in_dspace m V k ex).1⟩
  intro n G₀ G₁
  let U : Finset (Option (Equiv.Perm (Fin n))) := Finset.univ
  let w : ℕ := Nat.size U.card
  refine ⟨giPermATM_state_width_bound n, ?_⟩
  rw [← giPermATM_accepts_iff G₀ G₁]
  exact accepts_iff_savitch (giPermATM G₀ G₁) (giPermATM_isNondet G₀ G₁) U none
    (fun _ d _ => Finset.mem_univ d) w (card_le_two_pow_size U)

/-! ## Section 4: Bridge 4 — Canonical SGS Self-Reducibility vs. `QBF` (`PNP.SelfReduciblePSPACE`) -/

/-- Local downward canonical consistency of row `i` of an `SGSTable n` for graph `G`:
1. `T.entry i j = none` iff the stabilizer fiber `Aut(G)^{[i ↦ j]}` is empty, and
2. `T.entry i j = some r` iff `r ∈ Aut(G)^{[i ↦ j]}` and `isCosetMin T (i.val + 1) r = true`
   (matching the greedy minimizer computed purely from rows `> i`!). -/
def isLocallyCanonicalRow {n : ℕ} (T : SGSTable n) (G : Graph n) (i : Fin n) : Prop :=
  ∀ j : Fin n,
    (T.entry i j = none →
      ∀ π : Equiv.Perm (Fin n), π ∈ stabSubgroup (autSubgroup G) i.val → π i ≠ j) ∧
    (∀ r : Equiv.Perm (Fin n), T.entry i j = some r →
      r ∈ stabSubgroup (autSubgroup G) i.val ∧ r i = j ∧ isCosetMin T (i.val + 1) r = true)

/-- **Local Downward Self-Reducibility of `trueCanonicalSGS`
(`ak06_local_row_consistency_iff_trueCanonicalSGS`):**
An `SGSTable n` satisfies local downward canonical consistency at every level `i : Fin n`
if and only if it equals `trueCanonicalSGS G` — the group-theoretic analogue of `QBF`'s
local Bellman self-reducibility (`passesQBFLocalTests_iff_correct`). -/
theorem ak06_local_row_consistency_iff_trueCanonicalSGS {n : ℕ} (G : Graph n) (T : SGSTable n) :
    (∀ i : Fin n, isLocallyCanonicalRow T G i) ↔ T = trueCanonicalSGS G := by
  constructor
  · intro hloc
    suffices ∀ m : ℕ, m ≤ n →
        ∀ k : Fin n, m ≤ k.val → ∀ j : Fin n, T.entry k j = (trueCanonicalSGS G).entry k j by
      apply SGSTable.ext
      intro i j
      exact this 0 (Nat.zero_le n) i (Nat.zero_le _) j
    intro m hm
    exact aux hloc m hm
  · rintro rfl i j
    constructor
    · intro hnone
      exact (trueCanonicalSGS_entry_none_iff G i j).mp hnone
    · intro r hr
      obtain ⟨⟨hstab, hval⟩, _⟩ := (trueCanonicalSGS_entry_some_iff G i j r).mp hr
      exact ⟨hstab, hval, isCosetMin_entry_of_canonical (isCanonicalSGSTable_trueCanonicalSGS G) hr⟩
where
  aux {n : ℕ} {G : Graph n} {T : SGSTable n}
      (hloc : ∀ i : Fin n, isLocallyCanonicalRow T G i) (m : ℕ) (hm : m ≤ n) :
      ∀ k : Fin n, m ≤ k.val → ∀ j : Fin n, T.entry k j = (trueCanonicalSGS G).entry k j := by
    by_cases hlt : m < n
    · have hih : ∀ k : Fin n, m + 1 ≤ k.val → ∀ j : Fin n,
          T.entry k j = (trueCanonicalSGS G).entry k j :=
        aux hloc (m + 1) (Nat.succ_le_of_lt hlt)
      intro k hk j
      rcases eq_or_lt_of_le hk with heq | hgt
      · have hk_eq : k = ⟨m, hlt⟩ := Fin.ext heq.symm
        subst hk_eq
        have hloc_kj := hloc ⟨m, hlt⟩ j
        cases hr : T.entry ⟨m, hlt⟩ j with
        | none =>
          symm
          exact (trueCanonicalSGS_entry_none_iff G ⟨m, hlt⟩ j).mpr (hloc_kj.1 hr)
        | some r =>
          obtain ⟨hstab, hval, hmin⟩ := hloc_kj.2 r hr
          have hmin_true : isCosetMin (trueCanonicalSGS G) (m + 1) r = true := by
            rwa [isCosetMin_congr_ge hih r] at hmin
          have hcanon : r = canonCosetRep (trueCanonicalSGS G) (m + 1) r :=
            (isCosetMin_eq_true_iff _ _ _).mp hmin_true
          rw [trueCanonicalSGS_entry_eq_canonCosetRep G hstab hval, ← hcanon]
      · exact hih k hgt j
    · intro k hk
      exact False.elim (hlt (lt_of_le_of_lt hk k.isLt))
  termination_by n - m

/-- **Bridge 4 (`bridge4_sgs_self_reducibility_vs_qbf`):**
Pairs AK06's local downward canonical `SGSTable` self-reducibility
(`ak06_local_row_consistency_iff_trueCanonicalSGS`) with `PNP.SelfReduciblePSPACE`'s exact
local Bellman self-reducibility of prenex `QBF` (`passesQBFLocalTests_iff_correct`) and
uniform `QBF`-collapsing oracle non-uniformity (`no_uniform_qbf_collapsing_solver`). -/
theorem bridge4_sgs_self_reducibility_vs_qbf :
    (∀ {n : ℕ} (G : Graph n) (T : SGSTable n),
      (∀ i : Fin n, isLocallyCanonicalRow T G i) ↔ T = trueCanonicalSGS G) ∧
    (∀ (run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate),
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨fun G T => ak06_local_row_consistency_iff_trueCanonicalSGS G T,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Section 5: Bridge 5 — Master Atlas Package (`PNP.GrandBarrierSynthesis`) -/

/-- Master atlas package uniting the complete Arvind–Kurur (2006) `GI ∈ SPP` stack with all
five live public cross-module bridges (`FiniteAutomata`, `ComputablePeanoProof`,
`CKSAPTimeEqPSPACETheorem`, `SelfReduciblePSPACE`, and `GrandBarrierSynthesis`). -/
structure GraphIsomorphismSPPAK06AtlasPackage : Prop where
  -- Complete Arvind–Kurur (2006) core stack (`GI ∈ SPP`, `⊕P`, `Mod_k P`, lowness, witnesses).
  core : ArvindKurur06CorePackage
  -- Bridge 1: Finite automata inside `P ⊆ SPP` paired with `GI ∈ SPP ⊆ ⊕P`.
  bridge_finite_automata :
    (∀ (words : List (List Bool)),
      InSPP (compiledListSizedLang words) ∧
      Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
      ∀ input, input ∈ (PNP.FiniteAutomata.compile words).accepts ↔ input ∈ words) ∧
    InSPP GraphIsomorphismLang ∧
    InParityP GraphIsomorphismLang
  -- Bridge 2: Primitive-recursive Peano proof checking and `{0, 1}` gap certificates.
  bridge_peano_proof :
    (PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano) ∧
      PrimrecPred PNP.FiniteObstruction.badCode ∧
      ∀ m : Nat,
        PNP.ComputablePeanoProof.checkProofPeanoNat m 13 = true ↔
          PNP.FiniteObstruction.badCode m) ∧
    InSPP boundedBadCodeLang
  -- Bridge 3: `GI` inside CKS Savitch `ATIME(O(n² log² n))` and `APTIME = PSPACE`.
  bridge_cks_savitch :
    (∀ {n : ℕ} (G₀ G₁ : Graph n),
      let U : Finset (Option (Equiv.Perm (Fin n))) := Finset.univ
      let w : ℕ := Nat.size U.card
      w ≤ n * Nat.size (n + 1) + 2 ∧
      (Isomorphic G₀ G₁ ↔
        (savitchATM (encEdge (giPermATM G₀ G₁) U) (encGoal (giPermATM G₀ G₁) U) w).eval
          (w * (w + 2) + w + 1)
          (.target (encode U w none) w []) = true)) ∧
    InPP GraphIsomorphismLang
  -- Bridge 4: Canonical `SGSTable` downward self-reducibility vs. `QBF` self-reducibility.
  bridge_qbf_self_reducibility :
    (∀ {n : ℕ} (G : Graph n) (T : SGSTable n),
      (∀ i : Fin n, isLocallyCanonicalRow T G i) ↔ T = trueCanonicalSGS G) ∧
    (∀ (run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate),
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x))
  -- Bridge 5: Unconditional constructive separations from `GrandBarrierSynthesis`.
  bridge_grand_barrier_constructive :
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang

/-- **Master Unconditional Atlas Theorem (`graph_isomorphism_spp_ak06_grand_atlas`):**
Instantiates `GraphIsomorphismSPPAK06AtlasPackage` unconditionally with zero custom axioms. -/
theorem graph_isomorphism_spp_ak06_grand_atlas :
    GraphIsomorphismSPPAK06AtlasPackage where
  core := arvind_kurur_06_core_package
  bridge_finite_automata := bridge1_finite_automata_to_spp
  bridge_peano_proof :=
    ⟨bridge2_peano_proof_and_ak06_unambiguous_gap.1,
     bridge2_peano_proof_and_ak06_unambiguous_gap.2.1⟩
  bridge_cks_savitch :=
    ⟨bridge3_gi_savitch_cks_aptime_pspace.1,
     bridge3_gi_savitch_cks_aptime_pspace.2.1⟩
  bridge_qbf_self_reducibility := bridge4_sgs_self_reducibility_vs_qbf
  bridge_grand_barrier_constructive :=
    ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
     PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩

/-- **Consistency-Parameterized Grand Barrier Pairing
(`graph_isomorphism_spp_ak06_with_four_barriers`):**
Pairs the unconditional Arvind–Kurur (2006) `GI ∈ SPP` atlas with the four-barrier synthesis
of `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` under
`Entailment.Consistent Peano`. -/
theorem graph_isomorphism_spp_ak06_with_four_barriers
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    GraphIsomorphismSPPAK06AtlasPackage ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  ⟨graph_isomorphism_spp_ak06_grand_atlas,
   (PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis).1.1.1,
   (PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis).1.1.2.2.2.2.2.2⟩

end PNP.GraphIsomorphismSPPAK06Atlas
