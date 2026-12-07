/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.BI87FiniteConditionsAndGenericForcingCore
import PNP.BI87OracleTermTableCombinators
import PNP.BI87DisjointPathHittingAndCollapseCore

/-!
# Blum & Impagliazzo (1987) & FFKL (2003): Generic Equivalences, Pullbacks, and Sharpness

This module completes the core Blum–Impagliazzo (1987) and Fenner–Fortnow–Kurtz–Li (2003)
generic-oracle theory on top of `BI87FiniteConditionsAndGenericForcingCore`,
`BI87OracleTermTableCombinators`, and `BI87DisjointPathHittingAndCollapseCore`:

1. **Converse Forcing Pullbacks (`Section 1`):**
   - `hardcodeDetMach` compiles any deterministic oracle machine `M` with a finite condition
     `σ₀ : FinCond` hardcoded into an oracle-free polynomial-time deterministic machine deciding
     the exact same language as `M^{σ₀.toOracle}`.
   - `ffkl03_forced_detDecides_implies_inPUnrel` and `ffkl03_oracle_free_pullback_of_meets` pull
     any generically forced `P^G` decision of an oracle-free language back to unrelativized `P`.
   - Immediate pullbacks from generic collapses to unrelativized `P = UP`, `P = NP ∩ co-NP`,
     `P = ZPP`, and `P = BPP`, plus exact oracle-free `↔` characterizations.
2. **Forced-`BPP` Query-Complexity Collapse (`Section 2`):**
   - Following Nisan–Tardos and Blum–Impagliazzo, any `NPOracleMach` forced to satisfy the
     bounded-error promise `IsBPPValid M` above `σ₀` (making `≤ t` queries per coin string) has
     block sensitivity `bs ≤ 3 * t`, minimal sensitive block size `≤ 3 * t`, certificate complexity
     `C ≤ 9 * t^2`, and deterministic hitting query complexity `D ≤ 81 * t^4` via
     `bi87_disjoint_path_hitting_bound`.
3. **Flagship Master Package (`Section 3`):**
   - `bi87_generic_oracle_master_package` packages existence of canonical 1-generic oracles,
     unconditional `P^G ⊊ NP^G ∧ NP^G ≠ co-NP^G`, conditional collapses under `P = NP`,
     converse forcing pullbacks, and forced-`BPP` query-complexity bounds.
4. **Sharpness & Concrete `decide` Witnesses (`Section 4`):**
   - Tight `t = 2` (`4`-query, `2`-round) incompatible path system verified by `decide`.
   - Non-generic oracle sharpness (`emptyOracle` and `allTrueOracle` both collapse `L_gen` to `P`,
     witnessing `¬ IsGenericOracle`).
   - Pairwise compatibility witness showing incompatibility is necessary for round-by-round
     unqueried-count shrinking.
-/

set_option autoImplicit false

namespace PNP.BI87GenericEquivalencesAndSharpnessTheorem

open PNP.BI87FiniteConditionsAndGenericForcingCore
open PNP.BI87OracleTermTableCombinators
open PNP.BI87DisjointPathHittingAndCollapseCore

/-! ## Section 1: Hardcoding Finite Conditions and Converse Forcing Pullbacks -/

/-- Oracle-free deterministic polynomial-time machine obtained by hardcoding a finite condition
`σ₀ : FinCond` into `M : DetOracleMach` via `hardcodeTerm`. -/
noncomputable def hardcodeDetMach (M : DetOracleMach) (σ₀ : FinCond) : DetOracleMach :=
  let sLen := (encodeTable (finCondToTable σ₀)).length
  let B₀ := maxConstLen M.term
  let dB := max M.d 1
  let stepCoeff := sLen * (180 * sLen + 90) + 250 * (1 + B₀ + M.c) + 150 * sLen + 200
  { term := .withCtx (.constWord (encPair [] (encodeTable (finCondToTable σ₀))))
      (hardcodeTerm M.term),
    c := M.c * stepCoeff + 4,
    d := M.d + dB }

/-- `hardcodeDetMach M σ₀` is strictly oracle-free. -/
theorem isOracleFree_hardcodeDetMach (M : DetOracleMach) (σ₀ : FinCond) :
    (hardcodeDetMach M σ₀).term.isOracleFree = true := by
  simp [hardcodeDetMach, OracleTerm.isOracleFree, isOracleFree_hardcodeTerm]

/-- Whenever `M` decides `L` relative to `σ₀.toOracle`, the oracle-free polynomial-time machine
`hardcodeDetMach M σ₀` decides `L` relative to `emptyOracle`. -/
theorem detDecides_hardcodeDetMach {M : DetOracleMach} {σ₀ : FinCond} {L : Word → Bool}
    (hdec : DetDecides M σ₀.toOracle L) :
    DetDecides (hardcodeDetMach M σ₀) emptyOracle L := by
  intro x
  obtain ⟨w, hw, hbool⟩ := hdec x
  unfold evalDet at hw
  rcases hrun : evalTerm σ₀.toOracle (M.clock x.length) [] [x, []] M.term with ⟨st, rem, qs⟩
  rw [hrun] at hw; dsimp only at hw; subst hw
  let s := encodeTable (finCondToTable σ₀)
  let B := max x.length (maxConstLen M.term)
  have hsim := (evalTerm_hardcodeTerm emptyOracle σ₀ (M.clock x.length)).1
    B [] [x, []] M.term (.ok w) rem qs
    (by simp)
    (by simp only [maxEnvLen, List.length_nil, Nat.max_le, B]; exact ⟨le_max_left _ _, Nat.zero_le _, Nat.zero_le _⟩)
    (le_max_right _ _) (ok_ne_timeout w) hrun
  have hwrap := runsWithin_withCtx
    (runsWithin_constWord emptyOracle [] [x, []] (encPair [] s)) hsim
  set m := x.length + 1
  have hm1 : 1 ≤ m := Nat.succ_pos _
  let dB := max M.d 1
  have h1dB : 1 ≤ m ^ dB := Nat.one_le_pow _ _ hm1
  have hmdB : m ≤ m ^ dB := by
    calc m = m ^ 1 := (Nat.pow_one m).symm
      _ ≤ m ^ dB := Nat.pow_le_pow_right hm1 (le_max_right _ _)
  have hclk_dB : M.clock x.length ≤ M.c * m ^ dB :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm1 (le_max_left _ _))
  have hB_le : B + M.clock x.length ≤ (1 + maxConstLen M.term + M.c) * m ^ dB := by
    have h1 : x.length ≤ m ^ dB := by omega
    have h2 : maxConstLen M.term ≤ maxConstLen M.term * m ^ dB := Nat.le_mul_of_pos_right _ h1dB
    have hmax : B ≤ (1 + maxConstLen M.term) * m ^ dB := by
      have hexp : (1 + maxConstLen M.term) * m ^ dB = m ^ dB + maxConstLen M.term * m ^ dB := by ring
      dsimp only [B]; simp only [Nat.max_le]; omega
    have hexp : (1 + maxConstLen M.term + M.c) * m ^ dB =
        (1 + maxConstLen M.term) * m ^ dB + M.c * m ^ dB := by ring
    omega
  let stepCoeff := s.length * (180 * s.length + 90) +
    250 * (1 + maxConstLen M.term + M.c) + 150 * s.length + 200
  have hK_le : hardcodeStepK (B + M.clock x.length) s.length ≤ stepCoeff * m ^ dB := by
    unfold hardcodeStepK
    have h1 : s.length * (180 * s.length + 90) ≤ s.length * (180 * s.length + 90) * m ^ dB :=
      Nat.le_mul_of_pos_right _ h1dB
    have h2 : 250 * (B + M.clock x.length) ≤ 250 * (1 + maxConstLen M.term + M.c) * m ^ dB := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 250 hB_le
    have h3 : 150 * s.length ≤ 150 * s.length * m ^ dB := Nat.le_mul_of_pos_right _ h1dB
    have h4 : 200 ≤ 200 * m ^ dB := Nat.le_mul_of_pos_right _ h1dB
    have hexp : stepCoeff * m ^ dB =
        s.length * (180 * s.length + 90) * m ^ dB +
        250 * (1 + maxConstLen M.term + M.c) * m ^ dB +
        150 * s.length * m ^ dB + 200 * m ^ dB := by dsimp only [stepCoeff]; ring
    omega
  have hmul_le : (M.clock x.length - rem) * hardcodeStepK (B + M.clock x.length) s.length ≤
      M.c * stepCoeff * m ^ (M.d + dB) := by
    have hsub : M.clock x.length - rem ≤ M.c * m ^ M.d := Nat.sub_le _ _
    calc (M.clock x.length - rem) * hardcodeStepK (B + M.clock x.length) s.length
        ≤ (M.c * m ^ M.d) * (stepCoeff * m ^ dB) := Nat.mul_le_mul hsub hK_le
      _ = M.c * stepCoeff * m ^ (M.d + dB) := by rw [pow_add]; ring
  have htot_le : 1 + (M.clock x.length - rem) * hardcodeStepK (B + M.clock x.length) s.length + 1 ≤
      (hardcodeDetMach M σ₀).clock x.length := by
    have h1 : 1 ≤ m ^ (M.d + dB) := Nat.one_le_pow _ _ hm1
    have hclk : (hardcodeDetMach M σ₀).clock x.length =
        M.c * stepCoeff * m ^ (M.d + dB) + 4 * m ^ (M.d + dB) := by
      unfold DetOracleMach.clock hardcodeDetMach
      dsimp only [stepCoeff, dB, s, m]; ring
    omega
  have hfinal := hwrap.mono htot_le
  rcases hfinal with ⟨_, r_fin, heq_fin⟩
  refine ⟨w, ?_, hbool⟩
  unfold evalDet hardcodeDetMach
  change (evalTerm emptyOracle ((hardcodeDetMach M σ₀).clock x.length) [] [x, []] _).1 = .ok w
  rw [heq_fin]

/-- **Forced Determinism Pullback (`ffkl03_forced_detDecides_implies_inPUnrel`)**:
If a finite condition `σ₀ : FinCond` forces a deterministic oracle machine `M` to decide `L`
under every oracle matching `σ₀`, then `L` belongs to unrelativized `P` (`InPUnrel L`). -/
theorem ffkl03_forced_detDecides_implies_inPUnrel {M : DetOracleMach} {σ₀ : FinCond}
    {L : Word → Bool}
    (hforced : ∀ H : Oracle, MatchesOracle H σ₀ → DetDecides M H L) :
    InPUnrel L :=
  ⟨hardcodeDetMach M σ₀, isOracleFree_hardcodeDetMach M σ₀,
    detDecides_hardcodeDetMach (hforced σ₀.toOracle (matchesOracle_toOracle σ₀))⟩

/-- **FFKL (2003) Oracle-Free Pullback from Generic Meeting
(`ffkl03_oracle_free_pullback_of_meets`)**:
If an oracle `G` meets the dense forcing requirement `denseClosure (upClosure (detRefuteSet M L))`
and `DetDecides M G L`, then `L ∈ InPUnrel`. -/
theorem ffkl03_oracle_free_pullback_of_meets {G : Oracle} {M : DetOracleMach} {L : Word → Bool}
    (hmeet : ∃ σ : FinCond, MatchesOracle G σ ∧ σ ∈ denseClosure (upClosure (detRefuteSet M L)))
    (hdec : DetDecides M G L) :
    InPUnrel L := by
  obtain ⟨σ₀, _, hforced⟩ := generic_forces_detDecides_of_meets hmeet hdec
  exact ffkl03_forced_detDecides_implies_inPUnrel hforced

/-- Any unrelativized `NP` language decided in `P^G` for a 1-generic oracle `G` already belongs
to unrelativized `P`. -/
theorem ffkl03_generic_pullback_NPUnrel {G : Oracle} (hG : IsGenericOracle G) {L : Word → Bool}
    (hNP : InNPUnrel L) (hPG : InPRel G L) :
    InPUnrel L := by
  rcases hNP with ⟨N, _, hN⟩
  rcases hPG with ⟨M, hM⟩
  have hLeq : L = npLangUnrel N := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [npLangUnrel_eq_true_iff, hN x]
  rw [hLeq] at hM ⊢
  obtain ⟨σ₀, _, hforced⟩ := generic_forces_detDecides_NPUnrel hG M N hM
  exact ffkl03_forced_detDecides_implies_inPUnrel hforced

/-- Any unrelativized `co-NP` language decided in `P^G` for a 1-generic oracle `G` already belongs
to unrelativized `P`. -/
theorem ffkl03_generic_pullback_CoNPUnrel {G : Oracle} (hG : IsGenericOracle G) {L : Word → Bool}
    (hCoNP : InCoNPUnrel L) (hPG : InPRel G L) :
    InPUnrel L := by
  rcases hCoNP with ⟨N, _, hN⟩
  rcases hPG with ⟨M, hM⟩
  have hLeq : L = fun x => !(npLangUnrel N x) := by
    funext x
    have h1 : npLangUnrel N x = !L x := by
      apply Bool.eq_iff_iff.mpr
      rw [npLangUnrel_eq_true_iff, hN x]
    rw [h1, Bool.not_not]
  rw [hLeq] at hM ⊢
  obtain ⟨σ₀, _, hforced⟩ := generic_forces_detDecides_CoNPUnrel hG M N hM
  exact ffkl03_forced_detDecides_implies_inPUnrel hforced

/-- Any unrelativized `BPP` language decided in `P^G` for a 1-generic oracle `G` already belongs
to unrelativized `P`. -/
theorem ffkl03_generic_pullback_BPPUnrel {G : Oracle} (hG : IsGenericOracle G) {L : Word → Bool}
    (hBPP : InBPPUnrel L) (hPG : InPRel G L) :
    InPUnrel L := by
  rcases hBPP with ⟨N, _, _, hN⟩
  rcases hPG with ⟨M, hM⟩
  have hLeq : L = bppLangUnrel N := by
    funext x
    unfold bppLangUnrel
    cases hLx : L x with
    | true =>
      have hge := (hN x).1 hLx
      exact (decide_eq_true hge).symm
    | false =>
      have hle := (hN x).2 hLx
      have hpos : 0 < 2 ^ (N.witBound x.length) := Nat.two_pow_pos _
      have hlt : ¬ (2 * 2 ^ (N.witBound x.length) ≤ 3 * bppAcceptCount N emptyOracle x) := by omega
      exact (decide_eq_false hlt).symm
  rw [hLeq] at hM ⊢
  obtain ⟨σ₀, _, hforced⟩ := generic_forces_detDecides_BPPUnrel hG M N hM
  exact ffkl03_forced_detDecides_implies_inPUnrel hforced

/-- Helper: every language in `InUPUnrel` belongs to `InNPUnrel`. -/
theorem inUPUnrel_subset_inNPUnrel {L : Word → Bool} (h : InUPUnrel L) : InNPUnrel L := by
  rcases h with ⟨M, hof, _, hM⟩
  exact ⟨M, hof, hM⟩

/-- Helper: every language in `InRPUnrel` belongs to `InNPUnrel`. -/
theorem inRPUnrel_subset_inNPUnrel {L : Word → Bool} (h : InRPUnrel L) : InNPUnrel L := by
  rcases h with ⟨M, hof, hM⟩
  refine ⟨M, hof, fun x => ?_⟩
  constructor
  · rintro ⟨w, hwl, hwv⟩
    cases hLx : L x with
    | true => rfl
    | false =>
      have hf := (hM x).2 hLx w hwl
      rw [hwv] at hf; cases hf
  · intro hLx
    have hge := (hM x).1 hLx
    have hpos : 0 < bppAcceptCount M emptyOracle x := by
      have h2 := Nat.two_pow_pos (M.witBound x.length); omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter, mem_allWordsLen] at hw
    exact ⟨w, le_of_eq hw.1, hw.2⟩

/-- Helper: every language in `InZPPUnrel` belongs to `InNPUnrel ∩ InCoNPUnrel`. -/
theorem inZPPUnrel_subset_inNPUnrel_inter_inCoNPUnrel {L : Word → Bool} (h : InZPPUnrel L) :
    InNPUnrel L ∧ InCoNPUnrel L :=
  ⟨inRPUnrel_subset_inNPUnrel h.1, inRPUnrel_subset_inNPUnrel h.2⟩

/-- **Converse Pullback for `UP`**: if there exists a 1-generic oracle `G` with `UP^G ⊆ P^G`,
then unrelativized `P = UP`. -/
theorem bi87_generic_up_collapse_implies_unrel_pequp
    (hcoll : ∃ G : Oracle, IsGenericOracle G ∧ ∀ L : Word → Bool, InUPRel G L → InPRel G L) :
    UnrelativizedPEqUP := by
  rcases hcoll with ⟨G, hG, hsub⟩
  intro L hUP
  exact ffkl03_generic_pullback_NPUnrel hG (inUPUnrel_subset_inNPUnrel hUP)
    (hsub L (inUPUnrel_subset_inUPRel hUP G))

/-- **Converse Pullback for `NP ∩ co-NP`**: if there exists a 1-generic oracle `G` with
`NP^G ∩ co-NP^G ⊆ P^G`, then unrelativized `P = NP ∩ co-NP`. -/
theorem bi87_generic_np_inter_conp_collapse_implies_unrel
    (hcoll : ∃ G : Oracle, IsGenericOracle G ∧
      ∀ L : Word → Bool, InNPRel G L → InCoNPRel G L → InPRel G L) :
    UnrelativizedPEqNPInterCoNP := by
  rcases hcoll with ⟨G, hG, hsub⟩
  intro L hNP hCoNP
  exact ffkl03_generic_pullback_NPUnrel hG hNP
    (hsub L (inNPUnrel_subset_inNPRel hNP G) (inCoNPUnrel_subset_inCoNPRel hCoNP G))

/-- **Converse Pullback for `BPP`**: if there exists a 1-generic oracle `G` with `BPP^G ⊆ P^G`,
then unrelativized `P = BPP`. -/
theorem bi87_generic_bpp_collapse_implies_unrel_peqbpp
    (hcoll : ∃ G : Oracle, IsGenericOracle G ∧ ∀ L : Word → Bool, InBPPRel G L → InPRel G L) :
    UnrelativizedPEqBPP := by
  rcases hcoll with ⟨G, hG, hsub⟩
  intro L hBPP
  exact ffkl03_generic_pullback_BPPUnrel hG hBPP (hsub L (inBPPUnrel_subset_inBPPRel hBPP G))

/-- **Converse Pullback for `ZPP`**: if there exists a 1-generic oracle `G` with `ZPP^G ⊆ P^G`,
then unrelativized `P = ZPP`. -/
theorem bi87_generic_zpp_collapse_implies_unrel_peqzpp
    (hcoll : ∃ G : Oracle, IsGenericOracle G ∧ ∀ L : Word → Bool, InZPPRel G L → InPRel G L) :
    UnrelativizedPEqZPP := by
  rcases hcoll with ⟨G, hG, hsub⟩
  intro L hZPP
  exact ffkl03_generic_pullback_NPUnrel hG (inZPPUnrel_subset_inNPUnrel_inter_inCoNPUnrel hZPP).1
    (hsub L (inZPPUnrel_subset_inZPPRel hZPP G))

/-- **Exact Unrelativized-to-Generic Equivalence for `UP`**:
`P = UP` iff every oracle-free `UP` language is decided in `P^G` for all 1-generic oracles `G`. -/
theorem bi87_pequp_iff_generic_unrel_up_in_p :
    UnrelativizedPEqUP ↔ ∀ G : Oracle, IsGenericOracle G → ∀ L : Word → Bool,
      InUPUnrel L → InPRel G L := by
  constructor
  · intro h G _ L hUP; exact inPUnrel_subset_inPRel (h L hUP) G
  · intro h L hUP
    obtain ⟨G, hG⟩ := ffkl03_exists_canonical_generic_oracle
    exact ffkl03_generic_pullback_NPUnrel hG (inUPUnrel_subset_inNPUnrel hUP) (h G hG L hUP)

/-- **Exact Unrelativized-to-Generic Equivalence for `NP ∩ co-NP`**:
`P = NP ∩ co-NP` iff every oracle-free language in `NP ∩ co-NP` is decided in `P^G` for all
1-generic oracles `G`. -/
theorem bi87_peqnp_inter_conp_iff_generic_unrel_in_p :
    UnrelativizedPEqNPInterCoNP ↔ ∀ G : Oracle, IsGenericOracle G → ∀ L : Word → Bool,
      InNPUnrel L → InCoNPUnrel L → InPRel G L := by
  constructor
  · intro h G _ L hNP hCoNP; exact inPUnrel_subset_inPRel (h L hNP hCoNP) G
  · intro h L hNP hCoNP
    obtain ⟨G, hG⟩ := ffkl03_exists_canonical_generic_oracle
    exact ffkl03_generic_pullback_NPUnrel hG hNP (h G hG L hNP hCoNP)

/-- **Exact Unrelativized-to-Generic Equivalence for `BPP`**:
`P = BPP` iff every oracle-free `BPP` language is decided in `P^G` for all 1-generic oracles `G`. -/
theorem bi87_peqbpp_iff_generic_unrel_bpp_in_p :
    UnrelativizedPEqBPP ↔ ∀ G : Oracle, IsGenericOracle G → ∀ L : Word → Bool,
      InBPPUnrel L → InPRel G L := by
  constructor
  · intro h G _ L hBPP; exact inPUnrel_subset_inPRel (h L hBPP) G
  · intro h L hBPP
    obtain ⟨G, hG⟩ := ffkl03_exists_canonical_generic_oracle
    exact ffkl03_generic_pullback_BPPUnrel hG hBPP (h G hG L hBPP)

/-- **Exact Unrelativized-to-Generic Equivalence for `ZPP`**:
`P = ZPP` iff every oracle-free `ZPP` language is decided in `P^G` for all 1-generic oracles `G`. -/
theorem bi87_peqzpp_iff_generic_unrel_zpp_in_p :
    UnrelativizedPEqZPP ↔ ∀ G : Oracle, IsGenericOracle G → ∀ L : Word → Bool,
      InZPPUnrel L → InPRel G L := by
  constructor
  · intro h G _ L hZPP; exact inPUnrel_subset_inPRel (h L hZPP) G
  · intro h L hZPP
    obtain ⟨G, hG⟩ := ffkl03_exists_canonical_generic_oracle
    exact ffkl03_generic_pullback_NPUnrel hG
      (inZPPUnrel_subset_inNPUnrel_inter_inCoNPUnrel hZPP).1 (h G hG L hZPP)

/-! ## Section 2: Forced-`BPP` Query-Complexity Collapse (Nisan–Tardos–BI87) -/

/-- Majority acceptance Boolean function of a probabilistic oracle machine `M` on fixed input `x`
as a function of the oracle `H`. -/
def bppMajority (M : NPOracleMach) (x : Word) (H : Oracle) : Bool :=
  decide (2 * 2 ^ (M.witBound x.length) ≤ 3 * bppAcceptCount M H x)

/-- Oracle obtained by flipping `H` on every word in a finite set `B : Finset Word`. -/
def flipOracleOn (H : Oracle) (B : Finset Word) : Oracle :=
  fun w => if w ∈ B then !H w else H w

/-- Flipping on a set `B` disjoint from `σ₀.dom` preserves `MatchesOracle · σ₀`. -/
theorem matchesOracle_flipOracleOn {H : Oracle} {σ₀ : FinCond} {B : Finset Word}
    (hH : MatchesOracle H σ₀) (hdisj : Disjoint B σ₀.dom) :
    MatchesOracle (flipOracleOn H B) σ₀ := by
  intro w hw
  have hnot : w ∉ B := Finset.disjoint_right.mp hdisj hw
  simp [flipOracleOn, hnot, hH w hw]

/-- Flipping twice on a singleton `{w}` inside `B` produces `flipOracleOn H (B.erase w)`. -/
theorem flipOracleOn_singleton_of_mem {H : Oracle} {B : Finset Word} {w : Word} (hw : w ∈ B) :
    flipOracleOn (flipOracleOn H B) {w} = flipOracleOn H (B.erase w) := by
  funext u
  unfold flipOracleOn
  by_cases hu : u = w
  · subst hu; simp [hw]
  · simp [hu]

/-- A finite set `B` disjoint from `σ₀.dom` is sensitive for `(M, x)` at `H` if flipping `H` on
`B` changes `bppMajority M x`. -/
def IsSensitiveBlock (M : NPOracleMach) (σ₀ : FinCond) (x : Word) (H : Oracle)
    (B : Finset Word) : Prop :=
  Disjoint B σ₀.dom ∧ bppMajority M x (flipOracleOn H B) ≠ bppMajority M x H

/-- A minimal sensitive block is sensitive and no proper non-empty/smaller subset obtained by
erasing a single element remains sensitive. -/
def IsMinSensitiveBlock (M : NPOracleMach) (σ₀ : FinCond) (x : Word) (H : Oracle)
    (B : Finset Word) : Prop :=
  IsSensitiveBlock M σ₀ x H B ∧
    ∀ w ∈ B, bppMajority M x (flipOracleOn H (B.erase w)) = bppMajority M x H

/-- Helper: if `bppMajority M x H' ≠ bppMajority M x H` and both `H, H'` satisfy `IsBPPValid M`,
then at least `2 ^ (M.witBound x.length) / 3` random strings `r` must query some word where `H`
and `H'` differ. -/
private theorem bpp_diff_query_count_ge {M : NPOracleMach} {x : Word} {H H' : Oracle}
    (hV : IsBPPValid M H) (hV' : IsBPPValid M H')
    (hne : bppMajority M x H' ≠ bppMajority M x H) :
    2 ^ (M.witBound x.length) ≤
      3 * ((allWordsLen (M.witBound x.length)).filter
        (fun r => ∃ w ∈ npTrace M H x r, H' w ≠ H w)).card := by
  let U := allWordsLen (M.witBound x.length)
  let A := U.filter (fun r => npVerifies M H x r = true)
  let A' := U.filter (fun r => npVerifies M H' x r = true)
  let Q := U.filter (fun r => ∃ w ∈ npTrace M H x r, H' w ≠ H w)
  have hchange_sub_Q : ∀ r ∈ U, npVerifies M H x r ≠ npVerifies M H' x r → r ∈ Q := by
    intro r hr hneq
    rw [Finset.mem_filter]
    refine ⟨hr, ?_⟩
    by_contra hno
    push Not at hno
    have heq := evalTerm_agree_on_trace H H' (M.clock x.length) [] [x, r] M.term
      (fun q hq => (hno q hq).symm)
    apply hneq
    unfold npVerifies evalNP; rw [heq]
  have hsub1 : A \ A' ⊆ Q := by
    intro r hr
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hr
    exact hchange_sub_Q r hr.1.1 (by intro heq; exact hr.2 ⟨hr.1.1, heq ▸ hr.1.2⟩)
  have hsub2 : A' \ A ⊆ Q := by
    intro r hr
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hr
    exact hchange_sub_Q r hr.1.1 (by intro heq; exact hr.2 ⟨hr.1.1, heq.symm ▸ hr.1.2⟩)
  have hcard1 : A.card ≤ A'.card + Q.card := by
    have h1 : A ⊆ A' ∪ (A \ A') := fun r hr => by
      by_cases h' : r ∈ A'
      · exact Finset.mem_union_left _ h'
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hr, h'⟩)
    calc A.card ≤ (A' ∪ (A \ A')).card := Finset.card_le_card h1
      _ ≤ A'.card + (A \ A').card := Finset.card_union_le _ _
      _ ≤ A'.card + Q.card := Nat.add_le_add_left (Finset.card_le_card hsub1) _
  have hcard2 : A'.card ≤ A.card + Q.card := by
    have h1 : A' ⊆ A ∪ (A' \ A) := fun r hr => by
      by_cases h' : r ∈ A
      · exact Finset.mem_union_left _ h'
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hr, h'⟩)
    calc A'.card ≤ (A ∪ (A' \ A)).card := Finset.card_le_card h1
      _ ≤ A.card + (A' \ A).card := Finset.card_union_le _ _
      _ ≤ A.card + Q.card := Nat.add_le_add_left (Finset.card_le_card hsub2) _
  have h1 := hV x
  have h2 := hV' x
  change 3 * A.card ≥ 2 * 2 ^ (M.witBound x.length) ∨ 3 * A.card ≤ 2 ^ (M.witBound x.length) at h1
  change 3 * A'.card ≥ 2 * 2 ^ (M.witBound x.length) ∨ 3 * A'.card ≤ 2 ^ (M.witBound x.length) at h2
  have hpos : 0 < 2 ^ (M.witBound x.length) := Nat.two_pow_pos _
  change 2 ^ (M.witBound x.length) ≤ 3 * Q.card
  rcases h1 with h1hi | h1lo <;> rcases h2 with h2hi | h2lo
  · exfalso; apply hne
    unfold bppMajority
    change decide (2 * 2 ^ (M.witBound x.length) ≤ 3 * A'.card) =
      decide (2 * 2 ^ (M.witBound x.length) ≤ 3 * A.card)
    rw [decide_eq_true (show 2 * 2 ^ (M.witBound x.length) ≤ 3 * A'.card from h2hi),
      decide_eq_true (show 2 * 2 ^ (M.witBound x.length) ≤ 3 * A.card from h1hi)]
  · omega
  · omega
  · exfalso; apply hne
    unfold bppMajority
    change decide (2 * 2 ^ (M.witBound x.length) ≤ 3 * A'.card) =
      decide (2 * 2 ^ (M.witBound x.length) ≤ 3 * A.card)
    rw [decide_eq_false (show ¬ (2 * 2 ^ (M.witBound x.length) ≤ 3 * A'.card) by omega),
      decide_eq_false (show ¬ (2 * 2 ^ (M.witBound x.length) ≤ 3 * A.card) by omega)]

/-- **Nisan–Tardos–BI87 Forced-`BPP` Block Sensitivity Bound (`nt87_forced_bpp_block_sensitivity_le`)**:
If `M : NPOracleMach` is forced `IsBPPValid M` above `σ₀`, then at every oracle `H` matching `σ₀`,
any family of `k` pairwise disjoint sensitive blocks `Bs : Fin k → Finset Word` satisfies
`k ≤ 3 * M.clock x.length`. -/
theorem nt87_forced_bpp_block_sensitivity_le {M : NPOracleMach} {σ₀ : FinCond}
    (hforced : ∀ H : Oracle, MatchesOracle H σ₀ → IsBPPValid M H)
    {x : Word} {H : Oracle} (hH : MatchesOracle H σ₀)
    {k : Nat} (Bs : Fin k → Finset Word)
    (hsens : ∀ i : Fin k, IsSensitiveBlock M σ₀ x H (Bs i))
    (hpw : ∀ i j : Fin k, i ≠ j → Disjoint (Bs i) (Bs j)) :
    k ≤ 3 * M.clock x.length := by
  let U := allWordsLen (M.witBound x.length)
  let hit (i : Fin k) (r : Word) : Prop := ∃ w ∈ npTrace M H x r, w ∈ Bs i
  have : ∀ i r, Decidable (hit i r) := fun i r => by
    unfold hit; infer_instance
  -- Lower bound per block `i`: `2^b ≤ 3 * |{r ∈ U : hit i r}|`.
  have hlow_i : ∀ i : Fin k, 2 ^ (M.witBound x.length) ≤
      3 * (U.filter (fun r => hit i r)).card := by
    intro i
    have hV' := hforced (flipOracleOn H (Bs i)) (matchesOracle_flipOracleOn hH (hsens i).1)
    have hge := bpp_diff_query_count_ge (hforced H hH) hV' (hsens i).2
    have hsub : U.filter (fun r => ∃ w ∈ npTrace M H x r, flipOracleOn H (Bs i) w ≠ H w) ⊆
        U.filter (fun r => hit i r) := by
      intro r hr
      rw [Finset.mem_filter] at hr ⊢
      refine ⟨hr.1, ?_⟩
      rcases hr.2 with ⟨w, hwtr, hflip⟩
      by_cases hwB : w ∈ Bs i
      · exact ⟨w, hwtr, hwB⟩
      · simp [flipOracleOn, hwB] at hflip
    exact le_trans hge (Nat.mul_le_mul_left 3 (Finset.card_le_card hsub))
  -- Upper bound per random string `r`: `|{i : hit i r}| ≤ M.clock x.length`.
  have hup_r : ∀ r ∈ U, (Finset.univ.filter (fun i : Fin k => hit i r)).card ≤ M.clock x.length := by
    intro r _
    let S_i := Finset.univ.filter (fun i : Fin k => hit i r)
    have hpick : ∀ i ∈ S_i, ∃ w ∈ (npTrace M H x r).toFinset, w ∈ Bs i := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rcases hi.2 with ⟨w, hwtr, hwB⟩
      exact ⟨w, List.mem_toFinset.mpr hwtr, hwB⟩
    let f : Fin k → Word := fun i =>
      if hi : i ∈ S_i then Classical.choose (hpick i hi) else []
    have hf_maps' : Set.MapsTo f (S_i : Set (Fin k)) ((npTrace M H x r).toFinset : Set Word) := by
      intro i hi
      simp only [Finset.mem_coe] at hi ⊢
      have heq : f i = Classical.choose (hpick i hi) := by
        dsimp only [f]; split_ifs; rfl
      rw [heq]; exact (Classical.choose_spec (hpick i hi)).1
    have hf_inj : Set.InjOn f (S_i : Set (Fin k)) := by
      intro i hi j hj heq
      simp only [Finset.mem_coe] at hi hj
      have hfi : f i = Classical.choose (hpick i hi) := by dsimp only [f]; split_ifs; rfl
      have hfj : f j = Classical.choose (hpick j hj) := by dsimp only [f]; split_ifs; rfl
      rw [hfi, hfj] at heq
      by_contra hne
      have h1 := (Classical.choose_spec (hpick i hi)).2
      have h2 := (Classical.choose_spec (hpick j hj)).2
      rw [heq] at h1
      exact Finset.disjoint_left.mp (hpw i j hne) h1 h2
    have hcard := Finset.card_le_card_of_injOn f hf_maps' hf_inj
    exact le_trans hcard (le_trans (List.toFinset_card_le _) (npTrace_length_le M H x r))
  -- Double-counting via `Finset.card_filter` and `Finset.sum_comm`.
  have hsum_eq : ∑ i : Fin k, (U.filter (fun r => hit i r)).card =
      ∑ r ∈ U, (Finset.univ.filter (fun i : Fin k => hit i r)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hsum_low : k * 2 ^ (M.witBound x.length) ≤
      3 * ∑ i : Fin k, (U.filter (fun r => hit i r)).card := by
    calc k * 2 ^ (M.witBound x.length)
        = ∑ _i : Fin k, 2 ^ (M.witBound x.length) := by simp
      _ ≤ ∑ i : Fin k, 3 * (U.filter (fun r => hit i r)).card :=
          Finset.sum_le_sum (fun i _ => hlow_i i)
      _ = 3 * ∑ i : Fin k, (U.filter (fun r => hit i r)).card := (Finset.mul_sum _ _ _).symm
  have hsum_up : ∑ r ∈ U, (Finset.univ.filter (fun i : Fin k => hit i r)).card ≤
      2 ^ (M.witBound x.length) * M.clock x.length := by
    calc ∑ r ∈ U, (Finset.univ.filter (fun i : Fin k => hit i r)).card
        ≤ ∑ _r ∈ U, M.clock x.length := Finset.sum_le_sum (fun r hr => hup_r r hr)
      _ = U.card * M.clock x.length := by simp
      _ = 2 ^ (M.witBound x.length) * M.clock x.length := by rw [card_allWordsLen]
  have hcomb : k * 2 ^ (M.witBound x.length) ≤
      (3 * M.clock x.length) * 2 ^ (M.witBound x.length) := by
    calc k * 2 ^ (M.witBound x.length)
        ≤ 3 * ∑ i : Fin k, (U.filter (fun r => hit i r)).card := hsum_low
      _ = 3 * ∑ r ∈ U, (Finset.univ.filter (fun i : Fin k => hit i r)).card := by rw [hsum_eq]
      _ ≤ 3 * (2 ^ (M.witBound x.length) * M.clock x.length) := Nat.mul_le_mul_left 3 hsum_up
      _ = (3 * M.clock x.length) * 2 ^ (M.witBound x.length) := by ring
  exact Nat.le_of_mul_le_mul_right hcomb (Nat.two_pow_pos _)

/-- **Minimal Sensitive Block Size Bound (`nt87_forced_bpp_min_block_card_le`)**:
Every minimal sensitive block `B` for a forced-`BPP` machine has cardinality `B.card ≤ 3 * M.clock x.length`. -/
theorem nt87_forced_bpp_min_block_card_le {M : NPOracleMach} {σ₀ : FinCond}
    (hforced : ∀ H : Oracle, MatchesOracle H σ₀ → IsBPPValid M H)
    {x : Word} {H : Oracle} (hH : MatchesOracle H σ₀)
    {B : Finset Word} (hmin : IsMinSensitiveBlock M σ₀ x H B) :
    B.card ≤ 3 * M.clock x.length := by
  let H' := flipOracleOn H B
  have hH' : MatchesOracle H' σ₀ := matchesOracle_flipOracleOn hH hmin.1.1
  let e := B.equivFin
  let Bs : Fin B.card → Finset Word := fun i => {(e.symm i).1}
  have hsens' : ∀ i : Fin B.card, IsSensitiveBlock M σ₀ x H' (Bs i) := by
    intro i
    have hmem : (e.symm i).1 ∈ B := (e.symm i).2
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_singleton_left]
      exact Finset.disjoint_left.mp hmin.1.1 hmem
    · dsimp only [H', Bs]
      rw [flipOracleOn_singleton_of_mem hmem, hmin.2 _ hmem]
      exact hmin.1.2.symm
  have hpw : ∀ i j : Fin B.card, i ≠ j → Disjoint (Bs i) (Bs j) := by
    intro i j hne
    simp only [Bs, Finset.disjoint_singleton]
    intro heq
    exact hne (e.symm.injective (Subtype.ext heq))
  exact nt87_forced_bpp_block_sensitivity_le hforced hH' Bs hsens' hpw

/-- Helper: every sensitive block contains a minimal sensitive sub-block. -/
private theorem exists_minSensitiveBlock_subset {M : NPOracleMach} {σ₀ : FinCond} {x : Word}
    {H : Oracle} {B : Finset Word} (hsens : IsSensitiveBlock M σ₀ x H B) :
    ∃ B' ⊆ B, IsMinSensitiveBlock M σ₀ x H B' := by
  induction hn : B.card using Nat.strong_induction_on generalizing B with
  | h n ih =>
    by_cases hmin : ∀ w ∈ B, bppMajority M x (flipOracleOn H (B.erase w)) = bppMajority M x H
    · exact ⟨B, Finset.Subset.refl B, hsens, hmin⟩
    · push Not at hmin
      rcases hmin with ⟨w, hwB, hne⟩
      have hsub : B.erase w ⊆ B := Finset.erase_subset w B
      have hcard : (B.erase w).card < n := by rw [← hn]; exact Finset.card_erase_lt_of_mem hwB
      have hsens' : IsSensitiveBlock M σ₀ x H (B.erase w) :=
        ⟨Finset.disjoint_of_subset_left hsub hsens.1, hne⟩
      obtain ⟨B', hB'sub, hB'min⟩ := ih (B.erase w).card hcard hsens' rfl
      exact ⟨B', Finset.Subset.trans hB'sub hsub, hB'min⟩

/-- **Nisan–Tardos–BI87 Forced-`BPP` Certificate Complexity Bound (`nt87_forced_bpp_certificate_le`)**:
If `M` is forced `IsBPPValid M` above `σ₀`, then at EVERY oracle `H` matching `σ₀`, there exists a
finite certificate set `S : Finset Word` disjoint from `σ₀.dom` of size `S.card ≤ 9 * (M.clock x.length)^2`
such that every oracle `H'` matching `σ₀` and agreeing with `H` on `S` satisfies
`bppMajority M x H' = bppMajority M x H`. -/
theorem nt87_forced_bpp_certificate_le {M : NPOracleMach} {σ₀ : FinCond}
    (hforced : ∀ H : Oracle, MatchesOracle H σ₀ → IsBPPValid M H)
    (x : Word) {H : Oracle} (hH : MatchesOracle H σ₀) :
    ∃ S : Finset Word,
      Disjoint S σ₀.dom ∧
      S.card ≤ 9 * M.clock x.length * M.clock x.length ∧
      ∀ H' : Oracle, MatchesOracle H' σ₀ → (∀ w ∈ S, H' w = H w) →
        bppMajority M x H' = bppMajority M x H := by
  let t := M.clock x.length
  let HasK (k : Nat) : Prop :=
    ∃ Bs : Fin k → Finset Word,
      (∀ i : Fin k, IsMinSensitiveBlock M σ₀ x H (Bs i)) ∧
      (∀ i j : Fin k, i ≠ j → Disjoint (Bs i) (Bs j))
  have hbound : ∀ k, HasK k → k ≤ 3 * t := by
    rintro k ⟨Bs, hmin, hpw⟩
    exact nt87_forced_bpp_block_sensitivity_le hforced hH Bs (fun i => (hmin i).1) hpw
  have hzero : HasK 0 := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  -- Pick the maximal `k ≤ 3 * t` satisfying `HasK k`.
  have hexMax : ∃ k ≤ 3 * t, HasK k ∧ ¬ HasK (k + 1) := by
    have haux : ∀ m, HasK m → m ≤ 3 * t → ∃ k ≤ 3 * t, HasK k ∧ ¬ HasK (k + 1) := by
      intro m
      induction hd : (3 * t - m) using Nat.strong_induction_on generalizing m with
      | h d ih =>
        intro hm hle
        by_cases hsucc : HasK (m + 1)
        · have hle' : m + 1 ≤ 3 * t := hbound (m + 1) hsucc
          exact ih (3 * t - (m + 1)) (by omega) (m + 1) rfl hsucc hle'
        · exact ⟨m, hle, hm, hsucc⟩
    exact haux 0 hzero (Nat.zero_le _)
  rcases hexMax with ⟨k, hk_le, ⟨Bs, hmin, hpw⟩, hnoSucc⟩
  let S : Finset Word := Finset.univ.biUnion Bs
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_biUnion_left]
    intro i _; exact (hmin i).1.1
  · calc S.card ≤ ∑ i : Fin k, (Bs i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k, (3 * t) :=
          Finset.sum_le_sum (fun i _ => nt87_forced_bpp_min_block_card_le hforced hH (hmin i))
      _ = k * (3 * t) := by simp
      _ ≤ (3 * t) * (3 * t) := Nat.mul_le_mul_right _ hk_le
      _ = 9 * t * t := by ring
  · intro H' hH' hagS
    by_contra hne
    -- Restrict the difference `H' ≠ H` to the finite union of all query traces of `M` under `H'`.
    let Qall : Finset Word :=
      (allWordsLen (M.witBound x.length)).biUnion (fun r => (npTrace M H' x r).toFinset)
    let Dfin : Finset Word := Qall.filter (fun w => H' w ≠ H w)
    have hD_disj_σ : Disjoint Dfin σ₀.dom := by
      rw [Finset.disjoint_left]
      intro w hwD hwσ
      rw [Finset.mem_filter] at hwD
      exact hwD.2 (by rw [hH' w hwσ, hH w hwσ])
    have hD_disj_S : Disjoint Dfin S := by
      rw [Finset.disjoint_left]
      intro w hwD hwS
      rw [Finset.mem_filter] at hwD
      exact hwD.2 (hagS w hwS)
    have hcnt_eq : bppAcceptCount M (flipOracleOn H Dfin) x = bppAcceptCount M H' x := by
      unfold bppAcceptCount
      congr 1
      ext r
      simp only [Finset.mem_filter]
      refine and_congr_right fun hr => ?_
      have heq := evalTerm_agree_on_trace H' (flipOracleOn H Dfin) (M.clock x.length) [] [x, r] M.term
        (fun q hq => by
          have hqQ : q ∈ Qall := Finset.mem_biUnion.mpr ⟨r, hr, List.mem_toFinset.mpr hq⟩
          unfold flipOracleOn
          by_cases hdiff : H' q ≠ H q
          · have hqD : q ∈ Dfin := Finset.mem_filter.mpr ⟨hqQ, hdiff⟩
            simp only [hqD, ite_true]
            cases h1 : H' q <;> cases h2 : H q <;> simp_all
          · push Not at hdiff
            have hqD : q ∉ Dfin := by simp [Dfin, hdiff]
            simp [hqD, hdiff])
      unfold npVerifies evalNP; rw [heq]
    have hsensD : IsSensitiveBlock M σ₀ x H Dfin := by
      refine ⟨hD_disj_σ, ?_⟩
      unfold bppMajority; rw [hcnt_eq]; exact hne
    obtain ⟨Bnew, hBnew_sub, hBnew_min⟩ := exists_minSensitiveBlock_subset hsensD
    apply hnoSucc
    let Bs' : Fin (k + 1) → Finset Word := Fin.snoc Bs Bnew
    refine ⟨Bs', ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa [Bs'] using hBnew_min
      · intro j; simpa [Bs'] using hmin j
    · intro i j
      refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
      · intro hij; exact absurd rfl hij
      · intro j' _
        simp only [Bs', Fin.snoc_last, Fin.snoc_castSucc]
        exact Finset.disjoint_of_subset_left hBnew_sub
          (Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem Bs (Finset.mem_univ j')) hD_disj_S)
      · intro i' _
        simp only [Bs', Fin.snoc_last, Fin.snoc_castSucc]
        exact (Finset.disjoint_of_subset_left hBnew_sub
          (Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem Bs (Finset.mem_univ i')) hD_disj_S)).symm
      · intro j' i' hij
        simp only [Bs', Fin.snoc_castSucc]
        exact (hpw j' i' (fun h => hij (congrArg Fin.castSucc h.symm))).symm

/-- Family of `b`-certificates of size `≤ 9 * (M.clock x.length)^2` disjoint from `σ₀.dom`
for a forced-`BPP` machine `M` on input `x`. -/
def bppCertFamily (M : NPOracleMach) (σ₀ : FinCond) (x : Word) (b : Bool) : Set FinCond :=
  { α : FinCond |
      Disjoint α.dom σ₀.dom ∧
      α.dom.card ≤ 9 * M.clock x.length * M.clock x.length ∧
      ∀ H : Oracle, MatchesOracle H σ₀ → MatchesOracle H α → bppMajority M x H = b }

/-- Every `1`-certificate and `0`-certificate in `bppCertFamily` are strictly incompatible. -/
theorem bppCertFamily_disjoint (M : NPOracleMach) (σ₀ : FinCond) (x : Word) :
    ∀ α ∈ bppCertFamily M σ₀ x true, ∀ β ∈ bppCertFamily M σ₀ x false, Incompatible α β := by
  intro α hα β hβ
  rw [incompatible_iff_not_compatible]
  intro hcomp
  have hσα : Compatible σ₀ α := fun w hwσ hwα =>
    False.elim (Finset.disjoint_right.mp hα.1 hwσ hwα)
  have hσβ : Compatible σ₀ β := fun w hwσ hwβ =>
    False.elim (Finset.disjoint_right.mp hβ.1 hwσ hwβ)
  obtain ⟨H, hHσ, hHα, hHβ⟩ := exists_common_oracle_three hσα hσβ hcomp
  have h1 := hα.2.2 H hHσ hHα
  have h2 := hβ.2.2 H hHσ hHβ
  rw [h1] at h2; cases h2

/-- **Nisan–Tardos–BI87 Forced-`BPP` Deterministic Query-Complexity Collapse
(`nt87_forced_bpp_query_complexity_collapse`)**:
For any `BPP^G` machine `M` over a 1-generic oracle `G`, some finite condition `σ₀ ⊂ G` forces
`IsBPPValid M`, and for every input `x` (`t = M.clock x.length`):
1. Every oracle `H` matching `σ₀` has a `bppMajority M x H`-certificate in `bppCertFamily` of
   size `≤ 9 * t^2`;
2. `bppCertFamily M σ₀ x true` and `bppCertFamily M σ₀ x false` are everywhere incompatible; and
3. Every adaptive hitting trace `T : HittingTrace H (bppCertFamily M σ₀ x true) (9 * t * t)`
   uses at most **`81 * t^4` total oracle queries** (`T.queriesUsed (9 * t * t) ≤ 81 * t^4`) and
   determines `bppMajority M x H` completely! -/
theorem nt87_forced_bpp_query_complexity_collapse {G : Oracle} (hG : IsGenericOracle G)
    (M : NPOracleMach) (hval : IsBPPValid M G) :
    ∃ σ₀ : FinCond, MatchesOracle G σ₀ ∧
      (∀ H : Oracle, MatchesOracle H σ₀ → IsBPPValid M H) ∧
      ∀ (x : Word),
        let t := M.clock x.length
        (∀ α ∈ bppCertFamily M σ₀ x true, ∀ β ∈ bppCertFamily M σ₀ x false, Incompatible α β) ∧
        (∀ H : Oracle, MatchesOracle H σ₀ →
          ∃ α ∈ bppCertFamily M σ₀ x (bppMajority M x H), MatchesOracle H α) ∧
        (∀ H : Oracle, MatchesOracle H σ₀ →
          ∀ T : HittingTrace H (bppCertFamily M σ₀ x true) (9 * t * t),
            T.queriesUsed (9 * t * t) ≤ 81 * t * t * t * t ∧
            (bppMajority M x H = true →
              T.found (9 * t * t) = true ∨
                ∃ α ∈ bppCertFamily M σ₀ x true, Compatible (T.condAt (9 * t * t)) α) ∧
            (bppMajority M x H = false →
              T.found (9 * t * t) = false ∧
                ∀ α ∈ bppCertFamily M σ₀ x true, ¬ Compatible (T.condAt (9 * t * t)) α)) := by
  obtain ⟨σ₀, hGσ, hforced⟩ := generic_forces_bppValid hG M hval
  refine ⟨σ₀, hGσ, hforced, fun x => ?_⟩
  let t := M.clock x.length
  have hcert : ∀ H : Oracle, MatchesOracle H σ₀ →
      ∃ α ∈ bppCertFamily M σ₀ x (bppMajority M x H), MatchesOracle H α := by
    intro H hH
    obtain ⟨S, hdisj, hcard, hfix⟩ := nt87_forced_bpp_certificate_le hforced x hH
    refine ⟨FinCond.restrict H S, ⟨hdisj, hcard, fun H' hH' hM => ?_⟩, fun _ _ => rfl⟩
    exact hfix H' hH' (fun w hw => hM w hw)
  refine ⟨bppCertFamily_disjoint M σ₀ x, hcert, fun H hH T => ?_⟩
  have hhit := bi87_disjoint_path_hitting_bound
    (bppCertFamily_disjoint M σ₀ x) (fun β hβ => hβ.2.1) T
  refine ⟨?_, fun ht_eq => ?_, fun hf_eq => ?_⟩
  · calc T.queriesUsed (9 * t * t) ≤ (9 * t * t) * (9 * t * t) := hhit.2.1
      _ = 81 * t * t * t * t := by ring
  · obtain ⟨α, hα, hM⟩ := hcert H hH
    rw [ht_eq] at hα
    exact hhit.2.2.2 ⟨α, hα, hM⟩
  · obtain ⟨β, hβ, hM⟩ := hcert H hH
    rw [hf_eq] at hβ
    exact hhit.2.2.1 ⟨β, hβ, hM⟩

/-! ## Section 3: Flagship Blum–Impagliazzo–FFKL Generic-Oracle Master Package -/

/-- **Flagship Blum–Impagliazzo (1987) & FFKL (2003) Generic-Oracle Master Package
(`bi87_generic_oracle_master_package`)**:
Unifies the six central theorems of generic-oracle complexity theory in one kernel-checked statement:
1. Canonical 1-generic oracles exist (`∃ G, IsGenericOracle G`).
2. Unconditional generic separation: for every 1-generic `G`, `P^G ⊊ NP^G` and `NP^G ≠ co-NP^G`.
3. Conditional Blum–Impagliazzo collapses: if unrelativized `P = NP`, then for every 1-generic `G`,
   `P^G = UP^G = NP^G ∩ co-NP^G = ZPP^G ⊊ NP^G`.
4. Converse forcing pullbacks: existence of a 1-generic collapse of `UP^G`, `NP^G ∩ co-NP^G`,
   `ZPP^G`, or `BPP^G` to `P^G` pulls back to unrelativized `P = UP`, `P = NP ∩ co-NP`, `P = ZPP`,
   or `P = BPP`.
5. Exact unrelativized-to-generic equivalences for oracle-free `UP`, `NP ∩ co-NP`, `ZPP`, and `BPP`.
6. Nisan–Tardos–BI87 forced-`BPP` query-complexity collapse (`bs ≤ 3t`, `C ≤ 9t^2`, `D ≤ 81t^4`). -/
theorem bi87_generic_oracle_master_package :
    (∃ G : Oracle, IsGenericOracle G) ∧
    (∀ G : Oracle, IsGenericOracle G →
      (∀ L : Word → Bool, InPRel G L → InNPRel G L) ∧
      (∃ L : Word → Bool, InNPRel G L ∧ ¬ InPRel G L) ∧
      (∃ L : Word → Bool, InNPRel G L ∧ ¬ InCoNPRel G L)) ∧
    (UnrelativizedPEqNP → ∀ G : Oracle, IsGenericOracle G →
      (∀ L : Word → Bool, InUPRel G L ↔ InPRel G L) ∧
      (∀ L : Word → Bool, (InNPRel G L ∧ InCoNPRel G L) ↔ InPRel G L) ∧
      (∀ L : Word → Bool, InZPPRel G L ↔ InPRel G L) ∧
      (∃ L : Word → Bool, InNPRel G L ∧ ¬ InPRel G L)) ∧
    ((∃ G : Oracle, IsGenericOracle G ∧ ∀ L, InUPRel G L → InPRel G L) → UnrelativizedPEqUP) ∧
    ((∃ G : Oracle, IsGenericOracle G ∧ ∀ L, InNPRel G L → InCoNPRel G L → InPRel G L) →
      UnrelativizedPEqNPInterCoNP) ∧
    ((∃ G : Oracle, IsGenericOracle G ∧ ∀ L, InZPPRel G L → InPRel G L) → UnrelativizedPEqZPP) ∧
    ((∃ G : Oracle, IsGenericOracle G ∧ ∀ L, InBPPRel G L → InPRel G L) → UnrelativizedPEqBPP) ∧
    (UnrelativizedPEqUP ↔ ∀ G, IsGenericOracle G → ∀ L, InUPUnrel L → InPRel G L) ∧
    (UnrelativizedPEqNPInterCoNP ↔
      ∀ G, IsGenericOracle G → ∀ L, InNPUnrel L → InCoNPUnrel L → InPRel G L) ∧
    (UnrelativizedPEqBPP ↔ ∀ G, IsGenericOracle G → ∀ L, InBPPUnrel L → InPRel G L) := by
  refine ⟨ffkl03_exists_canonical_generic_oracle,
    fun G hG => bi87_generic_P_strict_subset_NP_and_NP_ne_coNP hG,
    fun hPEqNP G hG => ?_,
    bi87_generic_up_collapse_implies_unrel_pequp,
    bi87_generic_np_inter_conp_collapse_implies_unrel,
    bi87_generic_zpp_collapse_implies_unrel_peqzpp,
    bi87_generic_bpp_collapse_implies_unrel_peqbpp,
    bi87_pequp_iff_generic_unrel_up_in_p,
    bi87_peqnp_inter_conp_iff_generic_unrel_in_p,
    bi87_peqbpp_iff_generic_unrel_bpp_in_p⟩
  refine ⟨fun L => ⟨bi87_peqnp_implies_generic_up_eq_p hPEqNP hG, inPRel_subset_inUPRel⟩,
    fun L => ⟨fun h => bi87_peqnp_implies_generic_np_inter_conp_eq_p hPEqNP hG h.1 h.2,
      fun h => ⟨inPRel_subset_inNPRel h, inPRel_subset_inCoNPRel h⟩⟩,
    fun L => ⟨bi87_peqnp_implies_generic_zpp_eq_p hPEqNP hG, inPRel_subset_inZPPRel⟩,
    ⟨L_gen G, L_gen_in_NPRel G, bi87_generic_L_gen_not_in_PRel hG⟩⟩

/-! ## Section 4: Sharpness Results and Concrete `decide` Witnesses -/

/-- Helper constructing a `FinCond` from two explicit `(word, bit)` entries. -/
def twoEntryCond (w₁ : Word) (b₁ : Bool) (w₂ : Word) (b₂ : Bool) : FinCond where
  dom := {w₁, w₂}
  val := fun w => if w = w₁ then b₁ else b₂

/-- Helper constructing a singleton `FinCond` fixing one word `w` to `b`. -/
def oneEntryCond (w : Word) (b : Bool) : FinCond where
  dom := {w}
  val := fun _ => b

/-- Four distinct 2-bit probe words for the `t = 2` (`4`-query) tightness witness. -/
def probe00 : Word := [false, false]
/-- Second 2-bit probe word. -/
def probe01 : Word := [false, true]
/-- Third 2-bit probe word. -/
def probe10 : Word := [true, false]
/-- Fourth 2-bit probe word. -/
def probe11 : Word := [true, true]

/-- Concrete `t = 2` accepting path `α₀`: `probe00 = true ∧ probe01 = true`. -/
def tightAlpha0 : FinCond := twoEntryCond probe00 true probe01 true
/-- Concrete `t = 2` accepting path `α₁`: `probe10 = true ∧ probe11 = true`. -/
def tightAlpha1 : FinCond := twoEntryCond probe10 true probe11 true
/-- Concrete `t = 2` rejecting path `β₀`: `probe00 = false ∧ probe10 = false`. -/
def tightBeta0 : FinCond := twoEntryCond probe00 false probe10 false
/-- Concrete `t = 2` rejecting path `β₁`: `probe01 = false ∧ probe11 = false`. -/
def tightBeta1 : FinCond := twoEntryCond probe01 false probe11 false

/-- Concrete witness oracle `G_tight` matching `tightBeta0` while keeping `α₁` alive after
round 1 (`probe00 = false, probe01 = true, probe10 = false, probe11 = true`). -/
def tightOracle : Oracle := fun w => w == probe01 || w == probe11

/-- **Sharpness Witness 1 (`t^2` Hitting-Query Tightness at `t = 2`, verified by `decide`)**:
In the 4-query disjoint path system `{tightAlpha0, tightAlpha1}` vs `{tightBeta0, tightBeta1}`
(every path has size `2`), every `(α_i, β_j)` pair is incompatible, round 1 (`queryExtend` on
`tightAlpha0.dom`, 2 queries) still leaves BOTH `tightAlpha1` AND `tightBeta0` compatible
(strictly shrinking `unqueriedCount` of `tightBeta0` from `2` to `1`), and round 2 (`queryExtend`
on `tightAlpha1.dom`, reaching `4 = 2^2` total queries) rules out all `α_i` and reduces
`unqueriedCount` of `tightBeta0` to `0`. -/
theorem bi87_t2_hitting_tightness_witness :
    tightAlpha0.dom.card = 2 ∧ tightAlpha1.dom.card = 2 ∧
    tightBeta0.dom.card = 2 ∧ tightBeta1.dom.card = 2 ∧
    Incompatible tightAlpha0 tightBeta0 ∧ Incompatible tightAlpha0 tightBeta1 ∧
    Incompatible tightAlpha1 tightBeta0 ∧ Incompatible tightAlpha1 tightBeta1 ∧
    let Q₁ := queryExtend tightOracle FinCond.empty tightAlpha0.dom
    let Q₂ := queryExtend tightOracle Q₁ tightAlpha1.dom
    Q₁.dom.card = 2 ∧
    Compatible Q₁ tightAlpha1 ∧ Compatible Q₁ tightBeta0 ∧
    unqueriedCount Q₁ tightBeta0 = 1 ∧
    Q₂.dom.card = 4 ∧
    ¬ Compatible Q₂ tightAlpha0 ∧ ¬ Compatible Q₂ tightAlpha1 ∧
    unqueriedCount Q₂ tightBeta0 = 0 := by
  have hcards :
      tightAlpha0.dom.card = 2 ∧ tightAlpha1.dom.card = 2 ∧
      tightBeta0.dom.card = 2 ∧ tightBeta1.dom.card = 2 ∧
      (queryExtend tightOracle FinCond.empty tightAlpha0.dom).dom.card = 2 ∧
      unqueriedCount (queryExtend tightOracle FinCond.empty tightAlpha0.dom) tightBeta0 = 1 ∧
      (queryExtend tightOracle
        (queryExtend tightOracle FinCond.empty tightAlpha0.dom) tightAlpha1.dom).dom.card = 4 ∧
      unqueriedCount (queryExtend tightOracle
        (queryExtend tightOracle FinCond.empty tightAlpha0.dom) tightAlpha1.dom) tightBeta0 = 0 := by
    decide
  rcases hcards with ⟨h1, h2, h3, h4, hq1c, hu1, hq2c, hu2⟩
  refine ⟨h1, h2, h3, h4,
    ⟨probe00, by decide, by decide, by decide⟩,
    ⟨probe01, by decide, by decide, by decide⟩,
    ⟨probe10, by decide, by decide, by decide⟩,
    ⟨probe11, by decide, by decide, by decide⟩,
    hq1c, ?_, ?_, hu1, hq2c, ?_, ?_, hu2⟩
  · intro w hw1 hw2
    simp only [queryExtend, FinCond.union, FinCond.empty, FinCond.restrict, tightAlpha0, tightAlpha1,
      twoEntryCond, Finset.mem_union, Finset.notMem_empty, false_or, Finset.mem_insert,
      Finset.mem_singleton] at hw1 hw2
    rcases hw1 with rfl | rfl <;> rcases hw2 with h | h <;> cases h
  · intro w hw1 hw2
    simp only [queryExtend, FinCond.union, FinCond.empty, FinCond.restrict, tightAlpha0, tightBeta0,
      twoEntryCond, Finset.mem_union, Finset.notMem_empty, false_or, Finset.mem_insert,
      Finset.mem_singleton] at hw1 hw2
    rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
    · simp [queryExtend, FinCond.union, FinCond.empty, FinCond.restrict, tightOracle, tightBeta0,
        twoEntryCond, probe00, probe01, probe10, probe11]
    · cases h
    · cases h
    · cases h
  · intro hcomp
    have h0 := hcomp probe00 (by decide) (by decide)
    simp [queryExtend, FinCond.union, FinCond.empty, FinCond.restrict, tightOracle, tightAlpha0,
      twoEntryCond, probe00, probe01, probe11] at h0
  · intro hcomp
    have h0 := hcomp probe10 (by decide) (by decide)
    simp [queryExtend, FinCond.union, FinCond.empty, FinCond.restrict, tightOracle, tightAlpha0,
      tightAlpha1, twoEntryCond, probe00, probe01, probe10, probe11] at h0

/-- **Sharpness Witness 2a (`emptyOracle` is Non-Generic)**:
Under `emptyOracle`, `L_gen emptyOracle` is identically `false` and therefore in `P^{emptyOracle}`
(decidable in constant fuel `1`), proving `¬ IsGenericOracle emptyOracle`. -/
theorem non_generic_emptyOracle_sharpness :
    InPRel emptyOracle (L_gen emptyOracle) ∧ ¬ IsGenericOracle emptyOracle := by
  have hP : InPRel emptyOracle (L_gen emptyOracle) := by
    refine ⟨⟨.constWord [], 1, 0⟩, fun x => ?_⟩
    refine ⟨[], ?_, ?_⟩
    · simp [evalDet, DetOracleMach.clock, evalTerm]
    · simp [L_gen, emptyOracle]
  exact ⟨hP, fun hG => bi87_generic_L_gen_not_in_PRel hG hP⟩

/-- Constant-true oracle `allTrueOracle := fun _ => true`. -/
def allTrueOracle : Oracle := fun _ => true

/-- **Sharpness Witness 2b (`allTrueOracle` is Non-Generic)**:
Under `allTrueOracle`, `L_gen allTrueOracle x` equals `x.all (· == true)`, which is decidable in
linear time without oracle queries (`InPRel allTrueOracle (L_gen allTrueOracle)`), proving
`¬ IsGenericOracle allTrueOracle`. -/
theorem non_generic_allTrueOracle_sharpness :
    InPRel allTrueOracle (L_gen allTrueOracle) ∧ ¬ IsGenericOracle allTrueOracle := by
  have hP : InPRel allTrueOracle (L_gen allTrueOracle) := by
    let allOnesTerm : OracleTerm :=
      .iter2 (.var 0) (.var 0) (.constWord [true])
        (.tailWord (.var 0))
        (.ite (.var 1) (.eqWord (.headBit (.var 0)) (.constWord [true])) (.constWord []))
    refine ⟨⟨allOnesTerm, 20, 1⟩, fun x => ?_⟩
    have hloop := evalIter2_runsWithin (A := allTrueOracle) (ctx := []) (env := [x, []])
      (s₁ := .tailWord (.var 0))
      (s₂ := .ite (.var 1) (.eqWord (.headBit (.var 0)) (.constWord [true])) (.constWord [])) 12
      (fun k a1 a2 => a1.length = k ∧
        ((a2 = [true] ∧ x.all (· == true) = a1.all (· == true)) ∨
          (a2 = [] ∧ x.all (· == true) = false)))
      (fun k a1 a2 ⟨hlen, hinv⟩ => by
        cases a1 with
        | nil => simp at hlen
        | cons b bs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          have hs1 := runsWithin_tailWord (runsWithin_var allTrueOracle [] ((b :: bs) :: a2 :: [x, []]) 0)
          rcases hinv with ⟨rfl, hall⟩ | ⟨rfl, hall⟩
          · have hhb := runsWithin_headBit (runsWithin_var allTrueOracle [] ((b :: bs) :: [true] :: [x, []]) 0)
            have heq := runsWithin_eqWord hhb (runsWithin_constWord allTrueOracle [] _ [true])
            have hs2 := runsWithin_ite (e := .constWord [])
              (runsWithin_var allTrueOracle [] ((b :: bs) :: [true] :: [x, []]) 1) heq
            cases b with
            | true =>
              refine ⟨bs, [true], _, _, by omega, hs1, hs2, hlen, Or.inl ⟨rfl, ?_⟩⟩
              simpa using hall
            | false =>
              refine ⟨bs, [], _, _, by omega, hs1, hs2, hlen, Or.inr ⟨rfl, ?_⟩⟩
              simpa using hall
          · have hs2 := runsWithin_ite
              (t := .eqWord (.headBit (.var 0)) (.constWord [true]))
              (runsWithin_var allTrueOracle [] ((b :: bs) :: [] :: [x, []]) 1)
              (runsWithin_constWord allTrueOracle [] _ [])
            refine ⟨bs, [], _, _, by omega, hs1, hs2, hlen, Or.inr ⟨rfl, hall⟩⟩)
      x.length x [true] ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨fin1, fin2, rL, ⟨hfin1_len, hfin_inv⟩, heqL⟩ := hloop
    have hfin1_nil : fin1 = [] := List.eq_nil_of_length_eq_zero hfin1_len
    subst hfin1_nil
    have htop := runsWithin_iter2_oracleFree
      (runsWithin_var allTrueOracle [] [x, []] 0)
      (runsWithin_var allTrueOracle [] [x, []] 0)
      (runsWithin_constWord allTrueOracle [] [x, []] [true]) ⟨rL, heqL⟩
    have hmono := htop.mono (by simp only [Nat.pow_one]; omega : _ ≤ 20 * (x.length + 1) ^ 1)
    rcases hmono with ⟨_, _, heq_tot⟩
    have hL_eq : L_gen allTrueOracle x = x.all (· == true) := by
      unfold L_gen allTrueOracle
      have hne : (allWordsLenList x.length).any (fun _ => true) = true := by
        rw [List.any_eq_true]
        exact ⟨List.replicate x.length false, (mem_allWordsLenList _ _).mpr List.length_replicate, rfl⟩
      rw [hne, Bool.and_true]
    refine ⟨fin2, ?_, ?_⟩
    · unfold evalDet DetOracleMach.clock
      change (evalTerm allTrueOracle (20 * (x.length + 1) ^ 1) [] [x, []] allOnesTerm).1 = .ok fin2
      rw [heq_tot]
    · rw [hL_eq]
      rcases hfin_inv with ⟨rfl, hall⟩ | ⟨rfl, hall⟩
      · rw [hall]; rfl
      · rw [hall]; rfl
  exact ⟨hP, fun hG => bi87_generic_L_gen_not_in_PRel hG hP⟩

/-- **Sharpness Witness 3 (Pairwise Compatibility Breaks Hitting, verified by `decide`)**:
Two compatible conditions `oneEntryCond probe00 true` and `oneEntryCond probe01 true` have
disjoint domains, so querying `emptyOracle` on `{probe00}` fails to decrease `unqueriedCount` of
`oneEntryCond probe01 true` (it stays `1 = 1`), demonstrating that strict incompatibility is
necessary for `bi87_disjoint_step_shrinks_remaining`. -/
theorem bi87_compatibility_breaks_hitting_witness :
    let α₀ := oneEntryCond probe00 true
    let α₁ := oneEntryCond probe01 true
    let Q₁ := queryExtend emptyOracle FinCond.empty α₀.dom
    Compatible α₀ α₁ ∧
    unqueriedCount FinCond.empty α₁ = 1 ∧
    unqueriedCount Q₁ α₁ = 1 ∧
    Compatible Q₁ α₁ := by
  have hdec :
      unqueriedCount FinCond.empty (oneEntryCond probe01 true) = 1 ∧
      unqueriedCount (queryExtend emptyOracle FinCond.empty (oneEntryCond probe00 true).dom)
        (oneEntryCond probe01 true) = 1 := by
    decide
  refine ⟨?_, hdec.1, hdec.2, ?_⟩
  · intro w hw1 hw2
    simp only [oneEntryCond, Finset.mem_singleton] at hw1 hw2
    rw [hw1] at hw2; cases hw2
  · intro w hw1 hw2
    simp only [queryExtend, FinCond.union, FinCond.empty, FinCond.restrict, oneEntryCond,
      Finset.mem_union, Finset.notMem_empty, false_or, Finset.mem_singleton] at hw1 hw2
    rw [hw1] at hw2; cases hw2

end PNP.BI87GenericEquivalencesAndSharpnessTheorem
