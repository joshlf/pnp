/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Lutz90SharpnessAndWitnessTheorem
import PNP.NearMaxCircuitAndLinearBounds
import PNP.NaturalProofsBarrier
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Lutz (1990) Category and Measure in Complexity Classes — Unified Atlas & Live Bridges

This atlas unites our four-module formalization of Jack H. Lutz (1990), *"Category and Measure in
Complexity Classes"* (*SIAM Journal on Computing* **19**(6):1100–1131, `doi:10.1137/0219076`) with
five live public `PNP` modules:

1. **`PNP.NearMaxCircuitAndLinearBounds`:** Connects Lutz (1990)'s `p_2`-meager/`p_2`-measure-zero
   polynomial circuit classes and `pspace`-meager/`pspace`-measure-zero `SIZE_B2 (2^n / (c * n))`
   classes with `K13`'s near-maximum Shannon `B_2` lower bounds (`b2_shannon_near_max_slice`),
   linear-barrier separation (`exp_gap_over_linear_barrier`), and explicit `P` gate-elimination
   languages (`mod3Eq`, `parity`, `explicitP3nFunc` ∈ `ClassP`).
2. **`PNP.NaturalProofsBarrier`:** Proves directly that the `B_2`-hardness truth-table property
   `b2HardTruthTableProp` derived from Lutz (1990)'s mixed-radix circuit counting satisfies
   Razborov–Rudich `LargeDensity` (density `≥ 1/2`, via `circuitCount_le_two_pow_sub_quarter`),
   directly contrasting generic measure-1 largeness with `isFirstHardProp`'s anti-largeness
   (`uniformHits = 1`) under `razborov_rudich_natural_proofs_barrier`.
3. **`PNP.FiniteAutomata`:** Compiles every Mathlib finite automaton (`DFA Bool Q` with `[Fintype Q]`)
   into a `NearMaxCircuitAndLinearBounds.BoolDFA` and hence into `SATCertificate.InP` (`ClassP`),
   proving unconditionally that the entire class `REGULAR` of regular languages — including every
   `FiniteAutomata.list_language_regular` and `FiniteAutomata.diagonal_language_regular` language —
   is `p`-meager and `p`-measure zero.
4. **`PNP.CKSAPTimeEqPSPACETheorem`:** Connects `APTIME = PSPACE` (`aptime_pspace_simulations`) and
   `TQBF ∈ DSPACE` (`qbf_in_dspace`) with Lutz (1990)'s non-meagerness of `PSPACE` and `ESPACE`
   (`¬ IsMeager .pspace { A | InPSPACESeq A }`, `¬ IsMeager .pspace { A | InESPACE A }`) and the
   non-zero `pspace`-measure of `ESPACE`.
5. **`PNP.GrandBarrierSynthesis`:** Unites Lutz (1990)'s resource-bounded Baire category theorem,
   Banach–Mazur equivalence, `E`/`EXP`/`PSPACE`/`ESPACE` non-meagerness, `P`/`SPARSE`/`SIZE_B2`
   smallness, and category-vs-measure orthogonality with the constructive separation core and
   `four_barrier_and_escape_route_synthesis` (isolating `[FFL.Entailment.Consistent Peano]` strictly
   to Bridge 5 and the unified atlas theorem).
-/

set_option autoImplicit false

namespace PNP.CategoryAndMeasureLutz90Atlas

open PNP.Lutz90ResourceCategoryAndBanachCore
open PNP.Lutz90CategoryVsMeasureAndCircuitCore
open PNP.Lutz90CircuitAndOrthogonalityCore
open PNP.Lutz90SharpnessAndWitnessTheorem

/-! ## Section 1: Shared Language–Sequence Encoding Helpers -/

/-- Encode any Boolean language `L : Word → Bool` as its characteristic Cantor sequence via the
length-lexicographic bijection `natToWord`. -/
def seqOfLang (L : Word → Bool) : CantorSeq :=
  fun m => L (natToWord m)

/-- Round-trip identity: decoding `seqOfLang L` via `langOfSeq` recovers `L` extensionally. -/
@[simp] theorem langOfSeq_seqOfLang (L : Word → Bool) : langOfSeq (seqOfLang L) = L := by
  funext x
  simp [langOfSeq, seqOfLang]

/-- A language `L` lies in `PNP.SATCertificate.InP` iff its Cantor encoding `seqOfLang L` lies in
`ClassP`. -/
theorem seqOfLang_mem_classP_iff (L : Word → Bool) :
    seqOfLang L ∈ ClassP ↔ PNP.SATCertificate.InP L := by
  simp [ClassP, langOfSeq_seqOfLang]

/-- Monotonicity of `SIZE_B2` under eventual pointwise dominance of circuit-size bounds. -/
theorem sizeB2_mono_eventually {s₁ s₂ : Nat → Nat}
    (hle : ∃ N₁ : Nat, ∀ n ≥ N₁, s₁ n ≤ s₂ n) :
    SIZE_B2 s₁ ⊆ SIZE_B2 s₂ := by
  rintro A ⟨N₀, hA⟩
  rcases hle with ⟨N₁, hN₁⟩
  refine ⟨max N₀ N₁, fun n hn => ?_⟩
  rcases hA n (le_trans (le_max_left _ _) hn) with ⟨C, hCle, hwf, hvc, hev⟩
  exact ⟨C, le_trans hCle (hN₁ n (le_trans (le_max_right _ _) hn)), hwf, hvc, hev⟩

/-! ## Section 2: Bridge 1 — `PNP.NearMaxCircuitAndLinearBounds` -/

/-- Explicit gate-elimination witness languages from `NearMaxCircuitAndLinearBounds` (`mod3Eq`,
`parity`, `explicitP3nFunc`) all encode into `ClassP`. -/
theorem k13_explicit_witnesses_in_classP :
    seqOfLang PNP.NearMaxCircuitAndLinearBounds.mod3Eq ∈ ClassP ∧
    seqOfLang PNP.NearMaxCircuitAndLinearBounds.parity ∈ ClassP ∧
    seqOfLang PNP.NearMaxCircuitAndLinearBounds.explicitP3nFunc ∈ ClassP := by
  refine ⟨(seqOfLang_mem_classP_iff _).mpr PNP.NearMaxCircuitAndLinearBounds.mod3Eq_inP,
    (seqOfLang_mem_classP_iff _).mpr PNP.NearMaxCircuitAndLinearBounds.parity_inP,
    (seqOfLang_mem_classP_iff _).mpr ?_⟩
  rw [PNP.NearMaxCircuitAndLinearBounds.explicitP3nFunc_eq_dfa]
  exact PNP.NearMaxCircuitAndLinearBounds.explicitP3nDFA.eval_inP

/-- Every fixed linear `B_2`-circuit class `SIZE_B2 (fun n => kStep * n + b₀)` is contained in both
`SIZE_B2 (fun n => n ^ 2)` (eventually) and `SIZE_B2 (fun n => 2 ^ n / (8 * n))`, hence is
simultaneously `p_2`-meager, `p_2`-measure zero, `pspace`-meager, and `pspace`-measure zero. -/
theorem linear_b2_size_small_in_category_and_measure (kStep b₀ : Nat) :
    IsMeager .p2 (SIZE_B2 (fun n => kStep * n + b₀)) ∧
    IsMeasureZero .p2 (SIZE_B2 (fun n => kStep * n + b₀)) ∧
    IsMeager .pspace (SIZE_B2 (fun n => kStep * n + b₀)) ∧
    IsMeasureZero .pspace (SIZE_B2 (fun n => kStep * n + b₀)) := by
  have hsub_quad : SIZE_B2 (fun n => kStep * n + b₀) ⊆ SIZE_B2 (fun n => n ^ 2) := by
    apply sizeB2_mono_eventually
    refine ⟨kStep + b₀ + 1, fun n hn => ?_⟩
    have h1 : kStep * n + b₀ ≤ (kStep + b₀) * n := by
      have : b₀ ≤ b₀ * n := Nat.le_mul_of_pos_right b₀ (by omega)
      nlinarith
    have h2 : (kStep + b₀) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    rw [Nat.pow_two]; omega
  have hsub_shannon : SIZE_B2 (fun n => kStep * n + b₀) ⊆
      SIZE_B2 (fun n => 2 ^ n / (8 * n)) := by
    apply sizeB2_mono_eventually
    rcases PNP.NearMaxCircuitAndLinearBounds.exp_gap_over_linear_barrier kStep b₀ with
      ⟨N₀, _, hN₀⟩
    exact ⟨N₀, fun n hn => le_of_lt (hN₀ n hn)⟩
  obtain ⟨hm2, hμ2⟩ := lutz90_poly_circuits_p2_meager_and_measure_zero 2
  obtain ⟨hms, hμs⟩ := lutz90_subexp_circuits_pspace_meager_and_measure_zero 8 (le_refl 8)
  exact ⟨isMeager_subset hsub_quad hm2, isMeasureZero_subset hsub_quad hμ2,
    isMeager_subset hsub_shannon hms, isMeasureZero_subset hsub_shannon hμs⟩

/-- **Bridge 1 (`lutz90_bridge_near_max_circuit_bounds`):**
Unites Lutz (1990)'s category and measure smallness of `ClassP`, linear/polynomial `SIZE_B2`, and
near-maximum `SIZE_B2 (2^n / (c * n))` with `NearMaxCircuitAndLinearBounds`'s pointwise Shannon
hardness witness (`b2_shannon_near_max_slice`), linear-barrier gap (`exp_gap_over_linear_barrier`),
and explicit `P` gate-elimination witnesses (`mod3Eq`, `parity`, `explicitP3nFunc`). -/
theorem lutz90_bridge_near_max_circuit_bounds :
    -- (1) Explicit `K13b` gate-elimination languages lie in the `p`-meager, `p`-measure-zero `ClassP`:
    (seqOfLang PNP.NearMaxCircuitAndLinearBounds.mod3Eq ∈ ClassP ∧
      seqOfLang PNP.NearMaxCircuitAndLinearBounds.parity ∈ ClassP ∧
      seqOfLang PNP.NearMaxCircuitAndLinearBounds.explicitP3nFunc ∈ ClassP ∧
      IsMeager .p ClassP ∧ IsMeasureZero .p ClassP) ∧
    -- (2) Every linear `B_2`-circuit class is `p_2`- and `pspace`-meager and measure zero:
    (∀ kStep b₀ : Nat,
      IsMeager .p2 (SIZE_B2 (fun n => kStep * n + b₀)) ∧
      IsMeasureZero .p2 (SIZE_B2 (fun n => kStep * n + b₀)) ∧
      IsMeager .pspace (SIZE_B2 (fun n => kStep * n + b₀)) ∧
      IsMeasureZero .pspace (SIZE_B2 (fun n => kStep * n + b₀))) ∧
    -- (3) Near-maximum Shannon abundance in `ESPACE` paired with `K13` pointwise slice witness:
    ((∀ c : Nat, 8 ≤ c →
        IsMeager .pspace (SIZE_B2 (fun n => 2 ^ n / (c * n))) ∧
        IsMeasureZero .pspace (SIZE_B2 (fun n => 2 ^ n / (c * n))) ∧
        ∃ A : CantorSeq, InESPACE A ∧ A ∉ SIZE_B2 (fun n => 2 ^ n / (c * n))) ∧
      (∀ {n G : Nat}, 2 ≤ n → G ≤ 2 ^ n / (8 * n) →
        ¬ PNP.NearMaxCircuitAndLinearBounds.HasB2Size
          (PNP.ConstructiveKarpLipton.evalTable n
            (PNP.NearMaxCircuitAndLinearBounds.firstHardB2Table n G)) n G)) :=
  ⟨⟨k13_explicit_witnesses_in_classP.1, k13_explicit_witnesses_in_classP.2.1,
      k13_explicit_witnesses_in_classP.2.2, lutz90_inP_p_meager_and_measure_zero.1,
      lutz90_inP_p_meager_and_measure_zero.2⟩,
    linear_b2_size_small_in_category_and_measure,
    ⟨lutz90_small_circuits_meager_and_measure_zero.2,
      fun hn hG => PNP.NearMaxCircuitAndLinearBounds.b2_shannon_near_max_slice hn hG⟩⟩

/-! ## Section 3: Bridge 2 — `PNP.NaturalProofsBarrier` (Lutz Measure-1 Largeness) -/

/-- Truth-table slice produced by mixed-radix `B_2` circuit code `idx` on `wordsOfLen n`. -/
def b2CodeTruthTable (n G idx : Nat) : Word :=
  (PNP.ConstructiveKarpLipton.wordsOfLen n).map (evalB2Code n G idx)

/-- Explicit finite list of all `B_2` truth tables realized by codes `idx < circuitCount n G`. -/
def coveredB2Tables (n G : Nat) : List Word :=
  (List.range (circuitCount n G)).map (b2CodeTruthTable n G)

/-- Lutz (1990) `B_2`-hardness truth-table property: accepts `n`-variable truth tables `T` that
avoid every `B_2` circuit code of size `≤ 2 ^ n / (8 * n)` (defaulting to `true` on `n < 6`). -/
def b2HardTruthTableProp : PNP.NaturalProofsBarrier.TruthTableProperty :=
  fun n T =>
    if n < 6 then true
    else !((coveredB2Tables n (2 ^ n / (8 * n))).contains T)

/-- Helper: for a duplicate-free list `l` and any list `cov`, the elements of `l` that belong to
`cov` have length at most `cov.length`. -/
private theorem filter_mem_length_le_of_nodup (l cov : List Word) (hnd : l.Nodup) :
    (l.filter (fun x => cov.contains x)).length ≤ cov.length := by
  have hsub : (l.filter (fun x => cov.contains x)).Sublist l := List.filter_sublist
  have hnd' : (l.filter (fun x => cov.contains x)).Nodup := hnd.sublist hsub
  have hmem : ∀ x ∈ l.filter (fun x => cov.contains x), x ∈ cov := by
    intro x hx
    exact List.contains_iff_mem.mp (List.mem_filter.mp hx).2
  have hcard : (l.filter (fun x => cov.contains x)).toFinset.card ≤ cov.toFinset.card :=
    Finset.card_le_card (fun x hx => List.mem_toFinset.mpr (hmem x (List.mem_toFinset.mp hx)))
  rw [List.toFinset_card_of_nodup hnd'] at hcard
  exact le_trans hcard (List.toFinset_card_le cov)

/-- Helper: splitting a list by a Boolean predicate preserves total length. -/
private theorem length_filter_add_not {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases hp : p a <;> simp [hp] <;> omega

/-- **Lutz Measure-1 `B_2`-Hardness Is Razborov–Rudich Large (`b2HardTruthTableProp_large`):**
At every input length `n`, `b2HardTruthTableProp` accepts at least half of all `2 ^ (2 ^ n)`
truth tables (`NaturalProofsBarrier.LargeDensity b2HardTruthTableProp (fun _ => 2)`). -/
theorem b2HardTruthTableProp_large :
    PNP.NaturalProofsBarrier.LargeDensity b2HardTruthTableProp (fun _ => 2) := by
  intro n
  dsimp only [PNP.NaturalProofsBarrier.LargeDensity, PNP.NaturalProofsBarrier.uniformHits]
  by_cases hn : n < 6
  · have hprop : b2HardTruthTableProp n = fun _ => true := by
      funext T; simp [b2HardTruthTableProp, hn]
    rw [hprop]
    have hfilt : (PNP.NaturalProofsBarrier.allTruthTables n).filter (fun _ => true) =
        PNP.NaturalProofsBarrier.allTruthTables n := by
      induction PNP.NaturalProofsBarrier.allTruthTables n with
      | nil => rfl
      | cons a as ih => simp [ih]
    rw [hfilt, PNP.NaturalProofsBarrier.allTruthTables_length]
    omega
  · have hprop : b2HardTruthTableProp n =
        fun T => !((coveredB2Tables n (2 ^ n / (8 * n))).contains T) := by
      funext T; simp [b2HardTruthTableProp, hn]
    rw [hprop]
    set G := 2 ^ n / (8 * n)
    set cov := coveredB2Tables n G
    have hsum := length_filter_add_not (fun T => !(cov.contains T))
      (PNP.NaturalProofsBarrier.allTruthTables n)
    simp only [Bool.not_not, PNP.NaturalProofsBarrier.allTruthTables_length] at hsum
    have hcov_le : ((PNP.NaturalProofsBarrier.allTruthTables n).filter
        (fun T => cov.contains T)).length ≤ circuitCount n G := by
      have h1 := filter_mem_length_le_of_nodup (PNP.NaturalProofsBarrier.allTruthTables n) cov
        (PNP.NaturalProofsBarrier.allTruthTables_nodup n)
      have hlen : cov.length = circuitCount n G := by
        simp [cov, coveredB2Tables]
      omega
    have hC_le : circuitCount n G ≤ 2 ^ (2 ^ n - 2 ^ (n - 2)) :=
      circuitCount_le_two_pow_sub_quarter (by omega) (le_refl G)
    have hhalf : 2 * circuitCount n G ≤ 2 ^ (2 ^ n) := by
      have hq_pos : 1 ≤ 2 ^ (n - 2) := Nat.one_le_two_pow
      have hq_le : 2 ^ (n - 2) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
      have hexp : (2 ^ n - 2 ^ (n - 2)) + 1 ≤ 2 ^ n := by omega
      calc 2 * circuitCount n G
          ≤ 2 * 2 ^ (2 ^ n - 2 ^ (n - 2)) := Nat.mul_le_mul_left 2 hC_le
        _ = 2 ^ ((2 ^ n - 2 ^ (n - 2)) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by decide) hexp
    omega

/-- **Usefulness of `b2HardTruthTableProp`:** For every `n ≥ 6` and `2 ^ n`-bit truth table `T`,
if `b2HardTruthTableProp n T = true` then `evalTable n T` admits NO `B_2` circuit of size
`≤ 2 ^ n / (8 * n)`. -/
theorem b2HardTruthTableProp_useful {n : Nat} {T : Word} (hn : 6 ≤ n) (hT : T.length = 2 ^ n)
    (hacc : b2HardTruthTableProp n T = true) :
    ¬ PNP.NearMaxCircuitAndLinearBounds.HasB2Size
      (PNP.ConstructiveKarpLipton.evalTable n T) n (2 ^ n / (8 * n)) := by
  intro hsz
  obtain ⟨idx, hidx, hev⟩ := exists_idx_of_hasB2Size (by omega : 1 ≤ n) hsz
  have htab : b2CodeTruthTable n (2 ^ n / (8 * n)) idx = T := by
    dsimp only [b2CodeTruthTable]
    calc (PNP.ConstructiveKarpLipton.wordsOfLen n).map (evalB2Code n (2 ^ n / (8 * n)) idx)
        = (PNP.ConstructiveKarpLipton.wordsOfLen n).map
            (PNP.ConstructiveKarpLipton.evalTable n T) :=
          List.map_congr_left fun x hx =>
            hev x ((PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mp hx)
      _ = T := PNP.ConstructiveKarpLipton.map_evalTable_eq_of_length hT
  have hmem : T ∈ coveredB2Tables n (2 ^ n / (8 * n)) := by
    rw [← htab]
    exact List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx, rfl⟩
  have hnotlt : ¬ (n < 6) := by omega
  simp [b2HardTruthTableProp, hnotlt] at hacc
  exact hacc hmem

/-- **Bridge 2 (`lutz90_bridge_natural_proofs_largeness`):**
Connects Lutz (1990)'s measure-1 `B_2`-circuit hardness abundance with Razborov–Rudich natural
proofs: `b2HardTruthTableProp` is simultaneously large (`LargeDensity` with `invDenom = 2`) and
useful against `B_2` size `2 ^ n / (8 * n)`, explaining why generic measure-1 properties trigger
the Razborov–Rudich barrier (`razborov_rudich_natural_proofs_barrier`) whereas `isFirstHardProp`
evades it via anti-largeness (`uniformHits = 1`). -/
theorem lutz90_bridge_natural_proofs_largeness :
    -- (1) Lutz `B_2`-hardness truth-table property satisfies Razborov–Rudich `LargeDensity` (≥ 1/2):
    PNP.NaturalProofsBarrier.LargeDensity b2HardTruthTableProp (fun _ => 2) ∧
    -- (2) `b2HardTruthTableProp` rejects every truth table of `B_2` size `≤ 2 ^ n / (8 * n)`:
    (∀ {n : Nat} {T : Word}, 6 ≤ n → T.length = 2 ^ n →
      b2HardTruthTableProp n T = true →
      ¬ PNP.NearMaxCircuitAndLinearBounds.HasB2Size
        (PNP.ConstructiveKarpLipton.evalTable n T) n (2 ^ n / (8 * n))) ∧
    -- (3) Razborov–Rudich barrier vs. `isFirstHardProp` anti-largeness:
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize
          (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits
            (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) :=
  ⟨b2HardTruthTableProp_large,
    fun hn hT hacc => b2HardTruthTableProp_useful hn hT hacc,
    ⟨fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
      fun S hS => let h := PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS
        ⟨h.1, h.2.1⟩⟩⟩

/-! ## Section 4: Bridge 3 — `PNP.FiniteAutomata` (`REGULAR ⊆ ClassP`, `p`-Small) -/

/-- The class `REGULAR` of Cantor sequences whose binary language `{ x | langOfSeq A x = true }`
is regular (`Language.IsRegular`). -/
def REGULAR : Set CantorSeq :=
  { A : CantorSeq | Language.IsRegular ({ x : Word | langOfSeq A x = true } : Language Bool) }

/-- Every finite-state Mathlib `DFA Bool Q` (`[Fintype Q]`) compiles into a linear-time
`NearMaxCircuitAndLinearBounds.BoolDFA`, placing its characteristic function in
`PNP.SATCertificate.InP`. -/
theorem dfa_accepts_inP {Q : Type} [Fintype Q] (M : DFA Bool Q)
    (L : Word → Bool) (hL : ∀ x : Word, L x = true ↔ x ∈ M.accepts) :
    PNP.SATCertificate.InP L := by
  classical
  have hpos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨M.start⟩
  let e0 : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let e : Q ≃ Fin (Fintype.card Q) := e0.trans (Equiv.swap (e0 M.start) ⟨0, hpos⟩)
  have he_start : (e M.start).val = 0 := by
    simp [e]
  let D : PNP.NearMaxCircuitAndLinearBounds.BoolDFA := {
    numStates := Fintype.card Q
    posStates := hpos
    trans := fun q b =>
      if hq : q < Fintype.card Q then (e (M.step (e.symm ⟨q, hq⟩) b)).val else 0
    accept := fun q =>
      if hq : q < Fintype.card Q then decide (e.symm ⟨q, hq⟩ ∈ M.accept) else false
    trans_lt := fun q hq b => by
      simp only [hq, ↓reduceDIte]
      exact (e _).isLt
  }
  have hrun : ∀ (xs : Word) (s : Q), D.run (e s).val xs = (e (M.evalFrom s xs)).val := by
    intro xs
    induction xs with
    | nil => intro s; rfl
    | cons b xs ih =>
      intro s
      change D.run (D.trans (e s).val b) xs = (e (M.evalFrom (M.step s b) xs)).val
      have htr : D.trans (e s).val b = (e (M.step s b)).val := by
        dsimp only [D]
        simp only [(e s).isLt, ↓reduceDIte]
        have hfin : (⟨(e s).val, (e s).isLt⟩ : Fin (Fintype.card Q)) = e s := by
          cases e s; rfl
        rw [hfin, Equiv.symm_apply_apply]
      rw [htr, ih]
  have heq : L = D.eval := by
    funext xs
    have hacc : D.eval xs = true ↔ xs ∈ M.accepts := by
      dsimp only [PNP.NearMaxCircuitAndLinearBounds.BoolDFA.eval]
      rw [← he_start, hrun xs M.start]
      dsimp only [D]
      simp only [(e (M.evalFrom M.start xs)).isLt, ↓reduceDIte]
      have hfin : (⟨(e (M.evalFrom M.start xs)).val,
          (e (M.evalFrom M.start xs)).isLt⟩ : Fin (Fintype.card Q)) =
          e (M.evalFrom M.start xs) := by
        cases e (M.evalFrom M.start xs); rfl
      rw [hfin, Equiv.symm_apply_apply, decide_eq_true_iff]
      rfl
    cases hLx : L xs <;> cases hDx : D.eval xs
    · rfl
    · exact absurd ((hL xs).mpr (hacc.mp hDx)) (by simp [hLx])
    · exact absurd (hacc.mpr ((hL xs).mp hLx)) (by simp [hDx])
    · rfl
  rw [heq]
  exact D.eval_inP

/-- Every regular language sequence lies in `ClassP` (`REGULAR ⊆ ClassP`). -/
theorem regular_subset_classP : REGULAR ⊆ ClassP := by
  rintro A ⟨Q, hfin, M, hM⟩
  have hiff : ∀ x : Word, langOfSeq A x = true ↔ x ∈ M.accepts := by
    intro x
    change x ∈ ({ w : Word | langOfSeq A w = true } : Language Bool) ↔ x ∈ M.accepts
    rw [hM]
    rfl
  exact dfa_accepts_inP M (langOfSeq A) hiff

/-- **Bridge 3 (`lutz90_bridge_finite_automata_regular_small`):**
Places `REGULAR` inside `ClassP`, proves unconditionally that `REGULAR` is both `p`-meager and
`p`-measure zero, and instantiates this directly on `PNP.FiniteAutomata`'s compiled finite-list
languages (`decideWord words`, `list_language_regular`) and finite diagonal languages
(`FiniteDiagonal.language run p`, `diagonal_language_regular`). -/
theorem lutz90_bridge_finite_automata_regular_small :
    -- (1) `REGULAR ⊆ ClassP`, hence `REGULAR` is both `p`-meager and `p`-measure zero:
    (REGULAR ⊆ ClassP ∧ IsMeager .p REGULAR ∧ IsMeasureZero .p REGULAR) ∧
    -- (2) Every finite word-list language compiled by `PNP.FiniteAutomata` lies in `REGULAR ∩ ClassP`:
    (∀ words : List Word,
      seqOfLang (PNP.FiniteAutomata.decideWord words) ∈ REGULAR ∧
      seqOfLang (PNP.FiniteAutomata.decideWord words) ∈ ClassP) ∧
    -- (3) Every finite diagonal language compiled by `PNP.FiniteAutomata` lies in `REGULAR ∩ ClassP`:
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      seqOfLang (PNP.FiniteDiagonal.language run p) ∈ REGULAR ∧
      seqOfLang (PNP.FiniteDiagonal.language run p) ∈ ClassP) := by
  refine ⟨⟨regular_subset_classP,
      isMeager_subset regular_subset_classP lutz90_inP_p_meager_and_measure_zero.1,
      isMeasureZero_subset regular_subset_classP lutz90_inP_p_meager_and_measure_zero.2⟩,
    fun words => ?_, fun run p => ?_⟩
  · have hreg : seqOfLang (PNP.FiniteAutomata.decideWord words) ∈ REGULAR := by
      change Language.IsRegular
        ({ x : Word | langOfSeq (seqOfLang (PNP.FiniteAutomata.decideWord words)) x = true } : Language Bool)
      have hset : ({ x : Word | langOfSeq (seqOfLang (PNP.FiniteAutomata.decideWord words)) x = true } :
          Language Bool) = ({ x : Word | x ∈ words } : Language Bool) := by
        ext x
        simp [langOfSeq_seqOfLang, PNP.FiniteAutomata.decideWord_iff]
      rw [hset]
      exact PNP.FiniteAutomata.list_language_regular words
    exact ⟨hreg, regular_subset_classP hreg⟩
  · have hreg : seqOfLang (PNP.FiniteDiagonal.language run p) ∈ REGULAR := by
      change Language.IsRegular
        ({ x : Word | langOfSeq (seqOfLang (PNP.FiniteDiagonal.language run p)) x = true } : Language Bool)
      have hset : ({ x : Word | langOfSeq (seqOfLang (PNP.FiniteDiagonal.language run p)) x = true } :
          Language Bool) = ({ x : Word | PNP.FiniteDiagonal.language run p x = true } : Language Bool) := by
        ext x
        simp [langOfSeq_seqOfLang]
      rw [hset]
      exact PNP.FiniteAutomata.diagonal_language_regular run p
    exact ⟨hreg, regular_subset_classP hreg⟩

/-! ## Section 5: Bridge 4 — `PNP.CKSAPTimeEqPSPACETheorem` (`APTIME = PSPACE`) -/

/-- **Bridge 4 (`lutz90_bridge_cks_aptime_eq_pspace`):**
Connects Chandra–Kozen–Stockmeyer's `APTIME = PSPACE` simulation (`aptime_pspace_simulations`) and
polynomial-space `TQBF` decision (`qbf_in_dspace`) with Lutz (1990)'s non-meagerness of `PSPACE`
and `ESPACE` (`¬ IsMeager .pspace { A | InPSPACESeq A }`, `¬ IsMeager .pspace { A | InESPACE A }`),
non-zero `pspace`-measure of `ESPACE`, and `pspace`-smallness of `SIZE_B2 (2^n / (c * n))`. -/
theorem lutz90_bridge_cks_aptime_eq_pspace :
    -- (1) CKS `APTIME = PSPACE` simulations (`aptime_pspace_simulations`):
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ),
          ∀ x : List Bool,
            PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
            ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (M.toATM x) M.init
                (x.length ^ k + k) [] t' q →
              q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
              ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
                d.size ≤ x.length ^ k + k + 1) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L →
        PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    -- (2) Lutz (1990) non-meagerness of `PSPACE` & `ESPACE` and non-zero `pspace`-measure of `ESPACE`:
    (¬ IsMeager .pspace { A : CantorSeq | InPSPACESeq A } ∧
      ¬ IsMeager .pspace { A : CantorSeq | InESPACE A } ∧
      ¬ IsMeasureZero .pspace { A : CantorSeq | InESPACE A }) ∧
    -- (3) `P`, `SPARSE`, and `SIZE_B2 (2^n / (c * n))` are `pspace`-meager and `pspace`-measure zero:
    (IsMeager .pspace ClassP ∧ IsMeasureZero .pspace ClassP ∧
      IsMeager .pspace SPARSE ∧ IsMeasureZero .pspace SPARSE ∧
      ∀ c : Nat, 8 ≤ c →
        IsMeager .pspace (SIZE_B2 (fun n => 2 ^ n / (c * n))) ∧
        IsMeasureZero .pspace (SIZE_B2 (fun n => 2 ^ n / (c * n)))) := by
  refine ⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations,
    ⟨lutz90_pspace_seq_not_pspace_meager, lutz90_espace_not_pspace_meager,
      lutz90_espace_not_pspace_measure_zero⟩,
    ⟨isMeager_p_to_pspace lutz90_inP_p_meager_and_measure_zero.1,
      isMeasureZero_p_to_pspace lutz90_inP_p_meager_and_measure_zero.2,
      isMeager_p_to_pspace lutz90_sparse_p_meager_and_measure_zero.1,
      isMeasureZero_p_to_pspace lutz90_sparse_p_meager_and_measure_zero.2,
      fun c hc => lutz90_subexp_circuits_pspace_meager_and_measure_zero c hc⟩⟩

/-! ## Section 6: Bridge 5 — `PNP.GrandBarrierSynthesis` (Peano-Isolated) -/

section GrandBarrierAndAtlas

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Bridge 5 (`lutz90_bridge_grand_barrier_synthesis`):**
Unites Lutz (1990)'s resource-bounded Baire category theorem, Banach–Mazur equivalence, `E`/`EXP`/
`PSPACE`/`ESPACE` non-meagerness, `P`/`SPARSE`/`SIZE_B2` smallness, and category-vs-measure
orthogonality with the constructive SAT/non-uniform circuit lower-bound core of
`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.
Note: `[Entailment.Consistent Peano]` is isolated strictly to this bridge and the unified atlas. -/
theorem lutz90_bridge_grand_barrier_synthesis [Entailment.Consistent Peano] :
    -- (1) Lutz (1990) core non-meagerness, Banach–Mazur game equivalence, and orthogonality:
    ((¬ IsMeager .p { A : CantorSeq | InE A } ∧
        ¬ IsMeager .p2 { A : CantorSeq | InEXP A } ∧
        ¬ IsMeager .pspace { A : CantorSeq | InPSPACESeq A } ∧
        ¬ IsMeasureZero .p { A : CantorSeq | InE A } ∧
        ¬ IsMeasureZero .p2 { A : CantorSeq | InEXP A } ∧
        ¬ IsMeasureZero .pspace { A : CantorSeq | InESPACE A }) ∧
      (∀ (Δ : ResourceBound) (X : Set CantorSeq),
        HasWinningBMStrategy Δ X ↔ IsMeager Δ X) ∧
      ((M_zero ∪ M_one = Set.univ ∧ M_zero ∩ M_one = ∅) ∧
        (IsMeasureZero .p M_zero ∧ IsComeager .p M_zero) ∧
        (IsMeager .p M_one ∧ IsMeasureOne .p M_one))) ∧
    -- (2) Constructive SAT equivalence & Shannon non-uniform separation from `GrandBarrierSynthesis`:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (3) Four-barrier & escape-route synthesis (relativization, natural proofs, quartic ceiling, Williams):
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (p : PNP.BinaryMachine.Program) (x : Word) (m T : Nat),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h4b := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have horth := lutz90_meager_with_measure_one_and_vice_versa
  exact ⟨⟨⟨lutz90_e_not_p_meager, lutz90_exp_not_p2_meager, lutz90_pspace_seq_not_pspace_meager,
        lutz90_e_not_p_measure_zero, lutz90_exp_not_p2_measure_zero,
        lutz90_espace_not_pspace_measure_zero⟩,
      lutz90_banach_mazur_iff_meager,
      ⟨horth.1, horth.2.1, horth.2.2.1⟩⟩,
    ⟨hcf.1, hcf.2.1⟩,
    ⟨⟨h4b.1.1.1, h4b.1.1.2.2.2.2.2.2⟩, h4b.2.1.1, h4b.2.2.1.1, h4b.2.2.2.1⟩⟩

/-! ## Section 7: Unified Lutz (1990) Category-and-Measure Atlas -/

/-- **Unified Atlas (`category_and_measure_lutz90_atlas`):**
Master synthesis of Jack H. Lutz (1990), *"Category and Measure in Complexity Classes"*
(*SIAM J. Comput.* **19**(6):1100–1131, `doi:10.1137/0219076`), combining:
1. **Resource-Bounded Baire Category & Banach–Mazur Equivalence** (`lutz90_baire_category_nonempty`,
   `E`/`EXP`/`PSPACE`/`ESPACE` non-meagerness, `HasWinningBMStrategy Δ X ↔ IsMeager Δ X`).
2. **Resource-Bounded Measure & Smallness of `P`, `SPARSE`, `REGULAR`, and `SIZE_B2`**
   (`lutz90_p_and_sparse_meager_and_measure_zero`, `lutz90_small_circuits_meager_and_measure_zero`).
3. **Category-vs-Measure Orthogonality inside `E`** (`M_zero` `p`-comeager & `p`-measure 0 vs.
   `M_one` `p`-meager & `p`-measure 1, both intersecting `E`).
4. **Sharpness Contrasts & Five Pure `by decide` Witnesses** (non-uniform collapse of countable
   classes `E`/`EXP`, necessity of strict extension `w ⊊ h w`, finite-modification invariance of
   both `Δ`-meagerness and `Δ`-measure zero, plus all 5 `decide`-verified witnesses).
5. **All Five Live Public `PNP` Bridges** (`NearMaxCircuitAndLinearBounds`, `NaturalProofsBarrier`,
   `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`, and Peano-isolated `GrandBarrierSynthesis`). -/
theorem category_and_measure_lutz90_atlas [Entailment.Consistent Peano] :
    -- (1) Resource-Bounded Baire Category, Non-Meagerness & Banach–Mazur Equivalence:
    ((∀ {Δ : ResourceBound} {X : Set CantorSeq},
        IsMeager Δ X →
        ∃ A : CantorSeq, A ∉ X ∧
          (Δ = .p → InE A) ∧
          (Δ = .p2 → InEXP A) ∧
          (Δ = .pspace → InESPACE A ∧ InPSPACESeq A)) ∧
      ¬ IsMeager .p { A : CantorSeq | InE A } ∧
      ¬ IsMeager .p2 { A : CantorSeq | InEXP A } ∧
      ¬ IsMeager .pspace { A : CantorSeq | InPSPACESeq A } ∧
      (∀ (Δ : ResourceBound) (X : Set CantorSeq), HasWinningBMStrategy Δ X ↔ IsMeager Δ X)) ∧
    -- (2) Pure-ℚ Measure, `P`/`SPARSE`/`SIZE_B2` Smallness & Category-vs-Measure Orthogonality:
    (((IsMeager .p ClassP ∧ IsMeasureZero .p ClassP) ∧
        (IsMeager .p SPARSE ∧ IsMeasureZero .p SPARSE) ∧
        (IsMeager .p (ClassP ∪ SPARSE) ∧ IsMeasureZero .p (ClassP ∪ SPARSE))) ∧
      (∀ k : Nat, IsMeager .p2 (SIZE_B2 (fun n => n ^ k)) ∧
        IsMeasureZero .p2 (SIZE_B2 (fun n => n ^ k)) ∧
        ∃ A : CantorSeq, InEXP A ∧ A ∉ SIZE_B2 (fun n => n ^ k)) ∧
      (∀ c : Nat, 8 ≤ c →
        IsMeager .pspace (SIZE_B2 (fun n => 2 ^ n / (c * n))) ∧
        IsMeasureZero .pspace (SIZE_B2 (fun n => 2 ^ n / (c * n))) ∧
        ∃ A : CantorSeq, InESPACE A ∧ A ∉ SIZE_B2 (fun n => 2 ^ n / (c * n))) ∧
      ((M_zero ∪ M_one = Set.univ ∧ M_zero ∩ M_one = ∅) ∧
        (IsMeasureZero .p M_zero ∧ IsComeager .p M_zero) ∧
        (IsMeager .p M_one ∧ IsMeasureOne .p M_one) ∧
        (∃ A ∈ M_zero, InE A) ∧ (∃ B ∈ M_one, InE B))) ∧
    -- (3) Sharpness Contrasts (Non-Uniform Collapse, Strict-Extension Necessity, Finite-Mod Invariance):
    (((IsClassicallyMeager { A : CantorSeq | InE A } ∧
          IsClassicallyMeasureZero { A : CantorSeq | InE A }) ∧
        (IsClassicallyMeager { A : CantorSeq | InEXP A } ∧
          IsClassicallyMeasureZero { A : CantorSeq | InEXP A })) ∧
      ((∀ k : Nat, diagPrefix (fun _ w => w) k = []) ∧
        (∃ h : Prefix → Prefix, InConstructorClass .p h ∧ Avoids h (Cylinder [false])) ∧
        ¬ IsNowhereDense .p (Cylinder [false])) ∧
      (∀ (Δ : ResourceBound) (S : List Nat) (X : Set CantorSeq),
        (IsMeager Δ X → IsMeager Δ (xorFinsetSet S X)) ∧
        (IsMeasureZero Δ X → IsMeasureZero Δ (xorFinsetSet S X)))) ∧
    -- (4) Live Bridges 1–4 (`NearMax`, `NaturalProofs`, `FiniteAutomata`, `CKS`):
    (PNP.NaturalProofsBarrier.LargeDensity b2HardTruthTableProp (fun _ => 2) ∧
      (REGULAR ⊆ ClassP ∧ IsMeager .p REGULAR ∧ IsMeasureZero .p REGULAR) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L →
        PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L)) ∧
    -- (5) Live Bridge 5 (`GrandBarrierSynthesis`, Peano-isolated):
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) := by
  have hb5 := lutz90_bridge_grand_barrier_synthesis
  have hsh := lutz90_e_and_exp_classically_meager_and_measure_zero
  exact ⟨⟨fun h => lutz90_baire_category_nonempty h,
      lutz90_e_not_p_meager, lutz90_exp_not_p2_meager, lutz90_pspace_seq_not_pspace_meager,
      lutz90_banach_mazur_iff_meager⟩,
    ⟨lutz90_p_and_sparse_meager_and_measure_zero,
      lutz90_small_circuits_meager_and_measure_zero.1,
      lutz90_small_circuits_meager_and_measure_zero.2,
      lutz90_meager_with_measure_one_and_vice_versa⟩,
    ⟨⟨hsh.1, hsh.2.1⟩,
      lutz90_strict_extension_essential,
      fun Δ S X => ⟨lutz90_finite_mod_invariance_meager Δ S,
        lutz90_finite_mod_invariance_measure_zero Δ S⟩⟩,
    ⟨b2HardTruthTableProp_large,
      lutz90_bridge_finite_automata_regular_small.1,
      lutz90_bridge_cks_aptime_eq_pspace.1.2.1⟩,
    ⟨hb5.2.1.2, hb5.2.2.1.2⟩⟩

end GrandBarrierAndAtlas

end PNP.CategoryAndMeasureLutz90Atlas
