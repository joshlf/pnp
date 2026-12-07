/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BM88SharpnessAndWitnessTheorem
import PNP.MerlinArthurProofSystemsAndCollapse
import PNP.ConstructiveKarpLipton
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Babai–Moran (1988) Arthur–Merlin Hierarchy Unified Atlas and Five Public `PNP` Bridges

This module unites the complete formalization of László Babai and Shlomo Moran,
*"Arthur-Merlin games: A randomized proof system, and a hierarchy of complexity classes"*,
*Journal of Computer and System Sciences* **36**(2):254–276, 1988
(`doi:10.1016/0022-0000(88)90028-1`), across our three core modules
(`BM88ArthurMerlinGamesCore`, `BM88SpeedupAndCollapseCore`, `BM88SharpnessAndWitnessTheorem`)
with five live public `PNP` repository bridges:

1. **Bridge 1 (`PNP.MerlinArthurProofSystemsAndCollapse`):**
   Proves the exact bidirectional equivalence `bm88_inAM_iff_inBM_AM : InAM L ↔ InBM_AM L` between
   our `AMGame .arthur 2` model and `MerlinArthurProofSystems.InBM_AM`, extending the
   Boppana–Håstad–Zachos collapse to ALL constant-round Arthur–Merlin classes:
   `∀ k ≥ 2, (coNP ⊆ AM[k]) → PH = Σ₂ᵖ = Π₂ᵖ ∧ coNP ⊆ NP/poly`!
2. **Bridge 2 (`PNP.ConstructiveKarpLipton`):**
   Places every constant-round class `AM[k]` (`k ≥ 2`) inside `InNPPoly` (`AM[k] = AM ⊆ NP/poly`),
   uniting `BPP ⊆ MA ⊆ AM ⊆ Π₂ᵖ` and `AM[k] ⊆ NP/poly` with `ConstructiveKarpLipton`'s
   choice-free `diagonalHardLang ∉ P/poly` and witness-circuit Karp–Lipton collapse
   `inPPoly_satWord_imp_pi2_iff_sigma2`.
3. **Bridge 3 (`PNP.FiniteAutomata`):**
   Compiles every finite-list regular language `FiniteAutomata.decideWord words` into an explicit
   `0`-coin `AM[0]` game (`InAMk 0`), placing it inside `AM[0] ⊆ BPP ⊆ MA ⊆ AM = AM₁ = AM[k] ⊆ Π₂ᵖ`
   for every `k ≥ 2`.
4. **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):**
   Connects the Babai–Moran hierarchy `AM[O(1)] = AM = AM₁ ⊆ Π₂ᵖ` with Chandra–Kozen–Stockmeyer's
   `APTIME = PSPACE` quantifier-block alternation simulation (`sigma_in_dspace` at `k = 2, ex = false`,
   deciding every `Π₂` predicate over `m`-bit blocks in stack depth `2 * (m + 1)`).
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`):**
   Unites Babai–Moran (1988)'s `MA ⊆ AM`, `AM[k] = AM[2]` constant-round collapse, `AM = AM₁`, and
   `AM ⊆ Π₂ᵖ` with the choice-free constructive separations (projecting strictly `.1` and `.2.1` of
   `unconditional_constructive_separations_choice_free`) and `four_barrier_and_escape_route_synthesis`,
   isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to Bridge 5 and
   the unified Atlas theorem.
-/

set_option autoImplicit false

namespace PNP.ArthurMerlinHierarchyBabaiMoran88Atlas

open PNP.BM88
open PNP.HeytingRefutationLattice
  (pairWord fstWord sndWord fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge
  (CorePolyTimeFn core_id core_const core_fst core_snd core_fst_of core_snd_of core_comp core_pair
    core_eq)
open PNP.ConstructiveKarpLipton
  (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff)
open PNP.BogdanovTrevisanAMDerandCore
  (InCoNP InNPPoly InCoNPPoly inCoreAMPoly_implies_inNPPoly core_polyUnary)
open PNP.SecondOrderBoundedArith
  (InBM_P encodeVarWord decodeVarWord encodeVarWord_length decodeVarWord_encodeVarWord
    core_decodeVarWord)
open PNP.SecondOrderPHHierarchy
  (InBM_SigmaP InBM_PiP InBM_PH inBM_P_iff_corePolyTimeFn core_lenEq core_andBool core_orBool)
open PNP.PolyTimeTransducerBridge
  (inBM_P_iff_satInP inBM_P_iff_corePolyTimeFn_singleton)
open PNP.MerlinArthurProofSystems
  (AMProofSystem PolyBoundedAMProofs InBM_AM inBM_AM_to_inCoreAMPoly
    coNP_in_AM_implies_ph_collapse_sigma2)

/-! ## Section 1: Bridge 1 — `InAM ↔ InBM_AM` & Constant-Round BHZ PH Collapse -/

private theorem filter_len_eq_sum_rat {α : Type} (xs : List α) (P : α → Bool) :
    (xs.map fun a => if P a = true then (1 : ℚ) else 0).sum = ((xs.filter P).length : ℚ) := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      cases h : P a <;> simp [h, ih, add_comm]

open Classical in
/-- **Exact Bidirectional Equivalence (`bm88_inAM_iff_inBM_AM`, `InAM ↔ InBM_AM`):**
Our clocked `BinaryMachine` `2`-round game class `InAM := InAMk 2` is literally equivalent to
`PNP.MerlinArthurProofSystems.InBM_AM`. -/
theorem bm88_inAM_iff_inBM_AM (L : Word → Bool) : InAM L ↔ InBM_AM L := by
  constructor
  · rintro ⟨G, hG⟩
    let xFn : Word → Word := fun z => fstWord (fstWord z)
    have hxFn : CorePolyTimeFn xFn := core_fst_of core_fst
    let wFn : Word → Word := fun z =>
      List.replicate (G.msgC * ((xFn z).length + 1) ^ G.msgD) true
    have hwFn : CorePolyTimeFn wFn := core_polyUnary G.msgC G.msgD hxFn
    let R : Word → Bool := fun z =>
      decide ((sndWord z).length = (wFn z).length) && G.acceptsRaw z
    have hR : CorePolyTimeFn (fun z => [R z]) :=
      (core_andBool (core_lenEq core_snd hwFn) G.core_acceptsRaw).of_eq fun _ => rfl
    obtain ⟨prog, c, k, hprog⟩ :=
      (inBM_P_iff_satInP R).mp ((inBM_P_iff_corePolyTimeFn_singleton R).mpr hR)
    have hR_pair : ∀ x r π : Word,
        R (pairWord (pairWord x r) π) = true ↔
        (π.length = G.msgLen x.length ∧ G.acceptsRaw (pairWord (pairWord x r) π) = true) :=
      fun x r π => by
        simp only [R, xFn, wFn, fstWord_pairWord, sndWord_pairWord, List.length_replicate,
          Bool.and_eq_true, decide_eq_true_eq, AMGame.msgLen]
    have hG_cnt : ∀ x : Word,
        G.gameVal x =
        (((wordsOfLen (G.coinLen x.length)).filter fun r =>
          decide (∃ π : Word, π.length = G.msgLen x.length ∧
            G.acceptsRaw (pairWord (pairWord x r) π) = true)).length : ℚ) /
          (2 : ℚ) ^ G.coinLen x.length := fun x => by
      dsimp only [AMGame.gameVal]
      rw [evalGameVal_arthur_two]
      congr 1
      have hmap :
          ((wordsOfLen (G.coinLen x.length)).map fun r =>
            if ∃ y ∈ wordsOfLen (G.msgLen x.length),
                G.acceptsRaw (pairWord (pairWord x r) y) = true
            then (1 : ℚ) else 0) =
          ((wordsOfLen (G.coinLen x.length)).map fun r =>
            if decide (∃ π : Word, π.length = G.msgLen x.length ∧
                G.acceptsRaw (pairWord (pairWord x r) π) = true) = true
            then (1 : ℚ) else 0) := by
        refine List.map_congr_left fun r _ => ?_
        have hiff :
            (∃ y ∈ wordsOfLen (G.msgLen x.length),
              G.acceptsRaw (pairWord (pairWord x r) y) = true) ↔
            (∃ π : Word, π.length = G.msgLen x.length ∧
              G.acceptsRaw (pairWord (pairWord x r) π) = true) :=
          exists_congr fun y => and_congr_left fun _ => mem_wordsOfLen_iff _ y
        simp only [decide_eq_true_eq, hiff]
      rw [hmap, filter_len_eq_sum_rat]
    have hfilt_eq : ∀ x : Word,
        ((wordsOfLen (G.coinLen x.length)).filter fun r =>
          decide (∃ π : Word,
            PNP.BinaryMachine.evaluate prog (pairWord (pairWord x r) π)
              (c * ((pairWord (pairWord x r) π).length + 1) ^ k) = some true)).length =
        ((wordsOfLen (G.coinLen x.length)).filter fun r =>
          decide (∃ π : Word, π.length = G.msgLen x.length ∧
            G.acceptsRaw (pairWord (pairWord x r) π) = true)).length := fun x =>
      congrArg List.length (List.filter_congr fun r _ => Bool.eq_iff_iff.mpr (by
        simp only [decide_eq_true_eq, hprog, Option.some.injEq, hR_pair]))
    let A : AMProofSystem L :=
      { prog := prog
        c := c
        k := k
        cr := G.coinC
        kr := G.coinD
        total := fun z => ⟨R z, hprog z⟩
        complete := fun x hx => by
          have hc := (hG x).1 hx
          rw [hG_cnt x] at hc
          have hden : (0 : ℚ) < (2 : ℚ) ^ G.coinLen x.length := by positivity
          rw [le_div_iff₀ hden] at hc
          have hq : (2 : ℚ) * (2 : ℚ) ^ G.coinLen x.length ≤
              3 * (((wordsOfLen (G.coinLen x.length)).filter fun r =>
                decide (∃ π : Word, π.length = G.msgLen x.length ∧
                  G.acceptsRaw (pairWord (pairWord x r) π) = true)).length : ℚ) := by
            linarith
          have hnat : 2 * 2 ^ G.coinLen x.length ≤
              3 * ((wordsOfLen (G.coinLen x.length)).filter fun r =>
                decide (∃ π : Word, π.length = G.msgLen x.length ∧
                  G.acceptsRaw (pairWord (pairWord x r) π) = true)).length := by
            exact_mod_cast hq
          dsimp only
          change 2 * 2 ^ G.coinLen x.length ≤
            3 * ((wordsOfLen (G.coinLen x.length)).filter fun r =>
              decide (∃ π : Word,
                PNP.BinaryMachine.evaluate prog (pairWord (pairWord x r) π)
                  (c * ((pairWord (pairWord x r) π).length + 1) ^ k) = some true)).length
          rw [hfilt_eq x]
          exact hnat
        sound := fun x hx => by
          have hs := (hG x).2 hx
          rw [hG_cnt x] at hs
          have hden : (0 : ℚ) < (2 : ℚ) ^ G.coinLen x.length := by positivity
          rw [div_le_iff₀ hden] at hs
          have hq : 3 * (((wordsOfLen (G.coinLen x.length)).filter fun r =>
              decide (∃ π : Word, π.length = G.msgLen x.length ∧
                G.acceptsRaw (pairWord (pairWord x r) π) = true)).length : ℚ) ≤
              (2 : ℚ) ^ G.coinLen x.length := by
            linarith
          have hnat : 3 * ((wordsOfLen (G.coinLen x.length)).filter fun r =>
              decide (∃ π : Word, π.length = G.msgLen x.length ∧
                G.acceptsRaw (pairWord (pairWord x r) π) = true)).length ≤
              2 ^ G.coinLen x.length := by
            exact_mod_cast hq
          dsimp only
          change 3 * ((wordsOfLen (G.coinLen x.length)).filter fun r =>
              decide (∃ π : Word,
                PNP.BinaryMachine.evaluate prog (pairWord (pairWord x r) π)
                  (c * ((pairWord (pairWord x r) π).length + 1) ^ k) = some true)).length ≤
            2 ^ G.coinLen x.length
          rw [hfilt_eq x]
          exact hnat }
    refine ⟨A, G.msgC, G.msgD, fun x hx => ?_⟩
    have hc := A.complete x hx
    have hfilt_le :
        ((wordsOfLen (A.rLen x)).filter fun r =>
          decide (∃ π : Word,
            PNP.BinaryMachine.evaluate prog (pairWord (pairWord x r) π)
              (c * ((pairWord (pairWord x r) π).length + 1) ^ k) = some true)).length =
        ((wordsOfLen (A.rLen x)).filter fun r =>
          decide (∃ π : Word, π.length ≤ G.msgC * (x.length + 1) ^ G.msgD ∧
            A.accepts x r π = true)).length :=
      congrArg List.length (List.filter_congr fun r _ => Bool.eq_iff_iff.mpr (by
        simp only [decide_eq_true_eq, AMProofSystem.accepts, A, beq_iff_eq, hprog, Option.some.injEq]
        constructor
        · rintro ⟨π, hπ⟩
          rw [hR_pair] at hπ
          exact ⟨π, le_of_eq hπ.1, (hR_pair x r π).mpr hπ⟩
        · rintro ⟨π, _, hπ⟩
          exact ⟨π, hπ⟩))
    have hA_rLen : A.rLen x = G.coinC * (x.length + 1) ^ G.coinD := rfl
    rw [← hfilt_le]
    simpa only [hA_rLen] using hc
  · rintro ⟨A, cw, kw, hpb⟩
    let R : Word → Bool := fun z =>
      A.acceptsRaw (pairWord (fstWord z) (decodeVarWord (sndWord z)))
    have hR : CorePolyTimeFn (fun z => [R z]) :=
      core_comp A.core_acceptsRaw (core_pair core_fst (core_comp core_decodeVarWord core_snd))
    obtain ⟨G, hcc, hcd, hmc, hmd, hAcc⟩ :=
      AMGame.ofCorePolyTime .arthur 2 R hR A.cr A.kr (cw + 1) kw
    refine ⟨G, fun x => ?_⟩
    have hcl : G.coinLen x.length = A.rLen x := by
      simp [AMGame.coinLen, AMProofSystem.rLen, hcc, hcd]
    have hml : G.msgLen x.length = (cw + 1) * (x.length + 1) ^ kw := by
      simp [AMGame.msgLen, hmc, hmd]
    have hval_cnt : G.gameVal x =
        (((wordsOfLen (A.rLen x)).filter fun r =>
          decide (∃ y ∈ wordsOfLen (G.msgLen x.length),
            A.accepts x r (decodeVarWord y) = true)).length : ℚ) / (2 : ℚ) ^ A.rLen x := by
      dsimp only [AMGame.gameVal]
      rw [hcl, evalGameVal_congr _ _ _ _ _ hAcc, evalGameVal_arthur_two]
      congr 1
      have hmap :
          ((wordsOfLen (A.rLen x)).map fun r =>
            if ∃ y ∈ wordsOfLen (G.msgLen x.length), R (pairWord (pairWord x r) y) = true
            then (1 : ℚ) else 0) =
          ((wordsOfLen (A.rLen x)).map fun r =>
            if decide (∃ y ∈ wordsOfLen (G.msgLen x.length),
                A.accepts x r (decodeVarWord y) = true) = true
            then (1 : ℚ) else 0) := by
        refine List.map_congr_left fun r _ => ?_
        simp only [R, fstWord_pairWord, sndWord_pairWord, AMProofSystem.accepts_eq_raw]
        by_cases h : ∃ y ∈ wordsOfLen (G.msgLen x.length),
            A.acceptsRaw (pairWord (pairWord x r) (decodeVarWord y)) = true <;>
          simp [h]
      rw [hmap, filter_len_eq_sum_rat]
    have hfilt_mono : ∀ {xs : List Word} {p q : Word → Bool},
        (∀ a ∈ xs, p a = true → q a = true) → (xs.filter p).length ≤ (xs.filter q).length := by
      intro xs p q himp
      induction xs with
      | nil => simp
      | cons a as ih =>
          have ih' := ih fun b hb => himp b (List.mem_cons_of_mem _ hb)
          cases hp : p a <;> cases hq : q a <;> simp [hp, hq] <;>
            first | omega | exact absurd (himp a List.mem_cons_self hp) (by rw [hq]; decide)
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rw [hval_cnt]
      have hbase := hpb x hx
      have hB_lt : cw * (x.length + 1) ^ kw < G.msgLen x.length := by
        have hpow : 1 ≤ (x.length + 1) ^ kw := Nat.one_le_pow _ _ (Nat.succ_pos _)
        rw [hml]; nlinarith
      have hle_cnt :
          ((wordsOfLen (A.rLen x)).filter fun r =>
            decide (∃ π : Word, π.length ≤ cw * (x.length + 1) ^ kw ∧ A.accepts x r π = true)).length ≤
          ((wordsOfLen (A.rLen x)).filter fun r =>
            decide (∃ y ∈ wordsOfLen (G.msgLen x.length),
              A.accepts x r (decodeVarWord y) = true)).length := by
        refine hfilt_mono fun r _ hr => ?_
        rw [decide_eq_true_eq] at hr ⊢
        rcases hr with ⟨π, hπlen, hπacc⟩
        have hlt : π.length < G.msgLen x.length := lt_of_le_of_lt hπlen hB_lt
        refine ⟨encodeVarWord π (G.msgLen x.length),
          (mem_wordsOfLen_iff _ _).mpr (encodeVarWord_length π hlt), ?_⟩
        rw [decodeVarWord_encodeVarWord π hlt]
        exact hπacc
      have hnat : 2 * 2 ^ A.rLen x ≤
          3 * ((wordsOfLen (A.rLen x)).filter fun r =>
            decide (∃ y ∈ wordsOfLen (G.msgLen x.length),
              A.accepts x r (decodeVarWord y) = true)).length :=
        le_trans hbase (Nat.mul_le_mul_left 3 hle_cnt)
      have hq : (2 : ℚ) * (2 : ℚ) ^ A.rLen x ≤
          3 * (((wordsOfLen (A.rLen x)).filter fun r =>
            decide (∃ y ∈ wordsOfLen (G.msgLen x.length),
              A.accepts x r (decodeVarWord y) = true)).length : ℚ) := by
        exact_mod_cast hnat
      rw [le_div_iff₀ (by positivity)]
      linarith
    · rw [hval_cnt]
      have hsnd := A.sound x hx
      have hle_cnt :
          ((wordsOfLen (A.rLen x)).filter fun r =>
            decide (∃ y ∈ wordsOfLen (G.msgLen x.length),
              A.accepts x r (decodeVarWord y) = true)).length ≤
          ((wordsOfLen (A.rLen x)).filter fun r =>
            decide (∃ π : Word,
              PNP.BinaryMachine.evaluate A.prog (pairWord (pairWord x r) π)
                (A.c * ((pairWord (pairWord x r) π).length + 1) ^ A.k) = some true)).length := by
        refine hfilt_mono fun r _ hr => ?_
        rw [decide_eq_true_eq] at hr ⊢
        rcases hr with ⟨y, _, hyacc⟩
        refine ⟨decodeVarWord y, ?_⟩
        simpa [AMProofSystem.accepts, beq_iff_eq] using hyacc
      have hnat : 3 * ((wordsOfLen (A.rLen x)).filter fun r =>
            decide (∃ y ∈ wordsOfLen (G.msgLen x.length),
              A.accepts x r (decodeVarWord y) = true)).length ≤ 2 ^ A.rLen x :=
        le_trans (Nat.mul_le_mul_left 3 hle_cnt) hsnd
      have hq : 3 * (((wordsOfLen (A.rLen x)).filter fun r =>
            decide (∃ y ∈ wordsOfLen (G.msgLen x.length),
              A.accepts x r (decodeVarWord y) = true)).length : ℚ) ≤ (2 : ℚ) ^ A.rLen x := by
        exact_mod_cast hnat
      rw [div_le_iff₀ (by positivity)]
      linarith

/-- **Bridge 1 (`bm88_bridge_merlin_arthur_collapse`):**
Connects Babai–Moran (1988)'s constant-round collapse (`∀ k ≥ 2, AM[k] = AM = AM₁ ⊆ Π₂ᵖ`) with
`MerlinArthurProofSystems.InBM_AM` and the Boppana–Håstad–Zachos Polynomial Hierarchy collapse:
if `coNP ⊆ AM[k]` for ANY constant `k ≥ 2`, then `PH = Σ₂ᵖ = Π₂ᵖ` and `coNP ⊆ NP/poly`. -/
theorem bm88_bridge_merlin_arthur_collapse :
    (∀ L : Word → Bool, InAM L ↔ InBM_AM L) ∧
    (∀ (k : Nat), 2 ≤ k → ∀ L : Word → Bool, (InAMk k L ↔ InBM_AM L) ∧ (InAMk k L → InBM_PiP 2 L)) ∧
    (∀ (k : Nat), 2 ≤ k → (∀ K : Word → Bool, InCoNP K → InAMk k K) →
      (∀ L : Word → Bool, InBM_PH L → InBM_SigmaP 2 L) ∧
      (∀ (m : Nat) (L : Word → Bool), InBM_PiP m L → InBM_SigmaP 2 L) ∧
      (∀ L : Word → Bool, InBM_SigmaP 2 L ↔ InBM_PiP 2 L) ∧
      ((∀ L : Word → Bool, InCoNP L → InNPPoly L) ∧ InCoNPPoly PNP.SATCertificate.satWord)) := by
  refine ⟨bm88_inAM_iff_inBM_AM, fun k hk L => ?_, fun k hk hCoAMk => ?_⟩
  · have hcol := (bm88_const_round_collapse_to_am k hk L).1
    exact ⟨hcol.trans (bm88_inAM_iff_inBM_AM L), fun h => bm88_am_subset_pi2 (hcol.mp h)⟩
  · have hCoAM : ∀ K : Word → Bool, InCoNP K → InBM_AM K := fun K hK =>
      (bm88_inAM_iff_inBM_AM K).mp ((bm88_const_round_collapse_to_am k hk K).1.mp (hCoAMk K hK))
    exact coNP_in_AM_implies_ph_collapse_sigma2 hCoAM

/-! ## Section 2: Bridge 2 — Non-Uniform Advice `AM[k] ⊆ NP/poly` & Constructive Karp–Lipton -/

/-- Every constant-round Arthur–Merlin language (`k ≥ 2`) admits non-uniform `NP/poly` proofs
(`AM[k] = AM ⊆ NP/poly`). -/
theorem bm88_amk_subset_npPoly (k : Nat) (hk : 2 ≤ k) {L : Word → Bool} (h : InAMk k L) :
    InNPPoly L :=
  inCoreAMPoly_implies_inNPPoly
    (inBM_AM_to_inCoreAMPoly
      ((bm88_inAM_iff_inBM_AM L).mp ((bm88_const_round_collapse_to_am k hk L).1.mp h)))

/-- **Bridge 2 (`bm88_bridge_constructive_karp_lipton`):**
Unites Babai–Moran's `BPP ⊆ MA ⊆ AM[k] = AM ⊆ Π₂ᵖ` and `AM[k] ⊆ NP/poly` with
`ConstructiveKarpLipton`'s choice-free Shannon separation (`¬InPPoly diagonalHardLang`) and
constructive witness-circuit Karp–Lipton collapse (`inPPoly_satWord_imp_pi2_iff_sigma2`). -/
theorem bm88_bridge_constructive_karp_lipton :
    (∀ (k : Nat), 2 ≤ k → ∀ L : Word → Bool, InAMk k L → InBM_PiP 2 L ∧ InNPPoly L) ∧
    (∀ L : Word → Bool, InBPP L → InNPPoly L) ∧
    (∀ L : Word → Bool, InMA L → InNPPoly L) ∧
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : Word) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) :=
  ⟨fun k hk L h =>
      ⟨bm88_am_subset_pi2 ((bm88_const_round_collapse_to_am k hk L).1.mp h),
       bm88_amk_subset_npPoly k hk h⟩,
   fun _ hBPP => bm88_amk_subset_npPoly 2 (le_refl 2) (bm88_ma_subset_am (bm88_bpp_subset_ma hBPP)),
   fun _ hMA => bm88_amk_subset_npPoly 2 (le_refl 2) (bm88_ma_subset_am hMA),
   PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
   PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2⟩

/-! ## Section 3: Bridge 3 — Regular Finite-List Languages Inside `AM[0] ⊆ BPP ⊆ MA ⊆ AM` -/

private theorem core_decideWord : ∀ words : List Word,
    CorePolyTimeFn (fun x : Word => [PNP.FiniteAutomata.decideWord words x])
  | [] =>
      (core_const [false]).of_eq fun x => by
        have hf : PNP.FiniteAutomata.decideWord [] x = false :=
          Bool.eq_false_iff.mpr fun ht => by
            have hmem := (PNP.FiniteAutomata.decideWord_iff [] x).mp ht
            cases hmem
        simp [hf]
  | w :: ws =>
      let h1 : CorePolyTimeFn (fun x : Word => [decide (x = w)]) :=
        (core_eq core_id (core_const w)).of_eq fun x => by
          by_cases h : x = w <;> simp [h]
      (core_orBool h1 (core_decideWord ws)).of_eq fun x => by
        congr 1
        apply Bool.eq_iff_iff.mpr
        rw [PNP.FiniteAutomata.decideWord_iff, List.mem_cons, Bool.or_eq_true, decide_eq_true_eq,
          PNP.FiniteAutomata.decideWord_iff]

/-- **Bridge 3 (`bm88_bridge_finite_automata`):**
Every finite-list regular language `FiniteAutomata.decideWord words` (`Language.IsRegular`) embeds
into `AM[0]` with `0` coins and `0` Merlin bits, and therefore lies inside
`AM[0] ⊆ BPP ⊆ MA ⊆ AM = AM₁ = AM[k] ⊆ Π₂ᵖ` for every `k ≥ 2`. -/
theorem bm88_bridge_finite_automata (words : List Word) :
    Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
    (∃ G : AMGame .arthur 0, G.coinC = 0 ∧ G.msgC = 0 ∧ G.Decides (PNP.FiniteAutomata.decideWord words)) ∧
    InAMk 0 (PNP.FiniteAutomata.decideWord words) ∧
    InBPP (PNP.FiniteAutomata.decideWord words) ∧
    InMA (PNP.FiniteAutomata.decideWord words) ∧
    InAM (PNP.FiniteAutomata.decideWord words) ∧
    InAM1 (PNP.FiniteAutomata.decideWord words) ∧
    (∀ k : Nat, 2 ≤ k → InAMk k (PNP.FiniteAutomata.decideWord words)) ∧
    InBM_PiP 2 (PNP.FiniteAutomata.decideWord words) := by
  have hreg := PNP.FiniteAutomata.list_language_regular words
  have hP : InBM_P (PNP.FiniteAutomata.decideWord words) :=
    (inBM_P_iff_corePolyTimeFn _).mpr (core_decideWord words)
  obtain ⟨G, hcc, _, hmc, _, hAcc⟩ :=
    AMGame.ofCorePolyTime .arthur 0 (PNP.FiniteAutomata.decideWord words) (core_decideWord words)
      0 0 0 0
  have hG : G.Decides (PNP.FiniteAutomata.decideWord words) := fun x => by
    dsimp only [AMGame.gameVal, evalGameVal]
    rw [hAcc x]
    exact ⟨fun h => by simp [h]; norm_num, fun h => by simp [h]⟩
  have hAM0 : InAMk 0 (PNP.FiniteAutomata.decideWord words) := ⟨G, hG⟩
  have hBPP : InBPP (PNP.FiniteAutomata.decideWord words) := bm88_p_subset_bpp hP
  have hMA : InMA (PNP.FiniteAutomata.decideWord words) := bm88_bpp_subset_ma hBPP
  have hAM : InAM (PNP.FiniteAutomata.decideWord words) := bm88_ma_subset_am hMA
  exact ⟨hreg, ⟨G, hcc, hmc, hG⟩, hAM0, hBPP, hMA, hAM,
    (bm88_am_perfect_completeness _).mp hAM,
    fun k hk => bm88_amk_mono hk hAM,
    bm88_am_subset_pi2 hAM⟩

/-! ## Section 4: Bridge 4 — `AM[O(1)] = AM ⊆ Π₂ᵖ ⊆ PSPACE = AP` (`CKSAPTimeEqPSPACETheorem`) -/

/-- **Bridge 4 (`bm88_bridge_cks_aptime_pspace`):**
Connects Babai–Moran's `AM[k] = AM = AM₁ ⊆ Π₂ᵖ` (`∀ k ≥ 2`) with Chandra–Kozen–Stockmeyer's
`APTIME = PSPACE` bounded-alternation simulation (`sigma_in_dspace`), explicitly instantiating
the `Π₂` (`k = 2, ex = false`) quantifier-block alternating machine of depth `2 * (m + 1)` and
deterministic path-replay stack space `2 * (m + 1)`. -/
theorem bm88_bridge_cks_aptime_pspace :
    -- (1) Babai–Moran constant-round collapse into `Π₂ᵖ`:
    (∀ (k : Nat), 2 ≤ k → ∀ L : Word → Bool,
      (InAMk k L ↔ InAM L) ∧ (InAMk k L → InBM_PiP 2 L)) ∧
    -- (2) CKS `Π₂ ⊆ APTIME ⊆ PSPACE` instantiation (`k = 2, ex = false`):
    (∀ (m : ℕ) (V : List (List Bool) → Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨2, false, [], []⟩ (2 * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V 2 false []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨2, false, [], []⟩ (2 * (m + 1)) [] t' q →
        q.length ≤ 2 * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
    -- (3) Full CKS `Σ_k / Π_k ⊆ APTIME ⊆ PSPACE` quantifier-block bound:
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) :=
  ⟨fun k hk L =>
      ⟨(bm88_const_round_collapse_to_am k hk L).1,
       fun h => bm88_am_subset_pi2 ((bm88_const_round_collapse_to_am k hk L).1.mp h)⟩,
   fun m V => PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V 2 false,
   fun m V k ex => PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex⟩

/-! ## Section 5: Bridge 5 — Grand Barrier Synthesis (Isolated `Peano` Consistency) -/

/-- **Bridge 5 (`bm88_bridge_grand_barrier_synthesis`):**
Unites Babai–Moran (1988)'s `MA ⊆ AM`, constant-round collapse `AM[k] = AM[2]`, `AM = AM₁`, and
`AM ⊆ Π₂ᵖ` with the choice-free constructive separations (projecting strictly `.1` and `.2.1` of
`unconditional_constructive_separations_choice_free`) and the four-barrier synthesis
(`four_barrier_and_escape_route_synthesis`). The arithmetic consistency assumption
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to this bridge
and the unified Atlas theorem below. -/
theorem bm88_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Babai–Moran (1988) core theorems:
    ((∀ L : Word → Bool, InMA L → InAM L) ∧
      (∀ (k : Nat), 2 ≤ k → ∀ L : Word → Bool,
        (InAMk k L ↔ InAM L) ∧ (InMAk (k + 1) L ↔ InAM L)) ∧
      (∀ L : Word → Bool, InAM L ↔ InAM1 L) ∧
      (∀ L : Word → Bool, InAM L → InBM_PiP 2 L)) ∧
    -- (2) Choice-free constructive separations (`.1` and `.2.1` of `GrandBarrierSynthesis`):
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (3) Four-barrier & escape-route synthesis (`Relativization`, `Natural Proofs`,
    --     `Indirect Diagonalization`, `Williams Frontier & Meta-Complexity`):
    (((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
        (∀ q : Word, PNP.OracleCounterexample.counterexampleOracle q =
          PNP.CircuitClosureOracle.bstar q) ∧
        (FFL.FirstOrder.Arithmetic.Peano ⊬
          PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
        (∃ p₁ p₂ : PNP.BinaryMachine.Program,
          (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
            PNP.BinaryMachine.evaluate p₁ (x ++ w) T =
              PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
          (∀ (x : Word) (m T : Nat),
            PNP.SATCertificate.compileTableauWord p₁ x m T ≠
              PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
      ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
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
              (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) ∧
      ((∀ (p : PNP.BinaryMachine.Program) (x : Word) (m T : Nat),
          20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
            (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
          200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
        (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
          ¬(D ^ 2 * c * (c + ε) < 2) ∧ ¬(D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
        PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
      ((∀ {B S D_bound T_fast : Nat → Nat},
          PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
            False) ∧
        (∀ {M : Nat} (f : PNP.FiniteSearch.Formula M) (n : Nat),
          PNP.WhiteBoxTableauDiagonal.evalOverVarsCount
            (PNP.WhiteBoxTableauDiagonal.activeVarsList f) < 2 ^ n ↔
            (PNP.WhiteBoxTableauDiagonal.usedVars f).card < n) ∧
        (∀ n S : Nat, S + 1 ≤ 2 ^ n →
          PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
            (PNP.ConstructiveKarpLipton.firstHardTable n S)) ∧
        (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
          PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]))) := by
  have hcore := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  exact ⟨⟨fun _ => bm88_ma_subset_am,
      fun k hk L => bm88_const_round_collapse_to_am k hk L,
      bm88_am_perfect_completeness,
      fun _ => bm88_am_subset_pi2⟩,
    ⟨hcore.1, hcore.2.1⟩,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

/-! ## Section 6: Unified Babai–Moran (1988) Grand Atlas Theorem -/

/-- **Unified Babai–Moran (1988) Arthur–Merlin Hierarchy Atlas
(`arthur_merlin_hierarchy_babai_moran88_atlas`):**
Master theorem assembling all pillars of László Babai and Shlomo Moran, *"Arthur-Merlin games:
A randomized proof system, and a hierarchy of complexity classes"* (*JCSS* **36**(2):254–276,
1988, `doi:10.1016/0022-0000(88)90028-1`), together with its sharpness contrasts, four executable
`decide`-checked finite witnesses, and all five live public `PNP` repository bridges. -/
theorem arthur_merlin_hierarchy_babai_moran88_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Core base inclusions & inductive pure-`ℚ` Chernoff / unanimous-`AND` soundness:
    ((∀ L : Word → Bool, (InAMk 0 L ↔ InBM_P L) ∧ (InBPP L → InMA L) ∧ (InNP L → InMA L) ∧
        (InMA L → InAMk 3 L)) ∧
      (∀ (V : Word → Bool) (m wLen u : Nat) (p : Player) (k : Nat) (x : Word) (q : ℚ),
        evalGameVal V m wLen p k x ≤ q →
        evalParPayoff m wLen (parMajPayoff V u) p k (fun _ => x) ≤ ((1 + q) ^ 2 / 2) ^ u) ∧
      (∀ (V : Word → Bool) (m wLen t : Nat) (p : Player) (k : Nat) (accs : Fin t → Word),
        evalParPayoff m wLen (parAndPayoff V) p k accs ≤
          ∏ i : Fin t, evalGameVal V m wLen p k (accs i))) ∧
    -- (2) Flagship Theorems 1, 2, 3 (`MA ⊆ AM`, `AMAM ⊆ AM`, `AM[k] = AM[2]`, `AM[2k] = AM[k+1]`,
    --     `AM = AM₁`, `AM ⊆ Π₂ᵖ`):
    ((∀ L : Word → Bool, InMA L → InAM L) ∧
      (∀ L : Word → Bool, InAMk 4 L → InAM L) ∧
      (∀ (k : Nat), 2 ≤ k → ∀ L : Word → Bool,
        (InAMk k L ↔ InAM L) ∧ (InMAk (k + 1) L ↔ InAM L)) ∧
      (∀ (k : Nat), 1 ≤ k → ∀ L : Word → Bool, InAMk (2 * k) L ↔ InAMk (k + 1) L) ∧
      (∀ L : Word → Bool, InAM L ↔ InAM1 L) ∧
      (∀ L : Word → Bool, InAM L → InBM_PiP 2 L)) ∧
    -- (3) Sharpness contrasts (`k ≥ 2` exact, unamplified swap failure `2^(-w) → 1`,
    --     constant vs. `log n` halving blowup at the `PSPACE` boundary):
    (((∀ L : Word → Bool, InAMk 2 L → InAMk 1 L) → (∀ L : Word → Bool, InNP L → InBPP L)) ∧
      (∀ (w : Nat), 2 ≤ w → ∀ x : Word,
        evalGameVal diagEqMA w w .merlin 2 x = (1 : ℚ) / (2 : ℚ) ^ w ∧
        evalGameVal diagEqAM w w .arthur 2 x = 1) ∧
      (∀ c k : Nat, ∃ n : Nat, c * (n + 1) ^ k < speedupBlowup 1 (Nat.log 2 (n + 2)) n)) ∧
    -- (4) Four executable `decide`-checked finite witnesses:
    (((∀ y : Fin 4, ((List.finRange 4).filter fun r : Fin 4 => (y == r)).length = 1) ∧
        ((List.finRange 4).filter fun r : Fin 4 =>
          (List.finRange 4).any fun y : Fin 4 => (y == r)).length = 4) ∧
      ((∀ y : Fin 2, ((List.finRange 8).filter fun r : Fin 8 => wit2Amp3 y r).length = 1) ∧
        ((List.finRange 8).filter fun r : Fin 8 =>
          (List.finRange 2).any fun y : Fin 2 => wit2Amp3 y r).length = 2) ∧
      (mamGameNum wit3MamDirect 1 1 = 1 ∧ amGameNum wit3CollapsedAMDirect 2 2 = 2) ∧
      (((wordsOfLen 3).filter wit4GoodCube3).length = 7 ∧
        (wordsOfLen 3).all (fun s1 =>
          (wordsOfLen 3).all (fun s2 =>
            (wordsOfLen 3).any (fun r =>
              wit4GoodCube3 (bm88WordXor r s1) && wit4GoodCube3 (bm88WordXor r s2)))) = true)) ∧
    -- (5) Five live public `PNP` bridges (`MerlinArthurProofSystemsAndCollapse`,
    --     `ConstructiveKarpLipton`, `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`,
    --     `GrandBarrierSynthesis`):
    ((∀ L : Word → Bool, InAM L ↔ InBM_AM L) ∧
      (∀ (k : Nat), 2 ≤ k → ∀ L : Word → Bool, InAMk k L → InNPPoly L) ∧
      (∀ words : List Word,
        Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
        InAMk 0 (PNP.FiniteAutomata.decideWord words) ∧
        InAM (PNP.FiniteAutomata.decideWord words)) ∧
      (∀ (m : ℕ) (V : List (List Bool) → Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
            (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨2, false, [], []⟩ (2 * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V 2 false []) ∧
      ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
          PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
        ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang)) := by
  have hb1 := bm88_bridge_merlin_arthur_collapse
  have hb4 := bm88_bridge_cks_aptime_pspace
  have hb5 := bm88_bridge_grand_barrier_synthesis
  refine ⟨⟨fun L => ⟨bm88_inAMk0_iff_inBM_P L, bm88_bpp_subset_ma, bm88_np_subset_ma,
        bm88_ma_subset_am3⟩,
      fun V m wLen u p k x _ h => bm88_k_round_parallel_chernoff V m wLen u p k x h,
      bm88_parallel_and_soundness⟩,
    ⟨fun _ => bm88_ma_subset_am,
      fun _ => bm88_amam_subset_am,
      bm88_const_round_collapse_to_am,
      bm88_am_double_eq_succ,
      bm88_am_perfect_completeness,
      fun _ => bm88_am_subset_pi2⟩,
    ⟨bm88_k1_does_not_collapse_to_k0.1,
      fun w hw x =>
        let h := bm88_unamplified_swap_fails w hw x
        ⟨h.1, h.2.2⟩,
      bm88_poly_rounds_reach_pspace_boundary.2⟩,
    ⟨witness_unamplified_ma_to_am_swap_fails,
      ⟨witness_amplified_ma_to_am_union_bound.2.1,
        witness_amplified_ma_to_am_union_bound.2.2.1⟩,
      ⟨witness_mam_vs_collapsed_am_gameVal.1,
        witness_mam_vs_collapsed_am_gameVal.2.1⟩,
      ⟨witness_sipser_lautemann_shift_cover_cube3.1,
        witness_sipser_lautemann_shift_cover_cube3.2.1⟩⟩,
    ⟨hb1.1,
      fun k hk _ h => bm88_amk_subset_npPoly k hk h,
      fun words =>
        let hf := bm88_bridge_finite_automata words
        ⟨hf.1, hf.2.2.1, hf.2.2.2.2.2.1⟩,
      fun m V => (hb4.2.1 m V).1,
      hb5.2.1⟩⟩

end PNP.ArthurMerlinHierarchyBabaiMoran88Atlas
