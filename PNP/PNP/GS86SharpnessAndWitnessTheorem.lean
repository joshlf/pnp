/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.HeytingRefutationLattice
import PNP.HeytingFPBinaryBridge
import PNP.ImpagliazzoFiveWorldsCore
import PNP.BogdanovTrevisanAMDerandCore
import PNP.SATCertificate
import PNP.OptimalProofSystems
import PNP.PolyTimeTransducerBridge
import PNP.CanonicalPairsAndOptimalSystems
import PNP.GS86PrivateAndPublicCoinIPCore
import PNP.GS86IPSubsetAMSimulationCore

/-!
# Goldwasser–Sipser (1986) Sharpness Contrasts and Executable Witnesses

This module establishes the three structural sharpness boundaries of the Goldwasser–Sipser (1986)
private-coin to public-coin simulation (`IP[k] ⊆ AM[k + 2]`) alongside five executable `decide`-
verified finite witnesses.

## Contents

1. **Degenerate One-Round Public-Coin Protocols vs. Private-Coin GNI (`Section 1`):**
   - `MerlinOnlyAM L` (`PublicAMProtocol 1` with `coinPoly = .const 0`) equals `SATCertificate.InNP L`
     (`merlinOnlyAM_iff_inNP`).
   - `ArthurOnlyAM L` (`PublicAMProtocol 1` with `repPoly = .const 0`) equals `PrivateIP 0 L`
     (`arthurOnlyAM_iff_privateIP0`), i.e., `BPP`.
   - Concrete `1`-round private-coin Graph Non-Isomorphism (`GNI`) interaction over `Bool × Perm (Fin n)`
     with exact optimal-prover acceptance probability `1` for non-isomorphic graphs (`gniOptAccProb_nonIso`)
     and `1 / 2` for isomorphic graphs (`gniOptAccProb_iso`), boosted to `(1, 1/4)` in `2` parallel
     copies (`gniOptAccProb_par2`), unified in `gs86_one_round_am_equals_np`.
2. **Sharpness of Pairwise Independence Over `1`-Universality (`Section 2`):**
   - `OneUniversalHash` captures uniform single-point marginals without pairwise independence.
   - Every `PairwiseIndepHash` is `OneUniversalHash` (`PairwiseIndepHash.toOneUniversal`).
   - `constOneUnivHash m α` is `1`-universal yet achieves hit probability strictly `1 / m ≤ 1 / 4 < 3 / 4`
     for every nonempty set `S : Finset α` and `m ≥ 4` (`gs86_one_universal_insufficient`).
3. **Necessity of Parallel Gap Amplification Before Bucketing (`Section 3`):**
   - Unamplified `(2/3, 1/3)` fails even a single Goldwasser–Sipser layer's `4 * (B + 1)` slack, and
     maintaining soundness `< 1 / 3` across `k` layers forces initial soundness error
     `ε < 1 / (3 * (2 * (B + 1))^k)` (`gs86_gap_amplification_necessary`).
4. **Executable `decide` Witnesses (`Section 4`):**
   - `gs86_witness_zmod5_hash`: `ZMod 5` affine pairwise-independent hash (`21/25 ≥ 3/4` vs `1/5 ≤ 1/4`).
   - `gs86_witness_optAccCount_fin4`: exact `optAccCount = ∑_{msg} max_{reply}` on a `Fin 4` game.
   - `gs86_witness_pow2_bucket_4`: heaviest power-of-`2` bucket selection on a `4`-bucket partition.
   - `gs86_witness_one_univ_fin4`: `1`-universal colliding hash counterexample on `Fin 4`.
   - `gs86_witness_gni_2vertex`: `2`-vertex Graph Non-Isomorphism (`4/4` vs `2/4`).
-/

set_option autoImplicit false

namespace PNP.GS86SharpnessAndWitnessTheorem

open scoped BigOperators
open PNP.HeytingRefutationLattice
  (pairWord fstWord sndWord pairWord_length fstWord_pairWord sndWord_pairWord
    fstWord_length_le sndWord_length_le)
open PNP.HeytingFPBinaryBridge
  (CorePolyTimeFn core_id core_const core_fst core_snd core_comp core_fst_of core_snd_of core_pair)
open PNP.ImpagliazzoFiveWorldsCore (unaryLe unaryLe_eq core_unaryLe core_unaryId)
open PNP.BogdanovTrevisanAMDerandCore (core_andBit core_lenEqPoly)
open PNP.PolyTimeTransducerBridge
  (pairWord_eq_pairProof inBM_P_iff_satInP inBM_P_iff_corePolyTimeFn_singleton)
open PNP.CanonicalPairsAndOptimalSystems (inBM_NP_of_polyCheck)
open PNP.OptimalProofSystems (ClockedVerifierFor PolyBoundedFor inNP_iff_exists_polyBounded_verifier)
open PNP.UniversalMachineNKt (inBM_NP_iff_satCertificate_inNP)
open PNP.GS86PrivateAndPublicCoinIPCore
open PNP.GS86IPSubsetAMSimulationCore

/-! ## Section 1: Degenerate One-Round `PublicAM` Collapses (`NP`/`BPP`) vs. Private-Coin GNI -/

/-- A Merlin-only (`M`) public-coin protocol: a `1`-round `PublicAMProtocol 1` using `0` public
coins (`coinPoly = .const 0`) with `(2/3, 1/3)` acceptance gap for `L`. -/
def MerlinOnlyAM (L : Lang) : Prop :=
  ∃ A : PublicAMProtocol 1, A.coinPoly = .const 0 ∧
    (∀ x : Word, L x = true → ∃ P : PublicAMProver A, (2 / 3 : ℚ) ≤ accProbPub A P x) ∧
    (∀ x : Word, L x = false → ∀ P : PublicAMProver A, accProbPub A P x ≤ 1 / 3)

/-- An Arthur-only (`A`) public-coin protocol: a `1`-round `PublicAMProtocol 1` with empty prover
replies (`repPoly = .const 0`) and `(2/3, 1/3)` acceptance gap for `L`. -/
def ArthurOnlyAM (L : Lang) : Prop :=
  ∃ A : PublicAMProtocol 1, A.repPoly = .const 0 ∧
    (∀ x : Word, L x = true → ∃ P : PublicAMProver A, (2 / 3 : ℚ) ≤ accProbPub A P x) ∧
    (∀ x : Word, L x = false → ∀ P : PublicAMProver A, accProbPub A P x ≤ 1 / 3)

private theorem protocol_gap_iff_opt {k : Nat} (A : PublicAMProtocol k) (L : Lang) (c s : ℚ) :
    ((∀ x : Word, L x = true → ∃ P : PublicAMProver A, c ≤ accProbPub A P x) ∧
      (∀ x : Word, L x = false → ∀ P : PublicAMProver A, accProbPub A P x ≤ s)) ↔
    ((∀ x : Word, L x = true → c ≤ optAccProbPub A x) ∧
      (∀ x : Word, L x = false → optAccProbPub A x ≤ s)) := by
  constructor
  · rintro ⟨hc, hs⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨P, hP⟩ := hc x hx
      exact hP.trans ((accProbPub_opt_characterization A x).1 P)
    · obtain ⟨Pstar, hstar⟩ := (accProbPub_opt_characterization A x).2
      rw [← hstar]; exact hs x hx Pstar
  · rintro ⟨hc, hs⟩
    refine ⟨fun x hx => ?_, fun x hx P => ?_⟩
    · obtain ⟨Pstar, hstar⟩ := (accProbPub_opt_characterization A x).2
      exact ⟨Pstar, by rw [hstar]; exact hc x hx⟩
    · exact ((accProbPub_opt_characterization A x).1 P).trans (hs x hx)

private theorem optAccProbPubFin_coin0 {b : Nat} (G : FinPublicAMGame 1 0 b) :
    optAccProbPubFin G =
      if ∃ y : Fin (2 ^ b), G.accept (fun _ => 0) (fun _ => y) = true then 1 else 0 := by
  unfold optAccProbPubFin optAccProbPubRem
  rw [show (2 : ℚ) ^ 0 = 1 by norm_num, div_one]
  have hsum : (∑ a0 : Fin (2 ^ 0),
      Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
        (fun y0 : Fin (2 ^ b) =>
          optAccProbPubRem G (j := 1) (d := 0) rfl (snocPrefix (emptyPrefix 0 b) (a0, y0)))) =
      Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
        (fun y0 : Fin (2 ^ b) =>
          if G.accept (fun _ => 0) (fun _ => y0) = true then (1 : ℚ) else 0) := by
    have huniv : (Finset.univ : Finset (Fin (2 ^ 0))) = {0} := by decide
    rw [huniv, Finset.sum_singleton]
    have hfun : (fun y0 : Fin (2 ^ b) =>
        optAccProbPubRem G (j := 1) (d := 0) rfl (snocPrefix (emptyPrefix 0 b) (0, y0))) =
        (fun y0 : Fin (2 ^ b) =>
          if G.accept (fun _ => 0) (fun _ => y0) = true then (1 : ℚ) else 0) := by
      funext y0
      unfold optAccProbPubRem
      have hA : (fun i : Fin 1 =>
          (snocPrefix (emptyPrefix 0 b) (0, y0) (Fin.cast rfl i)).1) = (fun _ => 0) := by
        funext i; have hi : i = Fin.last 0 := by ext; omega
        rw [hi]; exact congrArg Prod.fst (snocPrefix_last (emptyPrefix 0 b) (0, y0))
      have hB : (fun i : Fin 1 =>
          (snocPrefix (emptyPrefix 0 b) (0, y0) (Fin.cast rfl i)).2) = (fun _ => y0) := by
        funext i; have hi : i = Fin.last 0 := by ext; omega
        rw [hi]; exact congrArg Prod.snd (snocPrefix_last (emptyPrefix 0 b) (0, y0))
      rw [hA, hB]
    rw [hfun]
  rw [hsum]
  by_cases hex : ∃ y : Fin (2 ^ b), G.accept (fun _ => 0) (fun _ => y) = true
  · simp only [hex, ↓reduceIte]
    obtain ⟨y0, hy0⟩ := hex
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun y _ => ?_
      split_ifs <;> norm_num
    · have hle := Finset.le_sup' (f := fun y : Fin (2 ^ b) =>
        if G.accept (fun _ => 0) (fun _ => y) = true then (1 : ℚ) else 0) (Finset.mem_univ y0)
      rw [hy0] at hle; simpa using hle
  · simp only [hex, ↓reduceIte]
    push Not at hex
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun y _ => ?_
      simp [hex y]
    · have hle := Finset.le_sup' (f := fun y : Fin (2 ^ b) =>
        if G.accept (fun _ => 0) (fun _ => y) = true then (1 : ℚ) else 0)
        (Finset.mem_univ (⟨0, Nat.pow_pos (by decide)⟩ : Fin (2 ^ b)))
      have h0 : G.accept (fun _ => 0) (fun _ => ⟨0, Nat.pow_pos (by decide)⟩) = false :=
        Bool.eq_false_iff.mpr (hex ⟨0, Nat.pow_pos (by decide)⟩)
      simp only [h0, Bool.false_eq_true, ↓reduceIte] at hle
      exact hle

private theorem optAccProbPubFin_rep0 {m : Nat} (G : FinPublicAMGame 1 m 0) :
    optAccProbPubFin G =
      ((Finset.univ.filter fun a0 : Fin (2 ^ m) =>
          G.accept (fun _ => a0) (fun _ => 0) = true).card : ℚ) / (2 : ℚ) ^ m := by
  unfold optAccProbPubFin optAccProbPubRem
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a0 _ => ?_
  have hsup : Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
      (fun y0 : Fin (2 ^ 0) =>
        optAccProbPubRem G (j := 1) (d := 0) rfl (snocPrefix (emptyPrefix m 0) (a0, y0))) =
      optAccProbPubRem G (j := 1) (d := 0) rfl
        (snocPrefix (emptyPrefix m 0) (a0, 0)) := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun y0 _ => ?_
      have hy0 : y0 = 0 := by ext; omega
      rw [hy0]
    · exact Finset.le_sup' (f := fun y0 : Fin (2 ^ 0) =>
        optAccProbPubRem G (j := 1) (d := 0) rfl (snocPrefix (emptyPrefix m 0) (a0, y0)))
        (Finset.mem_univ 0)
  rw [hsup]
  unfold optAccProbPubRem
  have hA : (fun i : Fin 1 =>
      (snocPrefix (emptyPrefix m 0) (a0, 0) (Fin.cast rfl i)).1) = (fun _ => a0) := by
    funext i; have hi : i = Fin.last 0 := by ext; omega
    rw [hi]; exact congrArg Prod.fst (snocPrefix_last (emptyPrefix m 0) (a0, 0))
  have hB : (fun i : Fin 1 =>
      (snocPrefix (emptyPrefix m 0) (a0, 0) (Fin.cast rfl i)).2) = (fun _ => 0) := by
    funext i; have hi : i = Fin.last 0 := by ext; omega
    rw [hi]; exact congrArg Prod.snd (snocPrefix_last (emptyPrefix m 0) (a0, 0))
  rw [hA, hB]
  split_ifs <;> simp

private theorem optAccCount_k0 {m a b : Nat} (G : FinPrivateGame 0 m a b) :
    optAccCount G = (Finset.univ.filter fun r : Fin (2 ^ m) => G.accept r Fin.elim0 = true).card := by
  unfold optAccCount optAccCountRem accCoins consCoins
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 : ∀ i : Fin 0, G.msg i r (fun l => (emptyPrefix a b ⟨l.val, by omega⟩).2) =
      (emptyPrefix a b i).1 := fun i => Fin.elim0 i
  have h2 : (fun i : Fin 0 => (emptyPrefix a b i).2) = Fin.elim0 := funext fun i => Fin.elim0 i
  simp [h1, h2]

/-- **Sharpness 1a (`merlinOnlyAM_iff_inNP`):**
A language `L` has a `1`-round Merlin-only public-coin protocol (`coinPoly = .const 0`)
if and only if `L ∈ SATCertificate.InNP`. -/
theorem merlinOnlyAM_iff_inNP (L : Lang) : MerlinOnlyAM L ↔ SATCertificate.InNP L := by
  constructor
  · rintro ⟨A, hcoin0, hgap⟩
    rw [protocol_gap_iff_opt] at hgap
    obtain ⟨hcomp, hsnd⟩ := hgap
    obtain ⟨cw, kw, hrepBd⟩ := A.repPoly.exists_monomial_bound
    let R : Word → Bool := fun z =>
      decide ((sndWord z).length = A.repLen (fstWord z)) &&
        A.accept (fstWord z) (fun _ => []) (fun _ => sndWord z)
    have hR : CorePolyTimeFn (fun z => [R z]) := by
      have hlen : CorePolyTimeFn (fun z => [decide ((sndWord z).length = A.repLen (fstWord z))]) := by
        have h1 := core_polyExpr_unary A.repPoly core_fst
        have h2 : CorePolyTimeFn (fun z =>
            [decide ((sndWord z).length = (List.replicate (A.repLen (fstWord z)) true).length)]) := by
          have := core_unaryLe (core_unaryId core_snd) h1
          have hrev := core_unaryLe h1 (core_unaryId core_snd)
          refine (core_andBit this hrev).of_eq fun z => ?_
          simp only [unaryLe_eq, List.length_replicate]
          change [decide ((sndWord z).length ≤ A.repLen (fstWord z)) &&
              decide (A.repLen (fstWord z) ≤ (sndWord z).length)] = _
          by_cases h : (sndWord z).length = A.repLen (fstWord z)
          · simp [h]
          · have hne : ¬((sndWord z).length ≤ A.repLen (fstWord z) ∧
                A.repLen (fstWord z) ≤ (sndWord z).length) := fun ⟨h1, h2⟩ => h (le_antisymm h1 h2)
            by_cases hlt : (sndWord z).length ≤ A.repLen (fstWord z)
            · have hgt : ¬(A.repLen (fstWord z) ≤ (sndWord z).length) := fun h2 => hne ⟨hlt, h2⟩
              simp [h, hlt, hgt]
            · simp [h, hlt]
        exact h2.of_eq fun z => by simp [List.length_replicate]
      have hacc : CorePolyTimeFn (fun z => [A.accept (fstWord z) (fun _ => []) (fun _ => sndWord z)]) := by
        have harg : CorePolyTimeFn (fun z =>
            pairWord (pairWord (fstWord z) (packWords (k := 1) fun _ => []))
              (packWords (k := 1) fun _ => sndWord z)) :=
          core_pair (core_pair core_fst (core_packWords fun _ => core_const []))
            (core_packWords fun _ => core_snd)
        refine (core_comp A.core_accept harg).of_eq fun z => ?_
        have h1 : (fun i : Fin 1 => unpackWord i (packWords (k := 1) fun _ => ([] : Word))) =
            (fun _ => []) := funext fun i => unpackWord_packWords i _
        have h2 : (fun i : Fin 1 => unpackWord i (packWords (k := 1) fun _ => sndWord z)) =
            (fun _ => sndWord z) := funext fun i => unpackWord_packWords i _
        simp only [fstWord_pairWord, sndWord_pairWord, h1, h2]
      exact (core_andBit hlen hacc).of_eq fun z => rfl
    have hcoinLen0 : ∀ x : Word, A.coinLen x = 0 := fun x => by
      simp [PublicAMProtocol.coinLen, hcoin0, PolyExpr.eval]
    have hchar : ∀ x : Word,
        optAccProbPub A x =
          if ∃ y : Fin (2 ^ A.repLen x),
              A.accept x (fun _ => []) (fun _ => wordOfIdx (A.repLen x) y) = true
          then 1 else 0 := by
      intro x
      unfold optAccProbPub PublicAMProtocol.toFinGame
      have hGeq : ∀ (m : Nat) (h0 : m = 0)
          (f : (Fin 1 → Fin (2 ^ m)) → (Fin 1 → Fin (2 ^ A.repLen x)) → Bool),
          (∀ as bs, f as bs = A.accept x (fun _ => []) (fun i => wordOfIdx (A.repLen x) (bs i))) →
          optAccProbPubFin (FinPublicAMGame.mk f) =
            if ∃ y : Fin (2 ^ A.repLen x),
                A.accept x (fun _ => []) (fun _ => wordOfIdx (A.repLen x) y) = true
            then 1 else 0 := by
        intro m h0 f hf
        subst h0
        rw [optAccProbPubFin_coin0]
        congr 1; apply propext
        refine exists_congr fun y => by dsimp only; rw [hf]
      refine hGeq (A.coinLen x) (hcoinLen0 x) _ fun as bs => ?_
      have hA : (fun i : Fin 1 => wordOfIdx (A.coinLen x) (as i)) = (fun _ => []) := by
        funext i; exact List.eq_nil_of_length_eq_zero ((wordOfIdx_length _ _).trans (hcoinLen0 x))
      rw [hA]
    refine (inBM_NP_iff_satCertificate_inNP L).mp (inBM_NP_of_polyCheck R hR cw kw ?_ ?_)
    · intro x pf hRpf
      rw [← pairWord_eq_pairProof] at hRpf
      simp only [R, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq] at hRpf
      by_contra hLx
      have hfalse : L x = false := Bool.eq_false_iff.mpr hLx
      have hs := hsnd x hfalse
      rw [hchar x] at hs
      have hex : ∃ y : Fin (2 ^ A.repLen x),
          A.accept x (fun _ => []) (fun _ => wordOfIdx (A.repLen x) y) = true :=
        ⟨idxOfWord (A.repLen x) pf, by rw [wordOfIdx_idxOfWord _ pf hRpf.1]; exact hRpf.2⟩
      simp only [hex, ↓reduceIte] at hs
      norm_num at hs
    · intro x hLx
      have hc := hcomp x hLx
      rw [hchar x] at hc
      have hex : ∃ y : Fin (2 ^ A.repLen x),
          A.accept x (fun _ => []) (fun _ => wordOfIdx (A.repLen x) y) = true := by
        by_contra hno
        simp only [hno, ↓reduceIte] at hc
        norm_num at hc
      obtain ⟨y, hy⟩ := hex
      refine ⟨wordOfIdx (A.repLen x) y, ?_, ?_⟩
      · rw [wordOfIdx_length]; exact hrepBd x.length
      · rw [← pairWord_eq_pairProof]
        simp only [R, fstWord_pairWord, sndWord_pairWord, wordOfIdx_length, decide_true,
          Bool.true_and, hy]
  · intro hNP
    obtain ⟨V, cw, kw, hpb⟩ := (inNP_iff_exists_polyBounded_verifier L).mp hNP
    let accV : Word → Bool := fun z =>
      (PNP.BinaryMachine.evaluate V.prog z (V.c * (z.length + 1) ^ V.k) == some true)
    have haccV : CorePolyTimeFn (fun z => [accV z]) := by
      refine (inBM_P_iff_corePolyTimeFn_singleton accV).mp
        ((inBM_P_iff_satInP accV).mpr ⟨V.prog, V.c, V.k, fun z => ?_⟩)
      obtain ⟨b, hb⟩ := V.total z
      simp only [accV, hb]; cases b <;> rfl
    let A : PublicAMProtocol 1 :=
      { coinPoly := .const 0
        repPoly := .add (.mul (.const 2) (PolyExpr.monomial cw kw)) (.const 1)
        accept := fun x _ bs => accV (pairWord x (fstWord (bs 0)))
        core_accept := by
          refine (core_comp haccV (core_pair (core_fst_of core_fst)
            (core_fst_of (core_comp (core_unpackWord (0 : Fin 1)) core_snd)))).of_eq fun z => rfl }
    refine ⟨A, rfl, ?_⟩
    rw [protocol_gap_iff_opt]
    have hAprob : ∀ x : Word, optAccProbPub A x =
        if ∃ y : Fin (2 ^ A.repLen x),
            accV (pairWord x (fstWord (wordOfIdx (A.repLen x) y))) = true
        then 1 else 0 := by
      intro x
      unfold optAccProbPub PublicAMProtocol.toFinGame
      change optAccProbPubFin (FinPublicAMGame.mk (k := 1) (m := 0) (b := A.repLen x)
          (fun _ bs => accV (pairWord x (fstWord (wordOfIdx (A.repLen x) (bs 0)))))) = _
      rw [optAccProbPubFin_coin0]
    constructor
    · intro x hLx
      rw [hAprob x]
      obtain ⟨pf, hlen, hacc⟩ := hpb x hLx
      let B := cw * (x.length + 1) ^ kw
      let w := pairWord pf (List.replicate (2 * (B - pf.length)) false)
      have hwlen : w.length = A.repLen x := by
        dsimp only [w, A, PublicAMProtocol.repLen, PolyExpr.eval]
        rw [PolyExpr.eval_monomial, pairWord_length, List.length_replicate]
        dsimp only [B] at hlen ⊢; omega
      have hex : ∃ y : Fin (2 ^ A.repLen x),
          accV (pairWord x (fstWord (wordOfIdx (A.repLen x) y))) = true := by
        refine ⟨idxOfWord (A.repLen x) w, ?_⟩
        rw [wordOfIdx_idxOfWord _ w hwlen, fstWord_pairWord]
        simpa [accV, ClockedVerifierFor.accepts, pairWord_eq_pairProof] using hacc
      simp only [hex, ↓reduceIte]; norm_num
    · intro x hLx
      rw [hAprob x]
      have hno : ¬∃ y : Fin (2 ^ A.repLen x),
          accV (pairWord x (fstWord (wordOfIdx (A.repLen x) y))) = true := by
        rintro ⟨y, hy⟩
        have htrue : L x = true := V.sound x (fstWord (wordOfIdx (A.repLen x) y))
          (by simpa [accV, beq_iff_eq, pairWord_eq_pairProof] using hy)
        rw [htrue] at hLx; cases hLx
      simp only [hno, ↓reduceIte]; norm_num

/-- **Sharpness 1b (`arthurOnlyAM_iff_privateIP0`):**
A language `L` has a `1`-round Arthur-only public-coin protocol (`repPoly = .const 0`)
if and only if `L ∈ PrivateIP 0 L` (`= BPP`). -/
theorem arthurOnlyAM_iff_privateIP0 (L : Lang) : ArthurOnlyAM L ↔ PrivateIP 0 L := by
  constructor
  · rintro ⟨A, hrep0, hgap⟩
    rw [protocol_gap_iff_opt] at hgap
    obtain ⟨hcomp, hsnd⟩ := hgap
    let V : PrivateIPProtocol 0 :=
      { coinPoly := A.coinPoly
        msgPoly := .const 0
        repPoly := .const 0
        nextMsg := fun i => Fin.elim0 i
        accept := fun x r _ => A.accept x (fun _ => r) (fun _ => [])
        core_nextMsg := fun i => Fin.elim0 i
        nextMsg_len := fun i => Fin.elim0 i
        core_accept := by
          have harg : CorePolyTimeFn (fun z =>
              pairWord (pairWord (fstWord (fstWord z)) (packWords (k := 1) fun _ => sndWord (fstWord z)))
                (packWords (k := 1) fun _ => [])) :=
            core_pair (core_pair (core_fst_of core_fst)
              (core_packWords fun _ => core_snd_of core_fst))
              (core_packWords fun _ => core_const [])
          refine (core_comp A.core_accept harg).of_eq fun z => ?_
          have h1 : (fun i : Fin 1 => unpackWord i (packWords (k := 1) fun _ => sndWord (fstWord z))) =
              (fun _ => sndWord (fstWord z)) := funext fun i => unpackWord_packWords i _
          have h2 : (fun i : Fin 1 => unpackWord i (packWords (k := 1) fun _ => ([] : Word))) =
              (fun _ => []) := funext fun i => unpackWord_packWords i _
          simp only [fstWord_pairWord, sndWord_pairWord, h1, h2] }
    unfold PrivateIP
    rw [privateIPGap_iff_optAccCount]
    have hprob : ∀ x : Word,
        (optAccCountPriv V x : ℚ) / (2 : ℚ) ^ (V.coinLen x) = optAccProbPub A x := by
      intro x
      unfold optAccCountPriv
      rw [optAccCount_k0]
      unfold optAccProbPub PublicAMProtocol.toFinGame PrivateIPProtocol.toFinGame
      have hrepLen0 : A.repLen x = 0 := by simp [PublicAMProtocol.repLen, hrep0, PolyExpr.eval]
      have hGeq : ∀ (b : Nat) (h0 : b = 0)
          (f : (Fin 1 → Fin (2 ^ A.coinLen x)) → (Fin 1 → Fin (2 ^ b)) → Bool),
          (∀ as bs, f as bs = A.accept x (fun i => wordOfIdx (A.coinLen x) (as i)) (fun _ => [])) →
          optAccProbPubFin (FinPublicAMGame.mk f) =
            ((Finset.univ.filter fun a0 : Fin (2 ^ A.coinLen x) =>
              A.accept x (fun _ => wordOfIdx (A.coinLen x) a0) (fun _ => []) = true).card : ℚ) /
              (2 : ℚ) ^ (A.coinLen x) := by
        intro b h0 f hf
        subst h0
        rw [optAccProbPubFin_rep0]
        congr 2; congr 1; apply Finset.ext; intro a0
        rw [Finset.mem_filter, Finset.mem_filter]; dsimp only; rw [hf]
      have hEq := hGeq (A.repLen x) hrepLen0
        (fun as bs => A.accept x (fun i => wordOfIdx (A.coinLen x) (as i))
          (fun i => wordOfIdx (A.repLen x) (bs i)))
        fun as bs => by
          have hB : (fun i : Fin 1 => wordOfIdx (A.repLen x) (bs i)) = (fun _ => []) := by
            funext i; exact List.eq_nil_of_length_eq_zero ((wordOfIdx_length _ _).trans hrepLen0)
          rw [hB]
      rw [hEq]; rfl
    refine ⟨V, fun x hx => ?_, fun x hx => ?_⟩
    · rw [hprob x]; exact hcomp x hx
    · rw [hprob x]; exact hsnd x hx
  · intro hpriv
    unfold PrivateIP at hpriv
    rw [privateIPGap_iff_optAccCount] at hpriv
    obtain ⟨V, hcomp, hsnd⟩ := hpriv
    let A : PublicAMProtocol 1 :=
      { coinPoly := V.coinPoly
        repPoly := .const 0
        accept := fun x as _ => V.accept x (as 0) Fin.elim0
        core_accept := by
          have harg : CorePolyTimeFn (fun z =>
              pairWord (pairWord (fstWord (fstWord z)) (unpackWord (0 : Fin 1) (sndWord (fstWord z))))
                (packWords (k := 0) Fin.elim0)) :=
            core_pair (core_pair (core_fst_of core_fst)
              (core_comp (core_unpackWord (0 : Fin 1)) (core_snd_of core_fst)))
              (core_const [])
          refine (core_comp V.core_accept harg).of_eq fun z => ?_
          have h0 : (fun i : Fin 0 => unpackWord i (packWords (k := 0) Fin.elim0)) = Fin.elim0 :=
            funext fun i => Fin.elim0 i
          simp only [fstWord_pairWord, sndWord_pairWord, h0] }
    refine ⟨A, rfl, ?_⟩
    rw [protocol_gap_iff_opt]
    have hprob : ∀ x : Word,
        optAccProbPub A x = (optAccCountPriv V x : ℚ) / (2 : ℚ) ^ (V.coinLen x) := by
      intro x
      unfold optAccCountPriv
      rw [optAccCount_k0]
      unfold optAccProbPub PublicAMProtocol.toFinGame PrivateIPProtocol.toFinGame
      change optAccProbPubFin (FinPublicAMGame.mk (k := 1) (m := V.coinLen x) (b := 0)
          (fun as _ => V.accept x (wordOfIdx (V.coinLen x) (as 0)) Fin.elim0)) = _
      rw [optAccProbPubFin_rep0]
      congr 2; congr 1; apply Finset.ext; intro a0
      rw [Finset.mem_filter, Finset.mem_filter]; dsimp only
      have h0 : (fun i : Fin 0 => wordOfIdx (V.repLen x) (Fin.elim0 i)) = Fin.elim0 :=
        funext fun i => Fin.elim0 i
      rw [h0]
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [hprob x]; exact hcomp x hx
    · rw [hprob x]; exact hsnd x hx

/-- Directed (or undirected) `n`-vertex Boolean adjacency matrix. -/
abbrev FinGraph (n : Nat) := Fin n → Fin n → Bool

/-- Applies a vertex permutation `π` to an `n`-vertex graph `G`. -/
def permGraph {n : Nat} (π : Equiv.Perm (Fin n)) (G : FinGraph n) : FinGraph n :=
  fun u v => G (π u) (π v)

/-- Two `n`-vertex graphs `G₀, G₁` are isomorphic iff some permutation `π` maps `G₀` to `G₁`. -/
def GraphIso {n : Nat} (G₀ G₁ : FinGraph n) : Prop :=
  ∃ π : Equiv.Perm (Fin n), permGraph π G₀ = G₁

/-- Number of permutations `π : Equiv.Perm (Fin n)` mapping `G` to `H`. -/
def isoFiberCard {n : Nat} (G H : FinGraph n) : Nat :=
  (Finset.univ.filter fun π : Equiv.Perm (Fin n) => permGraph π G = H).card

/-- Exact optimal-prover accepting-coin count for the `1`-round private-coin Graph Non-Isomorphism
(GNI) verifier on `(G₀, G₁)` over the `2 * n!` private coins `(b, π) : Bool × Equiv.Perm (Fin n)`:
the verifier sends `H = permGraph π (if b then G₁ else G₀)`, and the prover replies with a bit
`y : Bool` accepted iff `y = b`. -/
def gniOptAccCount {n : Nat} (G₀ G₁ : FinGraph n) : Nat :=
  ∑ H : FinGraph n, max (isoFiberCard G₀ H) (isoFiberCard G₁ H)

/-- Exact optimal-prover acceptance probability for the `1`-round private-coin GNI verifier. -/
def gniOptAccProb {n : Nat} (G₀ G₁ : FinGraph n) : ℚ :=
  (gniOptAccCount G₀ G₁ : ℚ) / ((2 * Fintype.card (Equiv.Perm (Fin n)) : Nat) : ℚ)

private theorem sum_isoFiberCard {n : Nat} (G : FinGraph n) :
    ∑ H : FinGraph n, isoFiberCard G H = Fintype.card (Equiv.Perm (Fin n)) := by
  unfold isoFiberCard
  rw [← Finset.card_biUnion]
  · have huniv : (Finset.univ.biUnion fun H : FinGraph n =>
        Finset.univ.filter fun π : Equiv.Perm (Fin n) => permGraph π G = H) = Finset.univ := by
      ext π; simp
    rw [huniv, Finset.card_univ]
  · intro H₁ _ H₂ _ hne
    refine Finset.disjoint_left.mpr fun π h1 h2 => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)

private theorem isoFiberCard_eq_of_iso {n : Nat} {G₀ G₁ : FinGraph n}
    (hiso : GraphIso G₀ G₁) (H : FinGraph n) :
    isoFiberCard G₀ H = isoFiberCard G₁ H := by
  obtain ⟨σ, rfl⟩ := hiso
  unfold isoFiberCard
  refine Finset.card_bij (fun π _ => σ⁻¹ * π) ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    funext u v
    have h := congrFun (congrFun hπ u) v
    simpa [permGraph, Equiv.Perm.mul_apply] using h
  · intro p1 _ p2 _ h
    have hmul := congrArg (σ * ·) h
    simpa [mul_assoc] using hmul
  · intro τ hτ
    refine ⟨σ * τ, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    funext u v
    have h := congrFun (congrFun hτ u) v
    simpa [permGraph, Equiv.Perm.mul_apply] using h

/-- **GNI Private-Coin Completeness (`100%`):**
If `G₀` and `G₁` are non-isomorphic, the `1`-round private-coin GNI verifier accepts with
exact optimal probability `1` (`2 * n!` out of `2 * n!` private coins). -/
theorem gniOptAccProb_nonIso {n : Nat} {G₀ G₁ : FinGraph n} (hnon : ¬GraphIso G₀ G₁) :
    gniOptAccProb G₀ G₁ = 1 := by
  have hcount : gniOptAccCount G₀ G₁ = 2 * Fintype.card (Equiv.Perm (Fin n)) := by
    unfold gniOptAccCount
    have hmax : ∀ H : FinGraph n,
        max (isoFiberCard G₀ H) (isoFiberCard G₁ H) = isoFiberCard G₀ H + isoFiberCard G₁ H := by
      intro H
      by_cases h0 : isoFiberCard G₀ H = 0
      · simp [h0]
      · have h1 : isoFiberCard G₁ H = 0 := by
          by_contra h1ne
          have hne0 : (Finset.univ.filter fun π : Equiv.Perm (Fin n) => permGraph π G₀ = H).Nonempty :=
            Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
          have hne1 : (Finset.univ.filter fun π : Equiv.Perm (Fin n) => permGraph π G₁ = H).Nonempty :=
            Finset.card_pos.mp (Nat.pos_of_ne_zero h1ne)
          obtain ⟨p0, hp0⟩ := hne0
          obtain ⟨p1, hp1⟩ := hne1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp0 hp1
          refine hnon ⟨p0 * p1⁻¹, ?_⟩
          funext u v
          have ha := congrFun (congrFun hp0 (p1⁻¹ u)) (p1⁻¹ v)
          have hb := congrFun (congrFun hp1 (p1⁻¹ u)) (p1⁻¹ v)
          simp only [permGraph, Equiv.Perm.mul_apply] at ha hb ⊢
          have hinv : ∀ w : Fin n, p1 (p1⁻¹ w) = w := fun w => p1.apply_symm_apply w
          rw [hinv u, hinv v] at hb
          rw [ha, ← hb]
        simp [h1]
    simp_rw [hmax, Finset.sum_add_distrib, sum_isoFiberCard]
    omega
  unfold gniOptAccProb
  rw [hcount]
  have hpos : (0 : ℚ) < ((2 * Fintype.card (Equiv.Perm (Fin n)) : Nat) : ℚ) := by
    have : 0 < Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_pos
    exact_mod_cast Nat.mul_pos (by decide) this
  exact div_self (ne_of_gt hpos)

/-- **GNI Private-Coin Soundness (`1 / 2`):**
If `G₀` and `G₁` are isomorphic, the `1`-round private-coin GNI verifier accepts with
exact optimal probability `1 / 2` (`n!` out of `2 * n!` private coins). -/
theorem gniOptAccProb_iso {n : Nat} {G₀ G₁ : FinGraph n} (hiso : GraphIso G₀ G₁) :
    gniOptAccProb G₀ G₁ = 1 / 2 := by
  have hcount : gniOptAccCount G₀ G₁ = Fintype.card (Equiv.Perm (Fin n)) := by
    unfold gniOptAccCount
    have hterm : ∀ H : FinGraph n,
        max (isoFiberCard G₀ H) (isoFiberCard G₁ H) = isoFiberCard G₀ H := fun H => by
      rw [isoFiberCard_eq_of_iso hiso H, max_self]
    simp_rw [hterm, sum_isoFiberCard]
  unfold gniOptAccProb
  rw [hcount]
  have hpos : (0 : ℚ) < (Fintype.card (Equiv.Perm (Fin n)) : ℚ) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
  push_cast
  field_simp [ne_of_gt hpos]

/-- **Two-Fold Parallel GNI Amplification (`(1, 1/4)` Gap in `1` Private-Coin Round):**
Repeating the `1`-round private-coin GNI check twice in parallel yields exact acceptance
probability `1 ≥ 2/3` on non-isomorphic pairs and `1/4 ≤ 1/3` on isomorphic pairs. -/
theorem gniOptAccProb_par2 {n : Nat} (G₀ G₁ : FinGraph n) :
    (¬GraphIso G₀ G₁ → (gniOptAccProb G₀ G₁) ^ 2 = 1 ∧ (2 / 3 : ℚ) ≤ (gniOptAccProb G₀ G₁) ^ 2) ∧
    (GraphIso G₀ G₁ → (gniOptAccProb G₀ G₁) ^ 2 = 1 / 4 ∧ (gniOptAccProb G₀ G₁) ^ 2 ≤ 1 / 3) := by
  refine ⟨fun hnon => ?_, fun hiso => ?_⟩
  · rw [gniOptAccProb_nonIso hnon]; norm_num
  · rw [gniOptAccProb_iso hiso]; norm_num

/-- **Sharpness Theorem 1 (`gs86_one_round_am_equals_np`):**
Degenerate `1`-round public-coin classes collapse to `NP` (`MerlinOnlyAM ↔ SATCertificate.InNP`)
and `BPP` (`ArthurOnlyAM ↔ PrivateIP 0`), whereas a single private-coin round already decides
Graph Non-Isomorphism with exact `(1, 1/2)` (and `2`-parallel `(1, 1/4)`) gap — explaining why
non-trivial `AM` (both public coins and prover reply) is required to simulate private coins. -/
theorem gs86_one_round_am_equals_np :
    (∀ L : Lang, MerlinOnlyAM L ↔ SATCertificate.InNP L) ∧
    (∀ L : Lang, ArthurOnlyAM L ↔ PrivateIP 0 L) ∧
    (∀ {n : Nat} (G₀ G₁ : FinGraph n),
      (¬GraphIso G₀ G₁ → gniOptAccProb G₀ G₁ = 1 ∧ (gniOptAccProb G₀ G₁) ^ 2 = 1) ∧
      (GraphIso G₀ G₁ → gniOptAccProb G₀ G₁ = 1 / 2 ∧ (gniOptAccProb G₀ G₁) ^ 2 = 1 / 4)) := by
  refine ⟨merlinOnlyAM_iff_inNP, arthurOnlyAM_iff_privateIP0, fun G₀ G₁ => ⟨fun hnon => ?_, fun hiso => ?_⟩⟩
  · have h := gniOptAccProb_nonIso hnon; rw [h]; norm_num
  · have h := gniOptAccProb_iso hiso; rw [h]; norm_num

/-! ## Section 2: Sharpness of Pairwise Independence Over `1`-Universal Hashing -/

/-- Exact hit probability `Pr_{i ← ι}[∃ x ∈ S, h i x = y]` for an arbitrary finite hash family
`h : ι → α → β`. -/
def familyHitProb {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β] [DecidableEq β]
    (h : ι → α → β) (S : Finset α) (y : β) : ℚ :=
  ((Finset.univ.filter fun i : ι => ∃ x ∈ S, h i x = y).card : ℚ) / (Fintype.card ι : ℚ)

/-- On any `PairwiseIndepHash`, `familyHitProb` agrees with `hashHitProb`. -/
theorem familyHitProb_pairwise_eq {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    [DecidableEq ι] [DecidableEq α] [DecidableEq β] [Nonempty ι] [Nonempty β]
    (H : PairwiseIndepHash ι α β) (S : Finset α) (y : β) :
    familyHitProb H.eval S y = hashHitProb H S y := by
  unfold familyHitProb hashHitProb
  congr 2

/-- A hash family `h : ι → α → β` is `1`-universal if each individual domain point `x` maps
uniformly to every bucket `y ∈ β` (without requiring pairwise independence on distinct pairs). -/
def OneUniversalHash {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β] [DecidableEq β]
    (h : ι → α → β) : Prop :=
  Nonempty ι ∧ Nonempty β ∧
  ∀ (x : α) (y : β),
    ((Finset.univ.filter fun i : ι => h i x = y).card : ℚ) / (Fintype.card ι : ℚ) =
      1 / (Fintype.card β : ℚ)

/-- Every `PairwiseIndepHash` family is in particular `1`-universal. -/
theorem PairwiseIndepHash.toOneUniversal {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    [DecidableEq ι] [DecidableEq α] [DecidableEq β] [Nonempty ι] [Nonempty β]
    (H : PairwiseIndepHash ι α β) : OneUniversalHash H.eval := by
  refine ⟨inferInstance, inferInstance, fun x y => ?_⟩
  have hu : ((Finset.univ.filter fun i : ι => H.eval i x = y).card : ℚ) * (Fintype.card β : ℚ) =
      (Fintype.card ι : ℚ) := by exact_mod_cast H.uniform x y
  have hι : (Fintype.card ι : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := ι)
  have hβ : (Fintype.card β : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := β)
  rw [div_eq_div_iff hι hβ, one_mul]
  exact hu

/-- The colliding constant-bucket hash family `h k x = k` mapping every element of `α` to the
same bucket `k ∈ Fin m`. -/
def constOneUnivHash (m : Nat) (α : Type) : Fin m → α → Fin m :=
  fun k _ => k

/-- **Sharpness Theorem 2 (`gs86_one_universal_insufficient`):**
For every `m ≥ 4`, every finite domain `α`, and every nonempty subset `S : Finset α`
(of arbitrarily large cardinality!), `constOneUnivHash m α` is `1`-universal yet hits any
target `y : Fin m` with probability strictly `1 / m ≤ 1 / 4 < 3 / 4` — proving that
`1`-universality cannot sustain the Goldwasser–Sipser set lower-bound completeness guarantee,
making pairwise independence (`2`-universality) sharp. -/
theorem gs86_one_universal_insufficient {α : Type} [Fintype α]
    (m : Nat) (hm : 4 ≤ m) (S : Finset α) (hS : S.Nonempty) (y : Fin m) :
    OneUniversalHash (constOneUnivHash m α) ∧
    familyHitProb (constOneUnivHash m α) S y = 1 / (m : ℚ) ∧
    familyHitProb (constOneUnivHash m α) S y ≤ 1 / 4 ∧
    familyHitProb (constOneUnivHash m α) S y < 3 / 4 := by
  have hm_pos : 0 < m := by omega
  have h1u : OneUniversalHash (constOneUnivHash m α) := by
    refine ⟨⟨⟨0, hm_pos⟩⟩, ⟨⟨0, hm_pos⟩⟩, fun _ y0 => ?_⟩
    have hfilt : (Finset.univ.filter fun i : Fin m => constOneUnivHash m α i ‹_› = y0) = {y0} := by
      apply Finset.ext; intro i
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp [constOneUnivHash]
    rw [hfilt, Finset.card_singleton, Fintype.card_fin]
    norm_num
  have hhit : familyHitProb (constOneUnivHash m α) S y = 1 / (m : ℚ) := by
    unfold familyHitProb
    have hfilt : (Finset.univ.filter fun i : Fin m => ∃ x ∈ S, constOneUnivHash m α i x = y) = {y} := by
      apply Finset.ext; intro i
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, constOneUnivHash]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl; obtain ⟨x0, hx0⟩ := hS; exact ⟨x0, hx0, rfl⟩
    rw [hfilt, Finset.card_singleton, Fintype.card_fin]
    norm_num
  have hm_q : (4 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hle : (1 : ℚ) / (m : ℚ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact ⟨h1u, hhit, hhit.le.trans hle, lt_of_le_of_lt (hhit.le.trans hle) (by norm_num)⟩

/-! ## Section 3: Necessity of Exponential Gap Amplification Before Bucketing -/

/-- **Sharpness Theorem 3 (`gs86_gap_amplification_necessary`):**
Quantitative justification for parallel amplification prior to Goldwasser–Sipser bucketing:
1. With unamplified `(2/3, 1/3)` (`2x` gap), even a single layer's `4 * (B + 1)` bucket-and-hash
   slack amplifies the `1/3` soundness error strictly above `1` (hence above `2/3`).
2. Across `k` layers with `B + 1` power-of-`2` buckets per layer, keeping the `k`-layer amplified
   soundness bound `(2 * (B + 1))^k * ε` below `1 / 3` forces initial soundness error
   `ε < 1 / (3 * (2 * (B + 1))^k)` and completeness-to-soundness ratio
   `c / ε > 3 * c * (2 * (B + 1))^k` (in particular `c / ε > 2 * (2 * (B + 1))^k` for `c ≥ 2/3`). -/
theorem gs86_gap_amplification_necessary :
    (∀ B : Nat, (1 : ℚ) < (1 / 3 : ℚ) * (4 * ((B + 1 : Nat) : ℚ)) ∧
      (2 / 3 : ℚ) < (1 / 3 : ℚ) * (4 * ((B + 1 : Nat) : ℚ))) ∧
    (∀ (k B : Nat) (c ε : ℚ), 0 < ε → (2 / 3 : ℚ) ≤ c →
      ((2 * ((B + 1 : Nat) : ℚ)) ^ k) * ε < 1 / 3 →
        ε < 1 / (3 * (2 * ((B + 1 : Nat) : ℚ)) ^ k) ∧
        2 * (2 * ((B + 1 : Nat) : ℚ)) ^ k < c / ε) := by
  constructor
  · intro B
    have hB1 : (1 : ℚ) ≤ ((B + 1 : Nat) : ℚ) := by exact_mod_cast Nat.succ_pos B
    constructor <;> linarith
  · intro k B c ε hε hc hlt
    have hpow_pos : (0 : ℚ) < (2 * ((B + 1 : Nat) : ℚ)) ^ k := by positivity
    have hε_lt : ε < 1 / (3 * (2 * ((B + 1 : Nat) : ℚ)) ^ k) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hratio : 2 * (2 * ((B + 1 : Nat) : ℚ)) ^ k < c / ε := by
      rw [lt_div_iff₀ hε]
      have h1 : 3 * ((2 * ((B + 1 : Nat) : ℚ)) ^ k * ε) < 1 := by linarith
      have h2 : 2 * ((2 * ((B + 1 : Nat) : ℚ)) ^ k * ε) < 2 / 3 := by linarith
      have h3 : (2 / 3 : ℚ) ≤ c := hc
      linarith
    exact ⟨hε_lt, hratio⟩

/-! ## Section 4: Executable `decide` Witnesses -/

/-- Executable `1`-round finite private-coin game over `Fin 4` coins (`m = 2`, `a = 1`, `b = 1`):
coins `0, 1` emit verifier message `0` (accepting on reply `1` for coin `0` and reply `1` for
coin `1`, giving `max(0, 2) = 2`), while coins `2, 3` emit verifier message `1` (coin `2` accepts
only reply `0` and coin `3` accepts only reply `1`, giving `max(1, 1) = 1`; total `optAccCount = 3`). -/
def witnessPrivGameFin4 : FinPrivateGame 1 2 1 1 where
  msg := fun _ r _ => if r.val < 2 then ⟨0, by decide⟩ else ⟨1, by decide⟩
  accept := fun r bs =>
    if r.val < 2 then decide (bs ⟨0, by decide⟩ = ⟨1, by decide⟩)
    else if r.val = 2 then decide (bs ⟨0, by decide⟩ = ⟨0, by decide⟩)
    else decide (bs ⟨0, by decide⟩ = ⟨1, by decide⟩)

/-- **Executable `decide` Witness 1 (`gs86_witness_zmod5_hash`):**
On the `ZMod 5` affine pairwise-independent hash family `(a, b) ↦ (x ↦ a * x + b)`,
the large set `S₅ = Finset.univ` (`|S₅| = 5`) hits target `0` on `21` of `25` keys
(`21 / 25 ≥ 3 / 4`), whereas the small set `S₁ = {0}` (`|S₁| = 1`) hits target `0` on
only `5` of `25` keys (`5 / 25 = 1 / 5 ≤ 1 / 4`). -/
theorem gs86_witness_zmod5_hash :
    let h : ZMod 5 × ZMod 5 → ZMod 5 → ZMod 5 := fun k x => k.1 * x + k.2
    let hitsLarge := (Finset.univ.filter fun k : ZMod 5 × ZMod 5 => ∃ x : ZMod 5, h k x = 0).card
    let hitsSmall := (Finset.univ.filter fun k : ZMod 5 × ZMod 5 => h k 0 = 0).card
    hitsLarge = 21 ∧ hitsSmall = 5 ∧ 4 * hitsLarge ≥ 3 * 25 ∧ 4 * hitsSmall ≤ 25 := by
  decide

/-- **Executable `decide` Witness 2 (`gs86_witness_optAccCount_fin4`):**
On `witnessPrivGameFin4`, `optAccCount` equals `3`, matching the exact layer decomposition
`∑_{msg ∈ Fin 2} max_{reply ∈ Fin 2} |accCoins(msg, reply)| = 2 + 1 = 3`. -/
theorem gs86_witness_optAccCount_fin4 :
    optAccCount witnessPrivGameFin4 = 3 ∧
    optAccCount witnessPrivGameFin4 =
      ∑ m0 : Fin 2, Finset.univ.sup (fun y0 : Fin 2 =>
        (accCoins witnessPrivGameFin4 rfl (snocPrefix (emptyPrefix 1 1) (m0, y0))).card) := by
  decide

/-- **Executable `decide` Witness 3 (`gs86_witness_pow2_bucket_4`):**
On a concrete `4`-bucket partition `n = ![1, 2, 3, 1]` with total weight
`N = ∑_b n_b * 2^b = 25`, bucket `b = 2` witnesses `2 * 4 * (n b * 2^b) = 96 ≥ 25`, and
for a concrete `4`-element weight table `f = ![1, 2, 5, 7]` the heaviest power-of-`2` bucket
satisfies the Goldwasser–Sipser pigeonhole bound `2 * 4 * |bucket b| * 2^b ≥ ∑ f`. -/
theorem gs86_witness_pow2_bucket_4 :
    let n : Fin 4 → Nat := ![1, 2, 3, 1]
    let N : Nat := ∑ b : Fin 4, n b * 2 ^ b.val
    (N = 25 ∧ ∃ b : Fin 4, 2 * 4 * (n b * 2 ^ b.val) ≥ N) ∧
    (let f : Fin 4 → Nat := ![1, 2, 5, 7]
     ∃ b : Fin 4,
       2 * 4 * ((Finset.univ.filter fun x : Fin 4 =>
         2 ^ b.val ≤ f x ∧ f x < 2 ^ (b.val + 1)).card * 2 ^ b.val) ≥ ∑ x : Fin 4, f x) := by
  decide

/-- **Executable `decide` Witness 4 (`gs86_witness_one_univ_fin4`):**
On `constOneUnivHash 4 (Fin 4)`, every individual element `x : Fin 4` hits every target
`y : Fin 4` on exactly `1` of `4` keys (`1`-universal), yet the `2`-element subset
`S = {0, 1}` still hits target `0` on only `1` of `4` keys (`1 / 4 < 3 / 4`). -/
theorem gs86_witness_one_univ_fin4 :
    (∀ (x y : Fin 4),
      (Finset.univ.filter fun k : Fin 4 => constOneUnivHash 4 (Fin 4) k x = y).card = 1) ∧
    (Finset.univ.filter fun k : Fin 4 =>
      ∃ x ∈ ({(0 : Fin 4), 1} : Finset (Fin 4)), constOneUnivHash 4 (Fin 4) k x = 0).card = 1 ∧
    4 * 1 < 3 * 4 := by
  decide

/-- Concrete `2`-vertex empty graph (`0` edges). -/
def gniEmpty2 : FinGraph 2 := fun _ _ => false

/-- Concrete `2`-vertex graph with the single directed edge `(0, 1)`. -/
def gniEdge01 : FinGraph 2 := fun u v => decide (u = 0 ∧ v = 1)

/-- Concrete `2`-vertex graph with the single directed edge `(1, 0)` (isomorphic to `gniEdge01`). -/
def gniEdge10 : FinGraph 2 := fun u v => decide (u = 1 ∧ v = 0)

/-- **Executable `decide` Witness 5 (`gs86_witness_gni_2vertex`):**
On `2`-vertex graphs (`2 * 2! = 4` private coins), the non-isomorphic pair
`(gniEmpty2, gniEdge01)` achieves `gniOptAccCount = 4` (`100%`), whereas the isomorphic pair
`(gniEdge01, gniEdge10)` achieves `gniOptAccCount = 2` (`50%`). -/
theorem gs86_witness_gni_2vertex :
    gniOptAccCount gniEmpty2 gniEdge01 = 4 ∧
    gniOptAccCount gniEdge01 gniEdge10 = 2 ∧
    2 * Fintype.card (Equiv.Perm (Fin 2)) = 4 := by
  decide

end PNP.GS86SharpnessAndWitnessTheorem
