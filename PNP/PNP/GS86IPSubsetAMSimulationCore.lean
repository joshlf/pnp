/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.GS86PrivateAndPublicCoinIPCore

/-!
# Goldwasser–Sipser (1986) Simulation: `IP[k] ⊆ AM[k + 2]`, `AM[k] ⊆ IP[k]`, and `IP[O(1)] = AM`

This module proves the flagship theorems of Shafi Goldwasser and Michael Sipser,
*"Private coins versus public coins in interactive proof systems"*,
*Proceedings of the Eighteenth Annual ACM Symposium on Theory of Computing (STOC '86)*,
pp. 59–68, 1986 (`doi:10.1145/12130.12137`), together with the constant-round Arthur–Merlin
collapse `AM[O(1)] = AM` (Babai–Moran 1988).

## Main Results

1. **Exact Rational MGF Parallel Majority Amplification (`Section 1`):**
   - Fixed-width block concatenation bijection `splitIdx : Fin (2 ^ (t * w)) ≃ (Fin t → Fin (2 ^ w))`.
   - Exact product factorization `optWeightedRem_prod` of weighted Bellman counts across `t` parallel
     copies of any `k`-round private-coin game, yielding pure-`ℚ` exponential amplification from
     `(2/3, 1/3)` to `(1 - (8/9)^u, (8/9)^u)` (`parMajFinGame_complete`, `parMajFinGame_sound`)
     even against arbitrarily correlated adaptive provers, together with certified `CorePolyTimeFn`
     protocol amplification (`PrivateIPProtocol.amplify`).
2. **Power-of-`2` Bucketing & Round-by-Round Pairwise-Independent Simulation (`Section 2`):**
   - Heaviest power-of-`2` bucket selection (`exists_heaviest_pow2_bucket`) and Markov heavy-message
     counting bound (`card_heavy_msgs_le`).
   - Concrete `(k + 2)`-round public-coin simulator `gs86SimFinGame` using `s`-fold parallel `GF(2)`
     set lower-bound hashing at each verifier-message layer and at the leaf witness set
     `AccCoins(V, x, tr_k)`, proving exact completeness `≥ 1 - (k + 1) / 2^s` and exact inductive
     soundness `≤ k / (4 (k + 1)) + s * F^k * ρ_0` for arbitrary `k : Nat`
     (`gs86_poly_round_simulation_game`).
3. **Flagship Theorem 1 (`gs86_private_ip_subset_public_am`, `Section 3`):**
   - Certified `CorePolyTimeFn` compilation of `gs86SimProtocol` proving
     `PrivateIP k L → PublicAM (k + 2) L` for every `k : Nat` and every language `L`.
4. **Flagship Theorem 2 (`gs86_public_subset_private_and_const_round_eq`, `Section 4`):**
   - Exact trivial embedding `publicAM_subset_privateIP : PublicAM k L → PrivateIP k L` for every
     `k : Nat`.
   - Certified `CorePolyTimeFn` Babai–Moran round-collapse step
     `publicAM_collapse_step : PublicAM (d + 2) L → PublicAM (d + 1) L` and
     `publicAM_collapse_to_am1 : PublicAM (d + 1) L → PublicAM 1 L`.
   - Unified constant-round equivalence `PrivateIP (k + 1) L ↔ PublicAM 1 L` (`IP[O(1)] = AM[O(1)] = AM`),
     plus explicit instantiations `IP[2] ⊆ AM[4]` and `IP[1] ⊆ AM[2]`.
-/

set_option autoImplicit false

namespace PNP.GS86IPSubsetAMSimulationCore

open scoped BigOperators
open PNP.HeytingRefutationLattice
  (pairWord fstWord sndWord pairWord_length fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge
  (CorePolyTimeFn core_id core_const core_consBit_of core_tailW_of core_isNil_of
    core_fst core_snd core_comp core_fst_of core_snd_of core_pair core_append
    core_iteBool)
open PNP.ImpagliazzoFiveWorldsCore
  (gf2Hash gf2Hash_length core_gf2Hash core_boundedIndexFold
    unaryLe unaryLe_eq core_unaryLe)
open PNP.BogdanovTrevisanAMDerandCore
  (btUnaryMul btUnaryMul_len core_btUnaryMul core_andBit core_orBit core_notBit core_eqBit)
open PNP.GS86PrivateAndPublicCoinIPCore

/-! ## Section 1: Certified Parallel Majority Amplification -/

/-- `CorePolyTimeFn` closure for slicing `i` consecutive blocks of length `w` from a tuple of words
and advancing their remaining tails. -/
private theorem core_peelReplies :
    ∀ {m : Nat} {bFn : Word → Word},
      CorePolyTimeFn bFn →
      CorePolyTimeFn (fun p =>
        packWords (fun l : Fin m => (unpackWord l (sndWord p)).take (bFn (fstWord p)).length)) ∧
      CorePolyTimeFn (fun p =>
        packWords (fun l : Fin m => (unpackWord l (sndWord p)).drop (bFn (fstWord p)).length))
  | 0, _, _ => ⟨core_const [], core_const []⟩
  | _ + 1, _, hb =>
      ⟨core_packWords fun l =>
          core_takeLen (core_comp hb core_fst) (core_comp (core_unpackWord l) core_snd),
       core_packWords fun l =>
          core_dropLen (core_comp hb core_fst) (core_comp (core_unpackWord l) core_snd)⟩

private theorem drop_drop_mul (w : Word) (step : Nat) :
    ∀ n : Nat, (w.drop (n * step)).drop step = w.drop ((n + 1) * step) := by
  intro n
  rw [List.drop_drop, Nat.succ_mul]

private theorem range_eq_map_finRange : ∀ N : Nat, List.range N = (List.finRange N).map Fin.val
  | 0 => rfl
  | N + 1 => by
      rw [List.finRange_succ, List.map_cons, List.map_map, Fin.val_zero,
        List.range_succ_eq_map (n := N), range_eq_map_finRange N, List.map_map]
      rfl

private theorem range_filter_length_eq_card (N : Nat) (p : Nat → Bool) :
    ((List.range N).filter p).length = (Finset.univ.filter fun c : Fin N => p c.val = true).card := by
  rw [range_eq_map_finRange N, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
  congr 1; ext c; simp [Function.comp_def]

private theorem packWords_length_le :
    ∀ {n : Nat} (ws : Fin n → Word) (B : Nat),
      (∀ l, (ws l).length ≤ B) → (packWords ws).length ≤ n * (2 * B + 1)
  | 0, _, _, _ => by simp [packWords]
  | n + 1, ws, B, hB => by
      simp only [packWords, pairWord_length]
      have h0 := hB 0
      have h1 := packWords_length_le (fun l => ws l.succ) B (fun l => hB l.succ)
      have hmul : (n + 1) * (2 * B + 1) = n * (2 * B + 1) + (2 * B + 1) := Nat.succ_mul _ _
      omega

private theorem unpackWord_length_le :
    ∀ {n : Nat} (l : Fin n) (w : Word), (unpackWord l w).length ≤ w.length
  | 0, l, _ => Fin.elim0 l
  | _ + 1, l, w =>
      Fin.cases (HeytingRefutationLattice.fstWord_length_le w)
        (fun l' => (unpackWord_length_le l' (sndWord w)).trans
          (HeytingRefutationLattice.sndWord_length_le w)) l

private theorem flatMap_length_le (ls : List Nat) (f : Nat → Word) (B : Nat)
    (hf : ∀ c ∈ ls, (f c).length ≤ B) : (ls.flatMap f).length ≤ ls.length * B := by
  induction ls with
  | nil => simp
  | cons a as ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have h1 := hf a List.mem_cons_self
      have h2 := ih fun c hc => hf c (List.mem_cons_of_mem a hc)
      omega

private theorem foldl_range_inv {α : Type} (step : Nat → α → α) (P : Nat → α → Prop) (init : α)
    (h0 : P 0 init) (hstep : ∀ j st, P j st → P (j + 1) (step j st)) :
    ∀ n, P n ((List.range n).foldl (fun st j => step j st) init) := fun n => by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact hstep n _ ih

/-- Certified `CorePolyTimeFn` parallel majority amplification of a `PrivateIPProtocol k` by
`2 * uPoly(|x|)` parallel copies with majority threshold `uPoly(|x|)`. -/
def amplifyPriv {k : Nat} (V : PrivateIPProtocol k) (uPoly : PolyExpr) :
    PrivateIPProtocol k where
  coinPoly := .mul (.mul (.const 2) uPoly) V.coinPoly
  msgPoly := .mul (.mul (.const 2) uPoly) V.msgPoly
  repPoly := .mul (.mul (.const 2) uPoly) V.repPoly
  nextMsg := fun i x r bs =>
    joinBlocks (t := 2 * uPoly.eval x.length) fun c =>
      V.nextMsg i x (splitBlock (V.coinLen x) r c.val) (fun l => splitBlock (V.repLen x) (bs l) c.val)
  accept := fun x r bs =>
    let u := uPoly.eval x.length
    decide (u ≤
      (Finset.univ.filter fun c : Fin (2 * u) =>
        V.accept x (splitBlock (V.coinLen x) r c.val)
          (fun i => splitBlock (V.repLen x) (bs i) c.val) = true).card)
  core_nextMsg := fun i => by
    let xFn : Word → Word := fun z => fstWord (fstWord z)
    let rFn : Word → Word := fun z => sndWord (fstWord z)
    let bsFn : Word → Word := fun z => sndWord z
    let tFn : Word → Word := fun z => List.replicate (2 * uPoly.eval (xFn z).length) true
    let mFn : Word → Word := fun z => List.replicate (V.coinPoly.eval (xFn z).length) true
    let bFn : Word → Word := fun z => List.replicate (V.repPoly.eval (xFn z).length) true
    have hx : CorePolyTimeFn xFn := core_fst_of core_fst
    have hr : CorePolyTimeFn rFn := core_snd_of core_fst
    have hbs : CorePolyTimeFn bsFn := core_snd
    have ht : CorePolyTimeFn tFn := core_polyExpr_unary (.mul (.const 2) uPoly) hx
    have hm : CorePolyTimeFn mFn := core_polyExpr_unary V.coinPoly hx
    have hb : CorePolyTimeFn bFn := core_polyExpr_unary V.repPoly hx
    obtain ⟨hpeel_take, hpeel_drop⟩ := core_peelReplies (m := i.val) hb
    let stepFn : Word → Word → Word → Word := fun z _ st =>
      let curR := (fstWord (fstWord st)).take (mFn z).length
      let curBs := packWords (fun l : Fin i.val => (unpackWord l (sndWord (fstWord st))).take (bFn z).length)
      let nxtR := (fstWord (fstWord st)).drop (mFn z).length
      let nxtBs := packWords (fun l : Fin i.val => (unpackWord l (sndWord (fstWord st))).drop (bFn z).length)
      pairWord (pairWord nxtR nxtBs) (sndWord st ++ V.nextMsg i (xFn z) curR (fun l => unpackWord l curBs))
    have hstep : CorePolyTimeFn (fun p =>
        stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
      have hz := core_fst; have hst := core_snd_of core_snd
      have hremR := core_fst_of (core_fst_of hst); have hremBs := core_snd_of (core_fst_of hst)
      have hmsg := core_comp (V.core_nextMsg i)
        (core_pair (core_pair (core_comp hx hz) (core_takeLen (core_comp hm hz) hremR))
          (core_comp hpeel_take (core_pair hz hremBs)))
      refine (core_pair (core_pair (core_dropLen (core_comp hm hz) hremR)
        (core_comp hpeel_drop (core_pair hz hremBs))) (core_append (core_snd_of hst) hmsg)).of_eq fun p => ?_
      dsimp only [stepFn]; simp only [fstWord_pairWord, sndWord_pairWord]
    obtain ⟨wmsg⟩ := V.core_nextMsg i
    obtain ⟨cT, dT, hTBd⟩ := (PolyExpr.mul (.const 2) uPoly).exists_monomial_bound
    let stOf : Word → Nat → Word := fun z j =>
      pairWord
        (pairWord ((rFn z).drop (j * (mFn z).length))
          (packWords (fun l : Fin i.val => (unpackWord l (bsFn z)).drop (j * (bFn z).length))))
        ((List.range j).flatMap fun c =>
          V.nextMsg i (xFn z) (splitBlock (mFn z).length (rFn z) c)
            (fun l => splitBlock (bFn z).length (unpackWord l (bsFn z)) c))
    have hstep_eq : ∀ z j, stepFn z (List.replicate j true) (stOf z j) = stOf z (j + 1) := by
      intro z j
      dsimp only [stepFn, stOf]
      rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord, drop_drop_mul]
      have hdropBs : (fun l : Fin i.val => (unpackWord l (packWords fun l' : Fin i.val =>
          (unpackWord l' (bsFn z)).drop (j * (bFn z).length))).drop (bFn z).length) =
          (fun l : Fin i.val => (unpackWord l (bsFn z)).drop ((j + 1) * (bFn z).length)) := by
        funext l; rw [unpackWord_packWords, drop_drop_mul]
      have hcurBs : (fun l : Fin i.val => unpackWord l (packWords fun l' : Fin i.val =>
          (unpackWord l' (packWords fun l'' : Fin i.val =>
            (unpackWord l'' (bsFn z)).drop (j * (bFn z).length))).take (bFn z).length)) =
          (fun l : Fin i.val => splitBlock (bFn z).length (unpackWord l (bsFn z)) j) := by
        funext l; simp only [unpackWord_packWords, splitBlock]
      rw [hdropBs, hcurBs, List.range_succ, List.flatMap_append, List.flatMap_singleton]; rfl
    let Inv : Word → Nat → Word → Prop := fun z j st => j ≤ (tFn z).length ∧ st = stOf z j
    have hfold := core_boundedIndexFold (budgetFn := tFn)
      (initFn := fun z => pairWord (pairWord (rFn z) (packWords (fun l : Fin i.val => unpackWord l (bsFn z)))) [])
      (stepFn := stepFn) ht
      (core_pair (core_pair hr (core_packWords fun l => core_comp (core_unpackWord l) hbs)) (core_const []))
      hstep Inv ((10 + 4 * i.val) + cT * (wmsg.coeff * (8 + 2 * i.val) ^ wmsg.deg + 1) + 10)
      (dT + wmsg.deg + 1)
      (fun z => ⟨Nat.zero_le _, by simp [stOf]⟩)
      (fun z j st hj ⟨_, hst⟩ => ⟨hj, by rw [hst]; exact hstep_eq z j⟩)
      (fun z j st ⟨hj, hst⟩ => by
        rw [hst]; dsimp only [stOf]; rw [pairWord_length, pairWord_length]
        have hx_le : (xFn z).length ≤ z.length :=
          (HeytingRefutationLattice.fstWord_length_le _).trans (HeytingRefutationLattice.fstWord_length_le z)
        have hr_le : (rFn z).length ≤ z.length :=
          (HeytingRefutationLattice.sndWord_length_le _).trans (HeytingRefutationLattice.fstWord_length_le z)
        have hbs_le : ∀ l : Fin i.val, (unpackWord l (bsFn z)).length ≤ z.length :=
          fun l => (unpackWord_length_le l _).trans (HeytingRefutationLattice.sndWord_length_le z)
        have hremR_le : ((rFn z).drop (j * (mFn z).length)).length ≤ z.length :=
          (List.length_drop ..).le.trans ((Nat.sub_le ..).trans hr_le)
        have hremBs_le : (packWords (fun l : Fin i.val =>
            (unpackWord l (bsFn z)).drop (j * (bFn z).length))).length ≤ i.val * (2 * z.length + 1) :=
          packWords_length_le _ z.length fun l => (List.length_drop ..).le.trans ((Nat.sub_le ..).trans (hbs_le l))
        have hchunk_le : ∀ c : Nat,
            (V.nextMsg i (xFn z) (splitBlock (mFn z).length (rFn z) c)
              (fun l => splitBlock (bFn z).length (unpackWord l (bsFn z)) c)).length ≤
            wmsg.coeff * ((8 + 2 * i.val) * (z.length + 1)) ^ wmsg.deg := by
          intro c
          let arg := pairWord (pairWord (xFn z) (splitBlock (mFn z).length (rFn z) c))
            (packWords (fun l : Fin i.val => splitBlock (bFn z).length (unpackWord l (bsFn z)) c))
          have heq_call : V.nextMsg i (xFn z) (splitBlock (mFn z).length (rFn z) c)
              (fun l => splitBlock (bFn z).length (unpackWord l (bsFn z)) c) =
              V.nextMsg i (fstWord (fstWord arg)) (sndWord (fstWord arg)) (fun l => unpackWord l (sndWord arg)) := by
            simp [arg, fstWord_pairWord, sndWord_pairWord, unpackWord_packWords]
          rw [heq_call]
          have harg_le : arg.length + 1 ≤ (8 + 2 * i.val) * (z.length + 1) := by
            dsimp only [arg]; rw [pairWord_length, pairWord_length]
            have hrc : (splitBlock (mFn z).length (rFn z) c).length ≤ z.length :=
              (List.length_take ..).le.trans ((Nat.min_le_right ..).trans
                ((List.length_drop ..).le.trans ((Nat.sub_le ..).trans hr_le)))
            have hp_le := packWords_length_le
              (fun l : Fin i.val => splitBlock (bFn z).length (unpackWord l (bsFn z)) c) z.length fun l =>
                (List.length_take ..).le.trans ((Nat.min_le_right ..).trans
                  ((List.length_drop ..).le.trans ((Nat.sub_le ..).trans (hbs_le l))))
            have h1 : i.val * (2 * z.length + 1) ≤ 2 * i.val * (z.length + 1) := by nlinarith
            nlinarith
          exact (wmsg.toPolyWitness.len_le arg).trans
            (Nat.mul_le_mul_left wmsg.coeff (Nat.pow_le_pow_left harg_le _))
        have hflat_le := flatMap_length_le (List.range j) _ _ fun c _ => hchunk_le c
        rw [List.length_range] at hflat_le
        have hj_le : j ≤ cT * (z.length + 1) ^ dT := by
          have h1 : (tFn z).length = (PolyExpr.mul (.const 2) uPoly).eval (xFn z).length := by
            simp [tFn, PolyExpr.eval]
          rw [h1] at hj
          exact hj.trans ((hTBd (xFn z).length).trans
            (Nat.mul_le_mul_left cT (Nat.pow_le_pow_left (Nat.succ_le_succ hx_le) dT)))
        set N := z.length + 1; set D := dT + wmsg.deg + 1
        have hN1 : N ≤ N ^ D := Nat.le_self_pow (by omega) N
        have hpow_comb : N ^ dT * N ^ wmsg.deg ≤ N ^ D := by
          rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
        have hflat_bd : ((List.range j).flatMap fun c =>
            V.nextMsg i (xFn z) (splitBlock (mFn z).length (rFn z) c)
              (fun l => splitBlock (bFn z).length (unpackWord l (bsFn z)) c)).length ≤
            cT * (wmsg.coeff * (8 + 2 * i.val) ^ wmsg.deg + 1) * N ^ D := by
          calc
            _ ≤ (cT * N ^ dT) * (wmsg.coeff * ((8 + 2 * i.val) * N) ^ wmsg.deg) :=
                  hflat_le.trans (Nat.mul_le_mul_right _ hj_le)
            _ = cT * (wmsg.coeff * (8 + 2 * i.val) ^ wmsg.deg) * (N ^ dT * N ^ wmsg.deg) := by
                  rw [Nat.mul_pow]; ring
            _ ≤ cT * (wmsg.coeff * (8 + 2 * i.val) ^ wmsg.deg + 1) * N ^ D :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left cT (Nat.le_succ _)) hpow_comb
        have hpref_bd : 2 * (2 * ((rFn z).drop (j * (mFn z).length)).length +
            (packWords (fun l : Fin i.val => (unpackWord l (bsFn z)).drop (j * (bFn z).length))).length + 1) + 1 ≤
            (10 + 4 * i.val) * N ^ D := by
          have hNdef : N = z.length + 1 := rfl
          have h1 : i.val * (2 * z.length + 1) ≤ 2 * i.val * N := by rw [hNdef]; nlinarith
          have h2 : 2 * (2 * ((rFn z).drop (j * (mFn z).length)).length +
              (packWords (fun l : Fin i.val =>
                (unpackWord l (bsFn z)).drop (j * (bFn z).length))).length + 1) + 1 ≤
              (10 + 4 * i.val) * N := by
            have : 4 * z.length + 3 ≤ 10 * N := by omega
            linarith
          exact h2.trans (Nat.mul_le_mul_left _ hN1)
        have hfinal : (10 + 4 * i.val) * N ^ D +
            cT * (wmsg.coeff * (8 + 2 * i.val) ^ wmsg.deg + 1) * N ^ D ≤
            ((10 + 4 * i.val) + cT * (wmsg.coeff * (8 + 2 * i.val) ^ wmsg.deg + 1) + 10) * N ^ D := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
        omega)
    refine (core_snd_of hfold).of_eq fun z => ?_
    have hinv_n := foldl_range_inv (fun k st => stepFn z (List.replicate k true) st)
      (fun n st => st = stOf z n)
      (pairWord (pairWord (rFn z) (packWords fun l : Fin i.val => unpackWord l (bsFn z))) [])
      (by simp [stOf]) (fun j _ h => by rw [h]; exact hstep_eq z j) (tFn z).length
    rw [hinv_n]; dsimp only [stOf]; rw [sndWord_pairWord]
    simp only [tFn, mFn, bFn, List.length_replicate, joinBlocks, PrivateIPProtocol.coinLen,
      PrivateIPProtocol.repLen]
    rw [range_eq_map_finRange, List.flatMap_map]
  nextMsg_len := fun i x r bs hr hbs => by
    refine joinBlocks_length _ fun c => ?_
    exact V.nextMsg_len i x _ _
      (splitBlock_length r (by simpa [PolyExpr.eval, PrivateIPProtocol.coinLen] using hr) c)
      (fun l => splitBlock_length (bs l) (by simpa [PolyExpr.eval, PrivateIPProtocol.repLen] using hbs l) c)
  core_accept := by
    let xFn : Word → Word := fun z => fstWord (fstWord z)
    let rFn : Word → Word := fun z => sndWord (fstWord z)
    let bsFn : Word → Word := fun z => sndWord z
    let uFn : Word → Word := fun z => List.replicate (uPoly.eval (xFn z).length) true
    let tFn : Word → Word := fun z => List.replicate (2 * uPoly.eval (xFn z).length) true
    let mFn : Word → Word := fun z => List.replicate (V.coinPoly.eval (xFn z).length) true
    let bFn : Word → Word := fun z => List.replicate (V.repPoly.eval (xFn z).length) true
    have hx : CorePolyTimeFn xFn := core_fst_of core_fst
    have hr : CorePolyTimeFn rFn := core_snd_of core_fst
    have hbs : CorePolyTimeFn bsFn := core_snd
    have hu : CorePolyTimeFn uFn := core_polyExpr_unary uPoly hx
    have ht : CorePolyTimeFn tFn := core_polyExpr_unary (.mul (.const 2) uPoly) hx
    have hm : CorePolyTimeFn mFn := core_polyExpr_unary V.coinPoly hx
    have hb : CorePolyTimeFn bFn := core_polyExpr_unary V.repPoly hx
    obtain ⟨hpeel_take, hpeel_drop⟩ := core_peelReplies (m := k) hb
    let stepFn : Word → Word → Word → Word := fun z _ st =>
      let curR := (fstWord (fstWord st)).take (mFn z).length
      let curBs := packWords (fun i : Fin k => (unpackWord i (sndWord (fstWord st))).take (bFn z).length)
      let nxtR := (fstWord (fstWord st)).drop (mFn z).length
      let nxtBs := packWords (fun i : Fin k => (unpackWord i (sndWord (fstWord st))).drop (bFn z).length)
      pairWord (pairWord nxtR nxtBs)
        (if V.accept (xFn z) curR (fun i => unpackWord i curBs) then true :: sndWord st else sndWord st)
    have hstep : CorePolyTimeFn (fun p =>
        stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
      have hz := core_fst; have hst := core_snd_of core_snd
      have hremR := core_fst_of (core_fst_of hst); have hremBs := core_snd_of (core_fst_of hst)
      have hcnt := core_snd_of hst
      have hok := core_comp V.core_accept
        (core_pair (core_pair (core_comp hx hz) (core_takeLen (core_comp hm hz) hremR))
          (core_comp hpeel_take (core_pair hz hremBs)))
      refine (core_pair (core_pair (core_dropLen (core_comp hm hz) hremR)
        (core_comp hpeel_drop (core_pair hz hremBs)))
        (core_iteBool hok (core_consBit_of hcnt true) hcnt)).of_eq fun p => ?_
      dsimp only [stepFn]; simp only [fstWord_pairWord, sndWord_pairWord]
    obtain ⟨cT, dT, hTBd⟩ := (PolyExpr.mul (.const 2) uPoly).exists_monomial_bound
    let stOf : Word → Nat → Word := fun z j =>
      pairWord
        (pairWord ((rFn z).drop (j * (mFn z).length))
          (packWords (fun i : Fin k => (unpackWord i (bsFn z)).drop (j * (bFn z).length))))
        (List.replicate ((List.range j).filter fun c =>
          V.accept (xFn z) (splitBlock (mFn z).length (rFn z) c)
            (fun i => splitBlock (bFn z).length (unpackWord i (bsFn z)) c)).length true)
    have hstep_eq : ∀ z j, stepFn z (List.replicate j true) (stOf z j) = stOf z (j + 1) := by
      intro z j
      dsimp only [stepFn, stOf]
      rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord, drop_drop_mul]
      have hdropBs : (fun i : Fin k => (unpackWord i (packWords fun l' : Fin k =>
          (unpackWord l' (bsFn z)).drop (j * (bFn z).length))).drop (bFn z).length) =
          (fun i : Fin k => (unpackWord i (bsFn z)).drop ((j + 1) * (bFn z).length)) := by
        funext i; rw [unpackWord_packWords, drop_drop_mul]
      have hcurBs : (fun i : Fin k => unpackWord i (packWords fun l' : Fin k =>
          (unpackWord l' (packWords fun l'' : Fin k =>
            (unpackWord l'' (bsFn z)).drop (j * (bFn z).length))).take (bFn z).length)) =
          (fun i : Fin k => splitBlock (bFn z).length (unpackWord i (bsFn z)) j) := by
        funext i; simp only [unpackWord_packWords, splitBlock]
      rw [hdropBs, hcurBs, List.range_succ, List.filter_append, List.length_append]
      change pairWord _ (if V.accept (xFn z) (splitBlock (mFn z).length (rFn z) j)
          (fun i => splitBlock (bFn z).length (unpackWord i (bsFn z)) j) = true then _ else _) = _
      cases hok : V.accept (xFn z) (splitBlock (mFn z).length (rFn z) j)
          (fun i => splitBlock (bFn z).length (unpackWord i (bsFn z)) j) <;>
        simp [hok, List.replicate_succ]
    let Inv : Word → Nat → Word → Prop := fun z j st => j ≤ (tFn z).length ∧ st = stOf z j
    have hfold := core_boundedIndexFold (budgetFn := tFn)
      (initFn := fun z => pairWord (pairWord (rFn z) (packWords (fun i : Fin k => unpackWord i (bsFn z)))) [])
      (stepFn := stepFn) ht
      (core_pair (core_pair hr (core_packWords fun i => core_comp (core_unpackWord i) hbs)) (core_const []))
      hstep Inv (10 + 4 * k + cT + 2) (max 1 dT)
      (fun z => ⟨Nat.zero_le _, by simp [stOf]⟩)
      (fun z j st hj ⟨_, hst⟩ => ⟨hj, by rw [hst]; exact hstep_eq z j⟩)
      (fun z j st ⟨hj, hst⟩ => by
        rw [hst]; dsimp only [stOf]; rw [pairWord_length, pairWord_length]
        have hx_le : (xFn z).length ≤ z.length :=
          (HeytingRefutationLattice.fstWord_length_le _).trans (HeytingRefutationLattice.fstWord_length_le z)
        have hremR_le : ((rFn z).drop (j * (mFn z).length)).length ≤ z.length :=
          (List.length_drop ..).le.trans ((Nat.sub_le ..).trans
            ((HeytingRefutationLattice.sndWord_length_le _).trans (HeytingRefutationLattice.fstWord_length_le z)))
        have hremBs_le : (packWords (fun i : Fin k =>
            (unpackWord i (bsFn z)).drop (j * (bFn z).length))).length ≤ k * (2 * z.length + 1) :=
          packWords_length_le _ z.length fun i => (List.length_drop ..).le.trans
            ((Nat.sub_le ..).trans ((unpackWord_length_le i _).trans
              (HeytingRefutationLattice.sndWord_length_le z)))
        have hcnt_le : (List.replicate ((List.range j).filter fun c =>
            V.accept (xFn z) (splitBlock (mFn z).length (rFn z) c)
              (fun i => splitBlock (bFn z).length (unpackWord i (bsFn z)) c)).length true).length ≤ j := by
          rw [List.length_replicate]; exact (List.length_filter_le _ _).trans (by rw [List.length_range])
        have hj_le : j ≤ cT * (z.length + 1) ^ dT := by
          have h1 : (tFn z).length = (PolyExpr.mul (.const 2) uPoly).eval (xFn z).length := by
            simp [tFn, PolyExpr.eval]
          rw [h1] at hj
          exact hj.trans ((hTBd (xFn z).length).trans
            (Nat.mul_le_mul_left cT (Nat.pow_le_pow_left (Nat.succ_le_succ hx_le) dT)))
        set N := z.length + 1
        have hNdef : N = z.length + 1 := rfl
        have hN1 : N ≤ N ^ max 1 dT := Nat.le_self_pow (by omega) N
        have hNd : N ^ dT ≤ N ^ max 1 dT := Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right 1 dT)
        have h1 : k * (2 * z.length + 1) ≤ 2 * k * N := by rw [hNdef]; nlinarith
        have h2 : 2 * (2 * ((rFn z).drop (j * (mFn z).length)).length +
            (packWords (fun i : Fin k => (unpackWord i (bsFn z)).drop (j * (bFn z).length))).length + 1) + 1 ≤
            (10 + 4 * k) * N := by
          have : 4 * z.length + 3 ≤ 10 * N := by omega
          linarith
        have h3 := h2.trans (Nat.mul_le_mul_left _ hN1)
        have h4 : j ≤ cT * N ^ max 1 dT := hj_le.trans (Nat.mul_le_mul_left cT hNd)
        have h5 : (10 + 4 * k) * N ^ max 1 dT + cT * N ^ max 1 dT ≤
            (10 + 4 * k + cT + 2) * N ^ max 1 dT := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
        omega)
    refine (core_unaryLe hu (core_snd_of hfold)).of_eq fun z => ?_
    have hinv_n := foldl_range_inv (fun k st => stepFn z (List.replicate k true) st)
      (fun n st => st = stOf z n)
      (pairWord (pairWord (rFn z) (packWords fun i : Fin k => unpackWord i (bsFn z))) [])
      (by simp [stOf]) (fun j _ h => by rw [h]; exact hstep_eq z j) (tFn z).length
    rw [hinv_n]; dsimp only [stOf]
    rw [sndWord_pairWord, unaryLe_eq, List.length_replicate, List.length_replicate]
    simp only [xFn, rFn, bsFn, tFn, mFn, bFn, List.length_replicate,
      PrivateIPProtocol.coinLen, PrivateIPProtocol.repLen]
    rw [range_filter_length_eq_card]; rfl

/-- On every input `x`, `(amplifyPriv V uPoly).toFinGame x` is identical to
`parMajFinGame (V.toFinGame x) (uPoly.eval x.length)`. -/
theorem amplifyPriv_toFinGame {k : Nat} (V : PrivateIPProtocol k)
    (uPoly : PolyExpr) (x : Word) :
    (amplifyPriv V uPoly).toFinGame x = parMajFinGame (V.toFinGame x) (uPoly.eval x.length) := by
  cases V with
  | mk coinPoly msgPoly repPoly nextMsg accept core_nextMsg nextMsg_len core_accept =>
      dsimp only [amplifyPriv, PrivateIPProtocol.toFinGame, parMajFinGame, parThreshFinGame,
        PrivateIPProtocol.coinLen, PrivateIPProtocol.msgLen, PrivateIPProtocol.repLen, PolyExpr.eval]
      let u := uPoly.eval x.length; let m := coinPoly.eval x.length
      let a := msgPoly.eval x.length; let b := repPoly.eval x.length
      congr 1
      · funext i r bs
        change idxOfWord (2 * u * a) (joinBlocks fun c : Fin (2 * u) =>
            nextMsg i x (splitBlock m (wordOfIdx (2 * u * m) r) c.val)
              (fun l => splitBlock b (wordOfIdx (2 * u * b) (bs l)) c.val)) =
          idxOfWord (2 * u * a) (joinBlocks fun c : Fin (2 * u) =>
            wordOfIdx a (idxOfWord a (nextMsg i x (wordOfIdx m (splitIdx (2 * u) m r c))
              (fun l => wordOfIdx b (splitIdx (2 * u) b (bs l) c)))))
        congr 1; unfold joinBlocks; congr 1; funext c
        rw [wordOfIdx_splitIdx, show (fun l : Fin i.val => wordOfIdx b (splitIdx (2 * u) b (bs l) c)) =
          (fun l => splitBlock b (wordOfIdx (2 * u * b) (bs l)) c.val) from
          funext fun l => wordOfIdx_splitIdx _ _ (bs l) c]
        exact (wordOfIdx_idxOfWord a _ (nextMsg_len i x _ _ (splitBlock_length _ (wordOfIdx_length _ r) c)
          (fun l => splitBlock_length _ (wordOfIdx_length _ (bs l)) c))).symm
      · funext r bs
        change decide (u ≤ (Finset.univ.filter fun c : Fin (2 * u) =>
            accept x (splitBlock m (wordOfIdx (2 * u * m) r) c.val)
              (fun i => splitBlock b (wordOfIdx (2 * u * b) (bs i)) c.val) = true).card) =
          decide (u ≤ (Finset.univ.filter fun c : Fin (2 * u) =>
            accept x (wordOfIdx m (splitIdx (2 * u) m r c))
              (fun i => wordOfIdx b (splitIdx (2 * u) b (bs i) c)) = true).card)
        congr 1; congr 1; congr 1; ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, wordOfIdx_splitIdx]

/-- **Certified Exponential Parallel Amplification (`privateIP_parallel_amplify`):**
For any `PrivateIPProtocol k` deciding `L` with `(2/3, 1/3)` and any `uPoly : PolyExpr`,
`amplifyPriv V uPoly` achieves completeness `≥ 1 - (8/9)^(uPoly |x|)` and soundness
`≤ (8/9)^(uPoly |x|)` on every input `x`. -/
theorem privateIP_parallel_amplify {k : Nat} (V : PrivateIPProtocol k) (uPoly : PolyExpr)
    {L : Lang}
    (hc : ∀ x : Word, L x = true → 2 / 3 ≤ (optAccCountPriv V x : ℚ) / ((2 : ℚ) ^ V.coinLen x))
    (hs : ∀ x : Word, L x = false → (optAccCountPriv V x : ℚ) / ((2 : ℚ) ^ V.coinLen x) ≤ 1 / 3) :
    (∀ x : Word, L x = true →
      1 - ((8 : ℚ) / 9) ^ (uPoly.eval x.length) ≤
        (optAccCountPriv (amplifyPriv V uPoly) x : ℚ) /
          ((2 : ℚ) ^ (amplifyPriv V uPoly).coinLen x)) ∧
    (∀ x : Word, L x = false →
      (optAccCountPriv (amplifyPriv V uPoly) x : ℚ) /
        ((2 : ℚ) ^ (amplifyPriv V uPoly).coinLen x) ≤
        ((8 : ℚ) / 9) ^ (uPoly.eval x.length)) := by
  constructor
  · intro x hx
    unfold optAccCountPriv
    rw [amplifyPriv_toFinGame V uPoly x]
    exact parMajFinGame_complete (V.toFinGame x) (uPoly.eval x.length) (hc x hx)
  · intro x hx
    unfold optAccCountPriv
    rw [amplifyPriv_toFinGame V uPoly x]
    exact parMajFinGame_sound (V.toFinGame x) (uPoly.eval x.length) (hs x hx)

/-! ## Section 2: Power-of-`2` Bucketing & Round-by-Round Pairwise-Independent Simulation -/

/-- Power-of-`2` bucket `b` for a message-score function `f`: all messages `m0` with
`2^b ≤ f m0 < 2^(b + 1)`. -/
def pow2Bucket {a : Nat} (f : Fin (2 ^ a) → Nat) (b : Nat) : Finset (Fin (2 ^ a)) :=
  Finset.univ.filter fun m0 => 2 ^ b ≤ f m0 ∧ f m0 < 2 ^ (b + 1)

/-- Bucket log-overhead `L_B(M) = Nat.log 2 (2 * (M + 1)) + 1`, satisfying
`2 * (M + 1) < 2 ^ L_B(M) ≤ 4 * (M + 1)`. -/
def bucketLogOverhead (M : Nat) : Nat :=
  Nat.log 2 (2 * (M + 1)) + 1

/-- Exact sandwich bounds `2 * (M + 1) ≤ 2 ^ bucketLogOverhead M ≤ 4 * (M + 1)`. -/
theorem bucketLogOverhead_bounds (M : Nat) :
    2 * (M + 1) ≤ 2 ^ bucketLogOverhead M ∧ 2 ^ bucketLogOverhead M ≤ 4 * (M + 1) := by
  unfold bucketLogOverhead
  have h1 : 2 * (M + 1) < 2 ^ (Nat.log 2 (2 * (M + 1)) + 1) :=
    Nat.lt_pow_succ_log_self (by decide) (2 * (M + 1))
  have h2 : 2 ^ Nat.log 2 (2 * (M + 1)) ≤ 2 * (M + 1) :=
    Nat.pow_log_le_self 2 (by omega)
  rw [pow_succ'] at h1 ⊢
  omega

/-- **Heaviest Power-of-`2` Bucket Selection (`exists_heaviest_pow2_bucket`):**
If `∀ m0, f m0 ≤ 2 ^ M` and `N ≤ ∑ m0, f m0`, then there exists a bucket `b ∈ Fin (M + 1)` with
`N ≤ 2 * (M + 1) * |pow2Bucket f b| * 2 ^ b`. -/
theorem exists_heaviest_pow2_bucket {a M N : Nat} (f : Fin (2 ^ a) → Nat)
    (hmax : ∀ m0, f m0 ≤ 2 ^ M) (hsum : N ≤ ∑ m0 : Fin (2 ^ a), f m0) :
    ∃ b : Fin (M + 1), N ≤ 2 * (M + 1) * (pow2Bucket f b.val).card * 2 ^ b.val := by
  have hcover :
      ∑ m0 : Fin (2 ^ a), f m0 ≤
        ∑ b : Fin (M + 1), (pow2Bucket f b.val).card * 2 ^ (b.val + 1) := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (M + 1))))
        (fun b : Fin (M + 1) => pow2Bucket f b.val) := by
      intro b₁ _ b₂ _ hne
      dsimp only [Function.onFun]
      unfold pow2Bucket
      rw [Finset.disjoint_filter]
      intro m0 _ ⟨h1l, h1u⟩ ⟨h2l, h2u⟩
      have hne' : b₁.val ≠ b₂.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have hle : 2 ^ (b₁.val + 1) ≤ 2 ^ b₂.val := Nat.pow_le_pow_right (by decide) hlt
        omega
      · have hle : 2 ^ (b₂.val + 1) ≤ 2 ^ b₁.val := Nat.pow_le_pow_right (by decide) hgt
        omega
    have hsum_le_biUnion :
        ∑ m0 : Fin (2 ^ a), f m0 ≤
          ∑ m0 ∈ Finset.univ.biUnion (fun b : Fin (M + 1) => pow2Bucket f b.val), f m0 := by
      refine Finset.sum_le_sum_of_ne_zero fun m0 _ hne => ?_
      rw [Finset.mem_biUnion]
      have hpos : 0 < f m0 := Nat.pos_of_ne_zero hne
      have hlog_le : Nat.log 2 (f m0) ≤ M := by
        calc
          Nat.log 2 (f m0) ≤ Nat.log 2 (2 ^ M) := Nat.log_mono_right (hmax m0)
          _ = M := Nat.log_pow (by decide) M
      refine ⟨⟨Nat.log 2 (f m0), Nat.lt_succ_of_le hlog_le⟩, Finset.mem_univ _, ?_⟩
      simp only [pow2Bucket, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Nat.pow_log_le_self 2 hne, Nat.lt_pow_succ_log_self (by decide) (f m0)⟩
    calc
      ∑ m0 : Fin (2 ^ a), f m0
          ≤ ∑ m0 ∈ Finset.univ.biUnion (fun b : Fin (M + 1) => pow2Bucket f b.val), f m0 :=
            hsum_le_biUnion
      _ = ∑ b : Fin (M + 1), ∑ m0 ∈ pow2Bucket f b.val, f m0 := Finset.sum_biUnion hdisj
      _ ≤ ∑ b : Fin (M + 1), (pow2Bucket f b.val).card * 2 ^ (b.val + 1) := by
            refine Finset.sum_le_sum fun b _ => ?_
            calc
              ∑ m0 ∈ pow2Bucket f b.val, f m0
                  ≤ ∑ _m0 ∈ pow2Bucket f b.val, 2 ^ (b.val + 1) :=
                    Finset.sum_le_sum fun m0 hm0 => le_of_lt (Finset.mem_filter.mp hm0).2.2
              _ = (pow2Bucket f b.val).card * 2 ^ (b.val + 1) := by
                    rw [Finset.sum_const, smul_eq_mul]
  have htot : N ≤ ∑ b : Fin (M + 1), 2 * ((pow2Bucket f b.val).card * 2 ^ b.val) := by
    refine hsum.trans (hcover.trans (le_of_eq ?_))
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [pow_succ']; ring
  by_contra hnone
  push Not at hnone
  have hstrict :
      ∑ b : Fin (M + 1), 2 * ((pow2Bucket f b.val).card * 2 ^ b.val) <
        ∑ _b : Fin (M + 1), N := by
    have : ∀ b : Fin (M + 1),
        (M + 1) * (2 * ((pow2Bucket f b.val).card * 2 ^ b.val)) < N := by
      intro b
      have hb := hnone b
      linarith
    -- Sum the strict inequality over `b : Fin (M + 1)`.
    have hsum_lt :
        ∑ b : Fin (M + 1), (M + 1) * (2 * ((pow2Bucket f b.val).card * 2 ^ b.val)) <
          ∑ _b : Fin (M + 1), N :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, Nat.succ_pos M⟩, Finset.mem_univ _⟩ fun b _ => this b
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
    have h1 := Nat.lt_of_mul_lt_mul_left hsum_lt
    omega
  have hsum_lt2 :
      ∑ b : Fin (M + 1), (M + 1) * (2 * ((pow2Bucket f b.val).card * 2 ^ b.val)) <
        (M + 1) * N := by
    have hlt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin (M + 1))))
      ⟨⟨0, Nat.succ_pos M⟩, Finset.mem_univ _⟩
      (f := fun b : Fin (M + 1) => (M + 1) * (2 * ((pow2Bucket f b.val).card * 2 ^ b.val)))
      (g := fun _ => N) fun b _ => by have hb := hnone b; linarith
    simpa [Finset.sum_const, smul_eq_mul] using hlt
  rw [← Finset.mul_sum] at hsum_lt2
  have h2 := Nat.lt_of_mul_lt_mul_left hsum_lt2
  omega

/-- Power-of-`2` corollary for `exists_heaviest_pow2_bucket`: when `2 ^ e ≤ ∑ m0, f m0` and
`∀ m0, f m0 ≤ 2 ^ M`, there exists `b : Fin (M + 1)` with
`2 ^ (e - (b.val + bucketLogOverhead M)) ≤ (pow2Bucket f b.val).card`. -/
theorem exists_heaviest_pow2_bucket_exp {a M e : Nat} (f : Fin (2 ^ a) → Nat)
    (hmax : ∀ m0, f m0 ≤ 2 ^ M) (hsum : 2 ^ e ≤ ∑ m0 : Fin (2 ^ a), f m0) :
    ∃ b : Fin (M + 1), 2 ^ (e - (b.val + bucketLogOverhead M)) ≤ (pow2Bucket f b.val).card := by
  obtain ⟨b, hb⟩ := exists_heaviest_pow2_bucket f hmax hsum
  refine ⟨b, ?_⟩
  have hL := (bucketLogOverhead_bounds M).1
  have hmul : 2 ^ e ≤ (pow2Bucket f b.val).card * 2 ^ (b.val + bucketLogOverhead M) := by
    calc
      2 ^ e ≤ 2 * (M + 1) * (pow2Bucket f b.val).card * 2 ^ b.val := hb
      _ = (pow2Bucket f b.val).card * (2 ^ b.val * (2 * (M + 1))) := by ring
      _ ≤ (pow2Bucket f b.val).card * (2 ^ b.val * 2 ^ bucketLogOverhead M) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hL)
      _ = (pow2Bucket f b.val).card * 2 ^ (b.val + bucketLogOverhead M) := by rw [pow_add]
  by_cases hle : b.val + bucketLogOverhead M ≤ e
  · have hsplit : e = (e - (b.val + bucketLogOverhead M)) + (b.val + bucketLogOverhead M) := by omega
    rw [hsplit, pow_add] at hmul
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide))
  · have hzero : e - (b.val + bucketLogOverhead M) = 0 := by omega
    rw [hzero, pow_zero]
    by_contra h0
    have hc0 : (pow2Bucket f b.val).card = 0 := by omega
    rw [hc0, zero_mul] at hmul
    have hpos : 0 < 2 ^ e := Nat.pow_pos (by decide)
    omega

/-- **Markov Heavy-Message Bound (`card_heavy_msgs_le`):**
If `(∑ m0, f m0 : ℚ) ≤ ρ * 2^e` (`0 < ρ`) and `t = e - (b + bucketLogOverhead M)`, then for any
multiplier `F > 0`, the heavy set `Heavy = {m0 | F * ρ * 2^b ≤ f m0}` satisfies
`|Heavy| / 2^t ≤ 4 * (M + 1) / F`. -/
theorem card_heavy_msgs_le {a M e b : Nat} (f : Fin (2 ^ a) → Nat)
    {ρ F : ℚ} (hρ : 0 < ρ) (hF : 0 < F)
    (hsum : ((∑ m0 : Fin (2 ^ a), f m0 : Nat) : ℚ) ≤ ρ * (2 : ℚ) ^ e) :
    ((Finset.univ.filter fun m0 : Fin (2 ^ a) => F * ρ * (2 : ℚ) ^ b ≤ (f m0 : ℚ)).card : ℚ) /
      ((2 : ℚ) ^ (e - (b + bucketLogOverhead M))) ≤
    (4 * ((M + 1 : Nat) : ℚ)) / F := by
  let Heavy := Finset.univ.filter fun m0 : Fin (2 ^ a) => F * ρ * (2 : ℚ) ^ b ≤ (f m0 : ℚ)
  set t := e - (b + bucketLogOverhead M)
  have he_le : e ≤ b + bucketLogOverhead M + t := by omega
  have hpow_le : (2 : ℚ) ^ e ≤ (2 : ℚ) ^ (b + bucketLogOverhead M + t) := by
    have h1 : 2 ^ e ≤ 2 ^ (b + bucketLogOverhead M + t) := Nat.pow_le_pow_right (by decide) he_le
    exact_mod_cast h1
  have hL_ub : (2 : ℚ) ^ bucketLogOverhead M ≤ 4 * ((M + 1 : Nat) : ℚ) := by
    exact_mod_cast (bucketLogOverhead_bounds M).2
  have hmarkov : (Heavy.card : ℚ) * (F * ρ * (2 : ℚ) ^ b) ≤ ρ * (2 : ℚ) ^ e := by
    calc
      (Heavy.card : ℚ) * (F * ρ * (2 : ℚ) ^ b)
          = ∑ _m0 ∈ Heavy, (F * ρ * (2 : ℚ) ^ b) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m0 ∈ Heavy, (f m0 : ℚ) :=
            Finset.sum_le_sum fun m0 hm0 => (Finset.mem_filter.mp hm0).2
      _ ≤ ∑ m0 : Fin (2 ^ a), (f m0 : ℚ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
      _ = ((∑ m0 : Fin (2 ^ a), f m0 : Nat) : ℚ) := by push_cast; rfl
      _ ≤ ρ * (2 : ℚ) ^ e := hsum
  have hbound : (Heavy.card : ℚ) * (F * ρ * (2 : ℚ) ^ b) ≤
      ρ * (4 * ((M + 1 : Nat) : ℚ) * (2 : ℚ) ^ b * (2 : ℚ) ^ t) := by
    have h2 : (2 : ℚ) ^ (b + bucketLogOverhead M + t) =
        (2 : ℚ) ^ bucketLogOverhead M * (2 : ℚ) ^ b * (2 : ℚ) ^ t := by
      rw [pow_add, pow_add]; ring
    have h3 : (2 : ℚ) ^ e ≤ 4 * ((M + 1 : Nat) : ℚ) * (2 : ℚ) ^ b * (2 : ℚ) ^ t := by
      calc
        (2 : ℚ) ^ e ≤ (2 : ℚ) ^ bucketLogOverhead M * (2 : ℚ) ^ b * (2 : ℚ) ^ t := h2 ▸ hpow_le
        _ ≤ 4 * ((M + 1 : Nat) : ℚ) * (2 : ℚ) ^ b * (2 : ℚ) ^ t := by
              have hbt : (0 : ℚ) ≤ (2 : ℚ) ^ b * (2 : ℚ) ^ t := by positivity
              have := mul_le_mul_of_nonneg_right hL_ub hbt
              linarith
    exact hmarkov.trans (mul_le_mul_of_nonneg_left h3 (le_of_lt hρ))
  have hpos_fac : 0 < ρ * (2 : ℚ) ^ b := by positivity
  have hcancel : (Heavy.card : ℚ) * F ≤ 4 * ((M + 1 : Nat) : ℚ) * (2 : ℚ) ^ t := by
    have hrew : (ρ * (2 : ℚ) ^ b) * ((Heavy.card : ℚ) * F) ≤
        (ρ * (2 : ℚ) ^ b) * (4 * ((M + 1 : Nat) : ℚ) * (2 : ℚ) ^ t) := by linarith
    exact le_of_mul_le_mul_left hrew hpos_fac
  rw [div_le_div_iff₀ (by positivity) hF]
  exact hcancel

/-! ### Exact `(k + 2)`-Round Public-Coin Simulator for `k`-Round Private-Coin Games -/

/-- Decodes a bucket index `≤ m` from a binary word by counting its `true` bits and clamping to `m`. -/
def decodeBucket (m : Nat) (w : Word) : Nat :=
  ((filterTrue w).take m).length

/-- `decodeBucket m w ≤ m` for every word `w`. -/
theorem decodeBucket_le (m : Nat) (w : Word) : decodeBucket m w ≤ m := by
  unfold decodeBucket
  rw [List.length_take]
  exact Nat.min_le_left _ _

/-- Canonical encoding of a bucket `b ≤ m` into a word of length `L ≥ m`. -/
def encodeBucket (_m L b : Nat) : Word :=
  List.replicate b true ++ List.replicate (L - b) false

/-- Length of `encodeBucket m L b` equals `L` when `b ≤ L`. -/
theorem encodeBucket_length {m L b : Nat} (hb : b ≤ L) :
    (encodeBucket m L b).length = L := by
  unfold encodeBucket
  rw [List.length_append, List.length_replicate, List.length_replicate]
  omega

/-- `decodeBucket m (encodeBucket m L b) = b` whenever `b ≤ m` and `b ≤ L`. -/
theorem decodeBucket_encodeBucket {m L b : Nat} (hbm : b ≤ m) :
    decodeBucket m (encodeBucket m L b) = b := by
  unfold decodeBucket encodeBucket
  rw [filterTrue_replicate_pad, List.length_take, List.length_replicate, Nat.min_eq_right hbm]

/-- Decodes a parallel trial index `j ∈ Fin s` (for `s ≥ 1`) from the `s`-bit prefix of `w`. -/
def decodeTrialIdx (s : Nat) (hs : 0 < s) (w : Word) : Fin s :=
  ⟨((filterTrue (w.take s)).take (s - 1)).length, by
    rw [List.length_take]
    have := Nat.min_le_left (s - 1) (filterTrue (w.take s)).length
    omega⟩

/-- Encodes a trial index `j : Fin s` into a word of length `s`. -/
def encodeTrialIdx (s : Nat) (j : Fin s) : Word :=
  List.replicate j.val true ++ List.replicate (s - j.val) false

/-- Length of `encodeTrialIdx s j` equals `s`. -/
theorem encodeTrialIdx_length (s : Nat) (j : Fin s) : (encodeTrialIdx s j).length = s := by
  unfold encodeTrialIdx
  rw [List.length_append, List.length_replicate, List.length_replicate]
  have := j.isLt; omega

private theorem take_eq_self_of_len {w : Word} {n : Nat} (h : w.length = n) : w.take n = w := by
  rw [← h, List.take_length]

private theorem drop_eq_nil_of_len {w : Word} {n : Nat} (h : w.length = n) : w.drop n = [] := by
  rw [← h, List.drop_length]

private theorem take_append_left_of_len {u v : Word} {n : Nat} (h : u.length = n) :
    (u ++ v).take n = u := by
  rw [List.take_append_of_le_length (le_of_eq h.symm), take_eq_self_of_len h]

private theorem drop_append_left_of_len {u v : Word} {n : Nat} (h : u.length = n) :
    (u ++ v).drop n = v := by
  rw [List.drop_append_of_le_length (le_of_eq h.symm), drop_eq_nil_of_len h, List.nil_append]

/-- `decodeTrialIdx s hs (encodeTrialIdx s j ++ rest) = j`. -/
theorem decodeTrialIdx_encodeTrialIdx (s : Nat) (hs : 0 < s) (j : Fin s) (rest : Word) :
    decodeTrialIdx s hs (encodeTrialIdx s j ++ rest) = j := by
  ext
  have htake : (encodeTrialIdx s j ++ rest).take s = encodeTrialIdx s j :=
    take_append_left_of_len (encodeTrialIdx_length s j)
  change ((filterTrue ((encodeTrialIdx s j ++ rest).take s)).take (s - 1)).length = j.val
  rw [htake, encodeTrialIdx, filterTrue_replicate_pad, List.length_take, List.length_replicate]
  have := j.isLt
  exact Nat.min_eq_right (by omega)

/-- Per-round Arthur coin bit-length in the `(k + 2)`-round GS86 simulator:
`s` parallel `GF(2)` hash keys of width `m * (a + m + 1)`. -/
def gs86SimCoinBits (s m a : Nat) : Nat :=
  s * (m * (a + m + 1))

/-- Per-round Merlin reply bit-length in the `(k + 2)`-round GS86 simulator:
`s + a + b + m` (covers `(j_i, msg_i, reply_i, b_{i+1})` at internal rounds and `(j_leaf, r)` at
the leaf). -/
def gs86SimRepBits (s m a b : Nat) : Nat :=
  s + a + b + m

/-- Extracts the `j`-th `GF(2)` hash key (of width `m * (a + m + 1)`) from Arthur's round coin
word `coinW`. -/
def gs86GetKey (m a : Nat) (coinW : Word) (j : Nat) : Word :=
  splitBlock (m * (a + m + 1)) coinW j

/-- Extracts the candidate verifier message (length `a`) from Merlin's layer reply word. -/
def gs86GetMsg (s a : Nat) (repW : Word) : Word :=
  (repW.drop s).take a

/-- Extracts the prover reply (length `b`) from Merlin's layer reply word. -/
def gs86GetReply (s a b : Nat) (repW : Word) : Word :=
  (repW.drop (s + a)).take b

/-- Extracts the next bucket commitment `≤ m` from Merlin's reply word. -/
def gs86GetNextBucket (s m a b : Nat) (repW : Word) : Nat :=
  decodeBucket m (repW.drop (s + a + b))

/-- Extracts the leaf private coin witness (length `m`) from Merlin's final reply word. -/
def gs86GetLeafCoin (s m : Nat) (repW : Word) : Word :=
  (repW.drop s).take m

/-- Concrete `(k + 2)`-round public-coin Arthur–Merlin game simulating a `k`-round private-coin
game `G : FinPrivateGame k m a b` with `s ≥ 1` parallel `GF(2)` hash trials per layer.
Exchange `0` commits to `b_0`; exchange `i + 1` (`i < k`) verifies `msg_i` via `GF(2)` hashing
and commits to `b_{i+1}`; exchange `k + 1` verifies a concrete accepting private coin `rLeaf`. -/
def gs86SimFinGame {k m a b : Nat} (G : FinPrivateGame k m a b) (s : Nat) (hs : 0 < s) :
    FinPublicAMGame (k + 2) (gs86SimCoinBits s m a) (gs86SimRepBits s m a b) where
  accept := fun as bs =>
    let L_B := bucketLogOverhead m
    let bAt : Nat → Nat := fun idx =>
      if h0 : idx = 0 then m - 1
      else if hlt : idx ≤ k then
        gs86GetNextBucket s m a b (wordOfIdx (gs86SimRepBits s m a b) (bs ⟨idx - 1, by omega⟩))
      else 0
    let msgAt : Fin k → Fin (2 ^ a) := fun i =>
      idxOfWord a (gs86GetMsg s a (wordOfIdx (gs86SimRepBits s m a b) (bs ⟨i.val + 1, by omega⟩)))
    let repAt : Fin k → Fin (2 ^ b) := fun i =>
      idxOfWord b (gs86GetReply s a b (wordOfIdx (gs86SimRepBits s m a b) (bs ⟨i.val + 1, by omega⟩)))
    let leafRepW := wordOfIdx (gs86SimRepBits s m a b) (bs ⟨k + 1, by omega⟩)
    let rLeaf := idxOfWord m (gs86GetLeafCoin s m leafRepW)
    let jLeaf := decodeTrialIdx s hs leafRepW
    let keyLeaf := gs86GetKey m a (wordOfIdx (gs86SimCoinBits s m a) (as ⟨k + 1, by omega⟩)) jLeaf.val
    let eLeaf := bAt k
    decide (
      (∀ i : Fin k,
        let ePrev := bAt i.val
        let bCur := bAt (i.val + 1)
        let ti := ePrev - (bCur + L_B)
        let repW := wordOfIdx (gs86SimRepBits s m a b) (bs ⟨i.val + 1, by omega⟩)
        let ji := decodeTrialIdx s hs repW
        let keyi := gs86GetKey m a (wordOfIdx (gs86SimCoinBits s m a) (as ⟨i.val + 1, by omega⟩)) ji.val
        gf2Hash a ti keyi (wordOfIdx a (msgAt i)) = List.replicate ti false) ∧
      gf2Hash m eLeaf keyLeaf (wordOfIdx m rLeaf) = List.replicate eLeaf false ∧
      (∀ i : Fin k, G.msg i rLeaf (fun l => repAt ⟨l.val, lt_trans l.isLt i.isLt⟩) = msgAt i) ∧
      G.accept rLeaf repAt = true)

/-- Helper: extracts the `j`-round private-coin transcript from the first `j + 1` rounds of a
`gs86SimFinGame` prefix (`j ≤ k`). -/
private def simPrefixToPriv {m a b s : Nat} {j : Nat}
    (tr : ConvPrefix (j + 1) (gs86SimCoinBits s m a) (gs86SimRepBits s m a b)) :
    ConvPrefix j a b :=
  fun t =>
    let repW := wordOfIdx (gs86SimRepBits s m a b) (tr ⟨t.val + 1, by omega⟩).2
    (idxOfWord a (gs86GetMsg s a repW), idxOfWord b (gs86GetReply s a b repW))

/-- Helper: extracts the threshold exponent `e_idx` (`idx ≤ j + 1`) from a `(j + 1)`-round
simulator prefix: `e_0 = m - 1`, and `e_{idx} = gs86GetNextBucket(tr[idx - 1].2)` for `idx ≥ 1`. -/
private def simBucketAt {m a b s j : Nat}
    (tr : ConvPrefix (j + 1) (gs86SimCoinBits s m a) (gs86SimRepBits s m a b))
    (idx : Nat) (hidx : idx ≤ j + 1) : Nat :=
  if h0 : idx = 0 then m - 1
  else gs86GetNextBucket s m a b (wordOfIdx (gs86SimRepBits s m a b) (tr ⟨idx - 1, by omega⟩).2)

/-- `simBucketAt tr idx hidx ≤ m`. -/
private theorem simBucketAt_le {m a b s j : Nat}
    (tr : ConvPrefix (j + 1) (gs86SimCoinBits s m a) (gs86SimRepBits s m a b))
    (idx : Nat) (hidx : idx ≤ j + 1) :
    simBucketAt tr idx hidx ≤ m := by
  unfold simBucketAt gs86GetNextBucket
  split_ifs
  · omega
  · exact decodeBucket_le m _

/-- Helper: checks whether all hash checks for rounds `< j` already succeeded in the `(j + 1)`-round
simulator prefix `tr`. -/
private def simPrefixHashesOk {m a b s : Nat} (hs : 0 < s) {j : Nat}
    (tr : ConvPrefix (j + 1) (gs86SimCoinBits s m a) (gs86SimRepBits s m a b)) : Prop :=
  let L_B := bucketLogOverhead m
  ∀ t : Fin j,
    let ePrev := simBucketAt tr t.val (by omega)
    let bCur := simBucketAt tr (t.val + 1) (by omega)
    let ti := ePrev - (bCur + L_B)
    let repW := wordOfIdx (gs86SimRepBits s m a b) (tr ⟨t.val + 1, by omega⟩).2
    let jt := decodeTrialIdx s hs repW
    let keyt := gs86GetKey m a (wordOfIdx (gs86SimCoinBits s m a) (tr ⟨t.val + 1, by omega⟩).1) jt.val
    let msgW := gs86GetMsg s a repW
    gf2Hash a ti keyt msgW = List.replicate ti false

/-- Helper: builds Merlin's encoded layer reply word `(j, msg, reply, nextB)` of exact length
`gs86SimRepBits s m a b`. -/
private def mkLayerReply (s m a b : Nat) (j : Fin s) (msg : Fin (2 ^ a)) (rep : Fin (2 ^ b))
    (nextB : Nat) : Fin (2 ^ gs86SimRepBits s m a b) :=
  idxOfWord (gs86SimRepBits s m a b)
    (encodeTrialIdx s j ++ wordOfIdx a msg ++ wordOfIdx b rep ++ encodeBucket m m nextB)

private theorem mkLayerReply_word (s m a b : Nat) (j : Fin s) (msg : Fin (2 ^ a))
    (rep : Fin (2 ^ b)) {nextB : Nat} (hnb : nextB ≤ m) :
    wordOfIdx (gs86SimRepBits s m a b) (mkLayerReply s m a b j msg rep nextB) =
      encodeTrialIdx s j ++ wordOfIdx a msg ++ wordOfIdx b rep ++ encodeBucket m m nextB := by
  unfold mkLayerReply
  refine wordOfIdx_idxOfWord _ _ ?_
  simp only [List.length_append, encodeTrialIdx_length, wordOfIdx_length,
    encodeBucket_length hnb, gs86SimRepBits]

/-- Helper: builds Merlin's encoded leaf reply word `(j, r)` of exact length
`gs86SimRepBits s m a b`. -/
private def mkLeafReply (s m a b : Nat) (j : Fin s) (r : Fin (2 ^ m)) :
    Fin (2 ^ gs86SimRepBits s m a b) :=
  idxOfWord (gs86SimRepBits s m a b)
    (encodeTrialIdx s j ++ wordOfIdx m r ++ List.replicate (a + b) false)

private theorem mkLeafReply_word (s m a b : Nat) (j : Fin s) (r : Fin (2 ^ m)) :
    wordOfIdx (gs86SimRepBits s m a b) (mkLeafReply s m a b j r) =
      encodeTrialIdx s j ++ wordOfIdx m r ++ List.replicate (a + b) false := by
  unfold mkLeafReply
  refine wordOfIdx_idxOfWord _ _ ?_
  simp only [List.length_append, encodeTrialIdx_length, wordOfIdx_length,
    List.length_replicate, gs86SimRepBits]
  omega

/-- Helper: builds Merlin's exchange-`0` commitment word for `b0 ≤ m` in the standard bucket slot. -/
private def mkInitBucketReply (s m a b : Nat) (b0 : Nat) : Fin (2 ^ gs86SimRepBits s m a b) :=
  idxOfWord (gs86SimRepBits s m a b) (List.replicate (s + a + b) false ++ encodeBucket m m b0)

private theorem mkInitBucketReply_decode (s m a b : Nat) {b0 : Nat} (hb0 : b0 ≤ m) :
    gs86GetNextBucket s m a b
      (wordOfIdx (gs86SimRepBits s m a b) (mkInitBucketReply s m a b b0)) = b0 := by
  unfold mkInitBucketReply gs86GetNextBucket
  have hlen : (List.replicate (s + a + b) false ++ encodeBucket m m b0).length =
      gs86SimRepBits s m a b := by
    rw [List.length_append, List.length_replicate, encodeBucket_length hb0]; rfl
  rw [wordOfIdx_idxOfWord _ _ hlen, drop_append_left_of_len (List.length_replicate ..),
    decodeBucket_encodeBucket hb0]

private theorem decode_mkLayerReply (s m a b : Nat) (hs : 0 < s) (j : Fin s) (msg : Fin (2 ^ a))
    (rep : Fin (2 ^ b)) {nextB : Nat} (hnb : nextB ≤ m) :
    let w := wordOfIdx (gs86SimRepBits s m a b) (mkLayerReply s m a b j msg rep nextB)
    decodeTrialIdx s hs w = j ∧
    gs86GetMsg s a w = wordOfIdx a msg ∧
    gs86GetReply s a b w = wordOfIdx b rep ∧
    gs86GetNextBucket s m a b w = nextB := by
  dsimp only
  rw [mkLayerReply_word s m a b j msg rep hnb]
  have h1 : decodeTrialIdx s hs
      (encodeTrialIdx s j ++ wordOfIdx a msg ++ wordOfIdx b rep ++ encodeBucket m m nextB) = j := by
    rw [List.append_assoc, List.append_assoc]
    exact decodeTrialIdx_encodeTrialIdx s hs j _
  have h2 : gs86GetMsg s a
      (encodeTrialIdx s j ++ wordOfIdx a msg ++ wordOfIdx b rep ++ encodeBucket m m nextB) =
      wordOfIdx a msg := by
    unfold gs86GetMsg
    rw [List.append_assoc, List.append_assoc,
      drop_append_left_of_len (encodeTrialIdx_length s j),
      take_append_left_of_len (wordOfIdx_length a msg)]
  have h3 : gs86GetReply s a b
      (encodeTrialIdx s j ++ wordOfIdx a msg ++ wordOfIdx b rep ++ encodeBucket m m nextB) =
      wordOfIdx b rep := by
    unfold gs86GetReply
    have hlen : (encodeTrialIdx s j ++ wordOfIdx a msg).length = s + a := by
      rw [List.length_append, encodeTrialIdx_length, wordOfIdx_length]
    rw [List.append_assoc (encodeTrialIdx s j ++ wordOfIdx a msg),
      drop_append_left_of_len hlen, take_append_left_of_len (wordOfIdx_length b rep)]
  have h4 : gs86GetNextBucket s m a b
      (encodeTrialIdx s j ++ wordOfIdx a msg ++ wordOfIdx b rep ++ encodeBucket m m nextB) =
      nextB := by
    unfold gs86GetNextBucket
    have hlen : (encodeTrialIdx s j ++ wordOfIdx a msg ++ wordOfIdx b rep).length = s + a + b := by
      simp only [List.length_append, encodeTrialIdx_length, wordOfIdx_length]
    rw [drop_append_left_of_len hlen, decodeBucket_encodeBucket hnb]
  exact ⟨h1, h2, h3, h4⟩

private theorem decode_mkLeafReply (s m a b : Nat) (hs : 0 < s) (j : Fin s) (r : Fin (2 ^ m)) :
    let w := wordOfIdx (gs86SimRepBits s m a b) (mkLeafReply s m a b j r)
    decodeTrialIdx s hs w = j ∧ gs86GetLeafCoin s m w = wordOfIdx m r := by
  dsimp only
  rw [mkLeafReply_word]
  constructor
  · rw [List.append_assoc]
    exact decodeTrialIdx_encodeTrialIdx s hs j _
  · unfold gs86GetLeafCoin
    rw [List.append_assoc, drop_append_left_of_len (encodeTrialIdx_length s j),
      take_append_left_of_len (wordOfIdx_length m r)]

private theorem optAccProbPubRem_eq_zero_of_all_false {k m b : Nat} (G : FinPublicAMGame k m b) :
    ∀ {j d : Nat} (h : j + d = k) (tr : ConvPrefix j m b),
      (∀ (as : Fin k → Fin (2 ^ m)) (bs : Fin k → Fin (2 ^ b)),
        (∀ t : Fin j, as ⟨t.val, by omega⟩ = (tr t).1 ∧ bs ⟨t.val, by omega⟩ = (tr t).2) →
        G.accept as bs = false) →
      optAccProbPubRem G h tr = 0
  | j, 0, h, tr, hfalse => by
      unfold optAccProbPubRem
      have hf := hfalse (fun i => (tr (Fin.cast h.symm i)).1)
        (fun i => (tr (Fin.cast h.symm i)).2) (fun t => ⟨rfl, rfl⟩)
      simp [hf]
  | j, d + 1, h, tr, hfalse => by
      unfold optAccProbPubRem
      have hz : ∀ (a0 : Fin (2 ^ m)) (y0 : Fin (2 ^ b)),
          optAccProbPubRem G (j := j + 1) (d := d) (by omega) (snocPrefix tr (a0, y0)) = 0 := by
        intro a0 y0
        refine optAccProbPubRem_eq_zero_of_all_false G (j := j + 1) (d := d) (by omega)
          (snocPrefix tr (a0, y0)) fun as bs hmatch => hfalse as bs fun t => ?_
        have hm := hmatch t.castSucc
        simpa only [Fin.val_castSucc, snocPrefix_castSucc] using hm
      have hsup0 : ∀ a0 : Fin (2 ^ m),
          Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
            (fun y0 : Fin (2 ^ b) =>
              optAccProbPubRem G (j := j + 1) (d := d) (by omega) (snocPrefix tr (a0, y0))) = 0 := by
        intro a0
        apply le_antisymm
        · exact Finset.sup'_le _ _ fun y0 _ => le_of_eq (hz a0 y0)
        · exact le_trans (le_of_eq (hz a0 ⟨0, Nat.pow_pos (by decide)⟩).symm)
            (Finset.le_sup' (f := fun y0 : Fin (2 ^ b) =>
              optAccProbPubRem G (j := j + 1) (d := d) (by omega) (snocPrefix tr (a0, y0)))
              (Finset.mem_univ _))
      simp_rw [hsup0, Finset.sum_const_zero, zero_div]

private theorem gs86GetMsg_length {s m a b : Nat} (w : Word) (hw : w.length = gs86SimRepBits s m a b) :
    (gs86GetMsg s a w).length = a := by
  unfold gs86GetMsg gs86SimRepBits at *
  rw [List.length_take, List.length_drop, hw]; omega

private theorem gs86GetLeafCoin_length {s m a b : Nat} (w : Word)
    (hw : w.length = gs86SimRepBits s m a b) :
    (gs86GetLeafCoin s m w).length = m := by
  unfold gs86GetLeafCoin gs86SimRepBits at *
  rw [List.length_take, List.length_drop, hw]; omega

private theorem simPrefixToPriv_snoc {m a b s j : Nat}
    (tr : ConvPrefix (j + 1) (gs86SimCoinBits s m a) (gs86SimRepBits s m a b))
    (a0 : Fin (2 ^ gs86SimCoinBits s m a)) (y0 : Fin (2 ^ gs86SimRepBits s m a b)) :
    simPrefixToPriv (snocPrefix tr (a0, y0)) =
      snocPrefix (simPrefixToPriv tr)
        (idxOfWord a (gs86GetMsg s a (wordOfIdx (gs86SimRepBits s m a b) y0)),
         idxOfWord b (gs86GetReply s a b (wordOfIdx (gs86SimRepBits s m a b) y0))) := by
  funext t
  refine Fin.lastCases ?_ (fun t' => ?_) t
  · unfold simPrefixToPriv
    have hidx : (⟨(Fin.last j).val + 1, by omega⟩ : Fin (j + 2)) = Fin.last (j + 1) := by ext; simp
    simp only [hidx, snocPrefix_last]
  · unfold simPrefixToPriv
    have hidx : (⟨t'.castSucc.val + 1, by omega⟩ : Fin (j + 2)) =
        (⟨t'.val + 1, by omega⟩ : Fin (j + 1)).castSucc := by ext; simp
    simp only [hidx, snocPrefix_castSucc]

private theorem simBucketAt_snoc_le {m a b s j : Nat}
    (tr : ConvPrefix (j + 1) (gs86SimCoinBits s m a) (gs86SimRepBits s m a b))
    (a0 : Fin (2 ^ gs86SimCoinBits s m a)) (y0 : Fin (2 ^ gs86SimRepBits s m a b))
    (idx : Nat) (hidx : idx ≤ j + 1) :
    simBucketAt (snocPrefix tr (a0, y0)) idx (by omega) = simBucketAt tr idx hidx := by
  unfold simBucketAt
  split_ifs with h0
  · rfl
  · have hlt : idx - 1 < j + 1 := by omega
    rw [snocPrefix_mk_lt tr (a0, y0) (idx - 1) hlt]

private theorem simBucketAt_snoc_last {m a b s j : Nat}
    (tr : ConvPrefix (j + 1) (gs86SimCoinBits s m a) (gs86SimRepBits s m a b))
    (a0 : Fin (2 ^ gs86SimCoinBits s m a)) (y0 : Fin (2 ^ gs86SimRepBits s m a b)) :
    simBucketAt (snocPrefix tr (a0, y0)) (j + 2) le_rfl =
      gs86GetNextBucket s m a b (wordOfIdx (gs86SimRepBits s m a b) y0) := by
  unfold simBucketAt
  have hne : j + 2 ≠ 0 := by omega
  simp only [hne, ↓reduceDIte]
  have hlast : (⟨j + 2 - 1, by omega⟩ : Fin (j + 2)) = Fin.last (j + 1) := by ext; simp
  rw [hlast, snocPrefix_last]

private theorem gs86Sim_reidx {s m a : Nat} (f : Fin (2 ^ gs86SimCoinBits s m a) → ℚ) :
    ∑ a0 : Fin (2 ^ gs86SimCoinBits s m a), f a0 =
      ∑ keys : Fin s → Fin (2 ^ (m * (a + m + 1))), f ((splitIdx s (m * (a + m + 1))).symm keys) :=
  (Equiv.sum_comp (splitIdx s (m * (a + m + 1))).symm f).symm

private theorem gs86GetKey_splitIdx {s m a : Nat}
    (keys : Fin s → Fin (2 ^ (m * (a + m + 1)))) (jl : Fin s) :
    gs86GetKey m a (wordOfIdx (gs86SimCoinBits s m a)
      ((splitIdx s (m * (a + m + 1))).symm keys)) jl.val =
    wordOfIdx (m * (a + m + 1)) (keys jl) := by
  unfold gs86GetKey gs86SimCoinBits
  rw [wordOfIdx_splitIdx_symm]
  exact splitBlock_joinBlocks _ (fun c => wordOfIdx_length _ (keys c)) jl

private theorem gs86Sim_leaf_accept_iff {k m a b : Nat} (G : FinPrivateGame k m a b)
    (s : Nat) (hs : 0 < s)
    (trSim : ConvPrefix (k + 1) (gs86SimCoinBits s m a) (gs86SimRepBits s m a b))
    (keys : Fin s → Fin (2 ^ (m * (a + m + 1)))) (y0 : Fin (2 ^ gs86SimRepBits s m a b)) :
    (gs86SimFinGame G s hs).accept
      (fun i => (snocPrefix trSim ((splitIdx s (m * (a + m + 1))).symm keys, y0) i).1)
      (fun i => (snocPrefix trSim ((splitIdx s (m * (a + m + 1))).symm keys, y0) i).2) = true ↔
    (simPrefixHashesOk hs trSim ∧
      let repW := wordOfIdx (gs86SimRepBits s m a b) y0
      let r0 := idxOfWord m (gs86GetLeafCoin s m repW)
      let jl := decodeTrialIdx s hs repW
      gf2Hash m (simBucketAt trSim k (by omega)) (wordOfIdx (m * (a + m + 1)) (keys jl))
        (wordOfIdx m r0) = List.replicate (simBucketAt trSim k (by omega)) false ∧
      r0 ∈ accCoins G rfl (simPrefixToPriv trSim)) := by
  dsimp only [gs86SimFinGame]
  rw [decide_eq_true_eq]
  have hlast_tr :
      snocPrefix trSim ((splitIdx s (m * (a + m + 1))).symm keys, y0) ⟨k + 1, by omega⟩ =
      ((splitIdx s (m * (a + m + 1))).symm keys, y0) := by
    have h1 : (⟨k + 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := by ext; simp
    rw [h1]; exact snocPrefix_last _ _
  have hprev_tr : ∀ (idx : Nat) (hidx : idx < k + 1),
      snocPrefix trSim ((splitIdx s (m * (a + m + 1))).symm keys, y0) ⟨idx, by omega⟩ =
      trSim ⟨idx, hidx⟩ := fun idx hidx => snocPrefix_mk_lt trSim _ idx hidx _
  have hbAt_eq : ∀ (idx : Nat) (hidx : idx ≤ k),
      (if h0 : idx = 0 then m - 1
       else if hlt : idx ≤ k then
         gs86GetNextBucket s m a b (wordOfIdx (gs86SimRepBits s m a b)
           (snocPrefix trSim ((splitIdx s (m * (a + m + 1))).symm keys, y0) ⟨idx - 1, by omega⟩).2)
       else 0) = simBucketAt trSim idx (by omega) := by
    intro idx hidx; unfold simBucketAt
    by_cases h0 : idx = 0
    · simp [h0]
    · simp only [h0, hidx, ↓reduceDIte]; rw [hprev_tr (idx - 1) (by omega)]
  have hprev_snd : ∀ (idx : Nat) (hidx : idx < k + 1),
      (snocPrefix trSim ((splitIdx s (m * (a + m + 1))).symm keys, y0) ⟨idx, by omega⟩).2 =
      (trSim ⟨idx, hidx⟩).2 := fun idx hidx => congrArg Prod.snd (hprev_tr idx hidx)
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i => ?_, ?_, ?_⟩
    · have hi := h1 i
      have hmlen := gs86GetMsg_length (s := s) (m := m) (a := a) (b := b)
        (wordOfIdx (gs86SimRepBits s m a b) (trSim ⟨i.val + 1, by omega⟩).2) (wordOfIdx_length _ _)
      rw [hbAt_eq i.val (by omega), hbAt_eq (i.val + 1) (by omega), hprev_tr (i.val + 1) (by omega),
        wordOfIdx_idxOfWord a _ hmlen] at hi
      exact hi
    · rw [hbAt_eq k le_rfl, hlast_tr, gs86GetKey_splitIdx] at h2; exact h2
    · simp only [accCoins, consCoins, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i => ?_, ?_⟩
      · have hm := h3 i; rw [hlast_tr] at hm
        have hp1 : ∀ l : Fin i.val, (snocPrefix trSim ((splitIdx s (m * (a + m + 1))).symm keys, y0)
            ⟨l.val + 1, by omega⟩).2 = (trSim ⟨l.val + 1, by omega⟩).2 :=
          fun l => hprev_snd (l.val + 1) (by omega)
        simp only [hp1, hprev_snd (i.val + 1) (by omega)] at hm; exact hm
      · rw [hlast_tr] at h4
        have hp1 : ∀ i : Fin k, (snocPrefix trSim ((splitIdx s (m * (a + m + 1))).symm keys, y0)
            ⟨i.val + 1, by omega⟩).2 = (trSim ⟨i.val + 1, by omega⟩).2 :=
          fun i => hprev_snd (i.val + 1) (by omega)
        simp only [hp1] at h4; exact h4
  · rintro ⟨hOk, hleaf, hmem⟩
    have hr_cons := (Finset.mem_filter.mp hmem).1
    have hr_acc := (Finset.mem_filter.mp hmem).2
    have hr_msgs := (Finset.mem_filter.mp hr_cons).2
    refine ⟨fun i => ?_, ?_, fun i => ?_, ?_⟩
    · have hmlen := gs86GetMsg_length (s := s) (m := m) (a := a) (b := b)
        (wordOfIdx (gs86SimRepBits s m a b) (trSim ⟨i.val + 1, by omega⟩).2) (wordOfIdx_length _ _)
      rw [hbAt_eq i.val (by omega), hbAt_eq (i.val + 1) (by omega), hprev_tr (i.val + 1) (by omega),
        wordOfIdx_idxOfWord a _ hmlen]
      exact hOk i
    · rw [hbAt_eq k le_rfl, hlast_tr, gs86GetKey_splitIdx]; exact hleaf
    · rw [hlast_tr]
      have hp1 : ∀ l : Fin i.val, (snocPrefix trSim ((splitIdx s (m * (a + m + 1))).symm keys, y0)
          ⟨l.val + 1, by omega⟩).2 = (trSim ⟨l.val + 1, by omega⟩).2 :=
        fun l => hprev_snd (l.val + 1) (by omega)
      simp only [hp1, hprev_snd (i.val + 1) (by omega)]; exact hr_msgs i
    · rw [hlast_tr]
      have hp1 : ∀ i : Fin k, (snocPrefix trSim ((splitIdx s (m * (a + m + 1))).symm keys, y0)
          ⟨i.val + 1, by omega⟩).2 = (trSim ⟨i.val + 1, by omega⟩).2 :=
        fun i => hprev_snd (i.val + 1) (by omega)
      simp only [hp1]; exact hr_acc

/-- Inductive completeness of `gs86SimFinGame` across all remaining private-coin layers `d = k - j`. -/
private theorem gs86SimFinGame_complete_ind {k m a b : Nat} (G : FinPrivateGame k m a b)
    (s : Nat) (hs : 0 < s) :
    ∀ {j d : Nat} (h : j + d = k)
      (trSim : ConvPrefix (j + 1) (gs86SimCoinBits s m a) (gs86SimRepBits s m a b)),
      simPrefixHashesOk hs trSim →
      (∀ hd : d = 0,
        2 ^ simBucketAt trSim j (by omega) ≤
          (accCoins G (by omega) (simPrefixToPriv trSim)).card) →
      (∀ {d' : Nat} (hd : d = d' + 1),
        let ePrev := simBucketAt trSim j (by omega)
        let bCur := simBucketAt trSim (j + 1) le_rfl
        2 ^ (ePrev - (bCur + bucketLogOverhead m)) ≤
          (pow2Bucket (optAccCountAfterMsg G (j := j) (d := d') (by omega)
            (simPrefixToPriv trSim)) bCur).card) →
      1 - ((d + 1 : Nat) : ℚ) * ((1 / 2 : ℚ) ^ s) ≤
        optAccProbPubRem (gs86SimFinGame G s hs) (j := j + 1) (d := d + 1) (by omega) trSim := by
  intro j d
  induction d generalizing j with
  | zero =>
      intro h trSim hOk hLeaf _
      have hjk : j = k := by omega
      subst hjk
      have hacc_lb := hLeaf rfl
      set eLeaf := simBucketAt trSim j (by omega)
      let Sleaf : Finset (Fin (2 ^ m)) := accCoins G rfl (simPrefixToPriv trSim)
      have hkey_le : eLeaf * (m + 1) ≤ m * (a + m + 1) :=
        Nat.mul_le_mul (simBucketAt_le trSim j (by omega)) (by omega)
      have hpar_ge := gf2ParallelHitProb_ge s m eLeaf (m * (a + m + 1)) hkey_le Sleaf hacc_lb
      have hleaf_prob :
          gf2ParallelHitProb s m eLeaf (m * (a + m + 1)) Sleaf ≤
            optAccProbPubRem (gs86SimFinGame G s hs) (j := j + 1) (d := 1) (by omega) trSim := by
        unfold gf2ParallelHitProb optAccProbPubRem
        change _ / ((2 : ℚ) ^ gs86SimCoinBits s m a) ≤ _ / ((2 : ℚ) ^ gs86SimCoinBits s m a)
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [gs86Sim_reidx]
        let HitKeys := Finset.univ.filter fun keys : Fin s → Fin (2 ^ (m * (a + m + 1))) =>
          ∃ jl : Fin s, ∃ r ∈ Sleaf,
            gf2Hash m eLeaf (wordOfIdx (m * (a + m + 1)) (keys jl)) (wordOfIdx m r) =
              List.replicate eLeaf false
        calc
          (HitKeys.card : ℚ)
              = ∑ _keys ∈ HitKeys, (1 : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ ∑ keys ∈ HitKeys,
                Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
                  (fun y0 : Fin (2 ^ gs86SimRepBits s m a b) =>
                    optAccProbPubRem (gs86SimFinGame G s hs) (j := j + 2) (d := 0) rfl
                      (snocPrefix trSim ((splitIdx s (m * (a + m + 1))).symm keys, y0))) := by
                refine Finset.sum_le_sum fun keys hkeys => ?_
                obtain ⟨jl, r, hr, hhash⟩ := (Finset.mem_filter.mp hkeys).2
                let yLeaf := mkLeafReply s m a b jl r
                refine le_trans ?_ (Finset.le_sup' (f := fun y0 =>
                  optAccProbPubRem (gs86SimFinGame G s hs) (j := j + 2) (d := 0) rfl
                    (snocPrefix trSim ((splitIdx s (m * (a + m + 1))).symm keys, y0)))
                  (Finset.mem_univ yLeaf))
                unfold optAccProbPubRem
                simp only [Fin.cast_refl, id_eq]
                have hdecLeaf := decode_mkLeafReply s m a b hs jl r
                have htrue := (gs86Sim_leaf_accept_iff G s hs trSim keys yLeaf).mpr
                  ⟨hOk, by simpa [yLeaf, hdecLeaf.1, hdecLeaf.2, idxOfWord_wordOfIdx] using hhash,
                    by simpa [yLeaf, hdecLeaf.2, idxOfWord_wordOfIdx] using hr⟩
                simp [htrue]
          _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun keys =>
                le_trans (optAccProbPubRem_nonneg _ _ _)
                  (Finset.le_sup' (f := fun y0 =>
                    optAccProbPubRem (gs86SimFinGame G s hs) (j := j + 2) (d := 0) rfl
                      (snocPrefix trSim ((splitIdx s (m * (a + m + 1))).symm keys, y0)))
                    (Finset.mem_univ ⟨0, Nat.pow_pos (by decide)⟩))
      have : ((0 + 1 : Nat) : ℚ) * ((1 / 2 : ℚ) ^ s) = (1 / 2 : ℚ) ^ s := by simp
      linarith
  | succ d' ih =>
      intro h trSim hOk _ hBkt
      have hB := hBkt rfl
      set ePrev := simBucketAt trSim j (by omega)
      set bCur := simBucketAt trSim (j + 1) le_rfl
      set tj := ePrev - (bCur + bucketLogOverhead m)
      let Sb : Finset (Fin (2 ^ a)) :=
        pow2Bucket (optAccCountAfterMsg G (j := j) (d := d') (by omega) (simPrefixToPriv trSim)) bCur
      have hkey_le : tj * (a + 1) ≤ m * (a + m + 1) :=
        Nat.mul_le_mul (Nat.le_trans (Nat.sub_le _ _) (simBucketAt_le trSim j (by omega))) (by omega)
      have hpar_ge := gf2ParallelHitProb_ge s a tj (m * (a + m + 1)) hkey_le Sb hB
      let HitKeys := Finset.univ.filter fun keys : Fin s → Fin (2 ^ (m * (a + m + 1))) =>
        ∃ jl : Fin s, ∃ msg0 ∈ Sb,
          gf2Hash a tj (wordOfIdx (m * (a + m + 1)) (keys jl)) (wordOfIdx a msg0) =
            List.replicate tj false
      have hcont_ge : ∀ keys ∈ HitKeys,
          1 - ((d' + 1 : Nat) : ℚ) * ((1 / 2 : ℚ) ^ s) ≤
            Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
              (fun y0 : Fin (2 ^ gs86SimRepBits s m a b) =>
                optAccProbPubRem (gs86SimFinGame G s hs) (j := j + 2) (d := d' + 1) (by omega)
                  (snocPrefix trSim ((splitIdx s (m * (a + m + 1))).symm keys, y0))) := by
        intro keys hkeys
        obtain ⟨jl, msg0, hmsg0, hhash⟩ := (Finset.mem_filter.mp hkeys).2
        have hmsg_lb : 2 ^ bCur ≤
            optAccCountAfterMsg G (j := j) (d := d') (by omega) (simPrefixToPriv trSim) msg0 :=
          (Finset.mem_filter.mp hmsg0).2.1
        obtain ⟨rep0, _, hrep0_eq⟩ := Finset.exists_mem_eq_sup
          (s := (Finset.univ : Finset (Fin (2 ^ b))))
          ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
          (fun y : Fin (2 ^ b) =>
            optAccCountRem G (j := j + 1) (d := d') (by omega)
              (snocPrefix (simPrefixToPriv trSim) (msg0, y)))
        have hsub_lb : 2 ^ bCur ≤
            optAccCountRem G (j := j + 1) (d := d') (by omega)
              (snocPrefix (simPrefixToPriv trSim) (msg0, rep0)) := by
          rw [← hrep0_eq]; exact hmsg_lb
        have hex_nextB : ∃ nextB : Nat, nextB ≤ m ∧
            ∀ {d'' : Nat} (hd' : d' = d'' + 1),
              2 ^ (bCur - (nextB + bucketLogOverhead m)) ≤
                (pow2Bucket (optAccCountAfterMsg G (j := j + 1) (d := d'') (by omega)
                  (snocPrefix (simPrefixToPriv trSim) (msg0, rep0))) nextB).card := by
          cases d' with
          | zero => exact ⟨0, Nat.zero_le m, fun hd' => by cases hd'⟩
          | succ d'' =>
              have hmax_m : ∀ msg1 : Fin (2 ^ a),
                  optAccCountAfterMsg G (j := j + 1) (d := d'') (by omega)
                    (snocPrefix (simPrefixToPriv trSim) (msg0, rep0)) msg1 ≤ 2 ^ m := fun msg1 =>
                Finset.sup_le fun rep1 _ =>
                  (optAccCountRem_le_consCoins G (j := j + 2) (d := d'') (by omega) _).trans
                    ((Finset.card_filter_le _ _).trans (by simp))
              obtain ⟨bNext, hbNext⟩ := exists_heaviest_pow2_bucket_exp
                (optAccCountAfterMsg G (j := j + 1) (d := d'') (by omega)
                  (snocPrefix (simPrefixToPriv trSim) (msg0, rep0))) hmax_m hsub_lb
              refine ⟨bNext.val, Nat.lt_succ_iff.mp bNext.isLt, fun hd' => by cases hd'; exact hbNext⟩
        obtain ⟨nextB, hnextB_le, hnextB_spec⟩ := hex_nextB
        let aCur : Fin (2 ^ gs86SimCoinBits s m a) := (splitIdx s (m * (a + m + 1))).symm keys
        let y0 := mkLayerReply s m a b jl msg0 rep0 nextB
        let trNext := snocPrefix trSim (aCur, y0)
        have hdec := decode_mkLayerReply s m a b hs jl msg0 rep0 hnextB_le
        have hpriv_next : simPrefixToPriv trNext = snocPrefix (simPrefixToPriv trSim) (msg0, rep0) := by
          dsimp only [trNext]
          rw [simPrefixToPriv_snoc trSim aCur y0, hdec.2.1, hdec.2.2.1,
            idxOfWord_wordOfIdx, idxOfWord_wordOfIdx]
        have hOk_next : simPrefixHashesOk hs trNext := by
          intro t
          refine Fin.lastCases ?_ (fun t' => ?_) t
          · simp only [Fin.val_last]; dsimp only [trNext]
            rw [simBucketAt_snoc_le trSim aCur y0 j (by omega),
              simBucketAt_snoc_le trSim aCur y0 (j + 1) le_rfl]
            have hlast : (⟨j + 1, by omega⟩ : Fin (j + 2)) = Fin.last (j + 1) := by ext; simp
            rw [hlast, snocPrefix_last, hdec.1, hdec.2.1, gs86GetKey_splitIdx]; exact hhash
          · simp only [Fin.val_castSucc]; dsimp only [trNext]
            rw [simBucketAt_snoc_le trSim aCur y0 t'.val (by omega),
              simBucketAt_snoc_le trSim aCur y0 (t'.val + 1) (by omega),
              snocPrefix_mk_lt trSim (aCur, y0) (t'.val + 1) (by omega)]
            exact hOk t'
        have hih := ih (j := j + 1) (by omega) trNext hOk_next
          (fun hd' => by rw [simBucketAt_snoc_le trSim aCur y0 (j + 1) le_rfl, hpriv_next]; subst hd'; exact hsub_lb)
          (fun {d''} hd' => by
            rw [simBucketAt_snoc_le trSim aCur y0 (j + 1) le_rfl,
              simBucketAt_snoc_last trSim aCur y0, hdec.2.2.2, hpriv_next]
            exact hnextB_spec hd')
        exact hih.trans (Finset.le_sup' (f := fun y =>
          optAccProbPubRem (gs86SimFinGame G s hs) (j := j + 2) (d := d' + 1) (by omega)
            (snocPrefix trSim ((splitIdx s (m * (a + m + 1))).symm keys, y)))
          (Finset.mem_univ y0))
      have hstep_prob :
          gf2ParallelHitProb s a tj (m * (a + m + 1)) Sb *
            (1 - ((d' + 1 : Nat) : ℚ) * ((1 / 2 : ℚ) ^ s)) ≤
          optAccProbPubRem (gs86SimFinGame G s hs) (j := j + 1) (d := d' + 2) (by omega) trSim := by
        unfold gf2ParallelHitProb optAccProbPubRem
        change ((HitKeys.card : ℚ) / ((2 : ℚ) ^ gs86SimCoinBits s m a)) * _ ≤
          _ / ((2 : ℚ) ^ gs86SimCoinBits s m a)
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [gs86Sim_reidx]
        calc
          (HitKeys.card : ℚ) * (1 - ((d' + 1 : Nat) : ℚ) * ((1 / 2 : ℚ) ^ s))
              = ∑ _keys ∈ HitKeys, (1 - ((d' + 1 : Nat) : ℚ) * ((1 / 2 : ℚ) ^ s)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ keys ∈ HitKeys,
                Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
                  (fun y0 : Fin (2 ^ gs86SimRepBits s m a b) =>
                    optAccProbPubRem (gs86SimFinGame G s hs) (j := j + 2) (d := d' + 1) (by omega)
                      (snocPrefix trSim ((splitIdx s (m * (a + m + 1))).symm keys, y0))) :=
                Finset.sum_le_sum hcont_ge
          _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun keys =>
                le_trans (optAccProbPubRem_nonneg _ _ _)
                  (Finset.le_sup' (f := fun y0 =>
                    optAccProbPubRem (gs86SimFinGame G s hs) (j := j + 2) (d := d' + 1) (by omega)
                      (snocPrefix trSim ((splitIdx s (m * (a + m + 1))).symm keys, y0)))
                    (Finset.mem_univ ⟨0, Nat.pow_pos (by decide)⟩))
      have hcast : ((d' + 1 + 1 : Nat) : ℚ) = ((d' + 1 : Nat) : ℚ) + 1 := by push_cast; ring
      rw [hcast]
      have hnn : 0 ≤ ((d' + 1 : Nat) : ℚ) * ((1 / 2 : ℚ) ^ s) := by positivity
      by_cases hneg : 1 - ((d' + 1 : Nat) : ℚ) * ((1 / 2 : ℚ) ^ s) ≤ 0
      · have h0 := optAccProbPubRem_nonneg (gs86SimFinGame G s hs) (j := j + 1) (d := d' + 2) (by omega) trSim
        have h1 : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ s := by positivity
        nlinarith
      · push Not at hneg
        have hmul := mul_le_mul_of_nonneg_right hpar_ge (le_of_lt hneg)
        have hprod_lb :
            1 - (((d' + 1 : Nat) : ℚ) + 1) * ((1 / 2 : ℚ) ^ s) ≤
              (1 - (1 / 2 : ℚ) ^ s) * (1 - ((d' + 1 : Nat) : ℚ) * ((1 / 2 : ℚ) ^ s)) := by
          have : (0 : ℚ) ≤ ((1 / 2 : ℚ) ^ s) * (((d' + 1 : Nat) : ℚ) * ((1 / 2 : ℚ) ^ s)) := by positivity
          linarith
        exact hprod_lb.trans (hmul.trans hstep_prob)

/-- **Completeness of `gs86SimFinGame` (`gs86SimFinGame_complete`):**
Whenever `2 ^ (m - 1) ≤ optAccCount G`, the `(k + 2)`-round public-coin simulator achieves
acceptance probability `≥ 1 - (k + 1) / 2^s`. -/
theorem gs86SimFinGame_complete {k m a b : Nat} (G : FinPrivateGame k m a b)
    (s : Nat) (hs : 0 < s) (hc : 2 ^ (m - 1) ≤ optAccCount G) :
    1 - ((k + 1 : Nat) : ℚ) * ((1 / 2 : ℚ) ^ s) ≤ optAccProbPubFin (gs86SimFinGame G s hs) := by
  have hex_b0 : ∃ b0 : Nat, b0 ≤ m ∧
      ∀ {d' : Nat} (hk : k = d' + 1),
        2 ^ ((m - 1) - (b0 + bucketLogOverhead m)) ≤
          (pow2Bucket (optAccCountAfterMsg G (j := 0) (d := d') (by omega)
            (emptyPrefix a b)) b0).card := by
    cases k with
    | zero => exact ⟨0, Nat.zero_le m, fun hk => by cases hk⟩
    | succ d' =>
        have hmax_m : ∀ msg0 : Fin (2 ^ a),
            optAccCountAfterMsg G (j := 0) (d := d') (by omega) (emptyPrefix a b) msg0 ≤ 2 ^ m := by
          intro msg0
          refine Finset.sup_le fun rep0 _ => ?_
          have hle1 := optAccCountRem_le_consCoins G (j := 1) (d := d') (by omega)
            (snocPrefix (emptyPrefix a b) (msg0, rep0))
          exact hle1.trans ((Finset.card_filter_le _ _).trans (by simp))
        obtain ⟨b0, hb0⟩ := exists_heaviest_pow2_bucket_exp
          (optAccCountAfterMsg G (j := 0) (d := d') (by omega) (emptyPrefix a b))
          hmax_m hc
        refine ⟨b0.val, Nat.lt_succ_iff.mp b0.isLt, fun hk => ?_⟩
        cases hk; exact hb0
  obtain ⟨b0, hb0_le, hb0_spec⟩ := hex_b0
  let yInit := mkInitBucketReply s m a b b0
  unfold optAccProbPubFin optAccProbPubRem
  rw [le_div_iff₀ (by positivity)]
  calc
    (1 - ((k + 1 : Nat) : ℚ) * ((1 / 2 : ℚ) ^ s)) * (2 : ℚ) ^ gs86SimCoinBits s m a
        = ∑ _a0 : Fin (2 ^ gs86SimCoinBits s m a),
            (1 - ((k + 1 : Nat) : ℚ) * ((1 / 2 : ℚ) ^ s)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
            Nat.cast_ofNat, mul_comm]
    _ ≤ ∑ a0 : Fin (2 ^ gs86SimCoinBits s m a),
          Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
            (fun y0 : Fin (2 ^ gs86SimRepBits s m a b) =>
              optAccProbPubRem (gs86SimFinGame G s hs) (j := 1) (d := k + 1) (by omega)
                (snocPrefix (emptyPrefix _ _) (a0, y0))) := by
          refine Finset.sum_le_sum fun a0 _ => ?_
          let tr0 := snocPrefix (emptyPrefix (gs86SimCoinBits s m a) (gs86SimRepBits s m a b))
            (a0, yInit)
          have h0 : simPrefixHashesOk hs tr0 := fun t => Fin.elim0 t
          have hpriv0 : simPrefixToPriv tr0 = emptyPrefix a b := by funext t; exact Fin.elim0 t
          have hb_at0 : simBucketAt tr0 0 (Nat.zero_le 1) = m - 1 := by simp [simBucketAt]
          have hb_at1 : simBucketAt tr0 1 le_rfl = b0 := by
            unfold simBucketAt
            simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceDIte]
            have hlast : (⟨0, by omega⟩ : Fin 1) = Fin.last 0 := by ext; rfl
            dsimp only [tr0]
            rw [hlast, snocPrefix_last]
            exact mkInitBucketReply_decode s m a b hb0_le
          have hind := gs86SimFinGame_complete_ind G s hs (j := 0) (d := k) (Nat.zero_add k) tr0 h0
            (fun hk0 => by
              rw [hb_at0, hpriv0]
              subst hk0
              exact hc)
            (fun {d'} hk => by
              rw [hb_at0, hb_at1, hpriv0]
              exact hb0_spec hk)
          exact hind.trans (Finset.le_sup' (f := fun y0 =>
            optAccProbPubRem (gs86SimFinGame G s hs) (j := 1) (d := k + 1) (by omega)
              (snocPrefix (emptyPrefix _ _) (a0, y0))) (Finset.mem_univ yInit))

/-- Inductive soundness of `gs86SimFinGame`: tracks ratio `ρ` against step multiplier
`F = 16 * (m + 1) * s * (k + 1)`. -/
private theorem gs86SimFinGame_sound_ind {k m a b : Nat} (G : FinPrivateGame k m a b)
    (s : Nat) (hs : 0 < s) :
    let F : ℚ := 16 * ((m + 1 : Nat) : ℚ) * (s : ℚ) * ((k + 1 : Nat) : ℚ)
    ∀ {j d : Nat} (h : j + d = k)
      (trSim : ConvPrefix (j + 1) (gs86SimCoinBits s m a) (gs86SimRepBits s m a b))
      (ρ : ℚ), 0 < ρ →
      (optAccCountRem G h (simPrefixToPriv trSim) : ℚ) ≤
        ρ * (2 : ℚ) ^ simBucketAt trSim j (by omega) →
      optAccProbPubRem (gs86SimFinGame G s hs) (j := j + 1) (d := d + 1) (by omega) trSim ≤
        (d : ℚ) / (4 * ((k + 1 : Nat) : ℚ)) + (s : ℚ) * F ^ d * ρ := by
  intro F j d
  have hFpos : 0 < F := by dsimp only [F]; positivity
  induction d generalizing j with
  | zero =>
      intro h trSim ρ hρ hratio
      have hjk : j = k := by omega
      subst hjk
      set eLeaf := simBucketAt trSim j (by omega)
      let Sleaf : Finset (Fin (2 ^ m)) := accCoins G rfl (simPrefixToPriv trSim)
      have hkey_le : eLeaf * (m + 1) ≤ m * (a + m + 1) :=
        Nat.mul_le_mul (simBucketAt_le trSim j (by omega)) (by omega)
      have hpar_le := gf2ParallelHitProb_le s m eLeaf (m * (a + m + 1)) hkey_le Sleaf
      have hleaf_ub :
          optAccProbPubRem (gs86SimFinGame G s hs) (j := j + 1) (d := 1) (by omega) trSim ≤
            gf2ParallelHitProb s m eLeaf (m * (a + m + 1)) Sleaf := by
        unfold optAccProbPubRem gf2ParallelHitProb
        change _ / ((2 : ℚ) ^ gs86SimCoinBits s m a) ≤ _ / ((2 : ℚ) ^ gs86SimCoinBits s m a)
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [gs86Sim_reidx]
        let HitKeys := Finset.univ.filter fun keys : Fin s → Fin (2 ^ (m * (a + m + 1))) =>
          ∃ jl : Fin s, ∃ r ∈ Sleaf,
            gf2Hash m eLeaf (wordOfIdx (m * (a + m + 1)) (keys jl)) (wordOfIdx m r) =
              List.replicate eLeaf false
        calc
          _ ≤ ∑ keys : Fin s → Fin (2 ^ (m * (a + m + 1))),
                if keys ∈ HitKeys then (1 : ℚ) else 0 := by
                refine Finset.sum_le_sum fun keys _ => ?_
                by_cases hmem : keys ∈ HitKeys
                · simp only [hmem, ↓reduceIte]
                  exact Finset.sup'_le _ _ fun _ _ => optAccProbPubRem_le_one _ _ _
                · simp only [hmem, ↓reduceIte]
                  refine Finset.sup'_le _ _ fun y0 _ => ?_
                  unfold optAccProbPubRem
                  simp only [Fin.cast_refl, id_eq]
                  have hfalse : (gs86SimFinGame G s hs).accept
                      (fun i => (snocPrefix trSim ((splitIdx s (m * (a + m + 1))).symm keys, y0) i).1)
                      (fun i => (snocPrefix trSim ((splitIdx s (m * (a + m + 1))).symm keys, y0) i).2) = false := by
                    by_contra hne
                    obtain ⟨_, hleaf, hrmem⟩ :=
                      (gs86Sim_leaf_accept_iff G s hs trSim keys y0).mp
                        (Bool.eq_true_of_not_eq_false hne)
                    exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ keys,
                      ⟨decodeTrialIdx s hs (wordOfIdx (gs86SimRepBits s m a b) y0),
                        idxOfWord m (gs86GetLeafCoin s m (wordOfIdx (gs86SimRepBits s m a b) y0)),
                        hrmem, hleaf⟩⟩)
                  simp [hfalse]
          _ = (HitKeys.card : ℚ) := by simp
      have hcard_rat : (Sleaf.card : ℚ) ≤ ρ * (2 : ℚ) ^ eLeaf := by
        simpa [Sleaf, optAccCount_leaf] using hratio
      have hfinal_le : (s : ℚ) * (Sleaf.card : ℚ) / (2 : ℚ) ^ eLeaf ≤ (s : ℚ) * ρ := by
        rw [div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left hcard_rat (Nat.cast_nonneg s)
        linarith
      simp only [Nat.cast_zero, zero_div, zero_add, pow_zero, mul_one]
      exact hleaf_ub.trans (hpar_le.trans hfinal_le)
  | succ d' ih =>
      intro h trSim ρ hρ hratio
      set ePrev := simBucketAt trSim j (by omega)
      set bCur := simBucketAt trSim (j + 1) le_rfl
      set tj := ePrev - (bCur + bucketLogOverhead m)
      have hePrev_le : ePrev ≤ m := simBucketAt_le trSim j (by omega)
      have ht_le : tj ≤ m := Nat.le_trans (Nat.sub_le _ _) hePrev_le
      have hkey_le : tj * (a + 1) ≤ m * (a + m + 1) := Nat.mul_le_mul ht_le (by omega)
      let fMsg : Fin (2 ^ a) → Nat :=
        optAccCountAfterMsg G (j := j) (d := d') (by omega) (simPrefixToPriv trSim)
      let Heavy : Finset (Fin (2 ^ a)) :=
        Finset.univ.filter fun m0 : Fin (2 ^ a) => F * ρ * (2 : ℚ) ^ bCur ≤ (fMsg m0 : ℚ)
      have hmarkov : (Heavy.card : ℚ) / (2 : ℚ) ^ tj ≤ (4 * ((m + 1 : Nat) : ℚ)) / F :=
        card_heavy_msgs_le fMsg hρ hFpos (by simpa [fMsg, optAccCount_verifier_layer] using hratio)
      have hbad_prob : gf2ParallelHitProb s a tj (m * (a + m + 1)) Heavy ≤
          1 / (4 * ((k + 1 : Nat) : ℚ)) := by
        have h1 := gf2ParallelHitProb_le s a tj (m * (a + m + 1)) hkey_le Heavy
        have h2 : (s : ℚ) * (Heavy.card : ℚ) / (2 : ℚ) ^ tj =
            (s : ℚ) * ((Heavy.card : ℚ) / (2 : ℚ) ^ tj) := by ring
        rw [h2] at h1
        have h3 : (s : ℚ) * ((4 * ((m + 1 : Nat) : ℚ)) / F) = 1 / (4 * ((k + 1 : Nat) : ℚ)) := by
          dsimp only [F]
          have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs)
          have hm0 : ((m + 1 : Nat) : ℚ) ≠ 0 := by positivity
          have hk0 : ((k + 1 : Nat) : ℚ) ≠ 0 := by positivity
          field_simp [hs0, hm0, hk0]; ring
        exact h1.trans ((mul_le_mul_of_nonneg_left hmarkov (Nat.cast_nonneg s)).trans (le_of_eq h3))
      let BadKeys := Finset.univ.filter fun keys : Fin s → Fin (2 ^ (m * (a + m + 1))) =>
        ∃ jl : Fin s, ∃ msg0 ∈ Heavy,
          gf2Hash a tj (wordOfIdx (m * (a + m + 1)) (keys jl)) (wordOfIdx a msg0) =
            List.replicate tj false
      have hgood_bound : ∀ keys : Fin s → Fin (2 ^ (m * (a + m + 1))), keys ∉ BadKeys →
          Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
            (fun y0 : Fin (2 ^ gs86SimRepBits s m a b) =>
              optAccProbPubRem (gs86SimFinGame G s hs) (j := j + 2) (d := d' + 1) (by omega)
                (snocPrefix trSim ((splitIdx s (m * (a + m + 1))).symm keys, y0))) ≤
          (d' : ℚ) / (4 * ((k + 1 : Nat) : ℚ)) + (s : ℚ) * F ^ (d' + 1) * ρ := by
        intro keys hnotbad
        refine Finset.sup'_le _ _ fun y0 _ => ?_
        let aCur := (splitIdx s (m * (a + m + 1))).symm keys
        let trNext := snocPrefix trSim (aCur, y0)
        let repW := wordOfIdx (gs86SimRepBits s m a b) y0
        let msgW := gs86GetMsg s a repW
        let msg0 := idxOfWord a msgW
        let rep0 := idxOfWord b (gs86GetReply s a b repW)
        let jl := decodeTrialIdx s hs repW
        by_cases hhash : gf2Hash a tj (wordOfIdx (m * (a + m + 1)) (keys jl)) (wordOfIdx a msg0) =
            List.replicate tj false
        · have hnotH : msg0 ∉ Heavy := fun hH =>
            hnotbad (Finset.mem_filter.mpr ⟨Finset.mem_univ keys, ⟨jl, msg0, hH, hhash⟩⟩)
          have hlt : (fMsg msg0 : ℚ) < F * ρ * (2 : ℚ) ^ bCur := by
            by_contra hge
            push Not at hge
            exact hnotH (Finset.mem_filter.mpr ⟨Finset.mem_univ msg0, hge⟩)
          have hsub_le :
              (optAccCountRem G (j := j + 1) (d := d') (by omega) (simPrefixToPriv trNext) : ℚ) ≤
                (F * ρ) * (2 : ℚ) ^ simBucketAt trNext (j + 1) (by omega) := by
            have hpriv : simPrefixToPriv trNext = snocPrefix (simPrefixToPriv trSim) (msg0, rep0) :=
              simPrefixToPriv_snoc trSim aCur y0
            have hb_eq : simBucketAt trNext (j + 1) (by omega) = bCur :=
              simBucketAt_snoc_le trSim aCur y0 (j + 1) le_rfl
            rw [hpriv, hb_eq]
            have hsup : optAccCountRem G (j := j + 1) (d := d') (by omega)
                (snocPrefix (simPrefixToPriv trSim) (msg0, rep0)) ≤ fMsg msg0 :=
              Finset.le_sup (f := fun y : Fin (2 ^ b) =>
                optAccCountRem G (j := j + 1) (d := d') (by omega)
                  (snocPrefix (simPrefixToPriv trSim) (msg0, y))) (Finset.mem_univ rep0)
            have hq : (optAccCountRem G (j := j + 1) (d := d') (by omega)
                (snocPrefix (simPrefixToPriv trSim) (msg0, rep0)) : ℚ) ≤ (fMsg msg0 : ℚ) := by
              exact_mod_cast hsup
            linarith
          have hih := ih (j := j + 1) (by omega) trNext (F * ρ) (mul_pos hFpos hρ) hsub_le
          have hpow : (s : ℚ) * F ^ d' * (F * ρ) = (s : ℚ) * F ^ (d' + 1) * ρ := by
            rw [pow_succ]; ring
          rw [hpow] at hih
          exact hih
        · -- Round-`j` hash check fails, so every completion evaluates to `false`!
          have hzero : optAccProbPubRem (gs86SimFinGame G s hs) (j := j + 2) (d := d' + 1)
              (by omega) trNext = 0 := by
            refine optAccProbPubRem_eq_zero_of_all_false (gs86SimFinGame G s hs)
              (j := j + 2) (d := d' + 1) (by omega) trNext fun as bs hmatch => ?_
            dsimp only [gs86SimFinGame]
            rw [decide_eq_false_iff_not]
            rintro ⟨hall_hash, _, _, _⟩
            have hj_hash := hall_hash ⟨j, by omega⟩
            have hmatch_j1 := hmatch (Fin.last (j + 1))
            have ha_eq : as ⟨j + 1, by omega⟩ = aCur := by
              simpa [trNext, snocPrefix_last] using hmatch_j1.1
            have hb_eq : bs ⟨j + 1, by omega⟩ = y0 := by
              simpa [trNext, snocPrefix_last] using hmatch_j1.2
            have hbAt_eq : ∀ (idx : Nat) (hidx : idx ≤ j + 1),
                (if h0 : idx = 0 then m - 1
                 else if hlt : idx ≤ k then
                   gs86GetNextBucket s m a b (wordOfIdx (gs86SimRepBits s m a b)
                     (bs ⟨idx - 1, by omega⟩))
                 else 0) = simBucketAt trSim idx hidx := by
              intro idx hidx
              unfold simBucketAt
              by_cases h0 : idx = 0
              · simp [h0]
              · have hlt : idx ≤ k := by omega
                simp only [h0, hlt, ↓reduceDIte]
                have hm := (hmatch ⟨idx - 1, by omega⟩).2
                have htr : trNext ⟨idx - 1, by omega⟩ = trSim ⟨idx - 1, by omega⟩ :=
                  snocPrefix_mk_lt trSim _ (idx - 1) (by omega) _
                rw [hm, htr]
            rw [hbAt_eq j (by omega), hbAt_eq (j + 1) le_rfl, ha_eq, hb_eq, gs86GetKey_splitIdx] at hj_hash
            exact hhash hj_hash
          rw [hzero]; positivity
      unfold optAccProbPubRem
      rw [gs86Sim_reidx]
      set B : ℚ := (d' : ℚ) / (4 * ((k + 1 : Nat) : ℚ)) + (s : ℚ) * F ^ (d' + 1) * ρ
      have hsum_ub :
          ∑ keys : Fin s → Fin (2 ^ (m * (a + m + 1))),
            Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
              (fun y0 : Fin (2 ^ gs86SimRepBits s m a b) =>
                optAccProbPubRem (gs86SimFinGame G s hs) (j := j + 2) (d := d' + 1) (by omega)
                  (snocPrefix trSim ((splitIdx s (m * (a + m + 1))).symm keys, y0))) ≤
          (BadKeys.card : ℚ) + ((2 : ℚ) ^ gs86SimCoinBits s m a) * B := by
        calc
          _ ≤ ∑ keys : Fin s → Fin (2 ^ (m * (a + m + 1))),
                ((if keys ∈ BadKeys then (1 : ℚ) else 0) + B) := by
                refine Finset.sum_le_sum fun keys _ => ?_
                by_cases hmem : keys ∈ BadKeys
                · simp only [hmem, ↓reduceIte]
                  have h1 : Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
                      (fun y0 => optAccProbPubRem (gs86SimFinGame G s hs) (j := j + 2)
                        (d := d' + 1) (by omega)
                        (snocPrefix trSim ((splitIdx s (m * (a + m + 1))).symm keys, y0))) ≤ 1 :=
                    Finset.sup'_le _ _ fun y0 _ => optAccProbPubRem_le_one _ _ _
                  have hBnn : 0 ≤ B := by dsimp only [B]; positivity
                  linarith
                · simp only [hmem, ↓reduceIte, zero_add]
                  exact hgood_bound keys hmem
          _ = (BadKeys.card : ℚ) + ((2 : ℚ) ^ gs86SimCoinBits s m a) * B := by
                rw [Finset.sum_add_distrib]
                congr 1
                · simp
                · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
                    ← pow_mul, mul_comm (m * (a + m + 1)) s]; rfl
      have hdiv_ub :
          ((BadKeys.card : ℚ) + ((2 : ℚ) ^ gs86SimCoinBits s m a) * B) /
            ((2 : ℚ) ^ gs86SimCoinBits s m a) =
          gf2ParallelHitProb s a tj (m * (a + m + 1)) Heavy + B := by
        dsimp only [BadKeys]
        unfold gf2ParallelHitProb gs86SimCoinBits
        have h2pos : (2 : ℚ) ^ (s * (m * (a + m + 1))) ≠ 0 := by positivity
        field_simp [h2pos]
      have h1 := div_le_div_of_nonneg_right hsum_ub (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ gs86SimCoinBits s m a)
      rw [hdiv_ub] at h1
      have hadd_frac :
          1 / (4 * ((k + 1 : Nat) : ℚ)) + (d' : ℚ) / (4 * ((k + 1 : Nat) : ℚ)) =
            ((d' + 1 : Nat) : ℚ) / (4 * ((k + 1 : Nat) : ℚ)) := by
        push_cast; ring
      dsimp only [B] at h1
      linarith

/-- **Soundness of `gs86SimFinGame` (`gs86SimFinGame_sound`):**
For any `ε > 0`, if `(optAccCount G : ℚ) / 2^m ≤ ε`, then
`optAccProbPubFin (gs86SimFinGame G s hs) ≤ k / (4 * (k + 1)) + 2 * s * F^k * ε`
where `F = 16 * (m + 1) * s * (k + 1)`. -/
theorem gs86SimFinGame_sound {k m a b : Nat} (G : FinPrivateGame k m a b)
    (s : Nat) (hs : 0 < s) {ε : ℚ} (hε : 0 < ε)
    (hsnd : (optAccCount G : ℚ) / ((2 : ℚ) ^ m) ≤ ε) :
    optAccProbPubFin (gs86SimFinGame G s hs) ≤
      (k : ℚ) / (4 * ((k + 1 : Nat) : ℚ)) +
        (s : ℚ) * (16 * ((m + 1 : Nat) : ℚ) * (s : ℚ) * ((k + 1 : Nat) : ℚ)) ^ k * (2 * ε) := by
  have hratio0 : (optAccCount G : ℚ) ≤ (2 * ε) * (2 : ℚ) ^ (m - 1) := by
    have h2m : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [div_le_iff₀ h2m] at hsnd
    cases m with
    | zero =>
        simp only [Nat.zero_sub, pow_zero, mul_one] at hsnd ⊢
        linarith
    | succ m' =>
        simp only [Nat.add_sub_cancel]
        rw [pow_succ'] at hsnd
        linarith
  unfold optAccProbPubFin optAccProbPubRem
  rw [div_le_iff₀ (by positivity)]
  set U : ℚ := (k : ℚ) / (4 * ((k + 1 : Nat) : ℚ)) +
    (s : ℚ) * (16 * ((m + 1 : Nat) : ℚ) * (s : ℚ) * ((k + 1 : Nat) : ℚ)) ^ k * (2 * ε)
  calc
    ∑ a0 : Fin (2 ^ gs86SimCoinBits s m a),
        Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
          (fun y0 : Fin (2 ^ gs86SimRepBits s m a b) =>
            optAccProbPubRem (gs86SimFinGame G s hs) (j := 1) (d := k + 1) (by omega)
              (snocPrefix (emptyPrefix _ _) (a0, y0)))
        ≤ ∑ _a0 : Fin (2 ^ gs86SimCoinBits s m a), U := by
          refine Finset.sum_le_sum fun a0 _ => Finset.sup'_le _ _ fun y0 _ => ?_
          let tr0 := snocPrefix (emptyPrefix (gs86SimCoinBits s m a) (gs86SimRepBits s m a b))
            (a0, y0)
          have hpriv0 : simPrefixToPriv tr0 = emptyPrefix a b := by funext t; exact Fin.elim0 t
          have hb0 : simBucketAt tr0 0 (Nat.zero_le 1) = m - 1 := by simp [simBucketAt]
          exact gs86SimFinGame_sound_ind G s hs (j := 0) (d := k) (Nat.zero_add k) tr0 (2 * ε)
            (by linarith) (by rw [hpriv0, hb0]; exact hratio0)
    _ = U * (2 : ℚ) ^ gs86SimCoinBits s m a := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
            Nat.cast_ofNat, mul_comm]

/-- **Arbitrary-Round Quantitative Goldwasser–Sipser Simulation (`gs86_poly_round_simulation_game`):**
For EVERY round count `k : Nat` (constant or polynomial `k(n)`), any `s ≥ 1`, and any amplified
private-coin game `G` with completeness `≥ 1 - ε` (`ε ≤ 1/2`) and soundness `≤ ε` (`ε > 0`), the
`(k + 2)`-round public-coin simulator `gs86SimFinGame G s hs` satisfies both quantitative bounds
simultaneously over `ℚ`. -/
theorem gs86_poly_round_simulation_game {k m a b : Nat} (G : FinPrivateGame k m a b)
    (s : Nat) (hs : 0 < s) {ε : ℚ} (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2) :
    (1 - ε ≤ (optAccCount G : ℚ) / ((2 : ℚ) ^ m) →
      1 - ((k + 1 : Nat) : ℚ) * ((1 / 2 : ℚ) ^ s) ≤ optAccProbPubFin (gs86SimFinGame G s hs)) ∧
    ((optAccCount G : ℚ) / ((2 : ℚ) ^ m) ≤ ε →
      optAccProbPubFin (gs86SimFinGame G s hs) ≤
        (k : ℚ) / (4 * ((k + 1 : Nat) : ℚ)) +
          (s : ℚ) * (16 * ((m + 1 : Nat) : ℚ) * (s : ℚ) * ((k + 1 : Nat) : ℚ)) ^ k * (2 * ε)) := by
  refine ⟨fun hc => gs86SimFinGame_complete G s hs ?_, gs86SimFinGame_sound G s hs hε0⟩
  have h2m : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [le_div_iff₀ h2m] at hc
  cases m with
  | zero =>
      simp only [Nat.zero_sub, pow_zero]
      have hpos : (0 : ℚ) < (optAccCount G : ℚ) := by simp at hc; linarith
      exact_mod_cast (by exact_mod_cast hpos : 0 < optAccCount G)
  | succ m' =>
      simp only [Nat.add_sub_cancel]
      rw [pow_succ'] at hc
      have hq : ((2 ^ m' : Nat) : ℚ) ≤ (optAccCount G : ℚ) := by
        push_cast; nlinarith
      exact_mod_cast hq

/-! ## Section 3: Flagship Theorem 1 — Certified `PrivateIP k ⊆ PublicAM (k + 2)` -/

private theorem nat_add_one_le_two_pow (n : Nat) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

private theorem gs86_const_exp_bound (k : Nat) :
    4 * k ^ 2 + 23 * k + 100 ≤ 2 ^ (2 * k + 10) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      have hpow : 2 ^ (2 * (k + 1) + 10) = 4 * 2 ^ (2 * k + 10) := by
        rw [show 2 * (k + 1) + 10 = (2 * k + 10) + 2 by omega, Nat.pow_add]; ring
      rw [hpow]
      nlinarith

/-- Polynomial amplification exponent `u(m) = 6 * 2^(2k + 10) * (m + 1)` driving the amplified
soundness error `(8/9)^u` below the `k`-layer Goldwasser–Sipser slack factor `F^k`. -/
def gs86AmpPoly (k : Nat) (coinPoly : PolyExpr) : PolyExpr :=
  .mul (.const (6 * 2 ^ (2 * k + 10))) (.add coinPoly (.const 1))

private theorem gs86_amp_factor_works (k m : Nat) :
    let s := k + 4
    let u := 6 * 2 ^ (2 * k + 10) * (m + 1)
    ((2 / 3 : ℚ) ≤ 1 - ((k + 1 : Nat) : ℚ) * ((1 / 2 : ℚ) ^ s)) ∧
    ((8 / 9 : ℚ) ^ u ≤ 1 / 2) ∧
    ((k : ℚ) / (4 * ((k + 1 : Nat) : ℚ)) +
      (s : ℚ) * (16 * (((2 * u * m) + 1 : Nat) : ℚ) * (s : ℚ) * ((k + 1 : Nat) : ℚ)) ^ k *
        (2 * (8 / 9 : ℚ) ^ u) ≤ 1 / 3) := by
  intro s u
  have hpow_k1 : k + 1 ≤ 2 ^ k := nat_add_one_le_two_pow k
  have hcomp : (2 / 3 : ℚ) ≤ 1 - ((k + 1 : Nat) : ℚ) * ((1 / 2 : ℚ) ^ s) := by
    have hnat : 3 * (k + 1) ≤ 2 ^ s := by
      have h1 : 2 ^ s = 16 * 2 ^ k := by dsimp only [s]; rw [Nat.pow_add]; ring
      omega
    have hq : (3 : ℚ) * ((k + 1 : Nat) : ℚ) ≤ (2 : ℚ) ^ s := by exact_mod_cast hnat
    have hdiv : ((k + 1 : Nat) : ℚ) * ((1 / 2 : ℚ) ^ s) ≤ 1 / 3 := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
    linarith
  have hE_pos : 1 ≤ 2 ^ (2 * k + 10) := Nat.one_le_pow _ _ (by decide)
  have hu_ge6 : 6 ≤ u := by
    dsimp only [u]
    have h1 : 1 ≤ 2 ^ (2 * k + 10) * (m + 1) := Nat.mul_pos hE_pos (Nat.succ_pos m)
    rw [Nat.mul_assoc]; omega
  have hhalf : (8 / 9 : ℚ) ^ u ≤ 1 / 2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hu_ge6).trans (by norm_num)
  have hsnd :
      (k : ℚ) / (4 * ((k + 1 : Nat) : ℚ)) +
        (s : ℚ) * (16 * (((2 * u * m) + 1 : Nat) : ℚ) * (s : ℚ) * ((k + 1 : Nat) : ℚ)) ^ k *
          (2 * (8 / 9 : ℚ) ^ u) ≤ 1 / 3 := by
    have hk4 : (k : ℚ) / (4 * ((k + 1 : Nat) : ℚ)) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]; push_cast; linarith
    set P := 2 * k + 10; set E := 2 ^ P
    have hs1 : s ≤ 2 ^ (k + 3) := nat_add_one_le_two_pow (k + 3)
    have h24s : 24 * s ≤ 2 ^ (k + 9) := by
      have : 2 ^ (k + 9) = 64 * 2 ^ (k + 3) := by
        rw [show k + 9 = (k + 3) + 6 by omega, Nat.pow_add]; ring
      omega
    have hbase : 16 * (2 * u * m + 1) * s * (k + 1) ≤ 2 ^ (2 * k + 12 + P + 2 * m) := by
      have hu_m : 2 * u * m + 1 ≤ 16 * (E + 1) * (m + 1) ^ 2 := by
        have h1 : 2 * u * m = 12 * E * ((m + 1) * m) := by dsimp only [u, E, P]; ring
        have h2 : (m + 1) * m ≤ (m + 1) ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul_left (m + 1) (Nat.le_succ m)
        have h3 := Nat.mul_le_mul_left (12 * E) h2
        have h4 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos m)
        have h5 : 16 * (E + 1) * (m + 1) ^ 2 = 16 * E * (m + 1) ^ 2 + 16 * (m + 1) ^ 2 := by ring
        have h6 : 12 * E * (m + 1) ^ 2 ≤ 16 * E * (m + 1) ^ 2 := by
          have : 12 * (E * (m + 1) ^ 2) ≤ 16 * (E * (m + 1) ^ 2) := by omega
          simpa [Nat.mul_assoc] using this
        omega
      have h256 : 256 * s * (k + 1) ≤ 2 ^ (2 * k + 11) :=
        (Nat.mul_le_mul (Nat.mul_le_mul_left 256 hs1) hpow_k1).trans_eq (by
          rw [show (256 : Nat) = 2 ^ 8 by norm_num, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega)
      have hE1 : E + 1 ≤ 2 ^ (P + 1) := by
        have : 1 ≤ 2 ^ P := Nat.one_le_pow _ _ (by decide)
        change 2 ^ P + 1 ≤ 2 ^ (P + 1); rw [Nat.pow_succ 2 P]; omega
      have hm2 : (m + 1) ^ 2 ≤ 2 ^ (2 * m) :=
        (Nat.pow_le_pow_left (nat_add_one_le_two_pow m) 2).trans_eq (by rw [← Nat.pow_mul, mul_comm])
      calc 16 * (2 * u * m + 1) * s * (k + 1)
          ≤ 16 * (16 * (E + 1) * (m + 1) ^ 2) * s * (k + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hu_m))
        _ = (256 * s * (k + 1)) * (E + 1) * (m + 1) ^ 2 := by ring
        _ ≤ 2 ^ (2 * k + 11) * 2 ^ (P + 1) * 2 ^ (2 * m) :=
            Nat.mul_le_mul (Nat.mul_le_mul h256 hE1) hm2
        _ = 2 ^ (2 * k + 12 + P + 2 * m) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have hexp_le : (k + 9) + k * (2 * k + 12 + P + 2 * m) ≤ E * (m + 1) := by
      have hconst := gs86_const_exp_bound k
      have hE2k : 2 * k ≤ E := (show 2 * k ≤ 4 * k ^ 2 + 23 * k + 100 by omega).trans hconst
      have h1 : (k + 9) + k * (2 * k + 12 + P) ≤ E := by
        have : (k + 9) + k * (2 * k + 12 + (2 * k + 10)) = 4 * k ^ 2 + 23 * k + 9 := by ring
        dsimp only [E, P] at this hconst ⊢; omega
      have h2 : k * (2 * m) ≤ E * m := by
        calc k * (2 * m) = (2 * k) * m := by ring
          _ ≤ E * m := Nat.mul_le_mul_right m hE2k
      have h3 : (k + 9) + k * (2 * k + 12 + P + 2 * m) =
          ((k + 9) + k * (2 * k + 12 + P)) + k * (2 * m) := by ring
      have h4 : E * (m + 1) = E + E * m := by ring
      omega
    have hnat_tot : 24 * s * (16 * (2 * u * m + 1) * s * (k + 1)) ^ k ≤ 2 ^ (E * (m + 1)) :=
      (Nat.mul_le_mul h24s (Nat.pow_le_pow_left hbase k)).trans
        ((by rw [← Nat.pow_mul, mul_comm _ k, ← Nat.pow_add] : _ = _).le.trans
          (Nat.pow_le_pow_right (by decide) hexp_le))
    have hq_tot :
        (24 : ℚ) * (s : ℚ) * (16 * (((2 * u * m) + 1 : Nat) : ℚ) * (s : ℚ) * ((k + 1 : Nat) : ℚ)) ^ k ≤
          (9 / 8 : ℚ) ^ u :=
      (by exact_mod_cast hnat_tot : _ ≤ (2 : ℚ) ^ (E * (m + 1))).trans
        ((pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℚ) ≤ (9 / 8 : ℚ) ^ 6) _).trans_eq
          (by rw [← pow_mul]; congr 1; dsimp only [u, E, P]; ring))
    have hinv : (9 / 8 : ℚ) ^ u * (8 / 9 : ℚ) ^ u = 1 := by rw [← mul_pow]; norm_num
    have hmul := mul_le_mul_of_nonneg_right hq_tot (by positivity : (0 : ℚ) ≤ (8 / 9 : ℚ) ^ u)
    rw [hinv] at hmul; linarith
  exact ⟨hcomp, hhalf, hsnd⟩

/-- Certified `CorePolyTimeFn` `(k + 2)`-round public-coin simulator protocol
`gs86SimProtocol V s hs` implementing Goldwasser–Sipser's bucketed `GF(2)` set lower-bound
simulation of any `PrivateIPProtocol k`. -/
def gs86SimProtocol {k : Nat} (V : PrivateIPProtocol k) (s : Nat) (hs : 0 < s) :
    PublicAMProtocol (k + 2) where
  coinPoly := .mul (.const s) (.mul V.coinPoly (.add (.add V.msgPoly V.coinPoly) (.const 1)))
  repPoly := .add (.add (.add (.const s) V.msgPoly) V.repPoly) V.coinPoly
  accept := fun x as bs =>
    let m := V.coinLen x
    let a := V.msgLen x
    let b := V.repLen x
    let bAt : Nat → Nat := fun idx =>
      if idx = 0 then m - 1
      else if hlt : idx ≤ k then gs86GetNextBucket s m a b (bs ⟨idx - 1, by omega⟩)
      else 0
    let rLeaf := gs86GetLeafCoin s m (bs ⟨k + 1, by omega⟩)
    let allHashOk : Bool :=
      decide (∀ i : Fin k,
        let ti := bAt i.val - (bAt (i.val + 1) + bucketLogOverhead m)
        let repW := bs ⟨i.val + 1, by omega⟩
        let ji := decodeTrialIdx s hs repW
        let keyi := gs86GetKey m a (as ⟨i.val + 1, by omega⟩) ji.val
        let msgi := gs86GetMsg s a repW
        gf2Hash a ti keyi msgi = List.replicate ti false)
    let leafHashOk : Bool :=
      let eLeaf := bAt k
      let repW := bs ⟨k + 1, by omega⟩
      let jl := decodeTrialIdx s hs repW
      let keyL := gs86GetKey m a (as ⟨k + 1, by omega⟩) jl.val
      decide (gf2Hash m eLeaf keyL rLeaf = List.replicate eLeaf false)
    let allMsgOk : Bool :=
      decide (∀ i : Fin k,
        V.nextMsg i x rLeaf (fun l => gs86GetReply s a b (bs ⟨l.val + 1, by omega⟩)) =
          gs86GetMsg s a (bs ⟨i.val + 1, by omega⟩))
    let verOk : Bool :=
      V.accept x rLeaf (fun i => gs86GetReply s a b (bs ⟨i.val + 1, by omega⟩))
    allHashOk && leafHashOk && allMsgOk && verOk
  core_accept := by
    let xFn : Word → Word := fun z => fstWord (fstWord z)
    let asFn : Word → Word := fun z => sndWord (fstWord z)
    let bsFn : Word → Word := fun z => sndWord z
    let mU : Word → Word := fun z => List.replicate (V.coinPoly.eval (xFn z).length) true
    let aU : Word → Word := fun z => List.replicate (V.msgPoly.eval (xFn z).length) true
    let bU : Word → Word := fun z => List.replicate (V.repPoly.eval (xFn z).length) true
    have hx : CorePolyTimeFn xFn := core_fst_of core_fst
    have has : CorePolyTimeFn asFn := core_snd_of core_fst
    have hbs : CorePolyTimeFn bsFn := core_snd
    have hmU : CorePolyTimeFn mU := core_polyExpr_unary V.coinPoly hx
    have haU : CorePolyTimeFn aU := core_polyExpr_unary V.msgPoly hx
    have hbU : CorePolyTimeFn bU := core_polyExpr_unary V.repPoly hx
    let sU : Word → Word := fun _ => List.replicate s true
    let sm1U : Word → Word := fun _ => List.replicate (s - 1) true
    let saU : Word → Word := fun z => sU z ++ aU z
    let sabU : Word → Word := fun z => saU z ++ bU z
    let keyLenU : Word → Word := fun z => btUnaryMul (mU z) (aU z ++ mU z ++ [true])
    let overU : Word → Word := fun z => unaryLog2 (mU z ++ [true]) ++ [true, true]
    have hsU : CorePolyTimeFn sU := core_const _
    have hsm1U : CorePolyTimeFn sm1U := core_const _
    have hsaU : CorePolyTimeFn saU := core_append hsU haU
    have hsabU : CorePolyTimeFn sabU := core_append hsaU hbU
    have hkeyLenU : CorePolyTimeFn keyLenU :=
      core_btUnaryMul hmU (core_append (core_append haU hmU) (core_const [true]))
    have hoverU : CorePolyTimeFn overU :=
      core_append (core_unaryLog2 (core_append hmU (core_const [true]))) (core_const [true, true])
    let aAt : Fin (k + 2) → Word → Word := fun idx z => unpackWord idx (asFn z)
    let bAtW : Fin (k + 2) → Word → Word := fun idx z => unpackWord idx (bsFn z)
    have haAt : ∀ idx, CorePolyTimeFn (aAt idx) := fun idx => core_comp (core_unpackWord idx) has
    have hbAtW : ∀ idx, CorePolyTimeFn (bAtW idx) := fun idx => core_comp (core_unpackWord idx) hbs
    let bktU : Nat → Word → Word := fun idx z =>
      if idx = 0 then (mU z).drop 1
      else if hlt : idx ≤ k then
        (filterTrue ((bAtW ⟨idx - 1, by omega⟩ z).drop (sabU z).length)).take (mU z).length
      else []
    have hbktU : ∀ idx : Nat, CorePolyTimeFn (bktU idx) := by
      intro idx
      by_cases h0 : idx = 0
      · refine (core_tailW_of hmU).of_eq fun z => ?_
        simp only [bktU, h0, ↓reduceIte, List.drop_one]
      · by_cases hlt : idx ≤ k
        · refine (core_takeLen hmU (core_filterTrue (core_dropLen hsabU
            (hbAtW ⟨idx - 1, by omega⟩)))).of_eq fun z => ?_
          simp only [bktU, h0, hlt, ↓reduceIte, ↓reduceDIte]
        · refine (core_const []).of_eq fun z => ?_
          simp only [bktU, h0, hlt, ↓reduceIte, ↓reduceDIte]
    have hbktU_len : ∀ (idx : Nat) (z : Word), (bktU idx z).length =
        (if idx = 0 then V.coinLen (xFn z) - 1
         else if hlt : idx ≤ k then
           gs86GetNextBucket s (V.coinLen (xFn z)) (V.msgLen (xFn z)) (V.repLen (xFn z))
             (unpackWord (⟨idx - 1, by omega⟩ : Fin (k + 2)) (bsFn z))
         else 0) := by
      intro idx z
      dsimp only [bktU]
      by_cases h0 : idx = 0
      · simp [h0, mU, PrivateIPProtocol.coinLen]
      · by_cases hlt : idx ≤ k
        · simp only [h0, hlt, ↓reduceIte, ↓reduceDIte, List.length_take, mU, sabU, saU, sU, aU, bU,
            bAtW, List.length_append, List.length_replicate, gs86GetNextBucket, decodeBucket,
            PrivateIPProtocol.coinLen, PrivateIPProtocol.msgLen, PrivateIPProtocol.repLen]
        · simp [h0, hlt]
    let keyAt : Fin (k + 2) → Word → Word := fun idx z =>
      let jU := (filterTrue ((bAtW idx z).take (sU z).length)).take (sm1U z).length
      let offU := btUnaryMul jU (keyLenU z)
      ((aAt idx z).drop offU.length).take (keyLenU z).length
    have hkeyAt : ∀ idx, CorePolyTimeFn (keyAt idx) := fun idx =>
      let jU := core_takeLen hsm1U (core_filterTrue (core_takeLen hsU (hbAtW idx)))
      core_takeLen hkeyLenU (core_dropLen (core_btUnaryMul jU hkeyLenU) (haAt idx))
    have hkeyAt_eq : ∀ idx z, keyAt idx z =
        gs86GetKey (V.coinLen (xFn z)) (V.msgLen (xFn z))
          (unpackWord idx (asFn z)) (decodeTrialIdx s hs (unpackWord idx (bsFn z))).val := by
      intro idx z
      simp only [keyAt, aAt, bAtW, gs86GetKey, splitBlock, decodeTrialIdx, btUnaryMul_len,
        List.length_take, keyLenU, mU, aU, sU, sm1U, List.length_append, List.length_replicate,
        List.length_cons, List.length_nil, PrivateIPProtocol.coinLen, PrivateIPProtocol.msgLen]
    let msgAt : Fin k → Word → Word := fun i z =>
      ((bAtW ⟨i.val + 1, by omega⟩ z).drop (sU z).length).take (aU z).length
    let repAt : Fin k → Word → Word := fun i z =>
      ((bAtW ⟨i.val + 1, by omega⟩ z).drop (saU z).length).take (bU z).length
    let rLeafFn : Word → Word := fun z =>
      ((bAtW ⟨k + 1, by omega⟩ z).drop (sU z).length).take (mU z).length
    have hmsgAt : ∀ i : Fin k, CorePolyTimeFn (msgAt i) := fun i =>
      core_takeLen haU (core_dropLen hsU (hbAtW ⟨i.val + 1, by omega⟩))
    have hrepAt : ∀ i : Fin k, CorePolyTimeFn (repAt i) := fun i =>
      core_takeLen hbU (core_dropLen hsaU (hbAtW ⟨i.val + 1, by omega⟩))
    have hrLeaf : CorePolyTimeFn rLeafFn :=
      core_takeLen hmU (core_dropLen hsU (hbAtW ⟨k + 1, by omega⟩))
    let hashCheck : Fin k → Word → Bool := fun i z =>
      let tU := (bktU i.val z).drop (bktU (i.val + 1) z ++ overU z).length
      decide (gf2Hash (aU z).length tU.length (keyAt ⟨i.val + 1, by omega⟩ z) (msgAt i z) =
        List.replicate tU.length false)
    have hhashCheck : ∀ i : Fin k, CorePolyTimeFn (fun z => [hashCheck i z]) := fun i =>
      let tU := core_dropLen (core_append (hbktU (i.val + 1)) hoverU) (hbktU i.val)
      core_eqBit (core_gf2Hash haU tU (hkeyAt ⟨i.val + 1, by omega⟩) (hmsgAt i))
        (core_replicateFalse tU)
    have hallHash : CorePolyTimeFn (fun z => [decide (∀ i : Fin k, hashCheck i z = true)]) :=
      core_allFin hhashCheck
    let leafCheck : Word → Bool := fun z =>
      decide (gf2Hash (mU z).length (bktU k z).length (keyAt ⟨k + 1, by omega⟩ z) (rLeafFn z) =
        List.replicate (bktU k z).length false)
    have hleafCheck : CorePolyTimeFn (fun z => [leafCheck z]) :=
      core_eqBit (core_gf2Hash hmU (hbktU k) (hkeyAt ⟨k + 1, by omega⟩) hrLeaf)
        (core_replicateFalse (hbktU k))
    let msgCheck : Fin k → Word → Bool := fun i z =>
      decide (V.nextMsg i (xFn z) (rLeafFn z) (fun l => repAt ⟨l.val, by omega⟩ z) = msgAt i z)
    have hmsgCheck : ∀ i : Fin k, CorePolyTimeFn (fun z => [msgCheck i z]) := fun i => by
      have hcall := core_comp (V.core_nextMsg i)
        (core_pair (core_pair hx hrLeaf)
          (core_packWords fun l : Fin i.val => hrepAt ⟨l.val, by omega⟩))
      refine (core_eqBit hcall (hmsgAt i)).of_eq fun z => ?_
      simp [msgCheck, fstWord_pairWord, sndWord_pairWord, unpackWord_packWords]
    have hallMsg : CorePolyTimeFn (fun z => [decide (∀ i : Fin k, msgCheck i z = true)]) :=
      core_allFin hmsgCheck
    have hver : CorePolyTimeFn (fun z =>
        [V.accept (xFn z) (rLeafFn z) (fun i => repAt i z)]) := by
      have hcall := core_comp V.core_accept
        (core_pair (core_pair hx hrLeaf) (core_packWords hrepAt))
      refine hcall.of_eq fun z => ?_
      simp [fstWord_pairWord, sndWord_pairWord, unpackWord_packWords]
    refine (core_andBit (core_andBit (core_andBit hallHash hleafCheck) hallMsg) hver).of_eq fun z => ?_
    have hover_len : (overU z).length = bucketLogOverhead (V.coinLen (xFn z)) := by
      simp only [overU, mU, List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
        unaryLog2_eq, List.length_replicate, bucketLogOverhead, PrivateIPProtocol.coinLen]
      have hlog : Nat.log 2 (2 * (V.coinPoly.eval (xFn z).length + 1)) =
          Nat.log 2 (V.coinPoly.eval (xFn z).length + 1) + 1 := by
        rw [mul_comm, Nat.log_mul_base (by decide) (Nat.succ_ne_zero _)]
      omega
    have hmsg_eq : ∀ i : Fin k, msgAt i z = gs86GetMsg s (V.msgLen (xFn z))
        (unpackWord (⟨i.val + 1, by omega⟩ : Fin (k + 2)) (bsFn z)) := fun i => by
      simp [msgAt, bAtW, sU, aU, gs86GetMsg, PrivateIPProtocol.msgLen]
    have hrep_eq : ∀ i : Fin k, repAt i z = gs86GetReply s (V.msgLen (xFn z)) (V.repLen (xFn z))
        (unpackWord (⟨i.val + 1, by omega⟩ : Fin (k + 2)) (bsFn z)) := fun i => by
      simp [repAt, bAtW, saU, sU, aU, bU, gs86GetReply, PrivateIPProtocol.msgLen,
        PrivateIPProtocol.repLen]
    have hrleaf_eq : rLeafFn z = gs86GetLeafCoin s (V.coinLen (xFn z))
        (unpackWord (⟨k + 1, by omega⟩ : Fin (k + 2)) (bsFn z)) := by
      simp [rLeafFn, bAtW, sU, mU, gs86GetLeafCoin, PrivateIPProtocol.coinLen]
    change [decide (∀ i : Fin k, hashCheck i z = true) && leafCheck z &&
      decide (∀ i : Fin k, msgCheck i z = true) &&
      V.accept (xFn z) (rLeafFn z) (fun i => repAt i z)] = _
    dsimp only [hashCheck, leafCheck, msgCheck]
    congr 1; congr 1; congr 1; congr 1
    · congr 1; refine propext (forall_congr' fun i => ?_)
      simp only [decide_eq_true_eq, List.length_drop, List.length_append, hbktU_len, hover_len,
        hkeyAt_eq, hmsg_eq, aU, List.length_replicate, PrivateIPProtocol.msgLen]; rfl
    · congr 1; simp only [hbktU_len, hkeyAt_eq, hrleaf_eq, mU, List.length_replicate]; rfl
    · congr 1; refine propext (forall_congr' fun i => ?_)
      simp only [decide_eq_true_eq, hrleaf_eq, hmsg_eq]
      have hfn : (fun l : Fin i.val => repAt ⟨l.val, by omega⟩ z) =
          (fun l : Fin i.val => gs86GetReply s (V.msgLen (xFn z)) (V.repLen (xFn z))
            (unpackWord (⟨l.val + 1, by omega⟩ : Fin (k + 2)) (bsFn z))) :=
        funext fun l => hrep_eq ⟨l.val, by omega⟩
      rw [hfn]
    · rw [hrleaf_eq]; congr 1; exact funext hrep_eq

/-- Exact game-level identity: `(gs86SimProtocol V s hs).toFinGame x` is equal to
`gs86SimFinGame (V.toFinGame x) s hs`. -/
theorem gs86SimProtocol_toFinGame {k : Nat} (V : PrivateIPProtocol k) (s : Nat) (hs : 0 < s)
    (x : Word) :
    (gs86SimProtocol V s hs).toFinGame x = gs86SimFinGame (V.toFinGame x) s hs := by
  have hacc : ∀ (as : Fin (k + 2) → Fin (2 ^ gs86SimCoinBits s (V.coinLen x) (V.msgLen x)))
      (bs : Fin (k + 2) → Fin (2 ^ gs86SimRepBits s (V.coinLen x) (V.msgLen x) (V.repLen x))),
      (gs86SimProtocol V s hs).accept x
        (fun i => wordOfIdx (gs86SimCoinBits s (V.coinLen x) (V.msgLen x)) (as i))
        (fun i => wordOfIdx (gs86SimRepBits s (V.coinLen x) (V.msgLen x) (V.repLen x)) (bs i)) =
      (gs86SimFinGame (V.toFinGame x) s hs).accept as bs := by
    intro as bs
    let m := V.coinLen x; let a := V.msgLen x; let b := V.repLen x
    let rL := gs86GetLeafCoin s m (wordOfIdx (gs86SimRepBits s m a b) (bs ⟨k + 1, by omega⟩))
    let msgW : Fin k → Word := fun i =>
      gs86GetMsg s a (wordOfIdx (gs86SimRepBits s m a b) (bs ⟨i.val + 1, by omega⟩))
    let repW : Fin k → Word := fun i =>
      gs86GetReply s a b (wordOfIdx (gs86SimRepBits s m a b) (bs ⟨i.val + 1, by omega⟩))
    have hr_len : rL.length = m := gs86GetLeafCoin_length _ (wordOfIdx_length _ _)
    have hmsg_len : ∀ i, (msgW i).length = a := fun i => gs86GetMsg_length _ (wordOfIdx_length _ _)
    have hrep_len : ∀ i, (repW i).length = b := fun i => by
      dsimp only [repW, gs86GetReply]; rw [List.length_take, List.length_drop, wordOfIdx_length]
      unfold gs86SimRepBits; omega
    have hr_rt : wordOfIdx m (idxOfWord m rL) = rL := wordOfIdx_idxOfWord m rL hr_len
    have hmsg_rt : ∀ i, wordOfIdx a (idxOfWord a (msgW i)) = msgW i :=
      fun i => wordOfIdx_idxOfWord a _ (hmsg_len i)
    have hrep_rt : ∀ i, wordOfIdx b (idxOfWord b (repW i)) = repW i :=
      fun i => wordOfIdx_idxOfWord b _ (hrep_len i)
    have hVmsg_iff : ∀ i : Fin k,
        (V.toFinGame x).msg i (idxOfWord m rL) (fun l => idxOfWord b (repW ⟨l.val, by omega⟩)) =
          idxOfWord a (msgW i) ↔ V.nextMsg i x rL (fun l => repW ⟨l.val, by omega⟩) = msgW i := by
      intro i; simp only [PrivateIPProtocol.toFinGame]
      change idxOfWord a (V.nextMsg i x (wordOfIdx m (idxOfWord m rL))
          (fun l => wordOfIdx b (idxOfWord b (repW ⟨l.val, by omega⟩)))) = _ ↔ _
      rw [hr_rt, show (fun l : Fin i.val => wordOfIdx b (idxOfWord b (repW ⟨l.val, by omega⟩))) =
          (fun l => repW ⟨l.val, by omega⟩) from funext fun l => hrep_rt ⟨l.val, by omega⟩]
      have hlen_lhs := V.nextMsg_len i x rL (fun l => repW ⟨l.val, by omega⟩) hr_len
        (fun l => hrep_len ⟨l.val, by omega⟩)
      exact ⟨fun heq => by
        have h1 := congrArg (wordOfIdx a) heq
        rwa [wordOfIdx_idxOfWord a _ hlen_lhs, hmsg_rt i] at h1, fun heq => by rw [heq]⟩
    have hVacc_eq : (V.toFinGame x).accept (idxOfWord m rL) (fun i => idxOfWord b (repW i)) =
        V.accept x rL repW := by
      simp only [PrivateIPProtocol.toFinGame]
      change V.accept x (wordOfIdx m (idxOfWord m rL))
        (fun i => wordOfIdx b (idxOfWord b (repW i))) = _
      rw [hr_rt]; congr 1; exact funext hrep_rt
    have hbool_and : ∀ (P1 P2 P3 : Prop) [Decidable P1] [Decidable P2] [Decidable P3] (v : Bool),
        (decide P1 && decide P2 && decide P3 && v) = decide (P1 ∧ P2 ∧ P3 ∧ v = true) :=
      fun P1 P2 P3 _ _ _ v => by
        by_cases h1 : P1 <;> by_cases h2 : P2 <;> by_cases h3 : P3 <;> cases v <;> simp [h1, h2, h3]
    dsimp only [gs86SimProtocol, gs86SimFinGame]; rw [hbool_and]; congr 1
    refine propext ⟨fun ⟨h1, h2, h3, h4⟩ =>
      ⟨fun i => by have hi := h1 i; rwa [hmsg_rt i], by rwa [hr_rt],
        fun i => (hVmsg_iff i).mpr (h3 i), by rwa [hVacc_eq]⟩,
      fun ⟨h1, h2, h3, h4⟩ =>
      ⟨fun i => by have hi := h1 i; rwa [hmsg_rt i] at hi, by rwa [hr_rt] at h2,
        fun i => (hVmsg_iff i).mp (h3 i), by rwa [hVacc_eq] at h4⟩⟩
  cases h1 : (gs86SimProtocol V s hs).toFinGame x with
  | mk f1 =>
      cases h2 : gs86SimFinGame (V.toFinGame x) s hs with
      | mk f2 =>
          congr 1; funext as bs
          have h1' : f1 as bs = ((gs86SimProtocol V s hs).toFinGame x).accept as bs := by rw [h1]
          have h2' : f2 as bs = (gs86SimFinGame (V.toFinGame x) s hs).accept as bs := by rw [h2]
          rw [h1', h2']; exact hacc as bs

/-- **Flagship Theorem 1 (Goldwasser–Sipser 1986, STOC '86, Theorem 1 — `IP[k] ⊆ AM[k + 2]`):**
Every language `L` recognized by a `k`-round private-coin interactive proof (`PrivateIP k L`)
is recognized by a `(k + 2)`-round public-coin Arthur–Merlin protocol (`PublicAM (k + 2) L`). -/
theorem gs86_private_ip_subset_public_am (k : Nat) (L : Lang) :
    PrivateIP k L → PublicAM (k + 2) L := by
  intro hpriv
  unfold PrivateIP at hpriv
  rw [privateIPGap_iff_optAccCount] at hpriv
  obtain ⟨V, hcV, hsV⟩ := hpriv
  let uPoly := gs86AmpPoly k V.coinPoly
  let Vamp := amplifyPriv V uPoly
  let s := k + 4
  have hs : 0 < s := by omega
  unfold PublicAM
  rw [publicAMGap_iff_optAccProb]
  refine ⟨gs86SimProtocol Vamp s hs, ?_⟩
  have hamp := privateIP_parallel_amplify V uPoly hcV hsV
  have hper : ∀ x : Word,
      (L x = true → (2 / 3 : ℚ) ≤ optAccProbPub (gs86SimProtocol Vamp s hs) x) ∧
      (L x = false → optAccProbPub (gs86SimProtocol Vamp s hs) x ≤ 1 / 3) := by
    intro x
    have hgame : optAccProbPub (gs86SimProtocol Vamp s hs) x =
        optAccProbPubFin (gs86SimFinGame (Vamp.toFinGame x) s hs) := by
      unfold optAccProbPub
      rw [gs86SimProtocol_toFinGame]
      rfl
    rw [hgame]
    set m := V.coinLen x
    set u := uPoly.eval x.length
    have hu_eq : u = 6 * 2 ^ (2 * k + 10) * (m + 1) := by
      dsimp only [u, uPoly, gs86AmpPoly, PolyExpr.eval, m, PrivateIPProtocol.coinLen]
    have hbounds := gs86_amp_factor_works k m
    have hε0 : (0 : ℚ) < (8 / 9 : ℚ) ^ u := by positivity
    have hεhalf : (8 / 9 : ℚ) ^ u ≤ 1 / 2 := by rw [hu_eq]; exact hbounds.2.1
    have hsim := gs86_poly_round_simulation_game (Vamp.toFinGame x) s hs hε0 hεhalf
    have hVamp_m : Vamp.coinLen x = 2 * u * m := by
      simp only [Vamp, amplifyPriv, PrivateIPProtocol.coinLen, PolyExpr.eval, u, m]
    constructor
    · intro hxL
      have hc_amp := hamp.1 x hxL
      have hc_sim := hsim.1 hc_amp
      exact hbounds.1.trans hc_sim
    · intro hnxL
      have hs_amp := hamp.2 x hnxL
      have hs_sim := hsim.2 hs_amp
      have hrhs :
          (k : ℚ) / (4 * ((k + 1 : Nat) : ℚ)) +
            (s : ℚ) * (16 * ((Vamp.coinLen x + 1 : Nat) : ℚ) * (s : ℚ) * ((k + 1 : Nat) : ℚ)) ^ k *
              (2 * (8 / 9 : ℚ) ^ u) ≤ 1 / 3 := by
        rw [hVamp_m, hu_eq]
        exact hbounds.2.2
      exact hs_sim.trans hrhs
  exact ⟨fun x hx => (hper x).1 hx, fun x hx => (hper x).2 hx⟩

/-! ## Section 4: `PublicAM ⊆ PrivateIP`, Babai–Moran Round Collapse, and `IP[O(1)] = AM` -/

/-- Trivial embedding of a `k`-round public-coin game into a `k`-round private-coin game whose
verifier publishes its `i`-th public coin block directly at round `i`. -/
def pubToPrivFinGame {k m b : Nat} (G : FinPublicAMGame k m b) :
    FinPrivateGame k (k * m) m b where
  msg := fun i r _ => splitIdx k m r i
  accept := fun r bs => G.accept (splitIdx k m r) bs

private theorem nat_sup_cast_div {α : Type} [Fintype α]
    (hne : (Finset.univ : Finset α).Nonempty) (f : α → Nat) {D : ℚ} (hD : 0 < D) :
    ((Finset.univ.sup f : Nat) : ℚ) / D = Finset.univ.sup' hne (fun y => (f y : ℚ) / D) := by
  apply le_antisymm
  · obtain ⟨y0, hy0, hEq⟩ := Finset.exists_mem_eq_sup Finset.univ hne f
    rw [hEq]
    exact Finset.le_sup' (f := fun y => (f y : ℚ) / D) hy0
  · refine Finset.sup'_le _ _ fun y hy => ?_
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hD)
    exact_mod_cast Finset.le_sup (f := f) hy

/-- Inductive coin-count identity between `pubToPrivFinGame G` and `G`. -/
private theorem optAccCountRem_pubToPriv {k m b : Nat} (G : FinPublicAMGame k m b) :
    ∀ {j d : Nat} (h : j + d = k) (tr : ConvPrefix j m b),
      (optAccCountRem (pubToPrivFinGame G) h tr : ℚ) / ((2 : ℚ) ^ (d * m)) =
        optAccProbPubRem G h tr := by
  intro j d
  induction d generalizing j with
  | zero =>
      intro h tr
      have hjk : j = k := by omega
      subst hjk
      simp only [Nat.zero_mul, pow_zero, div_one, optAccCount_leaf]
      unfold optAccProbPubRem
      let as : Fin j → Fin (2 ^ m) := fun i => (tr (Fin.cast (by omega) i)).1
      let bs : Fin j → Fin (2 ^ b) := fun i => (tr (Fin.cast (by omega) i)).2
      let r0 : Fin (2 ^ (j * m)) := (splitIdx j m).symm as
      have hset : accCoins (pubToPrivFinGame G) rfl tr =
          if G.accept as bs = true then {r0} else ∅ := by
        have hiff_r : ∀ r : Fin (2 ^ (j * m)),
            (∀ i : Fin j, splitIdx j m r i = (tr ⟨i.val, by omega⟩).1) ↔ r = r0 := by
          intro r
          constructor
          · intro hall
            have hfn : splitIdx j m r = as := by funext i; exact hall i
            dsimp only [r0]; rw [← hfn, Equiv.symm_apply_apply]
          · intro hr i; subst hr; dsimp only [r0]; rw [Equiv.apply_symm_apply]; rfl
        by_cases hacc : G.accept as bs = true
        · simp only [hacc, ↓reduceIte]
          ext r
          rw [Finset.mem_singleton]
          unfold accCoins consCoins pubToPrivFinGame
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro ⟨h1, _⟩; exact (hiff_r r).mp h1
          · intro hr; refine ⟨(hiff_r r).mpr hr, ?_⟩
            subst hr; dsimp only [r0]; rw [Equiv.apply_symm_apply]; exact hacc
        · have hite : (if G.accept as bs = true then ({r0} : Finset _) else ∅) = ∅ := by simp [hacc]
          rw [hite]
          ext r
          simp only [Finset.notMem_empty, iff_false]
          unfold accCoins consCoins pubToPrivFinGame
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
          intro h1
          have hr := (hiff_r r).mp h1
          subst hr; dsimp only [r0]; rw [Equiv.apply_symm_apply]; exact hacc
      rw [hset]
      change ((if G.accept as bs = true then ({r0} : Finset _) else ∅).card : ℚ) =
        if G.accept as bs = true then 1 else 0
      by_cases hacc : G.accept as bs = true <;> simp [hacc]
  | succ d' ih =>
      intro h tr
      rw [optAccCount_verifier_layer]
      unfold optAccProbPubRem
      have hpow : (2 : ℚ) ^ ((d' + 1) * m) = (2 : ℚ) ^ (d' * m) * (2 : ℚ) ^ m := by
        rw [Nat.add_mul, Nat.one_mul, pow_add]
      rw [hpow, ← div_div, Nat.cast_sum, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun a0 _ => ?_
      unfold optAccCountAfterMsg
      rw [nat_sup_cast_div ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩ _ (by positivity)]
      congr 1
      funext y0
      exact ih (j := j + 1) (by omega) (snocPrefix tr (a0, y0))

/-- Exact acceptance-probability identity for `pubToPrivFinGame G`. -/
theorem optAccCount_pubToPriv {k m b : Nat} (G : FinPublicAMGame k m b) :
    (optAccCount (pubToPrivFinGame G) : ℚ) / ((2 : ℚ) ^ (k * m)) = optAccProbPubFin G :=
  optAccCountRem_pubToPriv G (j := 0) (d := k) (Nat.zero_add k) (emptyPrefix m b)

/-- Certified `CorePolyTimeFn` embedding of any `PublicAMProtocol k` into a `PrivateIPProtocol k`
that publishes its `i`-th coin block verbatim at round `i`. -/
def publicAMToPrivateIP {k : Nat} (A : PublicAMProtocol k) : PrivateIPProtocol k where
  coinPoly := .mul (.const k) A.coinPoly
  msgPoly := A.coinPoly
  repPoly := A.repPoly
  nextMsg := fun i x r _ => splitBlock (A.coinLen x) r i.val
  accept := fun x r bs => A.accept x (fun i => splitBlock (A.coinLen x) r i.val) bs
  core_nextMsg := fun i => by
    let xFn : Word → Word := fun z => fstWord (fstWord z)
    let rFn : Word → Word := fun z => sndWord (fstWord z)
    let mU : Word → Word := fun z => List.replicate (A.coinPoly.eval (xFn z).length) true
    have hx : CorePolyTimeFn xFn := core_fst_of core_fst
    have hr : CorePolyTimeFn rFn := core_snd_of core_fst
    have hmU : CorePolyTimeFn mU := core_polyExpr_unary A.coinPoly hx
    have hoff := core_btUnaryMul (core_const (List.replicate i.val true)) hmU
    refine (core_takeLen hmU (core_dropLen hoff hr)).of_eq fun z => ?_
    simp [splitBlock, btUnaryMul_len, mU, xFn, rFn, PublicAMProtocol.coinLen]
  nextMsg_len := fun i x r _ hr _ => by
    refine splitBlock_length r ?_ i
    simpa [PolyExpr.eval, PublicAMProtocol.coinLen] using hr
  core_accept := by
    let xFn : Word → Word := fun z => fstWord (fstWord z)
    let rFn : Word → Word := fun z => sndWord (fstWord z)
    let bsFn : Word → Word := fun z => sndWord z
    let mU : Word → Word := fun z => List.replicate (A.coinPoly.eval (xFn z).length) true
    have hx : CorePolyTimeFn xFn := core_fst_of core_fst
    have hr : CorePolyTimeFn rFn := core_snd_of core_fst
    have hbs : CorePolyTimeFn bsFn := core_snd
    have hmU : CorePolyTimeFn mU := core_polyExpr_unary A.coinPoly hx
    have hblk : ∀ i : Fin k, CorePolyTimeFn (fun z => splitBlock (A.coinLen (xFn z)) (rFn z) i.val) := by
      intro i
      have hoff := core_btUnaryMul (core_const (List.replicate i.val true)) hmU
      refine (core_takeLen hmU (core_dropLen hoff hr)).of_eq fun z => ?_
      simp [splitBlock, btUnaryMul_len, mU, PublicAMProtocol.coinLen]
    have hcall := core_comp A.core_accept
      (core_pair (core_pair hx (core_packWords hblk)) hbs)
    refine hcall.of_eq fun z => ?_
    simp [fstWord_pairWord, sndWord_pairWord, unpackWord_packWords, xFn, rFn, bsFn]

/-- Game-level identity `(publicAMToPrivateIP A).toFinGame x = pubToPrivFinGame (A.toFinGame x)`. -/
theorem publicAMToPrivateIP_toFinGame {k : Nat} (A : PublicAMProtocol k) (x : Word) :
    (publicAMToPrivateIP A).toFinGame x = pubToPrivFinGame (A.toFinGame x) := by
  have h1 : (fun (i : Fin k) (r : Fin (2 ^ (k * A.coinLen x))) (_ : Fin i.val → Fin (2 ^ A.repLen x)) =>
      idxOfWord (A.coinLen x) (splitBlock (A.coinLen x) (wordOfIdx (k * A.coinLen x) r) i.val)) =
      (fun (i : Fin k) (r : Fin (2 ^ (k * A.coinLen x))) (_ : Fin i.val → Fin (2 ^ A.repLen x)) =>
        splitIdx k (A.coinLen x) r i) := by
    funext i r _
    rw [← wordOfIdx_splitIdx k (A.coinLen x) r i, idxOfWord_wordOfIdx]
  have h2 : (fun (r : Fin (2 ^ (k * A.coinLen x))) (bs : Fin k → Fin (2 ^ A.repLen x)) =>
      A.accept x (fun i => splitBlock (A.coinLen x) (wordOfIdx (k * A.coinLen x) r) i.val)
        (fun i => wordOfIdx (A.repLen x) (bs i))) =
      (fun (r : Fin (2 ^ (k * A.coinLen x))) (bs : Fin k → Fin (2 ^ A.repLen x)) =>
        A.accept x (fun i => wordOfIdx (A.coinLen x) (splitIdx k (A.coinLen x) r i))
          (fun i => wordOfIdx (A.repLen x) (bs i))) := by
    funext r bs; congr 1; funext i; exact (wordOfIdx_splitIdx k (A.coinLen x) r i).symm
  cases hm : (publicAMToPrivateIP A).toFinGame x with
  | mk m1 a1 =>
      cases hn : pubToPrivFinGame (A.toFinGame x) with
      | mk m2 a2 =>
          congr 1
          · exact (congrArg FinPrivateGame.msg hm).symm.trans (h1.trans (congrArg FinPrivateGame.msg hn))
          · exact (congrArg FinPrivateGame.accept hm).symm.trans (h2.trans (congrArg FinPrivateGame.accept hn))

/-- **Exact Public-in-Private Embedding (`publicAM_subset_privateIP`):**
Every `k`-round public-coin Arthur–Merlin language belongs to `PrivateIP k`. -/
theorem publicAM_subset_privateIP (k : Nat) (L : Lang) :
    PublicAM k L → PrivateIP k L := by
  intro hpub
  unfold PublicAM at hpub
  rw [publicAMGap_iff_optAccProb] at hpub
  obtain ⟨A, hcA, hsA⟩ := hpub
  unfold PrivateIP
  rw [privateIPGap_iff_optAccCount]
  refine ⟨publicAMToPrivateIP A, ?_, ?_⟩
  · intro x hx
    have heq : (optAccCountPriv (publicAMToPrivateIP A) x : ℚ) /
        ((2 : ℚ) ^ (publicAMToPrivateIP A).coinLen x) = optAccProbPub A x := by
      unfold optAccCountPriv optAccProbPub
      rw [publicAMToPrivateIP_toFinGame]
      exact optAccCount_pubToPriv (A.toFinGame x)
    rw [heq]; exact hcA x hx
  · intro x hx
    have heq : (optAccCountPriv (publicAMToPrivateIP A) x : ℚ) /
        ((2 : ℚ) ^ (publicAMToPrivateIP A).coinLen x) = optAccProbPub A x := by
      unfold optAccCountPriv optAccProbPub
      rw [publicAMToPrivateIP_toFinGame]
      exact optAccCount_pubToPriv (A.toFinGame x)
    rw [heq]; exact hsA x hx

/-- Pads one unused trailing round onto a `k`-round public-coin game. -/
def padPubFinGame {k m b : Nat} (G : FinPublicAMGame k m b) :
    FinPublicAMGame (k + 1) m b where
  accept := fun as bs => G.accept (fun i => as i.castSucc) (fun i => bs i.castSucc)

private theorem optAccProbPubRem_pad {k m b : Nat} (G : FinPublicAMGame k m b) :
    ∀ {j d : Nat} (h : j + d = k) (tr : ConvPrefix j m b),
      optAccProbPubRem (padPubFinGame G) (j := j) (d := d + 1) (by omega) tr =
        optAccProbPubRem G h tr := by
  intro j d
  induction d generalizing j with
  | zero =>
      intro h tr
      have hjk : j = k := by omega
      subst hjk
      unfold optAccProbPubRem
      have hconst : ∀ (a0 : Fin (2 ^ m)) (y0 : Fin (2 ^ b)),
          optAccProbPubRem (padPubFinGame G) (j := j + 1) (d := 0) rfl (snocPrefix tr (a0, y0)) =
            (if G.accept (fun i => (tr i).1) (fun i => (tr i).2) = true then (1 : ℚ) else 0) := by
        intro a0 y0
        unfold optAccProbPubRem padPubFinGame
        simp only [Fin.cast_refl, id_eq, snocPrefix_castSucc]
      have hsum :
          ∑ a0 : Fin (2 ^ m),
            Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
              (fun y0 : Fin (2 ^ b) =>
                optAccProbPubRem (padPubFinGame G) (j := j + 1) (d := 0) rfl (snocPrefix tr (a0, y0))) =
          (2 : ℚ) ^ m * (if G.accept (fun i => (tr i).1) (fun i => (tr i).2) = true then (1 : ℚ) else 0) := by
        calc
          _ = ∑ _a0 : Fin (2 ^ m),
                (if G.accept (fun i => (tr i).1) (fun i => (tr i).2) = true then (1 : ℚ) else 0) := by
                refine Finset.sum_congr rfl fun a0 _ => ?_
                simp only [hconst]
                exact Finset.sup'_const _ _
          _ = _ := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  Nat.cast_pow, Nat.cast_ofNat]
      rw [hsum]
      have h2pos : (2 : ℚ) ^ m ≠ 0 := by positivity
      have hdiv : (2 : ℚ) ^ m *
          (if G.accept (fun i => (tr i).1) (fun i => (tr i).2) = true then (1 : ℚ) else 0) /
          (2 : ℚ) ^ m =
          (if G.accept (fun i => (tr i).1) (fun i => (tr i).2) = true then (1 : ℚ) else 0) := by
        field_simp [h2pos]
      rw [hdiv]
      simp only [Fin.cast_refl, id_eq]
  | succ d' ih =>
      intro h tr
      unfold optAccProbPubRem
      congr 1
      refine Finset.sum_congr rfl fun a0 _ => ?_
      congr 1; funext y0
      exact ih (j := j + 1) (by omega) (snocPrefix tr (a0, y0))

/-- Round monotonicity for public-coin Arthur–Merlin classes: `PublicAM k L → PublicAM (k + 1) L`. -/
theorem publicAM_mono {k : Nat} {L : Lang} : PublicAM k L → PublicAM (k + 1) L := by
  intro hpub
  unfold PublicAM at hpub ⊢
  rw [publicAMGap_iff_optAccProb] at hpub ⊢
  obtain ⟨A, hcA, hsA⟩ := hpub
  let Apad : PublicAMProtocol (k + 1) := {
    coinPoly := A.coinPoly
    repPoly := A.repPoly
    accept := fun x as bs => A.accept x (fun i => as i.castSucc) (fun i => bs i.castSucc)
    core_accept := by
      have hx : CorePolyTimeFn (fun z => fstWord (fstWord z)) := core_fst_of core_fst
      have has : CorePolyTimeFn (fun z => sndWord (fstWord z)) := core_snd_of core_fst
      have hbs : CorePolyTimeFn (fun z => sndWord z) := core_snd
      have hcall := core_comp A.core_accept
        (core_pair (core_pair hx (core_packWords fun i : Fin k => core_comp (core_unpackWord i.castSucc) has))
          (core_packWords fun i : Fin k => core_comp (core_unpackWord i.castSucc) hbs))
      refine hcall.of_eq fun z => ?_
      simp [fstWord_pairWord, sndWord_pairWord, unpackWord_packWords]
  }
  refine ⟨Apad, fun x hx => ?_, fun x hx => ?_⟩
  · have heq : optAccProbPub Apad x = optAccProbPub A x :=
      optAccProbPubRem_pad (A.toFinGame x) (j := 0) (d := k) (Nat.zero_add k) (emptyPrefix _ _)
    rw [heq]; exact hcA x hx
  · have heq : optAccProbPub Apad x = optAccProbPub A x :=
      optAccProbPubRem_pad (A.toFinGame x) (j := 0) (d := k) (Nat.zero_add k) (emptyPrefix _ _)
    rw [heq]; exact hsA x hx

/-- Coin-bijection invariance of `optAccCountRem`. -/
private theorem optAccCountRem_coin_equiv {k m1 m2 a b : Nat}
    (G1 : FinPrivateGame k m1 a b) (G2 : FinPrivateGame k m2 a b)
    (e : Fin (2 ^ m1) ≃ Fin (2 ^ m2))
    (hmsg : ∀ i r bs, G2.msg i (e r) bs = G1.msg i r bs)
    (hacc : ∀ r bs, G2.accept (e r) bs = G1.accept r bs) :
    ∀ {j d : Nat} (h : j + d = k) (tr : ConvPrefix j a b),
      optAccCountRem G1 h tr = optAccCountRem G2 h tr := by
  intro j d
  induction d generalizing j with
  | zero =>
      intro h tr
      have hjk : j = k := by omega
      subst hjk
      simp only [optAccCount_leaf]
      refine Finset.card_bij (fun r _ => e r) ?_ (fun _ _ _ _ heq => e.injective heq) ?_
      · intro r hr
        simp only [accCoins, consCoins, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact ⟨fun i => by rw [hmsg]; exact hr.1 i, by rw [hacc]; exact hr.2⟩
      · intro r2 hr2
        refine ⟨e.symm r2, ?_, e.apply_symm_apply r2⟩
        simp only [accCoins, consCoins, Finset.mem_filter, Finset.mem_univ, true_and] at hr2 ⊢
        refine ⟨fun i => ?_, ?_⟩
        · have h1 := hr2.1 i; rw [← hmsg, e.apply_symm_apply]; exact h1
        · have h2 := hr2.2; rw [← hacc, e.apply_symm_apply]; exact h2
  | succ d' ih =>
      intro h tr
      rw [optAccCount_verifier_layer, optAccCount_verifier_layer]
      refine Finset.sum_congr rfl fun a0 _ => ?_
      unfold optAccCountAfterMsg
      refine Finset.sup_congr rfl fun y0 _ => ih (j := j + 1) (by omega) (snocPrefix tr (a0, y0))

/-- `2 * u`-fold parallel majority repetition of a `k`-round public-coin game. -/
def parMajPubFinGame {k m b : Nat} (G : FinPublicAMGame k m b) (u : Nat) :
    FinPublicAMGame k (2 * u * m) (2 * u * b) where
  accept := fun as bs =>
    decide (u ≤
      (Finset.univ.filter fun c : Fin (2 * u) =>
        G.accept (fun i => splitIdx (2 * u) m (as i) c)
          (fun i => splitIdx (2 * u) b (bs i) c) = true).card)

private theorem parMajPubFinGame_eq_priv {k m b : Nat} (G : FinPublicAMGame k m b) (u : Nat) :
    optAccProbPubFin (parMajPubFinGame G u) =
      (optAccCount (parMajFinGame (pubToPrivFinGame G) u) : ℚ) /
        ((2 : ℚ) ^ (2 * u * (k * m))) := by
  rw [← optAccCount_pubToPriv (parMajPubFinGame G u)]
  let e : Fin (2 ^ (k * (2 * u * m))) ≃ Fin (2 ^ (2 * u * (k * m))) := {
    toFun := fun r => (splitIdx (2 * u) (k * m)).symm fun c =>
      (splitIdx k m).symm fun i => splitIdx (2 * u) m (splitIdx k (2 * u * m) r i) c
    invFun := fun r' => (splitIdx k (2 * u * m)).symm fun i =>
      (splitIdx (2 * u) m).symm fun c => splitIdx k m (splitIdx (2 * u) (k * m) r' c) i
    left_inv := fun r => by
      apply (splitIdx k (2 * u * m)).injective
      funext i
      apply (splitIdx (2 * u) m).injective
      funext c
      simp [Equiv.apply_symm_apply]
    right_inv := fun r' => by
      apply (splitIdx (2 * u) (k * m)).injective
      funext c
      apply (splitIdx k m).injective
      funext i
      simp [Equiv.apply_symm_apply]
  }
  have hcount : optAccCount (pubToPrivFinGame (parMajPubFinGame G u)) =
      optAccCount (parMajFinGame (pubToPrivFinGame G) u) := by
    refine optAccCountRem_coin_equiv (pubToPrivFinGame (parMajPubFinGame G u))
      (parMajFinGame (pubToPrivFinGame G) u) e ?_ ?_ (Nat.zero_add k) (emptyPrefix _ _)
    · intro i r _
      dsimp only [pubToPrivFinGame, parMajFinGame, parThreshFinGame, e]
      apply (splitIdx (2 * u) m).injective
      funext c
      simp [Equiv.apply_symm_apply]
    · intro r bs
      dsimp only [pubToPrivFinGame, parMajPubFinGame, parMajFinGame, parThreshFinGame, e]
      congr 1; congr 1; congr 1; ext c
      simp [Equiv.apply_symm_apply]
  rw [hcount]
  congr 1
  congr 1
  ring

/-- Completeness of `parMajPubFinGame`: `(2/3)` amplifies to `1 - (8/9)^u`. -/
theorem parMajPubFinGame_complete {k m b : Nat} (G : FinPublicAMGame k m b) (u : Nat)
    (hc : (2 / 3 : ℚ) ≤ optAccProbPubFin G) :
    1 - (8 / 9 : ℚ) ^ u ≤ optAccProbPubFin (parMajPubFinGame G u) := by
  rw [parMajPubFinGame_eq_priv]
  exact parMajFinGame_complete (pubToPrivFinGame G) u (by rwa [optAccCount_pubToPriv])

/-- Soundness of `parMajPubFinGame`: `(1/3)` amplifies to `(8/9)^u`. -/
theorem parMajPubFinGame_sound {k m b : Nat} (G : FinPublicAMGame k m b) (u : Nat)
    (hs : optAccProbPubFin G ≤ 1 / 3) :
    optAccProbPubFin (parMajPubFinGame G u) ≤ (8 / 9 : ℚ) ^ u := by
  rw [parMajPubFinGame_eq_priv]
  exact parMajFinGame_sound (pubToPrivFinGame G) u (by rwa [optAccCount_pubToPriv])

/-- Certified `CorePolyTimeFn` polynomial-fold parallel majority amplification of a
`PublicAMProtocol k` by `2 * uPoly(|x|)` parallel copies. -/
def amplifyPubPoly {k : Nat} (A : PublicAMProtocol k) (uPoly : PolyExpr) :
    PublicAMProtocol k where
  coinPoly := .mul (.mul (.const 2) uPoly) A.coinPoly
  repPoly := .mul (.mul (.const 2) uPoly) A.repPoly
  accept := fun x as bs =>
    let u := uPoly.eval x.length
    decide (u ≤
      (Finset.univ.filter fun c : Fin (2 * u) =>
        A.accept x (fun i => splitBlock (A.coinLen x) (as i) c.val)
          (fun i => splitBlock (A.repLen x) (bs i) c.val) = true).card)
  core_accept := by
    let xFn : Word → Word := fun z => fstWord (fstWord z)
    let asFn : Word → Word := fun z => sndWord (fstWord z)
    let bsFn : Word → Word := fun z => sndWord z
    let uFn : Word → Word := fun z => List.replicate (uPoly.eval (xFn z).length) true
    let tFn : Word → Word := fun z => List.replicate (2 * uPoly.eval (xFn z).length) true
    let mFn : Word → Word := fun z => List.replicate (A.coinPoly.eval (xFn z).length) true
    let bFn : Word → Word := fun z => List.replicate (A.repPoly.eval (xFn z).length) true
    have hx : CorePolyTimeFn xFn := core_fst_of core_fst
    have has : CorePolyTimeFn asFn := core_snd_of core_fst
    have hbs : CorePolyTimeFn bsFn := core_snd
    have hu : CorePolyTimeFn uFn := core_polyExpr_unary uPoly hx
    have ht : CorePolyTimeFn tFn := core_polyExpr_unary (.mul (.const 2) uPoly) hx
    have hm : CorePolyTimeFn mFn := core_polyExpr_unary A.coinPoly hx
    have hb : CorePolyTimeFn bFn := core_polyExpr_unary A.repPoly hx
    obtain ⟨hpeelA_take, hpeelA_drop⟩ := core_peelReplies (m := k) hm
    obtain ⟨hpeelB_take, hpeelB_drop⟩ := core_peelReplies (m := k) hb
    let stepFn : Word → Word → Word → Word := fun z _ st =>
      let remA := fstWord (fstWord st)
      let remB := sndWord (fstWord st)
      let cnt := sndWord st
      let curA := packWords (fun i : Fin k => (unpackWord i remA).take (mFn z).length)
      let curB := packWords (fun i : Fin k => (unpackWord i remB).take (bFn z).length)
      let nxtA := packWords (fun i : Fin k => (unpackWord i remA).drop (mFn z).length)
      let nxtB := packWords (fun i : Fin k => (unpackWord i remB).drop (bFn z).length)
      let ok := A.accept (xFn z) (fun i => unpackWord i curA) (fun i => unpackWord i curB)
      pairWord (pairWord nxtA nxtB) (if ok then true :: cnt else cnt)
    have hstep : CorePolyTimeFn (fun p =>
        stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
      have hz := core_fst
      have hst := core_snd_of core_snd
      have hremA := core_fst_of (core_fst_of hst)
      have hremB := core_snd_of (core_fst_of hst)
      have hcnt := core_snd_of hst
      have hcurA := core_comp hpeelA_take (core_pair hz hremA)
      have hnxtA := core_comp hpeelA_drop (core_pair hz hremA)
      have hcurB := core_comp hpeelB_take (core_pair hz hremB)
      have hnxtB := core_comp hpeelB_drop (core_pair hz hremB)
      have hok := core_comp A.core_accept
        (core_pair (core_pair (core_comp hx hz) hcurA) hcurB)
      refine (core_pair (core_pair hnxtA hnxtB)
        (core_iteBool hok (core_consBit_of hcnt true) hcnt)).of_eq fun p => ?_
      dsimp only [stepFn]; simp only [fstWord_pairWord, sndWord_pairWord]
    obtain ⟨cT, dT, hTBd⟩ := (PolyExpr.mul (.const 2) uPoly).exists_monomial_bound
    let stOf : Word → Nat → Word := fun z j =>
      pairWord
        (pairWord (packWords fun i : Fin k => (unpackWord i (asFn z)).drop (j * (mFn z).length))
          (packWords fun i : Fin k => (unpackWord i (bsFn z)).drop (j * (bFn z).length)))
        (List.replicate ((List.range j).filter fun c =>
          A.accept (xFn z) (fun i => splitBlock (mFn z).length (unpackWord i (asFn z)) c)
            (fun i => splitBlock (bFn z).length (unpackWord i (bsFn z)) c)).length true)
    have hstep_eq : ∀ z j, stepFn z (List.replicate j true) (stOf z j) = stOf z (j + 1) := by
      intro z j; dsimp only [stepFn, stOf]
      rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
      have hdropA : (fun i : Fin k => (unpackWord i (packWords fun l : Fin k =>
          (unpackWord l (asFn z)).drop (j * (mFn z).length))).drop (mFn z).length) =
          (fun i : Fin k => (unpackWord i (asFn z)).drop ((j + 1) * (mFn z).length)) := by
        funext i; rw [unpackWord_packWords, drop_drop_mul]
      have hdropB : (fun i : Fin k => (unpackWord i (packWords fun l : Fin k =>
          (unpackWord l (bsFn z)).drop (j * (bFn z).length))).drop (bFn z).length) =
          (fun i : Fin k => (unpackWord i (bsFn z)).drop ((j + 1) * (bFn z).length)) := by
        funext i; rw [unpackWord_packWords, drop_drop_mul]
      have hcurA : (fun i : Fin k => unpackWord i (packWords fun l : Fin k =>
          (unpackWord l (packWords fun l' : Fin k =>
            (unpackWord l' (asFn z)).drop (j * (mFn z).length))).take (mFn z).length)) =
          (fun i : Fin k => splitBlock (mFn z).length (unpackWord i (asFn z)) j) := by
        funext i; simp only [unpackWord_packWords, splitBlock]
      have hcurB : (fun i : Fin k => unpackWord i (packWords fun l : Fin k =>
          (unpackWord l (packWords fun l' : Fin k =>
            (unpackWord l' (bsFn z)).drop (j * (bFn z).length))).take (bFn z).length)) =
          (fun i : Fin k => splitBlock (bFn z).length (unpackWord i (bsFn z)) j) := by
        funext i; simp only [unpackWord_packWords, splitBlock]
      rw [hdropA, hdropB, hcurA, hcurB, List.range_succ, List.filter_append, List.length_append]
      cases hok : A.accept (xFn z) (fun i => splitBlock (mFn z).length (unpackWord i (asFn z)) j)
          (fun i => splitBlock (bFn z).length (unpackWord i (bsFn z)) j) <;>
        simp [hok, List.replicate_succ]
    let Inv : Word → Nat → Word → Prop := fun z j st => j ≤ (tFn z).length ∧ st = stOf z j
    have hfold := core_boundedIndexFold (budgetFn := tFn)
      (initFn := fun z => pairWord (pairWord (packWords fun i : Fin k => unpackWord i (asFn z))
        (packWords fun i : Fin k => unpackWord i (bsFn z))) [])
      (stepFn := stepFn) ht
      (core_pair (core_pair (core_packWords fun i => core_comp (core_unpackWord i) has)
        (core_packWords fun i => core_comp (core_unpackWord i) hbs)) (core_const []))
      hstep Inv (12 * k + cT + 8) (max 1 dT)
      (fun z => ⟨Nat.zero_le _, by simp [stOf]⟩)
      (fun z j st hj ⟨_, hst⟩ => ⟨hj, by rw [hst]; exact hstep_eq z j⟩)
      (fun z j st ⟨hj, hst⟩ => by
        rw [hst]; dsimp only [stOf]; rw [pairWord_length, pairWord_length]
        have hx_le : (xFn z).length ≤ z.length :=
          (HeytingRefutationLattice.fstWord_length_le _).trans (HeytingRefutationLattice.fstWord_length_le z)
        have hA_le : (packWords fun i : Fin k =>
            (unpackWord i (asFn z)).drop (j * (mFn z).length)).length ≤ k * (2 * z.length + 1) :=
          packWords_length_le _ z.length fun i => (List.length_drop ..).le.trans
            ((Nat.sub_le ..).trans ((unpackWord_length_le i _).trans
              ((HeytingRefutationLattice.sndWord_length_le _).trans (HeytingRefutationLattice.fstWord_length_le z))))
        have hB_le : (packWords fun i : Fin k =>
            (unpackWord i (bsFn z)).drop (j * (bFn z).length)).length ≤ k * (2 * z.length + 1) :=
          packWords_length_le _ z.length fun i => (List.length_drop ..).le.trans
            ((Nat.sub_le ..).trans ((unpackWord_length_le i _).trans (HeytingRefutationLattice.sndWord_length_le z)))
        have hcnt_le : (List.replicate ((List.range j).filter fun c =>
            A.accept (xFn z) (fun i => splitBlock (mFn z).length (unpackWord i (asFn z)) c)
              (fun i => splitBlock (bFn z).length (unpackWord i (bsFn z)) c)).length true).length ≤ j := by
          rw [List.length_replicate]; exact (List.length_filter_le _ _).trans (by rw [List.length_range])
        have hj_le : j ≤ cT * (z.length + 1) ^ dT := by
          have h1 : (tFn z).length = (PolyExpr.mul (.const 2) uPoly).eval (xFn z).length := by
            simp [tFn, PolyExpr.eval]
          rw [h1] at hj
          exact hj.trans ((hTBd (xFn z).length).trans
            (Nat.mul_le_mul_left cT (Nat.pow_le_pow_left (Nat.succ_le_succ hx_le) dT)))
        set N := z.length + 1
        have hNdef : N = z.length + 1 := rfl
        have hN1 : N ≤ N ^ max 1 dT := Nat.le_self_pow (by omega) N
        have hNd : N ^ dT ≤ N ^ max 1 dT := Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right 1 dT)
        have hkN : k * (2 * z.length + 1) ≤ 2 * k * N := by rw [hNdef]; nlinarith
        have hpref : 2 * (2 * (k * (2 * z.length + 1)) + k * (2 * z.length + 1) + 1) + 1 ≤
            (12 * k + 8) * N ^ max 1 dT := by
          have h1 : 2 * (2 * (k * (2 * z.length + 1)) + k * (2 * z.length + 1) + 1) + 1 ≤
              (12 * k + 8) * N := by
            have : 3 ≤ 8 * N := by omega
            linarith
          exact h1.trans (Nat.mul_le_mul_left _ hN1)
        have h4 : j ≤ cT * N ^ max 1 dT := hj_le.trans (Nat.mul_le_mul_left cT hNd)
        have h5 : (12 * k + 8) * N ^ max 1 dT + cT * N ^ max 1 dT = (12 * k + cT + 8) * N ^ max 1 dT := by ring
        omega)
    refine (core_unaryLe hu (core_snd_of hfold)).of_eq fun z => ?_
    have hinv_n := foldl_range_inv (fun k st => stepFn z (List.replicate k true) st)
      (fun n st => st = stOf z n)
      (pairWord (pairWord (packWords fun i : Fin k => unpackWord i (asFn z))
        (packWords fun i : Fin k => unpackWord i (bsFn z))) [])
      (by simp [stOf]) (fun j _ h => by rw [h]; exact hstep_eq z j) (tFn z).length
    rw [hinv_n]; dsimp only [stOf]
    rw [sndWord_pairWord, unaryLe_eq, List.length_replicate, List.length_replicate]
    simp only [xFn, asFn, bsFn, tFn, mFn, bFn, List.length_replicate,
      PublicAMProtocol.coinLen, PublicAMProtocol.repLen]
    rw [range_filter_length_eq_card]; rfl

/-- Game-level identity `(amplifyPubPoly A uPoly).toFinGame x` equals `parMajPubFinGame`. -/
theorem amplifyPubPoly_toFinGame {k : Nat} (A : PublicAMProtocol k) (uPoly : PolyExpr) (x : Word) :
    (amplifyPubPoly A uPoly).toFinGame x = parMajPubFinGame (A.toFinGame x) (uPoly.eval x.length) := by
  unfold PublicAMProtocol.toFinGame amplifyPubPoly parMajPubFinGame
  dsimp only [PublicAMProtocol.coinLen, PublicAMProtocol.repLen, PolyExpr.eval]
  congr 1
  funext as bs
  change decide (uPoly.eval x.length ≤
    (Finset.univ.filter fun c : Fin (2 * uPoly.eval x.length) =>
      A.accept x
        (fun i => splitBlock (A.coinPoly.eval x.length)
          (wordOfIdx (2 * uPoly.eval x.length * A.coinPoly.eval x.length) (as i)) c.val)
        (fun i => splitBlock (A.repPoly.eval x.length)
          (wordOfIdx (2 * uPoly.eval x.length * A.repPoly.eval x.length) (bs i)) c.val) = true).card) =
    decide (uPoly.eval x.length ≤
    (Finset.univ.filter fun c : Fin (2 * uPoly.eval x.length) =>
      A.accept x
        (fun i => wordOfIdx (A.coinPoly.eval x.length)
          (splitIdx (2 * uPoly.eval x.length) (A.coinPoly.eval x.length) (as i) c))
        (fun i => wordOfIdx (A.repPoly.eval x.length)
          (splitIdx (2 * uPoly.eval x.length) (A.repPoly.eval x.length) (bs i) c)) = true).card)
  have hset :
      (Finset.univ.filter fun c : Fin (2 * uPoly.eval x.length) =>
        A.accept x
          (fun i => splitBlock (A.coinPoly.eval x.length)
            (wordOfIdx (2 * uPoly.eval x.length * A.coinPoly.eval x.length) (as i)) c.val)
          (fun i => splitBlock (A.repPoly.eval x.length)
            (wordOfIdx (2 * uPoly.eval x.length * A.repPoly.eval x.length) (bs i)) c.val) = true) =
      (Finset.univ.filter fun c : Fin (2 * uPoly.eval x.length) =>
        A.accept x
          (fun i => wordOfIdx (A.coinPoly.eval x.length)
            (splitIdx (2 * uPoly.eval x.length) (A.coinPoly.eval x.length) (as i) c))
          (fun i => wordOfIdx (A.repPoly.eval x.length)
            (splitIdx (2 * uPoly.eval x.length) (A.repPoly.eval x.length) (bs i) c)) = true) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, wordOfIdx_splitIdx]
  rw [hset]

/-- Head-and-tail splitting bijection `Fin (2^((t + 1) * w)) ≃ Fin (2^w) × (Fin t → Fin (2^w))`. -/
def splitHeadTail (t w : Nat) :
    Fin (2 ^ ((t + 1) * w)) ≃ Fin (2 ^ w) × (Fin t → Fin (2 ^ w)) where
  toFun x := (splitIdx (t + 1) w x 0, fun j => splitIdx (t + 1) w x j.succ)
  invFun p := (splitIdx (t + 1) w).symm (Fin.cons p.1 p.2)
  left_inv x := by
    apply (splitIdx (t + 1) w).injective
    rw [Equiv.apply_symm_apply]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv p := by
    ext
    · simp [Equiv.apply_symm_apply]
    · simp [Equiv.apply_symm_apply]

/-- Babai–Moran last-exchange collapse game: merges round `d` and `t` parallel copies of round
`d + 1` of a `(d + 2)`-round public-coin game into a single final round of a `(d + 1)`-round game. -/
def swapLastFinGame {d m b : Nat} (G : FinPublicAMGame (d + 2) m b) (t : Nat) :
    FinPublicAMGame (d + 1) ((t + 1) * m) ((t + 1) * b) where
  accept := fun as bs =>
    decide (∀ j : Fin t,
      G.accept
        (fun i : Fin (d + 2) =>
          if h : i.val < d then splitIdx (t + 1) m (as ⟨i.val, by omega⟩) 0
          else if i.val = d then splitIdx (t + 1) m (as ⟨d, by omega⟩) 0
          else splitIdx (t + 1) m (as ⟨d, by omega⟩) j.succ)
        (fun i : Fin (d + 2) =>
          if h : i.val < d then splitIdx (t + 1) b (bs ⟨i.val, by omega⟩) 0
          else if i.val = d then splitIdx (t + 1) b (bs ⟨d, by omega⟩) 0
          else splitIdx (t + 1) b (bs ⟨d, by omega⟩) j.succ) = true)

private def projSwapPrefix {j t m b : Nat} (tr : ConvPrefix j ((t + 1) * m) ((t + 1) * b)) :
    ConvPrefix j m b :=
  fun l => (splitIdx (t + 1) m (tr l).1 0, splitIdx (t + 1) b (tr l).2 0)

private theorem bernoulli_rat (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ t : Nat, 1 - (t : ℚ) * (1 - p) ≤ p ^ t
  | 0 => by simp
  | t + 1 => by
      have ih := bernoulli_rat p hp0 hp1 t
      have hnonneg : 0 ≤ (1 - p) * (1 - p ^ t) :=
        mul_nonneg (by linarith) (by have := pow_le_one₀ hp0 hp1 (n := t); linarith)
      rw [pow_succ]; push_cast; nlinarith

private theorem swapLast_orig_accept_eq {d m b t : Nat} (G : FinPublicAMGame (d + 2) m b)
    (tr : ConvPrefix d ((t + 1) * m) ((t + 1) * b)) (a0 c : Fin (2 ^ m)) (y0 z : Fin (2 ^ b)) :
    optAccProbPubRem G (j := d + 2) (d := 0) rfl
      (snocPrefix (snocPrefix (projSwapPrefix tr) (a0, y0)) (c, z)) =
    if G.accept
        (fun i : Fin (d + 2) =>
          if hi : i.val < d then (projSwapPrefix tr ⟨i.val, hi⟩).1
          else if i.val = d then a0 else c)
        (fun i : Fin (d + 2) =>
          if hi : i.val < d then (projSwapPrefix tr ⟨i.val, hi⟩).2
          else if i.val = d then y0 else z) = true then (1 : ℚ) else 0 := by
  unfold optAccProbPubRem
  have hfun : ∀ i : Fin (d + 2),
      snocPrefix (snocPrefix (projSwapPrefix tr) (a0, y0)) (c, z) (Fin.cast rfl i) =
      (if hi : i.val < d then (projSwapPrefix tr ⟨i.val, hi⟩).1 else if i.val = d then a0 else c,
       if hi : i.val < d then (projSwapPrefix tr ⟨i.val, hi⟩).2 else if i.val = d then y0 else z) := by
    intro i
    by_cases h1 : i.val < d
    · simp only [h1, ↓reduceDIte, Fin.cast_refl, id_eq]
      rw [snocPrefix_mk_lt _ _ i.val (by omega), snocPrefix_mk_lt _ _ i.val h1]
    · by_cases h2 : i.val = d
      · simp only [h1, ↓reduceDIte, Fin.cast_refl, id_eq]
        simp only [h2, ↓reduceIte]
        rw [snocPrefix_mk_lt _ _ i.val (by omega)]
        have hlast : (⟨i.val, by omega⟩ : Fin (d + 1)) = Fin.last d := by ext; exact h2
        rw [hlast, snocPrefix_last]
      · simp only [h1, ↓reduceDIte, Fin.cast_refl, id_eq]
        simp only [h2, ↓reduceIte]
        have hlast : i = Fin.last (d + 1) := by ext; simp only [Fin.val_last]; omega
        rw [hlast, snocPrefix_last]
  have hA : (fun i : Fin (d + 2) =>
      (snocPrefix (snocPrefix (projSwapPrefix tr) (a0, y0)) (c, z) (Fin.cast rfl i)).1) =
      (fun i : Fin (d + 2) =>
        if hi : i.val < d then (projSwapPrefix tr ⟨i.val, hi⟩).1 else if i.val = d then a0 else c) := by
    funext i; exact congrArg Prod.fst (hfun i)
  have hB : (fun i : Fin (d + 2) =>
      (snocPrefix (snocPrefix (projSwapPrefix tr) (a0, y0)) (c, z) (Fin.cast rfl i)).2) =
      (fun i : Fin (d + 2) =>
        if hi : i.val < d then (projSwapPrefix tr ⟨i.val, hi⟩).2 else if i.val = d then y0 else z) := by
    funext i; exact congrArg Prod.snd (hfun i)
  rw [hA, hB]

private theorem swapLast_sim_accept_eq {d m b t : Nat} (G : FinPublicAMGame (d + 2) m b)
    (tr : ConvPrefix d ((t + 1) * m) ((t + 1) * b)) (a0 : Fin (2 ^ m))
    (cs : Fin t → Fin (2 ^ m)) (y' : Fin (2 ^ ((t + 1) * b))) :
    optAccProbPubRem (swapLastFinGame G t) (j := d + 1) (d := 0) rfl
      (snocPrefix tr ((splitHeadTail t m).symm (a0, cs), y')) =
    if (∀ cIdx : Fin t,
      G.accept
        (fun i : Fin (d + 2) =>
          if hi : i.val < d then (projSwapPrefix tr ⟨i.val, hi⟩).1
          else if i.val = d then a0 else cs cIdx)
        (fun i : Fin (d + 2) =>
          if hi : i.val < d then (projSwapPrefix tr ⟨i.val, hi⟩).2
          else if i.val = d then splitIdx (t + 1) b y' 0 else splitIdx (t + 1) b y' cIdx.succ) = true)
    then (1 : ℚ) else 0 := by
  unfold optAccProbPubRem swapLastFinGame
  have hlt : ∀ (i : Nat) (hi : i < d),
      snocPrefix tr ((splitHeadTail t m).symm (a0, cs), y') (Fin.cast rfl ⟨i, by omega⟩) = tr ⟨i, hi⟩ :=
    fun i hi => by simp only [Fin.cast_refl, id_eq]; exact snocPrefix_mk_lt tr _ i hi _
  have hlast : snocPrefix tr ((splitHeadTail t m).symm (a0, cs), y') (Fin.cast rfl ⟨d, by omega⟩) =
      ((splitHeadTail t m).symm (a0, cs), y') := by
    simp only [Fin.cast_refl, id_eq]
    have : (⟨d, by omega⟩ : Fin (d + 1)) = Fin.last d := by ext; rfl
    rw [this, snocPrefix_last]
  have hiff : ∀ cIdx : Fin t,
      G.accept
        (fun i : Fin (d + 2) =>
          if hi : i.val < d then
            splitIdx (t + 1) m (snocPrefix tr ((splitHeadTail t m).symm (a0, cs), y')
              (Fin.cast rfl ⟨i.val, by omega⟩)).1 0
          else if i.val = d then
            splitIdx (t + 1) m (snocPrefix tr ((splitHeadTail t m).symm (a0, cs), y')
              (Fin.cast rfl ⟨d, by omega⟩)).1 0
          else
            splitIdx (t + 1) m (snocPrefix tr ((splitHeadTail t m).symm (a0, cs), y')
              (Fin.cast rfl ⟨d, by omega⟩)).1 cIdx.succ)
        (fun i : Fin (d + 2) =>
          if hi : i.val < d then
            splitIdx (t + 1) b (snocPrefix tr ((splitHeadTail t m).symm (a0, cs), y')
              (Fin.cast rfl ⟨i.val, by omega⟩)).2 0
          else if i.val = d then
            splitIdx (t + 1) b (snocPrefix tr ((splitHeadTail t m).symm (a0, cs), y')
              (Fin.cast rfl ⟨d, by omega⟩)).2 0
          else
            splitIdx (t + 1) b (snocPrefix tr ((splitHeadTail t m).symm (a0, cs), y')
              (Fin.cast rfl ⟨d, by omega⟩)).2 cIdx.succ) =
      G.accept
        (fun i : Fin (d + 2) =>
          if hi : i.val < d then (projSwapPrefix tr ⟨i.val, hi⟩).1
          else if i.val = d then a0 else cs cIdx)
        (fun i : Fin (d + 2) =>
          if hi : i.val < d then (projSwapPrefix tr ⟨i.val, hi⟩).2
          else if i.val = d then splitIdx (t + 1) b y' 0 else splitIdx (t + 1) b y' cIdx.succ) := by
    intro cIdx
    congr 1
    · funext i
      by_cases h1 : i.val < d
      · simp only [h1, ↓reduceDIte, hlt i.val h1, projSwapPrefix]
      · by_cases h2 : i.val = d
        · simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceIte]
          rw [hlast]; simp [splitHeadTail, Equiv.apply_symm_apply]
        · simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceIte]
          rw [hlast]; simp [splitHeadTail, Equiv.apply_symm_apply]
    · funext i
      by_cases h1 : i.val < d
      · simp only [h1, ↓reduceDIte, hlt i.val h1, projSwapPrefix]
      · by_cases h2 : i.val = d
        · simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceIte]; rw [hlast]
        · simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceIte]; rw [hlast]
  simp only [hiff, decide_eq_true_eq]

private theorem projSwapPrefix_snoc {j t m b : Nat}
    (tr : ConvPrefix j ((t + 1) * m) ((t + 1) * b)) (a0 : Fin (2 ^ m))
    (cs : Fin t → Fin (2 ^ m)) (y' : Fin (2 ^ ((t + 1) * b))) :
    projSwapPrefix (snocPrefix tr ((splitHeadTail t m).symm (a0, cs), y')) =
      snocPrefix (projSwapPrefix tr) (a0, splitIdx (t + 1) b y' 0) := by
  funext l
  refine Fin.lastCases ?_ (fun l' => ?_) l
  · simp [projSwapPrefix, snocPrefix_last, splitHeadTail, Equiv.apply_symm_apply]
  · simp [projSwapPrefix, snocPrefix_castSucc]

private theorem swapLast_reidx {t m : Nat} (f : Fin (2 ^ ((t + 1) * m)) → ℚ) :
    ∑ a' : Fin (2 ^ ((t + 1) * m)), f a' =
      ∑ a0 : Fin (2 ^ m), ∑ cs : Fin t → Fin (2 ^ m), f ((splitHeadTail t m).symm (a0, cs)) := by
  rw [← (Equiv.sum_comp (splitHeadTail t m).symm f), Fintype.sum_prod_type]

private theorem swapLast_pow_split (t m : Nat) :
    (2 : ℚ) ^ ((t + 1) * m) = (2 : ℚ) ^ m * ((2 : ℚ) ^ m) ^ t := by
  rw [← pow_mul, Nat.add_mul, Nat.one_mul, pow_add, mul_comm, mul_comm m t]

private def swapLastGood {d m b t : Nat} (G : FinPublicAMGame (d + 2) m b)
    (tr : ConvPrefix d ((t + 1) * m) ((t + 1) * b)) (a0 : Fin (2 ^ m)) (y0 : Fin (2 ^ b)) :
    Finset (Fin (2 ^ m)) :=
  Finset.univ.filter fun c =>
    ∃ z : Fin (2 ^ b),
      G.accept
        (fun i : Fin (d + 2) =>
          if hi : i.val < d then (projSwapPrefix tr ⟨i.val, hi⟩).1
          else if i.val = d then a0 else c)
        (fun i : Fin (d + 2) =>
          if hi : i.val < d then (projSwapPrefix tr ⟨i.val, hi⟩).2
          else if i.val = d then y0 else z) = true

private theorem swapLast_orig_prob_eq {d m b t : Nat} (G : FinPublicAMGame (d + 2) m b)
    (tr : ConvPrefix d ((t + 1) * m) ((t + 1) * b)) (a0 : Fin (2 ^ m)) (y0 : Fin (2 ^ b)) :
    optAccProbPubRem G (j := d + 1) (d := 1) (by omega)
      (snocPrefix (projSwapPrefix tr) (a0, y0)) =
    ((swapLastGood G tr a0 y0).card : ℚ) / (2 : ℚ) ^ m := by
  unfold optAccProbPubRem; congr 1
  have hterm : ∀ c : Fin (2 ^ m),
      Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
        (fun z : Fin (2 ^ b) =>
          optAccProbPubRem G (j := d + 2) (d := 0) rfl
            (snocPrefix (snocPrefix (projSwapPrefix tr) (a0, y0)) (c, z))) =
      if c ∈ swapLastGood G tr a0 y0 then (1 : ℚ) else 0 := by
    intro c; simp only [swapLast_orig_accept_eq]
    by_cases hc : c ∈ swapLastGood G tr a0 y0
    · simp only [hc, ↓reduceIte]
      obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hc).2
      refine le_antisymm (Finset.sup'_le _ _ fun _ _ => by split_ifs <;> norm_num) ?_
      have h1 := Finset.le_sup' (f := fun z : Fin (2 ^ b) =>
        if G.accept (fun i : Fin (d + 2) =>
            if hi : i.val < d then (projSwapPrefix tr ⟨i.val, hi⟩).1
            else if i.val = d then a0 else c)
          (fun i : Fin (d + 2) =>
            if hi : i.val < d then (projSwapPrefix tr ⟨i.val, hi⟩).2
            else if i.val = d then y0 else z) = true then (1 : ℚ) else 0) (Finset.mem_univ z)
      simpa [hz] using h1
    · simp only [hc, ↓reduceIte]
      refine le_antisymm (Finset.sup'_le _ _ fun z _ => ?_)
        (le_trans (by split_ifs <;> norm_num)
          (Finset.le_sup' (f := _) (Finset.mem_univ (⟨0, Nat.pow_pos (by decide)⟩ : Fin (2 ^ b)))))
      have hne : ¬ G.accept (fun i : Fin (d + 2) =>
            if hi : i.val < d then (projSwapPrefix tr ⟨i.val, hi⟩).1
            else if i.val = d then a0 else c)
          (fun i : Fin (d + 2) =>
            if hi : i.val < d then (projSwapPrefix tr ⟨i.val, hi⟩).2
            else if i.val = d then y0 else z) = true :=
        fun hok => hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨z, hok⟩⟩)
      simp [hne]
  simp [hterm]

private theorem swapLast_lift_ge {d m b : Nat} (G : FinPublicAMGame (d + 2) m b) (t : Nat)
    (α β : ℚ)
    (hbase : ∀ tr : ConvPrefix d ((t + 1) * m) ((t + 1) * b),
      β + α * optAccProbPubRem G (j := d) (d := 2) (by omega) (projSwapPrefix tr) ≤
        optAccProbPubRem (swapLastFinGame G t) (j := d) (d := 1) (by omega) tr) :
    ∀ {j r : Nat} (h : j + r = d) (tr : ConvPrefix j ((t + 1) * m) ((t + 1) * b)),
      β + α * optAccProbPubRem G (j := j) (d := r + 2) (by omega) (projSwapPrefix tr) ≤
        optAccProbPubRem (swapLastFinGame G t) (j := j) (d := r + 1) (by omega) tr := by
  intro j r
  induction r generalizing j with
  | zero =>
      intro h tr
      have hjd : j = d := by omega
      subst hjd; exact hbase tr
  | succ r' ih =>
      intro h tr; unfold optAccProbPubRem
      rw [swapLast_reidx, swapLast_pow_split, le_div_iff₀ (by positivity)]
      calc
        (β + α * ((∑ a0 : Fin (2 ^ m), Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
            (fun y0 : Fin (2 ^ b) => optAccProbPubRem G (j := j + 1) (d := r' + 2) (by omega)
              (snocPrefix (projSwapPrefix tr) (a0, y0)))) / (2 : ℚ) ^ m)) *
          ((2 : ℚ) ^ m * ((2 : ℚ) ^ m) ^ t)
            = ∑ a0 : Fin (2 ^ m), ∑ _cs : Fin t → Fin (2 ^ m),
                (β + α * Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
                  (fun y0 : Fin (2 ^ b) => optAccProbPubRem G (j := j + 1) (d := r' + 2) (by omega)
                    (snocPrefix (projSwapPrefix tr) (a0, y0)))) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
              rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
              have h2m : (2 : ℚ) ^ m ≠ 0 := by positivity
              field_simp [h2m]
        _ ≤ _ := by
              refine Finset.sum_le_sum fun a0 _ => Finset.sum_le_sum fun cs _ => ?_
              obtain ⟨y0, _, hy0_eq⟩ := Finset.exists_mem_eq_sup'
                ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
                (fun y0 : Fin (2 ^ b) => optAccProbPubRem G (j := j + 1) (d := r' + 2) (by omega)
                  (snocPrefix (projSwapPrefix tr) (a0, y0)))
              let y' : Fin (2 ^ ((t + 1) * b)) :=
                (splitHeadTail t b).symm (y0, fun _ => ⟨0, Nat.pow_pos (by decide)⟩)
              have hy0 : splitIdx (t + 1) b y' 0 = y0 := by simp [y', splitHeadTail, Equiv.apply_symm_apply]
              rw [hy0_eq]
              have hih := ih (j := j + 1) (by omega) (snocPrefix tr ((splitHeadTail t m).symm (a0, cs), y'))
              rw [projSwapPrefix_snoc, hy0] at hih
              exact hih.trans (Finset.le_sup' (f := fun y : Fin (2 ^ ((t + 1) * b)) =>
                optAccProbPubRem (swapLastFinGame G t) (j := j + 1) (d := r' + 1) (by omega)
                  (snocPrefix tr ((splitHeadTail t m).symm (a0, cs), y))) (Finset.mem_univ y'))

private theorem swapLast_lift_le {d m b : Nat} (G : FinPublicAMGame (d + 2) m b) (t : Nat)
    (α β : ℚ) (hα : 0 ≤ α)
    (hbase : ∀ tr : ConvPrefix d ((t + 1) * m) ((t + 1) * b),
      optAccProbPubRem (swapLastFinGame G t) (j := d) (d := 1) (by omega) tr ≤
        β + α * optAccProbPubRem G (j := d) (d := 2) (by omega) (projSwapPrefix tr)) :
    ∀ {j r : Nat} (h : j + r = d) (tr : ConvPrefix j ((t + 1) * m) ((t + 1) * b)),
      optAccProbPubRem (swapLastFinGame G t) (j := j) (d := r + 1) (by omega) tr ≤
        β + α * optAccProbPubRem G (j := j) (d := r + 2) (by omega) (projSwapPrefix tr) := by
  intro j r
  induction r generalizing j with
  | zero =>
      intro h tr
      have hjd : j = d := by omega
      subst hjd; exact hbase tr
  | succ r' ih =>
      intro h tr; unfold optAccProbPubRem
      rw [swapLast_reidx, swapLast_pow_split, div_le_iff₀ (by positivity)]
      calc
        _ ≤ ∑ a0 : Fin (2 ^ m), ∑ _cs : Fin t → Fin (2 ^ m),
              (β + α * Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
                (fun y0 : Fin (2 ^ b) => optAccProbPubRem G (j := j + 1) (d := r' + 2) (by omega)
                  (snocPrefix (projSwapPrefix tr) (a0, y0)))) := by
              refine Finset.sum_le_sum fun a0 _ => Finset.sum_le_sum fun cs _ =>
                Finset.sup'_le _ _ fun y' _ => ?_
              have hih := ih (j := j + 1) (by omega) (snocPrefix tr ((splitHeadTail t m).symm (a0, cs), y'))
              rw [projSwapPrefix_snoc] at hih
              have hle := Finset.le_sup' (f := fun y : Fin (2 ^ b) =>
                optAccProbPubRem G (j := j + 1) (d := r' + 2) (by omega)
                  (snocPrefix (projSwapPrefix tr) (a0, y))) (Finset.mem_univ (splitIdx (t + 1) b y' 0))
              exact hih.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle hα))
        _ = (β + α * ((∑ a0 : Fin (2 ^ m), Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
              (fun y0 : Fin (2 ^ b) => optAccProbPubRem G (j := j + 1) (d := r' + 2) (by omega)
                (snocPrefix (projSwapPrefix tr) (a0, y0)))) / (2 : ℚ) ^ m)) *
            ((2 : ℚ) ^ m * ((2 : ℚ) ^ m) ^ t) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
              rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
              have h2m : (2 : ℚ) ^ m ≠ 0 := by positivity
              field_simp [h2m]

private theorem swapLastFinGame_complete_ind {d m b : Nat} (G : FinPublicAMGame (d + 2) m b)
    (t : Nat) :
    ∀ {j r : Nat} (h : j + r = d) (tr : ConvPrefix j ((t + 1) * m) ((t + 1) * b)),
      1 - (t : ℚ) * (1 - optAccProbPubRem G (j := j) (d := r + 2) (by omega) (projSwapPrefix tr)) ≤
        optAccProbPubRem (swapLastFinGame G t) (j := j) (d := r + 1) (by omega) tr := by
  have hrew : ∀ x : ℚ, 1 - (t : ℚ) * (1 - x) = (1 - (t : ℚ)) + (t : ℚ) * x := fun _ => by ring
  intro j r h tr
  rw [hrew]
  refine swapLast_lift_ge G t (t : ℚ) (1 - (t : ℚ)) (fun tr => ?_) h tr
  rw [← hrew]
  unfold optAccProbPubRem
  rw [swapLast_reidx, swapLast_pow_split, le_div_iff₀ (by positivity)]
  have hinner : ∀ a0 : Fin (2 ^ m),
      (1 - (t : ℚ) * (1 - Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
        (fun y0 : Fin (2 ^ b) => optAccProbPubRem G (j := d + 1) (d := 1) (by omega)
          (snocPrefix (projSwapPrefix tr) (a0, y0))))) * ((2 : ℚ) ^ m) ^ t ≤
      ∑ cs : Fin t → Fin (2 ^ m),
        Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
          (fun y' : Fin (2 ^ ((t + 1) * b)) =>
            optAccProbPubRem (swapLastFinGame G t) (j := d + 1) (d := 0) rfl
              (snocPrefix tr ((splitHeadTail t m).symm (a0, cs), y'))) := by
    intro a0
    obtain ⟨y0, _, hy0_eq⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
      (fun y0 : Fin (2 ^ b) => optAccProbPubRem G (j := d + 1) (d := 1) (by omega)
        (snocPrefix (projSwapPrefix tr) (a0, y0)))
    let Good := swapLastGood G tr a0 y0
    have hp1 : (Good.card : ℚ) / (2 : ℚ) ^ m ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    have hbern := bernoulli_rat ((Good.card : ℚ) / (2 : ℚ) ^ m) (by positivity) hp1 t
    have hpi_card : ((Fintype.piFinset fun _ : Fin t => Good).card : ℚ) = (Good.card : ℚ) ^ t := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
    have hsum_ge : ((Fintype.piFinset fun _ : Fin t => Good).card : ℚ) ≤
        ∑ cs : Fin t → Fin (2 ^ m), Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
          (fun y' : Fin (2 ^ ((t + 1) * b)) => optAccProbPubRem (swapLastFinGame G t) (j := d + 1) (d := 0) rfl
            (snocPrefix tr ((splitHeadTail t m).symm (a0, cs), y'))) := by
      calc
        ((Fintype.piFinset fun _ : Fin t => Good).card : ℚ)
            = ∑ _cs ∈ Fintype.piFinset fun _ : Fin t => Good, (1 : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ cs ∈ Fintype.piFinset fun _ : Fin t => Good,
              Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
                (fun y' : Fin (2 ^ ((t + 1) * b)) => optAccProbPubRem (swapLastFinGame G t) (j := d + 1) (d := 0) rfl
                  (snocPrefix tr ((splitHeadTail t m).symm (a0, cs), y'))) := by
              refine Finset.sum_le_sum fun cs hcs => ?_
              have hall : ∀ cIdx : Fin t, ∃ z : Fin (2 ^ b),
                  G.accept (fun i : Fin (d + 2) => if hi : i.val < d then (projSwapPrefix tr ⟨i.val, hi⟩).1
                      else if i.val = d then a0 else cs cIdx)
                    (fun i : Fin (d + 2) => if hi : i.val < d then (projSwapPrefix tr ⟨i.val, hi⟩).2
                      else if i.val = d then y0 else z) = true :=
                fun cIdx => (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hcs) cIdx)).2
              classical
              let zs : Fin t → Fin (2 ^ b) := fun cIdx => Classical.choose (hall cIdx)
              let y' : Fin (2 ^ ((t + 1) * b)) := (splitHeadTail t b).symm (y0, zs)
              refine le_trans ?_ (Finset.le_sup' (f := _) (Finset.mem_univ y'))
              rw [swapLast_sim_accept_eq]
              have htrue : ∀ cIdx : Fin t,
                  G.accept (fun i : Fin (d + 2) => if hi : i.val < d then (projSwapPrefix tr ⟨i.val, hi⟩).1
                      else if i.val = d then a0 else cs cIdx)
                    (fun i : Fin (d + 2) => if hi : i.val < d then (projSwapPrefix tr ⟨i.val, hi⟩).2
                      else if i.val = d then splitIdx (t + 1) b y' 0 else splitIdx (t + 1) b y' cIdx.succ) = true := by
                intro cIdx
                have h0 : splitIdx (t + 1) b y' 0 = y0 := by simp [y', splitHeadTail, Equiv.apply_symm_apply]
                have hs : splitIdx (t + 1) b y' cIdx.succ = zs cIdx := by
                  simp [y', splitHeadTail, Equiv.apply_symm_apply]
                simp only [h0, hs]; exact Classical.choose_spec (hall cIdx)
              simp [htrue]
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun cs =>
              le_trans (optAccProbPubRem_nonneg _ _ _)
                (Finset.le_sup' (f := fun y' : Fin (2 ^ ((t + 1) * b)) =>
                  optAccProbPubRem (swapLastFinGame G t) (j := d + 1) (d := 0) rfl
                    (snocPrefix tr ((splitHeadTail t m).symm (a0, cs), y')))
                  (Finset.mem_univ (⟨0, Nat.pow_pos (by decide)⟩ : Fin (2 ^ ((t + 1) * b)))))
    rw [hy0_eq, swapLast_orig_prob_eq]
    have hmul := mul_le_mul_of_nonneg_right hbern (by positivity : (0 : ℚ) ≤ ((2 : ℚ) ^ m) ^ t)
    rw [div_pow, div_mul_cancel₀ _ (by positivity), ← hpi_card] at hmul
    exact hmul.trans hsum_ge
  calc
    (1 - (t : ℚ) * (1 - (∑ a0 : Fin (2 ^ m), Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
        (fun y0 : Fin (2 ^ b) => optAccProbPubRem G (j := d + 1) (d := 1) (by omega)
          (snocPrefix (projSwapPrefix tr) (a0, y0)))) / (2 : ℚ) ^ m)) * ((2 : ℚ) ^ m * ((2 : ℚ) ^ m) ^ t)
        = ∑ a0 : Fin (2 ^ m), (1 - (t : ℚ) * (1 - Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
            (fun y0 : Fin (2 ^ b) => optAccProbPubRem G (j := d + 1) (d := 1) (by omega)
              (snocPrefix (projSwapPrefix tr) (a0, y0))))) * ((2 : ℚ) ^ m) ^ t := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one, ← Finset.mul_sum, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one]
          have h2m : (2 : ℚ) ^ m ≠ 0 := by positivity
          field_simp [h2m]
    _ ≤ _ := Finset.sum_le_sum fun a0 _ => hinner a0

private theorem swapLastFinGame_sound_ind {d m b : Nat} (G : FinPublicAMGame (d + 2) m b)
    (t : Nat) :
    ∀ {j r : Nat} (h : j + r = d) (tr : ConvPrefix j ((t + 1) * m) ((t + 1) * b)),
      optAccProbPubRem (swapLastFinGame G t) (j := j) (d := r + 1) (by omega) tr ≤
        (2 : ℚ) ^ b / (2 : ℚ) ^ t +
          2 * optAccProbPubRem G (j := j) (d := r + 2) (by omega) (projSwapPrefix tr) := by
  refine swapLast_lift_le G t 2 ((2 : ℚ) ^ b / (2 : ℚ) ^ t) (by norm_num) fun tr => ?_
  unfold optAccProbPubRem
  rw [swapLast_reidx, swapLast_pow_split]
  have hinner : ∀ a0 : Fin (2 ^ m),
      (∑ cs : Fin t → Fin (2 ^ m), Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
        (fun y' : Fin (2 ^ ((t + 1) * b)) => optAccProbPubRem (swapLastFinGame G t) (j := d + 1) (d := 0) rfl
          (snocPrefix tr ((splitHeadTail t m).symm (a0, cs), y')))) / ((2 : ℚ) ^ m) ^ t ≤
      (2 : ℚ) ^ b / (2 : ℚ) ^ t + 2 * Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
        (fun y0 : Fin (2 ^ b) => optAccProbPubRem G (j := d + 1) (d := 1) (by omega)
          (snocPrefix (projSwapPrefix tr) (a0, y0))) := by
    intro a0
    set q := Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
      (fun y0 : Fin (2 ^ b) => optAccProbPubRem G (j := d + 1) (d := 1) (by omega)
        (snocPrefix (projSwapPrefix tr) (a0, y0)))
    by_cases hq : (1 / 2 : ℚ) < q
    · have hle1 : (∑ cs : Fin t → Fin (2 ^ m), Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
          (fun y' : Fin (2 ^ ((t + 1) * b)) => optAccProbPubRem (swapLastFinGame G t) (j := d + 1) (d := 0) rfl
            (snocPrefix tr ((splitHeadTail t m).symm (a0, cs), y')))) / ((2 : ℚ) ^ m) ^ t ≤ 1 := by
        rw [div_le_one (by positivity)]
        calc _ ≤ ∑ _cs : Fin t → Fin (2 ^ m), (1 : ℚ) :=
              Finset.sum_le_sum fun _ _ => Finset.sup'_le _ _ fun _ _ => optAccProbPubRem_le_one _ _ _
          _ = ((2 : ℚ) ^ m) ^ t := by simp
      have hnn : (0 : ℚ) ≤ (2 : ℚ) ^ b / (2 : ℚ) ^ t := by positivity
      linarith
    · push Not at hq
      have hGood_le : ∀ y0 : Fin (2 ^ b), ((swapLastGood G tr a0 y0).card : ℚ) / (2 : ℚ) ^ m ≤ q := fun y0 => by
        rw [← swapLast_orig_prob_eq G tr a0 y0]
        exact Finset.le_sup' (f := fun y : Fin (2 ^ b) => optAccProbPubRem G (j := d + 1) (d := 1) (by omega)
          (snocPrefix (projSwapPrefix tr) (a0, y))) (Finset.mem_univ y0)
      let Uset : Finset (Fin t → Fin (2 ^ m)) :=
        Finset.univ.biUnion fun y0 : Fin (2 ^ b) => Fintype.piFinset fun _ : Fin t => swapLastGood G tr a0 y0
      have hsum_le : ∑ cs : Fin t → Fin (2 ^ m),
          Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
            (fun y' : Fin (2 ^ ((t + 1) * b)) => optAccProbPubRem (swapLastFinGame G t) (j := d + 1) (d := 0) rfl
              (snocPrefix tr ((splitHeadTail t m).symm (a0, cs), y'))) ≤ (Uset.card : ℚ) := by
        calc
          _ ≤ ∑ cs : Fin t → Fin (2 ^ m), if cs ∈ Uset then (1 : ℚ) else 0 := by
                refine Finset.sum_le_sum fun cs _ => ?_
                by_cases hmem : cs ∈ Uset
                · simp only [hmem, ↓reduceIte]; exact Finset.sup'_le _ _ fun _ _ => optAccProbPubRem_le_one _ _ _
                · simp only [hmem, ↓reduceIte]; refine Finset.sup'_le _ _ fun y' _ => ?_
                  rw [swapLast_sim_accept_eq]
                  have hfalse : ¬ (∀ cIdx : Fin t,
                      G.accept (fun i : Fin (d + 2) => if hi : i.val < d then (projSwapPrefix tr ⟨i.val, hi⟩).1
                          else if i.val = d then a0 else cs cIdx)
                        (fun i : Fin (d + 2) => if hi : i.val < d then (projSwapPrefix tr ⟨i.val, hi⟩).2
                          else if i.val = d then splitIdx (t + 1) b y' 0
                          else splitIdx (t + 1) b y' cIdx.succ) = true) :=
                    fun hall => hmem (Finset.mem_biUnion.mpr ⟨splitIdx (t + 1) b y' 0, Finset.mem_univ _,
                      Fintype.mem_piFinset.mpr fun cIdx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                        ⟨splitIdx (t + 1) b y' cIdx.succ, hall cIdx⟩⟩⟩)
                  simp [hfalse]
          _ = (Uset.card : ℚ) := by simp
      have hU_le : (Uset.card : ℚ) / ((2 : ℚ) ^ m) ^ t ≤ (2 : ℚ) ^ b / (2 : ℚ) ^ t := by
        have hbi : (Uset.card : ℚ) ≤ ∑ y0 : Fin (2 ^ b), ((swapLastGood G tr a0 y0).card : ℚ) ^ t := by
          have hnat : Uset.card ≤ ∑ y0 : Fin (2 ^ b), (swapLastGood G tr a0 y0).card ^ t :=
            (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun y0 _ => by
              rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin])
          exact_mod_cast hnat
        calc
          (Uset.card : ℚ) / ((2 : ℚ) ^ m) ^ t
              ≤ (∑ y0 : Fin (2 ^ b), ((swapLastGood G tr a0 y0).card : ℚ) ^ t) / ((2 : ℚ) ^ m) ^ t :=
                div_le_div_of_nonneg_right hbi (by positivity)
          _ = ∑ y0 : Fin (2 ^ b), (((swapLastGood G tr a0 y0).card : ℚ) / (2 : ℚ) ^ m) ^ t := by
                rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ => (div_pow ..).symm
          _ ≤ ∑ _y0 : Fin (2 ^ b), (1 / 2 : ℚ) ^ t :=
                Finset.sum_le_sum fun y0 _ => pow_le_pow_left₀ (by positivity) ((hGood_le y0).trans hq) t
          _ = (2 : ℚ) ^ b / (2 : ℚ) ^ t := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow, div_eq_mul_inv]
      have hqnn : 0 ≤ q := le_trans (optAccProbPubRem_nonneg _ _ _)
        (Finset.le_sup' (f := fun y0 : Fin (2 ^ b) => optAccProbPubRem G (j := d + 1) (d := 1) (by omega)
          (snocPrefix (projSwapPrefix tr) (a0, y0))) (Finset.mem_univ (⟨0, Nat.pow_pos (by decide)⟩ : Fin (2 ^ b))))
      have h1 := (div_le_div_of_nonneg_right hsum_le (by positivity)).trans hU_le
      linarith
  rw [← div_div, Finset.sum_div, Finset.sum_div]
  calc
    ∑ a0 : Fin (2 ^ m), (∑ cs : Fin t → Fin (2 ^ m), _) / (2 : ℚ) ^ m / ((2 : ℚ) ^ m) ^ t
        = (∑ a0 : Fin (2 ^ m), (∑ cs : Fin t → Fin (2 ^ m), _) / ((2 : ℚ) ^ m) ^ t) / (2 : ℚ) ^ m := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ => div_right_comm ..
    _ ≤ (∑ a0 : Fin (2 ^ m), ((2 : ℚ) ^ b / (2 : ℚ) ^ t +
          2 * Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
            (fun y0 : Fin (2 ^ b) => optAccProbPubRem G (j := d + 1) (d := 1) (by omega)
              (snocPrefix (projSwapPrefix tr) (a0, y0))))) / (2 : ℚ) ^ m :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun a0 _ => hinner a0) (by positivity)
    _ = (2 : ℚ) ^ b / (2 : ℚ) ^ t + 2 * ((∑ a0 : Fin (2 ^ m),
          Finset.univ.sup' ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
            (fun y0 : Fin (2 ^ b) => optAccProbPubRem G (j := d + 1) (d := 1) (by omega)
              (snocPrefix (projSwapPrefix tr) (a0, y0)))) / (2 : ℚ) ^ m) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
          have h2m : (2 : ℚ) ^ m ≠ 0 := by positivity
          field_simp [h2m]

/-- Certified `CorePolyTimeFn` Babai–Moran last-exchange collapse protocol. -/
def swapLastProtocol {d : Nat} (A : PublicAMProtocol (d + 2)) (tPoly : PolyExpr) :
    PublicAMProtocol (d + 1) where
  coinPoly := .mul (.add tPoly (.const 1)) A.coinPoly
  repPoly := .mul (.add tPoly (.const 1)) A.repPoly
  accept := fun x as bs =>
    let t := tPoly.eval x.length
    let m := A.coinLen x
    let b := A.repLen x
    decide (∀ j : Fin t,
      A.accept x
        (fun i : Fin (d + 2) =>
          if h : i.val < d then splitBlock m (as ⟨i.val, by omega⟩) 0
          else if i.val = d then splitBlock m (as ⟨d, by omega⟩) 0
          else splitBlock m (as ⟨d, by omega⟩) (j.val + 1))
        (fun i : Fin (d + 2) =>
          if h : i.val < d then splitBlock b (bs ⟨i.val, by omega⟩) 0
          else if i.val = d then splitBlock b (bs ⟨d, by omega⟩) 0
          else splitBlock b (bs ⟨d, by omega⟩) (j.val + 1)) = true)
  core_accept := by
    let xFn : Word → Word := fun z => fstWord (fstWord z)
    let asFn : Word → Word := fun z => sndWord (fstWord z)
    let bsFn : Word → Word := fun z => sndWord z
    let tFn : Word → Word := fun z => List.replicate (tPoly.eval (xFn z).length) true
    let mFn : Word → Word := fun z => List.replicate (A.coinPoly.eval (xFn z).length) true
    let bFn : Word → Word := fun z => List.replicate (A.repPoly.eval (xFn z).length) true
    have hx : CorePolyTimeFn xFn := core_fst_of core_fst
    have has : CorePolyTimeFn asFn := core_snd_of core_fst
    have hbs : CorePolyTimeFn bsFn := core_snd
    have ht : CorePolyTimeFn tFn := core_polyExpr_unary tPoly hx
    have hm : CorePolyTimeFn mFn := core_polyExpr_unary A.coinPoly hx
    have hb : CorePolyTimeFn bFn := core_polyExpr_unary A.repPoly hx
    let aPref : Fin (d + 1) → Word → Word := fun i z => (unpackWord i (asFn z)).take (mFn z).length
    let bPref : Fin (d + 1) → Word → Word := fun i z => (unpackWord i (bsFn z)).take (bFn z).length
    have haPref : ∀ i, CorePolyTimeFn (aPref i) := fun i =>
      core_takeLen hm (core_comp (core_unpackWord i) has)
    have hbPref : ∀ i, CorePolyTimeFn (bPref i) := fun i =>
      core_takeLen hb (core_comp (core_unpackWord i) hbs)
    let stepFn : Word → Word → Word → Word := fun z _ st =>
      let remA := fstWord (fstWord st)
      let remB := sndWord (fstWord st)
      let okW := sndWord st
      let curA := remA.take (mFn z).length
      let curB := remB.take (bFn z).length
      let nxtA := remA.drop (mFn z).length
      let nxtB := remB.drop (bFn z).length
      let ok := A.accept (xFn z)
        (fun i : Fin (d + 2) => if h : i.val < d then aPref ⟨i.val, by omega⟩ z
          else if i.val = d then aPref ⟨d, by omega⟩ z else curA)
        (fun i : Fin (d + 2) => if h : i.val < d then bPref ⟨i.val, by omega⟩ z
          else if i.val = d then bPref ⟨d, by omega⟩ z else curB)
      pairWord (pairWord nxtA nxtB) [if okW = [true] then ok else false]
    have hstep : CorePolyTimeFn (fun p =>
        stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
      have hz := core_fst
      have hst := core_snd_of core_snd
      have hremA := core_fst_of (core_fst_of hst)
      have hremB := core_snd_of (core_fst_of hst)
      have hokW := core_snd_of hst
      have hcurA := core_takeLen (core_comp hm hz) hremA
      have hcurB := core_takeLen (core_comp hb hz) hremB
      have hnxtA := core_dropLen (core_comp hm hz) hremA
      have hnxtB := core_dropLen (core_comp hb hz) hremB
      have hArg : ∀ (pref : Fin (d + 1) → Word → Word) (_ : ∀ i, CorePolyTimeFn (pref i))
          (cur : Word → Word) (_ : CorePolyTimeFn cur) (i : Fin (d + 2)),
          CorePolyTimeFn (fun p => if h : i.val < d then pref ⟨i.val, by omega⟩ (fstWord p)
            else if i.val = d then pref ⟨d, by omega⟩ (fstWord p) else cur p) := by
        intro pref hpref cur hcur i
        by_cases h1 : i.val < d
        · exact (core_comp (hpref ⟨i.val, by omega⟩) hz).of_eq fun _ => by simp [h1]
        · by_cases h2 : i.val = d
          · exact (core_comp (hpref ⟨d, by omega⟩) hz).of_eq fun _ => by simp [h2]
          · exact hcur.of_eq fun _ => by simp [h1, h2]
      have hok := core_comp A.core_accept
        (core_pair (core_pair (core_comp hx hz) (core_packWords (hArg aPref haPref _ hcurA)))
          (core_packWords (hArg bPref hbPref _ hcurB)))
      refine (core_pair (core_pair hnxtA hnxtB)
        (core_iteBool (core_eqBit hokW (core_const [true])) hok (core_const [false]))).of_eq fun p => ?_
      dsimp only [stepFn]; simp only [fstWord_pairWord, sndWord_pairWord, unpackWord_packWords]
      by_cases hT : sndWord (sndWord (sndWord p)) = [true] <;> simp [hT]
    let aAt : Fin (d + 1) → Word → Word := fun i z => unpackWord i (asFn z)
    let bAt : Fin (d + 1) → Word → Word := fun i z => unpackWord i (bsFn z)
    let okCopy : Word → Nat → Bool := fun z c =>
      A.accept (xFn z)
        (fun i : Fin (d + 2) => if h : i.val < d then splitBlock (mFn z).length (aAt ⟨i.val, by omega⟩ z) 0
          else if i.val = d then splitBlock (mFn z).length (aAt ⟨d, by omega⟩ z) 0
          else splitBlock (mFn z).length (aAt ⟨d, by omega⟩ z) (c + 1))
        (fun i : Fin (d + 2) => if h : i.val < d then splitBlock (bFn z).length (bAt ⟨i.val, by omega⟩ z) 0
          else if i.val = d then splitBlock (bFn z).length (bAt ⟨d, by omega⟩ z) 0
          else splitBlock (bFn z).length (bAt ⟨d, by omega⟩ z) (c + 1))
    let Inv : Word → Nat → Word → Prop := fun z j st =>
      st = pairWord
        (pairWord ((aAt ⟨d, by omega⟩ z).drop ((j + 1) * (mFn z).length))
          ((bAt ⟨d, by omega⟩ z).drop ((j + 1) * (bFn z).length)))
        [decide (∀ c : Nat, c < j → okCopy z c = true)]
    have hstep_inv : ∀ z j st, Inv z j st → Inv z (j + 1) (stepFn z (List.replicate j true) st) := by
      intro z j st hst
      dsimp only [Inv, stepFn] at hst ⊢
      rw [hst, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        drop_drop_mul, drop_drop_mul]
      congr 1; congr 1
      have hEq : ∀ (atF : Fin (d + 1) → Word) (len : Nat),
          (fun i : Fin (d + 2) => if h : i.val < d then (atF ⟨i.val, by omega⟩).take len
            else if i.val = d then (atF ⟨d, by omega⟩).take len
            else ((atF ⟨d, by omega⟩).drop ((j + 1) * len)).take len) =
          (fun i : Fin (d + 2) => if h : i.val < d then splitBlock len (atF ⟨i.val, by omega⟩) 0
            else if i.val = d then splitBlock len (atF ⟨d, by omega⟩) 0
            else splitBlock len (atF ⟨d, by omega⟩) (j + 1)) := fun atF len => by
        funext i
        by_cases h1 : i.val < d
        · simp [h1, splitBlock]
        · by_cases h2 : i.val = d <;> simp [h1, h2, splitBlock]
      dsimp only [aPref, bPref]
      rw [hEq (fun i => aAt i z) (mFn z).length, hEq (fun i => bAt i z) (bFn z).length]
      change (if [decide (∀ c : Nat, c < j → okCopy z c = true)] = [true] then okCopy z j else false) =
        decide (∀ c : Nat, c < j + 1 → okCopy z c = true)
      by_cases hprev : ∀ c : Nat, c < j → okCopy z c = true
      · simp only [decide_eq_true hprev, ↓reduceIte]
        cases hcur : okCopy z j
        · symm; rw [decide_eq_false_iff_not]; intro hall
          have := hall j (Nat.lt_succ_self j); rw [hcur] at this; cases this
        · symm; rw [decide_eq_true_eq]; intro c hc
          rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | rfl
          · exact hprev c hlt
          · exact hcur
      · simp only [decide_eq_false hprev, List.cons.injEq, and_true, Bool.false_eq_true, ↓reduceIte]
        symm; rw [decide_eq_false_iff_not]
        intro hall; exact hprev fun c hc => hall c (Nat.lt_succ_of_lt hc)
    have hfold := core_boundedIndexFold (budgetFn := tFn)
      (initFn := fun z => pairWord (pairWord ((aAt ⟨d, by omega⟩ z).drop (mFn z).length)
        ((bAt ⟨d, by omega⟩ z).drop (bFn z).length)) [true])
      (stepFn := stepFn) ht
      (core_pair (core_pair (core_dropLen hm (core_comp (core_unpackWord (⟨d, by omega⟩ : Fin (d + 1))) has))
        (core_dropLen hb (core_comp (core_unpackWord (⟨d, by omega⟩ : Fin (d + 1))) hbs))) (core_const [true]))
      hstep Inv 8 1
      (fun z => by dsimp only [Inv]; simp) (fun z j st _ hst => hstep_inv z j st hst)
      (fun z j st hst => by
        rw [hst, pairWord_length, pairWord_length, List.length_singleton, pow_one]
        have hA : ((aAt ⟨d, by omega⟩ z).drop ((j + 1) * (mFn z).length)).length ≤ z.length :=
          (List.length_drop ..).le.trans ((Nat.sub_le ..).trans ((unpackWord_length_le _ _).trans
            ((HeytingRefutationLattice.sndWord_length_le _).trans
              (HeytingRefutationLattice.fstWord_length_le z))))
        have hB : ((bAt ⟨d, by omega⟩ z).drop ((j + 1) * (bFn z).length)).length ≤ z.length :=
          (List.length_drop ..).le.trans ((Nat.sub_le ..).trans ((unpackWord_length_le _ _).trans
            (HeytingRefutationLattice.sndWord_length_le z)))
        omega)
    refine (core_snd_of hfold).of_eq fun z => ?_
    have hinv_n := foldl_range_inv (fun k st => stepFn z (List.replicate k true) st) (Inv z)
      (pairWord (pairWord ((aAt ⟨d, by omega⟩ z).drop (mFn z).length)
        ((bAt ⟨d, by omega⟩ z).drop (bFn z).length)) [true])
      (by dsimp only [Inv]; simp) (hstep_inv z) (tFn z).length
    rw [hinv_n, sndWord_pairWord]; congr 1; congr 1
    simp only [okCopy, aAt, bAt, xFn, asFn, bsFn, tFn, mFn, bFn, List.length_replicate,
      PublicAMProtocol.coinLen, PublicAMProtocol.repLen]
    refine propext ⟨fun h j => h j.val j.isLt, fun h c hc => h ⟨c, hc⟩⟩

/-- Game-level identity: `(swapLastProtocol A tPoly).toFinGame x` equals
`swapLastFinGame (A.toFinGame x) (tPoly.eval x.length)`. -/
theorem swapLastProtocol_toFinGame {d : Nat} (A : PublicAMProtocol (d + 2)) (tPoly : PolyExpr)
    (x : Word) :
    (swapLastProtocol A tPoly).toFinGame x = swapLastFinGame (A.toFinGame x) (tPoly.eval x.length) := by
  unfold PublicAMProtocol.toFinGame swapLastProtocol swapLastFinGame
  dsimp only [PublicAMProtocol.coinLen, PublicAMProtocol.repLen, PolyExpr.eval]
  congr 1; funext as bs; congr 1
  refine propext (forall_congr' fun j => ?_)
  have hMap : ∀ (len : Nat) (xs : Fin (d + 1) → Fin (2 ^ ((tPoly.eval x.length + 1) * len))),
      (fun i : Fin (d + 2) =>
        if h : i.val < d then splitBlock len (wordOfIdx ((tPoly.eval x.length + 1) * len) (xs ⟨i.val, by omega⟩)) 0
        else if i.val = d then splitBlock len (wordOfIdx ((tPoly.eval x.length + 1) * len) (xs ⟨d, by omega⟩)) 0
        else splitBlock len (wordOfIdx ((tPoly.eval x.length + 1) * len) (xs ⟨d, by omega⟩)) (j.val + 1)) =
      (fun i : Fin (d + 2) => wordOfIdx len
        (if h : i.val < d then splitIdx (tPoly.eval x.length + 1) len (xs ⟨i.val, by omega⟩) 0
         else if i.val = d then splitIdx (tPoly.eval x.length + 1) len (xs ⟨d, by omega⟩) 0
         else splitIdx (tPoly.eval x.length + 1) len (xs ⟨d, by omega⟩) j.succ)) := fun len xs => by
    funext i
    by_cases h1 : i.val < d
    · simp only [h1, ↓reduceDIte]; exact (wordOfIdx_splitIdx _ _ _ 0).symm
    · by_cases h2 : i.val = d
      · simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceIte]; exact (wordOfIdx_splitIdx _ _ _ 0).symm
      · simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceIte]; exact (wordOfIdx_splitIdx _ _ _ j.succ).symm
  change (A.accept x _ _ = true) ↔ (A.accept x _ _ = true)
  rw [hMap (A.coinPoly.eval x.length) as, hMap (A.repPoly.eval x.length) bs]; rfl

/-- **Babai–Moran Single-Round Collapse (`publicAM_collapse_step`):**
Every `(d + 2)`-round public-coin Arthur–Merlin language collapses to `(d + 1)` rounds. -/
theorem publicAM_collapse_step (d : Nat) (L : Lang) :
    PublicAM (d + 2) L → PublicAM (d + 1) L := by
  intro hpub
  unfold PublicAM at hpub ⊢
  rw [publicAMGap_iff_optAccProb] at hpub ⊢
  obtain ⟨A, hcA, hsA⟩ := hpub
  let uPoly : PolyExpr := .mul (.const 12) (.add A.repPoly (.const 6))
  let Aamp := amplifyPubPoly A uPoly
  let tPoly : PolyExpr := .add Aamp.repPoly (.const 4)
  refine ⟨swapLastProtocol Aamp tPoly, fun x hx => ?_, fun x hx => ?_⟩
  · have hgame : optAccProbPub (swapLastProtocol Aamp tPoly) x =
        optAccProbPubFin (swapLastFinGame (Aamp.toFinGame x) (tPoly.eval x.length)) := by
      unfold optAccProbPub; rw [swapLastProtocol_toFinGame]; rfl
    rw [hgame]
    have hcomp := swapLastFinGame_complete_ind (Aamp.toFinGame x) (tPoly.eval x.length)
      (j := 0) (r := d) (Nat.zero_add d) (emptyPrefix _ _)
    have hproj : projSwapPrefix (emptyPrefix ((tPoly.eval x.length + 1) * Aamp.coinLen x)
        ((tPoly.eval x.length + 1) * Aamp.repLen x)) = emptyPrefix _ _ := by
      funext l; exact Fin.elim0 l
    rw [hproj] at hcomp
    have hamp_c : 1 - (8 / 9 : ℚ) ^ (uPoly.eval x.length) ≤ optAccProbPubFin (Aamp.toFinGame x) := by
      rw [amplifyPubPoly_toFinGame]
      exact parMajPubFinGame_complete (A.toFinGame x) (uPoly.eval x.length) (hcA x hx)
    set b := A.repLen x
    set u := uPoly.eval x.length
    set t := tPoly.eval x.length
    have hu_eq : u = 12 * (b + 6) := rfl
    have ht_eq : t = 2 * u * b + 4 := rfl
    have hrat : (t : ℚ) * (8 / 9 : ℚ) ^ u ≤ 1 / 3 := by
      have h1 : 3 * t ≤ 2 ^ (2 * b + 12) := by
        have hb1 : b + 1 ≤ 2 ^ b := nat_add_one_le_two_pow b
        have hb2 : (b + 1) ^ 2 ≤ 2 ^ (2 * b) := by
          calc (b + 1) ^ 2 ≤ (2 ^ b) ^ 2 := Nat.pow_le_pow_left hb1 2
            _ = 2 ^ (2 * b) := by rw [← Nat.pow_mul, mul_comm]
        have hlin : 3 * t ≤ 4096 * (b + 1) ^ 2 := by
          have hb_sq : b * b ≤ (b + 1) ^ 2 := by
            rw [sq]; exact Nat.mul_le_mul (Nat.le_succ b) (Nat.le_succ b)
          have hb_le : b ≤ (b + 1) ^ 2 := by
            have : 1 ≤ b + 1 := Nat.succ_pos b
            calc b ≤ b + 1 := Nat.le_succ b
              _ = (b + 1) * 1 := (Nat.mul_one _).symm
              _ ≤ (b + 1) * (b + 1) := Nat.mul_le_mul_left _ this
              _ = (b + 1) ^ 2 := (sq _).symm
          have h1_le : 1 ≤ (b + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos b)
          have h3t : 3 * t = 72 * (b * b) + 432 * b + 12 := by rw [ht_eq, hu_eq]; ring
          omega
        have hpow : 4096 * 2 ^ (2 * b) = 2 ^ (2 * b + 12) := by
          rw [Nat.pow_add]; ring
        calc 3 * t ≤ 4096 * (b + 1) ^ 2 := hlin
          _ ≤ 4096 * 2 ^ (2 * b) := Nat.mul_le_mul_left 4096 hb2
          _ = 2 ^ (2 * b + 12) := hpow
      have hq1 : (3 : ℚ) * (t : ℚ) ≤ (2 : ℚ) ^ (2 * b + 12) := by exact_mod_cast h1
      have hq2 : (2 : ℚ) ^ (2 * b + 12) ≤ (9 / 8 : ℚ) ^ u := by
        calc (2 : ℚ) ^ (2 * b + 12) ≤ ((9 / 8 : ℚ) ^ 6) ^ (2 * b + 12) :=
              pow_le_pow_left₀ (by norm_num) (by norm_num) _
          _ = (9 / 8 : ℚ) ^ u := by rw [← pow_mul]; congr 1; rw [hu_eq]; ring
      have hinv : (9 / 8 : ℚ) ^ u * (8 / 9 : ℚ) ^ u = 1 := by rw [← mul_pow]; norm_num
      have hmul := mul_le_mul_of_nonneg_right (hq1.trans hq2) (by positivity : (0 : ℚ) ≤ (8 / 9 : ℚ) ^ u)
      rw [hinv] at hmul; linarith
    have hstep : 1 - (t : ℚ) * (8 / 9 : ℚ) ^ u ≤
        1 - (t : ℚ) * (1 - optAccProbPubFin (Aamp.toFinGame x)) := by
      have : (t : ℚ) * (1 - optAccProbPubFin (Aamp.toFinGame x)) ≤ (t : ℚ) * (8 / 9 : ℚ) ^ u :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg t)
      linarith
    exact (by linarith : (2 / 3 : ℚ) ≤ 1 - (t : ℚ) * (8 / 9 : ℚ) ^ u).trans (hstep.trans hcomp)
  · have hgame : optAccProbPub (swapLastProtocol Aamp tPoly) x =
        optAccProbPubFin (swapLastFinGame (Aamp.toFinGame x) (tPoly.eval x.length)) := by
      unfold optAccProbPub; rw [swapLastProtocol_toFinGame]; rfl
    rw [hgame]
    have hsnd := swapLastFinGame_sound_ind (Aamp.toFinGame x) (tPoly.eval x.length)
      (j := 0) (r := d) (Nat.zero_add d) (emptyPrefix _ _)
    have hproj : projSwapPrefix (emptyPrefix ((tPoly.eval x.length + 1) * Aamp.coinLen x)
        ((tPoly.eval x.length + 1) * Aamp.repLen x)) = emptyPrefix _ _ := by
      funext l; exact Fin.elim0 l
    rw [hproj] at hsnd
    have hamp_s : optAccProbPubFin (Aamp.toFinGame x) ≤ (8 / 9 : ℚ) ^ (uPoly.eval x.length) := by
      rw [amplifyPubPoly_toFinGame]
      exact parMajPubFinGame_sound (A.toFinGame x) (uPoly.eval x.length) (hsA x hx)
    have ht_div : (2 : ℚ) ^ Aamp.repLen x / (2 : ℚ) ^ (tPoly.eval x.length) = 1 / 16 := by
      have ht_eq : tPoly.eval x.length = Aamp.repLen x + 4 := rfl
      rw [ht_eq, pow_add]
      have h2pos : (2 : ℚ) ^ Aamp.repLen x ≠ 0 := by positivity
      field_simp [h2pos]; norm_num
    rw [ht_div] at hsnd
    change optAccProbPubFin (swapLastFinGame (Aamp.toFinGame x) (tPoly.eval x.length)) ≤
      1 / 16 + 2 * optAccProbPubFin (Aamp.toFinGame x) at hsnd
    have h2 : 2 * optAccProbPubFin (Aamp.toFinGame x) ≤ 1 / 4 := by
      have : (8 / 9 : ℚ) ^ (uPoly.eval x.length) ≤ 1 / 8 := by
        have hu18 : 18 ≤ uPoly.eval x.length := by change 18 ≤ 12 * (A.repLen x + 6); omega
        exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hu18).trans (by norm_num)
      linarith
    linarith

/-- **Babai–Moran Constant-Round Collapse (`publicAM_collapse_to_am1`):**
Every `(d + 1)`-round public-coin Arthur–Merlin protocol collapses to `PublicAM 1` (`= AM`). -/
theorem publicAM_collapse_to_am1 : ∀ (d : Nat) (L : Lang), PublicAM (d + 1) L → PublicAM 1 L
  | 0, _, h => h
  | d + 1, L, h => publicAM_collapse_to_am1 d L (publicAM_collapse_step d L h)

/-- **Flagship Theorem 2 (Goldwasser–Sipser 1986 & Babai–Moran 1988 — `AM[k] ⊆ IP[k]`,
`IP[1] ⊆ AM[2]`, `IP[2] ⊆ AM[4]`, and Constant-Round Equivalence `IP[O(1)] = AM[O(1)] = AM`):**
Unites the exact embedding `PublicAM k ⊆ PrivateIP k`, explicit small-round simulations
`IP[1] ⊆ AM[2]` and `IP[2] ⊆ AM[4]`, and the constant-round collapse `PrivateIP k ↔ PublicAM 1`
for every `k ≥ 1`. -/
theorem gs86_public_subset_private_and_const_round_eq (k : Nat) (L : Lang) :
    (PublicAM k L → PrivateIP k L) ∧
    (PrivateIP 1 L → PublicAM 2 L) ∧
    (PrivateIP 2 L → PublicAM 4 L) ∧
    (PrivateIP (k + 1) L ↔ PublicAM 1 L) := by
  refine ⟨publicAM_subset_privateIP k L, ?_, ?_, ?_⟩
  · intro h1
    exact publicAM_collapse_step 1 L (gs86_private_ip_subset_public_am 1 L h1)
  · exact gs86_private_ip_subset_public_am 2 L
  · constructor
    · intro hpriv
      exact publicAM_collapse_to_am1 (k + 2) L (gs86_private_ip_subset_public_am (k + 1) L hpriv)
    · intro ham1
      have hmono : ∀ n : Nat, PublicAM 1 L → PublicAM (n + 1) L := by
        intro n
        induction n with
        | zero => exact id
        | succ n ih => exact fun h => publicAM_mono (ih h)
      exact publicAM_subset_privateIP (k + 1) L (hmono k ham1)

end PNP.GS86IPSubsetAMSimulationCore
