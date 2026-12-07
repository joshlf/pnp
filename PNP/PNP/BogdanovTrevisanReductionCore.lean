import PNP.ImpagliazzoFiveWorldsCore
import PNP.ImpagliazzoLevinFiveWorlds
import PNP.ConstructiveKarpLipton
import PNP.ClockedAlternationCore
import PNP.BogdanovTrevisanAMDerandCore

/-!
# Bogdanov–Trevisan Non-Adaptive Black-Box Reduction Core

Formalization of non-adaptive black-box worst-case-to-average-case reductions,
parallel error amplification, heavy-hitter query elimination, and the unconditional
1-query Bogdanov–Trevisan `NP/poly ∩ coNP/poly` barrier.

Main contents:
1. **Non-Adaptive & Quasi-Uniform Reductions (`Section 1`):**
   * `NonAdaptiveBBReduction`, `OneQueryBBReduction`, `QuasiUniformBBReduction`,
     `bbReduction_amplify` (exponential majority-vote amplification via
     `blockCount_expMoment_ub`), and `bogdanov_trevisan_heavy_hitter_elimination`.
2. **Unconditional 1-Query Barrier (`Section 2`):**
   * `bogdanov_trevisan_unconditional_1query`: any language `L` admitting an arbitrary
     1-query non-adaptive black-box worst-case-to-average-case reduction to `(L', U)`
     with `L' ∈ InNP` belongs to `InNPPoly L ∧ InCoNPPoly L`.

Literature context:
* Bogdanov & Trevisan (2006), *On worst-case to average-case reductions for NP problems*,
  *SIAM J. Comput.* 36(4):1119–1159 (*FOCS* 2003).
* Goldwasser & Sipser (1986), *Private coins versus public coins in interactive proof systems*,
  *STOC* 1986.
* Feigenbaum & Fortnow (1993), *Random-self-reducibility of complete sets*, *SIAM J. Comput.* 22(5).
* Impagliazzo (1995), *A personal view of average-case complexity*, *SCT* 1995.
* Complementary meta-complexity formalizations in `cslib-frontier`
  (`Computability/Kolmogorov/AverageCase.lean`, `Computability/MCSP/ZeroErrorAverageCase.lean`).
-/

namespace PNP.BogdanovTrevisanReductionCore

open PNP.ImpagliazzoFiveWorldsCore
open PNP.BogdanovTrevisanAMDerandCore
open PNP.HeytingRefutationLattice (pairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord
  fstWord_length_le sndWord_length_le)
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn
  core_id core_fst core_snd core_comp core_fst_of core_snd_of core_pair core_append core_eq
  core_iteBool core_const core_consBit_of core_loopBits_bounded)
open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length wordsOfLen_nodup mem_wordsOfLen_iff)

export PNP.BogdanovTrevisanAMDerandCore
  (InCoNP InNPPoly InCoNPPoly InBM_NP_Poly InBM_CoNP_Poly unsatWord
   inCoNPPoly_iff_inNPPoly_neg inCoNPPoly_neg_iff_inNPPoly satWord_in_coNPPoly_iff_unsat_in_npPoly
   inNP_implies_inNPPoly inCoNP_implies_inCoNPPoly inP_implies_inNPPoly inP_implies_inCoNPPoly
   InCoreAMPoly InCoreCoAMPoly inCoreAMPoly_implies_inNPPoly
   PrivateIP2Gap PrivateIP2 ip2Gap_amplify_to_ip2 chebyshev_block_tail blockCount
   blockCount_expMoment_ub)

/-! ## Section 1: Non-Adaptive Black-Box Reductions, Amplification, and Heavy Hitters -/

/-- Answer vector obtained by evaluating oracle `O` on the `q` queries
`queryAt (pairWord (pairWord x r) (List.replicate i true))` for `i < q`. -/
def oracleVec (queryAt : Word → Word) (O : Word → Bool) (x r : Word) (q : Nat) : Word :=
  (List.range q).map fun i =>
    O (queryAt (pairWord (pairWord x r) (List.replicate i true)))

/-- Length of `oracleVec queryAt O x r q` equals `q`. -/
@[simp] theorem oracleVec_length (queryAt : Word → Word) (O : Word → Bool)
    (x r : Word) (q : Nat) : (oracleVec queryAt O x r q).length = q := by
  simp [oracleVec]

/-- Non-adaptive black-box worst-case-to-average-case reduction from `L` to `(L', D)`.
Given `x` and uniform randomness `r` of length `rLen`, `queryAt` emits `q ≥ 1` queries of
length `d`, and `decFn` computes `L x` with probability at least `2/3` whenever oracle `O`
agrees with `L'` on at least `1 - 1 / errDen` fraction of draws from `D` at parameter `d`. -/
def NonAdaptiveBBReduction (L L' : Word → Bool) (D : PTimeSampler) : Prop :=
  ∃ (queryAt decFn : Word → Word) (cQ kQ cR kR cD kD cErr kErr : Nat),
    0 < cQ ∧ 0 < cErr ∧
    BMPolyTimeFn queryAt ∧ BMPolyTimeFn decFn ∧
    (∀ (x r : Word) (i : Nat),
      let q := cQ * (x.length + 1) ^ kQ
      let rLen := cR * (x.length + 1) ^ kR
      let d := cD * (x.length + 1) ^ kD
      r.length = rLen → i < q →
      (queryAt (pairWord (pairWord x r) (List.replicate i true))).length = d) ∧
    ∀ (x : Word) (O : Word → Bool),
      let q := cQ * (x.length + 1) ^ kQ
      let rLen := cR * (x.length + 1) ^ kR
      let d := cD * (x.length + 1) ^ kD
      let errDen := cErr * (x.length + 1) ^ kErr
      errDen * ((wordsOfLen (D.seedLen d)).filter fun s =>
        decide (O (D.sample d s) ≠ L' (D.sample d s))).length ≤ 2 ^ D.seedLen d →
      2 * 2 ^ rLen ≤ 3 * ((wordsOfLen rLen).filter fun r =>
        decide (decFn (pairWord (pairWord x r) (oracleVec queryAt O x r q)) = [L x])).length

/-- Unconditional 1-query non-adaptive black-box reduction (`q = 1`) from `L` to `(L', D)`. -/
def OneQueryBBReduction (L L' : Word → Bool) (D : PTimeSampler) : Prop :=
  ∃ (queryAt decFn : Word → Word) (cR kR cD kD cErr kErr : Nat),
    0 < cErr ∧
    BMPolyTimeFn queryAt ∧ BMPolyTimeFn decFn ∧
    (∀ (x r : Word),
      let rLen := cR * (x.length + 1) ^ kR
      let d := cD * (x.length + 1) ^ kD
      r.length = rLen →
      (queryAt (pairWord (pairWord x r) [])).length = d) ∧
    ∀ (x : Word) (O : Word → Bool),
      let rLen := cR * (x.length + 1) ^ kR
      let d := cD * (x.length + 1) ^ kD
      let errDen := cErr * (x.length + 1) ^ kErr
      errDen * ((wordsOfLen (D.seedLen d)).filter fun s =>
        decide (O (D.sample d s) ≠ L' (D.sample d s))).length ≤ 2 ^ D.seedLen d →
      2 * 2 ^ rLen ≤ 3 * ((wordsOfLen rLen).filter fun r =>
        decide (decFn (pairWord (pairWord x r)
          [O (queryAt (pairWord (pairWord x r) []))]) = [L x])).length

/-- Every 1-query reduction is a `NonAdaptiveBBReduction` (`cQ = 1, kQ = 0`). -/
theorem oneQuery_implies_nonAdaptive {L L' : Word → Bool} {D : PTimeSampler}
    (h1 : OneQueryBBReduction L L' D) : NonAdaptiveBBReduction L L' D := by
  rcases h1 with ⟨queryAt, decFn, cR, kR, cD, kD, cErr, kErr, hcErr, hq, hd, hlen, hspec⟩
  refine ⟨queryAt, decFn, 1, 0, cR, kR, cD, kD, cErr, kErr, by decide, hcErr, hq, hd,
    fun x r i hr hi => ?_, fun x O hO => ?_⟩
  · have hi0 : i = 0 := by simp only [Nat.pow_zero, Nat.mul_one] at hi; omega
    subst hi0; exact hlen x r hr
  · simpa [oracleVec] using hspec x O hO

/-- Number of verifier coins `r ∈ wordsOfLen rLen` on which query `i` hits `y`. -/
def btQHitCount (queryAt : Word → Word) (x : Word) (rLen i : Nat) (y : Word) : Nat :=
  ((wordsOfLen rLen).filter fun r =>
    decide (queryAt (pairWord (pairWord x r) (List.replicate i true)) = y)).length

/-- Sum of hit counts of `y` across all `q` queries `i = 0 .. q - 1`. -/
def btQTotalHitCount (queryAt : Word → Word) (x : Word) (rLen q : Nat) (y : Word) : Nat :=
  ((List.range q).map fun i => btQHitCount queryAt x rLen i y).sum

/-- Number of seeds `s ∈ wordsOfLen (D.seedLen d)` mapped by `D.sample d` to `y`. -/
def btDHitCount (D : PTimeSampler) (d : Nat) (y : Word) : Nat :=
  ((wordsOfLen (D.seedLen d)).filter fun s => decide (D.sample d s = y)).length

/-- `(B, q)`-quasi-uniform non-adaptive black-box reduction from `L` to `(L', D)`:
every single query marginal `q_i(x, U)` is pointwise bounded by `B` times the target
distribution `D_d` (`Pr_r[q_i(x, r) = y] ≤ B * Pr_D[y]`). -/
def QuasiUniformBBReduction (L L' : Word → Bool) (D : PTimeSampler) : Prop :=
  ∃ (queryAt decFn : Word → Word) (cQ kQ cR kR cD kD cErr kErr cB kB : Nat),
    0 < cQ ∧ 0 < cErr ∧ 0 < cB ∧
    BMPolyTimeFn queryAt ∧ BMPolyTimeFn decFn ∧
    (∀ (x r : Word) (i : Nat),
      let q := cQ * (x.length + 1) ^ kQ
      let rLen := cR * (x.length + 1) ^ kR
      let d := cD * (x.length + 1) ^ kD
      r.length = rLen → i < q →
      (queryAt (pairWord (pairWord x r) (List.replicate i true))).length = d) ∧
    (∀ (x : Word) (i : Nat) (y : Word),
      let q := cQ * (x.length + 1) ^ kQ
      let rLen := cR * (x.length + 1) ^ kR
      let d := cD * (x.length + 1) ^ kD
      let B := cB * (x.length + 1) ^ kB
      i < q →
      2 ^ D.seedLen d * btQHitCount queryAt x rLen i y ≤
        B * 2 ^ rLen * btDHitCount D d y) ∧
    ∀ (x : Word) (O : Word → Bool),
      let q := cQ * (x.length + 1) ^ kQ
      let rLen := cR * (x.length + 1) ^ kR
      let d := cD * (x.length + 1) ^ kD
      let errDen := cErr * (x.length + 1) ^ kErr
      errDen * ((wordsOfLen (D.seedLen d)).filter fun s =>
        decide (O (D.sample d s) ≠ L' (D.sample d s))).length ≤ 2 ^ D.seedLen d →
      2 * 2 ^ rLen ≤ 3 * ((wordsOfLen rLen).filter fun r =>
        decide (decFn (pairWord (pairWord x r) (oracleVec queryAt O x r q)) = [L x])).length

/-- Every `QuasiUniformBBReduction` forgets its smoothness certificate to yield
`NonAdaptiveBBReduction`. -/
theorem quasiUniform_implies_nonAdaptive {L L' : Word → Bool} {D : PTimeSampler}
    (hQ : QuasiUniformBBReduction L L' D) : NonAdaptiveBBReduction L L' D := by
  rcases hQ with ⟨queryAt, decFn, cQ, kQ, cR, kR, cD, kD, cErr, kErr, _, _,
    hcQ, hcErr, _, hq, hd, hlen, _, hspec⟩
  exact ⟨queryAt, decFn, cQ, kQ, cR, kR, cD, kD, cErr, kErr, hcQ, hcErr, hq, hd, hlen, hspec⟩

private theorem bt_sum_wordsOfLen_filter_eq (m d : Nat) (f : Word → Word)
    (hf : ∀ r ∈ wordsOfLen m, (f r).length = d) :
    ((wordsOfLen d).map fun y => ((wordsOfLen m).filter fun r => decide (f r = y)).length).sum =
      2 ^ m := by
  have hpart : ∀ (rs : List Word), (∀ r ∈ rs, f r ∈ wordsOfLen d) →
      ((wordsOfLen d).map fun y => (rs.filter fun r => decide (f r = y)).length).sum = rs.length := by
    intro rs hrs
    induction rs with
    | nil => simp
    | cons r rs ih =>
        have hr_mem : f r ∈ wordsOfLen d := hrs r List.mem_cons_self
        have ih' := ih fun z hz => hrs z (List.mem_cons_of_mem r hz)
        have hstep : ∀ ys : List Word, ys.Nodup → f r ∈ ys →
            (ys.map fun y => ((r :: rs).filter fun w => decide (f w = y)).length).sum =
              (ys.map fun y => (rs.filter fun w => decide (f w = y)).length).sum + 1 := by
          intro ys hnd hy
          induction ys with
          | nil => cases hy
          | cons y ys' ihy =>
              have hnd' := List.nodup_cons.mp hnd
              simp only [List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp hy with rfl | hy'
              · have hzero : (ys'.map fun z => ((r :: rs).filter fun w => decide (f w = z)).length).sum =
                    (ys'.map fun z => (rs.filter fun w => decide (f w = z)).length).sum := by
                  refine congrArg List.sum (List.map_congr_left fun z hz => ?_)
                  have hne : f r ≠ z := fun heq => hnd'.1 (heq ▸ hz)
                  simp only [List.filter_cons, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
                have hhd : ((r :: rs).filter fun w => decide (f w = f r)).length =
                    (rs.filter fun w => decide (f w = f r)).length + 1 := by
                  simp only [List.filter_cons, decide_true, ↓reduceIte, List.length_cons]
                rw [hhd, hzero]
                omega
              · have hne : f r ≠ y := fun heq => hnd'.1 (heq ▸ hy')
                have ihy' := ihy hnd'.2 hy'
                have hhd : ((r :: rs).filter fun w => decide (f w = y)).length =
                    (rs.filter fun w => decide (f w = y)).length := by
                  simp only [List.filter_cons, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
                rw [hhd, ihy']
                omega
        rw [hstep (wordsOfLen d) (wordsOfLen_nodup d) hr_mem, ih', List.length_cons]
  rw [hpart (wordsOfLen m) (fun r hr => (mem_wordsOfLen_iff d _).mpr (hf r hr)), wordsOfLen_length]

private theorem bt_sum_qTotalHitCount (queryAt : Word → Word) (x : Word) (rLen q d : Nat)
    (hlen : ∀ r ∈ wordsOfLen rLen, ∀ i < q,
      (queryAt (pairWord (pairWord x r) (List.replicate i true))).length = d) :
    ((wordsOfLen d).map fun y => btQTotalHitCount queryAt x rLen q y).sum = q * 2 ^ rLen := by
  have hswap : ∀ ys : List Word,
      (ys.map fun y => ((List.range q).map fun i => btQHitCount queryAt x rLen i y).sum).sum =
      ((List.range q).map fun i => (ys.map fun y => btQHitCount queryAt x rLen i y).sum).sum := by
    intro ys
    induction q with
    | zero => simp
    | succ q' ih =>
        have hstep : ∀ z : Word,
            ((List.range (q' + 1)).map fun i => btQHitCount queryAt x rLen i z).sum =
            ((List.range q').map fun i => btQHitCount queryAt x rLen i z).sum +
              btQHitCount queryAt x rLen q' z := by
          intro z; rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton]
        have hm1 : (ys.map fun y => ((List.range (q' + 1)).map fun i =>
            btQHitCount queryAt x rLen i y).sum).sum =
            (ys.map fun y => ((List.range q').map fun i =>
              btQHitCount queryAt x rLen i y).sum).sum +
            (ys.map fun y => btQHitCount queryAt x rLen q' y).sum := by
          clear ih
          induction ys with
          | nil => simp
          | cons y ys' ihy =>
              simp only [List.map_cons, List.sum_cons, hstep y, ihy]; omega
        rw [hm1, ih (fun r hr i hi => hlen r hr i (Nat.lt_succ_of_lt hi)), List.range_succ,
          List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have hlen' : ∀ i ∈ List.range q, ∀ r ∈ wordsOfLen rLen,
      (queryAt (pairWord (pairWord x r) (List.replicate i true))).length = d := fun i hi r hr =>
    hlen r hr i (List.mem_range.mp hi)
  calc ((wordsOfLen d).map fun y => btQTotalHitCount queryAt x rLen q y).sum
      = ((List.range q).map fun i => (wordsOfLen d).map
          (fun y => btQHitCount queryAt x rLen i y) |>.sum).sum := hswap (wordsOfLen d)
    _ = ((List.range q).map fun _ => 2 ^ rLen).sum := by
        refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
        exact bt_sum_wordsOfLen_filter_eq rLen d
          (fun r => queryAt (pairWord (pairWord x r) (List.replicate i true))) (hlen' i hi)
    _ = q * 2 ^ rLen := by
        clear hswap hlen hlen'
        induction q with
        | zero => simp
        | succ q' ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton, ih, Nat.succ_mul]

/-! ### Subsection 1A: Unary Div-Mod Helpers and Parallel Reduction Amplification -/

private def btUnaryDivModStep (qU _idxW st : Word) : Word :=
  let blk := fstWord st
  let rem := sndWord st
  if unaryLe qU (true :: rem) then pairWord (true :: blk) []
  else pairWord blk (true :: rem)

private theorem core_btUnaryDivModStep {qFn : Word → Word} (hq : CorePolyTimeFn qFn) :
    CorePolyTimeFn fun p =>
      btUnaryDivModStep (qFn (fstWord p)) (fstWord (sndWord p)) (sndWord (sndWord p)) := by
  have hq' := core_comp hq core_fst
  have hst := core_snd_of core_snd
  have hblk := core_fst_of hst
  have hrem := core_snd_of hst
  have hcond := core_unaryLe hq' (core_consBit_of hrem true)
  exact (core_iteBool hcond (core_pair (core_consBit_of hblk true) (core_const []))
    (core_pair hblk (core_consBit_of hrem true))).of_eq fun _ => rfl

private def btUnaryDivMod (qU idxU : Word) : Word :=
  (List.range idxU.length).foldl
    (fun st k => btUnaryDivModStep qU (List.replicate k true) st) (pairWord [] [])

private theorem btUnaryDivMod_inv (q : Nat) (hq : 0 < q) :
    ∀ k : Nat,
      let st := (List.range k).foldl
        (fun st i => btUnaryDivModStep (List.replicate q true) (List.replicate i true) st)
        (pairWord [] [])
      (fstWord st).length = k / q ∧
      (sndWord st).length = k % q ∧
      (∀ b ∈ fstWord st, b = true) ∧
      (∀ b ∈ sndWord st, b = true) := by
  intro k
  induction k with
  | zero => simp [fstWord_pairWord, sndWord_pairWord]
  | succ k ih =>
      rcases ih with ⟨hblk, hrem, hbt, hrt⟩
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize hprev : (List.range k).foldl
        (fun st i => btUnaryDivModStep (List.replicate q true) (List.replicate i true) st)
        (pairWord [] []) = prev at hblk hrem hbt hrt ⊢
      dsimp only [btUnaryDivModStep]
      rw [unaryLe_eq, List.length_replicate, List.length_cons, hrem]
      have hmod_lt : k % q < q := Nat.mod_lt k hq
      have hdiv_eq : k / q * q + k % q = k := Nat.div_add_mod' k q
      by_cases hc' : q ≤ k % q + 1
      · have hk1 : k + 1 = (k / q + 1) * q := by
          calc k + 1 = k / q * q + k % q + 1 := by omega
            _ = k / q * q + q := by omega
            _ = (k / q + 1) * q := by ring
        simp only [hc', decide_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
          List.length_cons, hblk]
        refine ⟨?_, ?_, fun b hb => ?_, fun _ hb => by cases hb⟩
        · rw [hk1, Nat.mul_div_cancel _ hq]
        · rw [hk1, Nat.mul_mod_left]; rfl
        · rcases List.mem_cons.mp hb with rfl | hb'; rfl; exact hbt b hb'
      · simp only [hc', decide_false, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord,
          sndWord_pairWord, List.length_cons, hblk]
        have hlt : k % q + 1 < q := by omega
        have hk1_div : (k + 1) / q = k / q := by
          have hk' : k + 1 = q * (k / q) + (k % q + 1) := by
            calc k + 1 = k / q * q + k % q + 1 := by omega
              _ = q * (k / q) + (k % q + 1) := by ring
          rw [hk', Nat.mul_add_div hq, Nat.div_eq_of_lt hlt, Nat.add_zero]
        have hk1_mod : (k + 1) % q = k % q + 1 := by
          have hk' : k + 1 = q * (k / q) + (k % q + 1) := by
            calc k + 1 = k / q * q + k % q + 1 := by omega
              _ = q * (k / q) + (k % q + 1) := by ring
          rw [hk', Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        refine ⟨hk1_div.symm, by rw [hrem]; exact hk1_mod.symm, hbt, fun b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb'; rfl; exact hrt b hb'

private theorem btUnaryDivMod_allTrue (qU idxU : Word) :
    (∀ b ∈ fstWord (btUnaryDivMod qU idxU), b = true) ∧
    (∀ b ∈ sndWord (btUnaryDivMod qU idxU), b = true) := by
  have hgen : ∀ n : Nat,
      (∀ b ∈ fstWord ((List.range n).foldl
        (fun st k => btUnaryDivModStep qU (List.replicate k true) st) (pairWord [] [])), b = true) ∧
      (∀ b ∈ sndWord ((List.range n).foldl
        (fun st k => btUnaryDivModStep qU (List.replicate k true) st) (pairWord [] [])), b = true) := by
    intro n; induction n with
    | zero => simp [fstWord_pairWord, sndWord_pairWord]
    | succ n ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only [btUnaryDivModStep]
        split_ifs
        · simp only [fstWord_pairWord, sndWord_pairWord]
          exact ⟨fun b hb => by rcases List.mem_cons.mp hb with rfl | hb'; rfl; exact ih.1 b hb',
            fun _ hb => by cases hb⟩
        · simp only [fstWord_pairWord, sndWord_pairWord]
          exact ⟨ih.1, fun b hb => by rcases List.mem_cons.mp hb with rfl | hb'; rfl; exact ih.2 b hb'⟩
  exact hgen idxU.length

private theorem core_btUnaryDivMod {qFn idxFn : Word → Word}
    (hq : CorePolyTimeFn qFn) (hidx : CorePolyTimeFn idxFn) :
    CorePolyTimeFn (fun u => btUnaryDivMod (qFn u) (idxFn u)) := by
  rcases hidx with ⟨widx⟩
  let Inv (u : Word) (k : Nat) (st : Word) : Prop :=
    ∃ blk rem, st = pairWord blk rem ∧ blk.length + rem.length ≤ k ∧ k ≤ (idxFn u).length
  have hfold := core_boundedIndexFold (budgetFn := idxFn) (initFn := fun _ => pairWord [] [])
    (stepFn := fun u _ st => btUnaryDivModStep (qFn u) [] st)
    ⟨widx⟩ (core_const (pairWord [] []))
    (by
      have hst := core_snd_of core_snd
      have hq' := core_comp hq core_fst
      have hblk := core_fst_of hst
      have hrem := core_snd_of hst
      exact (core_iteBool (core_unaryLe hq' (core_consBit_of hrem true))
        (core_pair (core_consBit_of hblk true) (core_const []))
        (core_pair hblk (core_consBit_of hrem true))).of_eq fun _ => rfl)
    Inv (4 * widx.coeff + 9) widx.deg
    (fun _ => ⟨[], [], rfl, by simp, Nat.zero_le _⟩)
    (fun u k st hk ⟨blk, rem, hst, hsum, _⟩ => by
      subst hst
      dsimp only [btUnaryDivModStep]
      rw [fstWord_pairWord, sndWord_pairWord]
      split_ifs
      · exact ⟨true :: blk, [], rfl, by simp; omega, hk⟩
      · exact ⟨blk, true :: rem, rfl, by simp; omega, hk⟩)
    (fun u k st ⟨blk, rem, hst, hsum, _⟩ => by
      subst hst
      have hw : (idxFn u).length ≤ widx.coeff * (u.length + 1) ^ widx.deg :=
        widx.toPolyWitness.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ widx.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      rw [pairWord_length]
      have hk : k ≤ widx.coeff * (u.length + 1) ^ widx.deg := (by assumption : k ≤ (idxFn u).length).trans hw
      calc 2 * blk.length + rem.length + 1 ≤ 2 * k + 1 := by omega
        _ ≤ 2 * (widx.coeff * (u.length + 1) ^ widx.deg) + 1 := by omega
        _ ≤ (4 * widx.coeff + 9) * (u.length + 1) ^ widx.deg := by nlinarith)
  exact hfold.of_eq fun _ => rfl

private theorem btUnaryDivMod_eq {q idx : Nat} (hq : 0 < q) :
    fstWord (btUnaryDivMod (List.replicate q true) (List.replicate idx true)) =
      List.replicate (idx / q) true ∧
    sndWord (btUnaryDivMod (List.replicate q true) (List.replicate idx true)) =
      List.replicate (idx % q) true := by
  have hinv := btUnaryDivMod_inv q hq idx
  have hall := btUnaryDivMod_allTrue (List.replicate q true) (List.replicate idx true)
  simp only [btUnaryDivMod, List.length_replicate] at hall ⊢
  constructor
  · rw [bt_eq_replicate_of_allTrue hall.1, hinv.1]
  · rw [bt_eq_replicate_of_allTrue hall.2, hinv.2.1]

private def bbAmpQuery (queryAt : Word → Word) (cQ kQ cR kR : Nat) (u : Word) : Word :=
  let x := fstWord (fstWord u)
  let rs := sndWord (fstWord u)
  let idxU := sndWord u
  let qU := List.replicate (cQ * (x.length + 1) ^ kQ) true
  let rU := List.replicate (cR * (x.length + 1) ^ kR) true
  let dm := btUnaryDivMod qU idxU
  let rk := takeUnary rU (dropUnary (btUnaryMul (fstWord dm) rU) rs)
  queryAt (pairWord (pairWord x rk) (sndWord dm))

private theorem bmp_bbAmpQuery (queryAt : Word → Word) (hq : BMPolyTimeFn queryAt)
    (cQ kQ cR kR : Nat) :
    BMPolyTimeFn (bbAmpQuery queryAt cQ kQ cR kR) := by
  have hx := core_fst_of core_fst
  have hrs := core_snd_of core_fst
  have hidx := core_snd
  have hqU := core_polyUnary cQ kQ hx
  have hrU := core_polyUnary cR kR hx
  have hdm := core_btUnaryDivMod hqU hidx
  have hrk := core_takeUnary hrU (core_dropUnary (core_btUnaryMul (core_fst_of hdm) hrU) hrs)
  have hqCore := (corePolyTimeFn_iff_bmPolyTimeFn queryAt).mpr hq
  exact (corePolyTimeFn_iff_bmPolyTimeFn _).mp
    ((core_comp hqCore (core_pair (core_pair hx hrk) (core_snd_of hdm))).of_eq fun _ => rfl)

private def bbAmpFoldStep (decFn : Word → Word) (cQ kQ cR kR : Nat) (u _kW st : Word) : Word :=
  let x := fstWord (fstWord u)
  let qU := List.replicate (cQ * (x.length + 1) ^ kQ) true
  let rU := List.replicate (cR * (x.length + 1) ^ kR) true
  let hits := fstWord st
  let remR := fstWord (sndWord st)
  let remA := sndWord (sndWord st)
  let rk := takeUnary rU remR
  let ak := takeUnary qU remA
  let hit := decide (decFn (pairWord (pairWord x rk) ak) = [true])
  pairWord (if hit then true :: hits else hits)
    (pairWord (dropUnary rU remR) (dropUnary qU remA))

private theorem core_bbAmpFoldStep (decFn : Word → Word) (hdec : BMPolyTimeFn decFn)
    (cQ kQ cR kR : Nat) :
    CorePolyTimeFn fun p =>
      bbAmpFoldStep decFn cQ kQ cR kR (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p)) := by
  have hu := core_fst
  have hx := core_fst_of (core_fst_of hu)
  have hst := core_snd_of core_snd
  have hqU := core_polyUnary cQ kQ hx
  have hrU := core_polyUnary cR kR hx
  have hhits := core_fst_of hst
  have hremR := core_fst_of (core_snd_of hst)
  have hremA := core_snd_of (core_snd_of hst)
  have hrk := core_takeUnary hrU hremR
  have hak := core_takeUnary hqU hremA
  have hdecCore := (corePolyTimeFn_iff_bmPolyTimeFn decFn).mpr hdec
  have hhit := core_eqBit (core_comp hdecCore (core_pair (core_pair hx hrk) hak))
    (core_const [true])
  exact (core_pair (core_iteBool hhit (core_consBit_of hhits true) hhits)
    (core_pair (core_dropUnary hrU hremR) (core_dropUnary hqU hremA))).of_eq fun _ => rfl

private def bbAmpDec (decFn : Word → Word) (cQ kQ cR kR cS kS : Nat) (u : Word) : Word :=
  let x := fstWord (fstWord u)
  let rs := sndWord (fstWord u)
  let ans := sndWord u
  let sU := List.replicate (cS * (x.length + 1) ^ kS) true
  let tU := List.replicate (2 * cS * (x.length + 1) ^ kS) true
  let fin := (List.range tU.length).foldl
    (fun st k => bbAmpFoldStep decFn cQ kQ cR kR u (List.replicate k true) st)
    (pairWord [] (pairWord rs ans))
  [unaryLe sU (fstWord fin)]

private theorem bmp_bbAmpDec (decFn : Word → Word) (hdec : BMPolyTimeFn decFn)
    (cQ kQ cR kR cS kS : Nat) :
    BMPolyTimeFn (bbAmpDec decFn cQ kQ cR kR cS kS) := by
  have hx := core_fst_of core_fst
  have hrs := core_snd_of core_fst
  have hans := core_snd
  have hsU := core_polyUnary cS kS hx
  have htU := core_polyUnary (2 * cS) kS hx
  have hinit := core_pair (core_const []) (core_pair hrs hans)
  let Inv (u : Word) (k : Nat) (st : Word) : Prop :=
    ∃ hits remR remA, st = pairWord hits (pairWord remR remA) ∧
      hits.length ≤ k ∧ remR.length ≤ u.length ∧ remA.length ≤ u.length ∧
      k ≤ (List.replicate (2 * cS * ((fstWord (fstWord u)).length + 1) ^ kS) true).length
  have hfold := core_boundedIndexFold
    (budgetFn := fun u => List.replicate (2 * cS * ((fstWord (fstWord u)).length + 1) ^ kS) true)
    (initFn := fun u => pairWord [] (pairWord (sndWord (fstWord u)) (sndWord u)))
    (stepFn := fun u kW st => bbAmpFoldStep decFn cQ kQ cR kR u kW st)
    htU hinit (core_bbAmpFoldStep decFn hdec cQ kQ cR kR)
    Inv (4 * (2 * cS) + 5) (max kS 1)
    (fun u => ⟨[], sndWord (fstWord u), sndWord u, rfl, Nat.zero_le _,
      (sndWord_length_le _).trans (fstWord_length_le _), sndWord_length_le _, Nat.zero_le _⟩)
    (fun u k st hk ⟨hits, remR, remA, hst, h1, h2, h3, _⟩ => by
      subst hst
      dsimp only [bbAmpFoldStep]
      rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        dropUnary_eq, dropUnary_eq]
      split_ifs
      · exact ⟨true :: hits, _, _, rfl, by simp; omega, by simp; omega, by simp; omega, hk⟩
      · exact ⟨hits, _, _, rfl, by omega, by simp; omega, by simp; omega, hk⟩)
    (fun u k st ⟨hits, remR, remA, hst, h1, h2, h3, hk⟩ => by
      subst hst
      rw [pairWord_length, pairWord_length]
      have hxlen : (fstWord (fstWord u)).length ≤ u.length :=
        (fstWord_length_le _).trans (fstWord_length_le _)
      have hkp : k ≤ 2 * cS * (u.length + 1) ^ kS := by
        rw [List.length_replicate] at hk
        calc k ≤ 2 * cS * ((fstWord (fstWord u)).length + 1) ^ kS := hk
          _ ≤ 2 * cS * (u.length + 1) ^ kS :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hxlen) _)
      have hp1 : (u.length + 1) ^ kS ≤ (u.length + 1) ^ max kS 1 :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
      have hp2 : u.length + 1 ≤ (u.length + 1) ^ max kS 1 := by
        simpa using Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right kS 1)
      have hpow1 : 1 ≤ (u.length + 1) ^ max kS 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hk_m : k ≤ 2 * cS * (u.length + 1) ^ max kS 1 :=
        hkp.trans (Nat.mul_le_mul_left _ hp1)
      calc 2 * hits.length + (2 * remR.length + remA.length + 1) + 1
          ≤ 2 * k + 3 * u.length + 2 := by omega
        _ ≤ 2 * (2 * cS * (u.length + 1) ^ max kS 1) + 3 * (u.length + 1) ^ max kS 1 + 2 := by
            omega
        _ ≤ (4 * (2 * cS) + 5) * (u.length + 1) ^ max kS 1 := by nlinarith)
  exact (corePolyTimeFn_iff_bmPolyTimeFn _).mp
    ((core_unaryLe hsU (core_fst_of hfold)).of_eq fun _ => rfl)

private theorem bbAmpQuery_eq (queryAt : Word → Word) (cQ kQ cR kR q rL : Nat)
    (hq : 0 < q) (x rs : Word) (idx : Nat)
    (hq_eq : cQ * (x.length + 1) ^ kQ = q) (hr_eq : cR * (x.length + 1) ^ kR = rL) :
    bbAmpQuery queryAt cQ kQ cR kR (pairWord (pairWord x rs) (List.replicate idx true)) =
      queryAt (pairWord (pairWord x ((rs.drop ((idx / q) * rL)).take rL))
        (List.replicate (idx % q) true)) := by
  dsimp only [bbAmpQuery]
  rw [fstWord_pairWord, fstWord_pairWord, sndWord_pairWord, sndWord_pairWord, hq_eq, hr_eq]
  have hdm := btUnaryDivMod_eq (idx := idx) hq
  rw [hdm.1, hdm.2, takeUnary_eq, dropUnary_eq, btUnaryMul_len, List.length_replicate,
    List.length_replicate]

private theorem bbAmpFold_spec (decFn : Word → Word) (cQ kQ cR kR q rL : Nat)
    (x rs ans : Word) (hq_eq : cQ * (x.length + 1) ^ kQ = q)
    (hr_eq : cR * (x.length + 1) ^ kR = rL) :
    ∀ (t : Nat) (initHits : Word),
      let u := pairWord (pairWord x rs) ans
      let fin := (List.range t).foldl
        (fun st k => bbAmpFoldStep decFn cQ kQ cR kR u (List.replicate k true) st)
        (pairWord initHits (pairWord rs ans))
      (fstWord fin).length = initHits.length +
        ((List.range t).filter fun k =>
          decide (decFn (pairWord (pairWord x ((rs.drop (k * rL)).take rL))
            ((ans.drop (k * q)).take q)) = [true])).length := by
  intro t
  induction t generalizing rs ans with
  | zero => intro initHits; simp [fstWord_pairWord]
  | succ t ih =>
      intro initHits
      dsimp only
      have h0 : (List.range (t + 1)).foldl
          (fun st k => bbAmpFoldStep decFn cQ kQ cR kR (pairWord (pairWord x rs) ans)
            (List.replicate k true) st)
          (pairWord initHits (pairWord rs ans)) =
          (List.range t).foldl
            (fun st k => bbAmpFoldStep decFn cQ kQ cR kR (pairWord (pairWord x rs) ans)
              (List.replicate k true) st)
            (bbAmpFoldStep decFn cQ kQ cR kR (pairWord (pairWord x rs) ans) []
              (pairWord initHits (pairWord rs ans))) := by
        have hr_rng : List.range (t + 1) = 0 :: (List.range t).map (· + 1) :=
          List.range_succ_eq_map
        rw [hr_rng, List.foldl_cons, List.foldl_map]
        rfl
      have hstep : bbAmpFoldStep decFn cQ kQ cR kR (pairWord (pairWord x rs) ans) []
          (pairWord initHits (pairWord rs ans)) =
          pairWord (if decide (decFn (pairWord (pairWord x (rs.take rL)) (ans.take q)) = [true])
            then true :: initHits else initHits)
            (pairWord (rs.drop rL) (ans.drop q)) := by
        simp only [bbAmpFoldStep, fstWord_pairWord, sndWord_pairWord,
          hq_eq, hr_eq, takeUnary_eq, dropUnary_eq, List.length_replicate]
      rw [h0, hstep]
      let hit0 := decide (decFn (pairWord (pairWord x (rs.take rL)) (ans.take q)) = [true])
      have ih' := ih (rs.drop rL) (ans.drop q) (if hit0 then true :: initHits else initHits)
      have hfold_congr :
          (List.range t).foldl
            (fun st k => bbAmpFoldStep decFn cQ kQ cR kR (pairWord (pairWord x rs) ans)
              (List.replicate k true) st)
            (pairWord (if hit0 = true then true :: initHits else initHits)
              (pairWord (rs.drop rL) (ans.drop q))) =
          (List.range t).foldl
            (fun st k => bbAmpFoldStep decFn cQ kQ cR kR
              (pairWord (pairWord x (rs.drop rL)) (ans.drop q)) (List.replicate k true) st)
            (pairWord (if hit0 = true then true :: initHits else initHits)
              (pairWord (rs.drop rL) (ans.drop q))) := by
        refine congrArg (fun fn => (List.range t).foldl fn _) ?_
        funext st k
        simp only [bbAmpFoldStep, fstWord_pairWord]
      rw [hfold_congr, ih']
      have hfilt_split :
          ((List.range (t + 1)).filter fun k =>
            decide (decFn (pairWord (pairWord x ((rs.drop (k * rL)).take rL))
              ((ans.drop (k * q)).take q)) = [true])).length =
          (if hit0 = true then 1 else 0) +
            ((List.range t).filter fun k =>
              decide (decFn (pairWord (pairWord x (((rs.drop rL).drop (k * rL)).take rL))
                (((ans.drop q).drop (k * q)).take q)) = [true])).length := by
        rw [List.range_succ_eq_map, List.filter_cons]
        have h0' : decide (decFn (pairWord (pairWord x ((rs.drop (0 * rL)).take rL))
            ((ans.drop (0 * q)).take q)) = [true]) = hit0 := by
          simp [hit0]
        rw [h0', List.filter_map]
        have htail : ((List.range t).filter
            ((fun k => decide (decFn (pairWord (pairWord x ((rs.drop (k * rL)).take rL))
              ((ans.drop (k * q)).take q)) = [true])) ∘ (· + 1))).length =
            ((List.range t).filter fun k =>
              decide (decFn (pairWord (pairWord x (((rs.drop rL).drop (k * rL)).take rL))
                (((ans.drop q).drop (k * q)).take q)) = [true])).length := by
          refine congrArg List.length (List.filter_congr fun k _ => ?_)
          simp only [Function.comp_def, List.drop_drop, Nat.add_mul, Nat.one_mul, Nat.add_comm]
        cases hit0 <;> simp [List.length_cons, List.length_map, htail, Nat.add_comm]
      rw [hfilt_split]
      cases hit0 <;> simp [List.length_cons]; omega

private theorem blockCount_eq_range_filter (P : Word → Bool) (m : Nat) :
    ∀ (t : Nat) (rs : Word),
      blockCount P m t rs = ((List.range t).filter fun k => P ((rs.drop (k * m)).take m)).length := by
  intro t
  induction t with
  | zero => intro rs; simp [blockCount]
  | succ t ih =>
      intro rs
      rw [blockCount, List.range_succ_eq_map, List.filter_cons]
      simp only [Nat.zero_mul, List.drop_zero, List.filter_map]
      have htail : ((List.range t).filter
          ((fun k => P ((rs.drop (k * m)).take m)) ∘ (· + 1))).length =
          ((List.range t).filter fun k => P (((rs.drop m).drop (k * m)).take m)).length := by
        refine congrArg List.length (List.filter_congr fun k _ => ?_)
        simp only [Function.comp_def, List.drop_drop, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      cases h0 : P (rs.take m) <;>
        simp only [↓reduceIte, Bool.false_eq_true, List.length_cons, List.length_map, htail, ih] <;>
        omega

/-- Exponential parallel majority-vote amplification of any `NonAdaptiveBBReduction`,
reducing error probability from `1/3` to `(16/18)^s` for any positive polynomial repetition count `s`. -/
theorem bbReduction_amplify {L L' : Word → Bool} {D : PTimeSampler}
    (hNA : NonAdaptiveBBReduction L L' D) (cS kS : Nat) (hcS : 0 < cS) :
    ∃ (queryAt' decFn' : Word → Word) (cQ' kQ' cR' kR' cD kD cErr kErr : Nat),
      0 < cQ' ∧ 0 < cErr ∧
      BMPolyTimeFn queryAt' ∧ BMPolyTimeFn decFn' ∧
      (∀ (x r : Word) (i : Nat),
        let q' := cQ' * (x.length + 1) ^ kQ'
        let rLen' := cR' * (x.length + 1) ^ kR'
        let d := cD * (x.length + 1) ^ kD
        r.length = rLen' → i < q' →
        (queryAt' (pairWord (pairWord x r) (List.replicate i true))).length = d) ∧
      ∀ (x : Word) (O : Word → Bool),
        let q' := cQ' * (x.length + 1) ^ kQ'
        let rLen' := cR' * (x.length + 1) ^ kR'
        let d := cD * (x.length + 1) ^ kD
        let errDen := cErr * (x.length + 1) ^ kErr
        let s := cS * (x.length + 1) ^ kS
        errDen * ((wordsOfLen (D.seedLen d)).filter fun s =>
          decide (O (D.sample d s) ≠ L' (D.sample d s))).length ≤ 2 ^ D.seedLen d →
        18 ^ s * ((wordsOfLen rLen').filter fun rs =>
          decide (decFn' (pairWord (pairWord x rs)
            (oracleVec queryAt' O x rs q')) ≠ [L x])).length ≤
          16 ^ s * 2 ^ rLen' := by
  rcases hNA with ⟨queryAt, decFn, cQ, kQ, cR, kR, cD, kD, cErr, kErr,
    hcQ, hcErr, hq, hdec, hlen, hspec⟩
  let queryAt' := bbAmpQuery queryAt cQ kQ cR kR
  let decFn' := bbAmpDec decFn cQ kQ cR kR cS kS
  refine ⟨queryAt', decFn', 2 * cS * cQ, kS + kQ, 2 * cS * cR, kS + kR,
    cD, kD, cErr, kErr, by positivity, hcErr,
    bmp_bbAmpQuery queryAt hq cQ kQ cR kR, bmp_bbAmpDec decFn hdec cQ kQ cR kR cS kS,
    fun x rs idx hrs hidx => ?_, fun x O hO => ?_⟩
  · let q := cQ * (x.length + 1) ^ kQ
    let rL := cR * (x.length + 1) ^ kR
    let s := cS * (x.length + 1) ^ kS
    have hq_pos : 0 < q := Nat.mul_pos hcQ (Nat.one_le_pow _ _ (Nat.succ_pos _))
    have hq'_eq : 2 * cS * cQ * (x.length + 1) ^ (kS + kQ) = 2 * s * q := by
      dsimp only [q, s]; rw [Nat.pow_add]; ring
    have hr'_eq : 2 * cS * cR * (x.length + 1) ^ (kS + kR) = 2 * s * rL := by
      dsimp only [rL, s]; rw [Nat.pow_add]; ring
    rw [hq'_eq] at hidx
    rw [hr'_eq] at hrs
    have hdiv_lt : idx / q < 2 * s :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm q (2 * s)]; exact hidx)
    have hmod_lt : idx % q < q := Nat.mod_lt idx hq_pos
    have hlen_rk : ((rs.drop ((idx / q) * rL)).take rL).length = rL := by
      rw [List.length_take, List.length_drop, hrs]
      have hbd : (idx / q) * rL + rL ≤ 2 * s * rL := by
        calc (idx / q) * rL + rL = (idx / q + 1) * rL := by ring
          _ ≤ 2 * s * rL := Nat.mul_le_mul_right _ hdiv_lt
      omega
    have hq'_def : queryAt' = bbAmpQuery queryAt cQ kQ cR kR := rfl
    rw [hq'_def, bbAmpQuery_eq queryAt cQ kQ cR kR q rL hq_pos x rs idx rfl rfl]
    exact hlen x ((rs.drop ((idx / q) * rL)).take rL) (idx % q) hlen_rk hmod_lt
  · let q := cQ * (x.length + 1) ^ kQ
    let rL := cR * (x.length + 1) ^ kR
    let s := cS * (x.length + 1) ^ kS
    let q' := 2 * cS * cQ * (x.length + 1) ^ (kS + kQ)
    let rLen' := 2 * cS * cR * (x.length + 1) ^ (kS + kR)
    have hq_pos : 0 < q := Nat.mul_pos hcQ (Nat.one_le_pow _ _ (Nat.succ_pos _))
    have hq'_eq : q' = 2 * s * q := by dsimp only [q', q, s]; rw [Nat.pow_add]; ring
    have hr'_eq : rLen' = 2 * s * rL := by dsimp only [rLen', rL, s]; rw [Nat.pow_add]; ring
    let P_true : Word → Bool := fun r =>
      decide (decFn (pairWord (pairWord x r) (oracleVec queryAt O x r q)) = [true])
    have hbc_eq : ∀ rs : Word,
        (fstWord ((List.range (2 * s)).foldl
          (fun st k => bbAmpFoldStep decFn cQ kQ cR kR
            (pairWord (pairWord x rs) (oracleVec queryAt' O x rs q'))
            (List.replicate k true) st)
          (pairWord [] (pairWord rs (oracleVec queryAt' O x rs q'))))).length =
        blockCount P_true rL (2 * s) rs := by
      intro rs
      have hspecF := bbAmpFold_spec decFn cQ kQ cR kR q rL x rs
        (oracleVec queryAt' O x rs q') rfl rfl (2 * s) []
      rw [hspecF, List.length_nil, Nat.zero_add, blockCount_eq_range_filter P_true rL (2 * s) rs]
      refine congrArg List.length (List.filter_congr fun k hk => ?_)
      have hk_lt : k < 2 * s := List.mem_range.mp hk
      have hslice : ((oracleVec queryAt' O x rs q').drop (k * q)).take q =
          oracleVec queryAt O x ((rs.drop (k * rL)).take rL) q := by
        refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
        · rw [List.length_take, List.length_drop, oracleVec_length, oracleVec_length, hq'_eq]
          have hbd : k * q + q ≤ 2 * s * q := by
            calc k * q + q = (k + 1) * q := by ring
              _ ≤ 2 * s * q := Nat.mul_le_mul_right _ hk_lt
          omega
        · rw [oracleVec_length] at hi2
          rw [List.getElem_take, List.getElem_drop]
          simp only [oracleVec, List.getElem_map, List.getElem_range]
          have hidx_lt : k * q + i < q' := by
            rw [hq'_eq]
            calc k * q + i < k * q + q := by omega
              _ = (k + 1) * q := by ring
              _ ≤ 2 * s * q := Nat.mul_le_mul_right _ hk_lt
          have hdiv : (k * q + i) / q = k := by
            rw [Nat.mul_comm k q, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt hi2, Nat.add_zero]
          have hmod : (k * q + i) % q = i := by
            rw [Nat.mul_comm k q, Nat.mul_add_mod, Nat.mod_eq_of_lt hi2]
          have hq'_def : queryAt' = bbAmpQuery queryAt cQ kQ cR kR := rfl
          rw [hq'_def, bbAmpQuery_eq queryAt cQ kQ cR kR q rL hq_pos x rs (k * q + i) rfl rfl,
            hdiv, hmod]
      rw [hslice]
    have hdec_iff : ∀ rs : Word,
        decFn' (pairWord (pairWord x rs) (oracleVec queryAt' O x rs q')) = [true] ↔
          s ≤ blockCount P_true rL (2 * s) rs := by
      intro rs
      have hs2 : 2 * cS * (x.length + 1) ^ kS = 2 * s := by dsimp only [s]; ring
      dsimp only [decFn', bbAmpDec]
      simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate, hs2,
        List.cons.injEq, and_true, unaryLe_eq, hbc_eq rs]
      simp [s]
    have hdec_eq_bool : ∀ rs : Word,
        decFn' (pairWord (pairWord x rs) (oracleVec queryAt' O x rs q')) = [true] ∨
        decFn' (pairWord (pairWord x rs) (oracleVec queryAt' O x rs q')) = [false] := by
      intro rs
      dsimp only [decFn', bbAmpDec]
      cases unaryLe _ _ <;> simp
    have hbase := hspec x O hO
    cases hLx : L x with
    | true =>
        rw [hLx] at hbase
        have hbad_single : 3 * ((wordsOfLen rL).filter fun r => !P_true r).length ≤ 2 ^ rL := by
          rw [← wordsOfLen_length rL]
          refine filter_neg_le_of_two_thirds (wordsOfLen rL) P_true ?_
          rw [wordsOfLen_length]
          exact hbase
        have hexp := blockCount_expMoment_ub (fun r => !P_true r) rL s hbad_single
        have himp : ((wordsOfLen (2 * s * rL)).filter fun rs =>
            decide (decFn' (pairWord (pairWord x rs) (oracleVec queryAt' O x rs q')) ≠ [true])).length ≤
            ((wordsOfLen (2 * s * rL)).filter fun rs =>
              decide (s ≤ blockCount (fun r => !P_true r) rL (2 * s) rs)).length := by
          refine filter_length_le_of_imp _ _ _ fun rs _ hrs => ?_
          rw [decide_eq_true_eq] at hrs ⊢
          have hlt : blockCount P_true rL (2 * s) rs < s := by
            by_contra hge
            exact hrs ((hdec_iff rs).mpr (Nat.le_of_not_lt hge))
          have hadd := blockCount_add_neg P_true rL (2 * s) rs
          omega
        change 18 ^ s * ((wordsOfLen rLen').filter fun rs =>
            decide (decFn' (pairWord (pairWord x rs) (oracleVec queryAt' O x rs q')) ≠ [true])).length ≤
          16 ^ s * 2 ^ rLen'
        rw [hr'_eq]
        exact (Nat.mul_le_mul_left (18 ^ s) himp).trans hexp
    | false =>
        rw [hLx] at hbase
        have hbad_single : 3 * ((wordsOfLen rL).filter P_true).length ≤ 2 ^ rL := by
          have hsub : ((wordsOfLen rL).filter P_true).length ≤
              ((wordsOfLen rL).filter fun r =>
                !decide (decFn (pairWord (pairWord x r) (oracleVec queryAt O x r q)) = [false])).length := by
            refine filter_length_le_of_imp _ _ _ fun r _ hr => ?_
            simp only [P_true, decide_eq_true_eq] at hr
            simp [hr]
          have hneg := filter_neg_le_of_two_thirds (wordsOfLen rL)
            (fun r => decide (decFn (pairWord (pairWord x r) (oracleVec queryAt O x r q)) = [false]))
            (by rw [wordsOfLen_length]; exact hbase)
          rw [wordsOfLen_length] at hneg
          exact (Nat.mul_le_mul_left 3 hsub).trans hneg
        have hexp := blockCount_expMoment_ub P_true rL s hbad_single
        have himp : ((wordsOfLen (2 * s * rL)).filter fun rs =>
            decide (decFn' (pairWord (pairWord x rs) (oracleVec queryAt' O x rs q')) ≠ [false])).length ≤
            ((wordsOfLen (2 * s * rL)).filter fun rs =>
              decide (s ≤ blockCount P_true rL (2 * s) rs)).length := by
          refine filter_length_le_of_imp _ _ _ fun rs _ hrs => ?_
          rw [decide_eq_true_eq] at hrs ⊢
          rcases hdec_eq_bool rs with hT | hF
          · exact (hdec_iff rs).mp hT
          · exact absurd hF hrs
        change 18 ^ s * ((wordsOfLen rLen').filter fun rs =>
            decide (decFn' (pairWord (pairWord x rs) (oracleVec queryAt' O x rs q')) ≠ [false])).length ≤
          16 ^ s * 2 ^ rLen'
        rw [hr'_eq]
        exact (Nat.mul_le_mul_left (18 ^ s) himp).trans hexp

/-! ### Subsection 1B: Heavy-Hitter Elimination and Joint Quasi-Uniformity -/

/-- The `G`-heavy hitters of distribution `D` at parameter `d`: queries `y ∈ wordsOfLen d`
receiving probability mass at least `1 / G` under `D.sample d`. -/
def btDHeavyHitters (D : PTimeSampler) (d G : Nat) : List Word :=
  (wordsOfLen d).filter fun y => decide (2 ^ D.seedLen d ≤ G * btDHitCount D d y)

private theorem bt_sum_dHitCount_le (D : PTimeSampler) (d : Nat) :
    ((wordsOfLen d).map (btDHitCount D d)).sum ≤ 2 ^ D.seedLen d := by
  have hsplit : ∀ (ys ss : List Word), ys.Nodup →
      (ys.map fun y => (ss.filter fun s => decide (D.sample d s = y)).length).sum ≤ ss.length := by
    intro ys ss hnd
    induction ss with
    | nil => simp
    | cons s ss ih =>
        have h1 : ∀ y : Word, ((s :: ss).filter fun u => decide (D.sample d u = y)).length =
            (ss.filter fun u => decide (D.sample d u = y)).length +
              if D.sample d s = y then 1 else 0 := by
          intro y
          by_cases hsy : D.sample d s = y <;> simp [hsy]
        have hadd : (ys.map fun y => ((s :: ss).filter fun u => decide (D.sample d u = y)).length).sum =
            (ys.map fun y => (ss.filter fun u => decide (D.sample d u = y)).length).sum +
            (ys.map fun y => if D.sample d s = y then 1 else 0).sum := by
          simp only [h1]
          clear ih hnd
          induction ys with
          | nil => simp
          | cons _ _ ihy => simp only [List.map_cons, List.sum_cons, ihy]; omega
        have hind : (ys.map fun y => if D.sample d s = y then 1 else 0).sum ≤ 1 := by
          clear ih h1 hadd
          induction ys with
          | nil => simp
          | cons y ys' ihy =>
              rw [List.nodup_cons] at hnd
              simp only [List.map_cons, List.sum_cons]
              by_cases hs : D.sample d s = y
              · have hzero : (ys'.map fun z => if D.sample d s = z then 1 else 0).sum = 0 := by
                  have hz : ys'.map (fun z => if D.sample d s = z then 1 else 0) =
                      ys'.map (fun _ => 0) :=
                    List.map_congr_left fun z hz => by
                      have hne : D.sample d s ≠ z := fun h => hnd.1 (hs ▸ h ▸ hz)
                      simp [hne]
                  rw [hz, bt_sum_map_const_nat, Nat.mul_zero]
                simp only [hs, ↓reduceIte] at hzero ⊢
                rw [hzero]
              · have ih' := ihy hnd.2
                simp only [hs, ↓reduceIte, Nat.zero_add]
                exact ih'
        rw [hadd, List.length_cons]; omega
  exact (hsplit (wordsOfLen d) (wordsOfLen (D.seedLen d)) (wordsOfLen_nodup d)).trans_eq
    (wordsOfLen_length _)

/-- At most `G` distinct queries can be `(1 / G)`-heavy under `D_d`. -/
theorem btDHeavyHitters_card_le (D : PTimeSampler) (d G : Nat) :
    (btDHeavyHitters D d G).length ≤ G := by
  have h1 := bt_filter_le_sum_nat (wordsOfLen d)
    (fun y => decide (2 ^ D.seedLen d ≤ G * btDHitCount D d y))
    (fun y => G * btDHitCount D d y) (2 ^ D.seedLen d)
    fun _ _ hy => decide_eq_true_eq.mp hy
  rw [bt_sum_const_mul_nat] at h1
  have hsum := bt_sum_dHitCount_le D d
  have hmul : 2 ^ D.seedLen d * (btDHeavyHitters D d G).length ≤ 2 ^ D.seedLen d * G := by
    calc 2 ^ D.seedLen d * (btDHeavyHitters D d G).length
        ≤ G * ((wordsOfLen d).map fun y => btDHitCount D d y).sum := h1
      _ ≤ G * 2 ^ D.seedLen d := Nat.mul_le_mul_left G hsum
      _ = 2 ^ D.seedLen d * G := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos _)

private def btPackPairList : List (Word × Bool) → Word
  | [] => []
  | (y, b) :: rest => pairWord (pairWord y [b]) (btPackPairList rest)

private theorem btPackPairList_length_le (entries : List (Word × Bool)) (d : Nat)
    (hlen : ∀ e ∈ entries, e.1.length = d) :
    (btPackPairList entries).length ≤ entries.length * (4 * d + 9) := by
  induction entries with
  | nil => simp [btPackPairList]
  | cons e es ih =>
      rcases e with ⟨y, b⟩
      have hy := hlen (y, b) List.mem_cons_self
      have ih' := ih fun z hz => hlen z (List.mem_cons_of_mem _ hz)
      have hb : ([b] : Word).length = 1 := rfl
      simp only [btPackPairList, pairWord_length, hb, hy, List.length_cons, Nat.succ_mul] at ih' ⊢
      omega

private def btLookupHHStep (q _kW st : Word) : Word :=
  let found := fstWord st
  let rem := sndWord st
  let entry := fstWord rem
  let rest := sndWord rem
  let y := fstWord entry
  let bW := sndWord entry
  if found = [true] then st
  else if q = y then pairWord [true] bW
  else pairWord found rest

private theorem core_btLookupHHStep {qFn : Word → Word} (hq : CorePolyTimeFn qFn) :
    CorePolyTimeFn fun p => btLookupHHStep (qFn (fstWord p)) (fstWord (sndWord p)) (sndWord (sndWord p)) := by
  have hq' := core_comp hq core_fst
  have hst := core_snd_of core_snd
  have hfound := core_fst_of hst
  have hrem := core_snd_of hst
  have hentry := core_fst_of hrem
  have hrest := core_snd_of hrem
  have hy := core_fst_of hentry
  have hbW := core_snd_of hentry
  exact (core_iteBool (core_eqBit hfound (core_const [true]))
    hst
    (core_iteBool (core_eqBit hq' hy) (core_pair (core_const [true]) hbW) (core_pair hfound hrest))).of_eq
    fun p => by
      dsimp only [btLookupHHStep]
      by_cases h1 : fstWord (sndWord (sndWord p)) = [true] <;>
        by_cases h2 : qFn (fstWord p) = fstWord (fstWord (sndWord (sndWord p))) <;>
        simp [h1, h2]

private theorem btLookupHHStep_freeze (qy _kW : Word) (bW : Word) :
    btLookupHHStep qy _kW (pairWord [true] bW) = pairWord [true] bW := by
  simp [btLookupHHStep, fstWord_pairWord]

private theorem btLookupHHStep_freeze_foldl (qy : Word) (n : Nat) (bW : Word) :
    (List.range n).foldl (fun st i => btLookupHHStep qy (List.replicate i true) st)
      (pairWord [true] bW) = pairWord [true] bW := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        btLookupHHStep_freeze]

private theorem btLookupHHStep_spec (L' : Word → Bool) (qy : Word) :
    ∀ (entries : List (Word × Bool)),
      (∀ e ∈ entries, e.2 = L' e.1) →
      let fin := (List.range entries.length).foldl
        (fun st i => btLookupHHStep qy (List.replicate i true) st)
        (pairWord [] (btPackPairList entries))
      ((∃ e ∈ entries, e.1 = qy) → fstWord fin = [true] ∧ sndWord fin = [L' qy]) ∧
      ((∀ e ∈ entries, e.1 ≠ qy) → fstWord fin = []) := by
  intro entries
  induction entries with
  | nil =>
      intro _; simp [fstWord_pairWord]
  | cons e es ih =>
      intro hvalid
      rcases e with ⟨y, b⟩
      have hvb : b = L' y := hvalid (y, b) List.mem_cons_self
      have ih' := ih fun z hz => hvalid z (List.mem_cons_of_mem _ hz)
      have hsplit : (List.range (es.length + 1)).foldl
          (fun st i => btLookupHHStep qy (List.replicate i true) st)
          (pairWord [] (btPackPairList ((y, b) :: es))) =
          (List.range es.length).foldl
            (fun st i => btLookupHHStep qy (List.replicate i true) st)
            (btLookupHHStep qy [] (pairWord [] (btPackPairList ((y, b) :: es)))) := by
        rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]; rfl
      have hstep : btLookupHHStep qy [] (pairWord [] (btPackPairList ((y, b) :: es))) =
          if qy = y then pairWord [true] [b] else pairWord [] (btPackPairList es) := by
        by_cases hqy' : qy = y <;>
          simp [btLookupHHStep, btPackPairList, fstWord_pairWord, sndWord_pairWord, hqy']
      rw [List.length_cons, hsplit, hstep]
      by_cases hqy : qy = y
      · subst hqy
        simp only [↓reduceIte, btLookupHHStep_freeze_foldl]
        exact ⟨fun _ => ⟨by simp [fstWord_pairWord], by simp [sndWord_pairWord, hvb]⟩,
          fun h => absurd rfl (h (qy, b) List.mem_cons_self)⟩
      · simp only [hqy, ↓reduceIte]
        constructor
        · rintro ⟨e', he', heq⟩
          rcases List.mem_cons.mp he' with rfl | hes
          · exact absurd heq.symm hqy
          · exact ih'.1 ⟨e', hes, heq⟩
        · intro hall
          exact ih'.2 fun e' he' => hall e' (List.mem_cons_of_mem _ he')

private def btHHAns (adv0 qy : Word) (oBit : Bool) : Bool :=
  let bud := fstWord adv0
  let tbl := sndWord adv0
  let fin := (List.range bud.length).foldl
    (fun st k => btLookupHHStep qy (List.replicate k true) st) (pairWord [] tbl)
  if fstWord fin = [true] then decide (sndWord fin = [true]) else oBit

private theorem core_btHHAns {advFn qyFn oFn : Word → Word}
    (hadv : CorePolyTimeFn advFn) (hqy : CorePolyTimeFn qyFn) (ho : CorePolyTimeFn oFn) :
    CorePolyTimeFn fun u => [btHHAns (advFn u) (qyFn u) (decide (oFn u = [true]))] := by
  have hpair := core_pair hadv hqy
  have hbud : CorePolyTimeFn fun p => fstWord (fstWord p) := core_fst_of core_fst
  have hinit : CorePolyTimeFn fun p => pairWord [] (sndWord (fstWord p)) :=
    core_pair (core_const []) (core_snd_of core_fst)
  have hstep : CorePolyTimeFn fun p =>
      btLookupHHStep (sndWord (fstWord p)) (fstWord (sndWord p)) (sndWord (sndWord p)) :=
    core_btLookupHHStep core_snd
  let Inv (p : Word) (k : Nat) (st : Word) : Prop :=
    ∃ found rem : Word, st = pairWord found rem ∧ found.length ≤ 1 ∧ rem.length ≤ p.length
  have hfold := core_boundedIndexFold
    (budgetFn := fun p => fstWord (fstWord p))
    (initFn := fun p => pairWord [] (sndWord (fstWord p)))
    (stepFn := fun p kW st => btLookupHHStep (sndWord p) kW st)
    hbud hinit hstep Inv 4 1
    (fun p => ⟨[], sndWord (fstWord p), rfl, by simp,
      (sndWord_length_le _).trans (fstWord_length_le _)⟩)
    (fun p k st _ ⟨found, rem, hst, hf, hr⟩ => by
      subst hst
      dsimp only [btLookupHHStep]
      rw [fstWord_pairWord, sndWord_pairWord]
      split_ifs
      · exact ⟨found, rem, rfl, hf, hr⟩
      · have hlen_bW : (sndWord (fstWord rem)).length ≤ p.length :=
          (sndWord_length_le _).trans ((fstWord_length_le _).trans hr)
        exact ⟨[true], sndWord (fstWord rem), rfl, by simp, hlen_bW⟩
      · exact ⟨found, sndWord rem, rfl, hf, (sndWord_length_le _).trans hr⟩)
    (fun p k st ⟨found, rem, hst, hf, hr⟩ => by
      subst hst; rw [pairWord_length, Nat.pow_one]; omega)
  have hfin := core_comp hfold hpair
  have hcond := core_eqBit (core_fst_of hfin) (core_const [true])
  have hres := core_iteBool hcond (core_eqBit (core_snd_of hfin) (core_const [true]))
    (core_eqBit ho (core_const [true]))
  exact hres.of_eq fun u => by
    dsimp only [btHHAns]
    simp only [fstWord_pairWord, sndWord_pairWord]
    by_cases h1 : fstWord ((List.range (fstWord (advFn u)).length).foldl
        (fun st k => btLookupHHStep (qyFn u) (List.replicate k true) st)
        (pairWord [] (sndWord (advFn u)))) = [true]
    · simp [h1]
    · simp [h1]

private def btHHStep (queryAt : Word → Word) (z _iW st : Word) : Word :=
  let x := fstWord (fstWord (fstWord z))
  let adv0 := sndWord (fstWord (fstWord z))
  let r := sndWord (fstWord z)
  let remA := fstWord st
  let acc := sndWord st
  let qy := queryAt (pairWord (pairWord x r) _iW)
  let oBit := decide (takeUnary [true] remA = [true])
  pairWord (dropUnary [true] remA) (acc ++ [btHHAns adv0 qy oBit])

private theorem core_btHHStep (queryAt : Word → Word) (hq : BMPolyTimeFn queryAt) :
    CorePolyTimeFn fun p =>
      btHHStep queryAt (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p)) := by
  have hqCore := (corePolyTimeFn_iff_bmPolyTimeFn queryAt).mpr hq
  have hp_z := core_fst
  have hp_x := core_fst_of (core_fst_of (core_fst_of hp_z))
  have hp_adv0 := core_snd_of (core_fst_of (core_fst_of hp_z))
  have hp_r := core_snd_of (core_fst_of hp_z)
  have hp_iW := core_fst_of core_snd
  have hp_st := core_snd_of core_snd
  have hp_remA := core_fst_of hp_st
  have hp_acc := core_snd_of hp_st
  have hqy := core_comp hqCore (core_pair (core_pair hp_x hp_r) hp_iW)
  have hoBit := core_takeUnary (core_const [true]) hp_remA
  have hbit := core_btHHAns hp_adv0 hqy hoBit
  exact (core_pair (core_dropUnary (core_const [true]) hp_remA)
    (core_append hp_acc hbit)).of_eq fun _ => rfl

private def btHHDec (queryAt decFn : Word → Word) (cQ kQ : Nat) (z : Word) : Word :=
  let x := fstWord (fstWord (fstWord z))
  let r := sndWord (fstWord z)
  let ans := sndWord z
  let qU := List.replicate (cQ * (x.length + 1) ^ kQ) true
  let fin := (List.range qU.length).foldl
    (fun st i => btHHStep queryAt z (List.replicate i true) st)
    (pairWord ans [])
  decFn (pairWord (pairWord x r) (sndWord fin))

private theorem bmp_btHHDec (queryAt decFn : Word → Word)
    (hq : BMPolyTimeFn queryAt) (hdec : BMPolyTimeFn decFn) (cQ kQ : Nat) :
    BMPolyTimeFn (btHHDec queryAt decFn cQ kQ) := by
  have hdecCore := (corePolyTimeFn_iff_bmPolyTimeFn decFn).mpr hdec
  have hstepCore := core_btHHStep queryAt hq
  let Inv (z : Word) (k : Nat) (st : Word) : Prop :=
    ∃ remA acc : Word, st = pairWord remA acc ∧ remA.length ≤ z.length ∧ acc.length ≤ k ∧
      k ≤ cQ * ((fstWord (fstWord (fstWord z))).length + 1) ^ kQ
  have hx0 := core_fst_of (core_fst_of core_fst)
  have hbud := core_polyUnary cQ kQ hx0
  have hinit := core_pair core_snd (core_const [])
  have hfold := core_boundedIndexFold
    (budgetFn := fun z => List.replicate (cQ * ((fstWord (fstWord (fstWord z))).length + 1) ^ kQ) true)
    (initFn := fun z => pairWord (sndWord z) [])
    (stepFn := btHHStep queryAt)
    hbud hinit hstepCore Inv (2 + cQ + 1) (max kQ 1)
    (fun z => ⟨sndWord z, [], rfl, sndWord_length_le _, by simp, Nat.zero_le _⟩)
    (fun z k st hk ⟨remA, acc, hst, hrem, hacc, _⟩ => by
      subst hst
      rw [List.length_replicate] at hk
      dsimp only [btHHStep]
      rw [fstWord_pairWord, sndWord_pairWord, dropUnary_eq]
      exact ⟨_, _, rfl, by simp; omega, by simp; omega, hk⟩)
    (fun z k st ⟨remA, acc, hst, hrem, hacc, hk⟩ => by
      subst hst
      rw [pairWord_length]
      have hxlen : (fstWord (fstWord (fstWord z))).length ≤ z.length :=
        (fstWord_length_le _).trans ((fstWord_length_le _).trans (fstWord_length_le _))
      have hkp : k ≤ cQ * (z.length + 1) ^ kQ :=
        hk.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hxlen) _))
      have hp1 : (z.length + 1) ^ kQ ≤ (z.length + 1) ^ max kQ 1 :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
      have h1 : 1 ≤ (z.length + 1) ^ max kQ 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hlin : z.length ≤ (z.length + 1) ^ max kQ 1 := by
        have hp2 : z.length + 1 ≤ (z.length + 1) ^ max kQ 1 := by
          simpa using Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right kQ 1)
        omega
      have hk_m : k ≤ cQ * (z.length + 1) ^ max kQ 1 := hkp.trans (Nat.mul_le_mul_left _ hp1)
      calc 2 * remA.length + acc.length + 1
          ≤ 2 * z.length + k + 1 := by omega
        _ ≤ 2 * (z.length + 1) ^ max kQ 1 + cQ * (z.length + 1) ^ max kQ 1 +
              (z.length + 1) ^ max kQ 1 := by omega
        _ = (2 + cQ + 1) * (z.length + 1) ^ max kQ 1 := by ring)
  exact (corePolyTimeFn_iff_bmPolyTimeFn _).mp
    ((core_comp hdecCore (core_pair (core_pair (core_fst_of (core_fst_of core_fst))
      (core_snd_of core_fst)) (core_snd_of hfold))).of_eq fun _ => rfl)

/-- Heavy-hitter elimination for any `NonAdaptiveBBReduction`: polynomial-size advice `adv`
records `(y, L' y)` for all `1 / G`-heavy queries of `D_d`, allowing `O` to be bypassed on heavy
queries while preserving `≥ 2 / 3` acceptance whenever `O` agrees with `L'` up to `1 / errDen`
outside heavy hitters. -/
theorem bogdanov_trevisan_heavy_hitter_elimination {L L' : Word → Bool} {D : PTimeSampler}
    (hNA : NonAdaptiveBBReduction L L' D) (cG kG : Nat) (_hcG : 0 < cG) :
    ∃ (queryAt decFn' : Word → Word) (adv : Nat → Word)
      (cQ kQ cR kR cD kD cErr kErr ca ka : Nat),
      0 < cQ ∧ 0 < cErr ∧
      BMPolyTimeFn queryAt ∧ BMPolyTimeFn decFn' ∧
      (∀ n : Nat, (adv n).length ≤ ca * (n + 1) ^ ka) ∧
      (∀ (x r : Word) (i : Nat),
        let q := cQ * (x.length + 1) ^ kQ
        let rLen := cR * (x.length + 1) ^ kR
        let d := cD * (x.length + 1) ^ kD
        r.length = rLen → i < q →
        (queryAt (pairWord (pairWord x r) (List.replicate i true))).length = d) ∧
      ∀ (x : Word) (O : Word → Bool),
        let q := cQ * (x.length + 1) ^ kQ
        let rLen := cR * (x.length + 1) ^ kR
        let d := cD * (x.length + 1) ^ kD
        let G := cG * (x.length + 1) ^ kG
        let errDen := cErr * (x.length + 1) ^ kErr
        let H := btDHeavyHitters D d G
        errDen * ((wordsOfLen (D.seedLen d)).filter fun s =>
          decide (D.sample d s ∉ H ∧ O (D.sample d s) ≠ L' (D.sample d s))).length ≤ 2 ^ D.seedLen d →
        2 * 2 ^ rLen ≤ 3 * ((wordsOfLen rLen).filter fun r =>
          decide (decFn' (pairWord (pairWord (pairWord x (adv x.length)) r)
            (oracleVec queryAt O x r q)) = [L x])).length := by
  rcases hNA with ⟨queryAt, decFn, cQ, kQ, cR, kR, cD, kD, cErr, kErr,
    hcQ, hcErr, hq, hdec, hlen, hspec⟩
  let adv : Nat → Word := fun n =>
    let d := cD * (n + 1) ^ kD
    let G := cG * (n + 1) ^ kG
    let H := btDHeavyHitters D d G
    pairWord (List.replicate H.length true) (btPackPairList (H.map fun y => (y, L' y)))
  let decFn' := btHHDec queryAt decFn cQ kQ
  refine ⟨queryAt, decFn', adv, cQ, kQ, cR, kR, cD, kD, cErr, kErr,
    2 * cG + cG * (4 * cD + 9) + 1, kG + kD, hcQ, hcErr, hq,
    bmp_btHHDec queryAt decFn hq hdec cQ kQ, fun n => ?_, hlen, fun x O hO => ?_⟩
  · dsimp only [adv]
    let d := cD * (n + 1) ^ kD
    let G := cG * (n + 1) ^ kG
    let H := btDHeavyHitters D d G
    have hHlen : H.length ≤ G := btDHeavyHitters_card_le D d G
    have hpack := btPackPairList_length_le (H.map fun y => (y, L' y)) d fun e he => by
      rcases List.mem_map.mp he with ⟨y, hy, rfl⟩
      exact (mem_wordsOfLen_iff d y).mp (List.mem_filter.mp hy).1
    rw [List.length_map] at hpack
    have h1 : 1 ≤ (n + 1) ^ (kG + kD) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hG_le : G ≤ cG * (n + 1) ^ (kG + kD) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right kG kD))
    have hGd_le : G * (4 * d + 9) ≤ (cG * (4 * cD + 9)) * (n + 1) ^ (kG + kD) := by
      dsimp only [G, d]
      rw [Nat.pow_add]
      have h1d : 1 ≤ (n + 1) ^ kD := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have h49 : 4 * (cD * (n + 1) ^ kD) + 9 ≤ (4 * cD + 9) * (n + 1) ^ kD := by nlinarith
      calc (cG * (n + 1) ^ kG) * (4 * (cD * (n + 1) ^ kD) + 9)
          ≤ (cG * (n + 1) ^ kG) * ((4 * cD + 9) * (n + 1) ^ kD) := Nat.mul_le_mul_left _ h49
        _ = (cG * (4 * cD + 9)) * ((n + 1) ^ kG * (n + 1) ^ kD) := by ring
    rw [pairWord_length, List.length_replicate]
    have hpack_G : (btPackPairList (H.map fun y => (y, L' y))).length ≤ G * (4 * d + 9) :=
      hpack.trans (Nat.mul_le_mul_right _ hHlen)
    calc 2 * H.length + (btPackPairList (H.map fun y => (y, L' y))).length + 1
        ≤ 2 * G + G * (4 * d + 9) + 1 := by omega
      _ ≤ 2 * (cG * (n + 1) ^ (kG + kD)) + (cG * (4 * cD + 9)) * (n + 1) ^ (kG + kD) +
            (n + 1) ^ (kG + kD) := by omega
      _ = (2 * cG + cG * (4 * cD + 9) + 1) * (n + 1) ^ (kG + kD) := by ring
  · let d := cD * (x.length + 1) ^ kD
    let G := cG * (x.length + 1) ^ kG
    let q := cQ * (x.length + 1) ^ kQ
    let rLen := cR * (x.length + 1) ^ kR
    let H := btDHeavyHitters D d G
    let O_clean : Word → Bool := fun y => if y ∈ H then L' y else O y
    have hOclean : cErr * (x.length + 1) ^ kErr *
        ((wordsOfLen (D.seedLen d)).filter fun s =>
          decide (O_clean (D.sample d s) ≠ L' (D.sample d s))).length ≤ 2 ^ D.seedLen d := by
      refine (Nat.mul_le_mul_left _ (filter_length_le_of_imp _ _ _ fun s _ hs => ?_)).trans hO
      simp only [O_clean, decide_eq_true_eq] at hs ⊢
      by_cases hm : D.sample d s ∈ H
      · simp [hm] at hs
      · exact ⟨hm, by simpa [hm] using hs⟩
    have hclean := hspec x O_clean hOclean
    have hsim : ∀ (r : Word),
        decFn' (pairWord (pairWord (pairWord x (adv x.length)) r)
          (oracleVec queryAt O x r (cQ * (x.length + 1) ^ kQ))) =
        decFn (pairWord (pairWord x r)
          (oracleVec queryAt O_clean x r (cQ * (x.length + 1) ^ kQ))) := by
      intro r
      let q := cQ * (x.length + 1) ^ kQ
      let z := pairWord (pairWord (pairWord x (adv x.length)) r) (oracleVec queryAt O x r q)
      have hloop : ∀ (t base : Nat) (acc remA : Word),
          remA = (oracleVec queryAt O x r q).drop base →
          base + t ≤ q →
          sndWord ((List.range t).foldl (fun st i => btHHStep queryAt z (List.replicate (base + i) true) st)
            (pairWord remA acc)) =
            acc ++ (List.range t).map fun i =>
              O_clean (queryAt (pairWord (pairWord x r) (List.replicate (base + i) true))) := by
        intro t
        induction t with
        | zero => intro base acc remA _ _; simp [sndWord_pairWord]
        | succ t ih =>
            intro base acc remA hrem hbd
            rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
            have hstep : btHHStep queryAt z (List.replicate (base + 0) true) (pairWord remA acc) =
                pairWord ((oracleVec queryAt O x r q).drop (base + 1))
                  (acc ++ [O_clean (queryAt (pairWord (pairWord x r) (List.replicate base true)))]) := by
              have hremA_take : takeUnary [true] remA =
                  [O (queryAt (pairWord (pairWord x r) (List.replicate base true)))] := by
                rw [hrem, takeUnary_eq, List.length_singleton]
                let ov := oracleVec queryAt O x r q
                have hlt : base < ov.length := by simp [ov, oracleVec_length]; omega
                have hd : ov.drop base = ov[base] :: ov.drop (base + 1) :=
                  List.drop_eq_getElem_cons hlt
                change (ov.drop base).take 1 = _
                rw [hd, List.take_succ_cons, List.take_zero]
                simp [ov, oracleVec]
              have hremA_drop : dropUnary [true] remA = (oracleVec queryAt O x r q).drop (base + 1) := by
                rw [hrem, dropUnary_eq, List.length_singleton, List.drop_drop]
              have hadv_x : sndWord (fstWord (fstWord z)) = adv x.length := by
                simp [z, fstWord_pairWord, sndWord_pairWord]
              have hqy : queryAt (pairWord (pairWord (fstWord (fstWord (fstWord z)))
                  (sndWord (fstWord z))) (List.replicate (base + 0) true)) =
                  queryAt (pairWord (pairWord x r) (List.replicate base true)) := by
                simp [z, fstWord_pairWord, sndWord_pairWord]
              have hhh : btHHAns (adv x.length)
                  (queryAt (pairWord (pairWord x r) (List.replicate base true)))
                  (O (queryAt (pairWord (pairWord x r) (List.replicate base true)))) =
                  O_clean (queryAt (pairWord (pairWord x r) (List.replicate base true))) := by
                let qy0 := queryAt (pairWord (pairWord x r) (List.replicate base true))
                change btHHAns (adv x.length) qy0 (O qy0) = O_clean qy0
                dsimp only [btHHAns, adv, O_clean]
                have hHlen : (btDHeavyHitters D (cD * (x.length + 1) ^ kD)
                    (cG * (x.length + 1) ^ kG)).length = (H.map fun y => (y, L' y)).length := by
                  simp [H, d, G]
                have hHpack : btPackPairList ((btDHeavyHitters D (cD * (x.length + 1) ^ kD)
                    (cG * (x.length + 1) ^ kG)).map fun y => (y, L' y)) =
                    btPackPairList (H.map fun y => (y, L' y)) := by
                  simp [H, d, G]
                rw [fstWord_pairWord, sndWord_pairWord, List.length_replicate, hHlen, hHpack]
                have hspec_lu := btLookupHHStep_spec L' qy0 (H.map fun y => (y, L' y))
                  (fun e he => by rcases List.mem_map.mp he with ⟨y, _, rfl⟩; rfl)
                by_cases hm : qy0 ∈ H
                · have hex : ∃ e ∈ H.map (fun y => (y, L' y)), e.1 = qy0 :=
                    ⟨(qy0, L' qy0), List.mem_map.mpr ⟨qy0, hm, rfl⟩, rfl⟩
                  have hres := hspec_lu.1 hex
                  rw [hres.1, hres.2]
                  simp only [hm, ↓reduceIte]
                  cases L' qy0 <;> rfl
                · have hall : ∀ e ∈ H.map (fun y => (y, L' y)), e.1 ≠ qy0 := by
                    intro e he heq
                    rcases List.mem_map.mp he with ⟨y, hy, rfl⟩
                    exact hm (heq ▸ hy)
                  have hres := hspec_lu.2 hall
                  rw [hres]
                  simp [hm]
              dsimp only [btHHStep]
              rw [fstWord_pairWord, sndWord_pairWord, hremA_take, hremA_drop, hadv_x, hqy]
              simp only [List.cons.injEq, and_true, Bool.decide_eq_true]
              rw [hhh]
            rw [hstep]
            have hcongr : (List.range t).foldl
                (fun st i => btHHStep queryAt z (List.replicate (base + (i + 1)) true) st)
                (pairWord ((oracleVec queryAt O x r q).drop (base + 1))
                  (acc ++ [O_clean (queryAt (pairWord (pairWord x r) (List.replicate base true)))])) =
                (List.range t).foldl
                  (fun st i => btHHStep queryAt z (List.replicate ((base + 1) + i) true) st)
                  (pairWord ((oracleVec queryAt O x r q).drop (base + 1))
                    (acc ++ [O_clean (queryAt (pairWord (pairWord x r) (List.replicate base true)))])) := by
              refine congrArg (fun fn => (List.range t).foldl fn _) ?_
              funext st i; simp only [Nat.add_assoc, Nat.add_comm 1 i]
            rw [hcongr, ih (base + 1) _ _ rfl (by omega), List.map_cons, List.map_map]
            simp only [Function.comp_def, Nat.add_zero, List.append_assoc, List.cons_append,
              List.nil_append]
            congr 1; congr 1
            refine List.map_congr_left fun i _ => ?_
            simp [Nat.add_assoc, Nat.add_comm 1 i]
      have hfin_eq := hloop q 0 [] (oracleVec queryAt O x r q) (by simp) (by omega)
      simp only [Nat.zero_add, List.nil_append] at hfin_eq
      change btHHDec queryAt decFn cQ kQ z = _
      dsimp only [btHHDec]
      have hz_fst : fstWord (fstWord (fstWord z)) = x := by simp [z, fstWord_pairWord]
      have hz_r : sndWord (fstWord z) = r := by simp [z, fstWord_pairWord, sndWord_pairWord]
      have hz_ans : sndWord z = oracleVec queryAt O x r q := by simp [z, sndWord_pairWord]
      rw [hz_fst, hz_r, hz_ans, List.length_replicate, hfin_eq]
      rfl
    have hfilt_eq : ((wordsOfLen rLen).filter fun r =>
        decide (decFn' (pairWord (pairWord (pairWord x (adv x.length)) r)
          (oracleVec queryAt O x r q)) = [L x])).length =
        ((wordsOfLen rLen).filter fun r =>
          decide (decFn (pairWord (pairWord x r)
            (oracleVec queryAt O_clean x r q)) = [L x])).length := by
      refine congrArg List.length (List.filter_congr fun r _ => ?_)
      rw [hsim r]
    exact hclean.trans (le_of_eq (congrArg (3 * ·) hfilt_eq.symm))

/-- Joint `(B, q)`-hit count: number of verifier coins `r ∈ wordsOfLen rLen` whose entire
length-`q` query tuple matches `ys`. -/
def btJointQHitCount (queryAt : Word → Word) (x : Word) (rLen q : Nat) (ys : List Word) : Nat :=
  ((wordsOfLen rLen).filter fun r =>
    decide (((List.range q).map fun i =>
      queryAt (pairWord (pairWord x r) (List.replicate i true))) = ys)).length

/-- Joint `(B, q)`-quasi-uniform non-adaptive black-box reduction from `L` to `(L', D)`:
the full joint query tuple `(q_0(x, r), ..., q_{q-1}(x, r))` has probability at most `B`
times the product distribution `D_d^q`. -/
def JointQuasiUniformBBReduction (L L' : Word → Bool) (D : PTimeSampler) : Prop :=
  ∃ (queryAt decFn : Word → Word) (cQ kQ cR kR cD kD cErr kErr cB kB : Nat),
    0 < cQ ∧ 0 < cErr ∧ 0 < cB ∧
    BMPolyTimeFn queryAt ∧ BMPolyTimeFn decFn ∧
    (∀ (x r : Word) (i : Nat),
      let q := cQ * (x.length + 1) ^ kQ
      let rLen := cR * (x.length + 1) ^ kR
      let d := cD * (x.length + 1) ^ kD
      r.length = rLen → i < q →
      (queryAt (pairWord (pairWord x r) (List.replicate i true))).length = d) ∧
    (∀ (x : Word) (ys : List Word),
      let q := cQ * (x.length + 1) ^ kQ
      let rLen := cR * (x.length + 1) ^ kR
      let d := cD * (x.length + 1) ^ kD
      let B := cB * (x.length + 1) ^ kB
      ys.length = q →
      2 ^ (q * D.seedLen d) * btJointQHitCount queryAt x rLen q ys ≤
        B * 2 ^ rLen * (ys.map (btDHitCount D d)).prod) ∧
    ∀ (x : Word) (O : Word → Bool),
      let q := cQ * (x.length + 1) ^ kQ
      let rLen := cR * (x.length + 1) ^ kR
      let d := cD * (x.length + 1) ^ kD
      let errDen := cErr * (x.length + 1) ^ kErr
      errDen * ((wordsOfLen (D.seedLen d)).filter fun s =>
        decide (O (D.sample d s) ≠ L' (D.sample d s))).length ≤ 2 ^ D.seedLen d →
      2 * 2 ^ rLen ≤ 3 * ((wordsOfLen rLen).filter fun r =>
        decide (decFn (pairWord (pairWord x r) (oracleVec queryAt O x r q)) = [L x])).length

/-- Enumerates all `k`-tuples of length-`d` binary words. -/
def btAllTuples (d : Nat) : Nat → List (List Word)
  | 0 => [[]]
  | k + 1 => (wordsOfLen d).flatMap fun w => (btAllTuples d k).map fun ws => w :: ws

/-- `btAllTuples d k` contains no duplicate tuples. -/
theorem btAllTuples_nodup (d : Nat) : ∀ k, (btAllTuples d k).Nodup
  | 0 => List.nodup_singleton _
  | k + 1 => by
      dsimp only [btAllTuples]
      refine List.nodup_flatMap.mpr ⟨fun w _ => (btAllTuples_nodup d k).map
        (fun _ _ h => (List.cons.inj h).2), ?_⟩
      refine (wordsOfLen_nodup d).pairwise_of_forall_ne fun w1 _ w2 _ hne => ?_
      intro xs h1 h2
      rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩
      rcases List.mem_map.mp h2 with ⟨_, _, heq⟩
      exact hne (List.cons.inj heq).1.symm

/-- Membership in `btAllTuples d k` characterizes `k`-tuples of `d`-bit words. -/
theorem mem_btAllTuples_iff (d : Nat) :
    ∀ (k : Nat) (ys : List Word), ys ∈ btAllTuples d k ↔ ys.length = k ∧ ∀ y ∈ ys, y.length = d
  | 0, [] => by simp [btAllTuples]
  | 0, _ :: _ => by simp [btAllTuples]
  | k + 1, [] => by simp [btAllTuples]
  | k + 1, w :: ws => by
      dsimp only [btAllTuples]
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨w', hw', hmem⟩
        rcases List.mem_map.mp hmem with ⟨ws', hws', heq⟩
        rcases List.cons.inj heq with ⟨rfl, rfl⟩
        have ih := (mem_btAllTuples_iff d k ws').mp hws'
        exact ⟨by simp [ih.1], fun y hy => by
          rcases List.mem_cons.mp hy with rfl | h'
          · exact (mem_wordsOfLen_iff d _).mp hw'
          · exact ih.2 y h'⟩
      · rintro ⟨hlen, hall⟩
        refine ⟨w, (mem_wordsOfLen_iff d w).mpr (hall w List.mem_cons_self),
          List.mem_map.mpr ⟨ws, (mem_btAllTuples_iff d k ws).mpr ⟨by simp at hlen; exact hlen,
            fun y hy => hall y (List.mem_cons_of_mem _ hy)⟩, rfl⟩⟩

private theorem btD_sum_allTuples_prod (D : PTimeSampler) (d : Nat) :
    ∀ k : Nat, ((btAllTuples d k).map fun ys => (ys.map (btDHitCount D d)).prod).sum ≤
      (2 ^ D.seedLen d) ^ k
  | 0 => by simp [btAllTuples]
  | k + 1 => by
      dsimp only [btAllTuples]
      rw [bt_sum_flatMap_nat]
      have h1 : ((wordsOfLen d).map fun w =>
          (((btAllTuples d k).map fun ws => w :: ws).map fun ys =>
            (ys.map (btDHitCount D d)).prod).sum).sum =
          ((wordsOfLen d).map (btDHitCount D d)).sum *
          ((btAllTuples d k).map fun ys => (ys.map (btDHitCount D d)).prod).sum := by
        have hstep : ((wordsOfLen d).map fun w =>
            (((btAllTuples d k).map fun ws => w :: ws).map fun ys =>
              (ys.map (btDHitCount D d)).prod).sum) =
            ((wordsOfLen d).map fun w => btDHitCount D d w *
              ((btAllTuples d k).map fun ys => (ys.map (btDHitCount D d)).prod).sum) := by
          refine List.map_congr_left fun w _ => ?_
          rw [List.map_map]
          have hm : (List.map ((fun ys => (ys.map (btDHitCount D d)).prod) ∘ fun ws => w :: ws)
              (btAllTuples d k)) =
              (btAllTuples d k).map fun ws => btDHitCount D d w * (ws.map (btDHitCount D d)).prod := by
            refine List.map_congr_left fun ws _ => by simp
          rw [hm, bt_sum_const_mul_nat]
        rw [hstep, bt_sum_mul_const_nat]
      have hsum_d := bt_sum_dHitCount_le D d
      rw [h1, Nat.pow_succ']
      exact Nat.mul_le_mul hsum_d (btD_sum_allTuples_prod D d k)

private theorem btD_sum_allTuples_filter_prod (D : PTimeSampler) (d : Nat) (y : Word) :
    ∀ (k i : Nat), i < k →
      (((btAllTuples d k).filter fun ys => decide (ys[i]? = some y)).map
        fun ys => (ys.map (btDHitCount D d)).prod).sum ≤
      (2 ^ D.seedLen d) ^ (k - 1) * btDHitCount D d y := by
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
      intro i hi
      dsimp only [btAllTuples]
      rw [Nat.add_sub_cancel]
      cases i with
      | zero =>
          have hfilt : ((wordsOfLen d).flatMap fun w => (btAllTuples d k).map fun ws => w :: ws).filter
              (fun ys => decide (ys[0]? = some y)) =
              if y ∈ wordsOfLen d then (btAllTuples d k).map fun ws => y :: ws else [] := by
            have hgen : ∀ (wsList : List Word), wsList.Nodup →
                (wsList.flatMap fun w => (btAllTuples d k).map fun ws => w :: ws).filter
                  (fun ys => decide (ys[0]? = some y)) =
                if y ∈ wsList then (btAllTuples d k).map fun ws => y :: ws else [] := by
              intro wsList hnd
              induction wsList with
              | nil => simp
              | cons w ws ihw =>
                  rw [List.nodup_cons] at hnd
                  rw [List.flatMap_cons, List.filter_append]
                  by_cases hwy : w = y
                  · subst hwy
                    have hleft : ((btAllTuples d k).map fun ws => w :: ws).filter
                        (fun ys => decide (ys[0]? = some w)) =
                        (btAllTuples d k).map fun ws => w :: ws := by
                      rw [List.filter_eq_self]
                      intro ys hys
                      rcases List.mem_map.mp hys with ⟨ts, _, rfl⟩
                      simp
                    have hnot : w ∉ ws := hnd.1
                    have hright : (ws.flatMap fun w' => (btAllTuples d k).map fun ts => w' :: ts).filter
                        (fun ys => decide (ys[0]? = some w)) = [] := by
                      rw [ihw hnd.2]
                      simp only [hnot, ↓reduceIte]
                    rw [hleft, hright, List.append_nil]
                    simp only [List.mem_cons_self, ↓reduceIte]
                  · have hleft : ((btAllTuples d k).map fun ws => w :: ws).filter
                        (fun ys => decide (ys[0]? = some y)) = [] := by
                      rw [List.filter_eq_nil_iff]
                      intro ys hys hdec
                      rcases List.mem_map.mp hys with ⟨ts, _, rfl⟩
                      simp at hdec
                      exact hwy hdec
                    rw [hleft, List.nil_append, ihw hnd.2]
                    by_cases hyin : y ∈ ws
                    · simp only [hyin, List.mem_cons_of_mem _ hyin, ↓reduceIte]
                    · have hne : y ≠ w := fun h => hwy h.symm
                      simp only [hyin, List.mem_cons, hne, or_self, ↓reduceIte]
            exact hgen (wordsOfLen d) (wordsOfLen_nodup d)
          rw [hfilt]
          by_cases hy : y ∈ wordsOfLen d
          · simp only [hy, ↓reduceIte, List.map_map]
            have hm : (btAllTuples d k).map
                ((fun ys => (ys.map (btDHitCount D d)).prod) ∘ fun ws => y :: ws) =
                (btAllTuples d k).map fun ws => btDHitCount D d y * (ws.map (btDHitCount D d)).prod :=
              List.map_congr_left fun ws _ => by simp
            rw [hm, bt_sum_const_mul_nat, Nat.mul_comm (btDHitCount D d y)]
            exact Nat.mul_le_mul_right _ (btD_sum_allTuples_prod D d k)
          · simp only [hy, ↓reduceIte, List.map_nil, List.sum_nil, Nat.zero_le]
      | succ j =>
          have hj_lt : j < k := by omega
          have hfilt : ((wordsOfLen d).flatMap fun w => (btAllTuples d k).map fun ws => w :: ws).filter
              (fun ys => decide (ys[j + 1]? = some y)) =
              (wordsOfLen d).flatMap fun w =>
                ((btAllTuples d k).filter fun ws => decide (ws[j]? = some y)).map fun ws => w :: ws := by
            clear ih hj_lt
            induction wordsOfLen d with
            | nil => simp
            | cons w ws ihw =>
                rw [List.flatMap_cons, List.filter_append, ihw, List.flatMap_cons]
                congr 1
                clear ihw
                induction btAllTuples d k with
                | nil => simp
                | cons ts tss iht =>
                    simp only [List.map_cons, List.filter_cons]
                    by_cases hts : ts[j]? = some y
                    · simp [hts, iht]
                    · simp [hts, iht]
          rw [hfilt, bt_sum_flatMap_nat]
          have hfac : ((wordsOfLen d).map fun w =>
              ((((btAllTuples d k).filter fun ws => decide (ws[j]? = some y)).map
                fun ws => w :: ws).map fun ys => (ys.map (btDHitCount D d)).prod).sum).sum =
              ((wordsOfLen d).map (btDHitCount D d)).sum *
              (((btAllTuples d k).filter fun ws => decide (ws[j]? = some y)).map
                fun ws => (ws.map (btDHitCount D d)).prod).sum := by
            have hm : ((wordsOfLen d).map fun w =>
                ((((btAllTuples d k).filter fun ws => decide (ws[j]? = some y)).map
                  fun ws => w :: ws).map fun ys => (ys.map (btDHitCount D d)).prod).sum) =
                ((wordsOfLen d).map fun w => btDHitCount D d w *
                  (((btAllTuples d k).filter fun ws => decide (ws[j]? = some y)).map
                    fun ws => (ws.map (btDHitCount D d)).prod).sum) := by
              refine List.map_congr_left fun w _ => ?_
              rw [List.map_map]
              have hm' : ((btAllTuples d k).filter fun ws => decide (ws[j]? = some y)).map
                  ((fun ys => (ys.map (btDHitCount D d)).prod) ∘ fun ws => w :: ws) =
                  ((btAllTuples d k).filter fun ws => decide (ws[j]? = some y)).map
                    fun ws => btDHitCount D d w * (ws.map (btDHitCount D d)).prod :=
                List.map_congr_left fun ws _ => by simp
              rw [hm', bt_sum_const_mul_nat]
            rw [hm, bt_sum_mul_const_nat]
          rw [hfac]
          have hk_pos : 1 ≤ k := Nat.lt_of_le_of_lt (Nat.zero_le _) hj_lt
          have hpow_k : (2 ^ D.seedLen d) ^ k =
              2 ^ D.seedLen d * (2 ^ D.seedLen d) ^ (k - 1) := by
            have hk1 : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk1, Nat.pow_succ']
          rw [hpow_k, Nat.mul_assoc]
          exact Nat.mul_le_mul (bt_sum_dHitCount_le D d) (ih j hj_lt)

/-- Every `JointQuasiUniformBBReduction` induces marginal `QuasiUniformBBReduction`
(in fact coinciding with it when `q = 1`). -/
theorem jointQuasiUniform_implies_quasiUniform {L L' : Word → Bool} {D : PTimeSampler}
    (hJ : JointQuasiUniformBBReduction L L' D) : QuasiUniformBBReduction L L' D := by
  rcases hJ with ⟨queryAt, decFn, cQ, kQ, cR, kR, cD, kD, cErr, kErr, cB, kB,
    hcQ, hcErr, hcB, hq, hdec, hlen, hjoint, hspec⟩
  refine ⟨queryAt, decFn, cQ, kQ, cR, kR, cD, kD, cErr, kErr, cB, kB,
    hcQ, hcErr, hcB, hq, hdec, hlen, fun x i y hi => ?_, hspec⟩
  let q := cQ * (x.length + 1) ^ kQ
  let rLen := cR * (x.length + 1) ^ kR
  let d := cD * (x.length + 1) ^ kD
  let B := cB * (x.length + 1) ^ kB
  by_cases hy : y.length = d
  · have hq_pos : 1 ≤ q := Nat.mul_pos hcQ (Nat.one_le_pow _ _ (Nat.succ_pos _))
    let qTuple : Word → List Word := fun r =>
      (List.range q).map fun j => queryAt (pairWord (pairWord x r) (List.replicate j true))
    let subTup := (btAllTuples d q).filter fun ys => decide (ys[i]? = some y)
    have hnd : subTup.Nodup := (btAllTuples_nodup d q).filter _
    have hq_sum_eq : btQHitCount queryAt x rLen i y =
        (subTup.map fun ys => btJointQHitCount queryAt x rLen q ys).sum := by
      have hpart : ∀ rs : List Word,
          (∀ r ∈ rs, qTuple r ∈ btAllTuples d q) →
          (rs.filter fun r => decide (queryAt (pairWord (pairWord x r) (List.replicate i true)) = y)).length =
          (subTup.map fun ys => (rs.filter fun r => decide (qTuple r = ys)).length).sum := by
        intro rs hrs
        induction rs with
        | nil => simp
        | cons r rs ih =>
            have hr_mem : qTuple r ∈ btAllTuples d q := hrs r List.mem_cons_self
            have ih' := ih fun z hz => hrs z (List.mem_cons_of_mem _ hz)
            let qt := qTuple r
            have hi' : i < q := hi
            have hi_lt_qt : i < qt.length := by simp [qt, qTuple, hi']
            have hi_get : qt[i]? = some (queryAt (pairWord (pairWord x r) (List.replicate i true))) := by
              rw [List.getElem?_eq_getElem hi_lt_qt]
              simp [qt, qTuple]
            by_cases hr_hit : queryAt (pairWord (pairWord x r) (List.replicate i true)) = y
            · have hr_sub : qTuple r ∈ subTup := by
                refine List.mem_filter.mpr ⟨hr_mem, ?_⟩
                change decide (qt[i]? = some y) = true
                rw [hi_get, hr_hit]; simp
              have hstep_gen : ∀ (ts : List (List Word)), ts.Nodup → qTuple r ∈ ts →
                  (ts.map fun ys => ((r :: rs).filter fun w => decide (qTuple w = ys)).length).sum =
                  (ts.map fun ys => (rs.filter fun w => decide (qTuple w = ys)).length).sum + 1 := by
                intro ts hts_nd hts_mem
                induction ts with
                | nil => cases hts_mem
                | cons ys yss ihs =>
                    rw [List.nodup_cons] at hts_nd
                    simp only [List.map_cons, List.sum_cons]
                    rcases List.mem_cons.mp hts_mem with rfl | hsub'
                    · have hhd : ((r :: rs).filter fun w => decide (qTuple w = qTuple r)).length =
                          (rs.filter fun w => decide (qTuple w = qTuple r)).length + 1 := by
                        simp
                      have hzero : (yss.map fun zs =>
                          ((r :: rs).filter fun w => decide (qTuple w = zs)).length).sum =
                          (yss.map fun zs => (rs.filter fun w => decide (qTuple w = zs)).length).sum := by
                        refine congrArg List.sum (List.map_congr_left fun zs hzs => ?_)
                        have hne : qTuple r ≠ zs := fun h => hts_nd.1 (h ▸ hzs)
                        simp [hne]
                      rw [hhd, hzero]
                      omega
                    · have ihs' := ihs hts_nd.2 hsub'
                      have hne : qTuple r ≠ ys := fun h => hts_nd.1 (h ▸ hsub')
                      have hhd : ((r :: rs).filter fun w => decide (qTuple w = ys)).length =
                          (rs.filter fun w => decide (qTuple w = ys)).length := by
                        simp [hne]
                      rw [hhd, ihs']
                      omega
              rw [List.filter_cons, decide_eq_true hr_hit]
              simp only [↓reduceIte, List.length_cons, hstep_gen subTup hnd hr_sub, ih']
            · have hnot : qTuple r ∉ subTup := by
                intro hmem
                have hf := decide_eq_true_eq.mp (List.mem_filter.mp hmem).2
                change qt[i]? = some y at hf
                rw [hi_get] at hf; exact hr_hit (Option.some.inj hf)
              have hzero : (subTup.map fun ys => ((r :: rs).filter fun w => decide (qTuple w = ys)).length).sum =
                  (subTup.map fun ys => (rs.filter fun w => decide (qTuple w = ys)).length).sum := by
                refine congrArg List.sum (List.map_congr_left fun ys hys => ?_)
                have hne : qTuple r ≠ ys := fun h => hnot (h ▸ hys)
                rw [List.filter_cons, decide_eq_false hne]
                rfl
              rw [List.filter_cons, decide_eq_false hr_hit]
              simp only [Bool.false_eq_true, ↓reduceIte, ih']
              exact hzero.symm
      exact hpart (wordsOfLen rLen) fun r hr => (mem_btAllTuples_iff d q (qTuple r)).mpr
        ⟨by simp [qTuple], fun w hw => by
          rcases List.mem_map.mp hw with ⟨j, hj, rfl⟩
          exact hlen x r j ((mem_wordsOfLen_iff rLen r).mp hr) (List.mem_range.mp hj)⟩
    have hmul_sum : 2 ^ (q * D.seedLen d) * btQHitCount queryAt x rLen i y ≤
        B * 2 ^ rLen * (subTup.map fun ys => (ys.map (btDHitCount D d)).prod).sum := by
      rw [hq_sum_eq, ← bt_sum_const_mul_nat, ← bt_sum_const_mul_nat]
      refine List.sum_le_sum fun ys hys => ?_
      have hys_len : ys.length = q :=
        ((mem_btAllTuples_iff d q ys).mp (List.mem_filter.mp hys).1).1
      exact hjoint x ys hys_len
    have hsub_le := btD_sum_allTuples_filter_prod D d y q i hi
    have htot := hmul_sum.trans (Nat.mul_le_mul_left (B * 2 ^ rLen) hsub_le)
    have hpow_split : 2 ^ (q * D.seedLen d) =
        2 ^ D.seedLen d * (2 ^ D.seedLen d) ^ (q - 1) := by
      have hq1 : q = 1 + (q - 1) := by omega
      conv_lhs => rw [hq1, Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm (q - 1), Nat.pow_mul]
    rw [hpow_split, Nat.mul_assoc, Nat.mul_comm ((2 ^ D.seedLen d) ^ (q - 1))] at htot
    have htot' : (2 ^ D.seedLen d * btQHitCount queryAt x rLen i y) * (2 ^ D.seedLen d) ^ (q - 1) ≤
        (B * 2 ^ rLen * btDHitCount D d y) * (2 ^ D.seedLen d) ^ (q - 1) := by
      calc (2 ^ D.seedLen d * btQHitCount queryAt x rLen i y) * (2 ^ D.seedLen d) ^ (q - 1)
          = 2 ^ D.seedLen d * (btQHitCount queryAt x rLen i y * (2 ^ D.seedLen d) ^ (q - 1)) := by ring
        _ ≤ B * 2 ^ rLen * ((2 ^ D.seedLen d) ^ (q - 1) * btDHitCount D d y) := htot
        _ = (B * 2 ^ rLen * btDHitCount D d y) * (2 ^ D.seedLen d) ^ (q - 1) := by ring
    exact Nat.le_of_mul_le_mul_right htot' (Nat.one_le_pow _ _ (Nat.two_pow_pos _))
  · have hzero : btQHitCount queryAt x rLen i y = 0 := by
      rw [btQHitCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro r hr hdec
      have hlen_y := hlen x r i ((mem_wordsOfLen_iff rLen r).mp hr) hi
      rw [decide_eq_true_eq.mp hdec] at hlen_y
      exact hy hlen_y
    rw [hzero, Nat.mul_zero]; exact Nat.zero_le _

/-! ### Subsection 1C: Shared `M × q` Matrix `PrivateIP2Gap` Engine -/

/-- Big-endian binary value of a word `bs : Word`. -/
def btWordToNat (bs : Word) : Nat :=
  bs.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0

private theorem btWordToNat_foldl_shift (a : Nat) :
    ∀ ws : Word,
      ws.foldl (fun acc b => 2 * acc + if b then 1 else 0) a =
        a * 2 ^ ws.length + btWordToNat ws := by
  intro ws
  induction ws generalizing a with
  | nil => simp [btWordToNat]
  | cons b bs ih =>
      dsimp only [btWordToNat]
      rw [List.foldl_cons, List.foldl_cons]
      have ih1 := ih (2 * a + if b then 1 else 0)
      have ih2 := ih (2 * 0 + if b then 1 else 0)
      dsimp only [btWordToNat] at ih1 ih2
      rw [ih1, ih2, Nat.mul_zero, Nat.zero_add, List.length_cons, Nat.pow_succ']
      ring

private theorem wordsOfLen_map_btWordToNat (L : Nat) :
    (wordsOfLen L).map btWordToNat = List.range (2 ^ L) := by
  induction L with
  | zero => simp [wordsOfLen, btWordToNat]
  | succ L ih =>
      have hlen : ∀ w ∈ wordsOfLen L, w.length = L := fun w hw => (mem_wordsOfLen_iff L w).mp hw
      have hF : (wordsOfLen L).map (fun w => btWordToNat (false :: w)) =
          (wordsOfLen L).map btWordToNat := by
        refine List.map_congr_left fun w _ => ?_
        simp [btWordToNat, List.foldl_cons]
      have hT : (wordsOfLen L).map (fun w => btWordToNat (true :: w)) =
          ((wordsOfLen L).map btWordToNat).map (2 ^ L + ·) := by
        rw [List.map_map]
        refine List.map_congr_left fun w hw => ?_
        dsimp only [Function.comp_def, btWordToNat]
        rw [List.foldl_cons, show (2 * 0 + if (true : Bool) = true then 1 else 0) = 1 from rfl,
          btWordToNat_foldl_shift 1 w, hlen w hw, Nat.one_mul]
        rfl
      rw [wordsOfLen, List.map_append, List.map_map, List.map_map]
      change (wordsOfLen L).map (fun w => btWordToNat (false :: w)) ++
          (wordsOfLen L).map (fun w => btWordToNat (true :: w)) = _
      rw [hF, hT, ih, Nat.pow_succ, Nat.mul_two, List.range_add]

private theorem range_filter_lt_self_mod (M j : Nat) (_hj : j < M) :
    ∀ r : Nat, r ≤ M →
      ((List.range r).filter fun k => decide (k % M = j)).length = if j < r then 1 else 0 := by
  intro r hr
  induction r with
  | zero => simp
  | succ r' ih =>
      have hrm : r' < M := by omega
      have ih' := ih (Nat.le_of_lt hrm)
      rw [List.range_succ, List.filter_append, List.length_append, ih']
      have hmod : r' % M = r' := Nat.mod_eq_of_lt hrm
      by_cases hjr : j = r'
      · subst hjr
        simp [hmod]
      · have hlt_iff : (j < r' + 1) ↔ (j < r') := by omega
        simp [hmod, Ne.symm hjr, hlt_iff]

private theorem range_filter_mod_count (M : Nat) (_hM : 0 < M) (j : Nat) (hj : j < M) :
    ∀ (Q r : Nat), r < M →
      ((List.range (Q * M + r)).filter fun k => decide (k % M = j)).length =
        Q + if j < r then 1 else 0 := by
  intro Q
  induction Q with
  | zero =>
      intro r hr
      rw [Nat.zero_mul, Nat.zero_add, Nat.zero_add]
      exact range_filter_lt_self_mod M j hj r (Nat.le_of_lt hr)
  | succ Q ih =>
      intro r hr
      have hdecomp : (Q + 1) * M + r = M + (Q * M + r) := by ring
      have hj_eq : (if j < M then 1 else 0) = 1 := by simp [hj]
      rw [hdecomp, List.range_add, List.filter_append, List.length_append,
        range_filter_lt_self_mod M j hj M le_rfl, hj_eq, List.filter_map, List.length_map]
      have hcongr : ((List.range (Q * M + r)).filter
          ((fun k => decide (k % M = j)) ∘ (M + ·))) =
          (List.range (Q * M + r)).filter fun k => decide (k % M = j) := by
        refine List.filter_congr fun k _ => ?_
        simp [Nat.add_mod_left]
      rw [hcongr, ih r hr]
      omega

/-- Modulo-`M` bucket counts over uniform `L`-bit strings when `100 * M ≤ 2 ^ L`. -/
theorem wordsOfLen_btWordToNat_mod_bounds (L M : Nat) (hM : 0 < M) (h100 : 100 * M ≤ 2 ^ L) :
    ∀ j < M,
      let Q := 2 ^ L / M
      Q ≤ ((wordsOfLen L).filter fun bs => decide (btWordToNat bs % M = j)).length ∧
      ((wordsOfLen L).filter fun bs => decide (btWordToNat bs % M = j)).length ≤ Q + 1 ∧
      99 * 2 ^ L ≤ 100 * Q * M ∧
      100 * (Q + 1) * M ≤ 101 * 2 ^ L := by
  intro j hj
  let Q := 2 ^ L / M
  let rem := 2 ^ L % M
  have hrem : rem < M := Nat.mod_lt _ hM
  have hdiv : Q * M + rem = 2 ^ L := Nat.div_add_mod' _ _
  have hlen : ((wordsOfLen L).filter fun bs => decide (btWordToNat bs % M = j)).length =
      ((List.range (2 ^ L)).filter fun k => decide (k % M = j)).length := by
    rw [← wordsOfLen_map_btWordToNat L, List.filter_map, List.length_map]; rfl
  have hcnt := range_filter_mod_count M hM j hj Q rem hrem
  rw [hdiv, ← hlen] at hcnt
  rw [hcnt]
  refine ⟨by omega, by split_ifs <;> omega, ?_, ?_⟩
  · have hmul1 : 100 * Q * M = 100 * (Q * M) := by ring
    have hrem_le : 100 * rem ≤ 100 * M := Nat.mul_le_mul_left 100 (Nat.le_of_lt hrem)
    have h100_eq : 100 * (Q * M) + 100 * rem = 100 * 2 ^ L := by rw [← hdiv]; ring
    rw [hmul1]
    linarith
  · have hmul2 : 100 * (Q + 1) * M = 100 * (Q * M) + 100 * M := by ring
    have h100_eq : 100 * (Q * M) + 100 * rem = 100 * 2 ^ L := by rw [← hdiv]; ring
    rw [hmul2]
    linarith

/-- Sufficient bit-length margin `(100 * cM + kM * (n + 1))` ensuring `100 * M ≤ 2 ^ jLen`. -/
theorem bt_pow2_margin (cM kM n : Nat) (_hcM : 0 < cM) :
    100 * (cM * (n + 1) ^ kM) ≤ 2 ^ (100 * cM + kM * (n + 1)) := by
  have h1 : 100 * cM ≤ 2 ^ (100 * cM) := Nat.le_of_lt (Nat.lt_two_pow_self)
  have h2 : n + 1 ≤ 2 ^ (n + 1) := Nat.le_of_lt (Nat.lt_two_pow_self)
  have h3 : (n + 1) ^ kM ≤ 2 ^ (kM * (n + 1)) := by
    calc (n + 1) ^ kM ≤ (2 ^ (n + 1)) ^ kM := Nat.pow_le_pow_left h2 kM
      _ = 2 ^ ((n + 1) * kM) := (Nat.pow_mul 2 (n + 1) kM).symm
      _ = 2 ^ (kM * (n + 1)) := by ring_nf
  calc 100 * (cM * (n + 1) ^ kM) = (100 * cM) * (n + 1) ^ kM := by ring
    _ ≤ 2 ^ (100 * cM) * 2 ^ (kM * (n + 1)) := Nat.mul_le_mul h1 h3
    _ = 2 ^ (100 * cM + kM * (n + 1)) := (Nat.pow_add 2 _ _).symm

/-- Horner step computing `(2 * rem + b) % M` in unary representation when `rem.length < M`. -/
def btHornerStep (mU : Word) (b : Bool) (rem : Word) : Word :=
  let dbl := if b then true :: (rem ++ rem) else rem ++ rem
  if unaryLe mU dbl then dropUnary mU dbl else dbl

/-- Horner modulo accumulator over `bs : Word`, returning a unary word of length
`btWordToNat bs % mU.length`. -/
def btHornerMod (mU bs : Word) : Word :=
  bs.foldl (fun rem b => btHornerStep mU b rem) []

private theorem btHornerMod_foldl_eq (M : Nat) (_hM : 0 < M) :
    ∀ (bs init : Word), init.length < M →
      (bs.foldl (fun rem b => btHornerStep (List.replicate M true) b rem) init).length =
        (init.length * 2 ^ bs.length + btWordToNat bs) % M := by
  intro bs
  induction bs with
  | nil =>
      intro init hi
      simp [btWordToNat, Nat.mod_eq_of_lt hi]
  | cons b bs ih =>
      intro init hi
      simp only [List.foldl_cons, btWordToNat, List.length_cons, Nat.pow_succ']
      rw [btWordToNat_foldl_shift (2 * 0 + if b then 1 else 0) bs, Nat.mul_zero, Nat.zero_add]
      have hstep_lt : (btHornerStep (List.replicate M true) b init).length < M := by
        dsimp only [btHornerStep]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          split_ifs with hle
          · rw [dropUnary_eq, List.length_drop, List.length_replicate, List.length_append]
            rw [unaryLe_eq, List.length_replicate, decide_eq_true_eq, List.length_append] at hle
            omega
          · rw [unaryLe_eq, List.length_replicate, decide_eq_true_eq, List.length_append] at hle
            rw [List.length_append]; omega
        · simp only [↓reduceIte]
          split_ifs with hle
          · rw [dropUnary_eq, List.length_drop, List.length_replicate, List.length_cons, List.length_append]
            rw [unaryLe_eq, List.length_replicate, decide_eq_true_eq, List.length_cons, List.length_append] at hle
            omega
          · rw [unaryLe_eq, List.length_replicate, decide_eq_true_eq, List.length_cons, List.length_append] at hle
            rw [List.length_cons, List.length_append]; omega
      have hstep_eq : (btHornerStep (List.replicate M true) b init).length =
          (2 * init.length + if b then 1 else 0) % M := by
        dsimp only [btHornerStep]
        have hdbl_lt : (if b then true :: (init ++ init) else init ++ init).length < 2 * M := by
          cases b <;> simp <;> omega
        have hdbl_len : (if b then true :: (init ++ init) else init ++ init).length =
            2 * init.length + if b then 1 else 0 := by
          cases b <;> simp <;> omega
        by_cases hle : unaryLe (List.replicate M true)
            (if b then true :: (init ++ init) else init ++ init) = true
        · simp only [hle, ↓reduceIte]
          rw [dropUnary_eq, List.length_drop, List.length_replicate, hdbl_len]
          rw [unaryLe_eq, List.length_replicate, decide_eq_true_eq, hdbl_len] at hle
          have hlt' : (2 * init.length + if b then 1 else 0) - M < M := by omega
          have heq : 2 * init.length + (if b then 1 else 0) =
              ((2 * init.length + if b then 1 else 0) - M) + M := by omega
          conv_rhs => rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt']
        · simp only [hle, Bool.false_eq_true, ↓reduceIte]
          rw [hdbl_len]
          rw [unaryLe_eq, List.length_replicate, decide_eq_true_eq, hdbl_len] at hle
          exact (Nat.mod_eq_of_lt (by omega)).symm
      rw [ih _ hstep_lt, hstep_eq]
      have hmod_left : ((2 * init.length + if b then 1 else 0) % M) * 2 ^ bs.length % M =
          (2 * init.length + if b then 1 else 0) * 2 ^ bs.length % M :=
        Nat.ModEq.mul_right (2 ^ bs.length) (Nat.mod_modEq _ M)
      calc (((2 * init.length + if b then 1 else 0) % M) * 2 ^ bs.length + btWordToNat bs) % M
          = (((2 * init.length + if b then 1 else 0) % M) * 2 ^ bs.length % M +
              btWordToNat bs % M) % M := Nat.add_mod _ _ _
        _ = ((2 * init.length + if b then 1 else 0) * 2 ^ bs.length % M +
              btWordToNat bs % M) % M := by rw [hmod_left]
        _ = ((2 * init.length + if b then 1 else 0) * 2 ^ bs.length + btWordToNat bs) % M :=
              (Nat.add_mod _ _ _).symm
        _ = (init.length * (2 * 2 ^ bs.length) +
              ((if b then 1 else 0) * 2 ^ bs.length + btWordToNat bs)) % M := by ring_nf

/-- Length of `btHornerMod (List.replicate M true) bs` equals `btWordToNat bs % M`. -/
theorem btHornerMod_length {M : Nat} (hM : 0 < M) (bs : Word) :
    (btHornerMod (List.replicate M true) bs).length = btWordToNat bs % M := by
  have h := btHornerMod_foldl_eq M hM bs [] hM
  simpa [btHornerMod] using h

private theorem core_btHornerMod {mFn bsFn : Word → Word}
    (hm : CorePolyTimeFn mFn) (hbs : CorePolyTimeFn bsFn)
    (hm_pos : ∀ u : Word, 0 < (mFn u).length) :
    CorePolyTimeFn fun u => btHornerMod (mFn u) (bsFn u) := by
  rcases hm with ⟨wm⟩
  have hm' : CorePolyTimeFn mFn := ⟨wm⟩
  have hstep : CorePolyTimeFn fun p =>
      btHornerStep (mFn (sndWord (sndWord p))) ((fstWord p).headD false)
        (fstWord (sndWord p)) := by
    have hb := core_eqBit (core_takeUnary (core_const [true]) core_fst) (core_const [true])
    have hrem := core_fst_of core_snd
    have hmU := core_comp hm' (core_snd_of core_snd)
    have hrem2 := core_append hrem hrem
    have hdbl := core_iteBool hb (core_consBit_of hrem2 true) hrem2
    have hres := core_iteBool (core_unaryLe hmU hdbl) (core_dropUnary hmU hdbl) hdbl
    refine hres.of_eq fun p => ?_
    have hbit : (decide (takeUnary [true] (fstWord p) = [true]) = true) ↔
        ((fstWord p).headD false = true) := by
      cases hw : fstWord p with
      | nil => simp [takeUnary_eq]
      | cons hd tl =>
          cases hd <;> simp [takeUnary_eq]
    by_cases h1 : decide (takeUnary [true] (fstWord p) = [true]) = true
    · have h1' : (fstWord p).headD false = true := hbit.mp h1
      dsimp only [btHornerStep]
      simp only [h1, h1', ↓reduceIte]
    · have h1' : (fstWord p).headD false = false := by
        cases hhd : (fstWord p).headD false
        · rfl
        · exact absurd (hbit.mpr hhd) h1
      dsimp only [btHornerStep]
      simp only [h1, h1', Bool.false_eq_true, ↓reduceIte]
  have hfold := core_loopBits_bounded (stepFn := fun b acc u => btHornerStep (mFn u) b acc)
    hbs (core_const []) hstep
    (fun u rem => rem.length < (mFn u).length) wm.coeff wm.deg
    (fun u => hm_pos u)
    (fun u b acc hlt => by
      have hbd : acc.length ≤ wm.coeff * (u.length + 1) ^ wm.deg :=
        (Nat.le_of_lt hlt).trans (wm.toPolyWitness.len_le u)
      refine ⟨hbd, ?_⟩
      dsimp only [btHornerStep]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs with hle
        · rw [dropUnary_eq, List.length_drop, List.length_append]
          rw [unaryLe_eq, decide_eq_true_eq, List.length_append] at hle
          omega
        · rw [unaryLe_eq, decide_eq_true_eq, List.length_append] at hle
          rw [List.length_append]; omega
      · simp only [↓reduceIte]
        split_ifs with hle
        · rw [dropUnary_eq, List.length_drop, List.length_cons, List.length_append]
          rw [unaryLe_eq, decide_eq_true_eq, List.length_cons, List.length_append] at hle
          omega
        · rw [unaryLe_eq, decide_eq_true_eq, List.length_cons, List.length_append] at hle
          rw [List.length_cons, List.length_append]; omega)
  exact hfold.of_eq fun _ => rfl

/-- Splitting `m + k`-bit word filter counts by `m`-bit prefix and `k`-bit suffix. -/
theorem wordsOfLen_filter_split (m k : Nat) (Q : Word → Word → Bool) :
    ((wordsOfLen (m + k)).filter fun w => Q (w.take m) (w.drop m)).length =
      ((wordsOfLen m).map fun u => ((wordsOfLen k).filter fun v => Q u v).length).sum := by
  rw [wordsOfLen_add_eq_flatMap, List.filter_flatMap, List.length_flatMap]
  refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
  have hum : u.length = m := (mem_wordsOfLen_iff m u).mp hu
  simp only [Function.comp_def, List.filter_map, List.length_map]
  refine congrArg List.length (List.filter_congr fun v _ => ?_)
  simp [List.take_left' hum, List.drop_left' hum]

/-- Filter count on `n`-bit words depending only on an `m`-bit prefix. -/
theorem wordsOfLen_filter_take (n m : Nat) (hm : m ≤ n) (Q : Word → Bool) :
    ((wordsOfLen n).filter fun w => Q (w.take m)).length =
      ((wordsOfLen m).filter Q).length * 2 ^ (n - m) := by
  have hn : n = m + (n - m) := by omega
  conv_lhs => rw [hn, wordsOfLen_filter_split m (n - m) (fun u _ => Q u)]
  have hmap : ((wordsOfLen m).map fun u => ((wordsOfLen (n - m)).filter fun _ => Q u).length) =
      (wordsOfLen m).map fun u => if Q u then 2 ^ (n - m) else 0 := by
    refine List.map_congr_left fun u _ => ?_
    cases hqu : Q u
    · simp
    · simp [wordsOfLen_length]
  rw [hmap]
  clear hm hn hmap
  induction wordsOfLen m with
  | nil => simp
  | cons u us ih =>
      cases hqu : Q u
      · simp [hqu, ih]
      · simp [hqu, ih, Nat.succ_mul]; ring

/-- Left-associative `pairWord` fold packing a list of words into a single message word. -/
def btPackWordsFold : List Word → Word → Word
  | [], acc => acc
  | w :: ws, acc => btPackWordsFold ws (pairWord w acc)

/-- Injectivity of `btPackWordsFold` for equal-length word lists. -/
theorem btPackWordsFold_inj :
    ∀ {ws₁ ws₂ : List Word} {acc₁ acc₂ : Word},
      ws₁.length = ws₂.length →
      btPackWordsFold ws₁ acc₁ = btPackWordsFold ws₂ acc₂ →
      ws₁ = ws₂ ∧ acc₁ = acc₂
  | [], [], _, _, _, heq => ⟨rfl, heq⟩
  | _ :: ws₁, _ :: ws₂, _, _, hlen, heq => by
      have hlen' : ws₁.length = ws₂.length := by simpa using hlen
      have ih := btPackWordsFold_inj hlen' heq
      have hp1 := congrArg fstWord ih.2
      have hp2 := congrArg sndWord ih.2
      simp only [fstWord_pairWord, sndWord_pairWord] at hp1 hp2
      exact ⟨by rw [hp1, ih.1], hp2⟩

private def btMatrixQuery (queryAt : Word → Word) (D : PTimeSampler)
    (cD kD : Nat) (x r jStarU seedLenU s : Word) (rowU colU : Word) : Word :=
  let dU := List.replicate (cD * (x.length + 1) ^ kD) true
  let seed := takeUnary seedLenU s
  if rowU = jStarU then queryAt (pairWord (pairWord x r) colU)
  else D.samp (pairWord dU seed)

private theorem core_btMatrixQuery (queryAt : Word → Word) (hq : BMPolyTimeFn queryAt)
    (D : PTimeSampler) (cD kD : Nat)
    {xFn rFn jStarFn seedLenFn sFn rowFn colFn : Word → Word}
    (hx : CorePolyTimeFn xFn) (hr : CorePolyTimeFn rFn) (hj : CorePolyTimeFn jStarFn)
    (hsLen : CorePolyTimeFn seedLenFn) (hs : CorePolyTimeFn sFn)
    (hrow : CorePolyTimeFn rowFn) (hcol : CorePolyTimeFn colFn) :
    CorePolyTimeFn fun u =>
      btMatrixQuery queryAt D cD kD (xFn u) (rFn u) (jStarFn u) (seedLenFn u) (sFn u)
        (rowFn u) (colFn u) := by
  have hqCore := (corePolyTimeFn_iff_bmPolyTimeFn queryAt).mpr hq
  have hdCore := (corePolyTimeFn_iff_bmPolyTimeFn D.samp).mpr D.sampPoly
  have hdU := core_polyUnary cD kD hx
  have hseed := core_takeUnary hsLen hs
  have hplanted := core_comp hqCore (core_pair (core_pair hx hr) hcol)
  have hdecoy := core_comp hdCore (core_pair hdU hseed)
  exact (core_iteBool (core_eqBit hrow hj) hplanted hdecoy).of_eq fun u => by
    dsimp only [btMatrixQuery]
    by_cases h : rowFn u = jStarFn u <;> simp [h]

private theorem core_polyUnary1 (c : Nat) {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn fun u => List.replicate (c * ((f u).length + 1)) true :=
  (core_polyUnary c 1 hf).of_eq fun _ => by simp

private def btMatrixEntry (queryAt : Word → Word) (D : PTimeSampler)
    (cQ kQ cR kR cD kD cM kM : Nat) (u kW remS : Word) : Word :=
  let x := fstWord (fstWord u)
  let adv0 := sndWord (fstWord u)
  let seedLenU := fstWord adv0
  let rho := sndWord u
  let rU := List.replicate (cR * (x.length + 1) ^ kR) true
  let jLenU := List.replicate ((100 * cM + kM) * (x.length + 1)) true
  let qU := List.replicate (cQ * (x.length + 1) ^ kQ) true
  let mU := List.replicate (cM * (x.length + 1) ^ kM) true
  let r := takeUnary rU rho
  let afterR := dropUnary rU rho
  let jBits := takeUnary jLenU afterR
  let jStarU := btHornerMod mU jBits
  let dm := btUnaryDivMod qU kW
  btMatrixQuery queryAt D cD kD x r jStarU seedLenU remS (fstWord dm) (sndWord dm)

private theorem core_btMatrixEntry (queryAt : Word → Word) (hq : BMPolyTimeFn queryAt)
    (D : PTimeSampler) (cQ kQ cR kR cD kD cM kM : Nat) (hcM : 0 < cM) :
    CorePolyTimeFn fun p =>
      btMatrixEntry queryAt D cQ kQ cR kR cD kD cM kM
        (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p)) := by
  have hu := core_fst
  have hx := core_fst_of (core_fst_of hu)
  have hadv0 := core_snd_of (core_fst_of hu)
  have hseedLen := core_fst_of hadv0
  have hrho := core_snd_of hu
  have hkW := core_fst_of core_snd
  have hremS := core_snd_of core_snd
  have hrU := core_polyUnary cR kR hx
  have hjLenU := core_polyUnary1 (100 * cM + kM) hx
  have hqU := core_polyUnary cQ kQ hx
  have hmU := core_polyUnary cM kM hx
  have hr := core_takeUnary hrU hrho
  have hafterR := core_dropUnary hrU hrho
  have hjBits := core_takeUnary hjLenU hafterR
  have hm_pos : ∀ p : Word,
      0 < (List.replicate (cM * ((fstWord (fstWord (fstWord p))).length + 1) ^ kM) true).length :=
    fun p => by rw [List.length_replicate]; exact Nat.mul_pos hcM (Nat.one_le_pow _ _ (Nat.succ_pos _))
  have hjStar := core_btHornerMod hmU hjBits hm_pos
  have hdm := core_btUnaryDivMod hqU hkW
  exact (core_btMatrixQuery queryAt hq D cD kD hx hr hjStar hseedLen hremS
    (core_fst_of hdm) (core_snd_of hdm)).of_eq fun _ => rfl

private theorem btMatrixEntry_len_poly (queryAt : Word → Word) (hq : BMPolyTimeFn queryAt)
    (D : PTimeSampler) (cQ kQ cR kR cD kD cM kM : Nat) (hcM : 0 < cM) :
    ∃ (M_qy K_qy : Nat), ∀ (u : Word) (k : Nat) (remS : Word),
      k ≤ cM * cQ * (u.length + 1) ^ (kM + kQ) → remS.length ≤ u.length →
      (btMatrixEntry queryAt D cQ kQ cR kR cD kD cM kM u (List.replicate k true) remS).length ≤
        M_qy * (u.length + 1) ^ K_qy := by
  obtain ⟨wqy⟩ := core_btMatrixEntry queryAt hq D cQ kQ cR kR cD kD cM kM hcM
  let K0 := max (kM + kQ) 1
  let B0 := 4 * cM * cQ + 7
  refine ⟨wqy.coeff * B0 ^ wqy.deg, K0 * wqy.deg, fun u k remS hk hrem => ?_⟩
  let p := pairWord u (pairWord (List.replicate k true) remS)
  have h1 : 1 ≤ (u.length + 1) ^ K0 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hlin : u.length + 1 ≤ (u.length + 1) ^ K0 :=
    Nat.le_self_pow (by omega : K0 ≠ 0) _
  have hkp : k ≤ cM * cQ * (u.length + 1) ^ K0 :=
    hk.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
  have hp_bd : p.length + 1 ≤ B0 * (u.length + 1) ^ K0 := by
    dsimp only [p, B0]
    rw [pairWord_length, pairWord_length, List.length_replicate]
    calc 2 * u.length + (2 * k + remS.length + 1) + 2
        ≤ 3 * u.length + 2 * k + 3 := by omega
      _ ≤ 3 * (u.length + 1) ^ K0 + 2 * (cM * cQ * (u.length + 1) ^ K0) + 3 * (u.length + 1) ^ K0 := by
            have h3 : 3 ≤ 3 * (u.length + 1) ^ K0 := by linarith
            linarith
      _ ≤ (4 * cM * cQ + 7) * (u.length + 1) ^ K0 := by nlinarith
  have hw := wqy.toPolyWitness.len_le p
  simp only [p, fstWord_pairWord, sndWord_pairWord] at hw
  calc (btMatrixEntry queryAt D cQ kQ cR kR cD kD cM kM u (List.replicate k true) remS).length
      ≤ wqy.coeff * (p.length + 1) ^ wqy.deg := hw
    _ ≤ wqy.coeff * (B0 * (u.length + 1) ^ K0) ^ wqy.deg :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp_bd _)
    _ = wqy.coeff * B0 ^ wqy.deg * (u.length + 1) ^ (K0 * wqy.deg) := by
        rw [Nat.mul_pow, ← Nat.pow_mul]; ring

private def btMatrixMsgStep (queryAt : Word → Word) (D : PTimeSampler)
    (cQ kQ cR kR cD kD cM kM : Nat) (u kW st : Word) : Word :=
  let adv0 := sndWord (fstWord u)
  let seedLenU := fstWord adv0
  let remS := fstWord st
  let acc := sndWord st
  let qy := btMatrixEntry queryAt D cQ kQ cR kR cD kD cM kM u kW remS
  pairWord (dropUnary seedLenU remS) (pairWord qy acc)

private theorem core_btMatrixMsgStep (queryAt : Word → Word) (hq : BMPolyTimeFn queryAt)
    (D : PTimeSampler) (cQ kQ cR kR cD kD cM kM : Nat) (hcM : 0 < cM) :
    CorePolyTimeFn fun p =>
      btMatrixMsgStep queryAt D cQ kQ cR kR cD kD cM kM
        (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p)) := by
  have hu := core_fst
  have hseedLen := core_fst_of (core_snd_of (core_fst_of hu))
  have hkW := core_fst_of core_snd
  have hst := core_snd_of core_snd
  have hremS := core_fst_of hst
  have hacc := core_snd_of hst
  have hcentry := core_btMatrixEntry queryAt hq D cQ kQ cR kR cD kD cM kM hcM
  have hqy := core_comp hcentry (core_pair hu (core_pair hkW hremS))
  exact (core_pair (core_dropUnary hseedLen hremS) (core_pair hqy hacc)).of_eq fun p => by
    simp only [btMatrixMsgStep, fstWord_pairWord, sndWord_pairWord]

/-- Matrix message generator for private-coin `IP[2]` simulation of non-adaptive reductions. -/
def btMatrixMsg (queryAt : Word → Word) (D : PTimeSampler)
    (cQ kQ cR kR cD kD cM kM : Nat) (u : Word) : Word :=
  let x := fstWord (fstWord u)
  let rho := sndWord u
  let rU := List.replicate (cR * (x.length + 1) ^ kR) true
  let jLenU := List.replicate ((100 * cM + kM) * (x.length + 1)) true
  let initS := dropUnary jLenU (dropUnary rU rho)
  let mqU := List.replicate (cM * cQ * (x.length + 1) ^ (kM + kQ)) true
  sndWord ((List.range mqU.length).foldl
    (fun st k => btMatrixMsgStep queryAt D cQ kQ cR kR cD kD cM kM u (List.replicate k true) st)
    (pairWord initS []))

/-- Polynomial-time computability of `btMatrixMsg`. -/
theorem bmp_btMatrixMsg (queryAt : Word → Word) (hq : BMPolyTimeFn queryAt)
    (D : PTimeSampler) (cQ kQ cR kR cD kD cM kM : Nat) (hcM : 0 < cM) :
    BMPolyTimeFn (btMatrixMsg queryAt D cQ kQ cR kR cD kD cM kM) := by
  have hx := core_fst_of core_fst
  have hrho := core_snd
  have hrU := core_polyUnary cR kR hx
  have hjLenU := core_polyUnary1 (100 * cM + kM) hx
  have hinitS := core_dropUnary hjLenU (core_dropUnary hrU hrho)
  have hinit := core_pair hinitS (core_const [])
  have hbud := core_polyUnary (cM * cQ) (kM + kQ) hx
  have hstep := core_btMatrixMsgStep queryAt hq D cQ kQ cR kR cD kD cM kM hcM
  obtain ⟨M_qy, K_qy, hqy_bd⟩ := btMatrixEntry_len_poly queryAt hq D cQ kQ cR kR cD kD cM kM hcM
  let C_tot := 2 + cM * cQ * (2 * M_qy + 1) + 1
  let D_tot := max (kM + kQ + K_qy) 1
  let Inv (u : Word) (k : Nat) (st : Word) : Prop :=
    ∃ remS acc : Word, st = pairWord remS acc ∧ k ≤ cM * cQ * ((fstWord (fstWord u)).length + 1) ^ (kM + kQ) ∧
      remS.length ≤ u.length ∧ acc.length ≤ k * (2 * M_qy * (u.length + 1) ^ K_qy + 1)
  have hfold := core_boundedIndexFold
    (budgetFn := fun u => List.replicate (cM * cQ * ((fstWord (fstWord u)).length + 1) ^ (kM + kQ)) true)
    (initFn := fun u => pairWord (dropUnary (List.replicate ((100 * cM + kM) * ((fstWord (fstWord u)).length + 1)) true)
      (dropUnary (List.replicate (cR * ((fstWord (fstWord u)).length + 1) ^ kR) true) (sndWord u))) [])
    (stepFn := btMatrixMsgStep queryAt D cQ kQ cR kR cD kD cM kM)
    hbud hinit hstep Inv C_tot D_tot
    (fun u => ⟨_, [], rfl, Nat.zero_le _, by
      rw [dropUnary_eq, dropUnary_eq, List.length_drop, List.length_drop]
      have := sndWord_length_le u; omega, by simp⟩)
    (fun u k st hk ⟨remS, acc, hst, _, hrem, hacc⟩ => by
      subst hst
      rw [List.length_replicate] at hk
      dsimp only [btMatrixMsgStep]
      rw [fstWord_pairWord, sndWord_pairWord, dropUnary_eq]
      have hxlen : (fstWord (fstWord u)).length ≤ u.length :=
        (fstWord_length_le _).trans (fstWord_length_le _)
      have hku : k ≤ cM * cQ * (u.length + 1) ^ (kM + kQ) :=
        hk.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hxlen) _))
      have hlen_qy := hqy_bd u k remS hku hrem
      have hlen_qy2 : 2 * (btMatrixEntry queryAt D cQ kQ cR kR cD kD cM kM u (List.replicate k true) remS).length ≤
          2 * M_qy * (u.length + 1) ^ K_qy := by linarith
      refine ⟨_, _, rfl, hk, by rw [List.length_drop]; omega, ?_⟩
      rw [pairWord_length]
      have : (k + 1) * (2 * M_qy * (u.length + 1) ^ K_qy + 1) =
          k * (2 * M_qy * (u.length + 1) ^ K_qy + 1) + (2 * M_qy * (u.length + 1) ^ K_qy + 1) := by ring
      linarith)
    (fun u k st ⟨remS, acc, hst, hk, hrem, hacc⟩ => by
      subst hst
      have hxlen : (fstWord (fstWord u)).length ≤ u.length :=
        (fstWord_length_le _).trans (fstWord_length_le _)
      have hku : k ≤ cM * cQ * (u.length + 1) ^ (kM + kQ) :=
        hk.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hxlen) _))
      have h1 : 1 ≤ (u.length + 1) ^ D_tot := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hlin : u.length + 1 ≤ (u.length + 1) ^ D_tot :=
        Nat.le_self_pow (by dsimp [D_tot]; omega) _
      have hpow_mq : (u.length + 1) ^ (kM + kQ) ≤ (u.length + 1) ^ D_tot :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (Nat.le_add_right (kM + kQ) K_qy) (le_max_left _ _))
      have hacc_le : acc.length ≤ cM * cQ * (2 * M_qy + 1) * (u.length + 1) ^ D_tot := by
        have h1K : 1 ≤ (u.length + 1) ^ K_qy := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hm1 : 2 * M_qy * (u.length + 1) ^ K_qy + 1 ≤ (2 * M_qy + 1) * (u.length + 1) ^ K_qy := by
          nlinarith
        calc acc.length ≤ (cM * cQ * (u.length + 1) ^ (kM + kQ)) * ((2 * M_qy + 1) * (u.length + 1) ^ K_qy) :=
              Nat.le_trans hacc (Nat.mul_le_mul hku hm1)
          _ = cM * cQ * (2 * M_qy + 1) * (u.length + 1) ^ (kM + kQ + K_qy) := by
              rw [Nat.pow_add]; ring
          _ ≤ cM * cQ * (2 * M_qy + 1) * (u.length + 1) ^ D_tot :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
      rw [pairWord_length]
      calc 2 * remS.length + acc.length + 1
          ≤ 2 * (u.length + 1) ^ D_tot + cM * cQ * (2 * M_qy + 1) * (u.length + 1) ^ D_tot +
              (u.length + 1) ^ D_tot := by omega
        _ = C_tot * (u.length + 1) ^ D_tot := by dsimp only [C_tot]; ring)
  exact (corePolyTimeFn_iff_bmPolyTimeFn _).mp ((core_snd_of hfold).of_eq fun _ => rfl)

/-- Verifier slot validity check against the `NP` verifier `V_L'`. -/
def btVerifValid (V_L' : Word → Word) (cw' kw' : Nat) (qy slot : Word) : Bool :=
  let b := fstWord slot
  let wit := sndWord slot
  decide (b = [true]) &&
    (unaryLe (List.replicate wit.length true) (List.replicate (cw' * (qy.length + 1) ^ kw') true) &&
    decide (V_L' (pairWord qy wit) = [true]))

private theorem core_btVerifValid (V_L' : Word → Word) (hVL : BMPolyTimeFn V_L')
    (cw' kw' : Nat) :
    CorePolyTimeFn fun p => [btVerifValid V_L' cw' kw' (fstWord p) (sndWord p)] := by
  have hqy := core_fst
  have hslot := core_snd
  have hb := core_fst_of hslot
  have hwit := core_snd_of hslot
  have hVLCore := (corePolyTimeFn_iff_bmPolyTimeFn V_L').mpr hVL
  have h1 := core_eqBit hb (core_const [true])
  have h2 := core_unaryLe (core_unaryId hwit) (core_polyUnary cw' kw' hqy)
  have h3 := core_eqBit (core_comp hVLCore (core_pair hqy hwit)) (core_const [true])
  exact (core_andBit h1 (core_andBit h2 h3)).of_eq fun _ => rfl

private def btMatrixVerifStep (queryAt V_L' : Word → Word) (D : PTimeSampler)
    (cQ kQ cR kR cD kD cM kM cw' kw' : Nat) (u kW st : Word) : Word :=
  let x := fstWord (fstWord u)
  let adv0 := sndWord (fstWord u)
  let seedLenU := fstWord adv0
  let rho := fstWord (sndWord u)
  let uMsg := pairWord (fstWord u) rho
  let rU := List.replicate (cR * (x.length + 1) ^ kR) true
  let jLenU := List.replicate ((100 * cM + kM) * (x.length + 1)) true
  let qU := List.replicate (cQ * (x.length + 1) ^ kQ) true
  let mU := List.replicate (cM * (x.length + 1) ^ kM) true
  let jStarU := btHornerMod mU (takeUnary jLenU (dropUnary rU rho))
  let dm := btUnaryDivMod qU kW
  let rowU := fstWord dm
  let leftSt := fstWord st
  let rightSt := sndWord st
  let cntTrueW := fstWord leftSt
  let rowAns := sndWord leftSt
  let remS := fstWord rightSt
  let remW := sndWord rightSt
  let qy := btMatrixEntry queryAt D cQ kQ cR kR cD kD cM kM uMsg kW remS
  let slot := fstWord remW
  let valid := btVerifValid V_L' cw' kw' qy slot
  let cntTrueW' := if valid then true :: cntTrueW else cntTrueW
  let rowAns' := if rowU = jStarU then rowAns ++ [valid] else rowAns
  pairWord (pairWord cntTrueW' rowAns') (pairWord (dropUnary seedLenU remS) (sndWord remW))

private theorem core_btMatrixVerifStep (queryAt V_L' : Word → Word)
    (hq : BMPolyTimeFn queryAt) (hVL : BMPolyTimeFn V_L')
    (D : PTimeSampler) (cQ kQ cR kR cD kD cM kM cw' kw' : Nat) (hcM : 0 < cM) :
    CorePolyTimeFn fun p =>
      btMatrixVerifStep queryAt V_L' D cQ kQ cR kR cD kD cM kM cw' kw'
        (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p)) := by
  have hu := core_fst
  have hx := core_fst_of (core_fst_of hu)
  have hadv0 := core_snd_of (core_fst_of hu)
  have hseedLen := core_fst_of hadv0
  have hrho := core_fst_of (core_snd_of hu)
  have huMsg := core_pair (core_fst_of hu) hrho
  have hkW := core_fst_of core_snd
  have hst := core_snd_of core_snd
  have hleft := core_fst_of hst
  have hright := core_snd_of hst
  have hcnt := core_fst_of hleft
  have hrowAns := core_snd_of hleft
  have hremS := core_fst_of hright
  have hremW := core_snd_of hright
  have hrU := core_polyUnary cR kR hx
  have hjLenU := core_polyUnary1 (100 * cM + kM) hx
  have hqU := core_polyUnary cQ kQ hx
  have hmU := core_polyUnary cM kM hx
  have hm_pos : ∀ p : Word,
      0 < (List.replicate (cM * ((fstWord (fstWord (fstWord p))).length + 1) ^ kM) true).length :=
    fun p => by rw [List.length_replicate]; exact Nat.mul_pos hcM (Nat.one_le_pow _ _ (Nat.succ_pos _))
  have hjStar := core_btHornerMod hmU
    (core_takeUnary hjLenU (core_dropUnary hrU hrho)) hm_pos
  have hdm := core_btUnaryDivMod hqU hkW
  have hrowU := core_fst_of hdm
  have hcentry := core_btMatrixEntry queryAt hq D cQ kQ cR kR cD kD cM kM hcM
  have hqy := core_comp hcentry (core_pair huMsg (core_pair hkW hremS))
  have hslot := core_fst_of hremW
  have hvalidCore := core_btVerifValid V_L' hVL cw' kw'
  have hvalid : CorePolyTimeFn fun p => [btVerifValid V_L' cw' kw'
      (btMatrixEntry queryAt D cQ kQ cR kR cD kD cM kM
        (pairWord (fstWord (fstWord p)) (fstWord (sndWord (fstWord p))))
        (fstWord (sndWord p)) (fstWord (sndWord (sndWord (sndWord p)))))
      (fstWord (sndWord (sndWord (sndWord (sndWord p)))))] :=
    (core_comp hvalidCore (core_pair hqy hslot)).of_eq fun p => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hcnt' := core_iteBool hvalid (core_consBit_of hcnt true) hcnt
  have hrowAns' := core_iteBool (core_eqBit hrowU hjStar) (core_append hrowAns hvalid) hrowAns
  exact (core_pair (core_pair hcnt' hrowAns') (core_pair (core_dropUnary hseedLen hremS) (core_snd_of hremW))).of_eq
    fun p => by
      dsimp only [btMatrixVerifStep]
      simp only [decide_eq_true_eq]

/-- Matrix verifier for private-coin `IP[2]` simulation of non-adaptive reductions. -/
def btMatrixVerif (queryAt decFn V_L' : Word → Word) (D : PTimeSampler)
    (cQ kQ cR kR cD kD cM kM cw' kw' : Nat) (u : Word) : Word :=
  let x := fstWord (fstWord u)
  let adv0 := sndWord (fstWord u)
  let thrU := sndWord adv0
  let rho := fstWord (sndWord u)
  let w := sndWord (sndWord u)
  let rU := List.replicate (cR * (x.length + 1) ^ kR) true
  let jLenU := List.replicate ((100 * cM + kM) * (x.length + 1)) true
  let r := takeUnary rU rho
  let initS := dropUnary jLenU (dropUnary rU rho)
  let mqU := List.replicate (cM * cQ * (x.length + 1) ^ (kM + kQ)) true
  let fin := (List.range mqU.length).foldl
    (fun st k => btMatrixVerifStep queryAt V_L' D cQ kQ cR kR cD kD cM kM cw' kw' u
      (List.replicate k true) st)
    (pairWord (pairWord [] []) (pairWord initS w))
  let cntTrueW := fstWord (fstWord fin)
  let rowAns := sndWord (fstWord fin)
  [unaryLe thrU cntTrueW && decide (decFn (pairWord (pairWord x r) rowAns) = [true])]

/-- Polynomial-time computability of `btMatrixVerif`. -/
theorem bmp_btMatrixVerif (queryAt decFn V_L' : Word → Word)
    (hq : BMPolyTimeFn queryAt) (hdec : BMPolyTimeFn decFn) (hVL : BMPolyTimeFn V_L')
    (D : PTimeSampler) (cQ kQ cR kR cD kD cM kM cw' kw' : Nat) (hcM : 0 < cM) :
    BMPolyTimeFn (btMatrixVerif queryAt decFn V_L' D cQ kQ cR kR cD kD cM kM cw' kw') := by
  have hx := core_fst_of core_fst
  have hadv0 := core_snd_of core_fst
  have hthr := core_snd_of hadv0
  have hrho := core_fst_of core_snd
  have hw := core_snd_of core_snd
  have hrU := core_polyUnary cR kR hx
  have hjLenU := core_polyUnary1 (100 * cM + kM) hx
  have hr := core_takeUnary hrU hrho
  have hinitS := core_dropUnary hjLenU (core_dropUnary hrU hrho)
  have hinit := core_pair (core_pair (core_const []) (core_const [])) (core_pair hinitS hw)
  have hbud := core_polyUnary (cM * cQ) (kM + kQ) hx
  have hstep := core_btMatrixVerifStep queryAt V_L' hq hVL D cQ kQ cR kR cD kD cM kM cw' kw' hcM
  let Inv (u : Word) (k : Nat) (st : Word) : Prop :=
    ∃ cntTrueW rowAns remS remW : Word,
      st = pairWord (pairWord cntTrueW rowAns) (pairWord remS remW) ∧
      k ≤ cM * cQ * ((fstWord (fstWord u)).length + 1) ^ (kM + kQ) ∧
      cntTrueW.length ≤ k ∧ rowAns.length ≤ k ∧ remS.length ≤ u.length ∧ remW.length ≤ u.length
  have hfold := core_boundedIndexFold
    (budgetFn := fun u => List.replicate (cM * cQ * ((fstWord (fstWord u)).length + 1) ^ (kM + kQ)) true)
    (initFn := fun u => pairWord (pairWord [] [])
      (pairWord (dropUnary (List.replicate ((100 * cM + kM) * ((fstWord (fstWord u)).length + 1)) true)
        (dropUnary (List.replicate (cR * ((fstWord (fstWord u)).length + 1) ^ kR) true)
          (fstWord (sndWord u))))
        (sndWord (sndWord u))))
    (stepFn := btMatrixVerifStep queryAt V_L' D cQ kQ cR kR cD kD cM kM cw' kw')
    hbud hinit hstep Inv (6 * cM * cQ + 7) (max (kM + kQ) 1)
    (fun u => ⟨[], [], _, sndWord (sndWord u), rfl, Nat.zero_le _, by simp, by simp,
      by rw [dropUnary_eq, dropUnary_eq, List.length_drop, List.length_drop]
         have := (fstWord_length_le (sndWord u)).trans (sndWord_length_le u); omega,
      (sndWord_length_le (sndWord u)).trans (sndWord_length_le u)⟩)
    (fun u k st hk ⟨cntTrueW, rowAns, remS, remW, hst, _, hc, hra, hremS, hremW⟩ => by
      subst hst
      rw [List.length_replicate] at hk
      dsimp only [btMatrixVerifStep]
      rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
      simp only [dropUnary_eq]
      refine ⟨_, _, _, _, rfl, hk, ?_, ?_, by rw [List.length_drop]; omega,
        (sndWord_length_le remW).trans hremW⟩
      · split_ifs <;> simp <;> omega
      · split_ifs <;> simp <;> omega)
    (fun u k st ⟨cntTrueW, rowAns, remS, remW, hst, hk, hc, hra, hremS, hremW⟩ => by
      subst hst
      have hxlen : (fstWord (fstWord u)).length ≤ u.length :=
        (fstWord_length_le _).trans (fstWord_length_le _)
      have hku : k ≤ cM * cQ * (u.length + 1) ^ (kM + kQ) :=
        hk.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hxlen) _))
      have hpow : (u.length + 1) ^ (kM + kQ) ≤ (u.length + 1) ^ max (kM + kQ) 1 :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
      have h1 : 1 ≤ (u.length + 1) ^ max (kM + kQ) 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hlin : u.length + 1 ≤ (u.length + 1) ^ max (kM + kQ) 1 :=
        Nat.le_self_pow (by omega) _
      have hkm : k ≤ cM * cQ * (u.length + 1) ^ max (kM + kQ) 1 :=
        hku.trans (Nat.mul_le_mul_left _ hpow)
      rw [pairWord_length, pairWord_length, pairWord_length]
      calc 2 * (2 * cntTrueW.length + rowAns.length + 1) + (2 * remS.length + remW.length + 1) + 1
          ≤ 6 * k + 3 * u.length + 4 := by omega
        _ ≤ 6 * (cM * cQ * (u.length + 1) ^ max (kM + kQ) 1) +
              3 * (u.length + 1) ^ max (kM + kQ) 1 + 4 * (u.length + 1) ^ max (kM + kQ) 1 := by
            omega
        _ = (6 * cM * cQ + 7) * (u.length + 1) ^ max (kM + kQ) 1 := by ring)
  have hdecCore := (corePolyTimeFn_iff_bmPolyTimeFn decFn).mpr hdec
  have hchk1 := core_unaryLe hthr (core_fst_of (core_fst_of hfold))
  have hchk2 := core_eqBit (core_comp hdecCore (core_pair (core_pair hx hr) (core_snd_of (core_fst_of hfold))))
    (core_const [true])
  exact (corePolyTimeFn_iff_bmPolyTimeFn _).mp
    ((core_andBit hchk1 hchk2).of_eq fun _ => rfl)

/-- Pointwise implication preserves filtered list length. -/
theorem bt_filter_length_mono {α : Type} (xs : List α) {p q : α → Bool}
    (hpq : ∀ x ∈ xs, p x = true → q x = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have ih' := ih fun y hy => hpq y (List.mem_cons_of_mem _ hy)
      simp only [List.filter_cons]
      by_cases hp : p x = true
      · have hq := hpq x List.mem_cons_self hp
        simp [hp, hq]; omega
      · by_cases hq : q x = true <;> simp [hp, hq] <;> omega

private def btFlipDec (decFn : Word → Word) (z : Word) : Word :=
  [!(decide (decFn z = [true]))]

private theorem bmp_btFlipDec (decFn : Word → Word) (hdec : BMPolyTimeFn decFn) :
    BMPolyTimeFn (btFlipDec decFn) :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mp
    (core_notBit (core_eqBit ((corePolyTimeFn_iff_bmPolyTimeFn decFn).mpr hdec) (core_const [true])))

/-- `OneQueryBBReduction` is closed under complementing the target language `L`. -/
theorem oneQuery_neg {L L' : Word → Bool} {D : PTimeSampler}
    (h1 : OneQueryBBReduction L L' D) :
    OneQueryBBReduction (fun x => !(L x)) L' D := by
  rcases h1 with ⟨queryAt, decFn, cR, kR, cD, kD, cErr, kErr, hcErr, hq, hd, hlen, hspec⟩
  refine ⟨queryAt, btFlipDec decFn, cR, kR, cD, kD, cErr, kErr, hcErr, hq,
    bmp_btFlipDec decFn hd, hlen, fun x O hO => ?_⟩
  refine (hspec x O hO).trans (Nat.mul_le_mul_left 3 (bt_filter_length_mono _ fun r _ hr => ?_))
  have hdec := decide_eq_true_eq.mp hr
  refine decide_eq_true ?_
  dsimp only [btFlipDec]
  cases hLx : L x <;> simp [hLx] at hdec ⊢ <;> simp [hdec]

/-- `JointQuasiUniformBBReduction` is closed under complementing the target language `L`. -/
theorem jointQuasiUniform_neg {L L' : Word → Bool} {D : PTimeSampler}
    (hJ : JointQuasiUniformBBReduction L L' D) :
    JointQuasiUniformBBReduction (fun x => !(L x)) L' D := by
  rcases hJ with ⟨queryAt, decFn, cQ, kQ, cR, kR, cD, kD, cErr, kErr, cB, kB,
    hcQ, hcErr, hcB, hq, hd, hlen, hjoint, hspec⟩
  refine ⟨queryAt, btFlipDec decFn, cQ, kQ, cR, kR, cD, kD, cErr, kErr, cB, kB,
    hcQ, hcErr, hcB, hq, bmp_btFlipDec decFn hd, hlen, hjoint, fun x O hO => ?_⟩
  refine (hspec x O hO).trans (Nat.mul_le_mul_left 3 (bt_filter_length_mono _ fun r _ hr => ?_))
  have hdec := decide_eq_true_eq.mp hr
  refine decide_eq_true ?_
  dsimp only [btFlipDec]
  cases hLx : L x <;> simp [hLx] at hdec ⊢ <;> simp [hdec]

private theorem btHornerMod_allTrue (mU bs : Word) :
    ∀ x ∈ btHornerMod mU bs, x = true := by
  have hgen : ∀ (ws acc : Word), (∀ x ∈ acc, x = true) →
      ∀ x ∈ ws.foldl (fun rem b => btHornerStep mU b rem) acc, x = true := by
    intro ws
    induction ws with
    | nil => intro acc ha; exact ha
    | cons b bs ih =>
        intro acc ha
        apply ih
        intro x hx
        dsimp only [btHornerStep] at hx
        cases hb : b
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hx
          split_ifs at hx with hle
          · rw [dropUnary_eq] at hx
            rcases List.mem_append.mp (List.mem_of_mem_drop hx) with h | h <;> exact ha _ h
          · rcases List.mem_append.mp hx with h | h <;> exact ha _ h
        · simp only [hb, ↓reduceIte] at hx
          split_ifs at hx with hle
          · rw [dropUnary_eq] at hx
            rcases List.mem_cons.mp (List.mem_of_mem_drop hx) with rfl | h
            · rfl
            · rcases List.mem_append.mp h with h1 | h1 <;> exact ha _ h1
          · rcases List.mem_cons.mp hx with rfl | h
            · rfl
            · rcases List.mem_append.mp h with h1 | h1 <;> exact ha _ h1
  exact hgen bs [] (fun _ hx => by cases hx)

private theorem btHornerMod_eq_replicate {M : Nat} (hM : 0 < M) (bs : Word) :
    btHornerMod (List.replicate M true) bs = List.replicate (btWordToNat bs % M) true := by
  have hall := btHornerMod_allTrue (List.replicate M true) bs
  rw [bt_eq_replicate_of_allTrue hall, btHornerMod_length hM bs]

/-- Extracts the `k`-th `seedLen`-bit seed slice from tape `S`. -/
def btSeedAt (seedLen : Nat) (S : Word) (k : Nat) : Word :=
  (S.drop (k * seedLen)).take seedLen

/-- Samples a length-`q` row of `D`-instances from a `q * seedLen`-bit seed block. -/
def btRowFromSeeds (D : PTimeSampler) (d seedLen q : Nat) (S_row : Word) : List Word :=
  (List.range q).map fun i => D.sample d (btSeedAt seedLen S_row i)

/-- Builds an `M × q` all-`D` matrix from an `M * q * seedLen`-bit seed tape `S`. -/
def btAllDRows (D : PTimeSampler) (d M q seedLen : Nat) (S : Word) : List (List Word) :=
  (List.range M).map fun j => btRowFromSeeds D d seedLen q (S.drop (j * (q * seedLen)))

/-- Emits the `q`-query tuple `(queryAt x r 0, ..., queryAt x r (q - 1))`. -/
def btQTuple (queryAt : Word → Word) (x r : Word) (q : Nat) : List Word :=
  (List.range q).map fun i => queryAt (pairWord (pairWord x r) (List.replicate i true))

/-- Replaces row `jStar` of matrix `mat` with `row`. -/
def btRowSet (mat : List (List Word)) (jStar : Nat) (row : List Word) : List (List Word) :=
  (List.range mat.length).map fun j => if j = jStar then row else mat.getD j []

/-- Looks up linear index `k` (row `k / q`, column `k % q`) in matrix `mat`. -/
def btMatGet (mat : List (List Word)) (q k : Nat) : Word :=
  (mat.getD (k / q) []).getD (k % q) []

/-- Flattens `mat` into its row-major length-`mat.length * q` entry list. -/
def btMatFlatList (mat : List (List Word)) (q : Nat) : List Word :=
  (List.range (mat.length * q)).map (btMatGet mat q)

/-- Counts entries `y` in `btMatFlatList mat q` satisfying `L' y = true`. -/
def btMatNTrue (L' : Word → Bool) (q : Nat) (mat : List (List Word)) : Nat :=
  ((btMatFlatList mat q).filter L').length

/-- Number of rows in `btAllDRows` equals `M`. -/
theorem btAllDRows_length (D : PTimeSampler) (d M q seedLen : Nat) (S : Word) :
    (btAllDRows D d M q seedLen S).length = M := by
  simp [btAllDRows]

/-- `btRowSet` preserves the number of rows in `mat`. -/
theorem btRowSet_length (mat : List (List Word)) (jStar : Nat) (row : List Word) :
    (btRowSet mat jStar row).length = mat.length := by
  simp [btRowSet]

/-- Linear lookup in `btAllDRows` equals `D.sample d` on the `k`-th seed slice. -/
theorem btMatGet_allDRows (D : PTimeSampler) (d M q seedLen : Nat) (S : Word)
    {k : Nat} (hk : k < M * q) :
    btMatGet (btAllDRows D d M q seedLen S) q k = D.sample d (btSeedAt seedLen S k) := by
  have hq : 0 < q := Nat.pos_of_ne_zero fun hq0 => by simp [hq0] at hk
  have hkj : k / q < M := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hki : k % q < q := Nat.mod_lt k hq
  dsimp only [btMatGet, btAllDRows, btRowFromSeeds]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hkj,
    Option.map_some, Option.getD_some, List.getElem?_range hki]
  dsimp only [btSeedAt]
  rw [List.drop_drop, show k / q * (q * seedLen) + k % q * seedLen =
    (q * (k / q) + k % q) * seedLen by ring, Nat.div_add_mod]

/-- Linear lookup in `btRowSet mat jStar row`. -/
theorem btMatGet_rowSet (mat : List (List Word)) (jStar : Nat) (row : List Word)
    {q k : Nat} (hk : k < mat.length * q) :
    btMatGet (btRowSet mat jStar row) q k =
      if k / q = jStar then row.getD (k % q) [] else btMatGet mat q k := by
  have hq : 0 < q := Nat.pos_of_ne_zero fun hq0 => by simp [hq0] at hk
  have hkj : k / q < mat.length := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  dsimp only [btMatGet, btRowSet]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hkj,
    Option.map_some, Option.getD_some]
  split_ifs <;> rfl

/-- Linear lookup in the hybrid matrix replacing row `jStar` with `btQTuple`. -/
theorem btMatGet_btMatrix (queryAt : Word → Word) (D : PTimeSampler)
    (d M q seedLen : Nat) (x r : Word) (jStar : Nat) (S : Word) {k : Nat} (hk : k < M * q) :
    btMatGet (btRowSet (btAllDRows D d M q seedLen S) jStar (btQTuple queryAt x r q)) q k =
      if k / q = jStar then queryAt (pairWord (pairWord x r) (List.replicate (k % q) true))
      else D.sample d (btSeedAt seedLen S k) := by
  have hq : 0 < q := Nat.pos_of_ne_zero fun hq0 => by simp [hq0] at hk
  have hk' : k < (btAllDRows D d M q seedLen S).length * q := by
    rwa [btAllDRows_length]
  rw [btMatGet_rowSet _ _ _ hk', btMatGet_allDRows D d M q seedLen S hk]
  split_ifs with hj
  · dsimp only [btQTuple]
    have hki : k % q < q := Nat.mod_lt k hq
    simp [List.getD_eq_getElem?_getD, List.getElem?_range hki]
  · rfl

private theorem btPackWordsFold_append_singleton (ws : List Word) (x init : Word) :
    btPackWordsFold (ws ++ [x]) init = pairWord x (btPackWordsFold ws init) := by
  induction ws generalizing init with
  | nil => simp [btPackWordsFold]
  | cons w ws ih => simp [btPackWordsFold, ih]

private theorem btPackWordsFold_eq_foldl (f : Nat → Word) (n : Nat) (init : Word) :
    (List.range n).foldl (fun acc k => pairWord (f k) acc) init =
      btPackWordsFold ((List.range n).map f) init := by
  induction n generalizing init with
  | zero => simp [btPackWordsFold]
  | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.map_append, List.map_singleton, ih, btPackWordsFold_append_singleton]

/-- Exact `btMatNTrue` count on `btAllDRows` equals `blockCount` over `S`. -/
theorem btMatNTrue_allDRows (L' : Word → Bool) (D : PTimeSampler)
    (d M q seedLen : Nat) (S : Word) :
    btMatNTrue L' q (btAllDRows D d M q seedLen S) =
      blockCount (fun s => L' (D.sample d s)) seedLen (M * q) S := by
  rw [btMatNTrue, btMatFlatList, btAllDRows_length, List.filter_map, List.length_map,
    blockCount_eq_range_filter]
  have hcongr : (List.range (M * q)).filter (L' ∘ btMatGet (btAllDRows D d M q seedLen S) q) =
      (List.range (M * q)).filter fun k => L' (D.sample d ((S.drop (k * seedLen)).take seedLen)) := by
    refine List.filter_congr fun k hk => ?_
    simp only [Function.comp_def, btMatGet_allDRows D d M q seedLen S (List.mem_range.mp hk), btSeedAt]
  rw [hcongr]

private theorem bt_range_mul_filter_count (M q : Nat) (P : Nat → Bool) :
    ((List.range (M * q)).filter P).length =
      ((List.range M).map fun j => ((List.range q).filter fun i => P (j * q + i)).length).sum := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Nat.succ_mul, List.range_add, List.filter_append, List.length_append, ih,
        List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      congr 1
      rw [List.filter_map, List.length_map]
      rfl

/-- Replacing one row of length `q` changes `btMatNTrue` by at most `q`. -/
theorem btMatNTrue_rowSet_diff (L' : Word → Bool) (mat : List (List Word))
    (jStar q : Nat) (row : List Word) :
    btMatNTrue L' q (btRowSet mat jStar row) ≤ btMatNTrue L' q mat + q ∧
    btMatNTrue L' q mat ≤ btMatNTrue L' q (btRowSet mat jStar row) + q := by
  have hsum : ∀ (m : List (List Word)),
      btMatNTrue L' q m =
        ((List.range m.length).map fun j =>
          ((List.range q).filter fun i => L' ((m.getD j []).getD i [])).length).sum := by
    intro m
    rw [btMatNTrue, btMatFlatList, List.filter_map, List.length_map, bt_range_mul_filter_count]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    by_cases hq0 : q = 0
    · subst hq0; simp
    · have hq : 0 < q := Nat.pos_of_ne_zero hq0
      refine congrArg List.length (List.filter_congr fun i hi => ?_)
      have hiq : i < q := List.mem_range.mp hi
      have hdiv : (j * q + i) / q = j := by
        rw [Nat.mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt hiq, Nat.add_zero]
      have hmod : (j * q + i) % q = i := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hiq]
      simp [btMatGet, hdiv, hmod]
  rw [hsum (btRowSet mat jStar row), hsum mat, btRowSet_length]
  have hle_gen : ∀ (js : List Nat) (f g : Nat → Nat),
      js.Nodup →
      (∀ j ∈ js, j ≠ jStar → f j = g j) →
      (∀ j ∈ js, f j ≤ q ∧ g j ≤ q) →
      (js.map f).sum ≤ (js.map g).sum + q ∧ (js.map g).sum ≤ (js.map f).sum + q := by
    intro js f g hnd heq hbd
    induction js with
    | nil => simp
    | cons j js ih =>
        rw [List.nodup_cons] at hnd
        have ih' := ih hnd.2 (fun z hz => heq z (List.mem_cons_of_mem _ hz))
          (fun z hz => hbd z (List.mem_cons_of_mem _ hz))
        simp only [List.map_cons, List.sum_cons]
        have hjb := hbd j List.mem_cons_self
        by_cases hj : j = jStar
        · subst hj
          have htail : js.map f = js.map g := List.map_congr_left fun z hz =>
            heq z (List.mem_cons_of_mem _ hz) (fun h => hnd.1 (h ▸ hz))
          rw [htail]
          omega
        · have hj_eq := heq j List.mem_cons_self hj
          omega
  refine hle_gen (List.range mat.length) _ _ List.nodup_range ?_ ?_
  · intro j hj hne
    have hjl : j < mat.length := List.mem_range.mp hj
    dsimp only [btRowSet]
    simp [List.getD_eq_getElem?_getD, List.getElem?_range hjl, hne]
  · intro j _
    exact ⟨(List.length_filter_le _ _).trans (by rw [List.length_range]),
      (List.length_filter_le _ _).trans (by rw [List.length_range])⟩

private def btIterSnd : Nat → Word → Word
  | 0, w => w
  | k + 1, w => btIterSnd k (sndWord w)

/-- Unpacks the `k`-th slot from a prover witness word `w`. -/
def btSlotAt (k : Nat) (w : Word) : Word :=
  fstWord (btIterSnd k w)

private def btPackSlots : List Word → Word
  | [] => []
  | s :: ss => pairWord s (btPackSlots ss)

private theorem btSlotAt_btPackSlots (slots : List Word) {k : Nat} (hk : k < slots.length) :
    btSlotAt k (btPackSlots slots) = slots[k] := by
  induction slots generalizing k with
  | nil => cases hk
  | cons s ss ih =>
      cases k with
      | zero => simp [btSlotAt, btIterSnd, btPackSlots, fstWord_pairWord]
      | succ k =>
          simp only [btSlotAt, btIterSnd, btPackSlots, sndWord_pairWord]
          exact ih (by simp at hk; exact hk)

private theorem btPackSlots_length_le (slots : List Word) (B : Nat)
    (hB : ∀ s ∈ slots, s.length ≤ B) :
    (btPackSlots slots).length ≤ slots.length * (2 * B + 1) := by
  induction slots with
  | nil => simp [btPackSlots]
  | cons s ss ih =>
      have hs := hB s List.mem_cons_self
      have hss := ih fun t ht => hB t (List.mem_cons_of_mem _ ht)
      rw [btPackSlots, pairWord_length, List.length_cons, Nat.succ_mul]
      linarith

private theorem btIterSnd_succ_right (k : Nat) (w : Word) :
    btIterSnd (k + 1) w = sndWord (btIterSnd k w) := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
      dsimp only [btIterSnd]
      exact ih (sndWord w)

private theorem btMatrixEntry_eq (queryAt : Word → Word) (D : PTimeSampler)
    (cQ kQ cR kR cD kD cM kM : Nat) (hcQ : 0 < cQ) (hcM : 0 < cM)
    (x adv0 ρ : Word) (k : Nat) :
    let q := cQ * (x.length + 1) ^ kQ
    let rLen := cR * (x.length + 1) ^ kR
    let d := cD * (x.length + 1) ^ kD
    let M := cM * (x.length + 1) ^ kM
    let jLen := (100 * cM + kM) * (x.length + 1)
    let r := ρ.take rLen
    let jStar := btWordToNat ((ρ.drop rLen).take jLen) % M
    let initS := (ρ.drop rLen).drop jLen
    fstWord adv0 = List.replicate (D.seedLen d) true →
    k < M * q →
    btMatrixEntry queryAt D cQ kQ cR kR cD kD cM kM (pairWord (pairWord x adv0) ρ)
      (List.replicate k true) (initS.drop (k * D.seedLen d)) =
    btMatGet (btRowSet (btAllDRows D d M q (D.seedLen d) initS) jStar (btQTuple queryAt x r q)) q k := by
  intro q rLen d M jLen r jStar initS hseedLen hk
  have hq : 0 < q := Nat.mul_pos hcQ (Nat.one_le_pow _ _ (Nat.succ_pos _))
  have hM : 0 < M := Nat.mul_pos hcM (Nat.one_le_pow _ _ (Nat.succ_pos _))
  rw [btMatGet_btMatrix queryAt D d M q (D.seedLen d) x r jStar initS hk]
  dsimp only [btMatrixEntry, btMatrixQuery]
  simp only [fstWord_pairWord, sndWord_pairWord, takeUnary_eq, dropUnary_eq,
    List.length_replicate, hseedLen]
  change (if fstWord (btUnaryDivMod (List.replicate q true) (List.replicate k true)) =
      btHornerMod (List.replicate M true) ((ρ.drop rLen).take jLen) then
    queryAt (pairWord (pairWord x (ρ.take rLen))
      (sndWord (btUnaryDivMod (List.replicate q true) (List.replicate k true))))
    else D.samp (pairWord (List.replicate d true)
      ((initS.drop (k * D.seedLen d)).take (D.seedLen d)))) = _
  have hdm := btUnaryDivMod_eq (idx := k) hq
  rw [hdm.1, hdm.2, btHornerMod_eq_replicate hM]
  have hrep : (List.replicate (k / q) true = List.replicate jStar true) ↔ k / q = jStar := by
    constructor
    · intro h; simpa using congrArg List.length h
    · intro h; rw [h]
  split_ifs
  · rfl
  · exact absurd (hrep.mp ‹_›) ‹_›
  · exact absurd (hrep.mpr ‹_›) ‹_›
  · rfl

/-- Exact matrix serialization equality for `btMatrixMsg`. -/
theorem btMatrixMsg_eq (queryAt : Word → Word) (D : PTimeSampler)
    (cQ kQ cR kR cD kD cM kM : Nat) (hcQ : 0 < cQ) (hcM : 0 < cM)
    (x adv0 ρ : Word) :
    let q := cQ * (x.length + 1) ^ kQ
    let rLen := cR * (x.length + 1) ^ kR
    let d := cD * (x.length + 1) ^ kD
    let M := cM * (x.length + 1) ^ kM
    let jLen := (100 * cM + kM) * (x.length + 1)
    let r := ρ.take rLen
    let jStar := btWordToNat ((ρ.drop rLen).take jLen) % M
    let initS := (ρ.drop rLen).drop jLen
    let mat := btRowSet (btAllDRows D d M q (D.seedLen d) initS) jStar (btQTuple queryAt x r q)
    fstWord adv0 = List.replicate (D.seedLen d) true →
    btMatrixMsg queryAt D cQ kQ cR kR cD kD cM kM (pairWord (pairWord x adv0) ρ) =
      btPackWordsFold (btMatFlatList mat q) [] := by
  intro q rLen d M jLen r jStar initS mat hseedLen
  have hq : 0 < q := Nat.mul_pos hcQ (Nat.one_le_pow _ _ (Nat.succ_pos _))
  have hM : 0 < M := Nat.mul_pos hcM (Nat.one_le_pow _ _ (Nat.succ_pos _))
  let u := pairWord (pairWord x adv0) ρ
  have hmq_len : (List.replicate (cM * cQ * (x.length + 1) ^ (kM + kQ)) true).length = M * q := by
    rw [List.length_replicate]; dsimp [M, q]; rw [Nat.pow_add]; ring
  have hinv : ∀ n ≤ M * q,
      (List.range n).foldl (fun st k =>
        btMatrixMsgStep queryAt D cQ kQ cR kR cD kD cM kM u (List.replicate k true) st)
        (pairWord initS []) =
      pairWord (initS.drop (n * D.seedLen d))
        ((List.range n).foldl (fun acc k => pairWord (btMatGet mat q k) acc) []) := by
    intro n hn
    induction n with
    | zero => simp [u, initS]
    | succ n ih =>
        have ih' := ih (Nat.le_of_lt hn)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil, ih']
        dsimp only [btMatrixMsgStep]
        simp only [fstWord_pairWord, sndWord_pairWord]
        have hstep_ent : btMatrixEntry queryAt D cQ kQ cR kR cD kD cM kM u
            (List.replicate n true) (initS.drop (n * D.seedLen d)) = btMatGet mat q n :=
          btMatrixEntry_eq queryAt D cQ kQ cR kR cD kD cM kM hcQ hcM x adv0 ρ n hseedLen hn
        dsimp only [u] at hstep_ent ⊢
        simp only [fstWord_pairWord, sndWord_pairWord] at hstep_ent ⊢
        rw [hstep_ent]
        congr 1
        simp only [hseedLen, dropUnary_eq, List.length_replicate, List.drop_drop, Nat.add_comm,
          Nat.succ_mul]
  have hfin := hinv (M * q) le_rfl
  dsimp only [btMatrixMsg]
  simp only [u, fstWord_pairWord, sndWord_pairWord, dropUnary_eq, List.length_replicate] at hfin ⊢
  rw [show (cM * cQ * (x.length + 1) ^ (kM + kQ)) = M * q by dsimp [M, q]; rw [Nat.pow_add]; ring]
  rw [hfin, sndWord_pairWord, btPackWordsFold_eq_foldl, btMatFlatList, btRowSet_length,
    btAllDRows_length]

/-- Exact acceptance characterization for `btMatrixVerif`. -/
theorem btMatrixVerif_eq (queryAt decFn V_L' : Word → Word) (D : PTimeSampler)
    (cQ kQ cR kR cD kD cM kM cw' kw' : Nat) (hcQ : 0 < cQ) (hcM : 0 < cM)
    (x adv0 ρ w : Word)
    (hseedLen : fstWord adv0 = List.replicate (D.seedLen (cD * (x.length + 1) ^ kD)) true) :
    let q := cQ * (x.length + 1) ^ kQ
    let rLen := cR * (x.length + 1) ^ kR
    let d := cD * (x.length + 1) ^ kD
    let M := cM * (x.length + 1) ^ kM
    let jLen := (100 * cM + kM) * (x.length + 1)
    let r := ρ.take rLen
    let jStar := btWordToNat ((ρ.drop rLen).take jLen) % M
    let initS := (ρ.drop rLen).drop jLen
    let mat := btRowSet (btAllDRows D d M q (D.seedLen d) initS) jStar (btQTuple queryAt x r q)
    let validAt := fun k => btVerifValid V_L' cw' kw' (btMatGet mat q k) (btSlotAt k w)
    btMatrixVerif queryAt decFn V_L' D cQ kQ cR kR cD kD cM kM cw' kw'
      (pairWord (pairWord x adv0) (pairWord ρ w)) = [true] ↔
      ((sndWord adv0).length ≤ ((List.range (M * q)).filter validAt).length ∧
       decFn (pairWord (pairWord x r) ((List.range q).map fun i => validAt (jStar * q + i))) = [true]) := by
  intro q rLen d M jLen r jStar initS mat validAt
  have hq : 0 < q := Nat.mul_pos hcQ (Nat.one_le_pow _ _ (Nat.succ_pos _))
  have hM : 0 < M := Nat.mul_pos hcM (Nat.one_le_pow _ _ (Nat.succ_pos _))
  have hjStar_lt : jStar < M := Nat.mod_lt _ hM
  let u := pairWord (pairWord x adv0) (pairWord ρ w)
  have hinv : ∀ n ≤ M * q,
      ∃ cntTrueW rowAns : Word,
        (List.range n).foldl (fun st k =>
          btMatrixVerifStep queryAt V_L' D cQ kQ cR kR cD kD cM kM cw' kw' u
            (List.replicate k true) st)
          (pairWord (pairWord [] []) (pairWord initS w)) =
          pairWord (pairWord cntTrueW rowAns) (pairWord (initS.drop (n * D.seedLen d)) (btIterSnd n w)) ∧
        cntTrueW.length = ((List.range n).filter validAt).length ∧
        rowAns = (List.range (min q (n - jStar * q))).map fun i => validAt (jStar * q + i) := by
    intro n hn
    induction n with
    | zero =>
        refine ⟨[], [], ?_, by simp, ?_⟩
        · simp [u, initS, btIterSnd]
        · simp
    | succ n ih =>
        obtain ⟨cnt, ra, hfold, hcnt, hra⟩ := ih (Nat.le_of_lt hn)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hfold]
        dsimp only [btMatrixVerifStep]
        simp only [u, fstWord_pairWord, sndWord_pairWord, takeUnary_eq, dropUnary_eq,
          List.length_replicate, hseedLen]
        have hqy : btMatrixEntry queryAt D cQ kQ cR kR cD kD cM kM (pairWord (pairWord x adv0) ρ)
            (List.replicate n true) (initS.drop (n * D.seedLen d)) = btMatGet mat q n :=
          btMatrixEntry_eq queryAt D cQ kQ cR kR cD kD cM kM hcQ hcM x adv0 ρ n hseedLen hn
        have hdm := btUnaryDivMod_eq (idx := n) hq
        rw [hqy, hdm.1, btHornerMod_eq_replicate hM]
        have hrow_eq : (List.replicate (n / q) true = List.replicate jStar true) ↔ n / q = jStar := by
          constructor
          · intro h; simpa using congrArg List.length h
          · intro h; rw [h]
        have hslot_eq : fstWord (btIterSnd n w) = btSlotAt n w := rfl
        have hremW_eq : sndWord (btIterSnd n w) = btIterSnd (n + 1) w := (btIterSnd_succ_right n w).symm
        have hremS_eq : (initS.drop (n * D.seedLen d)).drop (D.seedLen d) =
            initS.drop ((n + 1) * D.seedLen d) := by
          rw [List.drop_drop, show n * D.seedLen d + D.seedLen d = (n + 1) * D.seedLen d by ring]
        rw [hslot_eq, hremW_eq, hremS_eq]
        refine ⟨_, _, rfl, ?_, ?_⟩
        · rw [List.filter_append, List.length_append, ← hcnt]
          dsimp only [validAt]
          cases hv : validAt n <;> simp [validAt, hv]
        · have hn_div_iff : n / q = jStar ↔ jStar * q ≤ n ∧ n < (jStar + 1) * q := by
            have hdm' := Nat.div_add_mod n q
            have hml' := Nat.mod_lt n hq
            constructor
            · intro h; rw [h, Nat.mul_comm q jStar] at hdm'; rw [Nat.succ_mul]; exact ⟨by omega, by omega⟩
            · intro h
              have h1 : n / q < jStar + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h.2)
              have h2 : jStar ≤ n / q := by
                by_contra hlt
                have hle : n / q + 1 ≤ jStar := by omega
                have hlt2 : n < jStar * q := by nlinarith
                omega
              omega
          by_cases hrow : n / q = jStar
          · have heq : List.replicate (n / q) true = List.replicate jStar true := hrow_eq.mpr hrow
            have hbounds := hn_div_iff.mp hrow
            have hlt_q : n - jStar * q < q := by rw [Nat.succ_mul] at hbounds; omega
            have hmin1 : min q (n - jStar * q) = n - jStar * q := Nat.min_eq_right (Nat.le_of_lt hlt_q)
            have hmin2 : min q (n + 1 - jStar * q) = (n - jStar * q) + 1 := by
              have : n + 1 - jStar * q = (n - jStar * q) + 1 := by omega
              rw [this]; exact Nat.min_eq_right hlt_q
            have hidx : jStar * q + (n - jStar * q) = n := by omega
            have hite : (if List.replicate (n / q) true = List.replicate jStar true then
                ra ++ [validAt n] else ra) = ra ++ [validAt n] := by simp [heq]
            rw [hite, hra, hmin1, hmin2, List.range_succ, List.map_append, List.map_singleton, hidx]
          · have hne : List.replicate (n / q) true ≠ List.replicate jStar true := fun h =>
              hrow (hrow_eq.mp h)
            have hite : (if List.replicate (n / q) true = List.replicate jStar true then
                ra ++ [validAt n] else ra) = ra := by simp [hne]
            rw [hite, hra]
            have hmin_eq : min q (n - jStar * q) = min q (n + 1 - jStar * q) := by
              by_cases hlt : n < jStar * q
              · have h1 : n - jStar * q = 0 := by omega
                have h2 : n + 1 - jStar * q = 0 := by omega
                rw [h1, h2]
              · have hge : (jStar + 1) * q ≤ n := by
                  by_contra hlt2
                  exact hrow (hn_div_iff.mpr ⟨by omega, by omega⟩)
                have h1 : q ≤ n - jStar * q := by rw [Nat.succ_mul] at hge; omega
                have h2 : q ≤ n + 1 - jStar * q := by omega
                rw [Nat.min_eq_left h1, Nat.min_eq_left h2]
            rw [hmin_eq]
  obtain ⟨cnt, ra, hfold, hcnt, hra⟩ := hinv (M * q) le_rfl
  have hm_ge : q ≤ M * q - jStar * q := by
    have h1 : (jStar + 1) * q ≤ M * q := Nat.mul_le_mul_right q hjStar_lt
    rw [Nat.succ_mul] at h1; omega
  rw [Nat.min_eq_left hm_ge] at hra
  dsimp only [btMatrixVerif]
  simp only [fstWord_pairWord, sndWord_pairWord, dropUnary_eq, takeUnary_eq,
    List.length_replicate]
  rw [show cM * cQ * (x.length + 1) ^ (kM + kQ) = M * q by dsimp [M, q]; rw [Nat.pow_add]; ring]
  rw [hfold, fstWord_pairWord, fstWord_pairWord, sndWord_pairWord, unaryLe_eq, hcnt, hra]
  simp [r, rLen, Bool.and_eq_true, decide_eq_true_eq]

/-- Soundness of `btVerifValid`: `L' qy = false` forces `btVerifValid = false` for all slots. -/
theorem btVerifValid_sound (V_L' : Word → Word) (L' : Word → Bool) (cw' kw' : Nat)
    (hspec : ∀ y : Word, L' y = true ↔
      ∃ wit : Word, wit.length ≤ cw' * (y.length + 1) ^ kw' ∧ V_L' (pairWord y wit) = [true])
    (qy slot : Word) (hf : L' qy = false) :
    btVerifValid V_L' cw' kw' qy slot = false := by
  by_contra ht
  simp only [Bool.not_eq_false] at ht
  dsimp only [btVerifValid] at ht
  simp only [Bool.and_eq_true, decide_eq_true_eq, unaryLe_eq, List.length_replicate] at ht
  have hL : L' qy = true := (hspec qy).mpr ⟨sndWord slot, ht.2.1, ht.2.2⟩
  rw [hf] at hL; cases hL

/-- Honest prover slot containing `[L' qy]` paired with an `NP` witness when `L' qy = true`. -/
noncomputable def btHonestSlot (L' : Word → Bool) (V_L' : Word → Word) (cw' kw' : Nat)
    (hspec : ∀ y : Word, L' y = true ↔
      ∃ wit : Word, wit.length ≤ cw' * (y.length + 1) ^ kw' ∧ V_L' (pairWord y wit) = [true])
    (qy : Word) : Word :=
  if h : L' qy = true then pairWord [true] (Classical.choose ((hspec qy).mp h))
  else pairWord [false] []

/-- Completeness of `btVerifValid` on `btHonestSlot`. -/
theorem btVerifValid_honest (L' : Word → Bool) (V_L' : Word → Word) (cw' kw' : Nat)
    (hspec : ∀ y : Word, L' y = true ↔
      ∃ wit : Word, wit.length ≤ cw' * (y.length + 1) ^ kw' ∧ V_L' (pairWord y wit) = [true])
    (qy : Word) :
    btVerifValid V_L' cw' kw' qy (btHonestSlot L' V_L' cw' kw' hspec qy) = L' qy := by
  dsimp only [btHonestSlot, btVerifValid]
  by_cases h : L' qy = true
  · have hw := Classical.choose_spec ((hspec qy).mp h)
    simp [h, fstWord_pairWord, sndWord_pairWord, unaryLe_eq, hw.1, hw.2]
  · simp [h, fstWord_pairWord]

/-- Length bound on `btHonestSlot`. -/
theorem btHonestSlot_len_le (L' : Word → Bool) (V_L' : Word → Word) (cw' kw' : Nat)
    (hspec : ∀ y : Word, L' y = true ↔
      ∃ wit : Word, wit.length ≤ cw' * (y.length + 1) ^ kw' ∧ V_L' (pairWord y wit) = [true])
    (qy : Word) :
    (btHonestSlot L' V_L' cw' kw' hspec qy).length ≤ 2 * cw' * (qy.length + 1) ^ kw' + 4 := by
  dsimp only [btHonestSlot]
  split_ifs with h
  · have hw := (Classical.choose_spec ((hspec qy).mp h)).1
    simp only [pairWord_length, List.length_singleton]
    nlinarith
  · simp only [pairWord_length, List.length_singleton, List.length_nil]
    omega

/-- Uniform polynomial length bound covering both `queryAt` and `D.sample` matrix entries. -/
theorem btMatrixEntries_len_poly (queryAt : Word → Word) (hq : BMPolyTimeFn queryAt)
    (D : PTimeSampler) (cD kD : Nat) :
    ∃ Bqy Kqy : Nat,
      (∀ (x r : Word) (i : Nat), (queryAt (pairWord (pairWord x r) (List.replicate i true))).length ≤
        Bqy * ((pairWord (pairWord x r) (List.replicate i true)).length + 1) ^ Kqy) ∧
      ∀ (x s : Word), s.length = D.seedLen (cD * (x.length + 1) ^ kD) →
        (D.sample (cD * (x.length + 1) ^ kD) s).length ≤ Bqy * (x.length + 1) ^ Kqy := by
  have hqc := (corePolyTimeFn_iff_bmPolyTimeFn queryAt).mpr hq
  have hdc := (corePolyTimeFn_iff_bmPolyTimeFn D.samp).mpr D.sampPoly
  rcases hqc with ⟨wq⟩
  rcases hdc with ⟨wd⟩
  let Kqy := max wq.deg (max kD 1 * wd.deg)
  let B0 := 3 * cD + D.seedC * (cD + 1) ^ D.seedK + 2
  let K0 := max kD (D.seedK * max kD 1)
  refine ⟨max wq.coeff (wd.coeff * B0 ^ wd.deg), max wq.deg (K0 * wd.deg), fun x r i => ?_, fun x s hs => ?_⟩
  · refine (wq.toPolyWitness.len_le _).trans ?_
    exact Nat.mul_le_mul (le_max_left _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
  · dsimp only [PTimeSampler.sample]
    have h1 : 1 ≤ (x.length + 1) ^ kD := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hlin : x.length + 1 ≤ (x.length + 1) ^ max kD 1 :=
      Nat.le_self_pow (by omega) _
    have hs_bd : s.length ≤ D.seedC * (cD + 1) ^ D.seedK * (x.length + 1) ^ (D.seedK * max kD 1) := by
      rw [hs]
      calc D.seedLen (cD * (x.length + 1) ^ kD)
          ≤ D.seedC * (cD * (x.length + 1) ^ kD + 1) ^ D.seedK := D.seedBound _
        _ ≤ D.seedC * ((cD + 1) * (x.length + 1) ^ max kD 1) ^ D.seedK := by
            gcongr
            have : (x.length + 1) ^ kD ≤ (x.length + 1) ^ max kD 1 :=
              Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
            nlinarith
        _ = D.seedC * (cD + 1) ^ D.seedK * (x.length + 1) ^ (D.seedK * max kD 1) := by
            rw [Nat.mul_pow, ← Nat.pow_mul]; ring
    have hK0_1 : 1 ≤ (x.length + 1) ^ K0 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hkd_K0 : (x.length + 1) ^ kD ≤ (x.length + 1) ^ K0 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have hsk_K0 : (x.length + 1) ^ (D.seedK * max kD 1) ≤ (x.length + 1) ^ K0 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
    have hin : (pairWord (List.replicate (cD * (x.length + 1) ^ kD) true) s).length + 1 ≤
        B0 * (x.length + 1) ^ K0 := by
      rw [pairWord_length, List.length_replicate]
      dsimp only [B0]
      nlinarith [Nat.mul_le_mul_left (2 * cD) hkd_K0,
        Nat.mul_le_mul_left (D.seedC * (cD + 1) ^ D.seedK) hsk_K0]
    calc (D.samp (pairWord (List.replicate (cD * (x.length + 1) ^ kD) true) s)).length
        ≤ wd.coeff * ((pairWord (List.replicate (cD * (x.length + 1) ^ kD) true) s).length + 1) ^ wd.deg :=
          wd.toPolyWitness.len_le _
      _ ≤ wd.coeff * (B0 * (x.length + 1) ^ K0) ^ wd.deg :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hin _)
      _ = wd.coeff * B0 ^ wd.deg * (x.length + 1) ^ (K0 * wd.deg) := by
          rw [Nat.mul_pow, ← Nat.pow_mul]; ring
      _ ≤ max wq.coeff (wd.coeff * B0 ^ wd.deg) * (x.length + 1) ^ max wq.deg (K0 * wd.deg) :=
          Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))

/-- Honest prover witness function recovering matrix entries and emitting `btHonestSlot`s. -/
noncomputable def btHonestW (L' : Word → Bool) (V_L' : Word → Word) (cw' kw' : Nat)
    (hspec : ∀ y : Word, L' y = true ↔
      ∃ wit : Word, wit.length ≤ cw' * (y.length + 1) ^ kw' ∧ V_L' (pairWord y wit) = [true])
    (mqLen bLen : Nat) (m : Word) : Word :=
  letI := Classical.propDecidable
  if h : ∃ ws : List Word, ws.length = mqLen ∧ (∀ y ∈ ws, y.length ≤ bLen) ∧
      btPackWordsFold ws [] = m then
    btPackSlots ((Classical.choose h).map (btHonestSlot L' V_L' cw' kw' hspec))
  else []

/-- Polynomial length bound on `btHonestW`. -/
theorem btHonestW_len_le (L' : Word → Bool) (V_L' : Word → Word) (cw' kw' : Nat)
    (hspec : ∀ y : Word, L' y = true ↔
      ∃ wit : Word, wit.length ≤ cw' * (y.length + 1) ^ kw' ∧ V_L' (pairWord y wit) = [true])
    (mqLen bLen : Nat) (m : Word) :
    (btHonestW L' V_L' cw' kw' hspec mqLen bLen m).length ≤
      mqLen * (2 * (2 * cw' * (bLen + 1) ^ kw' + 4) + 1) := by
  dsimp only [btHonestW]
  split_ifs with h
  · have hws := Classical.choose_spec h
    refine (btPackSlots_length_le _ (2 * cw' * (bLen + 1) ^ kw' + 4) ?_).trans ?_
    · intro s hs
      rcases List.mem_map.mp hs with ⟨y, hy, rfl⟩
      have hyl := hws.2.1 y hy
      exact (btHonestSlot_len_le L' V_L' cw' kw' hspec y).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) _)
    · rw [List.length_map, hws.1]
  · simp

/-- Slot recovery lemma for `btHonestW` on packed matrix lists. -/
theorem btHonestW_slotAt (L' : Word → Bool) (V_L' : Word → Word) (cw' kw' : Nat)
    (hspec : ∀ y : Word, L' y = true ↔
      ∃ wit : Word, wit.length ≤ cw' * (y.length + 1) ^ kw' ∧ V_L' (pairWord y wit) = [true])
    (ws : List Word) (mqLen bLen : Nat) (hlen : ws.length = mqLen)
    (hbd : ∀ y ∈ ws, y.length ≤ bLen) {k : Nat} (hk : k < mqLen) :
    btSlotAt k (btHonestW L' V_L' cw' kw' hspec mqLen bLen (btPackWordsFold ws [])) =
      btHonestSlot L' V_L' cw' kw' hspec ws[k] := by
  dsimp only [btHonestW]
  split_ifs with hex
  · have hch := Classical.choose_spec hex
    have hinj := (btPackWordsFold_inj (hch.1.trans hlen.symm) hch.2.2).1
    have hk_m : k < (Classical.choose hex |>.map (btHonestSlot L' V_L' cw' kw' hspec)).length := by
      rw [List.length_map, hch.1]; exact hk
    rw [btSlotAt_btPackSlots _ hk_m, List.getElem_map]
    simp only [hinj]
  · exact absurd ⟨ws, hlen, hbd, rfl⟩ hex

/-- Number of `q * D.seedLen d`-bit row seeds mapping under `btRowFromSeeds` to tuple `ys`. -/
theorem btRowFromSeeds_filter_count (D : PTimeSampler) (d : Nat) :
    ∀ (q : Nat) (ys : List Word), ys.length = q →
      ((wordsOfLen (q * D.seedLen d)).filter fun rowS =>
        decide (btRowFromSeeds D d (D.seedLen d) q rowS = ys)).length =
      (ys.map (btDHitCount D d)).prod := by
  intro q
  induction q with
  | zero =>
      intro ys hys
      rw [List.length_eq_zero_iff] at hys
      subst hys
      simp [wordsOfLen, btRowFromSeeds]
  | succ q ih =>
      intro ys hys
      cases ys with
      | nil => simp at hys
      | cons y ys' =>
          have hys' : ys'.length = q := by simpa using hys
          have hmul : (q + 1) * D.seedLen d = D.seedLen d + q * D.seedLen d := by ring
          let Q : Word → Word → Bool := fun u v =>
            decide (btRowFromSeeds D d (D.seedLen d) (q + 1) (u ++ v) = y :: ys')
          have hcongr : (wordsOfLen ((q + 1) * D.seedLen d)).filter (fun rowS =>
              decide (btRowFromSeeds D d (D.seedLen d) (q + 1) rowS = y :: ys')) =
              (wordsOfLen (D.seedLen d + q * D.seedLen d)).filter (fun rowS =>
                Q (rowS.take (D.seedLen d)) (rowS.drop (D.seedLen d))) := by
            rw [hmul]
            refine List.filter_congr fun rowS _ => ?_
            dsimp only [Q]
            rw [List.take_append_drop]
          rw [hcongr, wordsOfLen_filter_split]
          have hrow_step : ∀ u ∈ wordsOfLen (D.seedLen d), ∀ v ∈ wordsOfLen (q * D.seedLen d),
              (btRowFromSeeds D d (D.seedLen d) (q + 1) (u ++ v) = y :: ys') ↔
              (D.sample d u = y ∧ btRowFromSeeds D d (D.seedLen d) q v = ys') := by
            intro u hu v hv
            have hul : u.length = D.seedLen d := (mem_wordsOfLen_iff _ _).mp hu
            dsimp only [btRowFromSeeds]
            rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons.injEq]
            have hhd : btSeedAt (D.seedLen d) (u ++ v) 0 = u := by
              simp [btSeedAt, List.take_left' hul]
            have htl : ((List.range q).map ((fun i => D.sample d (btSeedAt (D.seedLen d) (u ++ v) i)) ∘
                Nat.succ)) =
                (List.range q).map fun x => D.sample d (btSeedAt (D.seedLen d) v x) := by
              refine List.map_congr_left fun k _ => ?_
              dsimp only [Function.comp_def, btSeedAt]
              rw [show (k + 1) * D.seedLen d = D.seedLen d + k * D.seedLen d by ring,
                List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hul]
              simp
            rw [hhd, htl]
          have hmap : ((wordsOfLen (D.seedLen d)).map fun u =>
              ((wordsOfLen (q * D.seedLen d)).filter fun v =>
                decide (btRowFromSeeds D d (D.seedLen d) (q + 1) (u ++ v) = y :: ys')).length) =
              (wordsOfLen (D.seedLen d)).map fun u =>
                if D.sample d u = y then
                  ((wordsOfLen (q * D.seedLen d)).filter fun v =>
                    decide (btRowFromSeeds D d (D.seedLen d) q v = ys')).length
                else 0 := by
            refine List.map_congr_left fun u hu => ?_
            by_cases hdy : D.sample d u = y
            · simp only [hdy, ↓reduceIte]
              refine congrArg List.length (List.filter_congr fun v hv => ?_)
              simp only [hrow_step u hu v hv, hdy, true_and]
            · simp only [hdy, ↓reduceIte, List.length_eq_zero_iff, List.filter_eq_nil_iff]
              intro v hv hdec
              exact hdy ((hrow_step u hu v hv).mp (decide_eq_true_eq.mp hdec)).1
          rw [hmap]
          have hih := ih ys' hys'
          rw [List.map_cons, List.prod_cons, ← hih]
          dsimp only [btDHitCount]
          clear hys' hmul hrow_step hmap hih
          induction wordsOfLen (D.seedLen d) with
          | nil => simp
          | cons u us ihu =>
              by_cases hdy : D.sample d u = y
              · simp only [List.map_cons, List.sum_cons, List.filter_cons, hdy, ↓reduceIte,
                  decide_true, List.length_cons, ihu, Nat.succ_mul]
                ring
              · simp [hdy, ihu]

private theorem btSeedAt_prefix_eq (seedLen n : Nat) (w suff : Word)
    (hw : n * seedLen + seedLen ≤ w.length) :
    btSeedAt seedLen (w ++ suff) n = btSeedAt seedLen w n := by
  dsimp only [btSeedAt]
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]

/-- Replacing row `jStar` of `btAllDRows` with its own row `jStar` is the identity. -/
theorem btAllDRows_drop_cons_take (D : PTimeSampler) (d M q seedLen : Nat)
    (jStar : Nat) (hjStar : jStar < M) (pref rowJ suff : Word)
    (hp : pref.length = jStar * (q * seedLen))
    (hrj : rowJ.length = q * seedLen) :
    btAllDRows D d M q seedLen (pref ++ rowJ ++ suff) =
      btRowSet (btAllDRows D d M q seedLen (pref ++ rowJ ++ suff)) jStar
        (btRowFromSeeds D d seedLen q rowJ) := by
  refine List.ext_getElem (by simp [btRowSet, btAllDRows]) fun j hj1 hj2 => ?_
  simp only [btRowSet, List.getElem_map, List.getElem_range]
  by_cases hj : j = jStar
  · subst hj
    simp only [↓reduceIte, btAllDRows, List.getElem_map, List.getElem_range]
    dsimp only [btRowFromSeeds]
    refine List.map_congr_left fun i hi => ?_
    have hiq : i < q := List.mem_range.mp hi
    rw [List.append_assoc, ← hp, List.drop_left]
    congr 1
    exact btSeedAt_prefix_eq seedLen i rowJ suff (by rw [hrj]; nlinarith)
  · have hjl : j < M := by simpa [btAllDRows] using hj1
    simp [hj, List.getD_eq_getElem?_getD, btAllDRows, List.getElem?_range hjl]

/-- Overwriting the same row twice collapses to the outer `btRowSet`. -/
theorem btRowSet_idem (mat : List (List Word)) (jStar : Nat) (r1 r2 : List Word) :
    btRowSet (btRowSet mat jStar r1) jStar r2 = btRowSet mat jStar r2 := by
  refine List.ext_getElem (by simp [btRowSet]) fun j hj1 hj2 => ?_
  simp only [btRowSet, List.getElem_map, List.getElem_range]
  have hjl : j < mat.length := by simpa [btRowSet] using hj1
  by_cases hj : j = jStar
  · simp [hj]
  · simp [hj, List.getD_eq_getElem?_getD, List.getElem?_range hjl]

/-- Replacing row `jStar` makes the `M × q` matrix independent of row `jStar`'s seed block. -/
theorem btAllDRows_row_independent (D : PTimeSampler) (d M q seedLen : Nat)
    (jStar : Nat) (_hjStar : jStar < M) (pref row1 row2 suff : Word)
    (hp : pref.length = jStar * (q * seedLen))
    (hr1 : row1.length = q * seedLen) (hr2 : row2.length = q * seedLen) (row : List Word) :
    btRowSet (btAllDRows D d M q seedLen (pref ++ row1 ++ suff)) jStar row =
      btRowSet (btAllDRows D d M q seedLen (pref ++ row2 ++ suff)) jStar row := by
  refine List.ext_getElem (by simp [btRowSet, btAllDRows]) fun j hj1 hj2 => ?_
  simp only [btRowSet, List.getElem_map, List.getElem_range]
  by_cases hj : j = jStar
  · simp [hj]
  · simp only [hj, ↓reduceIte, List.getD_eq_getElem?_getD, btAllDRows]
    have hjl : j < M := by simpa [btRowSet, btAllDRows] using hj1
    simp only [List.getElem?_map, List.getElem?_range hjl, Option.map_some, Option.getD_some]
    dsimp only [btRowFromSeeds]
    refine List.map_congr_left fun i hi => ?_
    have hiq : i < q := List.mem_range.mp hi
    rcases Nat.lt_or_gt_of_ne hj with hlt | hgt
    · have h1 : j * (q * seedLen) + i * seedLen + seedLen ≤ pref.length := by
        rw [hp]
        have : j + 1 ≤ jStar := hlt
        nlinarith
      congr 1
      rw [List.append_assoc, List.append_assoc, btSeedAt, btSeedAt,
        List.drop_drop, List.drop_drop,
        List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop]; omega),
        List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    · have hge : jStar * (q * seedLen) + q * seedLen ≤ j * (q * seedLen) := by
        have : jStar + 1 ≤ j := hgt
        nlinarith
      have hdrop_eq : ∀ (rJ : Word), rJ.length = q * seedLen →
          (pref ++ (rJ ++ suff)).drop (j * (q * seedLen) + i * seedLen) =
            suff.drop (j * (q * seedLen) + i * seedLen - (jStar * (q * seedLen) + q * seedLen)) := by
        intro rJ hrJ
        rw [← List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by
          rw [List.length_append, hp, hrJ]; omega), List.nil_append,
          List.length_append, hp, hrJ]
      congr 1
      dsimp only [btSeedAt]
      rw [List.drop_drop, List.drop_drop,
        List.append_assoc, List.append_assoc, hdrop_eq row1 hr1, hdrop_eq row2 hr2]

end PNP.BogdanovTrevisanReductionCore
