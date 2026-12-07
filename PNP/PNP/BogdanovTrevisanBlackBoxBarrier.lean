import PNP.ImpagliazzoFiveWorldsCore
import PNP.ImpagliazzoLevinFiveWorlds
import PNP.ConstructiveKarpLipton
import PNP.ClockedAlternationCore
import PNP.BogdanovTrevisanAMDerandCore
import PNP.BogdanovTrevisanReductionCore
import PNP.BogdanovTrevisanMatrixIP2

/-!
# Bogdanov–Trevisan Non-Adaptive Black-Box Barrier and Goldwasser–Sipser Compilation

Formalization of Goldwasser–Sipser (1986) private-coin-to-public-coin compilation
(`IP[2]/poly ⊆ AM/poly`, `privateIP2_implies_inCoreAMPoly`) and the non-adaptive
black-box worst-case-to-average-case complexity barrier of Bogdanov and Trevisan
(*SICOMP* 2006 / *FOCS* 2003), proving `bogdanov_trevisan_bb_implies_coNP_poly` and
`satWord_no_bb_worst_to_avg_unless_np_in_coNP_poly`.

Main contents:
1. **Goldwasser–Sipser Compilation (`IP[2]/poly ⊆ AM/poly`):**
   * Uniform public-coin AM verifier `gsAMVerif` combining hash-bucket lower-bound
     hashing and parallelized `gf2Hash` sampling to prove `privateIP2_implies_inCoreAMPoly`.
2. **Bogdanov–Trevisan Non-Adaptive Black-Box Barrier (`Section 2`):**
   * Smooth / `(B, q)`-quasi-uniform and unconditional 1-query non-adaptive black-box
     worst-case-to-average-case reductions (`NonAdaptiveBBReduction`,
     `QuasiUniformBBReduction`), heavy-hitter query elimination, private-coin IP[2]
     simulation of quasi-uniform reductions, and `bogdanov_trevisan_bb_implies_coNP_poly`.

Literature context:
* Bogdanov & Trevisan (2006), *On worst-case to average-case reductions for NP problems*,
  *SIAM J. Comput.* 36(4):1119–1159 (*FOCS* 2003).
* Goldwasser & Sipser (1986), *Private coins versus public coins in interactive proof systems*,
  *STOC* 1986.
* Feigenbaum & Fortnow (1993), *Random-self-reducibility of complete sets*, *SIAM J. Comput.* 22(5).
* Adleman (1978), *Two theorems on random polynomial time*, *FOCS* 1978.
* Impagliazzo (1995), *A personal view of average-case complexity*, *SCT* 1995.
* Complementary meta-complexity formalizations in `cslib-frontier`
  (`Computability/Kolmogorov/AverageCase.lean`, `Computability/MCSP/ZeroErrorAverageCase.lean`).
-/

namespace PNP.BogdanovTrevisanBlackBoxBarrier

open PNP.ImpagliazzoFiveWorldsCore
open PNP.BogdanovTrevisanAMDerandCore
open PNP.HeytingRefutationLattice (pairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord
  fstWord_length_le sndWord_length_le)
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn
  core_id core_fst core_snd core_comp core_fst_of core_snd_of core_pair core_append core_eq
  core_iteBool core_const core_consBit_of core_loopBits_bounded)
open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length wordsOfLen_nodup mem_wordsOfLen_iff)
open PNP.BinaryMachine (Program)

open PNP.BogdanovTrevisanMatrixIP2 (wordsOfLen_take_filter bt_filter_or_le
  bt_jointQuasiUniform_privateIP2 bt_oneQuery_privateIP2)
export PNP.BogdanovTrevisanAMDerandCore
  (InCoNP InNPPoly InCoNPPoly InBM_NP_Poly InBM_CoNP_Poly unsatWord
   inCoNPPoly_iff_inNPPoly_neg inCoNPPoly_neg_iff_inNPPoly satWord_in_coNPPoly_iff_unsat_in_npPoly
   inNP_implies_inNPPoly inCoNP_implies_inCoNPPoly inP_implies_inNPPoly inP_implies_inCoNPPoly
   InCoreAMPoly InCoreCoAMPoly inCoreAMPoly_implies_inNPPoly
   PrivateIP2Gap PrivateIP2 chebyshev_block_tail blockCount blockCount_expMoment_ub)

private theorem pow2_ge_pow6 (u : Nat) (hu : 40 ≤ u) : u ^ 6 ≤ 2 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hratio : 41 ^ 6 ≤ 2 * 40 ^ 6 := by decide
      have h40 : 40 * (k + 1) ≤ 41 * k := by omega
      have hmul : 40 ^ 6 * (k + 1) ^ 6 ≤ (41 * k) ^ 6 := by
        rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left h40 6
      have h2 : 40 ^ 6 * (k + 1) ^ 6 ≤ 40 ^ 6 * (2 * k ^ 6) := by
        calc 40 ^ 6 * (k + 1) ^ 6 ≤ 41 ^ 6 * k ^ 6 := by simpa [Nat.mul_pow] using hmul
          _ ≤ (2 * 40 ^ 6) * k ^ 6 := Nat.mul_le_mul_right _ hratio
          _ = 40 ^ 6 * (2 * k ^ 6) := by ring
      have hstep : (k + 1) ^ 6 ≤ 2 * k ^ 6 := Nat.le_of_mul_le_mul_left h2 (by decide)
      calc (k + 1) ^ 6 ≤ 2 * k ^ 6 := hstep
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by rw [pow_succ']

private theorem pow16_mul_le_pow18 (s m : Nat) (hm : 6 * m ≤ s) : 2 ^ m * 16 ^ s ≤ 18 ^ s := by
  have hbase : 2 * 8 ^ 6 ≤ 9 ^ 6 := by decide
  have h1 : 2 ^ m * 8 ^ (6 * m) ≤ 9 ^ (6 * m) := by
    rw [pow_mul, pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left hbase m
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hm
  have h89 : 8 ^ r ≤ 9 ^ r := Nat.pow_le_pow_left (by omega) r
  have h2 : 2 ^ m * 8 ^ s ≤ 9 ^ s := by
    rw [hr, pow_add, pow_add, ← Nat.mul_assoc]
    exact Nat.mul_le_mul h1 h89
  calc 2 ^ m * 16 ^ s = 2 ^ s * (2 ^ m * 8 ^ s) := by
        rw [show (16 : Nat) = 2 * 8 by rfl, Nat.mul_pow]; ring
    _ ≤ 2 ^ s * 9 ^ s := Nat.mul_le_mul_left _ h2
    _ = 18 ^ s := by rw [← Nat.mul_pow]

private theorem wordsOfLen_drop_filter (a b : Nat) (P : Word → Bool) :
    ((wordsOfLen (a + b)).filter fun w => P (w.drop a)).length =
      2 ^ a * ((wordsOfLen b).filter P).length := by
  rw [wordsOfLen_add_eq_flatMap, filter_flatMap_length]
  have hconst : ((wordsOfLen a).map fun u =>
      ((wordsOfLen b).map (fun v => u ++ v) |>.filter fun w => P (w.drop a)).length) =
      (wordsOfLen a).map fun _ => ((wordsOfLen b).filter P).length := by
    refine List.map_congr_left fun u hu => ?_
    have hu_len : u.length = a := (mem_wordsOfLen_iff a u).mp hu
    rw [List.filter_map, List.length_map]
    exact congrArg List.length (List.filter_congr fun v _ => by simp [List.drop_left' hu_len])
  rw [hconst, bt_sum_map_const_nat, wordsOfLen_length]

private theorem wordsOfLen_slice_filter (a k c : Nat) (P : Word → Bool) :
    ((wordsOfLen (a + (k + c))).filter fun w => P ((w.drop a).take k)).length =
      2 ^ (a + c) * ((wordsOfLen k).filter P).length := by
  rw [wordsOfLen_drop_filter a (k + c) (fun z => P (z.take k)), wordsOfLen_take_filter k c P]
  rw [pow_add]; ring

private theorem bt_filter_exists_le_sum {α β : Type} (xs : List α) (ys : List β) (P : α → β → Bool) :
    (xs.filter fun x => ys.any (P x)).length ≤
      (ys.map fun y => (xs.filter fun x => P x y).length).sum := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
      simp only [List.any_cons, List.map_cons, List.sum_cons]
      exact (bt_filter_or_le xs (fun x => P x y) (fun x => ys.any (P x))).trans
        (Nat.add_le_add_left ih _)

private def allWordsUpToLen (m : Nat) : List Word :=
  (List.range (m + 1)).flatMap wordsOfLen

private theorem mem_allWordsUpToLen_iff (m : Nat) (w : Word) :
    w ∈ allWordsUpToLen m ↔ w.length ≤ m := by
  simp [allWordsUpToLen, List.mem_flatMap, mem_wordsOfLen_iff]

private theorem allWordsUpToLen_length_le (m : Nat) :
    (allWordsUpToLen m).length ≤ 2 ^ (m + 1) := by
  induction m with
  | zero => simp [allWordsUpToLen, wordsOfLen]
  | succ m ih =>
      have ih' : ((List.range (m + 1)).flatMap wordsOfLen).length ≤ 2 ^ (m + 1) := ih
      dsimp only [allWordsUpToLen]
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.length_append, wordsOfLen_length, pow_succ']
      omega

private def padMsg (M : Nat) (m : Word) : Word :=
  m ++ false :: List.replicate (M - m.length) true

private theorem padMsg_length {M : Nat} {m : Word} (hm : m.length ≤ M) :
    (padMsg M m).length = M + 1 := by
  simp [padMsg]; omega

private theorem padMsg_inj_aux : ∀ (k₁ k₂ : Nat) (a b : Word),
    List.replicate k₁ true ++ false :: a = List.replicate k₂ true ++ false :: b →
    k₁ = k₂ ∧ a = b := by
  intro k₁
  induction k₁ with
  | zero =>
      intro k₂ a b h
      cases k₂ with
      | zero => simpa using h
      | succ k₂ => simp [List.replicate_succ] at h
  | succ k₁ ih =>
      intro k₂ a b h
      cases k₂ with
      | zero => simp [List.replicate_succ] at h
      | succ k₂ =>
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
          obtain ⟨hk, hab⟩ := ih k₂ a b h
          exact ⟨congrArg Nat.succ hk, hab⟩

private theorem padMsg_inj {M : Nat} {m₁ m₂ : Word} (heq : padMsg M m₁ = padMsg M m₂) :
    m₁ = m₂ := by
  have hrev := congrArg List.reverse heq
  simp only [padMsg, List.reverse_append, List.reverse_cons, List.reverse_replicate,
    List.append_assoc] at hrev
  obtain ⟨_, hmr⟩ := padMsg_inj_aux (M - m₁.length) (M - m₂.length) m₁.reverse m₂.reverse
    (by simpa [List.append_assoc] using hrev)
  exact List.reverse_injective hmr

private theorem core_replicateFalse {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => List.replicate (f u).length false) := by
  obtain ⟨wf⟩ := hf
  have hf' : CorePolyTimeFn f := ⟨wf⟩
  have hfold := core_boundedIndexFold (budgetFn := f) (initFn := fun _ => [])
    (stepFn := fun _ _ acc => false :: acc) hf' (core_const [])
    (core_consBit_of (core_snd_of core_snd) false)
    (fun u k acc => k ≤ (f u).length ∧ acc.length = k)
    wf.coeff (max wf.deg 1)
    (fun u => ⟨Nat.zero_le _, rfl⟩)
    (fun u k acc hk ⟨_, ha⟩ => ⟨hk, by simp [ha]⟩)
    (fun u k acc ⟨hk, ha⟩ => by
      have h1u : 1 ≤ u.length + 1 := Nat.succ_pos _
      calc acc.length = k := ha
        _ ≤ (f u).length := hk
        _ ≤ wf.coeff * (u.length + 1) ^ wf.deg := wf.toPolyWitness.len_le u
        _ ≤ wf.coeff * (u.length + 1) ^ max wf.deg 1 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1u (le_max_left _ _)))
  refine hfold.of_eq fun u => ?_
  have hgen : ∀ (t : Nat) (acc : Word),
      (List.range t).foldl (fun a _ => false :: a) acc = List.replicate t false ++ acc := by
    intro t
    induction t with
    | zero => intro acc; simp
    | succ t ih =>
        intro acc
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
          List.replicate_succ]
        rfl
  rw [hgen, List.append_nil]

private def gsHit (msgFn V : Word → Word) (cRho kRho : Nat) (u st : Word) : Bool :=
  let xAdv := fstWord u
  let x := fstWord xAdv
  let rLW := List.replicate (cRho * (x.length + 1) ^ kRho) true
  let rL1W := true :: rLW
  let k2Len := btUnaryMul rLW rL1W
  let extra := sndWord u
  let m := fstWord (fstWord extra)
  let w := sndWord (fstWord extra)
  let t2W := sndWord extra
  let t2Len := btUnaryMul t2W rL1W
  let remK2 := fstWord (sndWord st)
  let remW := sndWord (sndWord st)
  let k2 := takeUnary t2Len (takeUnary k2Len remK2)
  let rhoK := fstWord remW
  decide (rhoK.length = rLW.length) &&
    (decide (gf2Hash rLW.length t2W.length k2 rhoK = List.replicate t2W.length false) &&
      (decide (msgFn (pairWord xAdv rhoK) = m) &&
        decide (V (pairWord xAdv (pairWord rhoK w)) = [true])))

private def gsFoldStep (msgFn V : Word → Word) (cRho kRho : Nat) (u _kW st : Word) : Word :=
  let x := fstWord (fstWord u)
  let rLW := List.replicate (cRho * (x.length + 1) ^ kRho) true
  let k2Len := btUnaryMul rLW (true :: rLW)
  let cnt := fstWord st
  let remK2 := fstWord (sndWord st)
  let remW := sndWord (sndWord st)
  let cnt' := if gsHit msgFn V cRho kRho u st = true then true :: cnt else cnt
  pairWord cnt' (pairWord (dropUnary k2Len remK2) (sndWord remW))

private theorem core_gsHit (msgFn V : Word → Word)
    (hmsg : BMPolyTimeFn msgFn) (hV : BMPolyTimeFn V) (cRho kRho : Nat) :
    CorePolyTimeFn (fun p => [gsHit msgFn V cRho kRho (fstWord p) (sndWord (sndWord p))]) := by
  have hxAdv := core_fst_of core_fst
  have hrLW := core_polyUnary cRho kRho (core_fst_of hxAdv)
  have hrL1W := core_consBit_of hrLW true
  have hextra := core_snd_of core_fst
  have ht2W := core_snd_of hextra
  have hremK2 := core_fst_of (core_snd_of (core_snd_of core_snd))
  have hrhoK := core_fst_of (core_snd_of (core_snd_of (core_snd_of core_snd)))
  have hk2 := core_takeUnary (core_btUnaryMul ht2W hrL1W)
    (core_takeUnary (core_btUnaryMul hrLW hrL1W) hremK2)
  have h1 : CorePolyTimeFn (fun p => [decide ((fstWord (sndWord (sndWord (sndWord (sndWord p))))).length =
      (List.replicate (cRho * ((fstWord (fstWord (fstWord p))).length + 1) ^ kRho) true).length)]) :=
    (core_eqBit (core_unaryId hrhoK) hrLW).of_eq fun p => by
      congr 1; apply decide_eq_decide.mpr
      exact ⟨fun h => by simpa using congrArg List.length h,
        fun h => by rw [h, List.length_replicate]⟩
  have h2 := core_eqBit (core_gf2Hash hrLW ht2W hk2 hrhoK) (core_replicateFalse ht2W)
  have h3 := core_eqBit (core_comp ((corePolyTimeFn_iff_bmPolyTimeFn msgFn).mpr hmsg)
    (core_pair hxAdv hrhoK)) (core_fst_of (core_fst_of hextra))
  have h4 := core_eqBit (core_comp ((corePolyTimeFn_iff_bmPolyTimeFn V).mpr hV)
    (core_pair hxAdv (core_pair hrhoK (core_snd_of (core_fst_of hextra))))) (core_const [true])
  exact (core_andBit h1 (core_andBit h2 (core_andBit h3 h4))).of_eq fun p => by
    dsimp only [gsHit]

private theorem core_gsFoldStep (msgFn V : Word → Word)
    (hmsg : BMPolyTimeFn msgFn) (hV : BMPolyTimeFn V) (cRho kRho : Nat) :
    CorePolyTimeFn (fun p => gsFoldStep msgFn V cRho kRho (fstWord p)
      (fstWord (sndWord p)) (sndWord (sndWord p))) := by
  have hx := core_fst_of (core_fst_of core_fst)
  have hrLW := core_polyUnary cRho kRho hx
  have hk2Len := core_btUnaryMul hrLW (core_consBit_of hrLW true)
  have hst := core_snd_of core_snd
  have hrem := core_snd_of hst
  have hhit := core_gsHit msgFn V hmsg hV cRho kRho
  have hcnt' := core_iteBool hhit (core_consBit_of (core_fst_of hst) true) (core_fst_of hst)
  exact (core_pair hcnt' (core_pair (core_dropUnary hk2Len (core_fst_of hrem))
    (core_snd_of (core_snd_of hrem)))).of_eq fun _ => rfl

private theorem foldl_range_gsFoldStep (msgFn V : Word → Word) (cRho kRho : Nat) (u : Word) :
    ∀ (t : Nat) (init : Word),
      (List.range t).foldl (fun st k => gsFoldStep msgFn V cRho kRho u (List.replicate k true) st)
        init = (fun st => gsFoldStep msgFn V cRho kRho u [] st)^[t] init := by
  intro t
  induction t with
  | zero => intro init; rfl
  | succ t ih =>
      intro init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Function.iterate_succ_apply']
      simp only [gsFoldStep]

private theorem gsFoldStep_length_inv (msgFn V : Word → Word) (cRho kRho : Nat)
    (u kW st : Word) {k M : Nat}
    (hinv : isPairWord st = true ∧ isPairWord (sndWord st) = true ∧
      (fstWord st).length ≤ k ∧ (fstWord (sndWord st)).length ≤ M ∧
      (sndWord (sndWord st)).length ≤ M) :
    isPairWord (gsFoldStep msgFn V cRho kRho u kW st) = true ∧
      isPairWord (sndWord (gsFoldStep msgFn V cRho kRho u kW st)) = true ∧
      (fstWord (gsFoldStep msgFn V cRho kRho u kW st)).length ≤ k + 1 ∧
      (fstWord (sndWord (gsFoldStep msgFn V cRho kRho u kW st))).length ≤ M ∧
      (sndWord (sndWord (gsFoldStep msgFn V cRho kRho u kW st))).length ≤ M := by
  rcases hinv with ⟨_, h2, h3, h4, h5⟩
  dsimp only [gsFoldStep]
  refine ⟨isPairWord_pairWord _ _, by rw [sndWord_pairWord]; exact isPairWord_pairWord _ _,
    ?_, ?_, ?_⟩
  · rw [fstWord_pairWord]
    by_cases hhit : gsHit msgFn V cRho kRho u st = true
    · simp only [hhit, ↓reduceIte, List.length_cons]; omega
    · simp only [hhit, Bool.false_eq_true, ↓reduceIte]; omega
  · rw [sndWord_pairWord, fstWord_pairWord, dropUnary_eq, List.length_drop]; omega
  · rw [sndWord_pairWord, sndWord_pairWord]
    have hle : (sndWord (sndWord (sndWord st))).length ≤ (sndWord (sndWord st)).length :=
      sndWord_length_le _
    exact hle.trans h5

private noncomputable def gsPackWitness (msgFn V : Word → Word)
    (x adv0 m w : Word) (d t₂ : Nat) : Nat → Word → Word
  | 0, _ => []
  | b + 1, remK2 =>
      let k2 := (remK2.take (d * (d + 1))).take (t₂ * (d + 1))
      let rho := if h : ∃ ρ ∈ wordsOfLen d,
          gf2Hash d t₂ k2 ρ = List.replicate t₂ false ∧
          msgFn (pairWord (pairWord x adv0) ρ) = m ∧
          V (pairWord (pairWord x adv0) (pairWord ρ w)) = [true] then
        Classical.choose h
      else []
      pairWord rho (gsPackWitness msgFn V x adv0 m w d t₂ b (remK2.drop (d * (d + 1))))

private theorem gsPackWitness_length_le (msgFn V : Word → Word)
    (x adv0 m w : Word) (d t₂ : Nat) :
    ∀ (b : Nat) (remK2 : Word),
      (gsPackWitness msgFn V x adv0 m w d t₂ b remK2).length ≤ b * (2 * d + 1) := by
  intro b
  induction b with
  | zero => intro _; simp [gsPackWitness]
  | succ b ih =>
      intro remK2
      dsimp only [gsPackWitness]
      rw [pairWord_length]
      have hrho : (if h : ∃ ρ ∈ wordsOfLen d,
          gf2Hash d t₂ ((remK2.take (d * (d + 1))).take (t₂ * (d + 1))) ρ = List.replicate t₂ false ∧
          msgFn (pairWord (pairWord x adv0) ρ) = m ∧
          V (pairWord (pairWord x adv0) (pairWord ρ w)) = [true] then
          Classical.choose h else []).length ≤ d := by
        split_ifs with h
        · exact ((mem_wordsOfLen_iff d _).mp (Classical.choose_spec h).1).le
        · simp
      have ih' := ih (remK2.drop (d * (d + 1)))
      calc 2 * (if h : ∃ ρ ∈ wordsOfLen d,
              gf2Hash d t₂ ((remK2.take (d * (d + 1))).take (t₂ * (d + 1))) ρ =
                List.replicate t₂ false ∧
              msgFn (pairWord (pairWord x adv0) ρ) = m ∧
              V (pairWord (pairWord x adv0) (pairWord ρ w)) = [true] then
            Classical.choose h else []).length +
            (gsPackWitness msgFn V x adv0 m w d t₂ b (remK2.drop (d * (d + 1)))).length + 1
          ≤ 2 * d + b * (2 * d + 1) + 1 := by gcongr
        _ = (b + 1) * (2 * d + 1) := by ring

private theorem gsFold_spec (msgFn V : Word → Word) (cRho kRho : Nat)
    (x adv0 m w : Word) (d t₂ : Nat) (hd : d = cRho * (x.length + 1) ^ kRho) :
    let t₂W := List.replicate t₂ true
    let u := pairWord (pairWord x adv0) (pairWord (pairWord m w) t₂W)
    (∀ (b : Nat) (cnt remK2 remW : Word),
      (fstWord ((fun st => gsFoldStep msgFn V cRho kRho u [] st)^[b]
          (pairWord cnt (pairWord remK2 remW)))).length ≤
        cnt.length + blockCount (fun k2 => decide (∃ ρ ∈ wordsOfLen d,
          gf2Hash d t₂ (k2.take (t₂ * (d + 1))) ρ = List.replicate t₂ false ∧
          msgFn (pairWord (pairWord x adv0) ρ) = m ∧
          V (pairWord (pairWord x adv0) (pairWord ρ w)) = [true]))
          (d * (d + 1)) b remK2) ∧
    (∀ (b : Nat) (cnt remK2 : Word),
      (fstWord ((fun st => gsFoldStep msgFn V cRho kRho u [] st)^[b]
          (pairWord cnt (pairWord remK2 (gsPackWitness msgFn V x adv0 m w d t₂ b remK2))))).length =
        cnt.length + blockCount (fun k2 => decide (∃ ρ ∈ wordsOfLen d,
          gf2Hash d t₂ (k2.take (t₂ * (d + 1))) ρ = List.replicate t₂ false ∧
          msgFn (pairWord (pairWord x adv0) ρ) = m ∧
          V (pairWord (pairWord x adv0) (pairWord ρ w)) = [true]))
          (d * (d + 1)) b remK2) := by
  intro t₂W u
  have ht2Mul : (btUnaryMul t₂W (true :: List.replicate d true)).length = t₂ * (d + 1) := by
    simp [t₂W, btUnaryMul_len]
  have hk2Mul : (btUnaryMul (List.replicate d true) (true :: List.replicate d true)).length =
      d * (d + 1) := by
    simp [btUnaryMul_len]
  constructor
  · intro b
    induction b with
    | zero => intro cnt remK2 remW; simp [blockCount, fstWord_pairWord]
    | succ b ih =>
        intro cnt remK2 remW
        rw [Function.iterate_succ_apply]
        let rk2 := remK2.take (d * (d + 1))
        let k2 := rk2.take (t₂ * (d + 1))
        let rhoK := fstWord remW
        let hit := decide (rhoK.length = d) &&
          (decide (gf2Hash d t₂ k2 rhoK = List.replicate t₂ false) &&
            (decide (msgFn (pairWord (pairWord x adv0) rhoK) = m) &&
              decide (V (pairWord (pairWord x adv0) (pairWord rhoK w)) = [true])))
        let cnt1 := if hit = true then true :: cnt else cnt
        have hstep_eq : gsFoldStep msgFn V cRho kRho u [] (pairWord cnt (pairWord remK2 remW)) =
            pairWord cnt1 (pairWord (remK2.drop (d * (d + 1))) (sndWord remW)) := by
          simp only [gsFoldStep, gsHit, u, cnt1, hit, rhoK, k2, rk2, fstWord_pairWord, sndWord_pairWord,
            ← hd, takeUnary_eq, dropUnary_eq, ht2Mul, hk2Mul, List.length_replicate, t₂W]
        rw [hstep_eq]
        have ih' := ih cnt1 (remK2.drop (d * (d + 1))) (sndWord remW)
        have hstep_bd : cnt1.length ≤ cnt.length +
            if decide (∃ ρ ∈ wordsOfLen d,
              gf2Hash d t₂ (rk2.take (t₂ * (d + 1))) ρ = List.replicate t₂ false ∧
              msgFn (pairWord (pairWord x adv0) ρ) = m ∧
              V (pairWord (pairWord x adv0) (pairWord ρ w)) = [true]) then 1 else 0 := by
          cases hhit : hit
          · dsimp only [cnt1]; rw [hhit]; simp
          · have hhit' := hhit
            simp only [hit, Bool.and_eq_true, decide_eq_true_eq] at hhit'
            have hmem : rhoK ∈ wordsOfLen d := (mem_wordsOfLen_iff d rhoK).mpr hhit'.1
            have hex : ∃ ρ ∈ wordsOfLen d,
                gf2Hash d t₂ (rk2.take (t₂ * (d + 1))) ρ = List.replicate t₂ false ∧
                msgFn (pairWord (pairWord x adv0) ρ) = m ∧
                V (pairWord (pairWord x adv0) (pairWord ρ w)) = [true] :=
              ⟨rhoK, hmem, hhit'.2.1, hhit'.2.2.1, hhit'.2.2.2⟩
            dsimp only [cnt1]; rw [hhit]
            simp only [↓reduceIte, List.length_cons, hex, decide_true]
            omega
        have hfin : blockCount (fun k2 => decide (∃ ρ ∈ wordsOfLen d,
            gf2Hash d t₂ (k2.take (t₂ * (d + 1))) ρ = List.replicate t₂ false ∧
            msgFn (pairWord (pairWord x adv0) ρ) = m ∧
            V (pairWord (pairWord x adv0) (pairWord ρ w)) = [true]))
            (d * (d + 1)) (b + 1) remK2 =
            (if decide (∃ ρ ∈ wordsOfLen d,
              gf2Hash d t₂ (rk2.take (t₂ * (d + 1))) ρ = List.replicate t₂ false ∧
              msgFn (pairWord (pairWord x adv0) ρ) = m ∧
              V (pairWord (pairWord x adv0) (pairWord ρ w)) = [true]) then 1 else 0) +
            blockCount (fun k2 => decide (∃ ρ ∈ wordsOfLen d,
              gf2Hash d t₂ (k2.take (t₂ * (d + 1))) ρ = List.replicate t₂ false ∧
              msgFn (pairWord (pairWord x adv0) ρ) = m ∧
              V (pairWord (pairWord x adv0) (pairWord ρ w)) = [true]))
            (d * (d + 1)) b (remK2.drop (d * (d + 1))) := rfl
        rw [hfin]
        exact ih'.trans (by omega)
  · intro b
    induction b with
    | zero => intro cnt remK2; simp [blockCount, fstWord_pairWord]
    | succ b ih =>
        intro cnt remK2
        rw [Function.iterate_succ_apply]
        let rk2 := remK2.take (d * (d + 1))
        let k2 := rk2.take (t₂ * (d + 1))
        let remW := gsPackWitness msgFn V x adv0 m w d t₂ (b + 1) remK2
        let rhoK := fstWord remW
        let hit := decide (rhoK.length = d) &&
          (decide (gf2Hash d t₂ k2 rhoK = List.replicate t₂ false) &&
            (decide (msgFn (pairWord (pairWord x adv0) rhoK) = m) &&
              decide (V (pairWord (pairWord x adv0) (pairWord rhoK w)) = [true])))
        let cnt1 := if hit = true then true :: cnt else cnt
        have hstep_eq : gsFoldStep msgFn V cRho kRho u [] (pairWord cnt (pairWord remK2 remW)) =
            pairWord cnt1 (pairWord (remK2.drop (d * (d + 1)))
              (gsPackWitness msgFn V x adv0 m w d t₂ b (remK2.drop (d * (d + 1))))) := by
          simp only [gsFoldStep, gsHit, u, cnt1, hit, rhoK, k2, rk2, fstWord_pairWord, sndWord_pairWord,
            ← hd, takeUnary_eq, dropUnary_eq, ht2Mul, hk2Mul, List.length_replicate, t₂W]
          congr 2; simp only [remW, gsPackWitness, sndWord_pairWord]
        rw [hstep_eq, ih cnt1 (remK2.drop (d * (d + 1)))]
        have hfin : blockCount (fun k2 => decide (∃ ρ ∈ wordsOfLen d,
            gf2Hash d t₂ (k2.take (t₂ * (d + 1))) ρ = List.replicate t₂ false ∧
            msgFn (pairWord (pairWord x adv0) ρ) = m ∧
            V (pairWord (pairWord x adv0) (pairWord ρ w)) = [true]))
            (d * (d + 1)) (b + 1) remK2 =
            (if decide (∃ ρ ∈ wordsOfLen d,
              gf2Hash d t₂ (rk2.take (t₂ * (d + 1))) ρ = List.replicate t₂ false ∧
              msgFn (pairWord (pairWord x adv0) ρ) = m ∧
              V (pairWord (pairWord x adv0) (pairWord ρ w)) = [true]) then 1 else 0) +
            blockCount (fun k2 => decide (∃ ρ ∈ wordsOfLen d,
              gf2Hash d t₂ (k2.take (t₂ * (d + 1))) ρ = List.replicate t₂ false ∧
              msgFn (pairWord (pairWord x adv0) ρ) = m ∧
              V (pairWord (pairWord x adv0) (pairWord ρ w)) = [true]))
            (d * (d + 1)) b (remK2.drop (d * (d + 1))) := rfl
        rw [hfin]
        by_cases hex : ∃ ρ ∈ wordsOfLen d,
            gf2Hash d t₂ k2 ρ = List.replicate t₂ false ∧
            msgFn (pairWord (pairWord x adv0) ρ) = m ∧
            V (pairWord (pairWord x adv0) (pairWord ρ w)) = [true]
        · have hrho_spec := Classical.choose_spec hex
          have hch : (Classical.choose hex).length = d := (mem_wordsOfLen_iff d _).mp hrho_spec.1
          have hrho_eq : rhoK = Classical.choose hex := by
            simp [rhoK, remW, gsPackWitness, k2, rk2, hex]
          have hhit_t : hit = true := by
            simp [hit, hrho_eq, hch, hrho_spec.2.1, hrho_spec.2.2.1, hrho_spec.2.2.2]
          simp [cnt1, hhit_t, show ∃ ρ ∈ wordsOfLen d,
            gf2Hash d t₂ (rk2.take (t₂ * (d + 1))) ρ = List.replicate t₂ false ∧
            msgFn (pairWord (pairWord x adv0) ρ) = m ∧
            V (pairWord (pairWord x adv0) (pairWord ρ w)) = [true] from hex]
          omega
        · have hhit_f : hit = false := by
            cases hhit : hit
            · rfl
            · have hhit' := hhit
              simp only [hit, Bool.and_eq_true, decide_eq_true_eq] at hhit'
              exact absurd ⟨rhoK, (mem_wordsOfLen_iff d rhoK).mpr hhit'.1,
                hhit'.2.1, hhit'.2.2.1, hhit'.2.2.2⟩ hex
          simp [cnt1, hhit_f, show ¬ ∃ ρ ∈ wordsOfLen d,
            gf2Hash d t₂ (rk2.take (t₂ * (d + 1))) ρ = List.replicate t₂ false ∧
            msgFn (pairWord (pairWord x adv0) ρ) = m ∧
            V (pairWord (pairWord x adv0) (pairWord ρ w)) = [true] from hex]

private def gsKey1MaxW (cRho kRho cM kM : Nat) (x : Word) : Word :=
  btUnaryMul (List.replicate (cRho * (x.length + 1) ^ kRho) true)
    (true :: true :: List.replicate (cM * (x.length + 1) ^ kM) true)

private def gsFoldU (z : Word) : Word :=
  let x := fstWord (fstWord z)
  let xAdv := pairWord x (fstWord (sndWord (fstWord z)))
  let wFull := sndWord (sndWord z)
  let kW := fstWord wFull
  let m := fstWord (sndWord wFull)
  let w := fstWord (sndWord (sndWord wFull))
  let t2W := dropUnary [true, true, true, true] kW
  pairWord xAdv (pairWord (pairWord m w) t2W)

private def gsInitFold (cRho kRho cM kM : Nat) (z : Word) : Word :=
  let x := fstWord (fstWord z)
  let r := fstWord (sndWord z)
  let slots := sndWord (sndWord (sndWord (sndWord (sndWord z))))
  pairWord [] (pairWord (dropUnary (gsKey1MaxW cRho kRho cM kM x) r) slots)

private def gsAMVerif (msgFn V : Word → Word) (cRho kRho cM kM cw kw cB kB : Nat)
    (z : Word) : Word :=
  let x := fstWord (fstWord z)
  let shiftW := sndWord (sndWord (fstWord z))
  let r := fstWord (sndWord z)
  let wFull := sndWord (sndWord z)
  let kW := fstWord wFull
  let m := fstWord (sndWord wFull)
  let w := fstWord (sndWord (sndWord wFull))
  let dW := List.replicate (cRho * (x.length + 1) ^ kRho) true
  let mLenW := List.replicate (cM * (x.length + 1) ^ kM) true
  let mwW := List.replicate (cw * (x.length + 1) ^ kw) true
  let sBW := List.replicate (cB * (x.length + 1) ^ kB) true
  let sB2W := List.replicate (2 * cB * (x.length + 1) ^ kB) true
  let t1W := dropUnary shiftW (dropUnary kW dW)
  let dPad1W := true :: true :: mLenW
  let key1MaxW := gsKey1MaxW cRho kRho cM kM x
  let key1 := takeUnary (btUnaryMul t1W dPad1W) (takeUnary key1MaxW r)
  let mPad := m ++ false :: dropUnary m mLenW
  let c1 := unaryLe kW dW && (unaryLe (List.replicate m.length true) mLenW &&
    (unaryLe (List.replicate w.length true) mwW &&
      decide (gf2Hash (true :: mLenW).length t1W.length key1 mPad =
        List.replicate t1W.length false)))
  let finFold := (List.range sB2W.length).foldl
    (fun st k => gsFoldStep msgFn V cRho kRho (gsFoldU z) (List.replicate k true) st)
    (gsInitFold cRho kRho cM kM z)
  [c1 && unaryLe sBW (fstWord finFold)]

private theorem gsAMVerif_bmp (msgFn V : Word → Word)
    (hmsg : BMPolyTimeFn msgFn) (hV : BMPolyTimeFn V)
    (cRho kRho cM kM cw kw cB kB : Nat) :
    BMPolyTimeFn (gsAMVerif msgFn V cRho kRho cM kM cw kw cB kB) := by
  refine (corePolyTimeFn_iff_bmPolyTimeFn _).mp ?_
  have hx : CorePolyTimeFn fun z => fstWord (fstWord z) := core_fst_of core_fst
  have hxAdv := core_pair hx (core_fst_of (core_snd_of core_fst))
  have hsh := core_snd_of (core_snd_of core_fst)
  have hr := core_fst_of core_snd
  have hwFull := core_snd_of core_snd
  have hkW := core_fst_of hwFull
  have hm := core_fst_of (core_snd_of hwFull)
  have hw := core_fst_of (core_snd_of (core_snd_of hwFull))
  have hsl := core_snd_of (core_snd_of (core_snd_of hwFull))
  have hdW := core_polyUnary cRho kRho hx
  have hmLenW := core_polyUnary cM kM hx
  have hmwW := core_polyUnary cw kw hx
  have hsBW := core_polyUnary cB kB hx
  have hsB2W := core_polyUnary (2 * cB) kB hx
  have ht1W := core_dropUnary hsh (core_dropUnary hkW hdW)
  have ht2W := core_dropUnary (core_const [true, true, true, true]) hkW
  have hdPadW := core_consBit_of hmLenW true
  have hdPad1W := core_consBit_of hdPadW true
  have hkey1MaxW : CorePolyTimeFn (fun z => gsKey1MaxW cRho kRho cM kM (fstWord (fstWord z))) :=
    (core_btUnaryMul hdW hdPad1W).of_eq fun _ => rfl
  have hkey1 := core_takeUnary (core_btUnaryMul ht1W hdPad1W) (core_takeUnary hkey1MaxW hr)
  have hmPad := core_append hm (core_consBit_of (core_dropUnary hm hmLenW) false)
  have hc1a := core_unaryLe hkW hdW
  have hc1b := core_unaryLe (core_unaryId hm) hmLenW
  have hc1c := core_unaryLe (core_unaryId hw) hmwW
  have hc1d := core_eqBit (core_gf2Hash hdPadW ht1W hkey1 hmPad) (core_replicateFalse ht1W)
  have hc1 := core_andBit hc1a (core_andBit hc1b (core_andBit hc1c hc1d))
  have huFold : CorePolyTimeFn gsFoldU :=
    (core_pair hxAdv (core_pair (core_pair hm hw) ht2W)).of_eq fun _ => rfl
  have hinitFold : CorePolyTimeFn (gsInitFold cRho kRho cM kM) :=
    (core_pair (core_const []) (core_pair (core_dropUnary hkey1MaxW hr) hsl)).of_eq fun _ => rfl
  have hstep : CorePolyTimeFn (fun p => gsFoldStep msgFn V cRho kRho
      (gsFoldU (fstWord p)) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_comp (core_gsFoldStep msgFn V hmsg hV cRho kRho)
      (core_pair (core_comp huFold core_fst) core_snd)).of_eq fun p => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  let Inv (z : Word) (k : Nat) (st : Word) : Prop :=
    k ≤ (List.replicate (2 * cB * ((fstWord (fstWord z)).length + 1) ^ kB) true).length ∧
      isPairWord st = true ∧ isPairWord (sndWord st) = true ∧ (fstWord st).length ≤ k ∧
      (fstWord (sndWord st)).length ≤ z.length ∧ (sndWord (sndWord st)).length ≤ z.length
  have hfold := core_boundedIndexFold
    (budgetFn := fun z => List.replicate (2 * cB * ((fstWord (fstWord z)).length + 1) ^ kB) true)
    (initFn := gsInitFold cRho kRho cM kM)
    (stepFn := fun z kW st => gsFoldStep msgFn V cRho kRho (gsFoldU z) kW st)
    hsB2W hinitFold hstep Inv (4 * cB + 7) (max kB 1)
    (fun z => ⟨Nat.zero_le _, isPairWord_pairWord _ _,
      by rw [gsInitFold, sndWord_pairWord]; exact isPairWord_pairWord _ _, by simp [gsInitFold],
      by simp only [gsInitFold, sndWord_pairWord, fstWord_pairWord, dropUnary_eq, List.length_drop]
         exact (Nat.sub_le ..).trans ((fstWord_length_le _).trans (sndWord_length_le z)),
      by simp only [gsInitFold, sndWord_pairWord]
         exact (sndWord_length_le _).trans ((sndWord_length_le _).trans
           ((sndWord_length_le _).trans ((sndWord_length_le _).trans (sndWord_length_le z))))⟩)
    (fun z k st hk ⟨_, h1, h2, h3, h4, h5⟩ => by
      rw [List.length_replicate] at hk
      refine ⟨?_, gsFoldStep_length_inv msgFn V cRho kRho _ _ st ⟨h1, h2, h3, h4, h5⟩⟩
      rw [List.length_replicate]; exact hk)
    (fun z k st ⟨hk, h1, h2, h3, h4, h5⟩ => by
      have hp_eq : pairWord (fstWord st) (sndWord st) = st := by
        simpa only [isPairWord, beq_iff_eq] using h1
      have hp_snd : pairWord (fstWord (sndWord st)) (sndWord (sndWord st)) = sndWord st := by
        simpa only [isPairWord, beq_iff_eq] using h2
      have hlen1 : st.length = 2 * (fstWord st).length + (sndWord st).length + 1 := by
        conv_lhs => rw [← hp_eq]; exact pairWord_length _ _
      have hlen2 : (sndWord st).length =
          2 * (fstWord (sndWord st)).length + (sndWord (sndWord st)).length + 1 := by
        conv_lhs => rw [← hp_snd]; exact pairWord_length _ _
      have h1z : 1 ≤ z.length + 1 := Nat.succ_pos _
      have hx_le : (fstWord (fstWord z)).length ≤ z.length :=
        (fstWord_length_le _).trans (fstWord_length_le z)
      have hkl : k ≤ 2 * cB * (z.length + 1) ^ max kB 1 := by
        rw [List.length_replicate] at hk
        exact hk.trans (Nat.mul_le_mul_left (2 * cB)
          ((Nat.pow_le_pow_left (by omega) kB).trans
            (Nat.pow_le_pow_right h1z (le_max_left kB 1))))
      have hzl : z.length + 1 ≤ (z.length + 1) ^ max kB 1 := Nat.le_self_pow (by omega) _
      calc st.length ≤ 2 * k + 3 * z.length + 2 := by omega
        _ ≤ 2 * (2 * cB * (z.length + 1) ^ max kB 1) + 3 * (z.length + 1) ^ max kB 1 := by omega
        _ = (4 * cB + 3) * (z.length + 1) ^ max kB 1 := by ring
        _ ≤ (4 * cB + 7) * (z.length + 1) ^ max kB 1 := by gcongr; omega)
  exact (core_andBit hc1 (core_unaryLe hsBW (core_fst_of hfold))).of_eq fun z => by
    dsimp only [gsAMVerif]

private theorem gs_exp_beat_params (cRho0 kRho0 : Nat) :
    ∃ cS : Nat, 1 ≤ cS ∧ ∀ n : Nat, 1 ≤ n →
      2 ^ 24 * (2 * cS * cRho0 * n ^ (2 * kRho0 + 1) + 1) ^ 2 * 16 ^ (cS * n) ≤
        18 ^ (cS * n) := by
  let E := 2 * kRho0 + 1
  let A := 2 * cRho0 + 1
  let C := 2 * Nat.log 2 A + 40
  let c0 := C + 2 * E + 40
  refine ⟨12 * c0, by omega, fun n hn => ?_⟩
  have hAn : 2 * (12 * c0) * cRho0 * n ^ E + 1 ≤ 12 * A * c0 * n ^ E := by
    have h1 : 1 ≤ c0 * n ^ E := Nat.mul_pos (by omega) (Nat.pow_pos hn)
    have h12 : 1 ≤ 12 * c0 * n ^ E := by
      calc 1 ≤ c0 * n ^ E := h1
        _ ≤ 12 * (c0 * n ^ E) := Nat.le_mul_of_pos_left _ (by omega)
        _ = 12 * c0 * n ^ E := by ring
    calc 2 * (12 * c0) * cRho0 * n ^ E + 1
        = 12 * (2 * cRho0) * c0 * n ^ E + 1 := by ring
      _ ≤ 12 * (2 * cRho0) * c0 * n ^ E + 12 * c0 * n ^ E := Nat.add_le_add_left h12 _
      _ = 12 * A * c0 * n ^ E := by dsimp [A]; ring
  have hlog : A < 2 ^ (Nat.log 2 A + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two A
  have hA2 : 2 ^ 24 * 144 * A ^ 2 ≤ 2 ^ C := by
    calc 2 ^ 24 * 144 * A ^ 2 ≤ 2 ^ 24 * 2 ^ 8 * (2 ^ (Nat.log 2 A + 1)) ^ 2 := by gcongr; omega
      _ = 2 ^ (2 * Nat.log 2 A + 34) := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
      _ ≤ 2 ^ C := Nat.pow_le_pow_right (by omega) (by dsimp [C]; omega)
  have hc0 : c0 ^ 2 ≤ 2 ^ c0 := by
    have h6 : c0 ^ 2 ≤ c0 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    exact h6.trans (pow2_ge_pow6 c0 (by dsimp [c0]; omega))
  have hn2 : n ^ (2 * E) ≤ 2 ^ (2 * E * n) := by
    have hn_le : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
    calc n ^ (2 * E) ≤ (2 ^ n) ^ (2 * E) := Nat.pow_le_pow_left hn_le _
      _ = 2 ^ (2 * E * n) := by rw [← pow_mul, Nat.mul_comm]
  have hmain : 2 ^ 24 * (2 * (12 * c0) * cRho0 * n ^ E + 1) ^ 2 ≤ 2 ^ (2 * c0 * n) := by
    calc 2 ^ 24 * (2 * (12 * c0) * cRho0 * n ^ E + 1) ^ 2
        ≤ 2 ^ 24 * (12 * A * c0 * n ^ E) ^ 2 := by gcongr
      _ = (2 ^ 24 * 144 * A ^ 2) * c0 ^ 2 * n ^ (2 * E) := by rw [pow_mul]; ring
      _ ≤ 2 ^ C * 2 ^ c0 * 2 ^ (2 * E * n) := by gcongr
      _ = 2 ^ (C + c0 + 2 * E * n) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (2 * c0 * n) := by
          refine Nat.pow_le_pow_right (by omega) ?_
          have hCn : C ≤ C * n := Nat.le_mul_of_pos_right _ hn
          have hc0n : c0 ≤ c0 * n := Nat.le_mul_of_pos_right _ hn
          have : C + 2 * E ≤ c0 := by dsimp [c0]; omega
          nlinarith
  exact (Nat.mul_le_mul_right _ hmain).trans
    (pow16_mul_le_pow18 (12 * c0 * n) (2 * c0 * n) (le_of_eq (by ring)))

private theorem ip2_bucket_pigeonhole (d : Nat) (sz : Nat → Nat)
    (hsum : 3 * 2 ^ d ≤ 4 * ((List.range (d + 1)).map sz).sum) :
    ∃ k ≤ d, 3 * 2 ^ d ≤ 4 * (d + 1) * sz k := by
  by_contra hnone
  push Not at hnone
  have hlt : ((List.range (d + 1)).map sz).sum * (4 * (d + 1)) < (d + 1) * (3 * 2 ^ d) := by
    have hpt : ∀ k ∈ List.range (d + 1), 4 * (d + 1) * sz k ≤ 3 * 2 ^ d - 1 := fun k hk =>
      Nat.le_pred_of_lt (hnone k (Nat.lt_succ_iff.mp (List.mem_range.mp hk)))
    have hsum_lt : ((List.range (d + 1)).map fun k => 4 * (d + 1) * sz k).sum ≤
        ((List.range (d + 1)).length) * (3 * 2 ^ d - 1) := by
      have : ∀ xs : List Nat, (∀ k ∈ xs, 4 * (d + 1) * sz k ≤ 3 * 2 ^ d - 1) →
          (xs.map fun k => 4 * (d + 1) * sz k).sum ≤ xs.length * (3 * 2 ^ d - 1) := by
        intro xs
        induction xs with
        | nil => simp
        | cons a as ih =>
            intro ha
            have ha1 : 4 * (d + 1) * sz a ≤ 3 * 2 ^ d - 1 := ha a List.mem_cons_self
            have ha2 : (as.map fun k => 4 * (d + 1) * sz k).sum ≤ as.length * (3 * 2 ^ d - 1) :=
              ih (fun k hk => ha k (List.mem_cons_of_mem _ hk))
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            calc 4 * (d + 1) * sz a + (as.map fun k => 4 * (d + 1) * sz k).sum
                ≤ (3 * 2 ^ d - 1) + as.length * (3 * 2 ^ d - 1) := Nat.add_le_add ha1 ha2
              _ = (as.length + 1) * (3 * 2 ^ d - 1) := by ring
      exact this _ hpt
    have hmul : ((List.range (d + 1)).map fun k => 4 * (d + 1) * sz k).sum =
        4 * (d + 1) * ((List.range (d + 1)).map sz).sum :=
      bt_sum_const_mul_nat (List.range (d + 1)) (4 * (d + 1)) sz
    rw [hmul, List.length_range] at hsum_lt
    have hpos : 1 ≤ 3 * 2 ^ d := by have := Nat.two_pow_pos d; omega
    calc ((List.range (d + 1)).map sz).sum * (4 * (d + 1))
        = 4 * (d + 1) * ((List.range (d + 1)).map sz).sum := by ring
      _ ≤ (d + 1) * (3 * 2 ^ d - 1) := hsum_lt
      _ < (d + 1) * (3 * 2 ^ d) := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.succ_pos d)
  nlinarith

private theorem bt_sum_single_range (d k v : Nat) (hk : k ≤ d) :
    ((List.range (d + 1)).map fun j => if j = k then v else 0).sum = v := by
  induction d with
  | zero => simp [Nat.le_zero.mp hk]
  | succ d ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · simp [Nat.ne_of_gt hlt, ih (Nat.lt_succ_iff.mp hlt)]
      · have h0 : ((List.range (d + 1)).map fun j => if j = d + 1 then v else 0) =
            (List.range (d + 1)).map fun _ => 0 :=
          List.map_congr_left fun j hj => by
            have hj' := List.mem_range.mp hj
            simp [show j ≠ d + 1 by omega]
        rw [h0, bt_sum_map_const_nat]
        simp

private theorem bt_sum_nat_bucket (ms : List Word) (cnt : Word → Nat) (d : Nat)
    (hbd : ∀ m ∈ ms, cnt m ≤ 2 ^ d) :
    (ms.map cnt).sum ≤ ((List.range (d + 1)).map fun k =>
      (ms.filter fun m => decide (1 ≤ cnt m ∧ Nat.log 2 (cnt m) = k)).length * 2 ^ (k + 1)).sum := by
  have hpart : (ms.map cnt).sum = ((List.range (d + 1)).map fun k =>
      (ms.map fun m => if 1 ≤ cnt m ∧ Nat.log 2 (cnt m) = k then cnt m else 0).sum).sum := by
    rw [fw_sum_comm]
    refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
    by_cases h0 : cnt m = 0
    · simp [h0]
    · have h1 : 1 ≤ cnt m := Nat.pos_of_ne_zero h0
      have hk : Nat.log 2 (cnt m) ≤ d :=
        (Nat.log_mono_right (hbd m hm)).trans_eq (Nat.log_pow Nat.one_lt_two d)
      have heq : ((List.range (d + 1)).map fun k =>
          if 1 ≤ cnt m ∧ Nat.log 2 (cnt m) = k then cnt m else 0) =
          (List.range (d + 1)).map fun k => if k = Nat.log 2 (cnt m) then cnt m else 0 :=
        List.map_congr_left fun k _ => by
          by_cases he : k = Nat.log 2 (cnt m) <;> simp [h1, he, eq_comm]
      rw [heq, bt_sum_single_range d (Nat.log 2 (cnt m)) (cnt m) hk]
  rw [hpart]
  refine List.sum_le_sum fun k _ => ?_
  clear hpart hbd
  induction ms with
  | nil => simp
  | cons m ms ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      by_cases hk : 1 ≤ cnt m ∧ Nat.log 2 (cnt m) = k
      · have hlt : cnt m < 2 ^ (k + 1) := hk.2 ▸ Nat.lt_pow_succ_log_self Nat.one_lt_two (cnt m)
        simp only [hk, and_self, ↓reduceIte, decide_true, List.length_cons, Nat.succ_mul]
        omega
      · simp only [hk, ↓reduceIte, decide_false, Bool.false_eq_true, Nat.zero_add]
        exact ih

private theorem blockCount_take_eq (P : Word → Bool) (m : Nat) :
    ∀ (t : Nat) (xs : Word), blockCount P m t (xs.take (t * m)) = blockCount P m t xs := by
  intro t
  induction t with
  | zero => intro _; simp [blockCount]
  | succ t ih =>
      intro xs
      simp only [blockCount]
      have hlen : m ≤ (t + 1) * m := Nat.le_mul_of_pos_left m (Nat.succ_pos t)
      rw [List.take_take, Nat.min_eq_left hlen, List.drop_take,
        show (t + 1) * m - m = t * m by rw [Nat.succ_mul]; omega, ih (xs.drop m)]

private theorem dropUnary_replicate_true (a : Word) (M : Nat) :
    dropUnary a (List.replicate M true) = List.replicate (M - a.length) true := by
  rw [dropUnary_eq]
  exact List.drop_replicate

private theorem nodup_length_le_of_sub {α : Type} [DecidableEq α] {xs ys : List α}
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  have hsubF : xs.toFinset ⊆ ys.toFinset := Finset.subset_iff.mpr fun x hx =>
    List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
  have hcard := Finset.card_le_card hsubF
  rw [List.toFinset_card_of_nodup hnd] at hcard
  exact hcard.trans (List.toFinset_card_le ys)

private theorem list_filter_map_sum_le {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat) :
    ((xs.filter p).map f).sum ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases p a <;> simp <;> omega

private theorem list_len_mul_le_sum {α : Type} (xs : List α) (f : α → Nat) (c : Nat)
    (hc : ∀ x ∈ xs, c ≤ f x) : xs.length * c ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      have ha := hc a List.mem_cons_self
      have has := ih (fun x hx => hc x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega

private theorem gs_wAM_len_le (k mLen wLen slotsLen d M mw s2 cRho kRho cM kM cw kw cB kB N kwAM : Nat)
    (hN1 : 1 ≤ N)
    (hkRho : kRho ≤ kwAM) (hkM : kM ≤ kwAM) (hkw : kw ≤ kwAM) (hkBR : kB + kRho ≤ kwAM)
    (hd : d = cRho * N ^ kRho) (hM : M = cM * N ^ kM) (hmw : mw = cw * N ^ kw)
    (hs2 : s2 = cB * N ^ kB)
    (hkd : k ≤ d) (hmM : mLen ≤ M) (hwmw : wLen ≤ mw) (hsl : slotsLen ≤ 2 * s2 * (2 * d + 1)) :
    2 * k + (2 * mLen + (2 * wLen + slotsLen + 1) + 1) + 1 ≤
      (2 * cRho + 2 * cM + 2 * cw + 4 * cB * (2 * cRho + 1) + 20) * N ^ kwAM := by
  have h1k : 1 ≤ N ^ kwAM := Nat.one_le_pow _ _ hN1
  have h1r : 1 ≤ N ^ kRho := Nat.one_le_pow _ _ hN1
  have hk_bd : d ≤ cRho * N ^ kwAM := by
    rw [hd]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 hkRho)
  have hm_bd : M ≤ cM * N ^ kwAM := by
    rw [hM]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 hkM)
  have hmw_bd : mw ≤ cw * N ^ kwAM := by
    rw [hmw]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 hkw)
  have hs2d_bd : 2 * s2 * (2 * d + 1) ≤ 4 * cB * (2 * cRho + 1) * N ^ kwAM := by
    have h2d1 : 2 * d + 1 ≤ (2 * cRho + 1) * N ^ kRho := by
      rw [hd]; nlinarith
    have h1 : 2 * s2 * (2 * d + 1) ≤ 2 * (cB * N ^ kB) * ((2 * cRho + 1) * N ^ kRho) := by
      rw [hs2]; exact Nat.mul_le_mul_left _ h2d1
    have h2 : 2 * (cB * N ^ kB) * ((2 * cRho + 1) * N ^ kRho) =
        2 * cB * (2 * cRho + 1) * N ^ (kB + kRho) := by
      rw [pow_add]; ring
    have h3 : 2 * cB * (2 * cRho + 1) * N ^ (kB + kRho) ≤
        4 * cB * (2 * cRho + 1) * N ^ kwAM := by
      calc 2 * cB * (2 * cRho + 1) * N ^ (kB + kRho)
          ≤ 4 * cB * (2 * cRho + 1) * N ^ (kB + kRho) := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        _ ≤ 4 * cB * (2 * cRho + 1) * N ^ kwAM :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 hkBR)
    exact (h1.trans_eq h2).trans h3
  have h3le : 3 ≤ 20 * N ^ kwAM := by nlinarith
  calc 2 * k + (2 * mLen + (2 * wLen + slotsLen + 1) + 1) + 1
      ≤ 2 * d + 2 * M + 2 * mw + 2 * s2 * (2 * d + 1) + 3 := by omega
    _ ≤ 2 * (cRho * N ^ kwAM) + 2 * (cM * N ^ kwAM) + 2 * (cw * N ^ kwAM) +
          4 * cB * (2 * cRho + 1) * N ^ kwAM + 20 * N ^ kwAM := by omega
    _ = (2 * cRho + 2 * cM + 2 * cw + 4 * cB * (2 * cRho + 1) + 20) * N ^ kwAM := by ring

private theorem gsAMVerif_spec (msgFn V : Word → Word)
    (cRho kRho cM kM cw kw cB kB k d M mw s2 shift K1 : Nat)
    (x adv0 r m w slots : Word)
    (hd : cRho * (x.length + 1) ^ kRho = d)
    (hM : cM * (x.length + 1) ^ kM = M)
    (hmw : cw * (x.length + 1) ^ kw = mw)
    (hs2 : cB * (x.length + 1) ^ kB = s2)
    (hK1 : d * (M + 2) = K1)
    (hk : k ≤ d) (hm : m.length ≤ M) (hw : w.length ≤ mw) :
    gsAMVerif msgFn V cRho kRho cM kM cw kw cB kB
      (pairWord (pairWord x (pairWord adv0 (List.replicate shift true)))
        (pairWord r (pairWord (List.replicate k true) (pairWord m (pairWord w slots))))) = [true] ↔
      gf2Hash (M + 1) ((d - k) - shift) (r.take (((d - k) - shift) * (M + 2)))
        (padMsg M m) = List.replicate ((d - k) - shift) false ∧
      s2 ≤ (fstWord ((fun st => gsFoldStep msgFn V cRho kRho
        (pairWord (pairWord x adv0) (pairWord (pairWord m w) (List.replicate (k - 4) true)))
        [] st)^[2 * s2] (pairWord [] (pairWord (r.drop K1) slots)))).length := by
  have hkt1 : ((d - k) - shift) * (M + 2) ≤ d * (M + 2) :=
    Nat.mul_le_mul_right _ (Nat.sub_le .. |>.trans (Nat.sub_le ..))
  have hbt1 : (btUnaryMul (List.replicate ((d - k) - shift) true)
      (true :: true :: List.replicate M true)).length = ((d - k) - shift) * (M + 2) := by
    simp [btUnaryMul_len]
  have hgsKey_len : (gsKey1MaxW cRho kRho cM kM x).length = d * (M + 2) := by
    simp [gsKey1MaxW, btUnaryMul_len, hd, hM]
  have hkey1_eq : takeUnary (btUnaryMul (List.replicate ((d - k) - shift) true)
      (true :: true :: List.replicate M true)) (takeUnary (gsKey1MaxW cRho kRho cM kM x) r) =
      r.take (((d - k) - shift) * (M + 2)) := by
    rw [takeUnary_eq, takeUnary_eq, hbt1, hgsKey_len, List.take_take, Nat.min_eq_left hkt1]
  have hpad_eq : m ++ false :: dropUnary m (List.replicate M true) = padMsg M m := by
    rw [dropUnary_replicate_true]; rfl
  have h2s2 : 2 * cB * (x.length + 1) ^ kB = 2 * s2 := by rw [← hs2]; ring
  simp only [gsAMVerif, gsFoldU, gsInitFold,
    fstWord_pairWord, sndWord_pairWord, dropUnary_eq, List.drop_replicate,
    List.length_replicate, List.length_cons, foldl_range_gsFoldStep, List.cons.injEq, and_true,
    Bool.and_eq_true, unaryLe_eq, decide_eq_true_eq]
  rw [hd, hM, hmw, hs2, h2s2, hkey1_eq, hgsKey_len, hK1]
  simp only [hk, hm, hw, true_and]
  exact Iff.rfl

private theorem gs_soundness_badLarge_ub
    (d M rAMLen shift : Nat) (allM : List Word) (optS : Word → List Word)
    (hshift2 : 2 ^ shift ≤ 256 * (d + 1))
    (hrAM_d : d * (M + 2) ≤ rAMLen)
    (hsum_bd : 2 ^ 24 * (d + 1) ^ 2 * (allM.map fun m => (optS m).length).sum ≤ 2 ^ d) :
    let badLargeK : Nat → Word → Bool := fun k r =>
      let t₁ := (d - k) - shift
      decide (∃ m ∈ allM, 1 ≤ (optS m).length ∧ 2 ^ k ≤ 64 * (optS m).length ∧
        gf2Hash (M + 1) t₁ (r.take (t₁ * (M + 2))) (padMsg M m) = List.replicate t₁ false)
    let badLarge : Word → Bool := fun r => (List.range (d + 1)).any fun k => badLargeK k r
    6 * ((wordsOfLen rAMLen).filter badLarge).length ≤ 2 ^ rAMLen := by
  intro badLargeK badLarge
  let optSum := (allM.map fun m => (optS m).length).sum
  have hsumL := bt_filter_exists_le_sum (wordsOfLen rAMLen) (List.range (d + 1))
    (fun r k => badLargeK k r)
  have hk_ub : ∀ k ∈ List.range (d + 1),
      6 * (d + 1) * ((wordsOfLen rAMLen).filter fun r => badLargeK k r).length ≤ 2 ^ rAMLen := by
    intro k hk
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
    let t₁ := (d - k) - shift
    let Lk := allM.filter fun m => decide (1 ≤ (optS m).length ∧ 2 ^ k ≤ 64 * (optS m).length)
    have hLk_bd : 2 ^ 18 * (d + 1) ^ 2 * Lk.length ≤ 2 ^ (d - k) := by
      have hsum_lk : (Lk.map fun m => (optS m).length).sum ≤
          (allM.map fun m => (optS m).length).sum :=
        list_filter_map_sum_le allM _ _
      have hmul_sum : Lk.length * 2 ^ k ≤ 64 * (Lk.map fun m => (optS m).length).sum := by
        have hlen := list_len_mul_le_sum Lk (fun m => 64 * (optS m).length) (2 ^ k)
          (fun m hm => (decide_eq_true_eq.mp (List.mem_filter.mp hm).2).2)
        have h64 : (Lk.map fun m => 64 * (optS m).length).sum =
            64 * (Lk.map fun m => (optS m).length).sum :=
          bt_sum_const_mul_nat Lk 64 (fun m => (optS m).length)
        exact hlen.trans_eq h64
      have hmul2k : 2 ^ k * (2 ^ 18 * (d + 1) ^ 2 * Lk.length) ≤ 2 ^ k * 2 ^ (d - k) := by
        have hle_sum : 2 ^ 18 * (d + 1) ^ 2 * (64 * (Lk.map fun m => (optS m).length).sum) ≤
            2 ^ 18 * (d + 1) ^ 2 * (64 * optSum) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 64 hsum_lk)
        calc 2 ^ k * (2 ^ 18 * (d + 1) ^ 2 * Lk.length)
            = 2 ^ 18 * (d + 1) ^ 2 * (Lk.length * 2 ^ k) := by ring
          _ ≤ 2 ^ 18 * (d + 1) ^ 2 * (64 * (Lk.map fun m => (optS m).length).sum) :=
              Nat.mul_le_mul_left _ hmul_sum
          _ ≤ 2 ^ 18 * (d + 1) ^ 2 * (64 * optSum) := hle_sum
          _ = 2 ^ 24 * (d + 1) ^ 2 * optSum := by ring
          _ ≤ 2 ^ d := hsum_bd
          _ = 2 ^ k * 2 ^ (d - k) := by rw [← pow_add, Nat.add_sub_of_le hkd]
      exact Nat.le_of_mul_le_mul_left hmul2k (Nat.two_pow_pos k)
    by_cases hle_sh : d - k ≤ shift
    · have hLk0 : Lk.length = 0 := by
        have hpow_le : 2 ^ (d - k) ≤ 2 ^ shift := Nat.pow_le_pow_right (by omega) hle_sh
        have hlt : 2 ^ (d - k) < 2 ^ 18 * (d + 1) ^ 2 := by
          have hd1 : 1 ≤ d + 1 := Nat.succ_pos d
          have h256 : 256 * (d + 1) < 2 ^ 18 * ((d + 1) * (d + 1)) := by
            have ha : 256 * (d + 1) ≤ 256 * ((d + 1) * (d + 1)) :=
              Nat.mul_le_mul_left 256 (Nat.le_mul_of_pos_right _ hd1)
            have hb : 256 * ((d + 1) * (d + 1)) < 2 ^ 18 * ((d + 1) * (d + 1)) :=
              Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos hd1 hd1)
            exact ha.trans_lt hb
          rw [← sq] at h256
          exact (hpow_le.trans hshift2).trans_lt h256
        by_contra hnz
        have hpos : 1 ≤ Lk.length := Nat.pos_of_ne_zero hnz
        have hmul : 2 ^ 18 * (d + 1) ^ 2 ≤ 2 ^ 18 * (d + 1) ^ 2 * Lk.length :=
          Nat.le_mul_of_pos_right (2 ^ 18 * (d + 1) ^ 2) hpos
        exact absurd (hmul.trans hLk_bd) (Nat.not_le_of_gt hlt)
      have hLk_nil : Lk = [] := List.length_eq_zero_iff.mp hLk0
      have hempty : (wordsOfLen rAMLen).filter (fun r => badLargeK k r) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r _
        simp only [badLargeK, decide_eq_true_eq]
        rintro ⟨m, hm1, hm2, hm3, _⟩
        have hmem : m ∈ Lk := List.mem_filter.mpr ⟨hm1, decide_eq_true ⟨hm2, hm3⟩⟩
        rw [hLk_nil] at hmem
        simp at hmem
      simp [hempty]
    · have hgt : shift < d - k := Nat.lt_of_not_ge hle_sh
      have hdk_eq : d - k = t₁ + shift := (Nat.sub_add_cancel (Nat.le_of_lt hgt)).symm
      have hLk_t1 : 6 * (d + 1) * Lk.length ≤ 2 ^ t₁ := by
        have h1 : 2 ^ shift * (6 * (d + 1) * Lk.length) ≤ 2 ^ shift * 2 ^ t₁ := by
          have h256 : 2 ^ shift * (6 * (d + 1)) ≤ 2 ^ 18 * (d + 1) ^ 2 := by
            have h1 : 2 ^ shift * (6 * (d + 1)) ≤ 256 * (d + 1) * (6 * (d + 1)) :=
              Nat.mul_le_mul_right _ hshift2
            have h2 : 256 * (d + 1) * (6 * (d + 1)) = (256 * 6) * (d + 1) ^ 2 := by ring
            have h3 : (256 * 6 : Nat) ≤ 2 ^ 18 := by decide
            exact (h1.trans_eq h2).trans (Nat.mul_le_mul_right _ h3)
          calc 2 ^ shift * (6 * (d + 1) * Lk.length)
              = (2 ^ shift * (6 * (d + 1))) * Lk.length := by ring
            _ ≤ 2 ^ 18 * (d + 1) ^ 2 * Lk.length := Nat.mul_le_mul_right _ h256
            _ ≤ 2 ^ (d - k) := hLk_bd
            _ = 2 ^ shift * 2 ^ t₁ := by rw [hdk_eq, pow_add, Nat.mul_comm]
        exact Nat.le_of_mul_le_mul_left h1 (Nat.two_pow_pos shift)
      have hany := gf2Hash_zero_any_ub (M + 1) t₁ (Lk.map (padMsg M))
      rw [List.length_map] at hany
      have h6k : 6 * (d + 1) * ((wordsOfLen (t₁ * (M + 2))).filter fun key =>
          decide (1 ≤ gf2ZeroCount (M + 1) t₁ (Lk.map (padMsg M)) key)).length ≤
          2 ^ (t₁ * (M + 2)) := by
        calc 6 * (d + 1) * _ ≤ 6 * (d + 1) * (Lk.length * 2 ^ (t₁ * (M + 1))) :=
              Nat.mul_le_mul_left _ hany
          _ = (6 * (d + 1) * Lk.length) * 2 ^ (t₁ * (M + 1)) := by ring
          _ ≤ 2 ^ t₁ * 2 ^ (t₁ * (M + 1)) := Nat.mul_le_mul_right _ hLk_t1
          _ = 2 ^ (t₁ + t₁ * (M + 1)) := by rw [← pow_add]
          _ = 2 ^ (t₁ * (M + 2)) := by congr 1; ring
      have ht1_len : t₁ * (M + 2) ≤ rAMLen := by
        have : t₁ ≤ d := (Nat.sub_le ..).trans (Nat.sub_le ..)
        exact (Nat.mul_le_mul_right (M + 2) this).trans hrAM_d
      obtain ⟨rem1, hrem1⟩ := Nat.exists_eq_add_of_le ht1_len
      have hcongr : ((wordsOfLen rAMLen).filter fun r => badLargeK k r) =
          ((wordsOfLen (t₁ * (M + 2) + rem1)).filter fun r =>
            decide (1 ≤ gf2ZeroCount (M + 1) t₁ (Lk.map (padMsg M))
              (r.take (t₁ * (M + 2))))) := by
        rw [← hrem1]
        refine List.filter_congr fun r _ => ?_
        apply Bool.eq_iff_iff.mpr
        dsimp only [badLargeK]
        rw [decide_eq_true_eq, decide_eq_true_eq, gf2ZeroCount, Nat.one_le_iff_ne_zero,
          ← Nat.pos_iff_ne_zero, List.length_pos_iff_exists_mem]
        simp only [Lk, List.mem_filter, List.mem_map, decide_eq_true_eq]
        constructor
        · rintro ⟨m, hm1, hm2, hm3, hgf⟩
          exact ⟨padMsg M m, ⟨m, ⟨hm1, hm2, hm3⟩, rfl⟩, hgf⟩
        · rintro ⟨z, ⟨m, ⟨hm1, hm2, hm3⟩, rfl⟩, hgf⟩
          exact ⟨m, hm1, hm2, hm3, hgf⟩
      have hwt := wordsOfLen_take_filter (t₁ * (M + 2)) rem1
        (fun key => decide (1 ≤ gf2ZeroCount (M + 1) t₁ (Lk.map (padMsg M)) key))
      rw [hcongr, hwt]
      let cnt1 := ((wordsOfLen (t₁ * (M + 2))).filter fun key =>
        decide (1 ≤ gf2ZeroCount (M + 1) t₁ (Lk.map (padMsg M)) key)).length
      calc 6 * (d + 1) * (2 ^ rem1 * cnt1) = 2 ^ rem1 * (6 * (d + 1) * cnt1) := by ring
        _ ≤ 2 ^ rem1 * 2 ^ (t₁ * (M + 2)) := Nat.mul_le_mul_left _ h6k
        _ = 2 ^ (t₁ * (M + 2) + rem1) := by rw [← pow_add]; ring
        _ = 2 ^ rAMLen := by rw [← hrem1]
  have hmul_sum : 6 * (d + 1) * ((wordsOfLen rAMLen).filter badLarge).length ≤
      (d + 1) * 2 ^ rAMLen := by
    have h1 := Nat.mul_le_mul_left (6 * (d + 1)) hsumL
    have hdist : 6 * (d + 1) * ((List.range (d + 1)).map fun k =>
        ((wordsOfLen rAMLen).filter fun r => badLargeK k r).length).sum =
        ((List.range (d + 1)).map fun k =>
          6 * (d + 1) * ((wordsOfLen rAMLen).filter fun r => badLargeK k r).length).sum :=
      (bt_sum_const_mul_nat (List.range (d + 1)) (6 * (d + 1)) _).symm
    refine h1.trans (hdist ▸ ?_)
    have hle_s : ((List.range (d + 1)).map fun k =>
        6 * (d + 1) * ((wordsOfLen rAMLen).filter fun r => badLargeK k r).length).sum ≤
        ((List.range (d + 1)).map fun _ => 2 ^ rAMLen).sum :=
      List.sum_le_sum fun k hk => hk_ub k hk
    exact hle_s.trans_eq (by rw [bt_sum_map_const_nat, List.length_range])
  have hfinal : (d + 1) * (6 * ((wordsOfLen rAMLen).filter badLarge).length) ≤
      (d + 1) * 2 ^ rAMLen := by
    calc (d + 1) * (6 * _) = 6 * (d + 1) * _ := by ring
      _ ≤ (d + 1) * 2 ^ rAMLen := hmul_sum
  exact Nat.le_of_mul_le_mul_left hfinal (Nat.succ_pos d)

private theorem list_trips_length {α β γ : Type} (xs : List α) (ys : List β) (zs : List γ) :
    (xs.flatMap fun x => ys.flatMap fun y => zs.map fun z => (x, y, z)).length =
      xs.length * (ys.length * zs.length) := by
  have h1 : ∀ x : α, (ys.flatMap fun y => zs.map fun z => (x, y, z)).length =
      ys.length * zs.length := fun x => by
    induction ys with
    | nil => simp
    | cons _ _ ih => simp [ih, Nat.succ_mul]; omega
  induction xs with
  | nil => simp
  | cons x _ ih => simp [h1 x, ih, Nat.succ_mul]; omega

private theorem gs_soundness_badSmall_ub (msgFn V : Word → Word)
    (d M mw s₂ K1 rAMLen : Nat) (x adv0 : Word)
    (allTrips : List (Nat × Word × Word)) (S_mw : Word → Word → List Word)
    (hS_def : ∀ m w, S_mw m w = (wordsOfLen d).filter fun ρ =>
      decide (msgFn (pairWord (pairWord x adv0) ρ) = m ∧
        V (pairWord (pairWord x adv0) (pairWord ρ w)) = [true]))
    (hallTrips_le : ∀ t ∈ allTrips, t.1 ≤ d)
    (hallTrips_len : allTrips.length ≤ (d + 1) * 2 ^ (M + 1) * 2 ^ (mw + 1))
    (hs2_beat : (d + 1) * 2 ^ (M + 1) * 2 ^ (mw + 1) * 16 ^ s₂ * 2 ^ 16 ≤ 18 ^ s₂)
    (hr_exp_hit : ∀ (k : Nat) (m w : Word) (P2 : Word → Bool),
      5 ≤ k → k ≤ d →
      3 * ((wordsOfLen ((k - 4) * (d + 1))).filter fun k2 =>
        decide (1 ≤ gf2ZeroCount d (k - 4) ((wordsOfLen d).filter fun ρ =>
          decide (msgFn (pairWord (pairWord x adv0) ρ) = m ∧
            V (pairWord (pairWord x adv0) (pairWord ρ w)) = [true])) k2)).length ≤
        2 ^ ((k - 4) * (d + 1)) →
      P2 = (fun k2 => decide (∃ ρ ∈ wordsOfLen d,
        gf2Hash d (k - 4) (k2.take ((k - 4) * (d + 1))) ρ = List.replicate (k - 4) false ∧
        msgFn (pairWord (pairWord x adv0) ρ) = m ∧
        V (pairWord (pairWord x adv0) (pairWord ρ w)) = [true])) →
      18 ^ s₂ * ((wordsOfLen rAMLen).filter fun r =>
        decide (s₂ ≤ blockCount P2 (d * (d + 1)) (2 * s₂) (r.drop K1))).length ≤
        16 ^ s₂ * 2 ^ rAMLen) :
    let badSmallT : (Nat × Word × Word) → Word → Bool := fun ⟨k, m, w⟩ r =>
      decide (5 ≤ k ∧ 64 * (S_mw m w).length < 2 ^ k ∧
        s₂ ≤ blockCount (fun k2 => decide (∃ ρ ∈ wordsOfLen d,
          gf2Hash d (k - 4) (k2.take ((k - 4) * (d + 1))) ρ = List.replicate (k - 4) false ∧
          msgFn (pairWord (pairWord x adv0) ρ) = m ∧
          V (pairWord (pairWord x adv0) (pairWord ρ w)) = [true]))
          (d * (d + 1)) (2 * s₂) (r.drop K1))
    let badSmall : Word → Bool := fun r => allTrips.any fun t => badSmallT t r
    6 * ((wordsOfLen rAMLen).filter badSmall).length ≤ 2 ^ rAMLen := by
  intro badSmallT badSmall
  have hsumS := bt_filter_exists_le_sum (wordsOfLen rAMLen) allTrips (fun r t => badSmallT t r)
  have ht_ub : ∀ t ∈ allTrips,
      18 ^ s₂ * ((wordsOfLen rAMLen).filter fun r => badSmallT t r).length ≤
        16 ^ s₂ * 2 ^ rAMLen := by
    rintro ⟨k, m, w⟩ ht
    have hk_le : k ≤ d := hallTrips_le (k, m, w) ht
    by_cases hcond : 5 ≤ k ∧ 64 * (S_mw m w).length < 2 ^ k
    · let t₂ := k - 4
      have h3_any : 3 * ((wordsOfLen (t₂ * (d + 1))).filter fun k2 =>
          decide (1 ≤ gf2ZeroCount d t₂ ((wordsOfLen d).filter fun ρ =>
            decide (msgFn (pairWord (pairWord x adv0) ρ) = m ∧
              V (pairWord (pairWord x adv0) (pairWord ρ w)) = [true])) k2)).length ≤
          2 ^ (t₂ * (d + 1)) := by
        have hany := gf2Hash_zero_any_ub d t₂ (S_mw m w)
        rw [hS_def m w] at hany
        have h4 : 4 * (S_mw m w).length ≤ 2 ^ t₂ := by
          have h2k_eq : 2 ^ k = 16 * 2 ^ t₂ := by
            rw [show (16 : Nat) = 2 ^ 4 by rfl, ← pow_add, Nat.add_sub_of_le (by omega)]
          omega
        rw [hS_def m w] at h4
        let S' := (wordsOfLen d).filter fun ρ =>
          decide (msgFn (pairWord (pairWord x adv0) ρ) = m ∧
            V (pairWord (pairWord x adv0) (pairWord ρ w)) = [true])
        calc 3 * ((wordsOfLen (t₂ * (d + 1))).filter fun k2 =>
                decide (1 ≤ gf2ZeroCount d t₂ S' k2)).length
            ≤ 3 * (S'.length * 2 ^ (t₂ * d)) := Nat.mul_le_mul_left 3 hany
          _ ≤ (4 * S'.length) * 2 ^ (t₂ * d) := by
              rw [← Nat.mul_assoc]
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 3 ≤ 4))
          _ ≤ 2 ^ t₂ * 2 ^ (t₂ * d) := Nat.mul_le_mul_right _ h4
          _ = 2 ^ (t₂ * (d + 1)) := by rw [← pow_add]; congr 1; ring
      have hexp := hr_exp_hit k m w (fun k2 => decide (∃ ρ ∈ wordsOfLen d,
        gf2Hash d t₂ (k2.take (t₂ * (d + 1))) ρ = List.replicate t₂ false ∧
        msgFn (pairWord (pairWord x adv0) ρ) = m ∧
        V (pairWord (pairWord x adv0) (pairWord ρ w)) = [true]))
        hcond.1 hk_le h3_any rfl
      have hcongr_t : ((wordsOfLen rAMLen).filter fun r => badSmallT (k, m, w) r) =
          ((wordsOfLen rAMLen).filter fun r =>
            decide (s₂ ≤ blockCount (fun k2 => decide (∃ ρ ∈ wordsOfLen d,
              gf2Hash d t₂ (k2.take (t₂ * (d + 1))) ρ = List.replicate t₂ false ∧
              msgFn (pairWord (pairWord x adv0) ρ) = m ∧
              V (pairWord (pairWord x adv0) (pairWord ρ w)) = [true]))
              (d * (d + 1)) (2 * s₂) (r.drop K1))) := by
        refine List.filter_congr fun r _ => ?_
        simp only [badSmallT, hcond.1, hcond.2, t₂, true_and]
      rw [hcongr_t]
      exact hexp
    · have hempty : (wordsOfLen rAMLen).filter (fun r => badSmallT (k, m, w) r) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r _
        simp only [badSmallT, decide_eq_true_eq]
        exact fun h => hcond ⟨h.1, h.2.1⟩
      simp [hempty]
  have h18_sum : 18 ^ s₂ * ((wordsOfLen rAMLen).filter badSmall).length ≤
      allTrips.length * (16 ^ s₂ * 2 ^ rAMLen) := by
    have h1 := Nat.mul_le_mul_left (18 ^ s₂) hsumS
    have hdist : 18 ^ s₂ * (allTrips.map fun t =>
        ((wordsOfLen rAMLen).filter fun r => badSmallT t r).length).sum =
        (allTrips.map fun t =>
          18 ^ s₂ * ((wordsOfLen rAMLen).filter fun r => badSmallT t r).length).sum :=
      (bt_sum_const_mul_nat allTrips (18 ^ s₂) _).symm
    refine h1.trans (hdist ▸ ?_)
    have hle_s : (allTrips.map fun t =>
        18 ^ s₂ * ((wordsOfLen rAMLen).filter fun r => badSmallT t r).length).sum ≤
        (allTrips.map fun _ => 16 ^ s₂ * 2 ^ rAMLen).sum :=
      List.sum_le_sum fun t ht => ht_ub t ht
    exact hle_s.trans_eq (bt_sum_map_const_nat allTrips _)
  have h18_6 : 18 ^ s₂ * (6 * ((wordsOfLen rAMLen).filter badSmall).length) ≤
      18 ^ s₂ * 2 ^ rAMLen := by
    have h6le : 6 ≤ 2 ^ 16 := by decide
    have hmul_all : 6 * (allTrips.length * (16 ^ s₂ * 2 ^ rAMLen)) ≤
        2 ^ 16 * ((d + 1) * 2 ^ (M + 1) * 2 ^ (mw + 1) * (16 ^ s₂ * 2 ^ rAMLen)) :=
      Nat.mul_le_mul h6le (Nat.mul_le_mul_right _ hallTrips_len)
    calc 18 ^ s₂ * (6 * ((wordsOfLen rAMLen).filter badSmall).length)
        = 6 * (18 ^ s₂ * ((wordsOfLen rAMLen).filter badSmall).length) := by ring
      _ ≤ 6 * (allTrips.length * (16 ^ s₂ * 2 ^ rAMLen)) := Nat.mul_le_mul_left 6 h18_sum
      _ ≤ 2 ^ 16 * ((d + 1) * 2 ^ (M + 1) * 2 ^ (mw + 1) * (16 ^ s₂ * 2 ^ rAMLen)) := hmul_all
      _ = ((d + 1) * 2 ^ (M + 1) * 2 ^ (mw + 1) * 16 ^ s₂ * 2 ^ 16) * 2 ^ rAMLen := by ring
      _ ≤ 18 ^ s₂ * 2 ^ rAMLen := Nat.mul_le_mul_right _ hs2_beat
  exact Nat.le_of_mul_le_mul_left h18_6 (pow_pos (by omega) s₂)

private theorem bt_iterate_congr {α : Type} {f g : α → α} (h : ∀ a, f a = g a) :
    ∀ (n : Nat) (a : α), f^[n] a = g^[n] a
  | 0, _ => rfl
  | n + 1, a => by rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h, bt_iterate_congr h n]

private theorem gsAMVerif_soundness_unpack (msgFn V : Word → Word)
    (cRho kRho cM kM cw kw cB kB d M mw s2 shift K1 : Nat)
    (x adv0 r wAM : Word)
    (hd : cRho * (x.length + 1) ^ kRho = d)
    (hM : cM * (x.length + 1) ^ kM = M)
    (hmw : cw * (x.length + 1) ^ kw = mw)
    (hs2 : cB * (x.length + 1) ^ kB = s2)
    (hK1 : d * (M + 2) = K1)
    (hacc : gsAMVerif msgFn V cRho kRho cM kM cw kw cB kB
      (pairWord (pairWord x (pairWord adv0 (List.replicate shift true)))
        (pairWord r wAM)) = [true]) :
    let kW := fstWord wAM
    let k := kW.length
    let m := fstWord (sndWord wAM)
    let w := fstWord (sndWord (sndWord wAM))
    let slots := sndWord (sndWord (sndWord wAM))
    let t₁ := (d - k) - shift
    let t₂ := k - 4
    k ≤ d ∧ m.length ≤ M ∧ w.length ≤ mw ∧
      gf2Hash (M + 1) t₁ (r.take (t₁ * (M + 2))) (padMsg M m) = List.replicate t₁ false ∧
      s2 ≤ (fstWord ((fun st => gsFoldStep msgFn V cRho kRho
        (pairWord (pairWord x adv0) (pairWord (pairWord m w) (List.replicate t₂ true)))
        [] st)^[2 * s2] (pairWord [] (pairWord (r.drop K1) slots)))).length := by
  intro kW k m w slots t₁ t₂
  have hbt1 : (btUnaryMul (List.replicate t₁ true)
      (true :: true :: List.replicate M true)).length = t₁ * (M + 2) := by
    simp [btUnaryMul_len]
  have hgsKey_len : (gsKey1MaxW cRho kRho cM kM x).length = d * (M + 2) := by
    simp [gsKey1MaxW, btUnaryMul_len, hd, hM]
  have hkt1 : t₁ * (M + 2) ≤ d * (M + 2) :=
    Nat.mul_le_mul_right _ ((Nat.sub_le (d - k) shift).trans (Nat.sub_le d k))
  have h2s2 : 2 * cB * (x.length + 1) ^ kB = 2 * s2 := by rw [← hs2]; ring
  have hkW_drop : (kW.drop 4).length = t₂ := List.length_drop
  have hfold_eq_t2 : ∀ st, gsFoldStep msgFn V cRho kRho
      (pairWord (pairWord x adv0) (pairWord (pairWord m w) (kW.drop 4))) [] st =
      gsFoldStep msgFn V cRho kRho
        (pairWord (pairWord x adv0) (pairWord (pairWord m w)
          (List.replicate t₂ true))) [] st := by
    intro st
    simp only [gsFoldStep, gsHit, fstWord_pairWord, sndWord_pairWord, hkW_drop,
      List.length_replicate]
    congr 1; simp only [takeUnary_eq, btUnaryMul_len, List.length_cons, hkW_drop,
      List.length_replicate]
  have hfold_iter : (fun st => gsFoldStep msgFn V cRho kRho
      (pairWord (pairWord x adv0) (pairWord (pairWord m w) (kW.drop 4))) [] st)^[2 * s2]
      (pairWord [] (pairWord (r.drop K1) slots)) =
      (fun st => gsFoldStep msgFn V cRho kRho
        (pairWord (pairWord x adv0) (pairWord (pairWord m w)
          (List.replicate t₂ true))) [] st)^[2 * s2]
        (pairWord [] (pairWord (r.drop K1) slots)) :=
    bt_iterate_congr hfold_eq_t2 (2 * s2) _
  have hpad_eq : m ++ false :: List.replicate (M - m.length) true = padMsg M m := rfl
  simp only [gsAMVerif, gsFoldU, gsInitFold,
    fstWord_pairWord, sndWord_pairWord, takeUnary_eq, btUnaryMul_len, dropUnary_eq,
    List.length_drop, List.length_replicate, List.length_cons, List.length_nil,
    foldl_range_gsFoldStep, List.cons.injEq, and_true, Bool.and_eq_true, unaryLe_eq,
    decide_eq_true_eq, and_assoc] at hacc
  simp only [show ∀ a : Nat, a + 1 + 1 = a + 2 from fun _ => rfl,
    show (0 + 1 + 1 + 1 + 1 : Nat) = 4 from rfl] at hacc
  rw [hgsKey_len, hd, hM, hmw, hs2, h2s2, hK1, List.drop_replicate, hpad_eq] at hacc
  rcases hacc with ⟨hkd, hmM, hwmw, hgf, hs2f⟩
  refine ⟨hkd, hmM, hwmw, ?_, ?_⟩
  · rw [List.take_take, ← hK1, Nat.min_eq_left hkt1] at hgf
    exact hgf
  · rw [← hfold_iter]
    exact hs2f

private theorem gs_soundness_imp_bad (msgFn V : Word → Word)
    (cRho kRho cM kM cw kw cB kB d M mw s₂ shift K1 rAMLen mwAM : Nat)
    (x adv0 advFull0 : Word)
    (advF_eq : advFull0 = pairWord adv0 (List.replicate shift true))
    (hd : cRho * (x.length + 1) ^ kRho = d)
    (hM : cM * (x.length + 1) ^ kM = M)
    (hmw : cw * (x.length + 1) ^ kw = mw)
    (hs2 : cB * (x.length + 1) ^ kB = s₂)
    (hK1 : d * (M + 2) = K1)
    (hs2_pos : 1 ≤ s₂)
    (allM allW : List Word) (allTrips : List (Nat × Word × Word))
    (hallM_mem : ∀ m, m ∈ allM ↔ m.length ≤ M)
    (hallW_mem : ∀ w, w ∈ allW ↔ w.length ≤ mw)
    (hallTrips_mem : ∀ k m w, k ≤ d → m ∈ allM → w ∈ allW → (k, m, w) ∈ allTrips)
    (optW : Word → Word)
    (S_mw : Word → Word → List Word)
    (hS_def : ∀ m w, S_mw m w = (wordsOfLen d).filter fun ρ =>
      decide (msgFn (pairWord (pairWord x adv0) ρ) = m ∧
        V (pairWord (pairWord x adv0) (pairWord ρ w)) = [true]))
    (hopt_ge : ∀ m w, w.length ≤ mw → (S_mw m w).length ≤ (S_mw m (optW m)).length) :
    let badLargeK : Nat → Word → Bool := fun k r =>
      let t₁ := (d - k) - shift
      decide (∃ m ∈ allM, 1 ≤ (S_mw m (optW m)).length ∧ 2 ^ k ≤ 64 * (S_mw m (optW m)).length ∧
        gf2Hash (M + 1) t₁ (r.take (t₁ * (M + 2))) (padMsg M m) = List.replicate t₁ false)
    let badLarge : Word → Bool := fun r => (List.range (d + 1)).any fun k => badLargeK k r
    let badSmallT : (Nat × Word × Word) → Word → Bool := fun ⟨k, m, w⟩ r =>
      decide (5 ≤ k ∧ 64 * (S_mw m w).length < 2 ^ k ∧
        s₂ ≤ blockCount (fun k2 => decide (∃ ρ ∈ wordsOfLen d,
          gf2Hash d (k - 4) (k2.take ((k - 4) * (d + 1))) ρ = List.replicate (k - 4) false ∧
          msgFn (pairWord (pairWord x adv0) ρ) = m ∧
          V (pairWord (pairWord x adv0) (pairWord ρ w)) = [true]))
          (d * (d + 1)) (2 * s₂) (r.drop K1))
    let badSmall : Word → Bool := fun r => allTrips.any fun t => badSmallT t r
    ((wordsOfLen rAMLen).filter fun r =>
      @decide (∃ w : Word, w.length ≤ mwAM ∧
        gsAMVerif msgFn V cRho kRho cM kM cw kw cB kB
          (pairWord (pairWord x advFull0) (pairWord r w)) = [true])
        (Classical.propDecidable _)).length ≤
      ((wordsOfLen rAMLen).filter fun r => badLarge r || badSmall r).length := by
  intro badLargeK badLarge badSmallT badSmall
  refine filter_length_le_of_imp _ _ _ fun r hr hwin => ?_
  obtain ⟨wAM, _, hVacc⟩ := @decide_eq_true_eq _ (Classical.propDecidable _) |>.mp hwin
  rw [advF_eq] at hVacc
  let k := (fstWord wAM).length
  let m := fstWord (sndWord wAM)
  let w := fstWord (sndWord (sndWord wAM))
  let slots := sndWord (sndWord (sndWord wAM))
  let t₁ := (d - k) - shift
  let t₂ := k - 4
  obtain ⟨hkd, hmM, hwmw, hgf1', hs2_fold⟩ :=
    gsAMVerif_soundness_unpack msgFn V cRho kRho cM kM cw kw cB kB d M mw s₂ shift K1
      x adv0 r wAM hd hM hmw hs2 hK1 hVacc
  have hm_mem : m ∈ allM := (hallM_mem m).mpr hmM
  have hw_mem : w ∈ allW := (hallW_mem w).mpr hwmw
  have hbc_ge : s₂ ≤ blockCount (fun k2 => decide (∃ ρ ∈ wordsOfLen d,
      gf2Hash d t₂ (k2.take (t₂ * (d + 1))) ρ = List.replicate t₂ false ∧
      msgFn (pairWord (pairWord x adv0) ρ) = m ∧
      V (pairWord (pairWord x adv0) (pairWord ρ w)) = [true]))
      (d * (d + 1)) (2 * s₂) (r.drop K1) := by
    have hup := (gsFold_spec msgFn V cRho kRho x adv0 m w d t₂ hd.symm).1
      (2 * s₂) [] (r.drop K1) slots
    rw [List.length_nil, Nat.zero_add] at hup
    exact hs2_fold.trans hup
  have hS_pos_mw : 1 ≤ (S_mw m w).length := by
    by_contra h0
    have hzero_bc : ∀ (t : Nat) (xs : Word),
        blockCount (fun k2 => decide (∃ ρ ∈ wordsOfLen d,
          gf2Hash d t₂ (k2.take (t₂ * (d + 1))) ρ = List.replicate t₂ false ∧
          msgFn (pairWord (pairWord x adv0) ρ) = m ∧
          V (pairWord (pairWord x adv0) (pairWord ρ w)) = [true]))
          (d * (d + 1)) t xs = 0 := by
      intro t; induction t with
      | zero => intro _; simp [blockCount]
      | succ t ih =>
          intro xs
          have hnone : ¬ ∃ ρ ∈ wordsOfLen d,
              gf2Hash d t₂ ((xs.take (d * (d + 1))).take (t₂ * (d + 1))) ρ =
                List.replicate t₂ false ∧
              msgFn (pairWord (pairWord x adv0) ρ) = m ∧
              V (pairWord (pairWord x adv0) (pairWord ρ w)) = [true] := by
            rintro ⟨ρ, hρd, _, hrm, hrV⟩
            have hmem : ρ ∈ S_mw m w := by
              rw [hS_def]; exact List.mem_filter.mpr ⟨hρd, decide_eq_true ⟨hrm, hrV⟩⟩
            have hpos := List.length_pos_iff_exists_mem.mpr ⟨ρ, hmem⟩
            omega
          rw [blockCount]
          split_ifs with h
          · exact absurd (decide_eq_true_eq.mp h) hnone
          · simp [ih (xs.drop (d * (d + 1)))]
    have hbc0 := hzero_bc (2 * s₂) (r.drop K1)
    omega
  by_cases hbig : 2 ^ k ≤ 64 * (S_mw m w).length
  · have hopt_m := hopt_ge m w hwmw
    have hk_mem : k ∈ List.range (d + 1) := List.mem_range.mpr (Nat.lt_succ_of_le hkd)
    have hL : badLarge r = true := List.any_eq_true.mpr ⟨k, hk_mem, decide_eq_true ⟨m, hm_mem,
      hS_pos_mw.trans hopt_m, hbig.trans (Nat.mul_le_mul_left 64 hopt_m), hgf1'⟩⟩
    simp [hL]
  · have hlt_big : 64 * (S_mw m w).length < 2 ^ k := Nat.lt_of_not_ge hbig
    have hk5 : 5 ≤ k := by
      by_contra hk4
      have h2k_le : 2 ^ k ≤ 32 :=
        (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : k ≤ 5)).trans_eq (by decide)
      omega
    have ht_mem : (k, m, w) ∈ allTrips := hallTrips_mem k m w hkd hm_mem hw_mem
    have hS : badSmall r = true := List.any_eq_true.mpr ⟨(k, m, w), ht_mem,
      decide_eq_true ⟨hk5, hlt_big, hbc_ge⟩⟩
    simp [hS]

set_option maxHeartbeats 400000 in
/-- **Goldwasser–Sipser Private-to-Public Coin Compilation (`IP[2]/poly ⊆ AM/poly`):**
every language in `PrivateIP2` belongs to `InCoreAMPoly`. -/
theorem privateIP2_implies_inCoreAMPoly {L : Word → Bool} (hIP2 : PrivateIP2 L) :
    InCoreAMPoly L := by
  rcases hIP2 with ⟨msgFn0, V0, ca, ka, cRho0, kRho0, cw0, kw0, adv,
    hmsg0, hV0, hadv, hspec0⟩
  obtain ⟨cS, hcS_pos, hcS_beat⟩ := gs_exp_beat_params cRho0 kRho0
  obtain ⟨msgFn, V, cw, kw, hmsg, hV, hspec⟩ :=
    ip2_exp_amplify hmsg0 hV0 hadv (fun x => by simpa only [Nat.one_mul] using hspec0 x) cS (kRho0 + 1)
  let cRho := 2 * cS * cRho0
  let kRho := (kRho0 + 1) + kRho0
  obtain ⟨wmsg⟩ := (corePolyTimeFn_iff_bmPolyTimeFn msgFn).mpr hmsg
  let cM := wmsg.coeff * (4 + 2 * ca + cRho) ^ wmsg.deg
  let kM := wmsg.deg * max 1 (max ka kRho)
  let cB := 6 * (cM + cw + 2 * cRho + 30)
  let kB := max kM (max kw kRho)
  let crAM := cRho * (cM + 2) + 2 * cB * cRho * (cRho + 1)
  let krAM := kRho + max kM (kB + kRho)
  let V_am := gsAMVerif msgFn V cRho kRho cM kM cw kw cB kB
  let advFull : Nat → Word := fun n =>
    pairWord (adv n) (List.replicate (Nat.log 2 (256 * (cRho * (n + 1) ^ kRho + 1))) true)
  have hV_am : BMPolyTimeFn V_am := gsAMVerif_bmp msgFn V hmsg hV cRho kRho cM kM cw kw cB kB
  let cwAM := 2 * cRho + 2 * cM + 2 * cw + 4 * cB * (2 * cRho + 1) + 20
  let kwAM := max kRho (max kM (max kw (kB + kRho)))
  refine ⟨V_am, 2 * ca + 2 * (256 * (cRho + 1)) + 1, max ka kRho, crAM, krAM, cwAM, kwAM,
    advFull, hV_am, fun n => ?_, fun x => ?_⟩
  · have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hlog_le : Nat.log 2 (256 * (cRho * (n + 1) ^ kRho + 1)) ≤
        256 * (cRho + 1) * (n + 1) ^ kRho := by
      have h1 : Nat.log 2 (256 * (cRho * (n + 1) ^ kRho + 1)) ≤
          256 * (cRho * (n + 1) ^ kRho + 1) := Nat.log_le_self _ _
      have h1k : 1 ≤ (n + 1) ^ kRho := Nat.one_le_pow _ _ hn1
      calc Nat.log 2 (256 * (cRho * (n + 1) ^ kRho + 1))
          ≤ 256 * (cRho * (n + 1) ^ kRho + 1) := h1
        _ ≤ 256 * (cRho * (n + 1) ^ kRho + (n + 1) ^ kRho) := by gcongr
        _ = 256 * (cRho + 1) * (n + 1) ^ kRho := by ring
    have hka : (n + 1) ^ ka ≤ (n + 1) ^ max ka kRho :=
      Nat.pow_le_pow_right hn1 (le_max_left _ _)
    have hkr : (n + 1) ^ kRho ≤ (n + 1) ^ max ka kRho :=
      Nat.pow_le_pow_right hn1 (le_max_right _ _)
    have h1m : 1 ≤ (n + 1) ^ max ka kRho := Nat.one_le_pow _ _ hn1
    rw [pairWord_length, List.length_replicate]
    calc 2 * (adv n).length + Nat.log 2 (256 * (cRho * (n + 1) ^ kRho + 1)) + 1
        ≤ 2 * (ca * (n + 1) ^ ka) + 256 * (cRho + 1) * (n + 1) ^ kRho + 1 := by
          gcongr; exact hadv n
      _ ≤ 2 * (ca * (n + 1) ^ max ka kRho) + 256 * (cRho + 1) * (n + 1) ^ max ka kRho +
            (n + 1) ^ max ka kRho := by gcongr
      _ ≤ (2 * ca + 2 * (256 * (cRho + 1)) + 1) * (n + 1) ^ max ka kRho := by nlinarith
  · dsimp only
    let n := x.length
    let N := n + 1
    let d := cRho * N ^ kRho
    let M := cM * N ^ kM
    let mw := cw * N ^ kw
    let s₂ := cB * N ^ kB
    let shift := Nat.log 2 (256 * (d + 1))
    let rAMLen := crAM * N ^ krAM
    let mwAM := cwAM * N ^ kwAM
    let s := cS * N ^ (kRho0 + 1)
    have hN1 : 1 ≤ N := Nat.succ_pos n
    have hd_eq : d = 2 * cS * cRho0 * N ^ (2 * kRho0 + 1) := by
      dsimp only [d, cRho, kRho, N]
      have hexp : (kRho0 + 1) + kRho0 = 2 * kRho0 + 1 := by omega
      rw [hexp]
    have hs_ge : cS * N ≤ s := by
      dsimp only [s]
      have h1k : 1 ≤ N ^ kRho0 := Nat.one_le_pow _ _ hN1
      calc cS * N = cS * N * 1 := by ring
        _ ≤ cS * N * N ^ kRho0 := Nat.mul_le_mul_left _ h1k
        _ = cS * N ^ (kRho0 + 1) := by rw [pow_succ']; ring
    have hbeat : 2 ^ 24 * (d + 1) ^ 2 * 16 ^ s ≤ 18 ^ s := by
      have hb0 := hcS_beat N hN1
      rw [← hd_eq] at hb0
      obtain ⟨diff, hdiff⟩ := Nat.exists_eq_add_of_le hs_ge
      rw [hdiff, pow_add, pow_add, ← Nat.mul_assoc]
      calc 2 ^ 24 * (d + 1) ^ 2 * 16 ^ (cS * N) * 16 ^ diff
          ≤ 18 ^ (cS * N) * 16 ^ diff := Nat.mul_le_mul_right _ hb0
        _ ≤ 18 ^ (cS * N) * 18 ^ diff :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) diff)
    have hmsg_bd : ∀ ρ ∈ wordsOfLen d,
        (msgFn (pairWord (pairWord x (adv n)) ρ)).length ≤ M := by
      intro ρ hρ
      have hρl : ρ.length = d := (mem_wordsOfLen_iff d ρ).mp hρ
      have hn_le : (pairWord (pairWord x (adv n)) ρ).length + 1 ≤
          (4 + 2 * ca + cRho) * N ^ max 1 (max ka kRho) := by
        have hN_le : N ≤ N ^ max 1 (max ka kRho) :=
          Nat.le_self_pow (by omega) N |>.trans (Nat.pow_le_pow_right hN1 (le_max_left _ _))
        have hka : N ^ ka ≤ N ^ max 1 (max ka kRho) :=
          Nat.pow_le_pow_right hN1 ((le_max_left _ _).trans (le_max_right _ _))
        have hkr : N ^ kRho ≤ N ^ max 1 (max ka kRho) :=
          Nat.pow_le_pow_right hN1 ((le_max_right _ _).trans (le_max_right _ _))
        have ha' : (adv n).length ≤ ca * N ^ max 1 (max ka kRho) :=
          (hadv n).trans (Nat.mul_le_mul_left _ hka)
        have hd' : d ≤ cRho * N ^ max 1 (max ka kRho) :=
          Nat.mul_le_mul_left _ hkr
        rw [pairWord_length, pairWord_length, hρl]
        have hxn : x.length = n := rfl
        have hN_def : n + 1 = N := rfl
        have hE : 4 * (n + 1) ≤ 4 * N ^ max 1 (max ka kRho) :=
          Nat.mul_le_mul_left 4 (hN_def.symm ▸ hN_le)
        rw [hxn]
        have hsum : (4 + 2 * ca + cRho) * N ^ max 1 (max ka kRho) =
            4 * N ^ max 1 (max ka kRho) + 2 * (ca * N ^ max 1 (max ka kRho)) +
              cRho * N ^ max 1 (max ka kRho) := by ring
        rw [hsum]
        omega
      have hw := wmsg.toPolyWitness.len_le (pairWord (pairWord x (adv n)) ρ)
      have hp := Nat.pow_le_pow_left hn_le wmsg.deg
      rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm (max 1 (max ka kRho)) wmsg.deg] at hp
      have hp' := Nat.mul_le_mul_left wmsg.coeff hp
      rw [← Nat.mul_assoc] at hp'
      exact hw.trans hp'
    have hshift : 128 * (d + 1) < 2 ^ shift ∧ 2 ^ shift ≤ 256 * (d + 1) := by
      have hnz : 256 * (d + 1) ≠ 0 := by omega
      have hlt := Nat.lt_pow_succ_log_self Nat.one_lt_two (256 * (d + 1))
      have hle := Nat.pow_log_le_self 2 hnz
      rw [pow_succ'] at hlt
      dsimp only [shift]
      exact ⟨by omega, hle⟩
    have hs2_ge : 6 * (M + mw + 2 * d + 30) ≤ s₂ := by
      have h1k : 1 ≤ N ^ kB := Nat.one_le_pow _ _ hN1
      have hM : M ≤ cM * N ^ kB :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (le_max_left _ _))
      have hmw : mw ≤ cw * N ^ kB :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 ((le_max_left _ _).trans (le_max_right _ _)))
      have hd' : d ≤ cRho * N ^ kB :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 ((le_max_right _ _).trans (le_max_right _ _)))
      dsimp only [s₂, cB]
      nlinarith
    have hs2_beat : (d + 1) * 2 ^ (M + 1) * 2 ^ (mw + 1) * 16 ^ s₂ * 2 ^ 16 ≤ 18 ^ s₂ := by
      have hd_pow : d + 1 ≤ 2 ^ (d + 1) := Nat.lt_two_pow_self.le
      have hsum_exp : (d + 1) * 2 ^ (M + 1) * 2 ^ (mw + 1) * 2 ^ 16 ≤ 2 ^ (M + mw + 2 * d + 30) := by
        have hstep1 : (d + 1) * 2 ^ (M + 1) * 2 ^ (mw + 1) * 2 ^ 16 ≤
            2 ^ (d + 1) * 2 ^ (M + 1) * 2 ^ (mw + 1) * 2 ^ 16 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd_pow))
        have hexp : d + 1 + (M + 1) + (mw + 1) + 16 ≤ M + mw + 2 * d + 30 := by omega
        calc (d + 1) * 2 ^ (M + 1) * 2 ^ (mw + 1) * 2 ^ 16
            ≤ 2 ^ (d + 1) * 2 ^ (M + 1) * 2 ^ (mw + 1) * 2 ^ 16 := hstep1
          _ = 2 ^ (d + 1 + (M + 1) + (mw + 1) + 16) := by rw [← pow_add, ← pow_add, ← pow_add]
          _ ≤ 2 ^ (M + mw + 2 * d + 30) := Nat.pow_le_pow_right (by omega) hexp
      calc (d + 1) * 2 ^ (M + 1) * 2 ^ (mw + 1) * 16 ^ s₂ * 2 ^ 16
          = ((d + 1) * 2 ^ (M + 1) * 2 ^ (mw + 1) * 2 ^ 16) * 16 ^ s₂ := by ring
        _ ≤ 2 ^ (M + mw + 2 * d + 30) * 16 ^ s₂ := Nat.mul_le_mul_right _ hsum_exp
        _ ≤ 18 ^ s₂ := pow16_mul_le_pow18 s₂ (M + mw + 2 * d + 30) hs2_ge
    let K1 := d * (M + 2)
    let K2 := 2 * s₂ * (d * (d + 1))
    have hrAM_ge : K1 + K2 ≤ rAMLen := by
      have hK1 : K1 ≤ cRho * (cM + 2) * N ^ krAM := by
        have h1m : 1 ≤ N ^ kM := Nat.one_le_pow _ _ hN1
        have hpow : N ^ (kRho + kM) ≤ N ^ krAM :=
          Nat.pow_le_pow_right hN1 (Nat.add_le_add_left (le_max_left _ _) _)
        have hm2 : M + 2 ≤ (cM + 2) * N ^ kM := by
          have : 2 ≤ 2 * N ^ kM := Nat.le_mul_of_pos_right 2 h1m
          dsimp only [M]; linarith
        have hmul1 : d * (M + 2) ≤ (cRho * N ^ kRho) * ((cM + 2) * N ^ kM) :=
          Nat.mul_le_mul_left d hm2
        have hmul2 : (cRho * N ^ kRho) * ((cM + 2) * N ^ kM) =
            cRho * (cM + 2) * N ^ (kRho + kM) := by
          rw [pow_add]; ring
        exact (hmul1.trans_eq hmul2).trans (Nat.mul_le_mul_left _ hpow)
      have hK2 : K2 ≤ 2 * cB * cRho * (cRho + 1) * N ^ krAM := by
        have h1r : 1 ≤ N ^ kRho := Nat.one_le_pow _ _ hN1
        have hpow : N ^ (kRho + (kB + kRho)) ≤ N ^ krAM :=
          Nat.pow_le_pow_right hN1 (Nat.add_le_add_left (le_max_right _ _) _)
        have hd1 : d + 1 ≤ (cRho + 1) * N ^ kRho := by
          have : 1 ≤ N ^ kRho := h1r
          dsimp only [d]; linarith
        have hdd : d * (d + 1) ≤ (cRho * N ^ kRho) * ((cRho + 1) * N ^ kRho) :=
          Nat.mul_le_mul_left d hd1
        have hmul1 : 2 * s₂ * (d * (d + 1)) ≤
            2 * (cB * N ^ kB) * ((cRho * N ^ kRho) * ((cRho + 1) * N ^ kRho)) :=
          Nat.mul_le_mul_left (2 * s₂) hdd
        have hmul2 : 2 * (cB * N ^ kB) * ((cRho * N ^ kRho) * ((cRho + 1) * N ^ kRho)) =
            2 * cB * cRho * (cRho + 1) * N ^ (kRho + (kB + kRho)) := by
          rw [pow_add, pow_add]; ring
        exact (hmul1.trans_eq hmul2).trans (Nat.mul_le_mul_left _ hpow)
      have hsum : rAMLen = cRho * (cM + 2) * N ^ krAM + 2 * cB * cRho * (cRho + 1) * N ^ krAM := by
        dsimp only [rAMLen, crAM]; ring
      omega
    obtain ⟨slack, hslack⟩ := Nat.exists_eq_add_of_le hrAM_ge
    let allM := (allWordsUpToLen M).dedup
    have hallM_nd : allM.Nodup := List.nodup_dedup _
    have hallM_mem : ∀ m : Word, m ∈ allM ↔ m.length ≤ M := fun m => by
      simp [allM, mem_allWordsUpToLen_iff]
    have hallM_len : allM.length ≤ 2 ^ (M + 1) :=
      (List.Sublist.length_le (List.dedup_sublist _)).trans (allWordsUpToLen_length_le M)
    let allW := (allWordsUpToLen mw).dedup
    have hallW_mem : ∀ w : Word, w ∈ allW ↔ w.length ≤ mw := fun w => by
      simp [allW, mem_allWordsUpToLen_iff]
    have hallW_len : allW.length ≤ 2 ^ (mw + 1) :=
      (List.Sublist.length_le (List.dedup_sublist _)).trans (allWordsUpToLen_length_le mw)
    let S_mw : Word → Word → List Word := fun m w =>
      (wordsOfLen d).filter fun ρ => decide (msgFn (pairWord (pairWord x (adv n)) ρ) = m ∧
        V (pairWord (pairWord x (adv n)) (pairWord ρ w)) = [true])
    have hV_am_eq : ∀ (r : Word) (k : Nat) (m w slots : Word),
        r.length = rAMLen → k ≤ d → m.length ≤ M → w.length ≤ mw →
        (V_am (pairWord (pairWord x (advFull n)) (pairWord r
          (pairWord (List.replicate k true) (pairWord m (pairWord w slots))))) = [true] ↔
          gf2Hash (M + 1) ((d - k) - shift) (r.take (((d - k) - shift) * (M + 2)))
            (padMsg M m) = List.replicate ((d - k) - shift) false ∧
          s₂ ≤ (fstWord ((fun st => gsFoldStep msgFn V cRho kRho
            (pairWord (pairWord x (adv n)) (pairWord (pairWord m w) (List.replicate (k - 4) true)))
            [] st)^[2 * s₂] (pairWord [] (pairWord (r.drop K1) slots)))).length) :=
      fun r k m w slots _ hk hm hw =>
        gsAMVerif_spec msgFn V cRho kRho cM kM cw kw cB kB k d M mw s₂ shift K1
          x (adv n) r m w slots rfl rfl rfl rfl rfl hk hm hw
    have hk2_add : ∀ t₂ ≤ d, t₂ * (d + 1) + (d - t₂) * (d + 1) = d * (d + 1) := fun t₂ ht2 => by
      rw [← Nat.add_mul, Nat.add_sub_of_le ht2]
    have hslack_r : rAMLen = K1 + (K2 + slack) := by omega
    have hK2_len : K2 = 2 * s₂ * (d * (d + 1)) := rfl
    have hr_exp_hit : ∀ (k : Nat) (m w : Word) (P2 : Word → Bool),
        5 ≤ k → k ≤ d →
        3 * ((wordsOfLen ((k - 4) * (d + 1))).filter fun k2 =>
          decide (1 ≤ gf2ZeroCount d (k - 4) ((wordsOfLen d).filter fun ρ =>
            decide (msgFn (pairWord (pairWord x (adv n)) ρ) = m ∧
              V (pairWord (pairWord x (adv n)) (pairWord ρ w)) = [true])) k2)).length ≤
          2 ^ ((k - 4) * (d + 1)) →
        P2 = (fun k2 => decide (∃ ρ ∈ wordsOfLen d,
          gf2Hash d (k - 4) (k2.take ((k - 4) * (d + 1))) ρ = List.replicate (k - 4) false ∧
          msgFn (pairWord (pairWord x (adv n)) ρ) = m ∧
          V (pairWord (pairWord x (adv n)) (pairWord ρ w)) = [true])) →
        18 ^ s₂ * ((wordsOfLen rAMLen).filter fun r =>
          decide (s₂ ≤ blockCount P2 (d * (d + 1)) (2 * s₂) (r.drop K1))).length ≤
          16 ^ s₂ * 2 ^ rAMLen := by
      intro k m w P2 _ hkd h3 hP2
      let t₂ := k - 4
      have ht2d : t₂ ≤ d := (Nat.sub_le k 4).trans hkd
      have hcongr_b : ((wordsOfLen (d * (d + 1))).filter P2) =
          ((wordsOfLen (t₂ * (d + 1) + (d - t₂) * (d + 1))).filter fun rk2 =>
            decide (1 ≤ gf2ZeroCount d t₂ ((wordsOfLen d).filter fun ρ =>
              decide (msgFn (pairWord (pairWord x (adv n)) ρ) = m ∧
                V (pairWord (pairWord x (adv n)) (pairWord ρ w)) = [true]))
              (rk2.take (t₂ * (d + 1))))) := by
        rw [hk2_add t₂ ht2d]
        refine List.filter_congr fun rk2 _ => ?_
        rw [hP2]
        apply decide_eq_decide.mpr
        rw [gf2ZeroCount, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero,
          List.length_pos_iff_exists_mem]
        simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨fun ⟨ρ, h1, h2, h3, h4⟩ => ⟨ρ, ⟨⟨h1, h3, h4⟩, h2⟩⟩,
          fun ⟨ρ, ⟨⟨h1, h3, h4⟩, h2⟩⟩ => ⟨ρ, h1, h2, h3, h4⟩⟩
      have hblk3 : 3 * ((wordsOfLen (d * (d + 1))).filter P2).length ≤ 2 ^ (d * (d + 1)) := by
        have hwt := wordsOfLen_take_filter (t₂ * (d + 1)) ((d - t₂) * (d + 1))
          (fun key => decide (1 ≤ gf2ZeroCount d t₂ ((wordsOfLen d).filter fun ρ =>
            decide (msgFn (pairWord (pairWord x (adv n)) ρ) = m ∧
              V (pairWord (pairWord x (adv n)) (pairWord ρ w)) = [true])) key))
        rw [hcongr_b, hwt]
        calc 3 * (2 ^ ((d - t₂) * (d + 1)) * _)
            = 2 ^ ((d - t₂) * (d + 1)) * (3 * _) := by ring
          _ ≤ 2 ^ ((d - t₂) * (d + 1)) * 2 ^ (t₂ * (d + 1)) := Nat.mul_le_mul_left _ h3
          _ = 2 ^ (t₂ * (d + 1) + (d - t₂) * (d + 1)) := by rw [← pow_add]; ring
          _ = 2 ^ (d * (d + 1)) := by rw [hk2_add t₂ ht2d]
      have hexp := blockCount_expMoment_ub P2 (d * (d + 1)) s₂ hblk3
      have hcongr_r : ((wordsOfLen rAMLen).filter fun r =>
          decide (s₂ ≤ blockCount P2 (d * (d + 1)) (2 * s₂) (r.drop K1))) =
          ((wordsOfLen (K1 + (K2 + slack))).filter fun r =>
            decide (s₂ ≤ blockCount P2 (d * (d + 1)) (2 * s₂) ((r.drop K1).take K2))) := by
        rw [← hslack_r]
        refine List.filter_congr fun r _ => ?_
        rw [hK2_len, blockCount_take_eq]
      have hslice_r := wordsOfLen_slice_filter K1 K2 slack
        (fun rk2 => decide (s₂ ≤ blockCount P2 (d * (d + 1)) (2 * s₂) rk2))
      rw [hcongr_r, hslice_r]
      calc 18 ^ s₂ * (2 ^ (K1 + slack) * ((wordsOfLen K2).filter fun rk2 =>
              decide (s₂ ≤ blockCount P2 (d * (d + 1)) (2 * s₂) rk2)).length)
          = 2 ^ (K1 + slack) * (18 ^ s₂ * ((wordsOfLen K2).filter fun rk2 =>
              decide (s₂ ≤ blockCount P2 (d * (d + 1)) (2 * s₂) rk2)).length) := by ring
        _ ≤ 2 ^ (K1 + slack) * (16 ^ s₂ * 2 ^ K2) := Nat.mul_le_mul_left _ hexp
        _ = 16 ^ s₂ * 2 ^ (K1 + (K2 + slack)) := by rw [pow_add, pow_add]; ring
        _ = 16 ^ s₂ * 2 ^ rAMLen := by rw [← hslack_r]
    constructor
    · intro hLx
      obtain ⟨wFn, hwFn, herr_le⟩ := (hspec x).1 hLx
      let miss := ((wordsOfLen d).filter fun ρ =>
        decide (V (pairWord (pairWord x (adv n))
          (pairWord ρ (wFn (msgFn (pairWord (pairWord x (adv n)) ρ))))) ≠ [true])).length
      have hmiss_bd : 4 * (d + 1) * miss ≤ 2 ^ d := by
        have h1 : 2 ^ 24 * (d + 1) ^ 2 * miss ≤ 2 ^ d := by
          have h2 : 18 ^ s * (2 ^ 24 * (d + 1) ^ 2 * miss) ≤ 18 ^ s * 2 ^ d := by
            calc 18 ^ s * (2 ^ 24 * (d + 1) ^ 2 * miss)
                = 2 ^ 24 * (d + 1) ^ 2 * (18 ^ s * miss) := by ring
              _ ≤ 2 ^ 24 * (d + 1) ^ 2 * (16 ^ s * 2 ^ d) := Nat.mul_le_mul_left _ herr_le
              _ = (2 ^ 24 * (d + 1) ^ 2 * 16 ^ s) * 2 ^ d := by ring
              _ ≤ 18 ^ s * 2 ^ d := Nat.mul_le_mul_right _ hbeat
          exact Nat.le_of_mul_le_mul_left h2 (pow_pos (by omega) s)
        have h24 : 4 * (d + 1) ≤ 2 ^ 24 * (d + 1) ^ 2 := by
          have : 1 ≤ d + 1 := Nat.succ_pos d
          nlinarith
        exact (Nat.mul_le_mul_right miss h24).trans h1
      let Good := (wordsOfLen d).filter fun ρ =>
        decide (V (pairWord (pairWord x (adv n))
          (pairWord ρ (wFn (msgFn (pairWord (pairWord x (adv n)) ρ))))) = [true])
      have hGood_len : 3 * 2 ^ d ≤ 4 * Good.length := by
        have hadd := filter_neg_add_pos (wordsOfLen d) (fun ρ =>
          decide (V (pairWord (pairWord x (adv n))
            (pairWord ρ (wFn (msgFn (pairWord (pairWord x (adv n)) ρ))))) = [true]))
        rw [wordsOfLen_length] at hadd
        have hmiss_eq : ((wordsOfLen d).filter fun ρ =>
            !decide (V (pairWord (pairWord x (adv n))
              (pairWord ρ (wFn (msgFn (pairWord (pairWord x (adv n)) ρ))))) = [true])).length = miss := by
          refine congrArg List.length (List.filter_congr fun ρ _ => ?_)
          by_cases hv : V (pairWord (pairWord x (adv n))
              (pairWord ρ (wFn (msgFn (pairWord (pairWord x (adv n)) ρ))))) = [true]
          · simp [hv]
          · simp [hv]
        have hadd' : miss + Good.length = 2 ^ d := by
          have hG : ((wordsOfLen d).filter fun ρ =>
              decide (V (pairWord (pairWord x (adv n))
                (pairWord ρ (wFn (msgFn (pairWord (pairWord x (adv n)) ρ))))) = [true])).length =
              Good.length := rfl
          rw [hmiss_eq, hG] at hadd
          exact hadd
        have hmiss4 : 4 * miss ≤ 2 ^ d := by
          have h1d : 1 ≤ d + 1 := Nat.succ_pos d
          have hle1 : 4 * miss ≤ 4 * (d + 1) * miss := by
            rw [Nat.mul_right_comm]
            exact Nat.le_mul_of_pos_right (4 * miss) h1d
          exact hle1.trans hmiss_bd
        omega
      let fMsg : Word → Word := fun ρ => msgFn (pairWord (pairWord x (adv n)) ρ)
      let cntM : Word → Nat := fun m => (Good.filter fun ρ => decide (fMsg ρ = m)).length
      have hpart := ip2_list_sum_partition Good fMsg (fun _ => 1) allM hallM_nd
        (fun ρ hρ => (hallM_mem _).mpr (hmsg_bd ρ (List.mem_filter.mp hρ).1))
      have hGood_sum : Good.length = (allM.map cntM).sum := by
        have hG1 : (Good.map fun _ => 1).sum = Good.length := by
          rw [bt_sum_map_const_nat, Nat.mul_one]
        have hm1 : (allM.map fun m => ((Good.filter fun ρ => decide (fMsg ρ = m)).map fun _ => 1).sum) =
            allM.map cntM := by
          refine List.map_congr_left fun m _ => ?_
          rw [bt_sum_map_const_nat, Nat.mul_one]
        rw [← hG1, hpart, hm1]
      have hcnt_bd : ∀ m ∈ allM, cntM m ≤ 2 ^ d := fun m _ =>
        (List.length_filter_le _ _).trans
          ((List.length_filter_le _ _).trans_eq (wordsOfLen_length d))
      have hbuck := bt_sum_nat_bucket allM cntM d hcnt_bd
      let bucketM : Nat → List Word := fun k =>
        allM.filter fun m => decide (1 ≤ cntM m ∧ Nat.log 2 (cntM m) = k)
      have hsum_ge : 3 * 2 ^ d ≤ 4 * ((List.range (d + 1)).map fun k =>
          (bucketM k).length * 2 ^ (k + 1)).sum :=
        hGood_len.trans (Nat.mul_le_mul_left 4 (hGood_sum ▸ hbuck))
      obtain ⟨k, hkd, hk_big⟩ := ip2_bucket_pigeonhole d (fun k => (bucketM k).length * 2 ^ (k + 1)) hsum_ge
      have hbucket_ge : 3 * 2 ^ (d - k) ≤ 8 * (d + 1) * (bucketM k).length := by
        have hdk : d = k + (d - k) := (Nat.add_sub_of_le hkd).symm
        have hk_big' : 2 ^ k * (3 * 2 ^ (d - k)) ≤ 2 ^ k * (8 * (d + 1) * (bucketM k).length) := by
          calc 2 ^ k * (3 * 2 ^ (d - k)) = 3 * (2 ^ k * 2 ^ (d - k)) := by ring
            _ = 3 * 2 ^ (k + (d - k)) := by rw [← pow_add]
            _ = 3 * 2 ^ d := by rw [← hdk]
            _ ≤ 4 * (d + 1) * ((bucketM k).length * 2 ^ (k + 1)) := hk_big
            _ = 2 ^ k * (8 * (d + 1) * (bucketM k).length) := by rw [pow_succ']; ring
        exact Nat.le_of_mul_le_mul_left hk_big' (Nat.two_pow_pos k)
      let t₁ := (d - k) - shift
      let t₂ := k - 4
      let S_pad := (bucketM k).map (padMsg M)
      have hS_nd : S_pad.Nodup := (hallM_nd.filter _).map fun _ _ h => padMsg_inj h
      have hS_len : ∀ z ∈ S_pad, z.length = M + 1 := by
        intro z hz
        rcases List.mem_map.mp hz with ⟨m, hm, rfl⟩
        exact padMsg_length ((hallM_mem m).mp (List.mem_filter.mp hm).1)
      have hS_pos : 1 ≤ S_pad.length := by
        have : 1 ≤ 3 * 2 ^ (d - k) := by have := Nat.two_pow_pos (d - k); omega
        have hlen_eq : S_pad.length = (bucketM k).length := List.length_map ..
        by_contra h0
        have hz : (bucketM k).length = 0 := by omega
        rw [hz, Nat.mul_zero] at hbucket_ge
        omega
      let badKey1 : Word → Bool := fun r =>
        !decide (∃ m ∈ bucketM k,
          gf2Hash (M + 1) t₁ (r.take (t₁ * (M + 2))) (padMsg M m) = List.replicate t₁ false)
      have hbad1_ub : 16 * ((wordsOfLen rAMLen).filter badKey1).length ≤ 2 ^ rAMLen := by
        by_cases ht1 : d - k ≤ shift
        · have ht1_0 : t₁ = 0 := Nat.sub_eq_zero_of_le ht1
          have hempty : (wordsOfLen rAMLen).filter badKey1 = [] := by
            rw [List.filter_eq_nil_iff]
            intro r _
            simp only [badKey1, ht1_0, Bool.not_eq_true', decide_eq_false_iff_not]
            intro hn
            rcases List.length_pos_iff_exists_mem.mp (by rw [← List.length_map (f := padMsg M)]; exact hS_pos)
              with ⟨m, hm⟩
            apply hn ⟨m, hm, ?_⟩
            simp [gf2Hash]
          simp [hempty]
        · have hgt : shift < d - k := Nat.lt_of_not_ge ht1
          have hdk_eq : d - k = t₁ + shift := (Nat.sub_add_cancel (Nat.le_of_lt hgt)).symm
          have hS_ge16 : 16 * 2 ^ t₁ ≤ S_pad.length := by
            rw [List.length_map]
            have h128 : 128 * (d + 1) * 2 ^ t₁ < 2 ^ shift * 2 ^ t₁ :=
              Nat.mul_lt_mul_of_pos_right hshift.1 (Nat.two_pow_pos t₁)
            have hpow : 2 ^ shift * 2 ^ t₁ = 2 ^ (d - k) := by rw [← pow_add, Nat.add_comm, ← hdk_eq]
            rw [hpow] at h128
            have h384 : 3 * (128 * (d + 1) * 2 ^ t₁) ≤ 8 * (d + 1) * (bucketM k).length :=
              (Nat.mul_le_mul_left 3 h128.le).trans hbucket_ge
            have hmul : 8 * (d + 1) * (16 * 2 ^ t₁) ≤ 8 * (d + 1) * (bucketM k).length := by
              calc 8 * (d + 1) * (16 * 2 ^ t₁) ≤ 3 * (128 * (d + 1) * 2 ^ t₁) := by ring_nf; omega
                _ ≤ 8 * (d + 1) * (bucketM k).length := h384
            exact Nat.le_of_mul_le_mul_left hmul (by omega)
          have hmiss1 := gf2Hash_zero_miss_ub (M + 1) t₁ S_pad hS_nd hS_len hS_pos
          have h16m : 16 * ((wordsOfLen (t₁ * (M + 2))).filter fun key =>
              decide (gf2ZeroCount (M + 1) t₁ S_pad key = 0)).length ≤ 2 ^ (t₁ * (M + 2)) := by
            have h1 : ((wordsOfLen (t₁ * (M + 2))).filter fun key =>
                decide (gf2ZeroCount (M + 1) t₁ S_pad key = 0)).length * (16 * 2 ^ t₁) ≤
                2 ^ t₁ * 2 ^ (t₁ * (M + 2)) :=
              (Nat.mul_le_mul_left _ hS_ge16).trans hmiss1
            have h2 : 2 ^ t₁ * (16 * ((wordsOfLen (t₁ * (M + 2))).filter fun key =>
                decide (gf2ZeroCount (M + 1) t₁ S_pad key = 0)).length) ≤
                2 ^ t₁ * 2 ^ (t₁ * (M + 2)) := by
              calc 2 ^ t₁ * (16 * _) = _ * (16 * 2 ^ t₁) := by ring
                _ ≤ 2 ^ t₁ * 2 ^ (t₁ * (M + 2)) := h1
            exact Nat.le_of_mul_le_mul_left h2 (Nat.two_pow_pos t₁)
          have ht1_len : t₁ * (M + 2) ≤ rAMLen := by
            have : t₁ ≤ d := (Nat.sub_le ..).trans (Nat.sub_le ..)
            calc t₁ * (M + 2) ≤ d * (M + 2) := Nat.mul_le_mul_right _ this
              _ ≤ K1 + K2 := Nat.le_add_right ..
              _ ≤ rAMLen := hrAM_ge
          obtain ⟨rem1, hrem1⟩ := Nat.exists_eq_add_of_le ht1_len
          have hcongr1 : ((wordsOfLen rAMLen).filter badKey1) =
              ((wordsOfLen (t₁ * (M + 2) + rem1)).filter fun r =>
                decide (gf2ZeroCount (M + 1) t₁ S_pad (r.take (t₁ * (M + 2))) = 0)) := by
            rw [← hrem1]
            refine List.filter_congr fun r _ => ?_
            apply Bool.eq_iff_iff.mpr
            dsimp only [badKey1, S_pad]
            rw [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
              gf2ZeroCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
            simp only [List.mem_map, decide_eq_true_eq]
            constructor
            · intro hno z hz hgf
              rcases hz with ⟨m, hm, rfl⟩
              exact hno ⟨m, hm, hgf⟩
            · rintro hno ⟨m, hm, hgf⟩
              exact hno (padMsg M m) ⟨m, hm, rfl⟩ hgf
          have hslice1 := wordsOfLen_take_filter (t₁ * (M + 2)) rem1
            (fun key => decide (gf2ZeroCount (M + 1) t₁ S_pad key = 0))
          rw [hcongr1, hslice1]
          have hmul_16 : 16 * (2 ^ rem1 * ((wordsOfLen (t₁ * (M + 2))).filter fun key =>
              decide (gf2ZeroCount (M + 1) t₁ S_pad key = 0)).length) ≤ 2 ^ rAMLen := by
            calc 16 * (2 ^ rem1 * ((wordsOfLen (t₁ * (M + 2))).filter fun key =>
                    decide (gf2ZeroCount (M + 1) t₁ S_pad key = 0)).length)
                = 2 ^ rem1 * (16 * ((wordsOfLen (t₁ * (M + 2))).filter fun key =>
                    decide (gf2ZeroCount (M + 1) t₁ S_pad key = 0)).length) := by ring
              _ ≤ 2 ^ rem1 * 2 ^ (t₁ * (M + 2)) := Nat.mul_le_mul_left _ h16m
              _ = 2 ^ (t₁ * (M + 2) + rem1) := by rw [← pow_add]; ring
              _ = 2 ^ rAMLen := by rw [← hrem1]
          exact hmul_16
      let badKey2m : Word → Word → Bool := fun m r =>
        !decide (s₂ ≤ blockCount (fun k2 => decide (∃ ρ ∈ wordsOfLen d,
          gf2Hash d t₂ (k2.take (t₂ * (d + 1))) ρ = List.replicate t₂ false ∧
          msgFn (pairWord (pairWord x (adv n)) ρ) = m ∧
          V (pairWord (pairWord x (adv n)) (pairWord ρ (wFn m))) = [true]))
          (d * (d + 1)) (2 * s₂) (r.drop K1))
      let badKey2 : Word → Bool := fun r => (bucketM k).any fun m => badKey2m m r
      have hbad2_ub : 2 ^ 16 * ((wordsOfLen rAMLen).filter badKey2).length ≤ 2 ^ rAMLen := by
        have hsum_b := bt_filter_exists_le_sum (wordsOfLen rAMLen) (bucketM k) (fun r m => badKey2m m r)
        have hterm : ∀ m ∈ bucketM k,
            18 ^ s₂ * ((wordsOfLen rAMLen).filter fun r => badKey2m m r).length ≤
              16 ^ s₂ * 2 ^ rAMLen := by
          intro m hm
          have hm_len : 1 ≤ cntM m ∧ Nat.log 2 (cntM m) = k :=
            decide_eq_true_eq.mp (List.mem_filter.mp hm).2
          have hge_2k : 2 ^ k ≤ cntM m := hm_len.2 ▸ Nat.pow_log_le_self 2 (by omega)
          by_cases hk5 : k ≤ 4
          · have ht2_0 : t₂ = 0 := Nat.sub_eq_zero_of_le hk5
            have hempty : (wordsOfLen rAMLen).filter (fun r => badKey2m m r) = [] := by
              rw [List.filter_eq_nil_iff]
              intro r hr
              have hlenr : r.length = rAMLen := (mem_wordsOfLen_iff rAMLen r).mp hr
              have hdrop : K2 ≤ (r.drop K1).length := by rw [List.length_drop, hlenr, hslack]; omega
              rcases List.length_pos_iff_exists_mem.mp (by omega : 1 ≤ cntM m) with ⟨ρ, hρ⟩
              rcases List.mem_filter.mp hρ with ⟨hρG, hρm⟩
              rcases List.mem_filter.mp hρG with ⟨hρd, hρV⟩
              have hP_all : ∀ k2 : Word, decide (∃ ρ ∈ wordsOfLen d,
                  gf2Hash d t₂ (k2.take (t₂ * (d + 1))) ρ = List.replicate t₂ false ∧
                  msgFn (pairWord (pairWord x (adv n)) ρ) = m ∧
                  V (pairWord (pairWord x (adv n)) (pairWord ρ (wFn m))) = [true]) = true := by
                intro k2
                refine decide_eq_true ⟨ρ, hρd, ?_, decide_eq_true_eq.mp hρm, ?_⟩
                · simp [ht2_0, gf2Hash]
                · simpa only [fMsg, decide_eq_true_eq.mp hρm] using decide_eq_true_eq.mp hρV
              have hbc_full : ∀ (t : Nat) (xs : Word),
                  blockCount (fun k2 => decide (∃ ρ ∈ wordsOfLen d,
                    gf2Hash d t₂ (k2.take (t₂ * (d + 1))) ρ = List.replicate t₂ false ∧
                    msgFn (pairWord (pairWord x (adv n)) ρ) = m ∧
                    V (pairWord (pairWord x (adv n)) (pairWord ρ (wFn m))) = [true]))
                    (d * (d + 1)) t xs = t := by
                intro t; induction t with
                | zero => intro _; simp [blockCount]
                | succ t ih =>
                    intro xs
                    rw [blockCount, hP_all, ih]
                    simp only [↓reduceIte]; omega
              simp only [badKey2m, Bool.not_eq_true', decide_eq_false_iff_not, not_not, hbc_full]
              omega
            simp [hempty]
          · have hk5' : 5 ≤ k := by omega
            let S_m := (wordsOfLen d).filter fun ρ =>
              decide (msgFn (pairWord (pairWord x (adv n)) ρ) = m ∧
                V (pairWord (pairWord x (adv n)) (pairWord ρ (wFn m))) = [true])
            have hS_sub : ∀ ρ ∈ Good.filter (fun ρ => decide (fMsg ρ = m)), ρ ∈ S_m := by
              intro ρ hρ
              rcases List.mem_filter.mp hρ with ⟨hρG, hρm⟩
              rcases List.mem_filter.mp hρG with ⟨hρd, hρV⟩
              refine List.mem_filter.mpr ⟨hρd, decide_eq_true ⟨decide_eq_true_eq.mp hρm, ?_⟩⟩
              have := decide_eq_true_eq.mp hρV
              simpa only [fMsg, decide_eq_true_eq.mp hρm] using this
            have hSm_ge : 2 ^ k ≤ S_m.length := by
              refine hge_2k.trans (nodup_length_le_of_sub ?_ hS_sub)
              exact ((wordsOfLen_nodup d).filter _).filter _
            have hS_miss_le : 16 * 2 ^ t₂ ≤ S_m.length := by
              calc 16 * 2 ^ t₂ = 2 ^ 4 * 2 ^ (k - 4) := by rfl
                _ = 2 ^ k := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
                _ ≤ S_m.length := hSm_ge
            have hS_nd_m : S_m.Nodup := (wordsOfLen_nodup d).filter _
            have hS_len_m : ∀ ρ ∈ S_m, ρ.length = d := fun ρ hρ =>
              (mem_wordsOfLen_iff d ρ).mp (List.mem_filter.mp hρ).1
            have hS_pos_m : 1 ≤ S_m.length :=
              Nat.le_trans (Nat.mul_pos (by omega) (Nat.two_pow_pos t₂)) hS_miss_le
            have hmiss2 := gf2Hash_zero_miss_ub d t₂ S_m hS_nd_m hS_len_m hS_pos_m
            have h16m : 16 * ((wordsOfLen (t₂ * (d + 1))).filter fun key =>
                decide (gf2ZeroCount d t₂ S_m key = 0)).length ≤ 2 ^ (t₂ * (d + 1)) := by
              have h1 : ((wordsOfLen (t₂ * (d + 1))).filter fun key =>
                  decide (gf2ZeroCount d t₂ S_m key = 0)).length * (16 * 2 ^ t₂) ≤
                  2 ^ t₂ * 2 ^ (t₂ * (d + 1)) :=
                (Nat.mul_le_mul_left _ hS_miss_le).trans hmiss2
              have h2 : 2 ^ t₂ * (16 * ((wordsOfLen (t₂ * (d + 1))).filter fun key =>
                  decide (gf2ZeroCount d t₂ S_m key = 0)).length) ≤
                  2 ^ t₂ * 2 ^ (t₂ * (d + 1)) := by
                calc 2 ^ t₂ * (16 * _) = _ * (16 * 2 ^ t₂) := by ring
                  _ ≤ 2 ^ t₂ * 2 ^ (t₂ * (d + 1)) := h1
              exact Nat.le_of_mul_le_mul_left h2 (Nat.two_pow_pos t₂)
            let P2 : Word → Bool := fun k2 => decide (∃ ρ ∈ wordsOfLen d,
              gf2Hash d t₂ (k2.take (t₂ * (d + 1))) ρ = List.replicate t₂ false ∧
              msgFn (pairWord (pairWord x (adv n)) ρ) = m ∧
              V (pairWord (pairWord x (adv n)) (pairWord ρ (wFn m))) = [true])
            have ht2d : t₂ ≤ d := (Nat.sub_le k 4).trans hkd
            have hcongr_n : ((wordsOfLen (d * (d + 1))).filter fun k2 => !P2 k2) =
                ((wordsOfLen (t₂ * (d + 1) + (d - t₂) * (d + 1))).filter fun rk2 =>
                  decide (gf2ZeroCount d t₂ S_m (rk2.take (t₂ * (d + 1))) = 0)) := by
              rw [hk2_add t₂ ht2d]
              refine List.filter_congr fun rk2 _ => ?_
              apply Bool.eq_iff_iff.mpr
              dsimp only [P2, S_m]
              rw [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
                gf2ZeroCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
              simp only [List.mem_filter, decide_eq_true_eq]
              constructor
              · intro hno ρ hρ
                exact fun hgf => hno ⟨ρ, hρ.1, hgf, hρ.2.1, hρ.2.2⟩
              · rintro hno ⟨ρ, hρd, hgf, hrm, hrV⟩
                exact hno ρ ⟨hρd, ⟨hrm, hrV⟩⟩ hgf
            have h3n : 3 * ((wordsOfLen (d * (d + 1))).filter fun k2 => !P2 k2).length ≤
                2 ^ (d * (d + 1)) := by
              have hwt := wordsOfLen_take_filter (t₂ * (d + 1)) ((d - t₂) * (d + 1))
                (fun key => decide (gf2ZeroCount d t₂ S_m key = 0))
              rw [hcongr_n, hwt]
              have hle1 : 3 * (2 ^ ((d - t₂) * (d + 1)) * ((wordsOfLen (t₂ * (d + 1))).filter fun key =>
                  decide (gf2ZeroCount d t₂ S_m key = 0)).length) ≤
                  2 ^ ((d - t₂) * (d + 1)) * 2 ^ (t₂ * (d + 1)) := by
                rw [Nat.mul_left_comm]
                exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (by omega : 3 ≤ 16)).trans h16m)
              rw [← pow_add, Nat.add_comm ((d - t₂) * (d + 1)), hk2_add t₂ ht2d] at hle1
              exact hle1
            have hexp_n := blockCount_expMoment_ub (fun k2 => !P2 k2) (d * (d + 1)) s₂ h3n
            have himp_n : ((wordsOfLen rAMLen).filter fun r => badKey2m m r).length ≤
                ((wordsOfLen rAMLen).filter fun r =>
                  decide (s₂ ≤ blockCount (fun k2 => !P2 k2) (d * (d + 1)) (2 * s₂) (r.drop K1))).length := by
              refine filter_length_le_of_imp _ _ _ fun r _ hr => ?_
              simp only [badKey2m, Bool.not_eq_true', decide_eq_false_iff_not] at hr
              simp only [decide_eq_true_eq]
              have hadd := blockCount_add_neg P2 (d * (d + 1)) (2 * s₂) (r.drop K1)
              have : blockCount P2 (d * (d + 1)) (2 * s₂) (r.drop K1) < s₂ := Nat.lt_of_not_ge hr
              omega
            have hcongr_r : ((wordsOfLen rAMLen).filter fun r =>
                decide (s₂ ≤ blockCount (fun k2 => !P2 k2) (d * (d + 1)) (2 * s₂) (r.drop K1))) =
                ((wordsOfLen (K1 + (K2 + slack))).filter fun r =>
                  decide (s₂ ≤ blockCount (fun k2 => !P2 k2) (d * (d + 1)) (2 * s₂) ((r.drop K1).take K2))) := by
              rw [← hslack_r]
              refine List.filter_congr fun r _ => ?_
              rw [hK2_len, blockCount_take_eq]
            have hbd_r : 18 ^ s₂ * ((wordsOfLen rAMLen).filter fun r => badKey2m m r).length ≤
                16 ^ s₂ * 2 ^ rAMLen := by
              refine (Nat.mul_le_mul_left (18 ^ s₂) himp_n).trans ?_
              have hslice_n := wordsOfLen_slice_filter K1 K2 slack
                (fun rk2 => decide (s₂ ≤ blockCount (fun k2 => !P2 k2) (d * (d + 1)) (2 * s₂) rk2))
              rw [hcongr_r, hslice_n]
              calc 18 ^ s₂ * (2 ^ (K1 + slack) * ((wordsOfLen K2).filter fun rk2 =>
                      decide (s₂ ≤ blockCount (fun k2 => !P2 k2) (d * (d + 1)) (2 * s₂) rk2)).length)
                  = 2 ^ (K1 + slack) * (18 ^ s₂ * ((wordsOfLen K2).filter fun rk2 =>
                      decide (s₂ ≤ blockCount (fun k2 => !P2 k2) (d * (d + 1)) (2 * s₂) rk2)).length) := by
                      ring
                _ ≤ 2 ^ (K1 + slack) * (16 ^ s₂ * 2 ^ K2) := Nat.mul_le_mul_left _ hexp_n
                _ = 16 ^ s₂ * 2 ^ (K1 + (K2 + slack)) := by rw [pow_add, pow_add]; ring
                _ = 16 ^ s₂ * 2 ^ rAMLen := by rw [← hslack_r]
            exact hbd_r
        have h18_sum : 18 ^ s₂ * ((wordsOfLen rAMLen).filter badKey2).length ≤
            (bucketM k).length * (16 ^ s₂ * 2 ^ rAMLen) := by
          have hmul := Nat.mul_le_mul_left (18 ^ s₂) hsum_b
          have hdist := bt_sum_const_mul_nat (bucketM k) (18 ^ s₂)
            (fun m => ((wordsOfLen rAMLen).filter fun r => badKey2m m r).length)
          refine hmul.trans (hdist ▸ ?_)
          have hle_sum : ((bucketM k).map fun m =>
              18 ^ s₂ * ((wordsOfLen rAMLen).filter fun r => badKey2m m r).length).sum ≤
              ((bucketM k).map fun _ => 16 ^ s₂ * 2 ^ rAMLen).sum :=
            List.sum_le_sum fun m hm => hterm m hm
          exact hle_sum.trans_eq (bt_sum_map_const_nat (bucketM k) _)
        have h216 : 18 ^ s₂ * (2 ^ 16 * ((wordsOfLen rAMLen).filter badKey2).length) ≤
            18 ^ s₂ * 2 ^ rAMLen := by
          have hblen : (bucketM k).length ≤ 2 ^ (M + 1) :=
            (List.length_filter_le _ _).trans hallM_len
          have h1 : 2 ^ 16 * (18 ^ s₂ * ((wordsOfLen rAMLen).filter badKey2).length) ≤
              2 ^ 16 * (2 ^ (M + 1) * (16 ^ s₂ * 2 ^ rAMLen)) :=
            Nat.mul_le_mul_left _ (h18_sum.trans (Nat.mul_le_mul_right _ hblen))
          have h2 : 2 ^ 16 * (2 ^ (M + 1) * (16 ^ s₂ * 2 ^ rAMLen)) =
              (2 ^ (M + 1) * 16 ^ s₂ * 2 ^ 16) * 2 ^ rAMLen := by ring
          have h3 : 2 ^ (M + 1) ≤ (d + 1) * 2 ^ (M + 1) * 2 ^ (mw + 1) := by
            have h1d : 1 ≤ d + 1 := Nat.succ_pos _
            have h1mw : 1 ≤ 2 ^ (mw + 1) := Nat.two_pow_pos _
            have ha : 2 ^ (M + 1) ≤ (d + 1) * 2 ^ (M + 1) := by
              calc 2 ^ (M + 1) = 1 * 2 ^ (M + 1) := (Nat.one_mul _).symm
                _ ≤ (d + 1) * 2 ^ (M + 1) := Nat.mul_le_mul_right _ h1d
            have hb : (d + 1) * 2 ^ (M + 1) ≤ (d + 1) * 2 ^ (M + 1) * 2 ^ (mw + 1) := by
              calc (d + 1) * 2 ^ (M + 1) = (d + 1) * 2 ^ (M + 1) * 1 := (Nat.mul_one _).symm
                _ ≤ (d + 1) * 2 ^ (M + 1) * 2 ^ (mw + 1) := Nat.mul_le_mul_left _ h1mw
            exact ha.trans hb
          have h4 : (2 ^ (M + 1) * 16 ^ s₂ * 2 ^ 16) * 2 ^ rAMLen ≤
              ((d + 1) * 2 ^ (M + 1) * 2 ^ (mw + 1) * 16 ^ s₂ * 2 ^ 16) * 2 ^ rAMLen := by
            have h3a : 2 ^ (M + 1) * 16 ^ s₂ ≤ (d + 1) * 2 ^ (M + 1) * 2 ^ (mw + 1) * 16 ^ s₂ :=
              Nat.mul_le_mul_right _ h3
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3a)
          have h5 : ((d + 1) * 2 ^ (M + 1) * 2 ^ (mw + 1) * 16 ^ s₂ * 2 ^ 16) * 2 ^ rAMLen ≤
              18 ^ s₂ * 2 ^ rAMLen := Nat.mul_le_mul_right _ hs2_beat
          rw [show 18 ^ s₂ * (2 ^ 16 * ((wordsOfLen rAMLen).filter badKey2).length) =
              2 ^ 16 * (18 ^ s₂ * ((wordsOfLen rAMLen).filter badKey2).length) from by ring]
          exact ((h1.trans_eq h2).trans h4).trans h5
        exact Nat.le_of_mul_le_mul_left h216 (pow_pos (by omega) s₂)
      have himp_good : ((wordsOfLen rAMLen).filter fun r =>
          !(badKey1 r || badKey2 r)).length ≤
          ((wordsOfLen rAMLen).filter fun r =>
            @decide (∃ w : Word, w.length ≤ mwAM ∧
              V_am (pairWord (pairWord x (advFull n)) (pairWord r w)) = [true])
              (Classical.propDecidable _)).length := by
        refine filter_length_le_of_imp _ _ _ fun r hr hgood => ?_
        have hrlen : r.length = rAMLen := (mem_wordsOfLen_iff rAMLen r).mp hr
        simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hgood
        obtain ⟨h1, h2⟩ := hgood
        dsimp only [badKey1] at h1
        rw [Bool.not_eq_false', decide_eq_true_eq] at h1
        dsimp only [badKey2] at h2
        rw [List.any_eq_false] at h2
        obtain ⟨m, hm, hgf1⟩ := h1
        have hm_M : m.length ≤ M := (hallM_mem m).mp (List.mem_filter.mp hm).1
        have hm_mw : (wFn m).length ≤ mw := hwFn m
        have h2m : s₂ ≤ blockCount (fun k2 => decide (∃ ρ ∈ wordsOfLen d,
            gf2Hash d t₂ (k2.take (t₂ * (d + 1))) ρ = List.replicate t₂ false ∧
            msgFn (pairWord (pairWord x (adv n)) ρ) = m ∧
            V (pairWord (pairWord x (adv n)) (pairWord ρ (wFn m))) = [true]))
            (d * (d + 1)) (2 * s₂) (r.drop K1) := by
          by_contra hlt
          have hbm := h2 m hm
          simp [badKey2m, hlt] at hbm
        let slots := gsPackWitness msgFn V x (adv n) m (wFn m) d t₂ (2 * s₂) (r.drop K1)
        let wAM := pairWord (List.replicate k true) (pairWord m (pairWord (wFn m) slots))
        refine @decide_eq_true _ (Classical.propDecidable _) ⟨wAM, ?_, ?_⟩
        · have hsl_bd := gsPackWitness_length_le msgFn V x (adv n) m (wFn m) d t₂ (2 * s₂) (r.drop K1)
          dsimp only [wAM, mwAM, cwAM]
          rw [pairWord_length, pairWord_length, pairWord_length, List.length_replicate]
          exact gs_wAM_len_le k m.length (wFn m).length slots.length d M mw s₂
            cRho kRho cM kM cw kw cB kB N kwAM hN1
            (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
            ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
            ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
            rfl rfl rfl rfl hkd hm_M hm_mw hsl_bd
        · rw [hV_am_eq r k m (wFn m) slots hrlen hkd hm_M hm_mw]
          refine ⟨hgf1, ?_⟩
          have hspec_gs := (gsFold_spec msgFn V cRho kRho x (adv n) m (wFn m) d t₂ rfl).2
            (2 * s₂) [] (r.drop K1)
          rw [List.length_nil, Nat.zero_add] at hspec_gs
          exact h2m.trans_eq hspec_gs.symm
      have hbad_sum : ((wordsOfLen rAMLen).filter fun r => badKey1 r || badKey2 r).length ≤
          ((wordsOfLen rAMLen).filter badKey1).length +
          ((wordsOfLen rAMLen).filter badKey2).length := bt_filter_or_le _ _ _
      have hcomp := filter_neg_add_pos (wordsOfLen rAMLen) (fun r => badKey1 r || badKey2 r)
      rw [wordsOfLen_length] at hcomp
      have hgood3 : 2 * 2 ^ rAMLen ≤ 3 * ((wordsOfLen rAMLen).filter fun r =>
          !(badKey1 r || badKey2 r)).length := by
        have : ((wordsOfLen rAMLen).filter fun r => !(badKey1 r || badKey2 r)).length +
            ((wordsOfLen rAMLen).filter fun r => badKey1 r || badKey2 r).length = 2 ^ rAMLen := hcomp
        omega
      exact hgood3.trans (Nat.mul_le_mul_left 3 himp_good)
    · intro hLx
      let optW := ip2BestW msgFn V x (adv n) d mw
      have herr_le := (hspec x).2 hLx optW (fun m => ip2BestW_len _ _ _ _ _ _ m)
      let fMsg : Word → Word := fun ρ => msgFn (pairWord (pairWord x (adv n)) ρ)
      let optS : Word → List Word := fun m => S_mw m (optW m)
      have hopt_sum : (allM.map fun m => (optS m).length).sum =
          ((wordsOfLen d).filter fun ρ =>
            decide (V (pairWord (pairWord x (adv n)) (pairWord ρ (optW (fMsg ρ)))) = [true])).length := by
        have hpart := ip2_list_sum_partition
          ((wordsOfLen d).filter fun ρ =>
            decide (V (pairWord (pairWord x (adv n)) (pairWord ρ (optW (fMsg ρ)))) = [true]))
          fMsg (fun _ => 1) allM hallM_nd
          (fun ρ hρ => (hallM_mem _).mpr (hmsg_bd ρ (List.mem_filter.mp hρ).1))
        have h1 : (allM.map fun m => (optS m).length).sum =
            ((((wordsOfLen d).filter fun ρ =>
              decide (V (pairWord (pairWord x (adv n)) (pairWord ρ (optW (fMsg ρ)))) = [true])).map
              fun _ => 1).sum) := by
          rw [hpart]
          refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
          rw [bt_sum_map_const_nat, Nat.mul_one, List.filter_filter]
          refine congrArg List.length (List.filter_congr fun ρ _ => ?_)
          by_cases h1 : fMsg ρ = m <;>
            by_cases h2 : V (pairWord (pairWord x (adv n)) (pairWord ρ (optW (fMsg ρ)))) = [true] <;>
            simp [fMsg, h1, h2]
        rw [h1, bt_sum_map_const_nat, Nat.mul_one]
      let optSum : Nat := (allM.map fun m => (optS m).length).sum
      have hsum_bd : 2 ^ 24 * (d + 1) ^ 2 * optSum ≤ 2 ^ d := by
        have hopt' : optSum = ((wordsOfLen d).filter fun ρ =>
            decide (V (pairWord (pairWord x (adv n)) (pairWord ρ (optW (fMsg ρ)))) = [true])).length :=
          hopt_sum
        rw [hopt']
        let cntGood := ((wordsOfLen d).filter fun ρ =>
          decide (V (pairWord (pairWord x (adv n)) (pairWord ρ (optW (fMsg ρ)))) = [true])).length
        have h2 : 18 ^ s * (2 ^ 24 * (d + 1) ^ 2 * cntGood) ≤ 18 ^ s * 2 ^ d := by
          calc 18 ^ s * (2 ^ 24 * (d + 1) ^ 2 * cntGood)
              = 2 ^ 24 * (d + 1) ^ 2 * (18 ^ s * cntGood) := by ring
            _ ≤ 2 ^ 24 * (d + 1) ^ 2 * (16 ^ s * 2 ^ d) := Nat.mul_le_mul_left _ herr_le
            _ = (2 ^ 24 * (d + 1) ^ 2 * 16 ^ s) * 2 ^ d := by ring
            _ ≤ 18 ^ s * 2 ^ d := Nat.mul_le_mul_right _ hbeat
        exact Nat.le_of_mul_le_mul_left h2 (pow_pos (by omega) s)
      let badLargeK : Nat → Word → Bool := fun k r =>
        let t₁ := (d - k) - shift
        decide (∃ m ∈ allM, 1 ≤ (optS m).length ∧ 2 ^ k ≤ 64 * (optS m).length ∧
          gf2Hash (M + 1) t₁ (r.take (t₁ * (M + 2))) (padMsg M m) = List.replicate t₁ false)
      let badLarge : Word → Bool := fun r => (List.range (d + 1)).any fun k => badLargeK k r
      have hbadL_ub : 6 * ((wordsOfLen rAMLen).filter badLarge).length ≤ 2 ^ rAMLen :=
        gs_soundness_badLarge_ub d M rAMLen shift allM optS hshift.2
          (show d * (M + 2) ≤ rAMLen from by dsimp only [K1] at *; omega) hsum_bd
      let allTrips : List (Nat × Word × Word) :=
        (List.range (d + 1)).flatMap fun k =>
          allM.flatMap fun m => allW.map fun w => (k, m, w)
      have hallTrips_len : allTrips.length ≤ (d + 1) * 2 ^ (M + 1) * 2 ^ (mw + 1) := by
        have hlen := list_trips_length (List.range (d + 1)) allM allW
        rw [List.length_range] at hlen
        calc allTrips.length = (d + 1) * (allM.length * allW.length) := hlen
          _ ≤ (d + 1) * (2 ^ (M + 1) * 2 ^ (mw + 1)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hallM_len hallW_len)
          _ = (d + 1) * 2 ^ (M + 1) * 2 ^ (mw + 1) := by ring
      let badSmallT : (Nat × Word × Word) → Word → Bool := fun ⟨k, m, w⟩ r =>
        decide (5 ≤ k ∧ 64 * (S_mw m w).length < 2 ^ k ∧
          s₂ ≤ blockCount (fun k2 => decide (∃ ρ ∈ wordsOfLen d,
            gf2Hash d (k - 4) (k2.take ((k - 4) * (d + 1))) ρ = List.replicate (k - 4) false ∧
            msgFn (pairWord (pairWord x (adv n)) ρ) = m ∧
            V (pairWord (pairWord x (adv n)) (pairWord ρ w)) = [true]))
            (d * (d + 1)) (2 * s₂) (r.drop K1))
      let badSmall : Word → Bool := fun r => allTrips.any fun t => badSmallT t r
      have hbadS_ub : 6 * ((wordsOfLen rAMLen).filter badSmall).length ≤ 2 ^ rAMLen :=
        gs_soundness_badSmall_ub msgFn V d M mw s₂ K1 rAMLen x (adv n) allTrips S_mw
          (fun _ _ => rfl)
          (fun ⟨k, m, w⟩ ht => by
            simp only [allTrips, List.mem_flatMap, List.mem_map, List.mem_range] at ht
            rcases ht with ⟨k', hk', _, _, _, _, heq⟩
            cases heq; omega)
          hallTrips_len hs2_beat hr_exp_hit
      have hs2_ge1 : 1 ≤ s₂ := by
        have h1B := Nat.one_le_pow kB N hN1
        have hcB1 : 1 ≤ cB := by dsimp only [cB]; omega
        exact Nat.mul_pos hcB1 h1B
      have himp_bad : ((wordsOfLen rAMLen).filter fun r =>
          @decide (∃ w : Word, w.length ≤ mwAM ∧
            V_am (pairWord (pairWord x (advFull n)) (pairWord r w)) = [true])
            (Classical.propDecidable _)).length ≤
          ((wordsOfLen rAMLen).filter fun r => badLarge r || badSmall r).length :=
        gs_soundness_imp_bad msgFn V cRho kRho cM kM cw kw cB kB d M mw s₂ shift K1 rAMLen mwAM
          x (adv n) (advFull n) rfl rfl rfl rfl rfl rfl hs2_ge1
          allM allW allTrips
          hallM_mem hallW_mem (fun k m w hkd hmm hwm => by
            simp only [allTrips, List.mem_flatMap, List.mem_map, List.mem_range]
            exact ⟨k, Nat.lt_succ_of_le hkd, m, hmm, w, hwm, rfl⟩)
          optW S_mw (fun _ _ => rfl) (fun m w hwm => ip2BestW_spec msgFn V x (adv n) d mw m w hwm)
      have hbad_sum := bt_filter_or_le (wordsOfLen rAMLen) badLarge badSmall
      have hfin_2 : 2 * (3 * (((wordsOfLen rAMLen).filter badLarge).length +
          ((wordsOfLen rAMLen).filter badSmall).length)) ≤ 2 * 2 ^ rAMLen := by
        rw [Nat.mul_add 3, Nat.mul_add 2, ← Nat.mul_assoc, ← Nat.mul_assoc]
        exact (Nat.add_le_add hbadL_ub hbadS_ub).trans_eq (Nat.two_mul _).symm
      have hfin3 : 3 * (((wordsOfLen rAMLen).filter badLarge).length +
          ((wordsOfLen rAMLen).filter badSmall).length) ≤ 2 ^ rAMLen :=
        Nat.le_of_mul_le_mul_left hfin_2 (by decide)
      exact (Nat.mul_le_mul_left 3 himp_bad).trans ((Nat.mul_le_mul_left 3 hbad_sum).trans hfin3)

/-! ## Section 2: Bogdanov–Trevisan Non-Adaptive Black-Box Barrier -/

open PNP.BogdanovTrevisanReductionCore

export PNP.BogdanovTrevisanReductionCore
  (NonAdaptiveBBReduction OneQueryBBReduction QuasiUniformBBReduction JointQuasiUniformBBReduction
   oneQuery_implies_nonAdaptive quasiUniform_implies_nonAdaptive jointQuasiUniform_implies_quasiUniform
   bbReduction_amplify bogdanov_trevisan_heavy_hitter_elimination oneQuery_neg jointQuasiUniform_neg)

/-- **Bogdanov–Trevisan Multi-Query Quasi-Uniform Barrier:**
any language `L` admitting a jointly quasi-uniform non-adaptive black-box worst-case-to-average-case
reduction to an `NP` language `L'` lies in `coNP/poly` (and `NP/poly`). -/
theorem bogdanov_trevisan_quasi_uniform_multi_query {L L' : Word → Bool} {D : PTimeSampler}
    (hJ : JointQuasiUniformBBReduction L L' D) (hNP : InNP L') :
    InCoNPPoly L ∧ InNPPoly L :=
  ⟨(inCoNPPoly_iff_inNPPoly_neg L).mpr
      (inCoreAMPoly_implies_inNPPoly (privateIP2_implies_inCoreAMPoly
        (bt_jointQuasiUniform_privateIP2 (jointQuasiUniform_neg hJ) hNP))),
   inCoreAMPoly_implies_inNPPoly (privateIP2_implies_inCoreAMPoly
      (bt_jointQuasiUniform_privateIP2 hJ hNP))⟩


/-- **Bogdanov–Trevisan Unconditional 1-Query Barrier:**
any language `L` admitting a 1-query non-adaptive black-box worst-case-to-average-case
reduction to an `NP` language `L'` lies in `coNP/poly` (and `NP/poly`). -/
theorem bogdanov_trevisan_unconditional_1query {L L' : Word → Bool} {D : PTimeSampler}
    (h1 : OneQueryBBReduction L L' D) (hNP : InNP L') :
    InCoNPPoly L ∧ InNPPoly L :=
  ⟨(inCoNPPoly_iff_inNPPoly_neg L).mpr
      (inCoreAMPoly_implies_inNPPoly (privateIP2_implies_inCoreAMPoly
        (bt_oneQuery_privateIP2 (oneQuery_neg h1) hNP))),
   inCoreAMPoly_implies_inNPPoly (privateIP2_implies_inCoreAMPoly
      (bt_oneQuery_privateIP2 h1 hNP))⟩

/-- A smooth non-adaptive black-box worst-case-to-average-case reduction from `L` to `(L', D)`
is either an unconditional 1-query non-adaptive reduction or a multi-query jointly
quasi-uniform non-adaptive reduction. -/
def SmoothNonAdaptiveBBReduction (L L' : Word → Bool) (D : PTimeSampler) : Prop :=
  OneQueryBBReduction L L' D ∨ JointQuasiUniformBBReduction L L' D

/-- **Bogdanov–Trevisan Barrier Theorem (`bogdanov_trevisan_bb_implies_coNP_poly`):**
if `L` admits a smooth non-adaptive black-box worst-case-to-average-case reduction to an `NP`
language `L'` under sampler `D`, then `L ∈ coNP/poly` and `L ∈ NP/poly`. -/
theorem bogdanov_trevisan_bb_implies_coNP_poly {L L' : Word → Bool} {D : PTimeSampler}
    (hRed : SmoothNonAdaptiveBBReduction L L' D) (hNP : InNP L') :
    InCoNPPoly L ∧ InNPPoly L := by
  rcases hRed with h1 | hJ
  · exact bogdanov_trevisan_unconditional_1query h1 hNP
  · exact bogdanov_trevisan_quasi_uniform_multi_query hJ hNP

/-- **SAT Non-Adaptive Black-Box Barrier:**
`SATCertificate.satWord` admits no smooth non-adaptive black-box worst-case-to-average-case
reduction to any `NP` language unless `SATCertificate.satWord ∈ coNP/poly` (and `NP/poly`). -/
theorem satWord_no_bb_worst_to_avg_unless_np_in_coNP_poly :
    (∃ (L' : Word → Bool) (D : PTimeSampler),
      InNP L' ∧ SmoothNonAdaptiveBBReduction SATCertificate.satWord L' D) →
    InCoNPPoly SATCertificate.satWord ∧ InNPPoly SATCertificate.satWord := by
  rintro ⟨L', D, hNP, hRed⟩
  exact bogdanov_trevisan_bb_implies_coNP_poly hRed hNP

end PNP.BogdanovTrevisanBlackBoxBarrier
