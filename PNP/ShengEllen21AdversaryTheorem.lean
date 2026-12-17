/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.ShengEllen21SyncMPCore
import PNP.ShengEllen21BinaryExtTheorem
import PNP.ShengEllen21BadAlgoTheorem
import PNP.ShengEllen21AdversaryCore

/-!
# Impossibility of Extension-Based Lower Bounds for Synchronous `k`-Set Agreement (Sheng & Ellen 2021, Theorem 3)

This module completes Section 5 of Yilun Sheng and Faith Ellen, *"Extension-Based Proofs for
Synchronous Message Passing"*, *35th International Symposium on Distributed Computing (DISC 2021)*,
LIPIcs Vol. 209, Article No. 36, pp. 36:1–36:17, `doi:10.4230/LIPIcs.DISC.2021.36`.

## Main Theorems

1. **Phase `t` Agreement (`Section 1`):**
   - `adversaryA_lemma14` (**Lemma 14**): Outputting `m* = pickMinAdopter C_{t-1}` forces
     `self.adopt = m*` and `≤ k` distinct values seen in round `t` (using `(m* + 1) mod (k + 1)`).
   - `adversaryA_obs15` (**Observation 15**): Seeing `self.adopt` twice forces outputting
     `self.adopt`.
   - `adversaryA_lemma16` (**Lemma 16**): `B(m*)` outputs at most `k` distinct values in `C_t`.
2. **Consistency and Main Theorem 3 (`Section 2`):**
   - `playGame_reach`: Every configuration queried or chosen during `playGame` is validly
     reachable from `out.initCfg`.
   - `adversaryA_lemma17` (**Lemma 17**) and `adversaryA_lemma18` (**Lemma 18**): Every positive
     and negative response of `adversaryA` across Phases `0 .. t` agrees with `B(m*)` (using
     `2k - 1 ≥ k + 1` for `k ≥ 2`).
   - `shengEllen21_theorem3` (**Theorem 3**): For all `k ≥ 2` and `t ≥ 2`, every valid prover
     loses against `adversaryA` for `k`-set agreement among `n = k * (t + 1) + 1` processes.
-/

set_option autoImplicit false

namespace PNP.ShengEllen21AdversaryTheorem

open PNP.ShengEllen21SyncMPCore
open PNP.ShengEllen21BinaryExtTheorem
open PNP.ShengEllen21BadAlgoTheorem
open PNP.ShengEllen21AdversaryCore

/-! ## Section 1: Phase `t` Properties and `k`-Agreement (`Lemma 14`, `Observation 15`, `Lemma 16`) -/

/-- **Lemma 14:** If `B(m*)` (with `m* = pickMinAdopter C_{t-1}`) outputs `m*` at surviving process
`p_i` in round `t` from a configuration `C_{t-1}` reachable in `t - 1` valid `k`-crash rounds,
then `p_i` had adopted `m*` in `C_{t-1}` and `p_i` saw at most `k` distinct values during `σ'_t`. -/
theorem adversaryA_lemma14 {t k : ℕ} (ht : 2 ≤ t) (hk : 2 ≤ k)
    (x : InitCfg (k * (t + 1) + 1) (Fin (k + 1)))
    {pref : List (OneRoundSched (k * (t + 1) + 1))}
    (hPrefLen : pref.length = t - 1) (hPrefValid : ValidSched (initSyncCfg x) k pref)
    {σt : OneRoundSched (k * (t + 1) + 1)} {pi : Fin (k * (t + 1) + 1)}
    {si vi' : FullView (k * (t + 1) + 1) (Fin (k + 1))}
    (hCi : runSched (initSyncCfg x) pref pi = some si)
    (hStep : stepConfig (runSched (initSyncCfg x) pref) σt pi = some vi')
    (hDec : (badAlgo (k * (t + 1) + 1) t k
      (pickMinAdopter (runSched (initSyncCfg x) pref))).decide pi vi' =
      pickMinAdopter (runSched (initSyncCfg x) pref)) :
    let C := runSched (initSyncCfg x) pref
    si.adopt = pickMinAdopter C ∧
      (seenValuesSet si pi (buildRecv C σt pi)).card ≤ k := by
  let n := k * (t + 1) + 1
  set C := runSched (initSyncCfg x) pref
  set mStar := pickMinAdopter C
  set recv := buildRecv C σt pi
  have hStarLe1 : adopterCount C mStar ≤ 1 :=
    adopterCount_pickMinAdopter_le_one (by omega : 1 ≤ t) x hPrefLen hPrefValid
  have hSeenLe1 : seenCountOf si pi recv mStar ≤ 1 :=
    le_trans (seenCountOf_le_adopterCount hCi mStar) hStarLe1
  rw [stepConfig_some_eq_buildRecv hCi hStep] at hDec
  dsimp only [badAlgo, badAlgoDecide] at hDec
  have hBranch : si.adopt = mStar ∧ ¬ BadAlgoCase1 si pi recv ∧ ¬ BadAlgoCase2 mStar si pi recv := by
    split_ifs at hDec with h1 h2
    · exfalso
      have hMem := Finset.min'_mem (twiceSeenValues si pi recv)
        (twiceSeenValues_nonempty_of_count h1.1 h1.2.1)
      rw [hDec] at hMem
      simp only [twiceSeenValues, Finset.mem_filter, Finset.mem_univ, true_and] at hMem
      omega
    · exfalso
      have hmLtK : mStar.val < k + 1 := mStar.isLt
      have hv := congrArg Fin.val hDec
      dsimp only at hv
      by_cases hmk : mStar.val = k
      · rw [hmk, Nat.mod_self] at hv
        omega
      · have hmLt : mStar.val + 1 < k + 1 := by omega
        rw [Nat.mod_eq_of_lt hmLt] at hv
        omega
    · exact ⟨hDec, h1, h2⟩
  rcases hBranch with ⟨hDec, hNot1, hNot2⟩
  refine ⟨hDec, ?_⟩
  by_contra hGtK
  have hGt : k < (seenValuesSet si pi recv).card := not_le.mp hGtK
  have hSeenUniv : seenValuesSet si pi recv = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_univ, Fintype.card_fin]; exact hGt)
  have hAllSeen : ∀ v : Fin (k + 1), 1 ≤ seenCountOf si pi recv v := fun v => by
    have hv : v ∈ seenValuesSet si pi recv := hSeenUniv ▸ Finset.mem_univ v
    exact (Finset.mem_filter.mp hv).2
  have hExistsNot1 : ∃ m0 : Fin (k + 1), seenCountOf si pi recv m0 ≠ 1 := by
    by_contra hAll1
    apply hNot2
    refine ⟨hDec, fun v => ?_⟩
    by_contra hNe1
    exact hAll1 ⟨v, hNe1⟩
  rcases hExistsNot1 with ⟨m0, hm0Ne1⟩
  have hm0Ge2 : 2 ≤ seenCountOf si pi recv m0 := by
    have h1 := hAllSeen m0
    omega
  have hm0Ne : m0 ≠ mStar := fun h => by
    rw [h] at hm0Ge2
    omega
  have hRecvSelf0 : recvValCount pi recv si.adopt = 0 := by
    have hS : seenCountOf si pi recv si.adopt ≤ 1 := hDec ▸ hSeenLe1
    simp only [seenCountOf, ↓reduceIte] at hS
    omega
  have hRecvOther : ∀ v : Fin (k + 1), v ≠ si.adopt → 1 ≤ recvValCount pi recv v := fun v hv => by
    have h1 := hAllSeen v
    simp only [seenCountOf, hv.symm, ↓reduceIte, Nat.add_zero] at h1
    exact h1
  have hm0RecvGe2 : 2 ≤ recvValCount pi recv m0 := by
    have hm0NeSelf : si.adopt ≠ m0 := hDec ▸ hm0Ne.symm
    have hEq := hm0Ge2
    simp only [seenCountOf, hm0NeSelf, ↓reduceIte, Nat.add_zero] at hEq
    exact hEq
  let sendersOf : Fin (k + 1) → Finset (Fin n) := fun v =>
    (Finset.univ.erase pi).filter fun j => (getRecv recv j).map FullView.adopt = some v
  have hDisj : ∀ a b : Fin (k + 1), a ≠ b → Disjoint (sendersOf a) (sendersOf b) := fun a b hab => by
    rw [Finset.disjoint_left]
    intro j hja hjb
    have ha := (Finset.mem_filter.mp hja).2
    have hb := (Finset.mem_filter.mp hjb).2
    rw [ha, Option.some.injEq] at hb
    exact hab hb
  have hSubSenders : ∀ v : Fin (k + 1), sendersOf v ⊆ recvSenders pi recv := fun v j hj => by
    rcases Finset.mem_filter.mp hj with ⟨hjEr, hjMap⟩
    refine Finset.mem_filter.mpr ⟨hjEr, ?_⟩
    cases hGet : getRecv recv j with
    | none => simp [hGet] at hjMap
    | some _ => simp
  let S := (Finset.univ.erase mStar).erase m0
  have hCardS : S.card = k - 1 := by
    have hm0MemEr : m0 ∈ (Finset.univ.erase mStar : Finset (Fin (k + 1))) :=
      Finset.mem_erase.mpr ⟨hm0Ne, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hm0MemEr, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hSMul := card_mul_le_card_biUnion (S := S) (f := sendersOf) (d := 1)
    (fun a _ b _ hab => hDisj a b hab)
    (fun v hv => by
      have hvNe : v ≠ si.adopt := by
        rw [hDec]
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
      exact hRecvOther v hvNe)
  rw [one_mul, hCardS] at hSMul
  have hDisjUnion : Disjoint (S.biUnion sendersOf) (sendersOf m0) := by
    rw [Finset.disjoint_biUnion_left]
    intro v hv
    exact hDisj v m0 (Finset.mem_erase.mp hv).1
  have hUnionSub : S.biUnion sendersOf ∪ sendersOf m0 ⊆ recvSenders pi recv :=
    Finset.union_subset (Finset.biUnion_subset.mpr fun v _ => hSubSenders v) (hSubSenders m0)
  have hMsgGe : k + 1 ≤ recvMsgCount pi recv := by
    have hc := Finset.card_le_card hUnionSub
    rw [Finset.card_union_of_disjoint hDisjUnion] at hc
    change k - 1 ≤ (S.biUnion sendersOf).card at hSMul
    change 2 ≤ (sendersOf m0).card at hm0RecvGe2
    change (S.biUnion sendersOf).card + (sendersOf m0).card ≤ recvMsgCount pi recv at hc
    omega
  exact hNot1 ⟨hMsgGe, hRecvSelf0, hRecvOther⟩

/-- **Lemma 14** specialized to the Phase-`t` responder `(adversaryA ht hk).respT`. -/
theorem adversaryA_respT_lemma14 {t k : ℕ} (ht : 2 ≤ t) (hk : 2 ≤ k)
    (x : InitCfg (k * (t + 1) + 1) (Fin (k + 1)))
    {pref : List (OneRoundSched (k * (t + 1) + 1))}
    (hPrefLen : pref.length = t - 1) (hPrefValid : ValidSched (initSyncCfg x) k pref)
    (q : PhaseTQuery (k * (t + 1) + 1))
    {si vi' : FullView (k * (t + 1) + 1) (Fin (k + 1))}
    (hCi : runSched (initSyncCfg x) pref q.proc = some si)
    (hStep : stepConfig (runSched (initSyncCfg x) pref) q.stepSched q.proc = some vi')
    (hAns : (adversaryA ht hk).respT (runSched (initSyncCfg x) pref) q =
      pickMinAdopter (runSched (initSyncCfg x) pref)) :
    let C := runSched (initSyncCfg x) pref
    si.adopt = pickMinAdopter C ∧
      (seenValuesSet si q.proc (buildRecv C q.stepSched q.proc)).card ≤ k := by
  dsimp only [adversaryA, respTA] at hAns
  rw [hStep] at hAns
  exact adversaryA_lemma14 ht hk x hPrefLen hPrefValid hCi hStep hAns

/-- **Observation 15:** If active process `p_i` saw its `C_{t-1}`-adopted value at least twice
during `σ'_t`, then `B(m*)` and `(adversaryA ht hk).respT` output `adopt(C_{t-1}, p_i)`. -/
theorem adversaryA_obs15 {t k : ℕ} (ht : 2 ≤ t) (hk : 2 ≤ k)
    (C : SyncConfig (k * (t + 1) + 1) (Fin (k + 1)))
    (q : PhaseTQuery (k * (t + 1) + 1))
    {si vi' : FullView (k * (t + 1) + 1) (Fin (k + 1))}
    (hCi : C q.proc = some si) (hStep : stepConfig C q.stepSched q.proc = some vi')
    (hTwice : 2 ≤ seenCountOf si q.proc (buildRecv C q.stepSched q.proc) si.adopt) :
    (adversaryA ht hk).respT C q = si.adopt := by
  dsimp only [adversaryA, respTA]
  rw [hStep]
  exact badAlgo_obs5 (pickMinAdopter C) hCi hStep hTwice

/-- **Lemma 16 (`k`-Agreement in `C_t`):** For any configuration `C_{t-1}` reachable in `t - 1`
valid `k`-crash rounds and any valid round-`t` schedule `σ_t` from `C_{t-1}`, `B(m*)` (with
`m* = pickMinAdopter C_{t-1}`) outputs at most `k` distinct values in `stepConfig C_{t-1} σ_t`. -/
theorem adversaryA_lemma16 {t k : ℕ} (ht : 2 ≤ t) (hk : 2 ≤ k)
    (x : InitCfg (k * (t + 1) + 1) (Fin (k + 1)))
    {pref : List (OneRoundSched (k * (t + 1) + 1))}
    (hPrefLen : pref.length = t - 1) (hPrefValid : ValidSched (initSyncCfg x) k pref)
    (σt : OneRoundSched (k * (t + 1) + 1)) :
    let C := runSched (initSyncCfg x) pref
    SatisfiesKAgreement k (badAlgo (k * (t + 1) + 1) t k (pickMinAdopter C))
      (stepConfig C σt) := by
  intro C
  let n := k * (t + 1) + 1
  let mStar := pickMinAdopter C
  let Alg := badAlgo n t k mStar
  let Ct := stepConfig C σt
  by_contra hNot
  have hGtK : k < (outputSet Alg Ct).card := not_le.mp hNot
  have hOutUniv : outputSet Alg Ct = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have hOutWitness : ∀ m : Fin (k + 1), ∃ q : Fin n, ∃ vq : FullView n (Fin (k + 1)),
      Ct q = some vq ∧ Alg.decide q vq = m := fun m => by
    have hm : m ∈ outputSet Alg Ct := hOutUniv ▸ Finset.mem_univ m
    simp only [outputSet, Finset.mem_biUnion, Finset.mem_univ, true_and] at hm
    rcases hm with ⟨q, hq⟩
    cases hCtq : Ct q with
    | none => simp [hCtq] at hq
    | some vq =>
      rw [hCtq, Finset.mem_singleton] at hq
      exact ⟨q, vq, hCtq, hq.symm⟩
  let qOf : Fin (k + 1) → Fin n := fun m => (hOutWitness m).choose
  let vOf : Fin (k + 1) → FullView n (Fin (k + 1)) := fun m => (hOutWitness m).choose_spec.choose
  have hStepQ : ∀ m : Fin (k + 1), Ct (qOf m) = some (vOf m) :=
    fun m => (hOutWitness m).choose_spec.choose_spec.1
  have hDecQ : ∀ m : Fin (k + 1), Alg.decide (qOf m) (vOf m) = m :=
    fun m => (hOutWitness m).choose_spec.choose_spec.2
  have hPriorExists : ∀ m : Fin (k + 1), ∃ s : FullView n (Fin (k + 1)),
      C (qOf m) = some s := fun m => by
    have hIs : (C (qOf m)).isSome :=
      (stepConfig_isSome_iff.mp (by change (Ct (qOf m)).isSome; rw [hStepQ m]; rfl)).1
    exact Option.isSome_iff_exists.mp hIs
  let sOf : Fin (k + 1) → FullView n (Fin (k + 1)) := fun m => (hPriorExists m).choose
  have hCQ : ∀ m : Fin (k + 1), C (qOf m) = some (sOf m) :=
    fun m => (hPriorExists m).choose_spec
  have hSendUnivQ : ∀ m : Fin (k + 1), σt (qOf m) = Finset.univ := fun m =>
    (stepConfig_isSome_iff.mp (by change (Ct (qOf m)).isSome; rw [hStepQ m]; rfl)).2
  have hLem14 := adversaryA_lemma14 ht hk x hPrefLen hPrefValid (hCQ mStar) (hStepQ mStar)
    (hDecQ mStar)
  dsimp only at hLem14
  have hSeenLeK : (seenValuesSet (sOf mStar) (qOf mStar) (buildRecv C σt (qOf mStar))).card ≤ k :=
    hLem14.2
  have hAdoptSubSeen : Finset.univ.image (fun m : Fin (k + 1) => (sOf m).adopt) ⊆
      seenValuesSet (sOf mStar) (qOf mStar) (buildRecv C σt (qOf mStar)) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨m, _, rfl⟩
    simp only [seenValuesSet, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hEq : qOf m = qOf mStar
    · have hSEq : sOf m = sOf mStar := by
        have h1 := hCQ m
        rw [hEq, hCQ mStar, Option.some.injEq] at h1
        exact h1.symm
      rw [hSEq]
      simp [seenCountOf]
    · have hInRecv : qOf m ∈ (Finset.univ.erase (qOf mStar)).filter fun j =>
          (getRecv (buildRecv C σt (qOf mStar)) j).map FullView.adopt = some (sOf m).adopt := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hEq, Finset.mem_univ _⟩, ?_⟩
        rw [getRecv_buildRecv]
        simp only [hEq, ne_eq, not_false_eq_true, hSendUnivQ m, Finset.mem_univ, and_self,
          ↓reduceIte, hCQ m, Option.map_some]
      have hPos : 1 ≤ recvValCount (qOf mStar) (buildRecv C σt (qOf mStar)) (sOf m).adopt :=
        Finset.card_pos.mpr ⟨qOf m, hInRecv⟩
      simp only [seenCountOf]
      omega
  have hImgLt : (Finset.univ.image (fun m : Fin (k + 1) => (sOf m).adopt)).card < k + 1 :=
    lt_of_le_of_lt (Finset.card_le_card hAdoptSubSeen) (by omega)
  have hNeUniv : Finset.univ.image (fun m : Fin (k + 1) => (sOf m).adopt) ≠ Finset.univ :=
    fun hEq => by
      have hc := congrArg Finset.card hEq
      rw [Finset.card_univ, Fintype.card_fin] at hc
      omega
  have hExistsM0 : ∃ m0 : Fin (k + 1),
      m0 ∉ Finset.univ.image (fun m : Fin (k + 1) => (sOf m).adopt) := by
    by_contra hAll
    apply hNeUniv
    ext v
    simp only [Finset.mem_univ, iff_true]
    by_contra hv
    exact hAll ⟨v, hv⟩
  rcases hExistsM0 with ⟨m0, hm0⟩
  have hm0NeAdopt : ∀ m : Fin (k + 1), (sOf m).adopt ≠ m0 := fun m hEq =>
    hm0 (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, hEq⟩)
  let seq : ℕ → Fin (k + 1) := Nat.rec m0 (fun _ prev => (sOf prev).adopt)
  have hSeqZero : seq 0 = m0 := rfl
  have hSeqSucc : ∀ i : ℕ, seq (i + 1) = (sOf (seq i)).adopt := fun _ => rfl
  have hDup : ∃ j : ℕ, 1 ≤ j ∧ ∃ i < j, seq i = seq j := by
    have hCardLt : Fintype.card (Fin (k + 1)) < Fintype.card (Fin (k + 2)) := by
      simp [Fintype.card_fin]
    obtain ⟨a, b, hab, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun idx : Fin (k + 2) => seq idx.val) hCardLt
    rcases lt_trichotomy a.val b.val with hlt | hEqVal | hgt
    · exact ⟨b.val, by omega, a.val, hlt, hEq⟩
    · exact absurd (Fin.ext hEqVal) hab
    · exact ⟨a.val, by omega, b.val, hgt, hEq.symm⟩
  let P : ℕ → Prop := fun j => 1 ≤ j ∧ ∃ i < j, seq i = seq j
  let j := @Nat.find P (Classical.decPred P) hDup
  have hjSpec : P j := @Nat.find_spec P (Classical.decPred P) hDup
  rcases hjSpec.2 with ⟨i, hij, hSeqEq⟩
  have hiPos : 1 ≤ i := by
    by_contra hi0
    have hiZero : i = 0 := by omega
    rw [hiZero, hSeqZero] at hSeqEq
    have hjPos : j = (j - 1) + 1 := by omega
    rw [hjPos, hSeqSucc] at hSeqEq
    exact hm0NeAdopt (seq (j - 1)) hSeqEq.symm
  have hjGe2 : 2 ≤ j := by omega
  have hPrevNe : seq (i - 1) ≠ seq (j - 1) := by
    intro hEqPrev
    have hPPrev : P (j - 1) := ⟨by omega, i - 1, by omega, hEqPrev⟩
    exact @Nat.find_min P (Classical.decPred P) hDup (j - 1) (by omega : j - 1 < j) hPPrev
  have hAdoptSame : (sOf (seq (i - 1))).adopt = (sOf (seq (j - 1))).adopt := by
    have hi1 : i = (i - 1) + 1 := by omega
    have hj1 : j = (j - 1) + 1 := by omega
    calc (sOf (seq (i - 1))).adopt = seq i := by rw [hi1, hSeqSucc]
      _ = seq j := hSeqEq
      _ = (sOf (seq (j - 1))).adopt := by rw [hj1, hSeqSucc]
  have hqNe : qOf (seq (i - 1)) ≠ qOf (seq (j - 1)) := by
    intro hEqQ
    have hvEq : vOf (seq (i - 1)) = vOf (seq (j - 1)) := by
      have h1 := hStepQ (seq (i - 1))
      rw [hEqQ, hStepQ (seq (j - 1)), Option.some.injEq] at h1
      exact h1.symm
    have hd1 := hDecQ (seq (i - 1))
    rw [hEqQ, hvEq, hDecQ (seq (j - 1))] at hd1
    exact hPrevNe hd1.symm
  have hSeenTwiceI : 2 ≤ seenCountOf (sOf (seq (i - 1))) (qOf (seq (i - 1)))
      (buildRecv C σt (qOf (seq (i - 1)))) (sOf (seq (i - 1))).adopt := by
    have hIn : qOf (seq (j - 1)) ∈ (Finset.univ.erase (qOf (seq (i - 1)))).filter fun p =>
        (getRecv (buildRecv C σt (qOf (seq (i - 1)))) p).map FullView.adopt =
          some (sOf (seq (i - 1))).adopt := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hqNe.symm, Finset.mem_univ _⟩, ?_⟩
      rw [getRecv_buildRecv]
      simp only [hqNe.symm, ne_eq, not_false_eq_true, hSendUnivQ (seq (j - 1)), Finset.mem_univ,
        and_self, ↓reduceIte, hCQ (seq (j - 1)), Option.map_some, Option.some.injEq]
      exact hAdoptSame.symm
    have hPos : 1 ≤ recvValCount (qOf (seq (i - 1))) (buildRecv C σt (qOf (seq (i - 1))))
        (sOf (seq (i - 1))).adopt :=
      Finset.card_pos.mpr ⟨qOf (seq (j - 1)), hIn⟩
    simp only [seenCountOf, ↓reduceIte]
    omega
  have hSeenTwiceJ : 2 ≤ seenCountOf (sOf (seq (j - 1))) (qOf (seq (j - 1)))
      (buildRecv C σt (qOf (seq (j - 1)))) (sOf (seq (j - 1))).adopt := by
    have hIn : qOf (seq (i - 1)) ∈ (Finset.univ.erase (qOf (seq (j - 1)))).filter fun p =>
        (getRecv (buildRecv C σt (qOf (seq (j - 1)))) p).map FullView.adopt =
          some (sOf (seq (j - 1))).adopt := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hqNe, Finset.mem_univ _⟩, ?_⟩
      rw [getRecv_buildRecv]
      simp only [hqNe, ne_eq, not_false_eq_true, hSendUnivQ (seq (i - 1)), Finset.mem_univ,
        and_self, ↓reduceIte, hCQ (seq (i - 1)), Option.map_some, Option.some.injEq]
      exact hAdoptSame
    have hPos : 1 ≤ recvValCount (qOf (seq (j - 1))) (buildRecv C σt (qOf (seq (j - 1))))
        (sOf (seq (j - 1))).adopt :=
      Finset.card_pos.mpr ⟨qOf (seq (i - 1)), hIn⟩
    simp only [seenCountOf, ↓reduceIte]
    omega
  have hOutI := (badAlgo_obs5 (t := t) mStar (hCQ (seq (i - 1))) (hStepQ (seq (i - 1)))
    hSeenTwiceI).symm.trans (hDecQ (seq (i - 1)))
  have hOutJ := (badAlgo_obs5 (t := t) mStar (hCQ (seq (j - 1))) (hStepQ (seq (j - 1)))
    hSeenTwiceJ).symm.trans (hDecQ (seq (j - 1)))
  exact hPrevNe (hOutI.symm.trans (hAdoptSame.trans hOutJ))

/-! ## Section 2: Reachability, Consistency (`Lemmas 17–18`), and Theorem 3 -/

private theorem midProver_run_zero_penult {n t f : ℕ} {Val : Type}
    (R : ExtResponder n t f Val) {rem : ℕ} {C : SyncConfig n Val}
    (r : ℕ) (hRem : r + rem = t) (hr : 1 ≤ r) (mid : MidProver n Val rem C)
    (hZero : rem = 0) :
    (mid.run R r hRem hr).penultCfg = C ∧
    ∀ entry ∈ (mid.run R r hRem hr).phaseTLog, entry.1 = C := by
  induction mid generalizing r with
  | phaseTDone σt =>
    exact ⟨rfl, fun _ h => by simp [MidProver.run] at h⟩
  | @phaseTAsk C0 q cont ih =>
    have ih' := ih (R.respT C0 q) r hRem hr hZero
    refine ⟨ih'.1, fun entry hmem => ?_⟩
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rfl
    · exact ih'.2 entry hmem
  | phaseRDone _ _ => simp at hZero
  | phaseRAsk _ _ => simp at hZero

private theorem midProver_run_reach {n t f : ℕ} {Val : Type}
    (R : ExtResponder n t f Val) (x : InitCfg n Val)
    {rem : ℕ} {C : SyncConfig n Val}
    (r : ℕ) (hRem : r + rem = t) (hr : 1 ≤ r) (mid : MidProver n Val rem C)
    (hv : mid.Valid f)
    (pref : List (OneRoundSched n)) (hPrefLen : pref.length = r - 1)
    (hPrefValid : ValidSched (initSyncCfg x) f pref)
    (hC : C = runSched (initSyncCfg x) pref) :
    let out := mid.run R r hRem hr
    (∀ entry ∈ out.phaseRLog, ∃ p : List (OneRoundSched n),
      p.length = entry.1 - 1 ∧ ValidSched (initSyncCfg x) f p ∧
      entry.2.1 = runSched (initSyncCfg x) p) ∧
    (∃ p : List (OneRoundSched n), p.length = t - 1 ∧
      ValidSched (initSyncCfg x) f p ∧
      out.penultCfg = runSched (initSyncCfg x) p ∧
      (∀ entry ∈ out.phaseTLog, entry.1 = out.penultCfg) ∧
      (∃ σt : OneRoundSched n,
        σt.Applicable out.penultCfg ∧ (σt.crashesIn out.penultCfg).card ≤ f ∧
        out.finalCfg = stepConfig out.penultCfg σt)) := by
  induction mid generalizing r pref with
  | @phaseTDone C0 σt =>
    refine ⟨fun _ h => by simp [MidProver.run] at h, pref, by omega, hPrefValid, hC,
      fun _ h => by simp [MidProver.run] at h, σt, hv.1, hv.2, rfl⟩
  | @phaseTAsk C0 q cont ih =>
    rcases hv with ⟨_, hcont⟩
    have ih' := ih (R.respT C0 q) r hRem hr (hcont _) pref hPrefLen hPrefValid hC
    rcases ih' with ⟨hR, p, hpLen, hpVal, hpEq, hT, σt, hApp, hCr, hFin⟩
    have hZero := midProver_run_zero_penult R r hRem hr (cont (R.respT C0 q)) rfl
    refine ⟨hR, p, hpLen, hpVal, hpEq, fun entry hmem => ?_, σt, hApp, hCr, hFin⟩
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hZero.1.symm
    · exact hT entry hmem
  | @phaseRDone rem0 C0 σr next ih =>
    rcases hv with ⟨hApp, hCr, hNext⟩
    have hPref'Len : (pref ++ [σr]).length = (r + 1) - 1 := by
      simp [hPrefLen]; omega
    have hPref'Valid : ValidSched (initSyncCfg x) f (pref ++ [σr]) := by
      rw [validSched_append, ← hC]
      exact ⟨hPrefValid, hApp, hCr, trivial⟩
    have hC' : stepConfig C0 σr = runSched (initSyncCfg x) (pref ++ [σr]) := by
      rw [runSched_append, runSched_cons, runSched_nil, hC]
    exact ih (r + 1) (by omega) (by omega) hNext (pref ++ [σr]) hPref'Len hPref'Valid hC'
  | @phaseRAsk rem0 C0 q cont ih =>
    rcases hv with ⟨_, hcont⟩
    let hrt : r ≤ t - 1 := by omega
    have ih' := ih (R.respR r hr hrt C0 q) r hRem hr (hcont _) pref hPrefLen hPrefValid hC
    refine ⟨fun entry hmem => ?_, ih'.2⟩
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ⟨pref, hPrefLen, hPrefValid, hC⟩
    · exact ih'.1 entry hmem

/-- Every configuration logged or selected as `penultCfg` during `playGame ht R P` is validly
reachable from `initSyncCfg out.initCfg`. -/
theorem playGame_reach {n t f : ℕ} {Val : Type} (ht : 1 ≤ t)
    (R : ExtResponder n t f Val) (P : ExtProver n t Val) (hP : P.Valid f) :
    let out := playGame ht R P
    (∀ entry ∈ out.phaseRLog, ∃ p : List (OneRoundSched n),
      p.length = entry.1 - 1 ∧ ValidSched (initSyncCfg out.initCfg) f p ∧
      entry.2.1 = runSched (initSyncCfg out.initCfg) p) ∧
    (∃ p : List (OneRoundSched n), p.length = t - 1 ∧
      ValidSched (initSyncCfg out.initCfg) f p ∧
      out.penultCfg = runSched (initSyncCfg out.initCfg) p ∧
      (∀ entry ∈ out.phaseTLog, entry.1 = out.penultCfg) ∧
      (∃ σt : OneRoundSched n,
        σt.Applicable out.penultCfg ∧ (σt.crashesIn out.penultCfg).card ≤ f ∧
        out.finalCfg = stepConfig out.penultCfg σt)) := by
  induction P with
  | phase0Done x mid =>
    exact midProver_run_reach R x 1 (by omega) (le_refl 1) mid hP [] (by simp) trivial rfl
  | phase0Ask q cont ih =>
    exact ih (R.resp0 q) (hP.2 _)

private theorem midProver_run_eq_resp {n t f : ℕ} {Val : Type}
    (R : ExtResponder n t f Val) {rem : ℕ} {C : SyncConfig n Val}
    (r : ℕ) (hRem : r + rem = t) (hr : 1 ≤ r) (mid : MidProver n Val rem C) :
    (∀ entry ∈ (mid.run R r hRem hr).phaseRLog,
      ∃ (h1 : 1 ≤ entry.1) (h2 : entry.1 ≤ t - 1),
        entry.2.2.2 = R.respR entry.1 h1 h2 entry.2.1 entry.2.2.1) ∧
    (∀ entry ∈ (mid.run R r hRem hr).phaseTLog,
      entry.2.2 = R.respT entry.1 entry.2.1) := by
  induction mid generalizing r with
  | phaseTDone _ =>
    exact ⟨fun _ h => by simp [MidProver.run] at h, fun _ h => by simp [MidProver.run] at h⟩
  | @phaseTAsk C q cont ih =>
    have ih' := ih (R.respT C q) r hRem hr
    refine ⟨ih'.1, fun entry hmem => ?_⟩
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rfl
    · exact ih'.2 entry hmem
  | phaseRDone _ next ih =>
    exact ih (r + 1) (by omega) (by omega)
  | @phaseRAsk _ C q cont ih =>
    let hrt : r ≤ t - 1 := by omega
    have ih' := ih (R.respR r hr hrt C q) r hRem hr
    refine ⟨fun entry hmem => ?_, ih'.2⟩
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ⟨hr, hrt, rfl⟩
    · exact ih'.1 entry hmem

private theorem playGame_eq_resp {n t f : ℕ} {Val : Type} (ht : 1 ≤ t)
    (R : ExtResponder n t f Val) (P : ExtProver n t Val) :
    (∀ qa ∈ (playGame ht R P).phase0Log, qa.2 = R.resp0 qa.1) ∧
    (∀ entry ∈ (playGame ht R P).phaseRLog,
      ∃ (h1 : 1 ≤ entry.1) (h2 : entry.1 ≤ t - 1),
        entry.2.2.2 = R.respR entry.1 h1 h2 entry.2.1 entry.2.2.1) ∧
    (∀ entry ∈ (playGame ht R P).phaseTLog,
      entry.2.2 = R.respT entry.1 entry.2.1) := by
  induction P with
  | phase0Done x mid =>
    have hMid := midProver_run_eq_resp R 1 (by omega) (le_refl 1) mid
    exact ⟨fun _ h => by simp [playGame] at h, hMid.1, hMid.2⟩
  | phase0Ask q cont ih =>
    have ih' := ih (R.resp0 q)
    refine ⟨fun qa hqa => ?_, ih'.2.1, ih'.2.2⟩
    rcases List.mem_cons.mp hqa with rfl | hqa
    · rfl
    · exact ih'.1 qa hqa

/-- **Lemma 17 (Positive Responses Consistent with Every `B(m*)`):** Every positive response of
`adversaryA` in Phases `0 .. t - 1` satisfies `Phase0Witness` / `PhaseRWitness` for `badAlgo` with
arbitrary `m*`, and every Phase-`t` response matches `badAlgo` with `m* = pickMinAdopter C`. -/
theorem adversaryA_lemma17 {t k : ℕ} (ht : 2 ≤ t) (hk : 2 ≤ k)
    (mStar : Fin (k + 1)) :
    (∀ (q : Phase0Query (k * (t + 1) + 1) (Fin (k + 1))) {σ pi},
      (adversaryA ht hk).resp0 q = some (σ, pi) →
      Phase0Witness (badAlgo (k * (t + 1) + 1) t k mStar) q σ pi) ∧
    (∀ (r : ℕ) (hr : 1 ≤ r) (hrt : r ≤ t - 1)
      (C : SyncConfig (k * (t + 1) + 1) (Fin (k + 1)))
      (q : PhaseRQuery (k * (t + 1) + 1) (Fin (k + 1))) {σ pi},
      (adversaryA ht hk).respR r hr hrt C q = some (σ, pi) →
      PhaseRWitness (badAlgo (k * (t + 1) + 1) t k mStar) r C q σ pi) ∧
    (∀ (C : SyncConfig (k * (t + 1) + 1) (Fin (k + 1)))
      (q : PhaseTQuery (k * (t + 1) + 1)),
      PhaseTQuery.Valid C k q →
      ConsistentT (badAlgo (k * (t + 1) + 1) t k (pickMinAdopter C)) C q
        ((adversaryA ht hk).respT C q)) := by
  refine ⟨fun q σ pi hAns => ?_, fun r hr hrt C q σ pi hAns => ?_, fun C q hq => ?_⟩
  · obtain ⟨hlen, hVal, hQ, hpiQ, Cpen, σlast, sipi, vip, _, hPenEq, hRunEq,
      hCpenPi, hSipiAd, hLastStep, hSeen⟩ := adversaryA_obs8 ht hk q hAns
    have hSeenLe : (seenValuesSet sipi pi (buildRecv Cpen σlast pi)).card ≤ k := by
      rw [hSeen, Finset.card_singleton]; omega
    have hDec := badAlgo_obs4 (t := t) mStar hCpenPi hLastStep hSeenLe
    rw [hSipiAd] at hDec
    exact ⟨hlen, hVal, hQ, hpiQ, vip, hRunEq ▸ hLastStep, hDec⟩
  · by_cases hLt : r < t - 1
    · obtain ⟨hlen, hVal, Cpen, σlast, sipi, vip, _, _, hRunEq,
        hCpenPi, hSipiAd, hLastStep, hSeen⟩ := adversaryA_obs10 ht hk hr hLt C q hAns
      have hSeenLe : (seenValuesSet sipi pi (buildRecv Cpen σlast pi)).card ≤ k := by
        rw [hSeen, Finset.card_singleton]; omega
      have hDec := badAlgo_obs4 (t := t) mStar hCpenPi hLastStep hSeenLe
      rw [hSipiAd] at hDec
      exact ⟨hlen, hVal, vip, hRunEq ▸ hLastStep, hDec⟩
    · have hrEq : r = t - 1 := by omega
      subst hrEq
      obtain ⟨σ0, si, vi', rfl, hVal, hCpi, hAdpi, hStepPi, hCase⟩ :=
        adversaryA_lemma12 ht hk C q hAns
      have hDec : (badAlgo (k * (t + 1) + 1) t k mStar).decide pi vi' = q.targetVal := by
        rcases hCase with hSeenLe | hTwice
        · exact (badAlgo_obs4 (t := t) mStar hCpi hStepPi hSeenLe).trans hAdpi
        · exact (badAlgo_obs5 (t := t) mStar hCpi hStepPi (hAdpi ▸ hTwice)).trans hAdpi
      refine ⟨by simp; omega, hVal, vi', ?_, hDec⟩
      simpa [runSched] using hStepPi
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hq.2.2
    dsimp only [adversaryA, respTA]
    rw [hv]
    exact ⟨v, hv, rfl⟩

/-- **Lemma 18 (Negative Responses Consistent with Every `B(m*)`):** Every `none` response of
`adversaryA` in Phases `0 .. t - 1` (at any validly reachable `C` in Phase `t - 1`) implies `B(m*)`
has no witness (`none`) for that query. -/
theorem adversaryA_lemma18 {t k : ℕ} (ht : 2 ≤ t) (hk : 2 ≤ k)
    (mStar : Fin (k + 1)) :
    (∀ (q : Phase0Query (k * (t + 1) + 1) (Fin (k + 1))),
      (adversaryA ht hk).resp0 q = none →
      ¬ ∃ σ pi, Phase0Witness (badAlgo (k * (t + 1) + 1) t k mStar) q σ pi) ∧
    (∀ (r : ℕ) (hr : 1 ≤ r) (hrt : r < t - 1)
      (C : SyncConfig (k * (t + 1) + 1) (Fin (k + 1)))
      (q : PhaseRQuery (k * (t + 1) + 1) (Fin (k + 1))),
      (adversaryA ht hk).respR r hr (by omega) C q = none →
      ¬ ∃ σ pi, PhaseRWitness (badAlgo (k * (t + 1) + 1) t k mStar) r C q σ pi) ∧
    (∀ (x : InitCfg (k * (t + 1) + 1) (Fin (k + 1)))
      (pref : List (OneRoundSched (k * (t + 1) + 1))),
      pref.length = t - 2 →
      ValidSched (initSyncCfg x) k pref →
      ∀ (q : PhaseRQuery (k * (t + 1) + 1) (Fin (k + 1))),
        PhaseRQuery.Valid (runSched (initSyncCfg x) pref) k q →
        (adversaryA ht hk).respR (t - 1) (by omega) (le_refl _)
          (runSched (initSyncCfg x) pref) q = none →
        ¬ ∃ σ pi, PhaseRWitness (badAlgo (k * (t + 1) + 1) t k mStar) (t - 1)
          (runSched (initSyncCfg x) pref) q σ pi) := by
  refine ⟨fun q hAns hWit => ?_, fun r hr hrt C q hAns hWit => ?_,
    fun x pref hPrefLen hPrefValid q hq hAns hWit => ?_⟩
  · rcases hWit with ⟨σs, pi, hlen, hVal, hQ, _, v, hRun, hDec⟩
    cases hRev : σs.reverse with
    | nil =>
      have hNil : σs = [] := List.reverse_eq_nil_iff.mp hRev
      rw [hNil] at hlen
      simp at hlen; omega
    | cons σLast revRest =>
      have hEq : σs = revRest.reverse ++ [σLast] := by
        simpa using congrArg List.reverse hRev
      have hPrefLen : revRest.reverse.length = t - 1 := by
        have := congrArg List.length hEq
        simp only [hlen, List.length_append, List.length_singleton] at this
        omega
      have hPrefVal : ValidSched (initSyncCfg q.initCfg) q.crashBound revRest.reverse :=
        (validSched_append.mp (hEq ▸ hVal)).1
      have hPrefQ : QOnlySched q.participants revRest.reverse :=
        (qOnlySched_append.mp (hEq ▸ hQ)).1
      have hNotMem := adversaryA_obs9 ht hk q hAns hPrefLen hPrefVal hPrefQ
      set Cpen := runSched (initSyncCfg q.initCfg) revRest.reverse
      have hStep : stepConfig Cpen σLast pi = some v := by
        rwa [hEq, runSched_append, runSched_cons, runSched_nil] at hRun
      have hCiSome : (Cpen pi).isSome := (stepConfig_isSome_iff.mp (by rw [hStep]; rfl)).1
      obtain ⟨si, hCi⟩ := Option.isSome_iff_exists.mp hCiSome
      have hUnseen : seenCountOf si pi (buildRecv Cpen σLast pi) q.targetVal = 0 := by
        dsimp only [seenCountOf]
        have hSelfNe : si.adopt ≠ q.targetVal := fun h => by
          apply hNotMem
          rw [← h]
          simp only [adoptSet, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨pi, by rw [hCi]; exact Finset.mem_singleton_self _⟩
        have hCardZero : recvValCount pi (buildRecv Cpen σLast pi) q.targetVal = 0 := by
          rw [recvValCount, Finset.card_eq_zero]
          ext j
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.notMem_empty, iff_false, getRecv_buildRecv]
          rintro ⟨_, hMap⟩
          split_ifs at hMap
          · cases hCj : Cpen j with
            | none => simp [hCj] at hMap
            | some wj =>
              rw [hCj, Option.map_some, Option.some.injEq] at hMap
              apply hNotMem
              rw [← hMap]
              simp only [adoptSet, Finset.mem_biUnion, Finset.mem_univ, true_and]
              exact ⟨j, by rw [hCj]; exact Finset.mem_singleton_self _⟩
          · simp at hMap
        simp [hSelfNe, hCardZero]
      exact badAlgo_obs6 (t := t) mStar hCi hStep hUnseen hDec
  · rcases hWit with ⟨σs, pi, hlen, hVal, v, hRun, hDec⟩
    set C' := stepConfig C q.stepSched
    cases hRev : σs.reverse with
    | nil =>
      have hNil : σs = [] := List.reverse_eq_nil_iff.mp hRev
      rw [hNil] at hlen
      simp at hlen; omega
    | cons σLast revRest =>
      have hEq : σs = revRest.reverse ++ [σLast] := by
        simpa using congrArg List.reverse hRev
      have hPrefLen : revRest.reverse.length = t - 1 - r := by
        have := congrArg List.length hEq
        simp only [hlen, List.length_append, List.length_singleton] at this
        omega
      have hPrefVal : ValidSched C' q.crashBound revRest.reverse :=
        (validSched_append.mp (hEq ▸ hVal)).1
      have hNotMem := adversaryA_obs11 ht hk hr hrt C q hAns hPrefLen hPrefVal
      set Cpen := runSched C' revRest.reverse
      have hStep : stepConfig Cpen σLast pi = some v := by
        rwa [hEq, runSched_append, runSched_cons, runSched_nil] at hRun
      have hCiSome : (Cpen pi).isSome := (stepConfig_isSome_iff.mp (by rw [hStep]; rfl)).1
      obtain ⟨si, hCi⟩ := Option.isSome_iff_exists.mp hCiSome
      have hUnseen : seenCountOf si pi (buildRecv Cpen σLast pi) q.targetVal = 0 := by
        dsimp only [seenCountOf]
        have hSelfNe : si.adopt ≠ q.targetVal := fun h => by
          apply hNotMem
          rw [← h]
          simp only [adoptSet, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨pi, by rw [hCi]; exact Finset.mem_singleton_self _⟩
        have hCardZero : recvValCount pi (buildRecv Cpen σLast pi) q.targetVal = 0 := by
          rw [recvValCount, Finset.card_eq_zero]
          ext j
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.notMem_empty, iff_false, getRecv_buildRecv]
          rintro ⟨_, hMap⟩
          split_ifs at hMap
          · cases hCj : Cpen j with
            | none => simp [hCj] at hMap
            | some wj =>
              rw [hCj, Option.map_some, Option.some.injEq] at hMap
              apply hNotMem
              rw [← hMap]
              simp only [adoptSet, Finset.mem_biUnion, Finset.mem_univ, true_and]
              exact ⟨j, by rw [hCj]; exact Finset.mem_singleton_self _⟩
          · simp at hMap
        simp [hSelfNe, hCardZero]
      exact badAlgo_obs6 (t := t) mStar hCi hStep hUnseen hDec
  · rcases hWit with ⟨σs, pi, hlen, hVal, v, hRun, hDec⟩
    set C := runSched (initSyncCfg x) pref
    set C' := stepConfig C q.stepSched
    have hLen1 : σs.length = 1 := by omega
    cases σs with
    | nil => simp at hLen1
    | cons σt' rest =>
      cases rest with
      | cons _ _ => simp at hLen1
      | nil =>
        rcases hVal with ⟨_, hCrT, _⟩
        have hStep : stepConfig C' σt' pi = some v := by
          simpa [runSched] using hRun
        have hCiSome : (C' pi).isSome := (stepConfig_isSome_iff.mp (by rw [hStep]; rfl)).1
        obtain ⟨si, hCi⟩ := Option.isSome_iff_exists.mp hCiSome
        have hLem13 := adversaryA_lemma13 ht hk x hPrefLen hPrefValid q hq.1 hq.2.1 hAns
        rcases hLem13 with hNotMem | ⟨hEq1, hActCard, hm'Gt, hm'Le2⟩
        · change q.targetVal ∉ adoptSet C' at hNotMem
          have hUnseen : seenCountOf si pi (buildRecv C' σt' pi) q.targetVal = 0 := by
            dsimp only [seenCountOf]
            have hSelfNe : si.adopt ≠ q.targetVal := fun h => by
              apply hNotMem
              rw [← h]
              simp only [adoptSet, Finset.mem_biUnion, Finset.mem_univ, true_and]
              exact ⟨pi, by rw [hCi]; exact Finset.mem_singleton_self _⟩
            have hCardZero : recvValCount pi (buildRecv C' σt' pi) q.targetVal = 0 := by
              rw [recvValCount, Finset.card_eq_zero]
              ext j
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
                Finset.notMem_empty, iff_false, getRecv_buildRecv]
              rintro ⟨_, hMap⟩
              split_ifs at hMap
              · cases hCj : C' j with
                | none => simp [hCj] at hMap
                | some wj =>
                  rw [hCj, Option.map_some, Option.some.injEq] at hMap
                  apply hNotMem
                  rw [← hMap]
                  simp only [adoptSet, Finset.mem_biUnion, Finset.mem_univ, true_and]
                  exact ⟨j, by rw [hCj]; exact Finset.mem_singleton_self _⟩
              · simp at hMap
            simp [hSelfNe, hCardZero]
          exact badAlgo_obs6 (t := t) mStar hCi hStep hUnseen hDec
        · have hmLe1 : seenCountOf si pi (buildRecv C' σt' pi) q.targetVal ≤ 1 := by
            have hLe := seenCountOf_le_adopterCount (σ := σt') hCi q.targetVal
            change adopterCount C' q.targetVal = 1 at hEq1
            omega
          have hOthers : ∀ m'' : Fin (k + 1), m'' ≠ q.targetVal →
              1 ≤ seenCountOf si pi (buildRecv C' σt' pi) m'' := fun m'' hm'' => by
            have hm''Gt : q.crashBound < (adoptersOf C' m'').card :=
              lt_of_lt_of_le hm'Gt (pickMinAdopterNe_le C' (by omega : 1 ≤ k) hm'')
            have hExistsSurv : ∃ j ∈ adoptersOf C' m'', j ∉ σt'.crashesIn C' := by
              by_contra hAll
              have hSub : adoptersOf C' m'' ⊆ σt'.crashesIn C' := fun j hj => by
                by_contra hjNot
                exact hAll ⟨j, hj, hjNot⟩
              have hc := le_trans (Finset.card_le_card hSub) hCrT
              omega
            rcases hExistsSurv with ⟨j, hjMem, hjNotCrash⟩
            rcases mem_adoptersOf_iff.mp hjMem with ⟨vj, hCj, hAdj⟩
            have hσj : σt' j = Finset.univ := by
              by_contra hNe
              exact hjNotCrash (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hCj], hNe⟩)
            by_cases hji : j = pi
            · subst hji
              rw [hCi] at hCj; injection hCj with hEq; subst hEq
              simp [seenCountOf, hAdj]
            · have hjIn : j ∈ (Finset.univ.erase pi).filter fun p =>
                  (getRecv (buildRecv C' σt' pi) p).map FullView.adopt = some m'' := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, ?_⟩
                rw [getRecv_buildRecv]
                simp only [hji, ne_eq, not_false_eq_true, hσj, Finset.mem_univ, and_self,
                  ↓reduceIte, hCj, Option.map_some, Option.some.injEq]
                exact hAdj
              have hPos : 1 ≤ recvValCount pi (buildRecv C' σt' pi) m'' :=
                Finset.card_pos.mpr ⟨j, hjIn⟩
              simp only [seenCountOf]
              omega
          have hSubSend : activeSet (stepConfig C' σt') \ {pi} ⊆
              recvSenders pi (buildRecv C' σt' pi) := by
            intro j hj
            rcases Finset.mem_sdiff.mp hj with ⟨hjAct, hjNotPi⟩
            rw [Finset.mem_singleton] at hjNotPi
            rcases stepConfig_isSome_iff.mp (mem_activeSet_iff.mp hjAct) with ⟨hjSome, hσj⟩
            obtain ⟨vj, hCj⟩ := Option.isSome_iff_exists.mp hjSome
            refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hjNotPi, Finset.mem_univ _⟩, ?_⟩
            rw [getRecv_buildRecv]
            simp [hjNotPi, hσj, hCj]
          have hCons := activeSet_card_add_crashesIn C' σt'
          have hCrLe1 : (σt'.crashesIn C').card ≤ 1 := by
            have h1 : q.crashBound <
                adopterCount C' (pickMinAdopterNe C' (by omega : 1 ≤ k) q.targetVal) := hm'Gt
            have h2 : adopterCount C' (pickMinAdopterNe C' (by omega : 1 ≤ k) q.targetVal) ≤ 2 :=
              hm'Le2
            omega
          have hSurvGe : 2 * k ≤ (activeSet (stepConfig C' σt')).card := by
            have hAct' : (activeSet C').card = 2 * k + 1 := hActCard
            omega
          have hPiMemSurv : pi ∈ activeSet (stepConfig C' σt') :=
            mem_activeSet_iff.mpr (by rw [hStep]; rfl)
          have hErCard : (activeSet (stepConfig C' σt') \ {pi}).card + 1 =
              (activeSet (stepConfig C' σt')).card := by
            rw [← Finset.erase_eq, Finset.card_erase_add_one hPiMemSurv]
          have hMsgGe : k + 1 ≤ recvMsgCount pi (buildRecv C' σt' pi) := by
            have hc := Finset.card_le_card hSubSend
            change (activeSet (stepConfig C' σt') \ {pi}).card ≤
              recvMsgCount pi (buildRecv C' σt' pi) at hc
            omega
          exact badAlgo_lemma7 (t := t) mStar hCi hStep hmLe1 hOthers hMsgGe hDec

/-- Full transcript consistency of `adversaryA` with `badAlgo _ t k (pickMinAdopter out.penultCfg)`
for every valid prover `P`. -/
theorem adversaryA_consistent {t k : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (P : ExtProver (k * (t + 1) + 1) t (Fin (k + 1))) (hP : P.Valid k) :
    let out := playGame (by omega : 1 ≤ t) (adversaryA ht hk) P
    ConsistentTranscript (badAlgo (k * (t + 1) + 1) t k (pickMinAdopter out.penultCfg)) out := by
  dsimp only
  set out := playGame (by omega : 1 ≤ t) (adversaryA ht hk) P
  let mStar := pickMinAdopter out.penultCfg
  have hInv := playGame_invariants (by omega : 1 ≤ t) (adversaryA ht hk) P hP
  have hEq := playGame_eq_resp (by omega : 1 ≤ t) (adversaryA ht hk) P
  have hReach := playGame_reach (by omega : 1 ≤ t) (adversaryA ht hk) P hP
  have h17 := adversaryA_lemma17 ht hk mStar
  have h18 := adversaryA_lemma18 ht hk mStar
  refine ⟨fun qa hqa => ?_, fun entry hentry => ?_, fun entry hentry => ?_⟩
  · have hAns := hEq.1 qa hqa
    cases hA : (adversaryA ht hk).resp0 qa.1 with
    | some sp =>
      rw [hA] at hAns
      rw [hAns]
      exact h17.1 qa.1 hA
    | none =>
      rw [hA] at hAns
      rw [hAns]
      exact h18.1 qa.1 hA
  · rcases hEq.2.1 entry hentry with ⟨hr, hrt, hAns⟩
    cases hA : (adversaryA ht hk).respR entry.1 hr hrt entry.2.1 entry.2.2.1 with
    | some sp =>
      rw [hA] at hAns
      rw [hAns]
      exact h17.2.1 entry.1 hr hrt entry.2.1 entry.2.2.1 hA
    | none =>
      rw [hA] at hAns
      rw [hAns]
      by_cases hLt : entry.1 < t - 1
      · exact h18.2.1 entry.1 hr hLt entry.2.1 entry.2.2.1 hA
      · have hrEq : entry.1 = t - 1 := by omega
        rcases hReach.1 entry hentry with ⟨p, hpLen, hpVal, hpC⟩
        have hqVal := (hInv.2.2.2.2.1 entry hentry).2.2
        have hqVal' : PhaseRQuery.Valid (runSched (initSyncCfg out.initCfg) p) k entry.2.2.1 := by
          rw [← hpC]; exact hqVal
        have hA' : (adversaryA ht hk).respR (t - 1) (by omega) (le_refl _)
            (runSched (initSyncCfg out.initCfg) p) entry.2.2.1 = none := by
          rw [← hpC]
          convert hA using 2
          exact hrEq.symm
        have hGoal := h18.2.2 out.initCfg p (by omega) hpVal entry.2.2.1 hqVal' hA'
        rw [hpC, hrEq]
        exact hGoal
  · have hAns := hEq.2.2 entry hentry
    rcases hReach.2 with ⟨_, _, _, _, hT, _⟩
    have hEntryEq : entry.1 = out.penultCfg := hT entry hentry
    have hqVal := hInv.2.2.2.2.2 entry hentry
    rw [hAns, hEntryEq]
    exact h17.2.2 out.penultCfg entry.2.1 (hEntryEq ▸ hqVal)

/-- **Theorem 3 (Sheng & Ellen 2021, Section 5):** For `k ≥ 2` and `t ≥ 2`, there is no
extension-based proof of a `t`-round lower bound for `k`-set agreement among
`n = k * (t + 1) + 1` processes with inputs in `Fin (k + 1)` when at most `k` processes can
crash each round: every valid `ExtProver` loses against `adversaryA`. -/
theorem shengEllen21_theorem3 {t k : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (P : ExtProver (k * (t + 1) + 1) t (Fin (k + 1))) (hP : P.Valid k) :
    ProverLoses (by omega : 1 ≤ t) k (adversaryA ht hk) P := by
  dsimp only [ProverLoses]
  set out := playGame (by omega : 1 ≤ t) (adversaryA ht hk) P
  let mStar := pickMinAdopter out.penultCfg
  let Alg := badAlgo (k * (t + 1) + 1) t k mStar
  refine ⟨Alg, adversaryA_consistent hk ht P hP, ?_, ?_⟩
  · have hInv := playGame_invariants (by omega : 1 ≤ t) (adversaryA ht hk) P hP
    rw [hInv.2.2.1]
    exact badAlgo_validity (k * (t + 1) + 1) t k mStar out.initCfg out.sched
  · have hReach := playGame_reach (by omega : 1 ≤ t) (adversaryA ht hk) P hP
    rcases hReach.2 with ⟨p, hpLen, hpVal, hpPen, _, σt, _, _, hFin⟩
    have h16 := adversaryA_lemma16 ht hk out.initCfg hpLen hpVal σt
    dsimp only at h16
    dsimp only [Alg, mStar]
    rw [hFin, hpPen]
    exact h16

end PNP.ShengEllen21AdversaryTheorem
