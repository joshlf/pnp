import PNP.UniversalMachineNKt
import PNP.ClockedAlternationSelfReduce
import PNP.ClockedAlternationHierarchy
import PNP.ClockedAlternationCookLevin
import PNP.ConstructiveKarpLipton
import PNP.HeytingFPBinaryBridge
import PNP.SecondOrderBoundedArithWitnessing

/-!
# Impagliazzo's Five Worlds, OWF–Heuristic Exclusion, and Leftover Hash Foundations

Formalization of Impagliazzo's (1995) Five Worlds framework of average-case complexity and
cryptographic primitives over clocked `BinaryMachine` polynomial-time computation:
* Distributional decision problems (`DistProblem`, `InDistNP`) with polynomial-time samplable
  distributions (`PTimeSampler`, `uniformSampler`).
* Errorless average-case polynomial time (`InAvgP`), heuristic polynomial time (`InHeurP`), and
  randomized heuristic polynomial time (`InHeurBPP`), with the collapse `satWord ∈ P → DistNP ⊆ AvgP`.
* One-way functions (`ExistsOWF`) and public-key cryptosystems (`ExistsPKC`), proving the
  constructive `ExistsPKC → ExistsOWF` implication (`existsPKC_implies_existsOWF`).
* Constructive finite pairwise-independent `GF(2)` hashing and the finite Cauchy–Schwarz Leftover
  Hash Lemma (`leftover_hash_l1_bound`), supporting the Impagliazzo–Levin (1990) reduction
  `ExistsOWF → DistNP ⊈ HeurBPP` (`existsOWF_implies_distNP_not_in_heurBPP`) and the exhaustive,
  mutually exclusive Five Worlds partition (`five_worlds_partition_universe`).

Literature context:
* Impagliazzo (1995), *A personal view of average-case complexity*, SCT 1995.
* Impagliazzo & Levin (1990), *No better ways to generate hard NP instances than picking
  uniformly at random*, FOCS 1990.
* Impagliazzo & Luby (1989), *One-way functions are essential for complexity based cryptography*,
  FOCS 1989.
* Håstad, Impagliazzo, Levin & Luby (1999), *A pseudorandom generator from any one-way function*,
  SICOMP 1999 (Leftover Hash Lemma).
* Constructive Lean 4 average-case MCSP/Kolmogorov foundations in `cslib-frontier`
  (`Computability/Kolmogorov/AverageCase.lean`, `Computability/MCSP/ZeroErrorAverageCase.lean`).
-/

namespace PNP.ImpagliazzoFiveWorldsCore

open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff wordsOfLen_nodup)
open PNP.HeytingRefutationLattice (pairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord
  fstWord_length_le sndWord_length_le)
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn
  bmPolyTimeFn_id bmPolyTimeFn_const bmPolyTimeFn_comp bmPolyTimeFn_pair
  bmPolyTimeFn_append bmPolyTimeFn_eq bmPolyTimeFn_ite bmPolyTimeFn_fst bmPolyTimeFn_snd
  bmPolyTimeFn_tailW bmPolyTimeFn_consBit bmPolyTimeFn_headBit bmPolyTimeFn_isNil
  bmPolyTimeFn_polyBudget
  core_id core_const core_consBit core_headBit core_tailW core_isNil
  core_fst core_snd core_comp core_consBit_of core_tailW_of core_isNil_of
  core_fst_of core_snd_of core_pair core_append core_eq core_ite core_iteBool
  core_loopBits_bounded)

/-- Binary word alias (`List Bool`). -/
abbrev Word := List Bool

/-! ## Section 1: Worst-Case `InP` / `InNP` and `satWord ∈ P → NP ⊆ P` -/

/-- Clocked `BinaryMachine` polynomial time (`PNP.ClockedAlternationCore.InBM_P`). -/
def InP (L : Word → Bool) : Prop :=
  PNP.ClockedAlternationCore.InBM_P L

/-- Nondeterministic `BinaryMachine` polynomial time (`PNP.UniversalMachineNKt.InBM_NP`). -/
def InNP (L : Word → Bool) : Prop :=
  PNP.UniversalMachineNKt.InBM_NP L

/-- `SATCertificate.InP L ↔ InP L`. -/
theorem satInP_iff_inP (L : Word → Bool) : SATCertificate.InP L ↔ InP L :=
  PNP.ClockedAlternationHierarchy.inP_iff_inBM_P L

/-- Every language in `InP` admits a `BMPolyTimeFn` singleton-bit indicator `[L x]`. -/
theorem inP_implies_bmPolyTimeBool {L : Word → Bool} (h : InP L) :
    BMPolyTimeFn (fun x => [L x]) := by
  have hs : SATCertificate.InP L := (satInP_iff_inP L).mpr h
  rcases hs with ⟨p, c, k, hp⟩
  have h2 : PNP.SecondOrderBoundedArith.InBM_P L := ⟨⟨p, c, k, hp⟩⟩
  exact (PNP.SecondOrderBoundedArith.bmPolyTimeFn_singleton_iff_inBM_P L).mpr h2

/-- Every `BMPolyTimeFn` singleton-bit indicator `[L x]` places `L` in `InP`. -/
theorem bmPolyTimeBool_implies_inP {L : Word → Bool} (h : BMPolyTimeFn (fun x => [L x])) :
    InP L := by
  have h2 : PNP.SecondOrderBoundedArith.InBM_P L :=
    (PNP.SecondOrderBoundedArith.bmPolyTimeFn_singleton_iff_inBM_P L).mp h
  rcases h2 with ⟨w⟩
  exact (satInP_iff_inP L).mp ⟨w.prog, w.coeff, w.deg, w.spec⟩

/-- Complementing an `InP` language stays in `InP`. -/
theorem inP_complement {L : Word → Bool} (h : InP L) : InP (fun x => !L x) :=
  PNP.ClockedAlternationHierarchy.inBM_P_complement h

private theorem sbUpd_eq {k : Nat} (st : PNP.ClockedAlternationCore.SBState k) (r : Fin k) (v : Word) :
    PNP.ClockedAlternationCore.sbUpd st r v r = v := by
  simp [PNP.ClockedAlternationCore.sbUpd]

private theorem sbUpd_ne {k : Nat} (st : PNP.ClockedAlternationCore.SBState k)
    {r r' : Fin k} (hne : r' ≠ r) (v : Word) :
    PNP.ClockedAlternationCore.sbUpd st r v r' = st r' := by
  simp [PNP.ClockedAlternationCore.sbUpd, hne]

private theorem sb_unary_poly_reg {k : Nat} (c d : Nat) {rN rOut s1 s2 s3 : Fin k}
    (h13 : rN ≠ s1) (h14 : rN ≠ s2) (h15 : rN ≠ s3)
    (h23 : rOut ≠ s1) (h25 : rOut ≠ s3)
    (h34 : s1 ≠ s2) (h35 : s1 ≠ s3) (h45 : s2 ≠ s3) :
    ∃ (B : PNP.ClockedAlternationCore.StackBlock k 1) (C D : Nat),
      ∀ (st : PNP.ClockedAlternationCore.SBState k),
        st rOut = [] → st s1 = [] → st s2 = [] → st s3 = [] → 1 ≤ (st rN).length →
        PNP.ClockedAlternationCore.SB B st 0
          (PNP.ClockedAlternationCore.sbUpd st rOut
            (List.replicate (c * (st rN).length ^ d) true))
          (C * ((st rN).length + 2) ^ D) := by
  refine ⟨PNP.ClockedAlternationCore.sbSeq1
    (PNP.ClockedAlternationCore.sbUnaryPowConst k d rN s1 s2 s3)
    (PNP.ClockedAlternationCore.sbSeq1
      (PNP.ClockedAlternationCore.sbUnaryScaleConst k c s1 rOut s3)
      (PNP.ClockedAlternationCore.sbClear k s1)), ?_⟩
  let Cpow := 14 * d + 20
  refine ⟨Cpow + 16 * c + 20, max (d + 1) 1, fun st hro hs1 hs2 hs3 hm => ?_⟩
  have e1 := PNP.ClockedAlternationCore.sb_unaryPowConst (k := k) d
    h13 h14 h15 h34 h35 h45 st hs1 hs2 hs3 hm
  set m := (st rN).length
  set pw := m ^ d
  set st1 := PNP.ClockedAlternationCore.sbUpd st s1 (List.replicate pw true)
  have hs1_len : (st1 s1).length = pw := by dsimp [st1]; rw [sbUpd_eq, List.length_replicate]
  have hs3_1 : st1 s3 = [] := by dsimp [st1]; rw [sbUpd_ne st h35.symm]; exact hs3
  have hrOut_1 : st1 rOut = [] := by dsimp [st1]; rw [sbUpd_ne st h23]; exact hro
  have e2 := PNP.ClockedAlternationCore.sb_unaryScaleConst (k := k) c h23.symm h35 h25 st1 hs3_1
  simp only [hs1_len, hrOut_1, List.append_nil] at e2
  set st2 := PNP.ClockedAlternationCore.sbUpd st1 rOut (List.replicate (c * pw) true)
  have e3 := PNP.ClockedAlternationCore.sb_clear s1 st2
  have hs1_2 : st2 s1 = List.replicate pw true := by
    dsimp [st2, st1]; rw [sbUpd_ne _ h23.symm, sbUpd_eq]
  rw [hs1_2, List.length_replicate] at e3
  have hst3_eq : PNP.ClockedAlternationCore.sbUpd st2 s1 [] =
      PNP.ClockedAlternationCore.sbUpd st rOut (List.replicate (c * pw) true) := by
    funext r
    by_cases hr1 : r = s1
    · subst hr1; rw [sbUpd_eq, sbUpd_ne st h23.symm]; exact hs1.symm
    · by_cases hr2 : r = rOut
      · subst hr2; rw [sbUpd_ne st2 hr1]; dsimp only [st2]; rw [sbUpd_eq, sbUpd_eq]
      · rw [sbUpd_ne st2 hr1]; dsimp only [st2, st1]; rw [sbUpd_ne _ hr2, sbUpd_ne _ hr1, sbUpd_ne _ hr2]
  rw [hst3_eq] at e3
  have e123 := PNP.ClockedAlternationCore.sb_seq1 e1 (PNP.ClockedAlternationCore.sb_seq1 e2 e3)
  refine PNP.ClockedAlternationCore.sb_weaken e123 ?_
  have h1m : 1 ≤ m + 2 := by omega
  have hpw_le_d : pw ≤ (m + 2) ^ d := Nat.pow_le_pow_left (by omega) d
  have hpw_le : pw ≤ (m + 2) ^ max (d + 1) 1 :=
    Nat.le_trans hpw_le_d (Nat.pow_le_pow_right h1m (by omega))
  have h1_le : 1 ≤ (m + 2) ^ max (d + 1) 1 := Nat.one_le_pow _ _ h1m
  have hd1_le : (m + 2) ^ (d + 1) ≤ (m + 2) ^ max (d + 1) 1 :=
    Nat.pow_le_pow_right h1m (le_max_left _ _)
  have h_e1 : (d + 1) * (pw * (7 * m + 14) + 5) ≤ Cpow * (m + 2) ^ max (d + 1) 1 := by
    have hpow_d1 : 1 ≤ (m + 2) ^ (d + 1) := Nat.one_le_pow (d + 1) (m + 2) h1m
    have h7 : pw * (7 * m + 14) + 5 ≤ 14 * (m + 2) ^ (d + 1) := by
      have h7a : pw * (7 * m + 14) ≤ 7 * (m + 2) ^ (d + 1) := by
        rw [Nat.pow_succ]
        calc pw * (7 * m + 14) = pw * (7 * (m + 2)) := by ring
          _ ≤ (m + 2) ^ d * (7 * (m + 2)) := Nat.mul_le_mul_right _ hpw_le_d
          _ = 7 * ((m + 2) ^ d * (m + 2)) := by ring
      have h5 : 5 ≤ 5 * (m + 2) ^ (d + 1) := by omega
      omega
    calc (d + 1) * (pw * (7 * m + 14) + 5)
        ≤ (d + 1) * (14 * (m + 2) ^ (d + 1)) := Nat.mul_le_mul_left _ h7
      _ = (14 * d + 14) * (m + 2) ^ (d + 1) := by ring
      _ ≤ Cpow * (m + 2) ^ max (d + 1) 1 := Nat.mul_le_mul (by dsimp [Cpow]; omega) hd1_le
  have h_e2 : c * (7 * pw + 7) + 1 + (2 * pw + 2) ≤
      (16 * c + 20) * (m + 2) ^ max (d + 1) 1 := by
    calc c * (7 * pw + 7) + 1 + (2 * pw + 2)
        = (7 * c + 2) * pw + (7 * c + 3) := by ring
      _ ≤ (7 * c + 2) * (m + 2) ^ max (d + 1) 1 +
            (7 * c + 3) * (m + 2) ^ max (d + 1) 1 := by
          gcongr; exact Nat.le_mul_of_pos_right _ h1_le
      _ = (14 * c + 5) * (m + 2) ^ max (d + 1) 1 := by ring
      _ ≤ (16 * c + 20) * (m + 2) ^ max (d + 1) 1 := Nat.mul_le_mul_right _ (by omega)
  have hsplit : (Cpow + 16 * c + 20) * (m + 2) ^ max (d + 1) 1 =
      Cpow * (m + 2) ^ max (d + 1) 1 + (16 * c + 20) * (m + 2) ^ max (d + 1) 1 := by ring
  rw [hsplit]
  exact Nat.add_le_add h_e1 h_e2

private def collapseCfull (Cm Dm Ct Dt Cc Q cw ct c_sat k_sat p_sat_len : Nat) : Nat :=
  let Btab := cw + ct + 2
  let Lcoeff := 15000 * Q ^ 2 * (2 * Btab + 2) ^ 4 + 2
  let Ksim := 26 * k_sat + 16 * c_sat + (c_sat + 1) * (2 * p_sat_len + 18) + 60
  let Ccomp := Cc * (2 * Btab + 2) ^ 5
  let Csim := Ksim * Lcoeff ^ (k_sat + 1)
  20 + Cm * 2 ^ Dm + Ct * 2 ^ Dt + Ccomp + Csim

private def collapseDfull (Dm Dt kw kt k_sat : Nat) : Nat :=
  let Kexp := max kw kt + 1
  max (max Dm Dt) (max (5 * Kexp) (4 * Kexp * (k_sat + 1))) + 1

private theorem collapse_step_arith {n m T Cm Dm Ct Dt Cc Q cw kw ct kt c_sat k_sat p_sat_len
    tab_len compBd : Nat}
    (hm : m ≤ cw * (n + 1) ^ kw) (ht : T ≤ ct * (n + 1) ^ kt)
    (hcomp : compBd ≤ Cc * (n + m + T + 2) ^ 5)
    (htab : tab_len ≤ 15000 * Q ^ 2 * (T + n + m + 2) ^ 4) :
    (7 * n + 7) + 1 + Cm * (n + 1 + 2) ^ Dm + Ct * (n + 1 + 2) ^ Dt +
      (2 * (n + 1) + 2) +
      (compBd + (26 * k_sat + 16 * c_sat + (c_sat + 1) * (2 * p_sat_len + 18) + 60) *
        (tab_len + 2) ^ (k_sat + 1)) ≤
      collapseCfull Cm Dm Ct Dt Cc Q cw ct c_sat k_sat p_sat_len *
        (n + 2) ^ collapseDfull Dm Dt kw kt k_sat := by
  set Btab := cw + ct + 2
  set Kexp := max kw kt + 1
  set Lcoeff := 15000 * Q ^ 2 * (2 * Btab + 2) ^ 4 + 2
  set Ksim := 26 * k_sat + 16 * c_sat + (c_sat + 1) * (2 * p_sat_len + 18) + 60
  set Ccomp := Cc * (2 * Btab + 2) ^ 5
  set Csim := Ksim * Lcoeff ^ (k_sat + 1)
  set Cfull := collapseCfull Cm Dm Ct Dt Cc Q cw ct c_sat k_sat p_sat_len
  set Dfull := collapseDfull Dm Dt kw kt k_sat
  have h1n : 1 ≤ n + 2 := by omega
  have hm_bd : m ≤ Btab * (n + 2) ^ Kexp :=
    Nat.le_trans (Nat.le_trans hm (Nat.mul_le_mul_left cw (Nat.pow_le_pow_left (by omega) kw)))
      (Nat.mul_le_mul (by dsimp [Btab]; omega) (Nat.pow_le_pow_right h1n (by dsimp [Kexp]; omega)))
  have ht_bd : T ≤ Btab * (n + 2) ^ Kexp :=
    Nat.le_trans (Nat.le_trans ht (Nat.mul_le_mul_left ct (Nat.pow_le_pow_left (by omega) kt)))
      (Nat.mul_le_mul (by dsimp [Btab]; omega) (Nat.pow_le_pow_right h1n (by dsimp [Kexp]; omega)))
  have hn_bd : n + 2 ≤ (n + 2) ^ Kexp := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1n (by dsimp [Kexp]; omega : 1 ≤ Kexp)
  have hsum_bd : n + m + T + 2 ≤ (2 * Btab + 2) * (n + 2) ^ Kexp := by
    calc n + m + T + 2 = (n + 2) + m + T := by omega
      _ ≤ (n + 2) ^ Kexp + Btab * (n + 2) ^ Kexp + Btab * (n + 2) ^ Kexp := by gcongr
      _ = (2 * Btab + 1) * (n + 2) ^ Kexp := by ring
      _ ≤ (2 * Btab + 2) * (n + 2) ^ Kexp := Nat.mul_le_mul_right _ (by omega)
  have hsum2_bd : T + n + m + 2 ≤ (2 * Btab + 2) * (n + 2) ^ Kexp := by
    calc T + n + m + 2 = n + m + T + 2 := by omega
      _ ≤ (2 * Btab + 2) * (n + 2) ^ Kexp := hsum_bd
  have hM_1 : n + 2 ≤ (n + 2) ^ Dfull := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1n (by dsimp [Dfull, collapseDfull]; omega : 1 ≤ Dfull)
  have hM_Dm : (n + 3) ^ Dm ≤ 2 ^ Dm * (n + 2) ^ Dfull := by
    calc (n + 3) ^ Dm ≤ (2 * (n + 2)) ^ Dm := Nat.pow_le_pow_left (by omega) Dm
      _ = 2 ^ Dm * (n + 2) ^ Dm := Nat.mul_pow _ _ _
      _ ≤ 2 ^ Dm * (n + 2) ^ Dfull :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1n (by dsimp [Dfull, collapseDfull]; omega))
  have hM_Dt : (n + 3) ^ Dt ≤ 2 ^ Dt * (n + 2) ^ Dfull := by
    calc (n + 3) ^ Dt ≤ (2 * (n + 2)) ^ Dt := Nat.pow_le_pow_left (by omega) Dt
      _ = 2 ^ Dt * (n + 2) ^ Dt := Nat.mul_pow _ _ _
      _ ≤ 2 ^ Dt * (n + 2) ^ Dfull :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1n (by dsimp [Dfull, collapseDfull]; omega))
  have h_comp : compBd ≤ Ccomp * (n + 2) ^ Dfull := by
    have h2 : (n + m + T + 2) ^ 5 ≤ ((2 * Btab + 2) * (n + 2) ^ Kexp) ^ 5 :=
      Nat.pow_le_pow_left hsum_bd 5
    have h3 : ((2 * Btab + 2) * (n + 2) ^ Kexp) ^ 5 =
        (2 * Btab + 2) ^ 5 * (n + 2) ^ (5 * Kexp) := by
      rw [Nat.mul_pow, ← Nat.pow_mul]; ring_nf
    have h4 : (n + 2) ^ (5 * Kexp) ≤ (n + 2) ^ Dfull :=
      Nat.pow_le_pow_right h1n (by dsimp [Dfull, collapseDfull, Kexp]; omega)
    calc compBd ≤ Cc * (n + m + T + 2) ^ 5 := hcomp
      _ ≤ Cc * ((2 * Btab + 2) ^ 5 * (n + 2) ^ (5 * Kexp)) := Nat.mul_le_mul_left _ (h2.trans_eq h3)
      _ = Ccomp * (n + 2) ^ (5 * Kexp) := by dsimp [Ccomp]; ring
      _ ≤ Ccomp * (n + 2) ^ Dfull := Nat.mul_le_mul_left _ h4
  have htab_len2 : tab_len + 2 ≤ Lcoeff * (n + 2) ^ (4 * Kexp) := by
    have h4 : (T + n + m + 2) ^ 4 ≤ (2 * Btab + 2) ^ 4 * (n + 2) ^ (4 * Kexp) := by
      have := Nat.pow_le_pow_left hsum2_bd 4
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm Kexp 4] at this
      exact this
    have hpow4 : 1 ≤ (n + 2) ^ (4 * Kexp) := Nat.one_le_pow _ _ h1n
    calc tab_len + 2 ≤ 15000 * Q ^ 2 * (T + n + m + 2) ^ 4 + 2 := Nat.add_le_add_right htab 2
      _ ≤ 15000 * Q ^ 2 * ((2 * Btab + 2) ^ 4 * (n + 2) ^ (4 * Kexp)) + 2 * (n + 2) ^ (4 * Kexp) := by
          gcongr; exact Nat.le_mul_of_pos_right _ hpow4
      _ = Lcoeff * (n + 2) ^ (4 * Kexp) := by dsimp [Lcoeff]; ring
  have h_sim : Ksim * (tab_len + 2) ^ (k_sat + 1) ≤ Csim * (n + 2) ^ Dfull := by
    have hpow := Nat.pow_le_pow_left htab_len2 (k_sat + 1)
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    have h4 : (n + 2) ^ (4 * Kexp * (k_sat + 1)) ≤ (n + 2) ^ Dfull :=
      Nat.pow_le_pow_right h1n (by dsimp [Dfull, collapseDfull, Kexp]; omega)
    calc Ksim * (tab_len + 2) ^ (k_sat + 1)
        ≤ Ksim * (Lcoeff ^ (k_sat + 1) * (n + 2) ^ (4 * Kexp * (k_sat + 1))) :=
          Nat.mul_le_mul_left _ hpow
      _ = Csim * (n + 2) ^ (4 * Kexp * (k_sat + 1)) := by dsimp [Csim]; ring
      _ ≤ Csim * (n + 2) ^ Dfull := Nat.mul_le_mul_left _ h4
  have hsmall : (7 * n + 7) + 1 + (2 * (n + 1) + 2) ≤ 20 * (n + 2) ^ Dfull := by
    calc (7 * n + 7) + 1 + (2 * (n + 1) + 2) = 9 * n + 12 := by omega
      _ ≤ 20 * (n + 2) := by omega
      _ ≤ 20 * (n + 2) ^ Dfull := Nat.mul_le_mul_left 20 hM_1
  have hm_mul : Cm * (n + 1 + 2) ^ Dm ≤ (Cm * 2 ^ Dm) * (n + 2) ^ Dfull := by
    calc Cm * (n + 1 + 2) ^ Dm = Cm * (n + 3) ^ Dm := rfl
      _ ≤ Cm * (2 ^ Dm * (n + 2) ^ Dfull) := Nat.mul_le_mul_left _ hM_Dm
      _ = (Cm * 2 ^ Dm) * (n + 2) ^ Dfull := by ring
  have ht_mul : Ct * (n + 1 + 2) ^ Dt ≤ (Ct * 2 ^ Dt) * (n + 2) ^ Dfull := by
    calc Ct * (n + 1 + 2) ^ Dt = Ct * (n + 3) ^ Dt := rfl
      _ ≤ Ct * (2 ^ Dt * (n + 2) ^ Dfull) := Nat.mul_le_mul_left _ hM_Dt
      _ = (Ct * 2 ^ Dt) * (n + 2) ^ Dfull := by ring
  have hCfull : Cfull * (n + 2) ^ Dfull =
      20 * (n + 2) ^ Dfull + (Cm * 2 ^ Dm) * (n + 2) ^ Dfull +
      (Ct * 2 ^ Dt) * (n + 2) ^ Dfull + Ccomp * (n + 2) ^ Dfull + Csim * (n + 2) ^ Dfull := by
    dsimp [Cfull, collapseCfull]; ring
  rw [hCfull]
  linarith

/-- **Constructive Cook–Levin Collapse (`inP_satWord_implies_all_inNP_inP`):**
If `SATCertificate.satWord` is decidable in clocked `BinaryMachine` polynomial time `InP`,
then every `InNP` language belongs to `InP` via `sbCompileTableau`, `sbClockedSim`, and
`sb_poly`. -/
theorem inP_satWord_implies_all_inNP_inP (hsat : InP SATCertificate.satWord) :
    ∀ L : Word → Bool, InNP L → InP L := by
  rcases hsat with ⟨p_sat, c_sat, k_sat, hp_sat⟩
  intro L hNP
  have hNP_sat : SATCertificate.InNP L :=
    (PNP.UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP L).mp hNP
  rcases hNP_sat with ⟨V, cw, kw, ct, kt, hV⟩
  let r0 : Fin 16 := ⟨0, by decide⟩
  let r1 : Fin 16 := ⟨1, by decide⟩
  let r2 : Fin 16 := ⟨2, by decide⟩
  let r3 : Fin 16 := ⟨3, by decide⟩
  let r4 : Fin 16 := ⟨4, by decide⟩
  let r5 : Fin 16 := ⟨5, by decide⟩
  let r6 : Fin 16 := ⟨6, by decide⟩
  obtain ⟨Bm, Cm, Dm, hBm⟩ := sb_unary_poly_reg (k := 16) cw kw (rN := r3) (rOut := r1)
    (s1 := r4) (s2 := r5) (s3 := r6)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨Bt, Ct, Dt, hBt⟩ := sb_unary_poly_reg (k := 16) ct kt (rN := r3) (rOut := r2)
    (s1 := r4) (s2 := r5) (s3 := r6)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  let Bprep : PNP.ClockedAlternationCore.StackBlock 16 1 :=
    PNP.ClockedAlternationCore.sbSeq1 (PNP.ClockedAlternationCore.sbPushLenOnes 16 r0 r3 r4)
      (PNP.ClockedAlternationCore.sbSeq1 (.push r3 true)
        (PNP.ClockedAlternationCore.sbSeq1 Bm
          (PNP.ClockedAlternationCore.sbSeq1 Bt (PNP.ClockedAlternationCore.sbClear 16 r3))))
  let Bsim : PNP.ClockedAlternationCore.StackBlock 16 2 :=
    PNP.ClockedAlternationHierarchy.sbClockedSim p_sat c_sat k_sat 5 false
  let Bfull : PNP.ClockedAlternationCore.StackBlock 16 2 :=
    PNP.ClockedAlternationCore.sbSeq1 Bprep
      (PNP.ClockedAlternationCore.sbSeq1
        (PNP.ClockedAlternationSelfReduce.sbCompileTableau V) Bsim)
  obtain ⟨Cc, hCc⟩ := PNP.ClockedAlternationSelfReduce.bmTableauCompileBound_poly V
  let Q := PNP.ClockedAlternationCookLevin.bmTabQ V + 4
  let Cfull := collapseCfull Cm Dm Ct Dt Cc Q cw ct c_sat k_sat p_sat.length
  let Dfull := collapseDfull Dm Dt kw kt k_sat
  refine PNP.ClockedAlternationCore.sb_poly (k := 16) (by decide) Bfull L Cfull Dfull fun x => ?_
  set n := x.length
  set m := cw * (n + 1) ^ kw
  set T := ct * (n + 1) ^ kt
  let st0 : PNP.ClockedAlternationCore.SBState 16 := fun i => if i.val = 0 then x else []
  have e_len := PNP.ClockedAlternationCore.sb_pushLenOnes (k := 16)
    (by decide : r0 ≠ r3) (by decide : r0 ≠ r4) (by decide : r3 ≠ r4) st0 rfl
  have hst0_len : (st0 r0).length = n := rfl
  have hst0_r3 : st0 r3 = [] := rfl
  rw [hst0_len, hst0_r3, List.append_nil] at e_len
  set st1 := PNP.ClockedAlternationCore.sbUpd st0 r3 (List.replicate n true)
  have e_p1 := PNP.ClockedAlternationCore.sb_push r3 true st1
  set st2 := PNP.ClockedAlternationCore.sbUpd st1 r3 (List.replicate (n + 1) true)
  have hst1_rev : PNP.ClockedAlternationCore.sbUpd st1 r3 (true :: st1 r3) = st2 := by
    funext r; by_cases hr : r = r3
    · subst hr; rw [sbUpd_eq]; dsimp only [st2, st1]; rw [sbUpd_eq, sbUpd_eq, List.replicate_succ]
    · rw [sbUpd_ne st1 hr]; dsimp only [st2]; rw [sbUpd_ne st1 hr]
  rw [hst1_rev] at e_p1
  have hr3_len : (st2 r3).length = n + 1 := by dsimp [st2]; rw [sbUpd_eq, List.length_replicate]
  have hr1_2 : st2 r1 = [] := by
    dsimp [st2, st1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; rfl
  have hr4_2 : st2 r4 = [] := by
    dsimp [st2, st1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; rfl
  have hr5_2 : st2 r5 = [] := by
    dsimp [st2, st1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; rfl
  have hr6_2 : st2 r6 = [] := by
    dsimp [st2, st1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; rfl
  have e_m := hBm st2 hr1_2 hr4_2 hr5_2 hr6_2 (by rw [hr3_len]; omega)
  rw [hr3_len] at e_m
  set st3 := PNP.ClockedAlternationCore.sbUpd st2 r1 (List.replicate m true)
  have hr3_3 : (st3 r3).length = n + 1 := by
    dsimp [st3]; rw [sbUpd_ne _ (by decide)]; exact hr3_len
  have hr2_3 : st3 r2 = [] := by
    dsimp [st3, st2, st1]
    rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; rfl
  have hr4_3 : st3 r4 = [] := by dsimp [st3]; rw [sbUpd_ne _ (by decide)]; exact hr4_2
  have hr5_3 : st3 r5 = [] := by dsimp [st3]; rw [sbUpd_ne _ (by decide)]; exact hr5_2
  have hr6_3 : st3 r6 = [] := by dsimp [st3]; rw [sbUpd_ne _ (by decide)]; exact hr6_2
  have e_t := hBt st3 hr2_3 hr4_3 hr5_3 hr6_3 (by rw [hr3_3]; omega)
  rw [hr3_3] at e_t
  set st4 := PNP.ClockedAlternationCore.sbUpd st3 r2 (List.replicate T true)
  have e_clr := PNP.ClockedAlternationCore.sb_clear r3 st4
  have hr3_4 : (st4 r3).length = n + 1 := by
    dsimp [st4]; rw [sbUpd_ne _ (by decide)]; exact hr3_3
  rw [hr3_4] at e_clr
  set st5 := PNP.ClockedAlternationCore.sbUpd st4 r3 []
  have hst5_0 : st5 r0 = x := by
    dsimp [st5, st4, st3, st2, st1]
    rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
      sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]; rfl
  have hst5_1 : st5 r1 = List.replicate m true := by
    dsimp [st5, st4, st3]
    rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_eq]
  have hst5_2 : st5 r2 = List.replicate T true := by
    dsimp [st5, st4]; rw [sbUpd_ne _ (by decide), sbUpd_eq]
  have hst5_rest : ∀ r : Fin 16, r ≠ r0 → r ≠ r1 → r ≠ r2 → st5 r = [] := fun r h0 h1 h2 => by
    by_cases h3 : r = r3
    · subst h3; dsimp [st5]; rw [sbUpd_eq]
    · dsimp [st5, st4, st3, st2, st1, st0]
      rw [sbUpd_ne _ h3, sbUpd_ne _ h2, sbUpd_ne _ h1, sbUpd_ne _ h3, sbUpd_ne _ h3]
      have hr0 : r.val ≠ 0 := fun hval => h0 (Fin.ext hval)
      simp [hr0]
  have e_comp := PNP.ClockedAlternationSelfReduce.sb_compileTableau V x m T st5
    hst5_0 hst5_1 hst5_2 hst5_rest
  set tab := PNP.ClockedAlternationCookLevin.bmTableauWord V x m T
  set st6 := PNP.ClockedAlternationCore.sbUpd (fun _ => ([] : Word)) r0 tab
  have e_sim := PNP.ClockedAlternationHierarchy.sb_clockedSim (p := p_sat) (ct := c_sat)
    (kt := k_sat) (k := 5) false tab st6
    (by dsimp [st6]; exact sbUpd_eq _ r0 tab)
    (fun i hi1 _ => by
      have hne : i ≠ r0 := fun h => by rw [h] at hi1; exact absurd hi1 (by decide)
      dsimp [st6]; exact sbUpd_ne _ hne tab)
  obtain ⟨st7, e_sim', _⟩ := e_sim
  have hans : Bool.xor (PNP.ClockedAlternationCore.bmEvaluate p_sat tab
      (c_sat * (tab.length + 2) ^ k_sat) == some true) false = L x := by
    rw [Bool.xor_false]
    have hsat_ev : PNP.ClockedAlternationCore.bmEvaluate p_sat tab
        (c_sat * (tab.length + 2) ^ k_sat) = some (SATCertificate.satWord tab) := hp_sat tab
    rw [hsat_ev]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, Option.some.injEq]
    dsimp only [tab]
    rw [PNP.ClockedAlternationCookLevin.bmTableauWord_eq,
      SATCertificate.satWord_encodeFormula_iff,
      PNP.ClockedAlternationCookLevin.satisfiable_bmTableauFormula_iff, hV x]
  rw [hans] at e_sim'
  have e_prep := PNP.ClockedAlternationCore.sb_seq1 e_len
    (PNP.ClockedAlternationCore.sb_seq1 e_p1
      (PNP.ClockedAlternationCore.sb_seq1 e_m
        (PNP.ClockedAlternationCore.sb_seq1 e_t e_clr)))
  have e_all := PNP.ClockedAlternationCore.sb_seq1 e_prep
    (PNP.ClockedAlternationCore.sb_seq1 e_comp e_sim')
  refine ⟨st7, PNP.ClockedAlternationCore.sb_weaken e_all ?_⟩
  have htab_le : tab.length ≤ 15000 * Q ^ 2 * (T + n + m + 2) ^ 4 := by
    have ht1 := PNP.ClockedAlternationCookLevin.bmTableauWord_length_le V x m T
    have hQ : PNP.ClockedAlternationCookLevin.bmTabQ V + 4 ≤ Q := by dsimp [Q]; omega
    exact ht1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 15000 (Nat.pow_le_pow_left hQ 2)))
  have hbd := collapse_step_arith (Cm := Cm) (Dm := Dm) (Ct := Ct) (Dt := Dt)
    (c_sat := c_sat) (k_sat := k_sat) (p_sat_len := p_sat.length)
    (m := m) (T := T) (kw := kw) (kt := kt)
    le_rfl le_rfl (hCc n m T) htab_le
  dsimp only [Cfull, Dfull, n] at *
  clear * - hbd
  omega

/-! ## Section 2: Distributional Problems, Samplers, `InAvgP`, `InHeurP`, `InHeurBPP` -/

/-- A polynomial-time samplable distribution over binary words: given parameter `n` and
uniform seed `r` of exact length `seedLen n ≤ seedC * (n + 1) ^ seedK`, produces
`samp (pairWord (List.replicate n true) r)`. -/
structure PTimeSampler where
  -- Seed length as a function of security parameter `n`.
  seedLen : Nat → Nat
  -- Polynomial upper bound coefficient on `seedLen`.
  seedC : Nat
  -- Polynomial upper bound degree on `seedLen`.
  seedK : Nat
  -- Witness that `seedLen n ≤ seedC * (n + 1) ^ seedK`.
  seedBound : ∀ n : Nat, seedLen n ≤ seedC * (n + 1) ^ seedK
  -- Underlying `BinaryMachine` polynomial-time sampler transducer.
  samp : Word → Word
  -- Proof that `samp` is computable in `BinaryMachine` polynomial time.
  sampPoly : BMPolyTimeFn samp

/-- Draw a sample from sampler `D` at parameter `n` and seed `r`. -/
def PTimeSampler.sample (D : PTimeSampler) (n : Nat) (r : Word) : Word :=
  D.samp (pairWord (List.replicate n true) r)

/-- Uniform sampler at parameter `n`: identity map on `r ∈ wordsOfLen n`. -/
def uniformSampler : PTimeSampler where
  seedLen := id
  seedC := 1
  seedK := 1
  seedBound := fun n => by simp
  samp := sndWord
  sampPoly := bmPolyTimeFn_snd

/-- `uniformSampler.sample n r = r`. -/
@[simp] theorem uniformSampler_sample (n : Nat) (r : Word) :
    uniformSampler.sample n r = r :=
  sndWord_pairWord (List.replicate n true) r

/-- A distributional decision problem `(L, D)` pairs a language `L` with a `PTimeSampler` `D`. -/
structure DistProblem where
  -- Underlying decision language.
  lang : Word → Bool
  -- Polynomial-time samplable instance distribution.
  dist : PTimeSampler

/-- `InDistNP P` holds when `P.lang` belongs to nondeterministic polynomial time `InNP`. -/
def InDistNP (P : DistProblem) : Prop :=
  InNP P.lang

/-- Errorless tri-state decoding from a `BinaryMachine` word output:
`[true, b]` decodes to `some b`, while any other word represents abstention `none` (`⊥`). -/
def decodeOptBool : Word → Option Bool
  | [true, b] => some b
  | _ => none

/-- Impagliazzo's (1995) errorless average-case polynomial-time scheme (`InAvgP`):
a `BMPolyTimeFn` solver taking `(1^m, x)` (`m ≥ 1`) never outputs an incorrect Boolean answer
and abstains (`none`) on at most `1 / m` fraction of draws `r ∈ wordsOfLen (P.dist.seedLen n)`. -/
def InAvgP (P : DistProblem) : Prop :=
  ∃ solve : Word → Word, BMPolyTimeFn solve ∧
    (∀ (m : Nat) (x : Word) (b : Bool), 1 ≤ m →
      decodeOptBool (solve (pairWord (List.replicate m true) x)) = some b → b = P.lang x) ∧
    (∀ (n m : Nat), 1 ≤ m →
      m * ((wordsOfLen (P.dist.seedLen n)).filter fun r =>
        (decodeOptBool (solve (pairWord (List.replicate m true) (P.dist.sample n r)))).isNone).length ≤
          2 ^ P.dist.seedLen n)

/-- Impagliazzo's (1995) deterministic heuristic polynomial-time scheme (`InHeurP`):
a `BMPolyTimeFn` decider `alg` taking `(1^m, x)` (`m ≥ 1`) errs on at most `1 / m` fraction of
draws `r ∈ wordsOfLen (P.dist.seedLen n)`. -/
def InHeurP (P : DistProblem) : Prop :=
  ∃ alg : Word → Word, BMPolyTimeFn alg ∧
    ∀ (n m : Nat), 1 ≤ m →
      m * ((wordsOfLen (P.dist.seedLen n)).filter fun r =>
        decide (alg (pairWord (List.replicate m true) (P.dist.sample n r)) ≠
          [P.lang (P.dist.sample n r)])).length ≤
        2 ^ P.dist.seedLen n

/-- Count pairs `(x, y)` in `xs × ys` satisfying `p x y = true`. -/
def countPairs {α β : Type} (xs : List α) (ys : List β) (p : α → β → Bool) : Nat :=
  (xs.map fun x => (ys.filter (p x)).length).sum

/-- Count triples `(x, y, z)` in `xs × ys × zs` satisfying `p x y z = true`. -/
def countTriples {α β γ : Type} (xs : List α) (ys : List β) (zs : List γ)
    (p : α → β → γ → Bool) : Nat :=
  (xs.map fun x => countPairs ys zs (p x)).sum

/-- Impagliazzo's (1995) randomized heuristic polynomial-time scheme (`InHeurBPP`):
a `BMPolyTimeFn` decider `alg` using polynomial random bits `ρ` of length
`rhoC * (n + m + 1) ^ rhoK` errs on at most `1 / m` fraction of `(r, ρ)` pairs. -/
def InHeurBPP (P : DistProblem) : Prop :=
  ∃ (rhoC rhoK : Nat) (alg : Word → Word), BMPolyTimeFn alg ∧
    ∀ (n m : Nat), 1 ≤ m →
      let rhoLen := rhoC * (n + m + 1) ^ rhoK
      m * countPairs (wordsOfLen (P.dist.seedLen n)) (wordsOfLen rhoLen) (fun r ρ =>
        decide (alg (pairWord (pairWord (List.replicate m true) (P.dist.sample n r)) ρ) ≠
          [P.lang (P.dist.sample n r)])) ≤
        2 ^ P.dist.seedLen n * 2 ^ rhoLen

/-- Every `InP` language gives an errorless average-case polynomial-time solver under ANY
`PTimeSampler` distribution. -/
theorem inP_implies_inAvgP {P : DistProblem} (hP : InP P.lang) : InAvgP P := by
  have hbool : BMPolyTimeFn (fun x => [P.lang x]) := inP_implies_bmPolyTimeBool hP
  refine ⟨fun u => true :: (if P.lang (sndWord u) then [true] else [false]), ?_, ?_, ?_⟩
  · have hstep : BMPolyTimeFn (fun u => true :: [P.lang (sndWord u)]) :=
      bmPolyTimeFn_comp (bmPolyTimeFn_consBit true) (bmPolyTimeFn_comp hbool bmPolyTimeFn_snd)
    refine hstep.of_eq fun u => ?_
    cases P.lang (sndWord u) <;> rfl
  · intro m x b _ hb
    simp only [sndWord_pairWord] at hb
    cases hLx : P.lang x <;> simp [hLx, decodeOptBool] at hb
    · exact hb
    · exact hb
  · intro n m _
    have h0 : ((wordsOfLen (P.dist.seedLen n)).filter fun r =>
        (decodeOptBool (true :: (if P.lang (sndWord (pairWord (List.replicate m true)
          (P.dist.sample n r))) then [true] else [false]))).isNone).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro r _
      simp only [sndWord_pairWord]
      cases P.lang (P.dist.sample n r) <;> simp [decodeOptBool]
    rw [h0, Nat.mul_zero]
    exact Nat.zero_le _

/-- If `satWord ∈ InP`, then every distributional problem in `DistNP` lies in `AvgP`. -/
theorem inP_satWord_implies_distNP_in_avgP (hsat : InP SATCertificate.satWord) :
    ∀ P : DistProblem, InDistNP P → InAvgP P :=
  fun P hNP => inP_implies_inAvgP (inP_satWord_implies_all_inNP_inP hsat P.lang hNP)

/-- Monotonicity of filtered list length under pointwise implication. -/
theorem filter_length_le_of_imp {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x ∈ xs, p x = true → q x = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have ih' := ih fun y hy => h y (List.mem_cons_of_mem x hy)
      have hx := h x (List.mem_cons_self ..)
      cases hp : p x <;> cases hq : q x
      · simp [hp, hq, ih']
      · simp [hp, hq]; omega
      · exact absurd (hx hp) (by simp [hq])
      · simp [hp, hq, ih']

/-- Every errorless average-case polynomial-time problem belongs to `InHeurP` (`AvgP ⊆ HeurP`). -/
theorem avgP_subset_heurP {P : DistProblem} (hAvg : InAvgP P) : InHeurP P := by
  rcases hAvg with ⟨solve, hsolve, herr, hrate⟩
  refine ⟨fun u => [decide (solve u = [true, true])], ?_, fun n m hm => ?_⟩
  · refine (bmPolyTimeFn_eq hsolve (bmPolyTimeFn_const [true, true])).of_eq fun u => ?_
    congr 1; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq]
  · refine Nat.le_trans (Nat.mul_le_mul_left m ?_) (hrate n m hm)
    refine filter_length_le_of_imp _ _ _ fun r _ hneq => ?_
    simp only [decide_eq_true_eq] at hneq ⊢
    cases hsol : decodeOptBool (solve (pairWord (List.replicate m true) (P.dist.sample n r))) with
    | none => rfl
    | some b =>
        exfalso
        have hLb := herr m (P.dist.sample n r) b hm hsol
        subst hLb
        cases hsw : solve (pairWord (List.replicate m true) (P.dist.sample n r)) with
        | nil => simp [decodeOptBool, hsw] at hsol
        | cons x0 t0 =>
            cases x0
            · simp [decodeOptBool, hsw] at hsol
            · cases t0 with
              | nil => simp [decodeOptBool, hsw] at hsol
              | cons x1 t1 =>
                  cases t1 with
                  | nil =>
                      simp [decodeOptBool, hsw] at hsol
                      subst hsol
                      cases hLx : P.lang (P.dist.sample n r) <;> simp_all
                  | cons _ _ => simp [decodeOptBool, hsw] at hsol

/-- Every deterministic heuristic scheme lies in `InHeurBPP` (`HeurP ⊆ HeurBPP`). -/
theorem heurP_subset_heurBPP {P : DistProblem} (hHeur : InHeurP P) : InHeurBPP P := by
  rcases hHeur with ⟨alg, halg, hrate⟩
  refine ⟨0, 0, fun u => alg (fstWord u), bmPolyTimeFn_comp halg bmPolyTimeFn_fst, fun n m hm => ?_⟩
  simp only [Nat.pow_zero, Nat.mul_one, wordsOfLen]
  have hsum : countPairs (wordsOfLen (P.dist.seedLen n)) [[]] (fun r ρ =>
      decide (alg (fstWord (pairWord (pairWord (List.replicate m true) (P.dist.sample n r)) ρ)) ≠
        [P.lang (P.dist.sample n r)])) =
      ((wordsOfLen (P.dist.seedLen n)).filter fun r =>
        decide (alg (pairWord (List.replicate m true) (P.dist.sample n r)) ≠
          [P.lang (P.dist.sample n r)])).length := by
    dsimp only [countPairs]
    simp only [fstWord_pairWord]
    clear * -
    induction wordsOfLen (P.dist.seedLen n) with
    | nil => simp
    | cons r rs ih =>
        rw [List.map_cons, List.sum_cons, List.filter_cons, ih]
        by_cases hdec : alg (pairWord (List.replicate m true) (P.dist.sample n r)) =
          [P.lang (P.dist.sample n r)]
        · simp [hdec]
        · simp [hdec]; omega
  rw [hsum]
  exact hrate n m hm

/-- Errorless average-case polynomial time implies `InHeurBPP` (`AvgP ⊆ HeurBPP`). -/
theorem avgP_subset_heurBPP {P : DistProblem} (hAvg : InAvgP P) : InHeurBPP P :=
  heurP_subset_heurBPP (avgP_subset_heurP hAvg)

/-! ## Section 3: Core Unary & Slicing Transducers, OWFs, and `ExistsPKC → ExistsOWF` -/

/-- `countPairs xs ys p` when predicate only depends on `x` and `ys` is non-empty. -/
theorem countPairs_const_right {α β : Type} (xs : List α) (ys : List β) (p : α → Bool) :
    countPairs xs ys (fun x _ => p x) = (xs.filter p).length * ys.length := by
  dsimp only [countPairs]
  induction xs with
  | nil => simp
  | cons x xs ih =>
      cases hpx : p x <;> simp [hpx, ih, Nat.succ_mul, Nat.add_comm]

/-- Upper bound `countPairs xs ys p ≤ xs.length * ys.length`. -/
theorem countPairs_le {α β : Type} (xs : List α) (ys : List β) (p : α → β → Bool) :
    countPairs xs ys p ≤ xs.length * ys.length := by
  dsimp only [countPairs]
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have hf := List.length_filter_le (p x) ys
      omega

/-- Monotonicity of `countPairs` under pointwise implication. -/
theorem countPairs_le_of_imp {α β : Type} (xs : List α) (ys : List β) (p q : α → β → Bool)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, p x y = true → q x y = true) :
    countPairs xs ys p ≤ countPairs xs ys q := by
  dsimp only [countPairs]
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := filter_length_le_of_imp ys (p x) (q x) (h x (List.mem_cons_self ..))
      have h2 := ih fun a ha b hb => h a (List.mem_cons_of_mem x ha) b hb
      omega

private theorem map_filter_cons_sum {α β : Type} (x : α) (xs : List α) (ys : List β)
    (p : α → β → Bool) :
    (ys.map fun y => ((x :: xs).filter (fun z => p z y)).length).sum =
      (ys.filter (p x)).length + (ys.map fun y => (xs.filter (fun z => p z y)).length).sum := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
      rw [List.map_cons, List.sum_cons, List.filter_cons, List.map_cons, List.sum_cons,
        List.filter_cons, ih]
      cases p x y <;> simp <;> omega

/-- Fubini swap for `countPairs`. -/
theorem countPairs_comm {α β : Type} (xs : List α) (ys : List β) (p : α → β → Bool) :
    countPairs xs ys p = countPairs ys xs (fun y x => p x y) := by
  dsimp only [countPairs]
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, map_filter_cons_sum]

/-- Splitting `wordsOfLen (a + b)` via `x ++ y` preserves sums of Boolean predicates. -/
theorem count_wordsOfLen_add (a b : Nat) (p : Word → Bool) :
    ((wordsOfLen (a + b)).filter p).length =
      countPairs (wordsOfLen a) (wordsOfLen b) (fun x y => p (x ++ y)) := by
  induction a generalizing b p with
  | zero =>
      simp only [Nat.zero_add, wordsOfLen, countPairs, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.nil_append, Nat.add_zero]
  | succ a ih =>
      rw [show a + 1 + b = (a + b) + 1 by omega, wordsOfLen, List.filter_append,
        List.length_append, List.filter_map, List.filter_map, List.length_map, List.length_map]
      simp only [Function.comp_def, ih b (fun w => p (false :: w)), ih b (fun w => p (true :: w)),
        wordsOfLen]
      dsimp only [countPairs]
      simp [Function.comp_def, List.cons_append]

/-- Splitting `countPairs (wordsOfLen a) (wordsOfLen b)` on map sums. -/
theorem wordsOfLen_split_eq (a b : Nat) (f : Word → Nat) :
    ((wordsOfLen (a + b)).map f).sum =
      ((wordsOfLen a).map fun x => ((wordsOfLen b).map fun y => f (x ++ y)).sum).sum := by
  induction a generalizing f with
  | zero => simp [wordsOfLen]
  | succ a ih =>
      rw [show a + 1 + b = (a + b) + 1 by omega, wordsOfLen, List.map_append, List.sum_append,
        List.map_map, List.map_map]
      simp only [Function.comp_def, ih (fun w => f (false :: w)), ih (fun w => f (true :: w)),
        wordsOfLen, List.map_append, List.sum_append, List.map_map, List.cons_append]

/-- Uniform probabilistic polynomial-time algorithm receiving `(1^n, input, coins)`
encoded as `pairWord (pairWord (List.replicate n true) input) coins` where `coins` has
length `coinC * (n + 1) ^ coinK`. -/
structure PPTAlg where
  -- Coin-length polynomial coefficient.
  coinC : Nat
  -- Coin-length polynomial degree.
  coinK : Nat
  -- Underlying `BinaryMachine` polynomial-time word transducer.
  run : Word → Word
  -- Witness that `run` is computable in `BinaryMachine` polynomial time.
  runPoly : BMPolyTimeFn run

/-- Coin length `coinC * (n + 1) ^ coinK` of `A` on parameter `n`. -/
def PPTAlg.coinLen (A : PPTAlg) (n : Nat) : Nat :=
  A.coinC * (n + 1) ^ A.coinK

/-- Evaluate `PPTAlg` `A` on `(1^n, input, coins)`. -/
def PPTAlg.eval (A : PPTAlg) (n : Nat) (x ρ : Word) : Word :=
  A.run (pairWord (pairWord (List.replicate n true) x) ρ)

/-- A strong one-way function `f : Word → Word`: `BMPolyTimeFn f` holds and every uniform
`PPTAlg` succeeds in inverting `f(x)` on `x ← U_n` with negligible probability
`< 1 / (n + 1)^c` for all sufficiently large `n`. -/
def IsOWF (f : Word → Word) : Prop :=
  BMPolyTimeFn f ∧
    ∀ (A : PPTAlg) (c : Nat), ∃ n₀ : Nat, ∀ n ≥ n₀,
      (n + 1) ^ c * countPairs (wordsOfLen n) (wordsOfLen (A.coinLen n))
        (fun x ρ => decide (f (A.eval n (f x) ρ) = f x)) <
          2 ^ n * 2 ^ A.coinLen n

/-- Existence of a one-way function (`ExistsOWF`). -/
def ExistsOWF : Prop :=
  ∃ f : Word → Word, IsOWF f

/-- Drop `kW.length` bits from `w` via `foldl`. -/
def dropUnary (kW w : Word) : Word :=
  kW.foldl (fun rem _ => rem.tail) w

/-- `dropUnary kW w = w.drop kW.length`. -/
theorem dropUnary_eq (kW w : Word) : dropUnary kW w = w.drop kW.length := by
  dsimp only [dropUnary]
  induction kW generalizing w with
  | nil => simp
  | cons _ ks ih =>
      simp only [List.foldl_cons, List.length_cons, ih w.tail]
      cases w <;> simp

/-- Unary length comparison `a.length ≤ b.length` computable via `dropUnary`. -/
def unaryLe (a b : Word) : Bool :=
  !(dropUnary a (true :: b)).isEmpty

/-- `unaryLe a b = true ↔ a.length ≤ b.length`. -/
theorem unaryLe_eq (a b : Word) : unaryLe a b = decide (a.length ≤ b.length) := by
  dsimp only [unaryLe]
  rw [dropUnary_eq]
  apply Bool.eq_iff_iff.mpr
  cases h : (true :: b).drop a.length with
  | nil =>
      have hle : (true :: b).length ≤ a.length := List.drop_eq_nil_iff.mp h
      simp only [List.length_cons] at hle
      simp [show ¬ (a.length ≤ b.length) by omega]
  | cons _ _ =>
      have hne : (true :: b).drop a.length ≠ [] := by simp [h]
      have hlt : a.length < (true :: b).length := by
        rw [← Nat.not_le, ← List.drop_eq_nil_iff]; exact hne
      simp only [List.length_cons] at hlt
      simp [show a.length ≤ b.length by omega]

/-- Reverse a binary word via `foldl`. -/
def revWord (w : Word) : Word :=
  w.foldl (fun acc b => b :: acc) []

/-- `revWord w = w.reverse`. -/
theorem revWord_eq (w : Word) : revWord w = w.reverse := by
  have hgen : ∀ acc : Word, w.foldl (fun a b => b :: a) acc = w.reverse ++ acc := by
    induction w with
    | nil => intro acc; simp
    | cons b bs ih => intro acc; simp [ih, List.reverse_cons, List.append_assoc]
  dsimp only [revWord]
  simpa only [List.append_nil] using hgen []

private def takeUnaryAcc (stepRem : Word) : Word :=
  let rem := fstWord stepRem
  let rev := sndWord stepRem
  if rem.isEmpty then stepRem
  else pairWord rem.tail (rem.headD false :: rev)

/-- Take `min kW.length w.length` bits from `w` via `foldl`. -/
def takeUnary (kW w : Word) : Word :=
  revWord (sndWord (kW.foldl (fun acc _ => takeUnaryAcc acc) (pairWord w [])))

/-- `takeUnary kW w = w.take kW.length`. -/
theorem takeUnary_eq (kW w : Word) : takeUnary kW w = w.take kW.length := by
  dsimp only [takeUnary]
  rw [revWord_eq]
  have hgen : ∀ k p q : Word,
      sndWord (k.foldl (fun acc _ => takeUnaryAcc acc) (pairWord p q)) =
        (p.take k.length).reverse ++ q := by
    intro k
    induction k with
    | nil => intro p q; simp
    | cons _ ks ih =>
        intro p q
        cases p with
        | nil =>
            rw [List.foldl_cons, takeUnaryAcc, fstWord_pairWord, sndWord_pairWord]
            simp only [List.isEmpty_nil, ↓reduceIte]
            rw [ih [] q]
            simp
        | cons b bs =>
            rw [List.foldl_cons, takeUnaryAcc, fstWord_pairWord, sndWord_pairWord]
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
              List.headD_cons]
            rw [ih bs (b :: q)]
            simp [List.reverse_cons, List.append_assoc]
  rw [hgen kW w [], List.append_nil, List.reverse_reverse]

private theorem core_takeUnaryAcc :
    CorePolyTimeFn (fun p => takeUnaryAcc (fstWord (sndWord p))) := by
  have hhdBool : CorePolyTimeFn (fun r => [r.headD false]) :=
    (core_iteBool core_isNil (core_const [false]) core_headBit).of_eq fun r => by
      cases r <;> rfl
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hrev := core_snd_of hacc
  have hcond : CorePolyTimeFn (fun p => [(fstWord (fstWord (sndWord p))).headD false]) :=
    core_comp hhdBool hrem
  have hbit : CorePolyTimeFn (fun p =>
      (fstWord (fstWord (sndWord p))).headD false :: sndWord (fstWord (sndWord p))) :=
    (core_iteBool hcond
      (core_consBit_of hrev true) (core_consBit_of hrev false)).of_eq fun p => by
        cases (fstWord (fstWord (sndWord p))).headD false <;> rfl
  exact (core_iteBool (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem) hbit)).of_eq
    fun _ => rfl

private theorem core_takeUnaryAcc_loop {kFn wFn : Word → Word}
    (hk : CorePolyTimeFn kFn) (hw : CorePolyTimeFn wFn) :
    CorePolyTimeFn (fun u =>
      sndWord ((kFn u).foldl (fun acc _ => takeUnaryAcc acc) (pairWord (wFn u) []))) := by
  rcases hw with ⟨ww⟩
  have hw' : CorePolyTimeFn wFn := ⟨ww⟩
  let cB := 2 * ww.coeff + 2
  let kB := max ww.deg 1
  refine core_snd_of (core_loopBits_bounded hk (core_pair hw' (core_const [])) core_takeUnaryAcc
    (fun u acc => isPairWord acc = true ∧
      (fstWord acc).length + (sndWord acc).length ≤ (wFn u).length)
    cB kB
    (fun u => ⟨isPairWord_pairWord _ _, by simp⟩)
    (fun u _ acc ⟨hp, hlen⟩ => ?_))
  have hp_eq : pairWord (fstWord acc) (sndWord acc) = acc := by
    simpa only [isPairWord, beq_iff_eq] using hp
  have hacc_len : acc.length = 2 * (fstWord acc).length + (sndWord acc).length + 1 := by
    conv_lhs => rw [← hp_eq]
    exact pairWord_length _ _
  have hu1 : 1 ≤ u.length + 1 := Nat.succ_pos _
  have hpow : (u.length + 1) ^ ww.deg ≤ (u.length + 1) ^ kB :=
    Nat.pow_le_pow_right hu1 (le_max_left _ _)
  have hwl := ww.toPolyWitness.len_le u
  have h1_le : 1 ≤ (u.length + 1) ^ kB := Nat.one_le_pow _ _ hu1
  have hbd : acc.length ≤ cB * (u.length + 1) ^ kB := by
    have hwl' : (wFn u).length ≤ ww.coeff * (u.length + 1) ^ kB :=
      hwl.trans (Nat.mul_le_mul_left _ hpow)
    have hsum : 2 * (fstWord acc).length + (sndWord acc).length + 1 ≤
        2 * (ww.coeff * (u.length + 1) ^ kB) + 1 := by omega
    calc acc.length = 2 * (fstWord acc).length + (sndWord acc).length + 1 := hacc_len
      _ ≤ 2 * (ww.coeff * (u.length + 1) ^ kB) + 1 := hsum
      _ ≤ 2 * (ww.coeff * (u.length + 1) ^ kB) + 2 * (u.length + 1) ^ kB := by omega
      _ = cB * (u.length + 1) ^ kB := by dsimp [cB]; ring
  refine ⟨hbd, ?_⟩
  dsimp only [takeUnaryAcc]
  cases hrem : fstWord acc with
  | nil => exact ⟨hp, hlen⟩
  | cons b bs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
        List.headD_cons, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        List.length_cons, true_and]
      rw [hrem, List.length_cons] at hlen
      omega

private theorem fold_takeUnaryAcc_rev (w : Word) :
    sndWord (w.foldl (fun acc _ => takeUnaryAcc acc) (pairWord w [])) = w.reverse := by
  have hs := congrArg List.reverse (takeUnary_eq w w)
  dsimp only [takeUnary] at hs
  rw [revWord_eq, List.reverse_reverse, List.take_length] at hs
  exact hs

/-- `CorePolyTimeFn` closure for `revWord`. -/
theorem core_revWord {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => revWord (f u)) :=
  (core_takeUnaryAcc_loop hf hf).of_eq fun u => by
    rw [fold_takeUnaryAcc_rev, revWord_eq]

/-- `CorePolyTimeFn` closure for `takeUnary`. -/
theorem core_takeUnary {kFn wFn : Word → Word}
    (hk : CorePolyTimeFn kFn) (hw : CorePolyTimeFn wFn) :
    CorePolyTimeFn (fun u => takeUnary (kFn u) (wFn u)) :=
  (core_revWord (core_takeUnaryAcc_loop hk hw)).of_eq fun _ => rfl

/-- `CorePolyTimeFn` closure for `dropUnary`. -/
theorem core_dropUnary {kFn wFn : Word → Word}
    (hk : CorePolyTimeFn kFn) (hw : CorePolyTimeFn wFn) :
    CorePolyTimeFn (fun u => dropUnary (kFn u) (wFn u)) := by
  rcases hw with ⟨ww⟩
  have hw' : CorePolyTimeFn wFn := ⟨ww⟩
  let cB := ww.coeff + 1
  let kB := max ww.deg 1
  refine core_loopBits_bounded hk hw' (core_tailW_of (core_fst_of core_snd))
    (fun u acc => acc.length ≤ (wFn u).length) cB kB
    (fun _ => le_rfl)
    (fun u _ acc hlen => ?_)
  have hu1 : 1 ≤ u.length + 1 := Nat.succ_pos _
  have hpow : (u.length + 1) ^ ww.deg ≤ (u.length + 1) ^ kB :=
    Nat.pow_le_pow_right hu1 (le_max_left _ _)
  have hwl := ww.toPolyWitness.len_le u
  have hwl' : (wFn u).length ≤ cB * (u.length + 1) ^ kB := by
    calc (wFn u).length ≤ ww.coeff * (u.length + 1) ^ ww.deg := hwl
      _ ≤ ww.coeff * (u.length + 1) ^ kB := Nat.mul_le_mul_left _ hpow
      _ ≤ cB * (u.length + 1) ^ kB := Nat.mul_le_mul_right _ (by dsimp [cB]; omega)
  refine ⟨hlen.trans hwl', ?_⟩
  cases acc
  · simp
  · simp at hlen ⊢; omega

/-- `CorePolyTimeFn` closure for `unaryLe`. -/
theorem core_unaryLe {aFn bFn : Word → Word}
    (ha : CorePolyTimeFn aFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun u => [unaryLe (aFn u) (bFn u)]) :=
  (core_iteBool (core_isNil_of (core_dropUnary ha (core_consBit_of hb true)))
    (core_const [false]) (core_const [true])).of_eq fun u => by
      dsimp only [unaryLe]
      cases (dropUnary (aFn u) (true :: bFn u)).isEmpty <;> rfl

/-- `CorePolyTimeFn` closure for `List.replicate (c * (f u).length ^ k) true` via unary poly
budgets on `true :: f u` / `f u`. -/
theorem core_unaryPolyPlusOne {f : Word → Word} (c k : Nat) (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => List.replicate (c * ((f u).length + 1) ^ k) true) :=
  core_comp ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr (bmPolyTimeFn_polyBudget c k)) hf

private theorem headBit_core_bool {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => [(f u).headD false]) := by
  have h1 : CorePolyTimeFn (fun r => [r.headD false]) :=
    (core_iteBool core_isNil (core_const [false]) core_headBit).of_eq fun r => by
      cases r <;> rfl
  exact (core_comp h1 hf).of_eq fun _ => rfl

/-- Uniform public-key bit-encryption cryptosystem (`PKCScheme`): clocked `BinaryMachine`
polynomial-time key generation, encryption, and decryption satisfying exact decryption
correctness and computational indistinguishability of encryptions of `false` vs `true`. -/
structure PKCScheme where
  -- Key-generation randomness polynomial coefficient.
  keyCoinC : Nat
  -- Key-generation randomness polynomial degree.
  keyCoinK : Nat
  -- Key generation mapping `(1^n, r)` to `(pk, sk)` (`pairWord pk sk`).
  keygen : Word → Word
  -- Proof that `keygen` is computable in `BinaryMachine` polynomial time.
  keygenPoly : BMPolyTimeFn keygen
  -- Encryption randomness polynomial coefficient.
  encCoinC : Nat
  -- Encryption randomness polynomial degree.
  encCoinK : Nat
  -- Encryption mapping `(1^n, pk, b, s)` (`pairWord (1^n) (pairWord pk (b :: s))`) to ciphertext.
  enc : Word → Word
  -- Proof that `enc` is computable in `BinaryMachine` polynomial time.
  encPoly : BMPolyTimeFn enc
  -- Decryption mapping `(sk, ct)` (`pairWord sk ct`) to `[b]`.
  dec : Word → Word
  -- Proof that `dec` is computable in `BinaryMachine` polynomial time.
  decPoly : BMPolyTimeFn dec
  -- Exact decryption correctness for every key/randomness choice and encrypted bit.
  correct : ∀ (n : Nat) (r : Word) (b : Bool) (s : Word),
    r.length = keyCoinC * (n + 1) ^ keyCoinK →
    s.length = encCoinC * (n + 1) ^ encCoinK →
    let kp := keygen (pairWord (List.replicate n true) r)
    let pk := fstWord kp
    let sk := sndWord kp
    let ct := enc (pairWord (List.replicate n true) (pairWord pk (b :: s)))
    dec (pairWord sk ct) = [b]
  -- Computational indistinguishability against all uniform PPT distinguishers.
  indist : ∀ (D : PPTAlg) (c : Nat), ∃ n₀ : Nat, ∀ n ≥ n₀,
    let kLen := keyCoinC * (n + 1) ^ keyCoinK
    let eLen := encCoinC * (n + 1) ^ encCoinK
    let cnt (b : Bool) : Nat :=
      countTriples (wordsOfLen kLen) (wordsOfLen eLen) (wordsOfLen (D.coinLen n))
        (fun r s ρ =>
          let pk := fstWord (keygen (pairWord (List.replicate n true) r))
          let ct := enc (pairWord (List.replicate n true) (pairWord pk (b :: s)))
          decide (D.eval n (pairWord pk ct) ρ = [true]))
    (n + 1) ^ c * Int.natAbs ((cnt true : Int) - (cnt false : Int)) <
      2 ^ kLen * 2 ^ eLen * 2 ^ D.coinLen n

/-- Existence of a public-key cryptosystem (`ExistsPKC`). -/
def ExistsPKC : Prop :=
  Nonempty PKCScheme

/-- Key-generation coin length of `PKCScheme` `S` on security parameter `n`. -/
def PKCScheme.keyCoinLen (S : PKCScheme) (n : Nat) : Nat :=
  S.keyCoinC * (n + 1) ^ S.keyCoinK

/-- Encryption coin length of `PKCScheme` `S` on security parameter `n`. -/
def PKCScheme.encCoinLen (S : PKCScheme) (n : Nat) : Nat :=
  S.encCoinC * (n + 1) ^ S.encCoinK

/-- Canonical domain block length for `f_PKC` at security parameter `n`. -/
def pkcInLen (S : PKCScheme) (n : Nat) : Nat :=
  n + 1 + S.keyCoinLen n + S.encCoinLen n

private theorem pkcInLen_strictMono (S : PKCScheme) {a b : Nat} (h : a < b) :
    pkcInLen S a < pkcInLen S b := by
  dsimp only [pkcInLen, PKCScheme.keyCoinLen, PKCScheme.encCoinLen]
  have h1 : (a + 1) ^ S.keyCoinK ≤ (b + 1) ^ S.keyCoinK :=
    Nat.pow_le_pow_left (by omega) S.keyCoinK
  have h2 : (a + 1) ^ S.encCoinK ≤ (b + 1) ^ S.encCoinK :=
    Nat.pow_le_pow_left (by omega) S.encCoinK
  have hm1 : S.keyCoinC * (a + 1) ^ S.keyCoinK ≤ S.keyCoinC * (b + 1) ^ S.keyCoinK :=
    Nat.mul_le_mul_left _ h1
  have hm2 : S.encCoinC * (a + 1) ^ S.encCoinK ≤ S.encCoinC * (b + 1) ^ S.encCoinK :=
    Nat.mul_le_mul_left _ h2
  omega

private theorem pkcInLen_mono (S : PKCScheme) {a b : Nat} (h : a ≤ b) :
    pkcInLen S a ≤ pkcInLen S b := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact Nat.le_of_lt (pkcInLen_strictMono S hlt)

/-- Largest security parameter `n < N` with `pkcInLen S n ≤ N` (or `0` when none). -/
def pkcMaxN (S : PKCScheme) (N : Nat) : Nat :=
  (List.range N).foldl (fun best n => if pkcInLen S n ≤ N then n else best) 0

private theorem pkcMaxN_le_self (S : PKCScheme) (N : Nat) : pkcMaxN S N ≤ N := by
  dsimp only [pkcMaxN]
  have hgen : ∀ (xs : List Nat) (init : Nat), init ≤ N → (∀ x ∈ xs, x < N) →
      xs.foldl (fun best n => if pkcInLen S n ≤ N then n else best) init ≤ N := by
    intro xs
    induction xs with
    | nil => intro init h _; exact h
    | cons x xs ih =>
        intro init h hmem
        rw [List.foldl_cons]
        apply ih
        · by_cases hle : pkcInLen S x ≤ N
          · simp [hle]; exact Nat.le_of_lt (hmem x (List.mem_cons_self ..))
          · simp [hle]; exact h
        · intro y hy; exact hmem y (List.mem_cons_of_mem x hy)
  exact hgen (List.range N) 0 (Nat.zero_le N) fun x hx => List.mem_range.mp hx

private theorem pkcMaxN_between (S : PKCScheme) {n N : Nat}
    (hlo : pkcInLen S n ≤ N) (hhi : N < pkcInLen S (n + 1)) :
    pkcMaxN S N = n := by
  have hn_lt : n < N := by
    have : n + 1 ≤ pkcInLen S n := by dsimp [pkcInLen]; omega
    omega
  have h1 : ∀ k ≤ n + 1,
      (List.range k).foldl (fun best m => if pkcInLen S m ≤ N then m else best) 0 = k - 1 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (Nat.le_of_lt hk)]
        have hle : pkcInLen S k ≤ N := Nat.le_trans (pkcInLen_mono S (by omega)) hlo
        simp [hle]
  have h2 : ∀ k, n + 1 ≤ k →
      (List.range k).foldl (fun best m => if pkcInLen S m ≤ N then m else best) 0 = n := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
        by_cases hkn : k = n
        · subst hkn; simpa using h1 (k + 1) le_rfl
        · rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
          have hgt : N < pkcInLen S k := Nat.lt_of_lt_of_le hhi (pkcInLen_mono S (by omega))
          have hnot : ¬ (pkcInLen S k ≤ N) := by omega
          simp [hnot]
  exact h2 N (by omega)

private theorem pkcInLen_pkcMaxN_le (S : PKCScheme) {N : Nat} (hpos : 1 ≤ pkcMaxN S N) :
    pkcInLen S (pkcMaxN S N) ≤ N := by
  dsimp only [pkcMaxN] at hpos ⊢
  have hgen : ∀ (xs : List Nat) (init : Nat), (1 ≤ init → pkcInLen S init ≤ N) →
      1 ≤ xs.foldl (fun best n => if pkcInLen S n ≤ N then n else best) init →
      pkcInLen S (xs.foldl (fun best n => if pkcInLen S n ≤ N then n else best) init) ≤ N := by
    intro xs
    induction xs with
    | nil => intro init hinit h1; exact hinit h1
    | cons x xs ih =>
        intro init hinit h1
        rw [List.foldl_cons] at h1 ⊢
        apply ih
        · intro h1'
          by_cases hle : pkcInLen S x ≤ N
          · simp only [hle, ↓reduceIte] at h1' ⊢
          · simp only [hle, ↓reduceIte] at h1' ⊢; exact hinit h1'
        · exact h1
  exact hgen (List.range N) 0 (fun h => absurd h (by omega)) hpos

private theorem pkcMaxN_ge_of_le (S : PKCScheme) {m N : Nat} (hm : m < N) (hle : pkcInLen S m ≤ N) :
    m ≤ pkcMaxN S N := by
  dsimp only [pkcMaxN]
  have hgen : ∀ (k : Nat), m < k → k ≤ N →
      m ≤ (List.range k).foldl (fun best j => if pkcInLen S j ≤ N then j else best) 0 := by
    intro k hmk _
    induction k with
    | zero => omega
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        by_cases hkm : m = k
        · subst hkm; simp [hle]
        · have ih' := ih (by omega) (by omega)
          split_ifs with hle'
          · exact Nat.le_of_lt (by omega)
          · exact ih'
  exact hgen N hm le_rfl

private theorem pkcInLen_pkcMaxN_succ_gt (S : PKCScheme) {N : Nat}
    (h1 : pkcInLen S 0 ≤ N) : N < pkcInLen S (pkcMaxN S N + 1) := by
  by_contra hle
  push Not at hle
  set n := pkcMaxN S N
  have hlt : n + 1 < N := by
    have : n + 1 + 1 ≤ pkcInLen S (n + 1) := by dsimp [pkcInLen]; omega
    omega
  have hge := pkcMaxN_ge_of_le S hlt hle
  have _ := h1
  omega

/-- Generic polynomial-time bounded index loop over `k = 0, 1, ..., (budgetFn u).length - 1`:
compiles `(List.range (budgetFn u).length).foldl (fun st k => stepFn u (List.replicate k true) st) (initFn u)`
into `CorePolyTimeFn` given a polynomial-bounded invariant `Inv u k st` along the loop trajectory. -/
theorem core_boundedIndexFold
    {budgetFn initFn : Word → Word} {stepFn : Word → Word → Word → Word}
    (hbud : CorePolyTimeFn budgetFn) (hinit : CorePolyTimeFn initFn)
    (hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))))
    (Inv : Word → Nat → Word → Prop) (cS kS : Nat)
    (hInv0 : ∀ u, Inv u 0 (initFn u))
    (hInvStep : ∀ u k st, k < (budgetFn u).length → Inv u k st →
      Inv u (k + 1) (stepFn u (List.replicate k true) st))
    (hBd : ∀ u k st, Inv u k st → st.length ≤ cS * (u.length + 1) ^ kS) :
    CorePolyTimeFn (fun u =>
      (List.range (budgetFn u).length).foldl
        (fun st k => stepFn u (List.replicate k true) st) (initFn u)) := by
  let stepAcc (u acc : Word) : Word :=
    let idxW := fstWord acc
    let st := sndWord acc
    if unaryLe (true :: idxW) (budgetFn u) then
      pairWord (true :: idxW) (stepFn u idxW st)
    else acc
  have hstepAcc : CorePolyTimeFn (fun p => stepAcc (sndWord (sndWord p)) (fstWord (sndWord p))) := by
    have hu := core_snd_of core_snd
    have hacc := core_fst_of core_snd
    have hidx := core_fst_of hacc
    have hst := core_snd_of hacc
    have h1 := core_consBit_of hidx true
    have hbudu : CorePolyTimeFn (fun p => budgetFn (sndWord (sndWord p))) := core_comp hbud hu
    have hst' : CorePolyTimeFn (fun p => stepFn (sndWord (sndWord p)) (fstWord (fstWord (sndWord p)))
        (sndWord (fstWord (sndWord p)))) :=
      (core_comp hstep (core_pair hu (core_pair hidx hst))).of_eq fun p => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    exact (core_iteBool (core_unaryLe h1 hbudu) (core_pair h1 hst') hacc).of_eq fun _ => rfl
  rcases hbud with ⟨wbud⟩
  have hbud' : CorePolyTimeFn budgetFn := ⟨wbud⟩
  let cB := 2 * wbud.coeff + cS + 2
  let kB := max (max wbud.deg kS) 1
  have hfold : CorePolyTimeFn (fun u =>
      (budgetFn u).foldl (fun acc _ => stepAcc u acc) (pairWord [] (initFn u))) := by
    refine core_loopBits_bounded hbud' (core_pair (core_const []) hinit) hstepAcc
      (fun u acc => isPairWord acc = true ∧ ∃ k ≤ (budgetFn u).length,
        fstWord acc = List.replicate k true ∧ Inv u k (sndWord acc))
      cB kB
      (fun u => ⟨isPairWord_pairWord _ _, 0, Nat.zero_le _, rfl,
        by simpa only [sndWord_pairWord] using hInv0 u⟩)
      (fun u _ acc ⟨hp, k, hk, hidx, hinv⟩ => ?_)
    have hp_eq : pairWord (fstWord acc) (sndWord acc) = acc := by
      simpa only [isPairWord, beq_iff_eq] using hp
    have hacc_len : acc.length = 2 * (fstWord acc).length + (sndWord acc).length + 1 := by
      conv_lhs => rw [← hp_eq]
      exact pairWord_length _ _
    have hu1 : 1 ≤ u.length + 1 := Nat.succ_pos _
    have hpowB : (u.length + 1) ^ wbud.deg ≤ (u.length + 1) ^ kB :=
      Nat.pow_le_pow_right hu1 (le_trans (le_max_left _ _) (le_max_left _ _))
    have hpowS : (u.length + 1) ^ kS ≤ (u.length + 1) ^ kB :=
      Nat.pow_le_pow_right hu1 (le_trans (le_max_right _ _) (le_max_left _ _))
    have h1_le : 1 ≤ (u.length + 1) ^ kB := Nat.one_le_pow _ _ hu1
    have hwl := wbud.toPolyWitness.len_le u
    have hst_bd := (hBd u k (sndWord acc) hinv).trans (Nat.mul_le_mul_left cS hpowS)
    have hidx_bd : (fstWord acc).length ≤ wbud.coeff * (u.length + 1) ^ kB := by
      rw [hidx, List.length_replicate]
      exact hk.trans (hwl.trans (Nat.mul_le_mul_left _ hpowB))
    have hbd : acc.length ≤ cB * (u.length + 1) ^ kB := by
      calc acc.length = 2 * (fstWord acc).length + (sndWord acc).length + 1 := hacc_len
        _ ≤ 2 * (wbud.coeff * (u.length + 1) ^ kB) + cS * (u.length + 1) ^ kB +
              (u.length + 1) ^ kB := by omega
        _ ≤ cB * (u.length + 1) ^ kB := by
            have : (2 * wbud.coeff + cS + 1) * (u.length + 1) ^ kB ≤ cB * (u.length + 1) ^ kB :=
              Nat.mul_le_mul_right _ (by dsimp [cB]; omega)
            linarith
    refine ⟨hbd, ?_⟩
    dsimp only [stepAcc]
    rw [unaryLe_eq, hidx, List.length_cons, List.length_replicate]
    by_cases hlt : k + 1 ≤ (budgetFn u).length
    · simp only [hlt, decide_true, ↓reduceIte, isPairWord_pairWord, fstWord_pairWord,
        sndWord_pairWord, true_and]
      exact ⟨k + 1, hlt, List.replicate_succ.symm, hInvStep u k (sndWord acc) hlt hinv⟩
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hp, k, hk, hidx, hinv⟩
  refine (core_snd_of hfold).of_eq fun u => ?_
  have hgen : ∀ (xs : List Bool) (k : Nat) (st : Word),
      k + xs.length = (budgetFn u).length →
      sndWord (xs.foldl (fun acc _ => stepAcc u acc) (pairWord (List.replicate k true) st)) =
        ((List.range xs.length).map (· + k)).foldl
          (fun acc j => stepFn u (List.replicate j true) acc) st := by
    intro xs
    induction xs with
    | nil => intro k st _; simp
    | cons _ xs ih =>
        intro k st hsum
        rw [List.foldl_cons, List.length_cons, List.range_succ_eq_map,
          List.map_cons, Nat.zero_add, List.map_map, List.foldl_cons]
        dsimp only [stepAcc, Function.comp_def]
        rw [fstWord_pairWord, sndWord_pairWord, unaryLe_eq, List.length_cons, List.length_replicate]
        have hle : k + 1 ≤ (budgetFn u).length := by simp only [List.length_cons] at hsum; omega
        simp only [hle, decide_true, ↓reduceIte]
        have hmap : (List.range xs.length).map (fun x => x + 1 + k) =
            (List.range xs.length).map (· + (k + 1)) :=
          List.map_congr_left fun a _ => by omega
        rw [List.replicate_succ.symm, ih (k + 1) _ (by simp only [List.length_cons] at hsum; omega),
          hmap]
  simpa using hgen (budgetFn u) 0 (initFn u) (Nat.zero_add _)

/-- Concrete one-way function candidate `f_PKC` built from a public-key cryptosystem `S`:
extracts security parameter `n = pkcMaxN S |x|`, slices `(r, b, s)` from `x`, and returns
`(1^n, pk, Enc_pk(b; s))`. -/
def pkcOWFMap (S : PKCScheme) (x : Word) : Word :=
  let n := pkcMaxN S x.length
  let nW := List.replicate n true
  let kW := List.replicate (S.keyCoinLen n) true
  let eW := List.replicate (S.encCoinLen n) true
  let r := takeUnary kW x
  let rem := dropUnary kW x
  let b := rem.headD false
  let s := takeUnary eW rem.tail
  let kp := S.keygen (pairWord nW r)
  let pk := fstWord kp
  let ct := S.enc (pairWord nW (pairWord pk (b :: s)))
  pairWord nW (pairWord pk ct)

private theorem core_pkcMaxN (S : PKCScheme) :
    CorePolyTimeFn (fun x => List.replicate (pkcMaxN S x.length) true) := by
  let stepMaxN (u idx best : Word) : Word :=
    if unaryLe (List.replicate (pkcInLen S idx.length) true) u then idx else best
  have hstep : CorePolyTimeFn (fun p =>
      stepMaxN (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hu := core_fst
    have hidx := core_fst_of core_snd
    have hbest := core_snd_of core_snd
    have h1 := core_unaryPolyPlusOne 1 1 hidx
    have hk := core_unaryPolyPlusOne S.keyCoinC S.keyCoinK hidx
    have he := core_unaryPolyPlusOne S.encCoinC S.encCoinK hidx
    have hlen : CorePolyTimeFn (fun p =>
        List.replicate (pkcInLen S (fstWord (sndWord p)).length) true) :=
      (core_append h1 (core_append hk he)).of_eq fun p => by
        dsimp only [pkcInLen, PKCScheme.keyCoinLen, PKCScheme.encCoinLen]
        rw [← List.replicate_add, ← List.replicate_add]
        congr 1; simp; omega
    exact (core_iteBool (core_unaryLe hlen hu) hidx hbest).of_eq fun _ => rfl
  refine (@core_boundedIndexFold (fun x => x) (fun _ => []) stepMaxN
    core_id (core_const []) hstep
    (fun u _ st => st.length ≤ u.length ∧ ∃ b, st = List.replicate b true)
    1 1 (fun _ => ⟨Nat.zero_le _, 0, rfl⟩)
    (fun u k st hk ⟨hlen, b, hst⟩ => ?_)
    (fun _ _ st ⟨hlen, _⟩ => by simp only [Nat.one_mul, Nat.pow_one]; omega)).of_eq fun u => ?_
  · dsimp only [stepMaxN]
    rw [unaryLe_eq, List.length_replicate, List.length_replicate]
    by_cases hle : pkcInLen S k ≤ u.length
    · simp only [hle, decide_true, ↓reduceIte]
      exact ⟨by simpa only [List.length_replicate] using Nat.le_of_lt hk, k, rfl⟩
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hlen, b, hst⟩
  · have hgen : ∀ (xs : List Nat) (best : Nat),
        xs.foldl (fun st k => stepMaxN u (List.replicate k true) st) (List.replicate best true) =
        List.replicate (xs.foldl (fun b n => if pkcInLen S n ≤ u.length then n else b) best) true := by
      intro xs
      induction xs with
      | nil => intro best; simp
      | cons x xs ih =>
          intro best
          rw [List.foldl_cons, List.foldl_cons]
          dsimp only [stepMaxN]
          rw [unaryLe_eq, List.length_replicate, List.length_replicate]
          by_cases hle : pkcInLen S x ≤ u.length
          · simp only [hle, decide_true, ↓reduceIte]; exact ih x
          · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]; exact ih best
    dsimp only [pkcMaxN]
    simpa only [List.replicate_zero] using hgen (List.range u.length) 0

private theorem bm_pkcOWFMap (S : PKCScheme) : BMPolyTimeFn (pkcOWFMap S) := by
  have hnW : CorePolyTimeFn (fun x => List.replicate (pkcMaxN S x.length) true) := core_pkcMaxN S
  have hkW : CorePolyTimeFn (fun x => List.replicate (S.keyCoinLen (pkcMaxN S x.length)) true) :=
    (core_unaryPolyPlusOne S.keyCoinC S.keyCoinK hnW).of_eq fun x => by
      simp [PKCScheme.keyCoinLen]
  have heW : CorePolyTimeFn (fun x => List.replicate (S.encCoinLen (pkcMaxN S x.length)) true) :=
    (core_unaryPolyPlusOne S.encCoinC S.encCoinK hnW).of_eq fun x => by
      simp [PKCScheme.encCoinLen]
  have hr : CorePolyTimeFn (fun x => takeUnary (List.replicate (S.keyCoinLen (pkcMaxN S x.length)) true) x) :=
    core_takeUnary hkW core_id
  have hrem : CorePolyTimeFn (fun x => dropUnary (List.replicate (S.keyCoinLen (pkcMaxN S x.length)) true) x) :=
    core_dropUnary hkW core_id
  have hb : CorePolyTimeFn (fun x =>
      [(dropUnary (List.replicate (S.keyCoinLen (pkcMaxN S x.length)) true) x).headD false]) :=
    headBit_core_bool hrem
  have hs : CorePolyTimeFn (fun x => takeUnary (List.replicate (S.encCoinLen (pkcMaxN S x.length)) true)
      (dropUnary (List.replicate (S.keyCoinLen (pkcMaxN S x.length)) true) x).tail) :=
    core_takeUnary heW (core_tailW_of hrem)
  have hkg := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr S.keygenPoly
  have henc := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr S.encPoly
  have hkp := core_comp hkg (core_pair hnW hr)
  have hpk := core_fst_of hkp
  have hbs : CorePolyTimeFn (fun x =>
      (dropUnary (List.replicate (S.keyCoinLen (pkcMaxN S x.length)) true) x).headD false ::
        takeUnary (List.replicate (S.encCoinLen (pkcMaxN S x.length)) true)
          (dropUnary (List.replicate (S.keyCoinLen (pkcMaxN S x.length)) true) x).tail) :=
    (core_iteBool hb (core_consBit_of hs true) (core_consBit_of hs false)).of_eq fun x => by
      cases (dropUnary (List.replicate (S.keyCoinLen (pkcMaxN S x.length)) true) x).headD false <;> rfl
  have hct := core_comp henc (core_pair hnW (core_pair hpk hbs))
  exact (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_pair hnW (core_pair hpk hct))

private theorem pkcOWFMap_on_block (S : PKCScheme) {n N : Nat}
    (hlo : pkcInLen S n ≤ N) (hhi : N < pkcInLen S (n + 1))
    {r s tail : Word} {b : Bool}
    (hr : r.length = S.keyCoinLen n) (hs : s.length = S.encCoinLen n)
    (htail : tail.length = N - (S.keyCoinLen n + 1 + S.encCoinLen n)) :
    let x := r ++ [b] ++ s ++ tail
    x.length = N ∧
    pkcOWFMap S x =
      let pk := fstWord (S.keygen (pairWord (List.replicate n true) r))
      let ct := S.enc (pairWord (List.replicate n true) (pairWord pk (b :: s)))
      pairWord (List.replicate n true) (pairWord pk ct) := by
  have hsub : S.keyCoinLen n + 1 + S.encCoinLen n ≤ N := by
    dsimp only [pkcInLen] at hlo; omega
  have hxlen : (r ++ [b] ++ s ++ tail).length = N := by
    simp only [List.length_append, List.length_singleton, hr, hs, htail]
    omega
  refine ⟨hxlen, ?_⟩
  dsimp only [pkcOWFMap]
  rw [hxlen, pkcMaxN_between S hlo hhi, takeUnary_eq, dropUnary_eq, takeUnary_eq,
    List.length_replicate, List.length_replicate]
  have h1 : (r ++ [b] ++ s ++ tail).take (S.keyCoinLen n) = r := by
    simp only [List.append_assoc]; exact List.take_left' hr
  have h2 : (r ++ [b] ++ s ++ tail).drop (S.keyCoinLen n) = [b] ++ s ++ tail := by
    simp only [List.append_assoc]; exact List.drop_left' hr
  have h3 : (([b] ++ s ++ tail).tail).take (S.encCoinLen n) = s := by
    rw [List.singleton_append, List.cons_append, List.tail_cons]
    exact List.take_left' hs
  rw [h1, h2, h3]
  rfl

private theorem pkcOWFMap_preimage_bit (S : PKCScheme) {n : Nat} (hn : 1 ≤ n)
    {r s : Word} {b : Bool} (hr : r.length = S.keyCoinLen n) (hs : s.length = S.encCoinLen n)
    {x' : Word}
    (hpre : pkcOWFMap S x' =
      let pk := fstWord (S.keygen (pairWord (List.replicate n true) r))
      let ct := S.enc (pairWord (List.replicate n true) (pairWord pk (b :: s)))
      pairWord (List.replicate n true) (pairWord pk ct)) :
    (dropUnary (List.replicate (S.keyCoinLen n) true) x').headD false = b := by
  dsimp only [pkcOWFMap] at hpre
  have hfst := congrArg fstWord hpre
  simp only [fstWord_pairWord] at hfst
  have hn' : pkcMaxN S x'.length = n := by
    simpa only [List.length_replicate] using congrArg List.length hfst
  have hlen_x' : pkcInLen S n ≤ x'.length := by
    rw [← hn']; exact pkcInLen_pkcMaxN_le S (by rw [hn']; exact hn)
  have hsnd := congrArg sndWord hpre
  simp only [sndWord_pairWord, hn'] at hsnd
  have hpk := congrArg fstWord hsnd
  have hct := congrArg sndWord hsnd
  simp only [fstWord_pairWord, sndWord_pairWord] at hpk hct
  set rem' := dropUnary (List.replicate (S.keyCoinLen n) true) x'
  set b' := rem'.headD false
  set s' := takeUnary (List.replicate (S.encCoinLen n) true) rem'.tail
  have hrem_len : rem'.length = x'.length - S.keyCoinLen n := by
    simp [rem', dropUnary_eq]
  have hs'_len : s'.length = S.encCoinLen n := by
    dsimp only [s']
    rw [takeUnary_eq, List.length_replicate, List.length_take]
    have htail : rem'.tail.length = rem'.length - 1 := by simp
    dsimp [pkcInLen] at hlen_x'
    omega
  set kp := S.keygen (pairWord (List.replicate n true) r)
  set pk := fstWord kp
  set sk := sndWord kp
  have hcorr1 := S.correct n r b s hr hs
  have hcorr2 := S.correct n r b' s' hr hs'_len
  have hct_eq : S.enc (pairWord (List.replicate n true) (pairWord pk (b' :: s'))) =
      S.enc (pairWord (List.replicate n true) (pairWord pk (b :: s))) := by
    calc S.enc (pairWord (List.replicate n true) (pairWord pk (b' :: s')))
        = S.enc (pairWord (List.replicate n true)
            (pairWord (fstWord (S.keygen (pairWord (List.replicate n true)
              (takeUnary (List.replicate (S.keyCoinLen n) true) x')))) (b' :: s'))) := by
            rw [hpk]
      _ = S.enc (pairWord (List.replicate n true) (pairWord pk (b :: s))) := hct
  have hdec : [b'] = [b] := by
    rw [← hcorr2, hct_eq, hcorr1]
  exact (List.cons.inj hdec).1

/-- Sum of pointwise sums equals sum of sums. -/
theorem fw_sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with | nil => simp | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- Sum of a constant over a list equals `xs.length * c`. -/
theorem fw_sum_map_const {α : Type} (xs : List α) (c : Nat) :
    (xs.map fun _ => c).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]; omega

/-- Factor a scalar `c` out of a mapped sum. -/
theorem fw_mul_sum {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    c * (xs.map f).sum = (xs.map fun x => c * f x).sum := by
  induction xs with | nil => simp | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

/-- Monotonicity of mapped sums under pointwise inequality. -/
theorem fw_sum_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

/-- Absorb coefficient and `+ 1` into a higher power of `(n + 1)` for `1 ≤ n`. -/
theorem pow_coeff_bound (C d n : Nat) (hn : 1 ≤ n) :
    C * (n + 1) ^ d + 1 ≤ (n + 1) ^ (d + C + 1) := by
  have h1d : 1 ≤ (n + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hcl : C + 1 ≤ 2 ^ (C + 1) := Nat.le_of_lt Nat.lt_two_pow_self
  have hpowC : 2 ^ (C + 1) ≤ (n + 1) ^ (C + 1) := Nat.pow_le_pow_left (by omega) _
  calc C * (n + 1) ^ d + 1 ≤ (C + 1) * (n + 1) ^ d := by nlinarith
    _ ≤ (n + 1) ^ (C + 1) * (n + 1) ^ d := Nat.mul_le_mul_right _ (hcl.trans hpowC)
    _ = (n + 1) ^ (d + C + 1) := by rw [← Nat.pow_add]; congr 1; omega

private def pkcDegL (S : PKCScheme) : Nat := max S.keyCoinK S.encCoinK + 1

private def pkcCL (S : PKCScheme) : Nat :=
  2 ^ pkcDegL S * (1 + S.keyCoinC + S.encCoinC) + 2

private theorem pkcInLen_le_bud (S : PKCScheme) (n : Nat) :
    pkcInLen S (n + 1) ≤ pkcCL S * (n + 1) ^ pkcDegL S := by
  have h1 : 1 ≤ n + 1 := by omega
  have h2 : n + 2 ≤ 2 * (n + 1) := by omega
  have hdeg : 1 ≤ pkcDegL S := by dsimp [pkcDegL]; omega
  have hn1 : n + 2 ≤ 2 ^ pkcDegL S * (n + 1) ^ pkcDegL S := by
    have : n + 2 ≤ (2 * (n + 1)) ^ pkcDegL S := Nat.le_trans h2 (Nat.le_self_pow (Nat.ne_of_gt hdeg) _)
    simpa only [Nat.mul_pow] using this
  have hk : (n + 2) ^ S.keyCoinK ≤ 2 ^ pkcDegL S * (n + 1) ^ pkcDegL S := by
    calc (n + 2) ^ S.keyCoinK ≤ (2 * (n + 1)) ^ S.keyCoinK := Nat.pow_le_pow_left h2 _
      _ = 2 ^ S.keyCoinK * (n + 1) ^ S.keyCoinK := Nat.mul_pow _ _ _
      _ ≤ 2 ^ pkcDegL S * (n + 1) ^ pkcDegL S :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by dsimp [pkcDegL]; omega))
            (Nat.pow_le_pow_right h1 (by dsimp [pkcDegL]; omega))
  have he : (n + 2) ^ S.encCoinK ≤ 2 ^ pkcDegL S * (n + 1) ^ pkcDegL S := by
    calc (n + 2) ^ S.encCoinK ≤ (2 * (n + 1)) ^ S.encCoinK := Nat.pow_le_pow_left h2 _
      _ = 2 ^ S.encCoinK * (n + 1) ^ S.encCoinK := Nat.mul_pow _ _ _
      _ ≤ 2 ^ pkcDegL S * (n + 1) ^ pkcDegL S :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by dsimp [pkcDegL]; omega))
            (Nat.pow_le_pow_right h1 (by dsimp [pkcDegL]; omega))
  have hm1 : S.keyCoinC * (n + 2) ^ S.keyCoinK ≤ S.keyCoinC * (2 ^ pkcDegL S * (n + 1) ^ pkcDegL S) :=
    Nat.mul_le_mul_left _ hk
  have hm2 : S.encCoinC * (n + 2) ^ S.encCoinK ≤ S.encCoinC * (2 ^ pkcDegL S * (n + 1) ^ pkcDegL S) :=
    Nat.mul_le_mul_left _ he
  dsimp only [pkcInLen, PKCScheme.keyCoinLen, PKCScheme.encCoinLen, pkcCL]
  calc (n + 1 + 1) + S.keyCoinC * (n + 1 + 1) ^ S.keyCoinK +
        S.encCoinC * (n + 1 + 1) ^ S.encCoinK
      = (n + 2) + S.keyCoinC * (n + 2) ^ S.keyCoinK + S.encCoinC * (n + 2) ^ S.encCoinK := rfl
    _ ≤ 2 ^ pkcDegL S * (n + 1) ^ pkcDegL S + S.keyCoinC * (2 ^ pkcDegL S * (n + 1) ^ pkcDegL S) +
        S.encCoinC * (2 ^ pkcDegL S * (n + 1) ^ pkcDegL S) := by omega
    _ = (2 ^ pkcDegL S * (1 + S.keyCoinC + S.encCoinC)) * (n + 1) ^ pkcDegL S := by ring
    _ ≤ (2 ^ pkcDegL S * (1 + S.keyCoinC + S.encCoinC) + 2) * (n + 1) ^ pkcDegL S :=
        Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

private theorem pkcCoin_le_bud (S : PKCScheme) (A : PPTAlg) (n k : Nat)
    (hk : k ≤ pkcCL S * (n + 1) ^ pkcDegL S) :
    A.coinLen k ≤ (A.coinC * (pkcCL S + 1) ^ A.coinK) * (n + 1) ^ (pkcDegL S * A.coinK) := by
  have h1 : 1 ≤ (n + 1) ^ pkcDegL S := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hpow : (k + 1) ^ A.coinK ≤ ((pkcCL S + 1) * (n + 1) ^ pkcDegL S) ^ A.coinK :=
    Nat.pow_le_pow_left (by nlinarith) _
  rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
  calc A.coinLen k = A.coinC * (k + 1) ^ A.coinK := rfl
    _ ≤ A.coinC * ((pkcCL S + 1) ^ A.coinK * (n + 1) ^ (pkcDegL S * A.coinK)) :=
        Nat.mul_le_mul_left _ hpow
    _ = (A.coinC * (pkcCL S + 1) ^ A.coinK) * (n + 1) ^ (pkcDegL S * A.coinK) := by ring

private def pkcDistBud (S : PKCScheme) (u : Word) : Word :=
  List.replicate (pkcCL S * ((fstWord (fstWord u)).length + 1) ^ pkcDegL S) true

private def pkcDistStep (S : PKCScheme) (A : PPTAlg) (u kW acc : Word) : Word :=
  let nW := fstWord (fstWord u)
  let pkt := sndWord (fstWord u)
  let ρ := (sndWord u).tail
  let y := pairWord nW pkt
  let kLenW := List.replicate (S.keyCoinC * (nW.length + 1) ^ S.keyCoinK) true
  let rhoK := takeUnary (List.replicate (A.coinC * (kW.length + 1) ^ A.coinK) true) ρ
  let cand := A.eval kW.length y rhoK
  if decide (pkcOWFMap S cand = y) then
    [true, (dropUnary kLenW cand).headD false]
  else acc

private def pkcDistFold (S : PKCScheme) (A : PPTAlg) (u : Word) : Word :=
  (List.range (pkcDistBud S u).length).foldl
    (fun st k => pkcDistStep S A u (List.replicate k true) st) []

private def pkcDistRun (S : PKCScheme) (A : PPTAlg) (u : Word) : Word :=
  if (pkcDistFold S A u).headD false then [(pkcDistFold S A u).tail.headD false]
  else [(sndWord u).headD false]

private theorem core_pkcDistFold (S : PKCScheme) (A : PPTAlg) :
    CorePolyTimeFn (pkcDistFold S A) := by
  have hbud_core : CorePolyTimeFn (pkcDistBud S) :=
    core_unaryPolyPlusOne (pkcCL S) (pkcDegL S) (core_fst_of core_fst)
  have hstep_core : CorePolyTimeFn (fun p =>
      pkcDistStep S A (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hu := core_fst
    have hkW := core_fst_of core_snd
    have hacc := core_snd_of core_snd
    have hnW := core_fst_of (core_fst_of hu)
    have hpkt := core_snd_of (core_fst_of hu)
    have hρ := core_tailW_of (core_snd_of hu)
    have hy := core_pair hnW hpkt
    have hkLenW := core_unaryPolyPlusOne S.keyCoinC S.keyCoinK hnW
    have hkRep : CorePolyTimeFn (fun p => List.replicate (fstWord (sndWord p)).length true) :=
      (core_tailW_of (core_unaryPolyPlusOne 1 1 hkW)).of_eq fun p => by
        simp [List.tail_replicate]
    have hrhoLenW := core_unaryPolyPlusOne A.coinC A.coinK hkW
    have hrhoK := core_takeUnary hrhoLenW hρ
    have hA := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr A.runPoly
    have hcand := core_comp hA (core_pair (core_pair hkRep hy) hrhoK)
    have hf := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr (bm_pkcOWFMap S)
    have hok : CorePolyTimeFn (fun p => [decide (pkcOWFMap S (A.eval (fstWord (sndWord p)).length
        (pairWord (fstWord (fstWord (fstWord p))) (sndWord (fstWord (fstWord p))))
        (takeUnary (List.replicate (A.coinC * ((fstWord (sndWord p)).length + 1) ^ A.coinK) true)
          (sndWord (fstWord p)).tail)) =
        pairWord (fstWord (fstWord (fstWord p))) (sndWord (fstWord (fstWord p))))]) := by
      refine (core_eq (core_comp hf hcand) hy).of_eq fun p => ?_
      dsimp only [PPTAlg.eval]
      by_cases h : pkcOWFMap S (A.run (pairWord (pairWord
          (List.replicate (fstWord (sndWord p)).length true)
          (pairWord (fstWord (fstWord (fstWord p))) (sndWord (fstWord (fstWord p)))))
          (takeUnary (List.replicate (A.coinC * ((fstWord (sndWord p)).length + 1) ^ A.coinK) true)
            (sndWord (fstWord p)).tail))) =
          pairWord (fstWord (fstWord (fstWord p))) (sndWord (fstWord (fstWord p)))
      · simp [h]
      · simp [h]
    have hbit := headBit_core_bool (core_dropUnary hkLenW hcand)
    have ht := core_iteBool hbit (core_const [true, true]) (core_const [true, false])
    exact (core_iteBool hok ht hacc).of_eq fun p => by
      dsimp only [pkcDistStep, PPTAlg.eval]
      by_cases h : pkcOWFMap S (A.run (pairWord (pairWord
          (List.replicate (fstWord (sndWord p)).length true)
          (pairWord (fstWord (fstWord (fstWord p))) (sndWord (fstWord (fstWord p)))))
          (takeUnary (List.replicate (A.coinC * ((fstWord (sndWord p)).length + 1) ^ A.coinK) true)
            (sndWord (fstWord p)).tail))) =
          pairWord (fstWord (fstWord (fstWord p))) (sndWord (fstWord (fstWord p)))
      · simp only [h, decide_true, ↓reduceIte]
        cases (dropUnary (List.replicate (S.keyCoinC * ((fstWord (fstWord (fstWord p))).length + 1) ^
          S.keyCoinK) true) _).headD false <;> rfl
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
  exact core_boundedIndexFold hbud_core (core_const []) hstep_core
    (fun _ _ st => st.length ≤ 2) 2 0
    (fun _ => Nat.zero_le 2)
    (fun u k st _ hst => by
      dsimp only [pkcDistStep]
      split_ifs
      · simp
      · exact hst)
    (fun _ _ st hst => by simp; exact hst)

private def pkcDistAlg (S : PKCScheme) (A : PPTAlg) : PPTAlg where
  coinC := 1 + A.coinC * (pkcCL S + 1) ^ A.coinK
  coinK := pkcDegL S * A.coinK
  run := pkcDistRun S A
  runPoly := by
    refine (corePolyTimeFn_iff_bmPolyTimeFn _).mp ?_
    have hfold := core_pkcDistFold S A
    have hcoin := headBit_core_bool core_snd
    have hhd := headBit_core_bool hfold
    have hbit := headBit_core_bool (core_tailW_of hfold)
    exact (core_iteBool hhd
      (core_iteBool hbit (core_const [true]) (core_const [false]))
      (core_iteBool hcoin (core_const [true]) (core_const [false]))).of_eq fun u => by
        dsimp only [pkcDistRun]
        by_cases h1 : (pkcDistFold S A u).headD false = true
        · simp only [h1, ↓reduceIte]
          cases (pkcDistFold S A u).tail.headD false <;> rfl
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          cases (sndWord u).headD false <;> rfl

private theorem pkcDistFold_sound (S : PKCScheme) (A : PPTAlg) {n : Nat} (h1n : 1 ≤ n)
    {r s : Word} (ρ : Word) {b : Bool} (hr : r.length = S.keyCoinLen n) (hs : s.length = S.encCoinLen n) :
    let pk := fstWord (S.keygen (pairWord (List.replicate n true) r))
    let ct := S.enc (pairWord (List.replicate n true) (pairWord pk (b :: s)))
    let u := pairWord (pairWord (List.replicate n true) (pairWord pk ct)) (false :: ρ)
    ∀ coin : Bool,
      (pkcDistAlg S A).eval n (pairWord pk ct) (coin :: ρ) =
        if (pkcDistFold S A u).headD false then [b] else [coin] := by
  intro pk ct u coin
  have hfold_ind : ∀ (xs : List Nat) (st : Word),
      (st = [] ∨ st = [true, b]) →
      let res := xs.foldl (fun st k => pkcDistStep S A u (List.replicate k true) st) st
      res = [] ∨ res = [true, b] := by
    intro xs
    induction xs with
    | nil => intro st hst; exact hst
    | cons k xs ih =>
        intro st hst
        rw [List.foldl_cons]
        apply ih
        dsimp only [pkcDistStep, u]
        simp only [fstWord_pairWord, sndWord_pairWord, List.tail_cons, List.length_replicate]
        by_cases hok : decide (pkcOWFMap S (A.eval k
            (pairWord (List.replicate n true) (pairWord pk ct))
            (takeUnary (List.replicate (A.coinC * (k + 1) ^ A.coinK) true) ρ)) =
            pairWord (List.replicate n true) (pairWord pk ct)) = true
        · simp only [hok, ↓reduceIte]
          right
          have hpre := pkcOWFMap_preimage_bit S h1n hr hs (by
            simpa only [decide_eq_true_eq] using hok)
          rw [show S.keyCoinC * (n + 1) ^ S.keyCoinK = S.keyCoinLen n from rfl, hpre]
        · simp only [hok, Bool.false_eq_true, ↓reduceIte]; exact hst
  have hres := hfold_ind (List.range (pkcDistBud S u).length) [] (Or.inl rfl)
  have hindep : pkcDistFold S A (pairWord (pairWord (List.replicate n true) (pairWord pk ct)) (coin :: ρ)) =
      pkcDistFold S A u := by
    dsimp only [pkcDistFold, pkcDistBud, pkcDistStep, u]
    simp only [fstWord_pairWord, sndWord_pairWord, List.tail_cons]
  dsimp only [PPTAlg.eval, pkcDistAlg, pkcDistRun]
  rw [hindep, sndWord_pairWord, List.headD_cons]
  rcases hres with h0 | h1
  · have hf : pkcDistFold S A u = [] := h0
    simp [hf]
  · have ht : pkcDistFold S A u = [true, b] := h1
    simp [ht]

private theorem pkcDistFold_hit (S : PKCScheme) (A : PPTAlg) {n N : Nat}
    (hN_lt : N < pkcCL S * (n + 1) ^ pkcDegL S)
    (r s ρ_N ρ_pad : Word) (b : Bool) (hρN : ρ_N.length = A.coinLen N) :
    let pk := fstWord (S.keygen (pairWord (List.replicate n true) r))
    let ct := S.enc (pairWord (List.replicate n true) (pairWord pk (b :: s)))
    let y := pairWord (List.replicate n true) (pairWord pk ct)
    pkcOWFMap S (A.eval N y ρ_N) = y →
    (pkcDistFold S A (pairWord y (false :: (ρ_N ++ ρ_pad)))).headD false = true := by
  intro pk ct y hinv
  have hbud_len : (pkcDistBud S (pairWord y (false :: (ρ_N ++ ρ_pad)))).length =
      pkcCL S * (n + 1) ^ pkcDegL S := by
    dsimp [pkcDistBud, y]; simp
  have hmono : ∀ (xs : List Nat) (st : Word),
      st.headD false = true →
      (xs.foldl (fun a k => pkcDistStep S A (pairWord y (false :: (ρ_N ++ ρ_pad)))
        (List.replicate k true) a) st).headD false = true := by
    intro xs
    induction xs with
    | nil => intro _ h; exact h
    | cons k xs ih =>
        intro st h
        rw [List.foldl_cons]
        apply ih
        dsimp only [pkcDistStep]
        split_ifs
        · rfl
        · exact h
  have hmemN : N ∈ List.range (pkcDistBud S (pairWord y (false :: (ρ_N ++ ρ_pad)))).length := by
    rw [hbud_len, List.mem_range]; exact hN_lt
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem hmemN
  dsimp only [pkcDistFold]
  rw [hl, List.foldl_append, List.foldl_cons]
  apply hmono l2
  dsimp only [pkcDistStep, y]
  simp only [fstWord_pairWord, sndWord_pairWord, List.tail_cons, List.length_replicate]
  have htake : takeUnary (List.replicate (A.coinC * (N + 1) ^ A.coinK) true) (ρ_N ++ ρ_pad) = ρ_N := by
    rw [takeUnary_eq, List.length_replicate]
    exact List.take_left' hρN
  rw [htake]
  have hdec : decide (pkcOWFMap S (A.eval N y ρ_N) = y) = true := decide_eq_true hinv
  dsimp only [y] at hdec
  rw [hdec]
  rfl

/-- **Impagliazzo (1995) `ExistsPKC → ExistsOWF`:**
Every uniform public-key bit-encryption cryptosystem yields a strong one-way function
`pkcOWFMap S`. -/
theorem existsPKC_implies_existsOWF (hPKC : ExistsPKC) : ExistsOWF := by
  rcases hPKC with ⟨S⟩
  refine ⟨pkcOWFMap S, bm_pkcOWFMap S, ?_⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨A, c, hbad⟩
  let degL := pkcDegL S
  let CL := pkcCL S
  let D_A := pkcDistAlg S A
  let cD := c * (degL + CL + 1)
  obtain ⟨n₀, hn₀⟩ := S.indist D_A cD
  obtain ⟨N, hN_ge, hN_bad⟩ := hbad (pkcInLen S (max n₀ 1))
  set n := pkcMaxN S N
  have h1n : 1 ≤ n := (pkcMaxN_ge_of_le S (by
    have : max n₀ 1 + 1 ≤ pkcInLen S (max n₀ 1) := by dsimp [pkcInLen]; omega
    omega) hN_ge).trans' (le_max_right _ _)
  have hn_ge : n₀ ≤ n := (pkcMaxN_ge_of_le S (by
    have : max n₀ 1 + 1 ≤ pkcInLen S (max n₀ 1) := by dsimp [pkcInLen]; omega
    omega) hN_ge).trans' (le_max_left _ _)
  have hlo : pkcInLen S n ≤ N := pkcInLen_pkcMaxN_le S h1n
  have hhi : N < pkcInLen S (n + 1) :=
    pkcInLen_pkcMaxN_succ_gt S (Nat.le_trans (pkcInLen_mono S (Nat.zero_le _)) hN_ge)
  have hN_lt_bud : N < CL * (n + 1) ^ degL := Nat.lt_of_lt_of_le hhi (pkcInLen_le_bud S n)
  let kLen := S.keyCoinLen n
  let eLen := S.encCoinLen n
  let tailLen := N - (kLen + 1 + eLen)
  have hN_eq : kLen + (1 + (eLen + tailLen)) = N := by
    dsimp only [kLen, eLen, tailLen, pkcInLen] at hlo ⊢; omega
  let dLen := D_A.coinLen n
  have hCoinN_le : 1 + A.coinLen N ≤ dLen := by
    have h1 := pkcCoin_le_bud S A n N (Nat.le_of_lt hN_lt_bud)
    have h2 : 1 ≤ (n + 1) ^ (pkcDegL S * A.coinK) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    dsimp only [dLen, D_A, pkcDistAlg, PPTAlg.coinLen] at h1 ⊢
    nlinarith
  let padLen := dLen - 1 - A.coinLen N
  have hd_eq : 1 + (A.coinLen N + padLen) = dLen := by
    dsimp only [padLen]; omega
  let foundPred (b : Bool) (r s ρ : Word) : Bool :=
    let pk := fstWord (S.keygen (pairWord (List.replicate n true) r))
    let ct := S.enc (pairWord (List.replicate n true) (pairWord pk (b :: s)))
    (pkcDistFold S A (pairWord (pairWord (List.replicate n true) (pairWord pk ct)) (false :: ρ))).headD false
  let cnt (b : Bool) : Nat :=
    countTriples (wordsOfLen kLen) (wordsOfLen eLen) (wordsOfLen dLen)
      (fun r s ρ_all =>
        let pk := fstWord (S.keygen (pairWord (List.replicate n true) r))
        let ct := S.enc (pairWord (List.replicate n true) (pairWord pk (b :: s)))
        decide (D_A.eval n (pairWord pk ct) ρ_all = [true]))
  let sumFound (b : Bool) : Nat :=
    countTriples (wordsOfLen kLen) (wordsOfLen eLen) (wordsOfLen (A.coinLen N + padLen))
      (foundPred b)
  have hrow_eq : ∀ (b : Bool), ∀ r ∈ wordsOfLen kLen, ∀ s ∈ wordsOfLen eLen,
      ((wordsOfLen dLen).filter fun ρ_all =>
        decide (D_A.eval n (pairWord (fstWord (S.keygen (pairWord (List.replicate n true) r)))
          (S.enc (pairWord (List.replicate n true)
            (pairWord (fstWord (S.keygen (pairWord (List.replicate n true) r))) (b :: s)))))
          ρ_all = [true])).length +
        (if b then 0 else ((wordsOfLen (A.coinLen N + padLen)).filter (foundPred false r s)).length) =
      2 ^ (A.coinLen N + padLen) +
        (if b then ((wordsOfLen (A.coinLen N + padLen)).filter (foundPred true r s)).length else 0) := by
    intro b r hr s hs
    have hd1 : dLen = 1 + (A.coinLen N + padLen) := hd_eq.symm
    rw [hd1, count_wordsOfLen_add 1 (A.coinLen N + padLen)]
    dsimp only [countPairs]
    rw [show wordsOfLen 1 = [[false], [true]] by rfl, List.map_cons, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_cons, List.sum_nil, Nat.add_zero]
    have hlen_r : r.length = kLen := (mem_wordsOfLen_iff kLen r).mp hr
    have hlen_s : s.length = eLen := (mem_wordsOfLen_iff eLen s).mp hs
    let pk := fstWord (S.keygen (pairWord (List.replicate n true) r))
    let ct := S.enc (pairWord (List.replicate n true) (pairWord pk (b :: s)))
    have hsnd_eq : ∀ (bit : Bool) (ρ : Word),
        D_A.eval n (pairWord pk ct) ([bit] ++ ρ) =
          if foundPred b r s ρ then [b] else [bit] := by
      intro bit ρ; rw [List.singleton_append]
      have hsnd := pkcDistFold_sound S A h1n ρ hlen_r hlen_s bit (b := b)
      dsimp only [D_A, foundPred] at *; exact hsnd
    cases b
    · have hzero : ((wordsOfLen (A.coinLen N + padLen)).filter (fun y =>
          decide (D_A.eval n (pairWord pk ct) ([false] ++ y) = [true]))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro ρ _; simp only [decide_eq_true_eq, hsnd_eq]; split_ifs <;> simp
      have htrue_comp : (wordsOfLen (A.coinLen N + padLen)).filter (fun y =>
          decide (D_A.eval n (pairWord pk ct) ([true] ++ y) = [true])) =
          (wordsOfLen (A.coinLen N + padLen)).filter (fun y => !(foundPred false r s y)) := by
        refine List.filter_congr fun ρ _ => ?_
        rw [hsnd_eq]; cases foundPred false r s ρ <;> rfl
      have hpart : ∀ (xs : List Word) (p : Word → Bool),
          (xs.filter (fun y => !p y)).length + (xs.filter p).length = xs.length := by
        intro xs p; induction xs with | nil => simp | cons x xs ih => cases hp : p x <;> simp [hp] <;> omega
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [hzero, Nat.zero_add, htrue_comp, hpart, wordsOfLen_length]
    · have hflt : (wordsOfLen (A.coinLen N + padLen)).filter (fun y =>
          decide (D_A.eval n (pairWord pk ct) ([false] ++ y) = [true])) =
          (wordsOfLen (A.coinLen N + padLen)).filter (foundPred true r s) := by
        refine List.filter_congr fun ρ _ => ?_
        rw [hsnd_eq]; cases foundPred true r s ρ <;> rfl
      have hall : ((wordsOfLen (A.coinLen N + padLen)).filter (fun y =>
          decide (D_A.eval n (pairWord pk ct) ([true] ++ y) = [true]))).length =
          2 ^ (A.coinLen N + padLen) := by
        have hcon : (wordsOfLen (A.coinLen N + padLen)).filter (fun y =>
            decide (D_A.eval n (pairWord pk ct) ([true] ++ y) = [true])) =
            wordsOfLen (A.coinLen N + padLen) := by
          rw [List.filter_eq_self]; intro ρ _
          simp only [decide_eq_true_eq, hsnd_eq]; split_ifs <;> simp
        rw [hcon, wordsOfLen_length]
      simp only [↓reduceIte, Nat.add_zero]; rw [hflt, hall, Nat.add_comm]
  have hdiff : Int.natAbs ((cnt true : Int) - (cnt false : Int)) = sumFound true + sumFound false := by
    have hsum_eq : ∀ b : Bool,
        cnt b + (if b then 0 else sumFound false) =
          2 ^ kLen * 2 ^ eLen * 2 ^ (A.coinLen N + padLen) + (if b then sumFound true else 0) := by
      intro b; dsimp only [cnt, sumFound, countTriples, countPairs]
      have hws : (wordsOfLen eLen).length = 2 ^ eLen := wordsOfLen_length _
      have hwr : (wordsOfLen kLen).length = 2 ^ kLen := wordsOfLen_length _
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hrow_sum : ∀ r ∈ wordsOfLen kLen,
            ((wordsOfLen eLen).map fun s => ((wordsOfLen dLen).filter fun ρ_all =>
              decide (D_A.eval n (pairWord (fstWord (S.keygen (pairWord (List.replicate n true) r)))
                (S.enc (pairWord (List.replicate n true)
                  (pairWord (fstWord (S.keygen (pairWord (List.replicate n true) r))) (false :: s)))))
                ρ_all = [true])).length).sum +
              ((wordsOfLen eLen).map fun s =>
                ((wordsOfLen (A.coinLen N + padLen)).filter (foundPred false r s)).length).sum =
              ((wordsOfLen eLen).map fun _ => 2 ^ (A.coinLen N + padLen)).sum := fun r hr => by
          rw [← fw_sum_map_add]
          exact congrArg List.sum (List.map_congr_left fun s hs => hrow_eq false r hr s hs)
        rw [← fw_sum_map_add]
        have h1 := congrArg List.sum (List.map_congr_left hrow_sum)
        simpa [fw_sum_map_const, hws, hwr, Nat.mul_assoc] using h1
      · simp only [↓reduceIte, Nat.add_zero]
        have h1 := congrArg List.sum (List.map_congr_left fun r hr =>
          congrArg List.sum (List.map_congr_left fun s hs => hrow_eq true r hr s hs))
        simpa [fw_sum_map_add, fw_sum_map_const, hws, hwr, Nat.mul_assoc] using h1
    have hct := hsum_eq true; have hcf := hsum_eq false
    simp only [↓reduceIte, Nat.add_zero, Bool.false_eq_true] at hct hcf
    have heq : (cnt true : Int) - (cnt false : Int) = ((sumFound true + sumFound false : Nat) : Int) := by
      omega
    rw [heq, Int.natAbs_natCast]
  have hinv_le : 2 ^ padLen * countPairs (wordsOfLen N) (wordsOfLen (A.coinLen N))
      (fun x ρ_N => decide (pkcOWFMap S (A.eval N (pkcOWFMap S x) ρ_N) = pkcOWFMap S x)) ≤
      2 ^ tailLen * (sumFound true + sumFound false) := by
    let term (b : Bool) (r : Word) : Nat :=
      ((wordsOfLen eLen).map fun s =>
        ((wordsOfLen tailLen).map fun tail =>
          ((wordsOfLen (A.coinLen N)).filter fun ρ_N =>
            decide (pkcOWFMap S (A.eval N (pkcOWFMap S (r ++ [b] ++ s ++ tail)) ρ_N) =
              pkcOWFMap S (r ++ [b] ++ s ++ tail))).length).sum).sum
    have hsplitN : countPairs (wordsOfLen N) (wordsOfLen (A.coinLen N))
        (fun x ρ_N => decide (pkcOWFMap S (A.eval N (pkcOWFMap S x) ρ_N) = pkcOWFMap S x)) =
        ((wordsOfLen kLen).map (term false)).sum + ((wordsOfLen kLen).map (term true)).sum := by
      rw [show wordsOfLen N = wordsOfLen (kLen + (1 + (eLen + tailLen))) from congrArg wordsOfLen hN_eq.symm]
      dsimp only [countPairs]; rw [wordsOfLen_split_eq kLen (1 + (eLen + tailLen))]
      have hstep : ((wordsOfLen kLen).map fun r => ((wordsOfLen (1 + (eLen + tailLen))).map fun rest =>
          ((wordsOfLen (A.coinLen N)).filter fun ρ_N =>
            decide (pkcOWFMap S (A.eval N (pkcOWFMap S (r ++ rest)) ρ_N) = pkcOWFMap S (r ++ rest))).length).sum).sum =
          ((wordsOfLen kLen).map fun r => term false r + term true r).sum := by
        refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
        rw [wordsOfLen_split_eq 1 (eLen + tailLen), show wordsOfLen 1 = [[false], [true]] by rfl]
        simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Nat.add_zero]
        congr 1 <;> · rw [wordsOfLen_split_eq eLen tailLen]; dsimp only [term]
                      refine congrArg List.sum (List.map_congr_left fun s _ =>
                        congrArg List.sum (List.map_congr_left fun tail _ => ?_))
                      simp only [List.append_assoc]
      rw [hstep, fw_sum_map_add]
    have hle_b : ∀ b : Bool, 2 ^ padLen * ((wordsOfLen kLen).map (term b)).sum ≤ 2 ^ tailLen * sumFound b := by
      intro b
      have hmul : 2 ^ padLen * ((wordsOfLen kLen).map (term b)).sum =
          ((wordsOfLen kLen).map fun r => ((wordsOfLen eLen).map fun s => ((wordsOfLen tailLen).map fun tail =>
            ((wordsOfLen (A.coinLen N + padLen)).filter fun ρ =>
              decide (pkcOWFMap S (A.eval N (pkcOWFMap S (r ++ [b] ++ s ++ tail)) (ρ.take (A.coinLen N))) =
                pkcOWFMap S (r ++ [b] ++ s ++ tail))).length).sum).sum).sum := by
        dsimp only [term]; simp_rw [fw_mul_sum]
        refine congrArg List.sum (List.map_congr_left fun r _ => congrArg List.sum
          (List.map_congr_left fun s _ => congrArg List.sum (List.map_congr_left fun tail _ => ?_)))
        rw [Nat.mul_comm (2 ^ padLen), ← wordsOfLen_length padLen, ← countPairs_const_right,
          count_wordsOfLen_add (A.coinLen N) padLen]
        dsimp only [countPairs]
        exact congrArg List.sum (List.map_congr_left fun ρ_N hρN => congrArg List.length
          (List.filter_congr fun ρ_pad _ => by simp [List.take_left' ((mem_wordsOfLen_iff _ ρ_N).mp hρN)]))
      rw [hmul]; dsimp only [sumFound, countTriples, countPairs]; simp_rw [fw_mul_sum]
      refine fw_sum_le _ _ _ fun r hr => fw_sum_le _ _ _ fun s hs => ?_
      have hlen_r := (mem_wordsOfLen_iff kLen r).mp hr; have hlen_s := (mem_wordsOfLen_iff eLen s).mp hs
      have htail_le : ((wordsOfLen tailLen).map fun tail =>
          ((wordsOfLen (A.coinLen N + padLen)).filter fun ρ =>
            decide (pkcOWFMap S (A.eval N (pkcOWFMap S (r ++ [b] ++ s ++ tail)) (ρ.take (A.coinLen N))) =
              pkcOWFMap S (r ++ [b] ++ s ++ tail))).length).sum ≤
          ((wordsOfLen tailLen).map fun _ =>
            ((wordsOfLen (A.coinLen N + padLen)).filter (foundPred b r s)).length).sum := by
        refine fw_sum_le _ _ _ fun tail htail => filter_length_le_of_imp _ _ _ fun ρ hρ hinv => ?_
        have hblk := pkcOWFMap_on_block S hlo hhi (r := r) (s := s) (tail := tail) (b := b)
          hlen_r hlen_s ((mem_wordsOfLen_iff tailLen tail).mp htail)
        dsimp only at hblk; rw [hblk.2] at hinv
        have hρlen := (mem_wordsOfLen_iff _ ρ).mp hρ
        have htk : (ρ.take (A.coinLen N)).length = A.coinLen N := by rw [List.length_take]; omega
        dsimp only [foundPred]; rw [← List.take_append_drop (A.coinLen N) ρ]
        exact pkcDistFold_hit S A hN_lt_bud r s (ρ.take (A.coinLen N)) (ρ.drop (A.coinLen N)) b htk
          (by simpa only [decide_eq_true_eq] using hinv)
      calc _ ≤ _ := htail_le
        _ = 2 ^ tailLen * ((wordsOfLen (A.coinLen N + padLen)).filter (foundPred b r s)).length := by
            rw [fw_sum_map_const, wordsOfLen_length]
    calc _ = 2 ^ padLen * ((wordsOfLen kLen).map (term false)).sum +
            2 ^ padLen * ((wordsOfLen kLen).map (term true)).sum := by rw [hsplitN, Nat.mul_add]
      _ ≤ _ := Nat.add_le_add (hle_b false) (hle_b true)
      _ = _ := by rw [← Nat.mul_add, Nat.add_comm (sumFound false)]
  have hpow_N : N + 1 ≤ (n + 1) ^ (degL + CL + 1) :=
    Nat.le_trans (Nat.succ_le_succ (Nat.le_of_lt hN_lt_bud)) (pow_coeff_bound CL degL n h1n)
  have hc_bd : (N + 1) ^ c ≤ (n + 1) ^ cD := by
    have hp := Nat.pow_le_pow_left hpow_N c; rw [← Nat.pow_mul] at hp
    simpa only [cD, Nat.mul_comm c] using hp
  have htot : 2 ^ padLen * (2 ^ N * 2 ^ A.coinLen N) = 2 ^ tailLen * (2 ^ kLen * 2 ^ eLen * 2 ^ dLen) := by
    rw [← hd_eq, ← hN_eq]; simp only [Nat.pow_add]; ring
  have hcontr : 2 ^ tailLen * (2 ^ kLen * 2 ^ eLen * 2 ^ dLen) ≤
      2 ^ tailLen * ((n + 1) ^ cD * Int.natAbs ((cnt true : Int) - (cnt false : Int))) := by
    calc 2 ^ tailLen * (2 ^ kLen * 2 ^ eLen * 2 ^ dLen) = 2 ^ padLen * (2 ^ N * 2 ^ A.coinLen N) := htot.symm
      _ ≤ 2 ^ padLen * ((N + 1) ^ c * countPairs (wordsOfLen N) (wordsOfLen (A.coinLen N))
            (fun x ρ_N => decide (pkcOWFMap S (A.eval N (pkcOWFMap S x) ρ_N) = pkcOWFMap S x))) :=
          Nat.mul_le_mul_left _ hN_bad
      _ = (N + 1) ^ c * (2 ^ padLen * countPairs (wordsOfLen N) (wordsOfLen (A.coinLen N))
            (fun x ρ_N => decide (pkcOWFMap S (A.eval N (pkcOWFMap S x) ρ_N) = pkcOWFMap S x))) := by ring
      _ ≤ (N + 1) ^ c * (2 ^ tailLen * (sumFound true + sumFound false)) := Nat.mul_le_mul_left _ hinv_le
      _ ≤ (n + 1) ^ cD * (2 ^ tailLen * (sumFound true + sumFound false)) := Nat.mul_le_mul_right _ hc_bd
      _ = 2 ^ tailLen * ((n + 1) ^ cD * Int.natAbs ((cnt true : Int) - (cnt false : Int))) := by rw [hdiff]; ring
  exact absurd (Nat.le_of_mul_le_mul_left hcontr (Nat.pow_pos (by decide : 0 < 2))) (Nat.not_le.mpr (hn₀ n hn_ge))

/-! ## Section 4: `CorePolyTimeFn` NP Verifiers, Finite `GF(2)` Hashing, and Leftover Hash Lemma -/

private def halveAcc (acc : Word) : Word :=
  let rem := fstWord acc
  let out := sndWord acc
  if rem.tail.isEmpty then acc else pairWord rem.tail.tail (true :: out)

private theorem core_halveAcc : CorePolyTimeFn (fun p => halveAcc (fstWord (sndWord p))) := by
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have htl := core_tailW_of hrem
  exact (core_iteBool (core_isNil_of htl) hacc
    (core_pair (core_tailW_of htl) (core_consBit_of (core_snd_of hacc) true))).of_eq fun _ => rfl

private theorem halveAcc_nil (out : Word) :
    halveAcc (pairWord [] out) = pairWord [] out := by
  simp [halveAcc, fstWord_pairWord]

private theorem halveAcc_one (b0 : Bool) (out : Word) :
    halveAcc (pairWord [b0] out) = pairWord [b0] out := by
  simp [halveAcc, fstWord_pairWord]

private theorem halveAcc_cons2 (b0 b1 : Bool) (rem' out : Word) :
    halveAcc (pairWord (b0 :: b1 :: rem') out) = pairWord rem' (true :: out) := by
  simp [halveAcc, fstWord_pairWord, sndWord_pairWord]

private theorem halveAcc_fold_one (xs : List Bool) (b0 : Bool) (out : Word) :
    xs.foldl (fun acc _ => halveAcc acc) (pairWord [b0] out) = pairWord [b0] out := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => rw [List.foldl_cons, halveAcc_one, ih]

private theorem halveAcc_fold_spec (u : Word) :
    sndWord (u.foldl (fun acc _ => halveAcc acc) (pairWord u [])) =
      List.replicate (u.length / 2) true := by
  have hgen : ∀ (xs rem out : Word),
      2 * (sndWord (xs.foldl (fun acc _ => halveAcc acc) (pairWord rem out))).length =
        2 * out.length + min (2 * xs.length) (rem.length - rem.length % 2) ∧
      ∃ k : Nat, sndWord (xs.foldl (fun acc _ => halveAcc acc) (pairWord rem out)) =
        List.replicate k true ++ out := by
    intro xs
    induction xs with
    | nil => intro rem out; exact ⟨by simp, 0, by simp⟩
    | cons _ xs ih =>
        intro rem out
        rw [List.foldl_cons]
        cases rem with
        | nil =>
            rw [halveAcc_nil]
            rcases ih [] out with ⟨h1, k, h2⟩
            refine ⟨?_, k, h2⟩
            simpa using h1
        | cons b0 bs =>
            cases bs with
            | nil =>
                rw [halveAcc_one, halveAcc_fold_one, sndWord_pairWord]
                refine ⟨by simp, 0, by simp⟩
            | cons b1 rem' =>
                rw [halveAcc_cons2]
                rcases ih rem' (true :: out) with ⟨h1, k, h2⟩
                refine ⟨?_, k + 1, ?_⟩
                · simp only [List.length_cons] at h1 ⊢
                  omega
                · rw [h2, List.replicate_succ', List.append_assoc, List.singleton_append]
  rcases hgen u u [] with ⟨hlen, k, hrep⟩
  rw [List.append_nil] at hrep
  have hk : k = u.length / 2 := by
    have hs : (List.replicate k true).length = k := List.length_replicate
    rw [hrep, hs] at hlen
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at hlen
    omega
  rw [hrep, hk]

private theorem core_halve : CorePolyTimeFn (fun u => List.replicate (u.length / 2) true) := by
  have hloop := core_loopBits_bounded (stepFn := fun _ acc _ => halveAcc acc)
    core_id (core_pair core_id (core_const [])) core_halveAcc
    (fun u acc => isPairWord acc = true ∧
      (fstWord acc).length + 2 * (sndWord acc).length = u.length)
    4 1
    (fun u => ⟨isPairWord_pairWord _ _, by simp⟩)
    (fun u _ acc ⟨hp, hlen⟩ => by
      have hp_eq : pairWord (fstWord acc) (sndWord acc) = acc := by
        simpa only [isPairWord, beq_iff_eq] using hp
      have hacc_len : acc.length = 2 * (fstWord acc).length + (sndWord acc).length + 1 := by
        conv_lhs => rw [← hp_eq]
        exact pairWord_length _ _
      have hbd : acc.length ≤ 4 * (u.length + 1) ^ 1 := by
        rw [Nat.pow_one]; omega
      refine ⟨hbd, ?_⟩
      cases hrem : fstWord acc with
      | nil =>
          have hacc0 : acc = pairWord [] (sndWord acc) := by
            conv_lhs => rw [← hp_eq, hrem]
          rw [hacc0, halveAcc_nil, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord]
          rw [hrem] at hlen
          exact ⟨rfl, hlen⟩
      | cons b0 bs =>
          cases bs with
          | nil =>
              have hacc1 : acc = pairWord [b0] (sndWord acc) := by
                conv_lhs => rw [← hp_eq, hrem]
              rw [hacc1, halveAcc_one, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord]
              rw [hrem] at hlen
              exact ⟨rfl, hlen⟩
          | cons b1 rem' =>
              have hacc2 : acc = pairWord (b0 :: b1 :: rem') (sndWord acc) := by
                conv_lhs => rw [← hp_eq, hrem]
              rw [hacc2, halveAcc_cons2, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord,
                List.length_cons]
              rw [hrem, List.length_cons, List.length_cons] at hlen
              exact ⟨rfl, by omega⟩)
  exact (core_snd_of hloop).of_eq fun u => halveAcc_fold_spec u

/-- Any language `L` decided via exact-length witness `w` (`w.length = x.length + 1`) by a
`CorePolyTimeFn` predicate `ver x w` lies in `InNP`. -/
theorem core_verifier_implies_inNP {L : Word → Bool} (ver : Word → Word → Bool)
    (hver : CorePolyTimeFn (fun p => [ver (fstWord p) (sndWord p)]))
    (hspec : ∀ x : Word, L x = true ↔ ∃ w : Word, w.length = x.length + 1 ∧ ver x w = true) :
    InNP L := by
  let verWord (z : Word) : Word :=
    let half := List.replicate (z.length / 2) true
    [ver (takeUnary half z) (dropUnary half z)]
  have hcore : CorePolyTimeFn verWord :=
    (core_comp hver (core_pair (core_takeUnary core_halve core_id)
      (core_dropUnary core_halve core_id))).of_eq fun z => by
        dsimp only [verWord]; rw [fstWord_pairWord, sndWord_pairWord]
  have hbm : BMPolyTimeFn verWord := (corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore
  have hP : InP (fun z => (verWord z).headD false) := by
    refine bmPolyTimeBool_implies_inP (hbm.of_eq fun z => by dsimp only [verWord]; rfl)
  rcases hP with ⟨V, c, k, hV⟩
  refine ⟨V, 1, 1, c * 3 ^ k, k, fun x => ?_⟩
  rw [hspec x]
  refine exists_congr fun w => ?_
  rw [show 1 * (x.length + 1) ^ 1 = x.length + 1 by ring]
  refine and_congr_right fun hw => ?_
  have hx_len : (x ++ w).length / 2 = x.length := by
    rw [List.length_append, hw]; omega
  have htake : takeUnary (List.replicate ((x ++ w).length / 2) true) (x ++ w) = x := by
    rw [takeUnary_eq, List.length_replicate, hx_len]; exact List.take_left
  have hdrop : dropUnary (List.replicate ((x ++ w).length / 2) true) (x ++ w) = w := by
    rw [dropUnary_eq, List.length_replicate, hx_len]; exact List.drop_left
  have hbd : c * ((x ++ w).length + 2) ^ k ≤ (c * 3 ^ k) * (x.length + 1) ^ k := by
    have hl : (x ++ w).length + 2 ≤ 3 * (x.length + 1) := by
      rw [List.length_append, hw]; omega
    calc c * ((x ++ w).length + 2) ^ k
        ≤ c * (3 * (x.length + 1)) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)
      _ = (c * 3 ^ k) * (x.length + 1) ^ k := by rw [Nat.mul_pow]; ring
  have hsim := hV (x ++ w)
  have hver_eq : (verWord (x ++ w)).headD false = ver x w := by
    dsimp only [verWord]; rw [htake, hdrop]; rfl
  dsimp only at hsim
  rw [hver_eq] at hsim
  constructor
  · intro hv
    rw [hv] at hsim
    have hm := PNP.ClockedAlternationCore.bmEvaluate_mono_fuel hbd hsim
    rw [PNP.ClockedAlternationCore.bmEvaluate_eq_evaluate] at hm
    exact (PNP.UniversalMachineNKt.runBMAccept_eq_evaluate_iff V _ _).mpr hm
  · intro hacc
    have hev2 := (PNP.UniversalMachineNKt.runBMAccept_eq_evaluate_iff V _ _).mp hacc
    have hdone := PNP.ClockedAlternationCore.bmEvaluate_mono_fuel hbd hsim
    rw [PNP.ClockedAlternationCore.bmEvaluate_eq_evaluate, hev2] at hdone
    exact (Option.some.inj hdone).symm

/-- Inner product modulo 2 of two binary words `a` and `x`. -/
def dotBool : Word → Word → Bool
  | [], _ => false
  | _, [] => false
  | a :: as, x :: xs => Bool.xor (a && x) (dotBool as xs)

/-- Single affine `GF(2)` hash row evaluation: `b ⊕ ⟨a, x⟩` where `row = b :: a`. -/
def gf2RowBit (row x : Word) : Bool :=
  Bool.xor (row.headD false) (dotBool row.tail x)

/-- Pairwise-independent `GF(2)` matrix hash of `t` rows of width `d + 1` on `x`. -/
def gf2Hash (d t : Nat) (key x : Word) : Word :=
  match t with
  | 0 => []
  | t' + 1 => gf2RowBit (key.take (d + 1)) x :: gf2Hash d t' (key.drop (d + 1)) x

/-- Length of `gf2Hash d t key x` is always `t`. -/
@[simp] theorem gf2Hash_length (d t : Nat) (key x : Word) :
    (gf2Hash d t key x).length = t := by
  induction t generalizing key with
  | zero => rfl
  | succ t ih => simp [gf2Hash, ih]

/-- `gf2RowBit row x` is uniform over `row ∈ wordsOfLen (d + 1)`. -/
theorem gf2RowBit_count (d : Nat) (x : Word) (c : Bool) :
    ((wordsOfLen (d + 1)).filter fun row => decide (gf2RowBit row x = c)).length = 2 ^ d := by
  conv_lhs => rw [show d + 1 = 1 + d by omega, count_wordsOfLen_add 1 d]
  dsimp only [countPairs]
  rw [show wordsOfLen 1 = [[false], [true]] by rfl]
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Nat.add_zero]
  have hfl : ∀ b : Bool, (wordsOfLen d).filter (fun y => decide (gf2RowBit ([b] ++ y) x = c)) =
      (wordsOfLen d).filter (fun a => decide (Bool.xor b (dotBool a x) = c)) := fun b =>
    List.filter_congr fun a _ => by simp [gf2RowBit]
  have hpart : ∀ (xs : List Word) (p : Word → Bool),
      (xs.filter (fun a => decide (Bool.xor false (p a) = c))).length +
      (xs.filter (fun a => decide (Bool.xor true (p a) = c))).length = xs.length := by
    intro xs p
    induction xs with
    | nil => simp
    | cons a as ih =>
        cases hpa : p a <;> cases c <;>
          simp only [List.filter_cons, hpa, Bool.false_xor, Bool.true_xor, Bool.not_true,
            Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, decide_true, decide_false,
            ↓reduceIte, List.length_cons] at ih ⊢ <;> omega
  rw [hfl false, hfl true, hpart, wordsOfLen_length]

/-- Distinct words `x ≠ y` of equal length `d` satisfy `⟨a, x⟩ = ⟨a, y⟩` on `2 ^ (d - 1)` words
`a ∈ wordsOfLen d`. -/
theorem dotBool_diff_eq_count : ∀ (d : Nat) (x y : Word),
    x.length = d → y.length = d → x ≠ y →
    ((wordsOfLen d).filter fun a => decide (dotBool a x = dotBool a y)).length = 2 ^ (d - 1) := by
  intro d
  induction d with
  | zero =>
      intro x y hx hy hne
      cases x <;> cases y <;> simp at hx hy
      exact absurd rfl hne
  | succ d ih =>
      intro x y hx hy hne
      cases x with
      | nil => simp at hx
      | cons b₁ xs =>
          cases y with
          | nil => simp at hy
          | cons b₂ ys =>
              have hxs : xs.length = d := Nat.succ.inj hx
              have hys : ys.length = d := Nat.succ.inj hy
              conv_lhs => rw [show d + 1 = 1 + d by omega, count_wordsOfLen_add 1 d]
              dsimp only [countPairs]
              rw [show wordsOfLen 1 = [[false], [true]] by rfl]
              simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Nat.add_zero]
              have hfl : ∀ a₀ : Bool,
                  (wordsOfLen d).filter (fun as =>
                    decide (dotBool ([a₀] ++ as) (b₁ :: xs) = dotBool ([a₀] ++ as) (b₂ :: ys))) =
                  (wordsOfLen d).filter (fun as =>
                    decide (Bool.xor (a₀ && b₁) (dotBool as xs) =
                      Bool.xor (a₀ && b₂) (dotBool as ys))) := fun a₀ =>
                List.filter_congr fun as _ => by simp [dotBool]
              rw [hfl false, hfl true]
              have h0 : (wordsOfLen d).filter (fun as =>
                  decide (Bool.xor (false && b₁) (dotBool as xs) =
                    Bool.xor (false && b₂) (dotBool as ys))) =
                  (wordsOfLen d).filter (fun as => decide (dotBool as xs = dotBool as ys)) := by
                refine List.filter_congr fun as _ => by simp
              have h1 : (wordsOfLen d).filter (fun as =>
                  decide (Bool.xor (true && b₁) (dotBool as xs) =
                    Bool.xor (true && b₂) (dotBool as ys))) =
                  (wordsOfLen d).filter (fun as =>
                    decide (Bool.xor b₁ (dotBool as xs) = Bool.xor b₂ (dotBool as ys))) := by
                refine List.filter_congr fun as _ => by simp
              rw [h0, h1]
              by_cases hb : b₁ = b₂
              · subst hb
                have hxsne : xs ≠ ys := fun h => hne (by subst h; rfl)
                have hpos : 1 ≤ d := by
                  rcases Nat.eq_zero_or_pos d with rfl | h
                  · cases xs <;> cases ys <;> simp at hxs hys; exact absurd rfl hxsne
                  · exact h
                have hrec := ih xs ys hxs hys hxsne
                have hsame : ((wordsOfLen d).filter fun a =>
                    decide (Bool.xor b₁ (dotBool a xs) = Bool.xor b₁ (dotBool a ys))).length = 2 ^ (d - 1) := by
                  rw [← hrec]; refine congrArg List.length (List.filter_congr fun a _ => ?_)
                  cases b₁ <;> cases dotBool a xs <;> cases dotBool a ys <;> rfl
                rw [hrec, hsame, show d + 1 - 1 = d by omega, ← Nat.two_mul, ← Nat.pow_succ']; congr 1; omega
              · have hneg : (wordsOfLen d).filter (fun a =>
                    decide (Bool.xor b₁ (dotBool a xs) = Bool.xor b₂ (dotBool a ys))) =
                    (wordsOfLen d).filter fun a => !(decide (dotBool a xs = dotBool a ys)) := by
                  refine List.filter_congr fun a _ => ?_
                  cases b₁ <;> cases b₂ <;> cases dotBool a xs <;> cases dotBool a ys <;> simp at hb ⊢
                have hpart : ∀ (l : List Word) (p : Word → Bool),
                    (l.filter p).length + (l.filter fun a => !p a).length = l.length := by
                  intro l p; induction l with | nil => simp | cons a as iha => cases hp : p a <;> simp [hp] <;> omega
                rw [hneg, hpart, wordsOfLen_length, show d + 1 - 1 = d by omega]

/-- Pairwise evaluation of `gf2RowBit row x = false ∧ gf2RowBit row y = false` for `x ≠ y`
holds on `2 ^ (d - 1)` rows in `wordsOfLen (d + 1)`. -/
theorem gf2RowBit_pair_zero_count (d : Nat) (x y : Word)
    (hx : x.length = d) (hy : y.length = d) (hne : x ≠ y) :
    ((wordsOfLen (d + 1)).filter fun row =>
      decide (gf2RowBit row x = false ∧ gf2RowBit row y = false)).length = 2 ^ (d - 1) := by
  conv_lhs => rw [show d + 1 = 1 + d by omega, count_wordsOfLen_add 1 d]
  dsimp only [countPairs]; rw [show wordsOfLen 1 = [[false], [true]] by rfl]
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Nat.add_zero]
  have hfl : ∀ b : Bool, (wordsOfLen d).filter (fun a =>
      decide (gf2RowBit ([b] ++ a) x = false ∧ gf2RowBit ([b] ++ a) y = false)) =
      (wordsOfLen d).filter (fun a => decide (Bool.xor b (dotBool a x) = false ∧ Bool.xor b (dotBool a y) = false)) :=
    fun b => List.filter_congr fun a _ => by simp [gf2RowBit]
  have hsplit : ((wordsOfLen d).filter fun a =>
      decide (Bool.xor false (dotBool a x) = false ∧ Bool.xor false (dotBool a y) = false)).length +
      ((wordsOfLen d).filter fun a =>
        decide (Bool.xor true (dotBool a x) = false ∧ Bool.xor true (dotBool a y) = false)).length =
      ((wordsOfLen d).filter fun a => decide (dotBool a x = dotBool a y)).length := by
    clear * -
    induction wordsOfLen d with
    | nil => simp
    | cons a as ih =>
        cases h1 : dotBool a x <;> cases h2 : dotBool a y <;> simp [h1, h2] at ih ⊢ <;> omega
  rw [hfl false, hfl true, hsplit]; exact dotBool_diff_eq_count d x y hx hy hne

/-- Collision count `gf2RowBit row x = gf2RowBit row y` for `x ≠ y` in `wordsOfLen (d + 1)` is
`2 ^ d`. -/
theorem gf2RowBit_pair_eq_count (d : Nat) (x y : Word)
    (hx : x.length = d) (hy : y.length = d) (hne : x ≠ y) :
    ((wordsOfLen (d + 1)).filter fun row =>
      decide (gf2RowBit row x = gf2RowBit row y)).length = 2 ^ d := by
  have h1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · cases x <;> cases y <;> simp at hx hy
      exact absurd rfl hne
    · exact h
  conv_lhs => rw [show d + 1 = 1 + d by omega, count_wordsOfLen_add 1 d]
  dsimp only [countPairs]
  rw [show wordsOfLen 1 = [[false], [true]] by rfl]
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Nat.add_zero]
  have heq : ∀ b : Bool, (wordsOfLen d).filter (fun a =>
      decide (gf2RowBit ([b] ++ a) x = gf2RowBit ([b] ++ a) y)) =
      (wordsOfLen d).filter (fun a => decide (dotBool a x = dotBool a y)) := by
    intro b; refine List.filter_congr fun a _ => ?_
    simp only [List.singleton_append, gf2RowBit, List.headD_cons, List.tail_cons]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    cases b <;> simp
  rw [heq false, heq true, dotBool_diff_eq_count d x y hx hy hne, ← Nat.two_mul, ← Nat.pow_succ']
  congr 1; omega

/-- 1-universality of `gf2Hash`: for every `x` and `z` of length `t`, exactly `2 ^ (t * d)`
keys in `wordsOfLen (t * (d + 1))` satisfy `gf2Hash d t key x = z`. -/
theorem gf2Hash_one_universal (d t : Nat) (x z : Word) (hz : z.length = t) :
    ((wordsOfLen (t * (d + 1))).filter fun key => decide (gf2Hash d t key x = z)).length =
      2 ^ (t * d) := by
  induction t generalizing z with
  | zero =>
      cases z with
      | nil => simp [gf2Hash, wordsOfLen]
      | cons _ _ => simp at hz
  | succ t ih =>
      cases z with
      | nil => simp at hz
      | cons c zs =>
          have hzs : zs.length = t := Nat.succ.inj hz
          rw [show (t + 1) * (d + 1) = (d + 1) + t * (d + 1) by ring, count_wordsOfLen_add]
          dsimp only [countPairs]
          have hstep : ∀ row ∈ wordsOfLen (d + 1),
              ((wordsOfLen (t * (d + 1))).filter fun rest =>
                decide (gf2Hash d (t + 1) (row ++ rest) x = c :: zs)).length =
              if gf2RowBit row x = c then 2 ^ (t * d) else 0 := by
            intro row hrow
            have hlen : row.length = d + 1 := (mem_wordsOfLen_iff _ _).mp hrow
            simp only [gf2Hash, List.take_left' hlen, List.drop_left' hlen, List.cons.injEq]
            by_cases hc : gf2RowBit row x = c
            · simp only [hc, true_and, ↓reduceIte]
              exact ih zs hzs
            · simp only [hc, false_and, ↓reduceIte, decide_false]
              simp
          have hmap : ((wordsOfLen (d + 1)).map fun row =>
              ((wordsOfLen (t * (d + 1))).filter fun rest =>
                decide (gf2Hash d (t + 1) (row ++ rest) x = c :: zs)).length).sum =
              ((wordsOfLen (d + 1)).map fun row =>
                if gf2RowBit row x = c then 2 ^ (t * d) else 0).sum :=
            congrArg List.sum (List.map_congr_left hstep)
          have hite : ∀ (xs : List Word) (P : Word → Prop) [DecidablePred P] (v : Nat),
              (xs.map fun w => if P w then v else 0).sum =
                (xs.filter fun w => decide (P w)).length * v := by
            intro xs P _ v; induction xs with
            | nil => simp
            | cons w ws ihw =>
                by_cases hp : P w
                · simp [hp, ihw, Nat.succ_mul]; omega
                · simp [hp, ihw]
          rw [hmap, hite (wordsOfLen (d + 1)) (fun r => gf2RowBit r x = c) (2 ^ (t * d)),
            gf2RowBit_count d x c, ← Nat.pow_add]
          congr 1; ring

/-- Pairwise collision count for `gf2Hash`: for `x ≠ y` of equal length `d`, exactly
`2 ^ (t * d)` keys in `wordsOfLen (t * (d + 1))` satisfy `gf2Hash d t key x = gf2Hash d t key y`. -/
theorem gf2Hash_two_universal (d t : Nat) (x y : Word)
    (hx : x.length = d) (hy : y.length = d) (hne : x ≠ y) :
    ((wordsOfLen (t * (d + 1))).filter fun key =>
      decide (gf2Hash d t key x = gf2Hash d t key y)).length = 2 ^ (t * d) := by
  induction t with
  | zero => simp [gf2Hash, wordsOfLen]
  | succ t ih =>
      rw [show (t + 1) * (d + 1) = (d + 1) + t * (d + 1) by ring, count_wordsOfLen_add]
      dsimp only [countPairs]
      have hstep : ∀ row ∈ wordsOfLen (d + 1),
          ((wordsOfLen (t * (d + 1))).filter fun rest =>
            decide (gf2Hash d (t + 1) (row ++ rest) x = gf2Hash d (t + 1) (row ++ rest) y)).length =
          if gf2RowBit row x = gf2RowBit row y then 2 ^ (t * d) else 0 := by
        intro row hrow
        have hlen : row.length = d + 1 := (mem_wordsOfLen_iff _ _).mp hrow
        simp only [gf2Hash, List.take_left' hlen, List.drop_left' hlen, List.cons.injEq]
        by_cases hc : gf2RowBit row x = gf2RowBit row y
        · simp only [hc, true_and, ↓reduceIte]; exact ih
        · simp only [hc, false_and, ↓reduceIte, decide_false]; simp
      have hmap : ((wordsOfLen (d + 1)).map fun row =>
          ((wordsOfLen (t * (d + 1))).filter fun rest =>
            decide (gf2Hash d (t + 1) (row ++ rest) x = gf2Hash d (t + 1) (row ++ rest) y)).length).sum =
          ((wordsOfLen (d + 1)).map fun row =>
            if gf2RowBit row x = gf2RowBit row y then 2 ^ (t * d) else 0).sum :=
        congrArg List.sum (List.map_congr_left hstep)
      have hite : ∀ (xs : List Word) (P : Word → Prop) [DecidablePred P] (v : Nat),
          (xs.map fun w => if P w then v else 0).sum =
            (xs.filter fun w => decide (P w)).length * v := by
        intro xs P _ v; induction xs with
        | nil => simp
        | cons w ws ihw =>
            by_cases hp : P w
            · simp [hp, ihw, Nat.succ_mul]; omega
            · simp [hp, ihw]
      rw [hmap, hite (wordsOfLen (d + 1)) (fun r => gf2RowBit r x = gf2RowBit r y) (2 ^ (t * d)),
        gf2RowBit_pair_eq_count d x y hx hy hne, ← Nat.pow_add]
      congr 1; ring

/-- Simultaneous zero-image count for `gf2Hash`: for `x ≠ y` of equal length `d`, exactly
`2 ^ (t * (d - 1))` keys in `wordsOfLen (t * (d + 1))` map both `x` and `y` to `0^t`. -/
theorem gf2Hash_zero_pair_universal (d t : Nat) (x y : Word)
    (hx : x.length = d) (hy : y.length = d) (hne : x ≠ y) :
    ((wordsOfLen (t * (d + 1))).filter fun key =>
      decide (gf2Hash d t key x = List.replicate t false ∧
        gf2Hash d t key y = List.replicate t false)).length = 2 ^ (t * (d - 1)) := by
  induction t with
  | zero => simp [gf2Hash, wordsOfLen]
  | succ t ih =>
      rw [show (t + 1) * (d + 1) = (d + 1) + t * (d + 1) by ring, count_wordsOfLen_add]
      dsimp only [countPairs]
      have hstep : ∀ row ∈ wordsOfLen (d + 1),
          ((wordsOfLen (t * (d + 1))).filter fun rest =>
            decide (gf2Hash d (t + 1) (row ++ rest) x = List.replicate (t + 1) false ∧
              gf2Hash d (t + 1) (row ++ rest) y = List.replicate (t + 1) false)).length =
          if gf2RowBit row x = false ∧ gf2RowBit row y = false then 2 ^ (t * (d - 1)) else 0 := by
        intro row hrow
        have hlen : row.length = d + 1 := (mem_wordsOfLen_iff _ _).mp hrow
        simp only [gf2Hash, List.take_left' hlen, List.drop_left' hlen,
          List.replicate_succ, List.cons.injEq]
        by_cases hc : gf2RowBit row x = false ∧ gf2RowBit row y = false
        · simp only [hc.1, hc.2, true_and, ↓reduceIte]
          simpa only [and_assoc] using ih
        · simp only [hc, ↓reduceIte]
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro rest _
          simp only [decide_eq_true_eq]
          intro h
          exact hc ⟨h.1.1, h.2.1⟩
      have hmap : ((wordsOfLen (d + 1)).map fun row =>
          ((wordsOfLen (t * (d + 1))).filter fun rest =>
            decide (gf2Hash d (t + 1) (row ++ rest) x = List.replicate (t + 1) false ∧
              gf2Hash d (t + 1) (row ++ rest) y = List.replicate (t + 1) false)).length).sum =
          ((wordsOfLen (d + 1)).map fun row =>
            if gf2RowBit row x = false ∧ gf2RowBit row y = false then 2 ^ (t * (d - 1)) else 0).sum :=
        congrArg List.sum (List.map_congr_left hstep)
      have hite : ∀ (xs : List Word) (P : Word → Prop) [DecidablePred P] (v : Nat),
          (xs.map fun w => if P w then v else 0).sum =
            (xs.filter fun w => decide (P w)).length * v := by
        intro xs P _ v; induction xs with
        | nil => simp
        | cons w ws ihw =>
            by_cases hp : P w
            · simp [hp, ihw, Nat.succ_mul]; omega
            · simp [hp, ihw]
      rw [hmap, hite (wordsOfLen (d + 1)) (fun r => gf2RowBit r x = false ∧ gf2RowBit r y = false)
        (2 ^ (t * (d - 1))), gf2RowBit_pair_zero_count d x y hx hy hne, ← Nat.pow_add]
      congr 1; ring

/-- Discrete Cauchy–Schwarz inequality over finite lists of integers:
`(∑ x ∈ xs, |f x|) ^ 2 ≤ xs.length * ∑ x ∈ xs, (f x) ^ 2`. -/
theorem int_cauchy_schwarz_sq {α : Type} (xs : List α) (f : α → Int) :
    ((xs.map fun x => (Int.natAbs (f x) : Int)).sum) ^ 2 ≤
      (xs.length : Int) * (xs.map fun x => (f x) ^ 2).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hsq : (Int.natAbs (f x) : Int) ^ 2 = (f x) ^ 2 := Int.natAbs_sq (f x)
      set a : Int := (Int.natAbs (f x) : Int)
      set S : Int := (xs.map fun y => (Int.natAbs (f y) : Int)).sum
      set Q : Int := (xs.map fun y => (f y) ^ 2).sum
      set n : Int := (xs.length : Int)
      cases hxs : xs with
      | nil =>
          have hS0 : S = 0 := by simp [S, hxs]
          have hQ0 : Q = 0 := by simp [Q, hxs]
          have hn0 : n = 0 := by simp [n, hxs]
          rw [hS0, hQ0, hn0]
          simp only [add_zero, zero_add, one_mul, hsq]
          exact le_rfl
      | cons _ _ =>
          have hn_pos : 0 < n := by simp [n, hxs]
          have h1n : (0 : Int) ≤ n - 1 := by omega
          have hih : 0 ≤ n * Q - S ^ 2 := by linarith [ih]
          have hmul : n * ((a + S) ^ 2) ≤ n * ((n + 1) * ((f x) ^ 2 + Q)) := by
            rw [← hsq]
            nlinarith [sq_nonneg (n * a - S), mul_nonneg h1n (sq_nonneg S),
              mul_nonneg (le_of_lt hn_pos) hih]
          exact le_of_mul_le_mul_left hmul hn_pos

/-- Number of elements `x ∈ S` mapping to `z` under `gf2Hash d t key`. -/
def hashCount (d t : Nat) (S : List Word) (key z : Word) : Nat :=
  (S.filter fun x => decide (gf2Hash d t key x = z)).length

/-- Fubini swap for nested natural-number list sums. -/
theorem fw_sum_comm {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map fun x => (ys.map fun y => f x y).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with | nil => simp | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, ← fw_sum_map_add]

/-- Coerce a natural-number list sum into `Int`. -/
theorem fw_sum_cast {α : Type} (xs : List α) (f : α → Nat) :
    (xs.map fun x => (f x : Int)).sum = ((xs.map f).sum : Int) := by
  induction xs with | nil => simp | cons x xs ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]

/-- Indicator sum of a single element `a ∈ xs` over a `Nodup` list is `1`. -/
theorem fw_sum_indicator_eq {α : Type} [DecidableEq α] (xs : List α) (a : α)
    (hNodup : xs.Nodup) (hMem : a ∈ xs) :
    (xs.map fun x => if x = a then 1 else 0).sum = 1 := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
      rw [List.nodup_cons] at hNodup; simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hMem with hxa | hmem'
      · subst hxa
        have h0 : (xs.map fun y => if y = a then 1 else 0) = xs.map fun _ => 0 :=
          List.map_congr_left fun y hy => by simp [show y ≠ a from fun heq => hNodup.1 (heq ▸ hy)]
        simp only [ite_true]; rw [h0, fw_sum_map_const, Nat.mul_zero]
      · simp [show x ≠ a from fun heq => hNodup.1 (heq ▸ hmem'), ih hNodup.2 hmem']

/-- Filtered list length as an indicator `0`/`1` sum. -/
theorem fw_filter_len_eq_sum {α : Type} (xs : List α) (P : α → Prop) [DecidablePred P] :
    (xs.filter fun x => decide (P x)).length = (xs.map fun x => if P x then 1 else 0).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => by_cases h : P x <;> simp [h, ih]; omega

private theorem fw_filter_len_sq {α : Type} (xs : List α) (P : α → Prop) [DecidablePred P] :
    ((xs.filter fun x => decide (P x)).length) ^ 2 =
      (xs.map fun x => (xs.map fun x' => if P x ∧ P x' then 1 else 0).sum).sum := by
  rw [Nat.pow_two, fw_filter_len_eq_sum]
  set s := (xs.map fun x => if P x then 1 else 0).sum
  calc s * s = (xs.map fun x => s * (if P x then 1 else 0)).sum := by
        rw [Nat.mul_comm, fw_mul_sum]
    _ = (xs.map fun x => (xs.map fun x' => if P x ∧ P x' then 1 else 0).sum).sum := by
        refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
        by_cases hx : P x
        · simp [hx, s]
        · simp [hx]

/-- Total hash-count sum over keys and targets: `∑_{k, z} hashCount d t S k z = 2^(t*(d+1)) * |S|`. -/
theorem hashCount_sum (d t : Nat) (S : List Word) :
    ((wordsOfLen (t * (d + 1))).map fun key =>
      ((wordsOfLen t).map fun z => hashCount d t S key z).sum).sum =
      2 ^ (t * (d + 1)) * S.length := by
  have hrow : ∀ key : Word, ((wordsOfLen t).map fun z => hashCount d t S key z).sum = S.length := by
    intro key
    dsimp only [hashCount]
    have hm : ((wordsOfLen t).map fun z => (S.filter fun x => decide (gf2Hash d t key x = z)).length).sum =
        ((wordsOfLen t).map fun z => (S.map fun x => if gf2Hash d t key x = z then 1 else 0).sum).sum := by
      refine congrArg List.sum (List.map_congr_left fun z _ => fw_filter_len_eq_sum S _)
    rw [hm, fw_sum_comm]
    have h1 : ∀ x ∈ S, ((wordsOfLen t).map fun z => if gf2Hash d t key x = z then 1 else 0).sum = 1 := by
      intro x _
      have hmem : gf2Hash d t key x ∈ wordsOfLen t :=
        (mem_wordsOfLen_iff t _).mpr (gf2Hash_length d t key x)
      calc ((wordsOfLen t).map fun z => if gf2Hash d t key x = z then 1 else 0).sum
          = ((wordsOfLen t).map fun z => if z = gf2Hash d t key x then 1 else 0).sum := by
              refine congrArg List.sum (List.map_congr_left fun z _ => ?_)
              by_cases h : z = gf2Hash d t key x <;> simp [h, eq_comm]
        _ = 1 := fw_sum_indicator_eq (wordsOfLen t) _ (wordsOfLen_nodup t) hmem
    have hS : (S.map fun x => ((wordsOfLen t).map fun z =>
        if gf2Hash d t key x = z then 1 else 0).sum).sum = (S.map fun _ => 1).sum :=
      congrArg List.sum (List.map_congr_left h1)
    rw [hS, fw_sum_map_const, Nat.mul_one]
  have hmap : ((wordsOfLen (t * (d + 1))).map fun key =>
      ((wordsOfLen t).map fun z => hashCount d t S key z).sum).sum =
      ((wordsOfLen (t * (d + 1))).map fun _ => S.length).sum :=
    congrArg List.sum (List.map_congr_left fun k _ => hrow k)
  rw [hmap, fw_sum_map_const, wordsOfLen_length]

/-- Exact collision-square identity for pairwise-independent `GF(2)` hashing:
`∑_{k, z} hashCount^2 = |S| * 2^(t*(d+1)) + |S| * (|S| - 1) * 2^(t*d)`. -/
theorem hashCount_sq_sum (d t : Nat) (S : List Word)
    (hNodup : S.Nodup) (hLen : ∀ x ∈ S, x.length = d) :
    ((wordsOfLen (t * (d + 1))).map fun key =>
      ((wordsOfLen t).map fun z => (hashCount d t S key z) ^ 2).sum).sum =
      S.length * 2 ^ (t * (d + 1)) + S.length * (S.length - 1) * 2 ^ (t * d) := by
  have hrow : ∀ key : Word, ((wordsOfLen t).map fun z => (hashCount d t S key z) ^ 2).sum =
      (S.map fun x => (S.map fun x' => if gf2Hash d t key x = gf2Hash d t key x' then 1 else 0).sum).sum := by
    intro key; dsimp only [hashCount]
    have heq1 : ((wordsOfLen t).map fun z => ((S.filter fun x => decide (gf2Hash d t key x = z)).length) ^ 2).sum =
        ((wordsOfLen t).map fun z => (S.map fun x => (S.map fun x' =>
          if gf2Hash d t key x = z ∧ gf2Hash d t key x' = z then 1 else 0).sum).sum).sum :=
      congrArg List.sum (List.map_congr_left fun z _ => fw_filter_len_sq S _)
    rw [heq1, fw_sum_comm]; refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    rw [fw_sum_comm]; refine congrArg List.sum (List.map_congr_left fun x' _ => ?_)
    by_cases hxx : gf2Hash d t key x = gf2Hash d t key x'
    · simp only [hxx, ↓reduceIte]
      have hmem : gf2Hash d t key x' ∈ wordsOfLen t := (mem_wordsOfLen_iff t _).mpr (gf2Hash_length d t key x')
      calc ((wordsOfLen t).map fun z => if gf2Hash d t key x' = z ∧ gf2Hash d t key x' = z then 1 else 0).sum
          = ((wordsOfLen t).map fun z => if z = gf2Hash d t key x' then 1 else 0).sum :=
              congrArg List.sum (List.map_congr_left fun z _ => by
                by_cases hz : z = gf2Hash d t key x' <;> simp [hz, eq_comm])
        _ = 1 := fw_sum_indicator_eq (wordsOfLen t) _ (wordsOfLen_nodup t) hmem
    · simp only [hxx, ↓reduceIte]
      have h0 : ((wordsOfLen t).map fun z => if gf2Hash d t key x = z ∧ gf2Hash d t key x' = z then 1 else 0) =
          (wordsOfLen t).map fun _ => 0 :=
        List.map_congr_left fun z _ => by
          simp [show ¬(gf2Hash d t key x = z ∧ gf2Hash d t key x' = z) from fun ⟨h1, h2⟩ => hxx (h1.trans h2.symm)]
      rw [h0, fw_sum_map_const, Nat.mul_zero]
  rw [congrArg List.sum (List.map_congr_left fun k _ => hrow k), fw_sum_comm]
  have hinner : ((S.map fun x => ((wordsOfLen (t * (d + 1))).map fun key =>
      (S.map fun x' => if gf2Hash d t key x = gf2Hash d t key x' then 1 else 0).sum).sum).sum) =
      (S.map fun x => (S.map fun x' => if x = x' then 2 ^ (t * (d + 1)) else 2 ^ (t * d)).sum).sum := by
    refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    rw [fw_sum_comm]; refine congrArg List.sum (List.map_congr_left fun x' hx' => ?_)
    rw [← fw_filter_len_eq_sum]
    by_cases heq : x = x'
    · subst heq
      have hfull : (wordsOfLen (t * (d + 1))).filter
          (fun k => decide (gf2Hash d t k x = gf2Hash d t k x)) = wordsOfLen (t * (d + 1)) := by
        rw [List.filter_eq_self]; intro k _; simp
      rw [hfull, wordsOfLen_length]; simp
    · simp only [heq, ↓reduceIte]; exact gf2Hash_two_universal d t x x' (hLen x hx) (hLen x' hx') heq
  rw [hinner]
  have hdiag : ∀ x ∈ S, (S.map fun x' => if x = x' then 2 ^ (t * (d + 1)) else 2 ^ (t * d)).sum =
      2 ^ (t * (d + 1)) + (S.length - 1) * 2 ^ (t * d) := by
    intro x hx
    have hsplit : ∀ (xs : List Word), xs.Nodup → x ∈ xs →
        (xs.map fun x' => if x = x' then 2 ^ (t * (d + 1)) else 2 ^ (t * d)).sum =
        2 ^ (t * (d + 1)) + (xs.length - 1) * 2 ^ (t * d) := by
      intro xs hnd hm; induction xs with
      | nil => contradiction
      | cons y ys ih =>
          rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.sum_cons, List.length_cons]
          rcases List.mem_cons.mp hm with rfl | hm'
          · have hconst : (ys.map fun x' => if x = x' then 2 ^ (t * (d + 1)) else 2 ^ (t * d)) =
                ys.map fun _ => 2 ^ (t * d) :=
              List.map_congr_left fun z hz => by simp [show x ≠ z from fun h => hnd.1 (h ▸ hz)]
            simp only [ite_true, hconst, fw_sum_map_const, Nat.add_sub_cancel]
          · have hne : x ≠ y := fun h => hnd.1 (h ▸ hm')
            have h1 : 1 ≤ ys.length := List.length_pos_iff_exists_mem.mpr ⟨x, hm'⟩
            simp only [hne, ↓reduceIte, ih hnd.2 hm']
            have hsub : ys.length = (ys.length - 1) + 1 := by omega
            conv_rhs => rw [Nat.add_sub_cancel, hsub, Nat.succ_mul]
            omega
    exact hsplit S hNodup hx
  have hf := congrArg List.sum (List.map_congr_left hdiag)
  rw [hf, fw_sum_map_const, Nat.mul_add, Nat.mul_assoc]

private theorem int_sum_sq_linear {α : Type} (xs : List α) (A B : Int) (f : α → Int) :
    (xs.map fun x => (A * f x - B) ^ 2).sum =
      A ^ 2 * (xs.map fun x => (f x) ^ 2).sum - 2 * A * B * (xs.map f).sum +
        (xs.length : Int) * B ^ 2 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
      ring

/-- Variance bound on `GF(2)` hash bucket deviations over `(key, z)`. -/
theorem gf2Hash_l2_variance_bound (d t : Nat) (S : List Word)
    (hNodup : S.Nodup) (hLen : ∀ x ∈ S, x.length = d) :
    let K := wordsOfLen (t * (d + 1)); let Z := wordsOfLen t
    let pairs := K.flatMap fun key => Z.map fun z => (key, z)
    let M : Int := (2 ^ (t * (d + 1)) * 2 ^ t : Nat)
    (pairs.length : Int) = M ∧
      (pairs.map fun p => ((2 ^ t : Int) * (hashCount d t S p.1 p.2 : Int) -
        (S.length : Int)) ^ 2).sum ≤ M * (2 ^ t : Int) * (S.length : Int) := by
  intro K Z pairs M
  have hplen : (pairs.length : Int) = M := by
    have hfl : pairs.length = K.length * Z.length := by
      dsimp only [pairs]; clear * -
      induction K with
      | nil => simp
      | cons _ _ ih =>
          rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
            Nat.succ_mul, Nat.add_comm]
    have hl : pairs.length = 2 ^ (t * (d + 1)) * 2 ^ t := by rw [hfl, wordsOfLen_length, wordsOfLen_length]
    dsimp only [M]; exact_mod_cast hl
  have hflatNat : ∀ (g : Word × Word → Nat),
      (pairs.map g).sum = (K.map fun key => (Z.map fun z => g (key, z)).sum).sum := by
    intro g; dsimp only [pairs]; clear * -
    induction K with
    | nil => simp
    | cons _ _ ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append,
          List.map_map, Function.comp_def, ih, List.map_cons, List.sum_cons]
  have hsum1 : (pairs.map fun p => (hashCount d t S p.1 p.2 : Int)).sum =
      ((2 ^ (t * (d + 1)) * S.length : Nat) : Int) := by
    rw [fw_sum_cast pairs (fun p => hashCount d t S p.1 p.2), hflatNat]
    dsimp only [K, Z]; exact_mod_cast hashCount_sum d t S
  have hsum2 : (pairs.map fun p => (hashCount d t S p.1 p.2 : Int) ^ 2).sum =
      ((S.length * 2 ^ (t * (d + 1)) + S.length * (S.length - 1) * 2 ^ (t * d) : Nat) : Int) := by
    have hnat : (pairs.map fun p => hashCount d t S p.1 p.2 ^ 2).sum =
        S.length * 2 ^ (t * (d + 1)) + S.length * (S.length - 1) * 2 ^ (t * d) := by
      rw [hflatNat]; dsimp only [K, Z]; exact hashCount_sq_sum d t S hNodup hLen
    simpa only [Nat.cast_pow] using (by rw [fw_sum_cast]; exact_mod_cast hnat :
      (pairs.map fun p => ((hashCount d t S p.1 p.2 ^ 2 : Nat) : Int)).sum = _)
  refine ⟨hplen, ?_⟩
  rw [int_sum_sq_linear, hsum1, hsum2, hplen]
  set sI : Int := (S.length : Int); set p2t : Int := (2 ^ t : Int)
  set ptd : Int := (2 ^ (t * d) : Int); set pt1 : Int := (2 ^ (t * (d + 1)) : Int)
  have hpt1_eq : pt1 = p2t * ptd := by
    have h : 2 ^ (t * (d + 1)) = 2 ^ t * 2 ^ (t * d) := by rw [← Nat.pow_add]; congr 1; ring
    dsimp only [pt1, p2t, ptd]; exact_mod_cast h
  have hM_eq : M = pt1 * p2t := by dsimp only [M, pt1, p2t]; push_cast; rfl
  have hsub : ((S.length * (S.length - 1) : Nat) : Int) ≤ sI * sI := by
    dsimp only [sI]; exact_mod_cast Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hptd_pos : 0 ≤ ptd := by dsimp only [ptd]; positivity
  have hterm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsub hptd_pos) (sq_nonneg p2t)
  rw [hM_eq]; push_cast
  calc p2t ^ 2 * (sI * pt1 + ((S.length * (S.length - 1) : Nat) : Int) * ptd) -
        2 * p2t * sI * (pt1 * sI) + pt1 * p2t * sI ^ 2
      = p2t ^ 2 * (sI * pt1) + p2t ^ 2 * (((S.length * (S.length - 1) : Nat) : Int) * ptd) -
          2 * p2t * sI * (pt1 * sI) + pt1 * p2t * sI ^ 2 := by ring
    _ ≤ p2t ^ 2 * (sI * pt1) + p2t ^ 2 * (sI * sI * ptd) -
          2 * p2t * sI * (pt1 * sI) + pt1 * p2t * sI ^ 2 := by linarith [hterm]
    _ = pt1 * p2t * p2t * sI := by rw [hpt1_eq]; ring

/-- Discrete Leftover Hash Lemma (`L₁` distance to uniform over `(key, z)`). -/
theorem leftover_hash_l1_bound (d t : Nat) (S : List Word)
    (hNodup : S.Nodup) (hLen : ∀ x ∈ S, x.length = d) :
    let K := wordsOfLen (t * (d + 1)); let Z := wordsOfLen t
    let pairs := K.flatMap fun key => Z.map fun z => (key, z)
    let M : Int := (2 ^ (t * (d + 1)) * 2 ^ t : Nat)
    ((pairs.map fun p => (Int.natAbs ((2 ^ t * hashCount d t S p.1 p.2 : Int) -
        (S.length : Int)) : Int)).sum) ^ 2 ≤ M ^ 2 * (2 ^ t : Int) * (S.length : Int) := by
  intro K Z pairs M
  obtain ⟨hplen, hvar⟩ := gf2Hash_l2_variance_bound d t S hNodup hLen
  have hcs := int_cauchy_schwarz_sq pairs (fun p => (2 ^ t * hashCount d t S p.1 p.2 : Int) - (S.length : Int))
  rw [hplen] at hcs
  have hM0 : 0 ≤ M := by dsimp only [M]; positivity
  calc ((pairs.map fun p => (Int.natAbs ((2 ^ t * hashCount d t S p.1 p.2 : Int) - (S.length : Int)) : Int)).sum) ^ 2
      ≤ M * (pairs.map fun p => ((2 ^ t : Int) * (hashCount d t S p.1 p.2 : Int) - (S.length : Int)) ^ 2).sum := hcs
    _ ≤ M * (M * (2 ^ t : Int) * (S.length : Int)) := mul_le_mul_of_nonneg_left hvar hM0
    _ = M ^ 2 * (2 ^ t : Int) * (S.length : Int) := by ring

/-! ## Section 5: Impagliazzo–Levin (1990) Reduction `ExistsOWF → DistNP ⊈ HeurBPP` -/

/-- Big-endian natural value of a binary word (`w.headD` is most significant bit). -/
def wordToNat (w : Word) : Nat :=
  w.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0

/-- Canonical `k`-bit big-endian binary representation of `m` (modulo `2 ^ k`). -/
def natToWord : Nat → Nat → Word
  | 0, _ => []
  | k + 1, m => natToWord k (m / 2) ++ [decide (m % 2 = 1)]

/-- `natToWord k m` has length `k`. -/
theorem natToWord_length (k m : Nat) : (natToWord k m).length = k := by
  induction k generalizing m with | zero => rfl | succ k ih => simp [natToWord, ih]

/-- Appending one bit doubles `wordToNat w` and adds the bit. -/
theorem wordToNat_append_bit (w : Word) (b : Bool) :
    wordToNat (w ++ [b]) = 2 * wordToNat w + if b then 1 else 0 := by
  simp [wordToNat, List.foldl_append]

/-- Every `w : Word` satisfies `wordToNat w < 2 ^ w.length`. -/
theorem wordToNat_lt_pow (w : Word) : wordToNat w < 2 ^ w.length := by
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton w b ih =>
      rw [wordToNat_append_bit, List.length_append, List.length_singleton, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- `wordToNat (natToWord k m) = m` whenever `m < 2 ^ k`. -/
theorem wordToNat_natToWord (k m : Nat) (hm : m < 2 ^ k) :
    wordToNat (natToWord k m) = m := by
  induction k generalizing m with
  | zero => simp at hm; simp [natToWord, wordToNat, hm]
  | succ k ih =>
      rw [natToWord, wordToNat_append_bit, ih (m / 2) (by rw [Nat.pow_succ] at hm; omega)]
      by_cases h : m % 2 = 1 <;> simp [h] <;> omega

/-- `(w.drop i).headD false = w.getD i false`. -/
theorem drop_headD_eq_getD (w : Word) (i : Nat) :
    (w.drop i).headD false = w.getD i false := by
  induction w generalizing i with | nil => simp | cons _ _ ih => cases i with | zero => simp | succ i => exact ih i

/-- Polynomial output length bound uplifted to an exponent `K ≥ w.deg`. -/
theorem corePolyWitness_len_pow {f : Word → Word}
    (w : HeytingFPBinaryBridge.CorePolyWitness f) {K : Nat} (hK : w.deg ≤ K) (u : Word) :
    (f u).length ≤ w.coeff * (u.length + 1) ^ K :=
  (w.len_le u).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hK))

/-- Step-invariant closure over `n`-iteration `List.range` folds. -/
theorem range_foldl_inv (Inv : Nat → Word → Prop) (step : Word → Word) (init : Word) (n : Nat)
    (h0 : Inv 0 init) (hs : ∀ k st, k < n → Inv k st → Inv (k + 1) (step st)) :
    Inv n ((List.range n).foldl (fun st _ => step st) init) := by
  have h : ∀ k ≤ n, Inv k ((List.range k).foldl (fun st _ => step st) init) := by
    intro k hk; induction k with
    | zero => exact h0
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact hs k _ hk (ih (Nat.le_of_lt hk))
  exact h n le_rfl

/-- `CorePolyTimeFn` closure for unary encoding `(f u).length` of `true`. -/
theorem core_unaryId {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => List.replicate (f u).length true) :=
  (core_tailW_of (core_unaryPolyPlusOne 1 1 hf)).of_eq fun u => by simp

/-- `CorePolyTimeFn` closure for `List.replicate (f u).length false`. -/
theorem core_zeroRep {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => List.replicate (f u).length false) := by
  rcases hf with ⟨wf⟩; have hf' : CorePolyTimeFn f := ⟨wf⟩
  have hstep_inv : ∀ u k st, k < (f u).length →
      (k ≤ (f u).length ∧ st = List.replicate k false) →
      (k + 1 ≤ (f u).length ∧ false :: st = List.replicate (k + 1) false) :=
    fun _ _ _ hlt ⟨_, hk⟩ => ⟨hlt, by rw [hk, List.replicate_succ]⟩
  have hfold := core_boundedIndexFold (stepFn := fun _ _ st => false :: st) hf' (core_const [])
    (core_consBit_of (core_snd_of core_snd) false)
    (fun u k st => k ≤ (f u).length ∧ st = List.replicate k false) (wf.coeff + 1) (wf.deg + 1)
    (fun _ => ⟨Nat.zero_le _, rfl⟩) hstep_inv
    (fun u _ st ⟨hle, h⟩ => by
      have hfl := corePolyWitness_len_pow wf (Nat.le_add_right _ 1) u
      have h1 : 1 ≤ (u.length + 1) ^ (wf.deg + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hst : st.length ≤ wf.coeff * (u.length + 1) ^ (wf.deg + 1) := by
        rw [h, List.length_replicate]; exact hle.trans hfl
      nlinarith)
  exact hfold.of_eq fun u =>
    (range_foldl_inv (fun k st => k ≤ (f u).length ∧ st = List.replicate k false)
      (fun st => false :: st) [] (f u).length ⟨Nat.zero_le _, rfl⟩ (hstep_inv u)).2

/-- `CorePolyTimeFn` closure for unary `Nat.log2 (f u).length`. -/
theorem core_log2 {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => List.replicate (Nat.log2 (f u).length) true) := by
  rcases hf with ⟨wf⟩; have hf' : CorePolyTimeFn f := ⟨wf⟩
  let stepFn (acc : Word) : Word :=
    if (fstWord acc).tail.isEmpty then acc
    else pairWord (List.replicate ((fstWord acc).length / 2) true) (true :: sndWord acc)
  have hstep : CorePolyTimeFn (fun p => stepFn (sndWord (sndWord p))) := by
    have hacc := core_snd_of core_snd; have hrem := core_fst_of hacc
    exact (core_iteBool (core_isNil_of (core_tailW_of hrem)) hacc
      (core_pair (core_comp core_halve hrem) (core_consBit_of (core_snd_of hacc) true))).of_eq fun _ => rfl
  let Inv (u : Word) (k : Nat) (st : Word) : Prop :=
    ∃ r m, st = pairWord (List.replicate r true) (List.replicate m true) ∧
      r ≤ (f u).length ∧ (r + k ≤ (f u).length ∨ r ≤ 1) ∧
      (r ≤ 1 → m = Nat.log2 (f u).length) ∧ (2 ≤ r → m + Nat.log2 r = Nat.log2 (f u).length)
  have hinv0 : ∀ u, Inv u 0 (pairWord (List.replicate (f u).length true) []) := fun u =>
    ⟨(f u).length, 0, rfl, le_rfl, Or.inl (by omega),
      fun hr => by rw [Nat.log2_def]; simp [hr], fun _ => Nat.zero_add _⟩
  have hstep_inv : ∀ u k st, k < (f u).length → Inv u k st → Inv u (k + 1) (stepFn st) := by
    intro u k st hk ⟨r, m, hst, hrle, hstepR, hdone, hrec⟩
    dsimp only [stepFn]; rw [hst, fstWord_pairWord, sndWord_pairWord]
    cases r with
    | zero =>
        simp only [List.replicate_zero, List.tail_nil, List.isEmpty_nil, ↓reduceIte]
        exact ⟨0, m, rfl, Nat.zero_le _, Or.inr (by omega), hdone, by omega⟩
    | succ r' =>
        cases r' with
        | zero =>
            simp only [List.replicate_succ, List.replicate_zero, List.tail_cons, List.isEmpty_nil, ↓reduceIte]
            exact ⟨1, m, rfl, hrle, Or.inr (by omega), hdone, by omega⟩
        | succ r'' =>
            simp only [List.replicate_succ, List.tail_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            have hlen : (true :: true :: List.replicate r'' true).length = r'' + 1 + 1 := by
              simp [List.length_replicate]
            have hstepR' : (r'' + 1 + 1) / 2 + (k + 1) ≤ (f u).length := by rcases hstepR with h1 | h2 <;> omega
            refine ⟨(r'' + 1 + 1) / 2, m + 1, ?_, by omega, Or.inl hstepR', ?_, ?_⟩
            · rw [hlen, List.replicate_succ (n := m)]
            · intro hd; have hr2 := hrec (by omega)
              have hlog2 : Nat.log2 (r'' + 1 + 1) = 1 := by
                rcases show r'' = 0 ∨ r'' = 1 by omega with rfl | rfl <;> decide
              rw [hlog2] at hr2; omega
            · intro hd; have hr2 := hrec (by omega)
              have hlog : Nat.log2 (r'' + 1 + 1) = Nat.log2 ((r'' + 1 + 1) / 2) + 1 := by
                rw [Nat.log2_def]; simp only [show 2 ≤ r'' + 1 + 1 by omega, ↓reduceIte]
              rw [hlog] at hr2; omega
  have hfold := core_boundedIndexFold (stepFn := fun _ _ st => stepFn st)
    hf' (core_pair (core_unaryId hf') (core_const [])) hstep Inv (3 * wf.coeff + 2) (wf.deg + 1) hinv0 hstep_inv
    (fun u _ st ⟨r, m, hst, hrl, _, hdone, hrec⟩ => by
      have h1 : 1 ≤ (u.length + 1) ^ (wf.deg + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hml : m ≤ Nat.log2 (f u).length := by
        by_cases hr1 : r ≤ 1
        · rw [hdone hr1]
        · have := hrec (by omega); omega
      have hlogle : Nat.log2 (f u).length ≤ (f u).length := Nat.log2_le_self _
      have hfl := corePolyWitness_len_pow wf (Nat.le_add_right _ 1) u
      rw [hst, pairWord_length, List.length_replicate, List.length_replicate]; nlinarith)
  refine (core_snd_of hfold).of_eq fun u => ?_
  rcases range_foldl_inv (Inv u) stepFn (pairWord (List.replicate (f u).length true) [])
    (f u).length (hinv0 u) (hstep_inv u) with ⟨r, m, hst, _, hstepR, hdone, _⟩
  have hr1 : r ≤ 1 := by rcases hstepR with h | h <;> omega
  rw [hst, sndWord_pairWord, hdone hr1]

/-- `CorePolyTimeFn` closure for converting `O(log n)`-bit words `wFn` into unary `wordToNat`. -/
theorem core_wordToNatBounded {wFn nFn : Word → Word}
    (hw : CorePolyTimeFn wFn) (hn : CorePolyTimeFn nFn)
    (hle : ∀ u, wordToNat (wFn u) ≤ 2 * (nFn u).length + 2) :
    CorePolyTimeFn (fun u => List.replicate (wordToNat (wFn u)) true) := by
  rcases hw with ⟨ww⟩; rcases hn with ⟨wn⟩
  have hw' : CorePolyTimeFn wFn := ⟨ww⟩; have hn' : CorePolyTimeFn nFn := ⟨wn⟩
  let capFn (u : Word) : Word := List.replicate (2 * (nFn u).length + 2) true
  have hcap : CorePolyTimeFn capFn := by
    have h1 := core_unaryId hn'
    exact (core_append (core_append h1 h1) (core_const [true, true])).of_eq fun u => by
      dsimp only [capFn]; rw [show [true, true] = List.replicate 2 true from rfl, ← List.replicate_add,
        ← List.replicate_add]; congr 1; omega
  let stepFn (u st : Word) : Word :=
    let rem := fstWord st; let acc := sndWord st
    if rem.isEmpty then st
    else let acc' := if rem.headD false then acc ++ acc ++ [true] else acc ++ acc
      if unaryLe acc' (capFn u) then pairWord rem.tail acc' else st
  have hstep : CorePolyTimeFn (fun p => stepFn (fstWord p) (sndWord (sndWord p))) := by
    have hu := core_fst; have hst := core_snd_of core_snd
    have hrem := core_fst_of hst; have hacc := core_snd_of hst; have hdbl := core_append hacc hacc
    have hacc' := core_iteBool (headBit_core_bool hrem) (core_append hdbl (core_const [true])) hdbl
    exact (core_iteBool (core_isNil_of hrem) hst
      (core_iteBool (core_unaryLe hacc' (core_comp hcap hu)) (core_pair (core_tailW_of hrem) hacc') hst)).of_eq
      fun _ => rfl
  let Inv (u : Word) (k : Nat) (st : Word) : Prop :=
    ∃ rem acc, st = pairWord rem acc ∧ rem = (wFn u).drop k ∧
      acc = List.replicate (wordToNat ((wFn u).take k)) true ∧ acc.length ≤ 2 * (nFn u).length + 2
  have hstep_inv : ∀ u k st, k < (wFn u).length → Inv u k st → Inv u (k + 1) (stepFn u st) := by
    intro u k st hk ⟨rem, acc, hst, hrem, hacc, _⟩; let w := wFn u
    have hmem : rem = w[k] :: w.drop (k + 1) := by rw [hrem]; exact List.drop_eq_getElem_cons hk
    have htake : w.take (k + 1) = w.take k ++ [w[k]] := List.take_succ_eq_append_getElem hk
    have hwn_le : wordToNat (w.take (k + 1)) ≤ 2 * (nFn u).length + 2 := by
      have hsub : ∀ xs ys : Word, wordToNat xs ≤ wordToNat (xs ++ ys) := by
        intro xs ys; induction ys using List.reverseRecOn with
        | nil => simp | append_singleton ys b ih => rw [← List.append_assoc, wordToNat_append_bit]; omega
      calc wordToNat (w.take (k + 1)) ≤ wordToNat (w.take (k + 1) ++ w.drop (k + 1)) := hsub _ _
        _ = wordToNat w := by rw [List.take_append_drop]
        _ ≤ 2 * (nFn u).length + 2 := hle u
    have hacc'_eq : (if w[k] then acc ++ acc ++ [true] else acc ++ acc) =
        List.replicate (wordToNat (w.take (k + 1))) true := by
      rw [hacc, htake, wordToNat_append_bit]; cases w[k]
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [show 2 * wordToNat (w.take k) = wordToNat (w.take k) + wordToNat (w.take k) by omega, List.replicate_add]
      · simp only [↓reduceIte]; rw [List.replicate_succ',
          show 2 * wordToNat (w.take k) = wordToNat (w.take k) + wordToNat (w.take k) by omega, List.replicate_add]
    have hle_cap : unaryLe (if w[k] then acc ++ acc ++ [true] else acc ++ acc) (capFn u) = true := by
      rw [unaryLe_eq, hacc'_eq, List.length_replicate, List.length_replicate]; exact decide_eq_true hwn_le
    have hif : unaryLe (if (w[k] :: w.drop (k + 1)).headD false then acc ++ acc ++ [true] else acc ++ acc)
        (capFn u) = true := by
      cases hwk : w[k]
      · simp only [List.headD_cons, hwk, Bool.false_eq_true, ↓reduceIte] at hle_cap ⊢; exact hle_cap
      · simp only [List.headD_cons, hwk, ↓reduceIte] at hle_cap ⊢; exact hle_cap
    have hacc'' : (if (w[k] :: w.drop (k + 1)).headD false then acc ++ acc ++ [true] else acc ++ acc) =
        List.replicate (wordToNat (w.take (k + 1))) true := by
      cases hwk : w[k]
      · simp only [List.headD_cons, hwk, Bool.false_eq_true, ↓reduceIte] at hacc'_eq ⊢; exact hacc'_eq
      · simp only [List.headD_cons, hwk, ↓reduceIte] at hacc'_eq ⊢; exact hacc'_eq
    dsimp only [stepFn]; rw [hst, fstWord_pairWord, sndWord_pairWord, hmem]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]; rw [hif]; simp only [↓reduceIte]
    exact ⟨w.drop (k + 1), _, rfl, rfl, hacc'', by rw [hacc'', List.length_replicate]; exact hwn_le⟩
  let C := 2 * ww.coeff + 2 * wn.coeff + 5; let K := max ww.deg wn.deg + 1
  have hfold := core_boundedIndexFold (stepFn := fun u _ st => stepFn u st)
    hw' (core_pair hw' (core_const [])) hstep Inv C K (fun u => ⟨wFn u, [], rfl, by simp, rfl, Nat.zero_le _⟩)
    hstep_inv (fun u _ st ⟨rem, acc, hst, hrem, _, hacc_le⟩ => by
      have h1 : 1 ≤ (u.length + 1) ^ K := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hl1 := (show rem.length ≤ (wFn u).length from by rw [hrem, List.length_drop]; omega).trans
        (corePolyWitness_len_pow ww (K := K) ((Nat.le_max_left _ _).trans (Nat.le_add_right _ 1)) u)
      have hl2 := corePolyWitness_len_pow wn (K := K) ((Nat.le_max_right _ _).trans (Nat.le_add_right _ 1)) u
      rw [hst, pairWord_length]; dsimp only [C]; nlinarith)
  refine (core_snd_of hfold).of_eq fun u => ?_
  rcases range_foldl_inv (Inv u) (stepFn u) (pairWord (wFn u) []) (wFn u).length
    ⟨wFn u, [], rfl, by simp, rfl, Nat.zero_le _⟩ (hstep_inv u) with ⟨_, acc, hst, _, hacc, _⟩
  rw [hst, sndWord_pairWord, hacc, List.take_length]

/-- `CorePolyTimeFn` closure for GF(2) inner product `[dotBool (aFn u) (xFn u)]`. -/
theorem core_dotBool {aFn xFn : Word → Word} (ha : CorePolyTimeFn aFn) (hx : CorePolyTimeFn xFn) :
    CorePolyTimeFn (fun u => [dotBool (aFn u) (xFn u)]) := by
  rcases ha with ⟨wa⟩; rcases hx with ⟨wx⟩; have ha' : CorePolyTimeFn aFn := ⟨wa⟩; have hx' : CorePolyTimeFn xFn := ⟨wx⟩
  let stepFn (acc : Word) : Word :=
    let remA := fstWord (fstWord acc); let remX := sndWord (fstWord acc); let b := (sndWord acc).headD false
    if remA.isEmpty || remX.isEmpty then acc
    else pairWord (pairWord remA.tail remX.tail) [Bool.xor b (remA.headD false && remX.headD false)]
  have hstep : CorePolyTimeFn (fun p => stepFn (sndWord (sndWord p))) := by
    have hacc := core_snd_of core_snd; have hremA := core_fst_of (core_fst_of hacc)
    have hremX := core_snd_of (core_fst_of hacc); have hb := headBit_core_bool (core_snd_of hacc)
    have hstop : CorePolyTimeFn (fun x => [(fstWord (fstWord (sndWord (sndWord x)))).isEmpty ||
        (sndWord (fstWord (sndWord (sndWord x)))).isEmpty]) :=
      (core_iteBool (core_isNil_of hremA) (core_const [true]) (core_isNil_of hremX)).of_eq
        fun x => by cases (fstWord (fstWord (sndWord (sndWord x)))).isEmpty <;> rfl
    have hbit : CorePolyTimeFn (fun x => [Bool.xor ((sndWord (sndWord (sndWord x))).headD false)
        ((fstWord (fstWord (sndWord (sndWord x)))).headD false &&
          (sndWord (fstWord (sndWord (sndWord x)))).headD false)]) :=
      (core_iteBool hb (core_iteBool (headBit_core_bool hremA)
        (core_iteBool (headBit_core_bool hremX) (core_const [false]) (core_const [true])) (core_const [true]))
        (core_iteBool (headBit_core_bool hremA)
          (core_iteBool (headBit_core_bool hremX) (core_const [true]) (core_const [false])) (core_const [false]))).of_eq
        fun x => by
          cases (sndWord (sndWord (sndWord x))).headD false <;>
            cases (fstWord (fstWord (sndWord (sndWord x)))).headD false <;>
            cases (sndWord (fstWord (sndWord (sndWord x)))).headD false <;> rfl
    exact (core_iteBool hstop hacc (core_pair (core_pair (core_tailW_of hremA) (core_tailW_of hremX)) hbit)).of_eq
      fun _ => rfl
  let Inv (u : Word) (k : Nat) (st : Word) : Prop :=
    ∃ (remA remX : Word) (b : Bool), st = pairWord (pairWord remA remX) [b] ∧
      remA.length ≤ (aFn u).length ∧ remX.length ≤ (xFn u).length ∧
      (remA = [] ∨ remX = [] ∨ (remA = (aFn u).drop k ∧ remX = (xFn u).drop k)) ∧
      Bool.xor b (dotBool remA remX) = dotBool (aFn u) (xFn u)
  have hstep_inv : ∀ u k st, k < (aFn u).length → Inv u k st → Inv u (k + 1) (stepFn st) := by
    intro u k st hk ⟨remA, remX, b, hst, hlenA, hlenX, hpos, hinv⟩; let a := aFn u; let x := xFn u
    dsimp only [stepFn]
    rw [hst, fstWord_pairWord, fstWord_pairWord, sndWord_pairWord, sndWord_pairWord, List.headD_cons]
    rcases hpos with rfl | rfl | ⟨rfl, rfl⟩
    · simp only [List.isEmpty_nil, Bool.true_or, ↓reduceIte]; exact ⟨[], remX, b, rfl, hlenA, hlenX, Or.inl rfl, hinv⟩
    · simp only [List.isEmpty_nil, Bool.or_true, ↓reduceIte]
      exact ⟨remA, [], b, rfl, hlenA, hlenX, Or.inr (Or.inl rfl), hinv⟩
    · have hA : a.drop k = a[k] :: a.drop (k + 1) := List.drop_eq_getElem_cons hk
      by_cases hxk : k < x.length
      · have hX : x.drop k = x[k] :: x.drop (k + 1) := List.drop_eq_getElem_cons hxk
        rw [hA, hX]; simp only [List.isEmpty_cons, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          List.tail_cons, List.headD_cons]
        refine ⟨(aFn u).drop (k + 1), (xFn u).drop (k + 1), Bool.xor b (a[k] && x[k]), rfl,
          by rw [List.length_drop]; exact Nat.sub_le _ _,
          by rw [List.length_drop]; exact Nat.sub_le _ _, Or.inr (Or.inr ⟨rfl, rfl⟩), ?_⟩
        rw [← hinv, hA, hX, dotBool]
        cases b <;> cases a[k] <;> cases x[k] <;> cases dotBool (a.drop (k + 1)) (x.drop (k + 1)) <;> rfl
      · have hX0 : x.drop k = [] := List.drop_of_length_le (Nat.le_of_not_lt hxk)
        rw [hA, hX0]; simp only [List.isEmpty_cons, List.isEmpty_nil, Bool.false_or, ↓reduceIte]
        refine ⟨a[k] :: a.drop (k + 1), [], b, rfl,
          by rw [← hA, List.length_drop]; exact Nat.sub_le _ _, by simp, Or.inr (Or.inl rfl), ?_⟩
        rw [← hA, ← hX0]; exact hinv
  let C := 4 * wa.coeff + 2 * wx.coeff + 6; let K := max wa.deg wx.deg + 1
  have hfold := core_boundedIndexFold (stepFn := fun _ _ st => stepFn st) ha'
    (core_pair (core_pair ha' hx') (core_const [false])) hstep Inv C K
    (fun u => ⟨aFn u, xFn u, false, rfl, le_rfl, le_rfl, Or.inr (Or.inr ⟨rfl, rfl⟩), by simp⟩) hstep_inv
    (fun u _ st ⟨remA, remX, _, hst, hlenA, hlenX, _, _⟩ => by
      have h1 : 1 ≤ (u.length + 1) ^ K := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hl1 := hlenA.trans
        (corePolyWitness_len_pow wa (K := K) ((Nat.le_max_left _ _).trans (Nat.le_add_right _ 1)) u)
      have hl2 := hlenX.trans
        (corePolyWitness_len_pow wx (K := K) ((Nat.le_max_right _ _).trans (Nat.le_add_right _ 1)) u)
      rw [hst, pairWord_length, pairWord_length, List.length_singleton]; dsimp only [C]; nlinarith)
  refine (core_snd_of hfold).of_eq fun u => ?_
  rcases range_foldl_inv (Inv u) stepFn (pairWord (pairWord (aFn u) (xFn u)) [false])
    (aFn u).length ⟨aFn u, xFn u, false, rfl, le_rfl, le_rfl, Or.inr (Or.inr ⟨rfl, rfl⟩), by simp⟩
    (hstep_inv u) with ⟨remA, remX, b, hst, _, _, hpos, hinv⟩
  rw [hst, sndWord_pairWord]
  have hdot0 : ∀ ws, dotBool ws [] = false := fun ws => by induction ws with | nil => rfl | cons _ _ _ => rfl
  rcases hpos with rfl | rfl | ⟨rfl, _⟩
  · simp only [dotBool, Bool.xor_false] at hinv; rw [hinv]
  · rw [hdot0, Bool.xor_false] at hinv; rw [hinv]
  · rw [List.drop_length, dotBool, Bool.xor_false] at hinv; rw [hinv]

/-- `CorePolyTimeFn` closure for `gf2Hash (dFn u).length (tFn u).length (kFn u) (xFn u)`. -/
theorem core_gf2Hash {dFn tFn kFn xFn : Word → Word} (hd : CorePolyTimeFn dFn)
    (ht : CorePolyTimeFn tFn) (hk : CorePolyTimeFn kFn) (hx : CorePolyTimeFn xFn) :
    CorePolyTimeFn (fun u => gf2Hash (dFn u).length (tFn u).length (kFn u) (xFn u)) := by
  rcases ht with ⟨wt⟩; rcases hk with ⟨wk⟩; have ht' : CorePolyTimeFn tFn := ⟨wt⟩; have hk' : CorePolyTimeFn kFn := ⟨wk⟩
  let stepFn (u st : Word) : Word :=
    let remK := fstWord st; let out := sndWord st; let row := takeUnary (true :: dFn u) remK
    pairWord (dropUnary (true :: dFn u) remK) (out ++ [gf2RowBit row (xFn u)])
  have hstep : CorePolyTimeFn (fun p => stepFn (fstWord p) (sndWord (sndWord p))) := by
    have hu := core_fst; have hst := core_snd_of core_snd; have hrem := core_fst_of hst; have hout := core_snd_of hst
    have hd1 := core_consBit_of (core_comp hd hu) true
    have hrow := core_takeUnary hd1 hrem; have hrem' := core_dropUnary hd1 hrem
    have hdot := core_dotBool (core_tailW_of hrow) (core_comp hx hu)
    have hbit := core_iteBool (headBit_core_bool hrow)
      (core_iteBool (headBit_core_bool hdot) (core_const [false]) (core_const [true])) hdot
    exact (core_pair hrem' (core_append hout hbit)).of_eq fun p => by
      dsimp only [stepFn, gf2RowBit]
      cases (takeUnary (true :: dFn (fstWord p)) (fstWord (sndWord (sndWord p)))).headD false <;>
        cases dotBool (takeUnary (true :: dFn (fstWord p))
          (fstWord (sndWord (sndWord p)))).tail (xFn (fstWord p)) <;> rfl
  let Inv (u : Word) (j : Nat) (st : Word) : Prop :=
    j ≤ (tFn u).length ∧ st = pairWord ((kFn u).drop (j * ((dFn u).length + 1)))
      (gf2Hash (dFn u).length j (kFn u) (xFn u))
  have hgf_succ : ∀ d j key x,
      gf2Hash d (j + 1) key x = gf2Hash d j key x ++ [gf2RowBit ((key.drop (j * (d + 1))).take (d + 1)) x] := by
    intro d j; induction j with
    | zero => intro key x; simp [gf2Hash]
    | succ j ih =>
        intro key x; rw [gf2Hash, ih (key.drop (d + 1)) x, gf2Hash, List.cons_append, List.drop_drop]
        congr 2; ring_nf
  have hstep_inv : ∀ u j st, j < (tFn u).length → Inv u j st → Inv u (j + 1) (stepFn u st) := by
    intro u j st hj ⟨_, hst⟩; refine ⟨hj, ?_⟩; dsimp only [stepFn]
    rw [hst, fstWord_pairWord, sndWord_pairWord, takeUnary_eq, dropUnary_eq, List.length_cons, List.drop_drop, hgf_succ]
    congr 1; ring_nf
  let C := 2 * wk.coeff + wt.coeff + 2; let K := max wk.deg wt.deg + 1
  have hfold := core_boundedIndexFold (stepFn := fun u _ st => stepFn u st)
    ht' (core_pair hk' (core_const [])) hstep Inv C K (fun u => ⟨Nat.zero_le _, by simp [gf2Hash]⟩) hstep_inv
    (fun u j st ⟨hj, hst⟩ => by
      have h1 : 1 ≤ (u.length + 1) ^ K := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hl1 := (Nat.sub_le (kFn u).length (j * ((dFn u).length + 1))).trans
        (corePolyWitness_len_pow wk (K := K) ((Nat.le_max_left _ _).trans (Nat.le_add_right _ 1)) u)
      have hl2 := hj.trans
        (corePolyWitness_len_pow wt (K := K) ((Nat.le_max_right _ _).trans (Nat.le_add_right _ 1)) u)
      rw [hst, pairWord_length, List.length_drop, gf2Hash_length]; dsimp only [C]; nlinarith)
  refine (core_snd_of hfold).of_eq fun u => ?_
  exact (congrArg sndWord (range_foldl_inv (Inv u) (stepFn u) (pairWord (kFn u) [])
    (tFn u).length ⟨Nat.zero_le _, by simp [gf2Hash]⟩ (hstep_inv u)).2).trans (sndWord_pairWord _ _)

/-- Exact binary-logarithm power brackets: `2 ^ Nat.log2 n ≤ n < 2 ^ (Nat.log2 n + 1)` for `1 ≤ n`. -/
theorem pow_log2_bounds (n : Nat) : (1 ≤ n → 2 ^ Nat.log2 n ≤ n) ∧ n < 2 ^ (Nat.log2 n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      constructor
      · intro hn; conv_lhs => rw [Nat.log2_def]
        split_ifs with h2
        · rw [Nat.pow_succ]; have := (ih (n / 2) (Nat.div_lt_self hn (by decide))).1 (by omega); omega
        · simp; omega
      · conv_rhs => rw [Nat.log2_def]
        split_ifs with h2
        · rw [Nat.pow_succ, Nat.pow_succ]; have := (ih (n / 2) (Nat.div_lt_self (by omega) (by decide))).2; omega
        · simp; omega

/-- Monotonicity of `Nat.log2`. -/
theorem nat_log2_le_of_le {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact Nat.zero_le _
  · by_contra hgt; push Not at hgt
    have hb := (pow_log2_bounds b).2; have ha' := (pow_log2_bounds a).1 ha
    have hp : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ Nat.log2 a := Nat.pow_le_pow_right (by decide) hgt
    omega

/-- Bundled one-way-function map and `CorePolyWitness` data for Impagliazzo–Levin reduction. -/
structure OWFData where
  -- Polynomial-time computable map `g : Word → Word`.
  g : Word → Word
  -- Uniform `CorePolyWitness` bounding runtime and output length of `g`.
  wg : HeytingFPBinaryBridge.CorePolyWitness g

/-- Strict upper bound on `(G.g x).length` for inputs `x` of length `n`. -/
def owfOutLen (G : OWFData) (n : Nat) : Nat :=
  max G.wg.coeff 1 * (n + 1) ^ G.wg.deg + 1

/-- Monotonicity of `owfOutLen`. -/
theorem owfOutLen_mono (G : OWFData) {a b : Nat} (h : a ≤ b) : owfOutLen G a ≤ owfOutLen G b :=
  Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) _))

/-- Every `G.g x` has length strictly less than `owfOutLen G x.length`. -/
theorem owfData_g_len_lt (G : OWFData) (x : Word) : (G.g x).length < owfOutLen G x.length := by
  have h1 := G.wg.len_le x; have h2 := Nat.le_max_left G.wg.coeff 1
  dsimp only [owfOutLen]
  have h3 : G.wg.coeff * (x.length + 1) ^ G.wg.deg ≤
      max G.wg.coeff 1 * (x.length + 1) ^ G.wg.deg := Nat.mul_le_mul_right _ h2
  omega

/-- Injectively pad `y` (of length `< owfOutLen G n`) to exact length `owfOutLen G n`. -/
def owfPadG (G : OWFData) (n : Nat) (y : Word) : Word :=
  y ++ [true] ++ List.replicate (owfOutLen G n - y.length - 1) false

/-- Length of `owfPadG G n y` when `y.length < owfOutLen G n`. -/
theorem owfPadG_len (G : OWFData) {n : Nat} {y : Word} (hy : y.length < owfOutLen G n) :
    (owfPadG G n y).length = owfOutLen G n := by
  simp only [owfPadG, List.length_append, List.length_singleton, List.length_replicate]; omega

/-- Injectivity of `owfPadG G n` on words of length `< owfOutLen G n`. -/
theorem owfPadG_inj (G : OWFData) {n : Nat} {y1 y2 : Word}
    (h1 : y1.length < owfOutLen G n) (h2 : y2.length < owfOutLen G n)
    (heq : owfPadG G n y1 = owfPadG G n y2) : y1 = y2 := by
  have hdrop : ∀ (y : Word) (k : Nat), y.length < k → k < owfOutLen G n →
      (owfPadG G n y).drop k = List.replicate (owfOutLen G n - k) false := by
    intro y k hlt hk; dsimp only [owfPadG]
    rw [List.append_assoc, List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
      show k - y.length = (k - y.length - 1) + 1 by omega,
      List.singleton_append, List.drop_succ_cons, List.drop_replicate]
    congr 1; omega
  have hhead : ∀ (y : Word),
      (owfPadG G n y).drop y.length = true :: List.replicate (owfOutLen G n - y.length - 1) false := by
    intro y; dsimp only [owfPadG]; rw [List.append_assoc, List.drop_left]; rfl
  rcases lt_trichotomy y1.length y2.length with hlt | heqL | hgt
  · have hA := congrArg List.head? (hdrop y1 y2.length hlt h2)
    have hB := congrArg List.head? (hhead y2)
    rw [← heq] at hB; rw [hA] at hB
    cases hsub : owfOutLen G n - y2.length with
    | zero => omega | succ m => simp [hsub, List.replicate_succ] at hB
  · have htk := congrArg (List.take y1.length) heq; dsimp only [owfPadG] at htk
    rw [List.append_assoc, List.append_assoc, List.take_left' (rfl : y1.length = y1.length),
      List.take_left' heqL.symm] at htk; exact htk
  · have hA := congrArg List.head? (hdrop y2 y1.length hgt h1)
    have hB := congrArg List.head? (hhead y1)
    rw [heq] at hB; rw [hA] at hB
    cases hsub : owfOutLen G n - y1.length with
    | zero => omega | succ m => simp [hsub, List.replicate_succ] at hB

/-- `CorePolyTimeFn` closure for unary `owfOutLen G (nFn u).length`. -/
theorem core_owfOutLen (G : OWFData) {nFn : Word → Word} (hn : CorePolyTimeFn nFn) :
    CorePolyTimeFn (fun u => List.replicate (owfOutLen G (nFn u).length) true) :=
  (core_consBit_of (core_unaryPolyPlusOne (max G.wg.coeff 1) G.wg.deg hn) true).of_eq fun u => by
    simp [owfOutLen, List.replicate_succ]

/-- `CorePolyTimeFn` closure for `owfPadG G (nFn u).length (yFn u)`. -/
theorem core_owfPadG (G : OWFData) {nFn yFn : Word → Word}
    (hn : CorePolyTimeFn nFn) (hy : CorePolyTimeFn yFn) :
    CorePolyTimeFn (fun u => owfPadG G (nFn u).length (yFn u)) := by
  have hpad := core_zeroRep (core_dropUnary (core_consBit_of hy true) (core_owfOutLen G hn))
  exact (core_append (core_append hy (core_const [true])) hpad).of_eq fun u => by
    simp [owfPadG, dropUnary_eq, Nat.sub_sub]

/-- Bit width `Nat.log2 (n + 1) + 1` encoding parameter choices in `[0, n]`. -/
def ilBW (n : Nat) : Nat := Nat.log2 (n + 1) + 1
/-- Logarithmic security-margin parameter `Nat.log2 (n + 2) + 4`. -/
def ilL (n : Nat) : Nat := Nat.log2 (n + 2) + 4
/-- Total combined `GF(2)` hash length `n + 4 * ilL n`. -/
def ilMaxT (n : Nat) : Nat := n + 4 * ilL n
/-- Seed length of the outer `G`-hash key at parameter `n`. -/
def ilLenKG (G : OWFData) (n : Nat) : Nat := ilMaxT n * (owfOutLen G n + 1)
/-- Seed length of the inner preimage `H`-hash key at parameter `n`. -/
def ilLenKH (n : Nat) : Nat := ilMaxT n * (n + 1)
/-- Canonical encoded instance length for Impagliazzo–Levin language `ilLang G` at parameter `n`. -/
def ilInLen (G : OWFData) (n : Nat) : Nat :=
  2 * ilBW n + ilLenKG G n + ilMaxT n + ilLenKH n + ilMaxT n

/-- Bounds `n + 1 < 2 ^ ilBW n ≤ 2 * (n + 1)`. -/
theorem ilBW_bounds (n : Nat) : n + 1 < 2 ^ ilBW n ∧ 2 ^ ilBW n ≤ 2 * (n + 1) := by
  dsimp only [ilBW]; have h := pow_log2_bounds (n + 1)
  rw [Nat.pow_succ]; exact ⟨h.2, by have := h.1 (Nat.succ_pos n); omega⟩

/-- Bounds `8 * (n + 2) < 2 ^ ilL n ≤ 16 * (n + 2)`. -/
theorem ilL_bounds (n : Nat) : 8 * (n + 2) < 2 ^ ilL n ∧ 2 ^ ilL n ≤ 16 * (n + 2) := by
  dsimp only [ilL]; have h := pow_log2_bounds (n + 2)
  have h1 : Nat.log2 (n + 2) + 4 = (Nat.log2 (n + 2) + 1) + 3 := by omega
  have hpow : 2 ^ (Nat.log2 (n + 2) + 4) = 8 * 2 ^ (Nat.log2 (n + 2) + 1) := by
    rw [h1, Nat.pow_add]; norm_num; rw [Nat.mul_comm]
  rw [hpow]; refine ⟨by have := h.2; omega, ?_⟩
  have h16 : 8 * 2 ^ (Nat.log2 (n + 2) + 1) = 16 * 2 ^ Nat.log2 (n + 2) := by rw [Nat.pow_succ]; omega
  have := h.1 (by omega); omega

/-- Strict monotonicity of `ilInLen G`. -/
theorem ilInLen_strictMono (G : OWFData) {a b : Nat} (h : a < b) : ilInLen G a < ilInLen G b := by
  have hbw : ilBW a ≤ ilBW b := Nat.succ_le_succ (nat_log2_le_of_le (by omega))
  have hl : ilL a ≤ ilL b := Nat.add_le_add_right (nat_log2_le_of_le (by omega)) 4
  have hmt : ilMaxT a < ilMaxT b := by dsimp only [ilMaxT]; omega
  have hkg : ilLenKG G a ≤ ilLenKG G b := Nat.mul_le_mul (Nat.le_of_lt hmt)
    (Nat.succ_le_succ (owfOutLen_mono G (Nat.le_of_lt h)))
  have hkh : ilLenKH a ≤ ilLenKH b := Nat.mul_le_mul (Nat.le_of_lt hmt) (by omega)
  dsimp only [ilInLen]; omega

/-- Lower bound `n + 1 ≤ ilInLen G n`. -/
theorem ilInLen_gt (G : OWFData) (n : Nat) : n + 1 ≤ ilInLen G n := by
  dsimp only [ilInLen, ilMaxT, ilL]; omega

/-- Largest parameter `k < N` satisfying `ilInLen G k ≤ N` (or `0` when none). -/
def ilMaxN (G : OWFData) (N : Nat) : Nat :=
  (List.range N).foldl (fun best k => if ilInLen G k ≤ N then k else best) 0

/-- Exact recovery `ilMaxN G (ilInLen G n) = n`. -/
theorem ilMaxN_ilInLen_eq (G : OWFData) (n : Nat) : ilMaxN G (ilInLen G n) = n := by
  let N := ilInLen G n; have hlt : n < N := ilInLen_gt G n
  let foldFn (m : Nat) : Nat := (List.range m).foldl (fun b k => if ilInLen G k ≤ N then k else b) 0
  have hinv : ∀ m ≤ N, foldFn m ≤ m ∧ (∀ j < m, ilInLen G j ≤ N → j ≤ foldFn m) ∧
      (foldFn m = 0 ∨ ilInLen G (foldFn m) ≤ N) := by
    intro m hm; induction m with
    | zero => exact ⟨Nat.zero_le _, fun _ hj => by omega, Or.inl rfl⟩
    | succ m ih =>
        dsimp only [foldFn] at ih ⊢; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rcases ih (Nat.le_of_lt hm) with ⟨hbm, hge, hok⟩; split_ifs with hle
        · refine ⟨Nat.le_succ_of_le le_rfl, fun j hj hjl => ?_, Or.inr hle⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjm | rfl
          · exact (hge j hjm hjl).trans hbm
          · exact le_rfl
        · refine ⟨Nat.le_succ_of_le hbm, fun j hj hjl => ?_, hok⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjm | rfl
          · exact hge j hjm hjl
          · exact absurd hjl hle
  rcases hinv N le_rfl with ⟨_, hge, hok⟩
  have hnle : n ≤ ilMaxN G N := hge n hlt le_rfl
  rcases hok with hz | hle
  · rw [show ilMaxN G N = foldFn N from rfl, hz] at hnle ⊢; omega
  · by_contra hne
    exact absurd (ilInLen_strictMono G (Nat.lt_of_le_of_ne hnle (Ne.symm hne))) (Nat.not_lt_of_ge hle)

/-- `CorePolyTimeFn` closure for unary `ilBW`. -/
theorem core_ilBW {nFn : Word → Word} (hn : CorePolyTimeFn nFn) :
    CorePolyTimeFn (fun u => List.replicate (ilBW (nFn u).length) true) :=
  (core_consBit_of (core_log2 (core_consBit_of hn true)) true).of_eq fun u => by simp [ilBW, List.replicate_succ]

/-- `CorePolyTimeFn` closure for unary `ilL`. -/
theorem core_ilL {nFn : Word → Word} (hn : CorePolyTimeFn nFn) :
    CorePolyTimeFn (fun u => List.replicate (ilL (nFn u).length) true) :=
  (core_append (core_log2 (core_consBit_of (core_consBit_of hn true) true))
    (core_const [true, true, true, true])).of_eq fun u => by
    simp only [ilL, List.length_cons, Nat.add_assoc]
    rw [show [true, true, true, true] = List.replicate 4 true from rfl, ← List.replicate_add]

/-- `CorePolyTimeFn` closure for unary `ilMaxT`. -/
theorem core_ilMaxT {nFn : Word → Word} (hn : CorePolyTimeFn nFn) :
    CorePolyTimeFn (fun u => List.replicate (ilMaxT (nFn u).length) true) := by
  have hl := core_ilL hn; have hid := core_unaryId hn
  exact (core_append hid (core_append (core_append hl hl) (core_append hl hl))).of_eq fun u => by
    simp only [ilMaxT, ← List.replicate_add]; congr 1; omega

/-- `CorePolyTimeFn` closure for unary `ilLenKG`. -/
theorem core_ilLenKG (G : OWFData) {nFn : Word → Word} (hn : CorePolyTimeFn nFn) :
    CorePolyTimeFn (fun u => List.replicate (ilLenKG G (nFn u).length) true) :=
  (HeytingFPBinaryBridge.core_unaryLenMul (core_ilMaxT hn) (core_consBit_of (core_owfOutLen G hn) true)).of_eq
    fun u => by simp [ilLenKG]

/-- `CorePolyTimeFn` closure for unary `ilLenKH`. -/
theorem core_ilLenKH {nFn : Word → Word} (hn : CorePolyTimeFn nFn) :
    CorePolyTimeFn (fun u => List.replicate (ilLenKH (nFn u).length) true) :=
  (HeytingFPBinaryBridge.core_unaryLenMul (core_ilMaxT hn) (core_consBit_of hn true)).of_eq fun u => by simp [ilLenKH]

/-- `CorePolyTimeFn` closure for unary `ilInLen`. -/
theorem core_ilInLen (G : OWFData) {nFn : Word → Word} (hn : CorePolyTimeFn nFn) :
    CorePolyTimeFn (fun u => List.replicate (ilInLen G (nFn u).length) true) := by
  have hbw := core_ilBW hn; have hmt := core_ilMaxT hn; have hkg := core_ilLenKG G hn; have hkh := core_ilLenKH hn
  exact (core_append (core_append (core_append (core_append (core_append hbw hbw) hkg) hmt) hkh) hmt).of_eq
    fun u => by simp only [ilInLen, ← List.replicate_add]; congr 1; omega

/-- `CorePolyTimeFn` closure for unary `ilMaxN G x.length`. -/
theorem core_ilMaxN (G : OWFData) :
    CorePolyTimeFn (fun x => List.replicate (ilMaxN G x.length) true) := by
  let stepFn (u kW best : Word) : Word := if unaryLe (List.replicate (ilInLen G kW.length) true) u then kW else best
  have hstep : CorePolyTimeFn (fun p => stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_unaryLe (core_ilInLen G (core_fst_of core_snd)) core_fst)
      (core_fst_of core_snd) (core_snd_of core_snd)).of_eq fun _ => rfl
  let Inv (u : Word) (k : Nat) (st : Word) : Prop :=
    st = List.replicate ((List.range k).foldl (fun best j => if ilInLen G j ≤ u.length then j else best) 0) true ∧
      st.length ≤ u.length
  have hinv0 : ∀ u, Inv u 0 [] := fun _ => ⟨rfl, Nat.zero_le _⟩
  have hstep_inv : ∀ u k st, k < u.length → Inv u k st → Inv u (k + 1) (stepFn u (List.replicate k true) st) := by
    intro u k st hk ⟨hst, hle⟩
    dsimp only [stepFn, Inv]; rw [unaryLe_eq, List.length_replicate, List.length_replicate]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hcond : ilInLen G k ≤ u.length
    · simp only [hcond, ↓reduceIte]; exact ⟨rfl, by simp [Nat.le_of_lt hk]⟩
    · simp only [hcond, ↓reduceIte]; exact ⟨hst, hle⟩
  have hfold := core_boundedIndexFold core_id (core_const []) hstep Inv 1 1 hinv0 hstep_inv
    (fun u _ st ⟨_, hle⟩ => by simpa only [Nat.one_mul, Nat.pow_one] using hle.trans (Nat.le_succ _))
  refine hfold.of_eq (g := fun x => List.replicate (ilMaxN G x.length) true) fun u => ?_
  have hrun : ∀ (u : Word) k, k ≤ u.length → Inv u k ((List.range k).foldl
      (fun st j => stepFn u (List.replicate j true) st) []) := by
    intro u k hk; induction k with
    | zero => exact hinv0 u
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact hstep_inv u k _ hk (ih (Nat.le_of_lt hk))
  exact (hrun u u.length le_rfl).1

private def incLERevAcc (st : Word) : Word :=
  let c := (fstWord st).headD false
  let r := fstWord (sndWord st); let o := sndWord (sndWord st)
  if r.isEmpty then st
  else pairWord [c && r.headD false] (pairWord r.tail (o ++ [Bool.xor c (r.headD false)]))

private def incListLE : Bool → Word → Word
  | _, [] => []
  | c, b :: bs => Bool.xor c b :: incListLE (c && b) bs

/-- Big-endian `+1` increment (modulo `2 ^ w.length`) on fixed-width binary words. -/
def incBE (w : Word) : Word :=
  revWord (sndWord (sndWord (w.foldl (fun st _ => incLERevAcc st)
    (pairWord [true] (pairWord (revWord w) [])))))

private theorem incLERevAcc_nil (c : Bool) (o : Word) :
    incLERevAcc (pairWord [c] (pairWord [] o)) = pairWord [c] (pairWord [] o) := by
  simp [incLERevAcc]

private theorem incLERevAcc_cons (c b : Bool) (bs o : Word) :
    incLERevAcc (pairWord [c] (pairWord (b :: bs) o)) =
      pairWord [c && b] (pairWord bs (o ++ [Bool.xor c b])) := by
  simp [incLERevAcc]

private theorem incFold_spec (xs r o : Word) (c : Bool) (hlen : xs.length = r.length) :
    sndWord (sndWord (xs.foldl (fun st _ => incLERevAcc st) (pairWord [c] (pairWord r o)))) =
      o ++ incListLE c r := by
  induction xs generalizing r o c with
  | nil => cases r with | nil => simp [incListLE] | cons _ _ => simp at hlen
  | cons _ xs ih =>
      cases r with
      | nil => simp at hlen
      | cons b bs =>
          rw [List.foldl_cons, incLERevAcc_cons]
          rw [ih bs (o ++ [Bool.xor c b]) (c && b) (by simpa using hlen), List.append_assoc]; rfl

/-- `incBE (natToWord k m) = natToWord k (m + 1)`. -/
theorem incBE_natToWord (k m : Nat) : incBE (natToWord k m) = natToWord k (m + 1) := by
  have hid : ∀ bs : Word, incListLE false bs = bs := fun bs => by
    induction bs with | nil => rfl | cons b bs ih => simp [incListLE, ih]
  have hmain : ∀ k m, (incListLE true (natToWord k m).reverse).reverse = natToWord k (m + 1) := by
    intro k
    induction k with
    | zero => intro m; rfl
    | succ k ih =>
        intro m; simp only [natToWord, List.reverse_append, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.singleton_append, incListLE]
        by_cases hm : m % 2 = 1
        · have hm1 : (m + 1) % 2 = 0 := by omega
          have hd : (m + 1) / 2 = m / 2 + 1 := by omega
          simp only [hm, decide_true, Bool.xor_self, Bool.and_self, ih (m / 2), hd, hm1]; rfl
        · have hm0 : m % 2 = 0 := by omega
          have hm1 : (m + 1) % 2 = 1 := by omega
          have hd : (m + 1) / 2 = m / 2 := by omega
          simp only [hm, decide_false, Bool.xor_false, Bool.and_false, hid, List.reverse_reverse, hd, hm1]; rfl
  dsimp only [incBE]; rw [revWord_eq, revWord_eq]
  rw [incFold_spec (natToWord k m) (natToWord k m).reverse [] true (by simp), List.nil_append]
  exact hmain k m

/-- `CorePolyTimeFn` closure for big-endian increment `incBE (wFn u)`. -/
theorem core_incBE {wFn : Word → Word} (hw : CorePolyTimeFn wFn) :
    CorePolyTimeFn (fun u => incBE (wFn u)) := by
  have hstep : CorePolyTimeFn (fun p => incLERevAcc (fstWord (sndWord p))) := by
    have ha := core_fst_of core_snd; have hc := headBit_core_bool (core_fst_of ha)
    have hr := core_fst_of (core_snd_of ha); have ho := core_snd_of (core_snd_of ha)
    have hb := headBit_core_bool hr
    have hcb : CorePolyTimeFn (fun x => [(fstWord (fstWord (sndWord x))).headD false &&
        (fstWord (sndWord (fstWord (sndWord x)))).headD false]) :=
      (core_iteBool hc hb (core_const [false])).of_eq fun x => by
        cases (fstWord (fstWord (sndWord x))).headD false <;>
          cases (fstWord (sndWord (fstWord (sndWord x)))).headD false <;> rfl
    have hxb : CorePolyTimeFn (fun x => [Bool.xor ((fstWord (fstWord (sndWord x))).headD false)
        ((fstWord (sndWord (fstWord (sndWord x)))).headD false)]) :=
      (core_iteBool hc (core_iteBool hb (core_const [false]) (core_const [true])) hb).of_eq fun x => by
        cases (fstWord (fstWord (sndWord x))).headD false <;>
          cases (fstWord (sndWord (fstWord (sndWord x)))).headD false <;> rfl
    exact (core_iteBool (core_isNil_of hr) ha
      (core_pair hcb (core_pair (core_tailW_of hr) (core_append ho hxb)))).of_eq fun _ => rfl
  rcases hw with ⟨ww⟩; have hw' : CorePolyTimeFn wFn := ⟨ww⟩
  let P (u acc : Word) : Prop := ∃ (c : Bool) (r o : Word),
    acc = pairWord [c] (pairWord r o) ∧ r.length + o.length = (wFn u).length
  have hloop := core_loopBits_bounded (stepFn := fun _ acc _ => incLERevAcc acc) hw'
    (core_pair (core_const [true]) (core_pair (core_revWord hw') (core_const []))) hstep
    P (2 * ww.coeff + 4) (max ww.deg 1)
    (fun u => ⟨true, (wFn u).reverse, [], by simp [revWord_eq], by simp⟩)
    (fun u _ acc ⟨c, r, o, hacc, hlen⟩ => by
      have h1 : 1 ≤ (u.length + 1) ^ max ww.deg 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hwbd := corePolyWitness_len_pow ww (Nat.le_max_left _ 1) u
      have hpair : acc.length ≤ (2 * ww.coeff + 4) * (u.length + 1) ^ max ww.deg 1 := by
        rw [hacc, pairWord_length, pairWord_length, List.length_singleton]; nlinarith
      refine ⟨hpair, ?_⟩
      cases r with
      | nil => rw [hacc, incLERevAcc_nil]; exact ⟨c, [], o, rfl, hlen⟩
      | cons b bs =>
          rw [hacc, incLERevAcc_cons]
          exact ⟨c && b, bs, o ++ [Bool.xor c b], rfl, by simp at hlen ⊢; omega⟩)
  exact (core_revWord (core_snd_of (core_snd_of hloop))).of_eq fun _ => rfl

/-- Impagliazzo–Levin witness check predicate on instance `z` and candidate preimage `x`. -/
def ilCheck (G : OWFData) (z x : Word) : Bool :=
  let n := ilMaxN G z.length; let bw := ilBW n
  let cW := z.take bw; let r1 := z.drop bw; let iW := r1.take bw; let r2 := r1.drop bw
  let kG := r2.take (ilLenKG G n); let r3 := r2.drop (ilLenKG G n)
  let u := r3.take (ilMaxT n); let r4 := r3.drop (ilMaxT n)
  let kH := r4.take (ilLenKH n); let tail := r4.drop (ilLenKH n)
  let c := min (wordToNat cW) n; let tG := n - c; let tH := c + 4 * ilL n
  (gf2Hash (owfOutLen G n) tG kG (owfPadG G n (G.g x)) == u.take tG) &&
    (gf2Hash n tH kH x == tail.take tH) && x.getD (wordToNat iW) false

/-- Verifier relation for `ilLang G` accepting padded witness `w` when `ilCheck G z (w.take n)` holds. -/
def ilVer (G : OWFData) (z w : Word) : Bool :=
  decide (z.length = ilInLen G (ilMaxN G z.length)) && ilCheck G z (w.take (ilMaxN G z.length))

/-- The Impagliazzo–Levin distributional NP decision language associated with OWF `G`. -/
def ilLang (G : OWFData) (z : Word) : Bool :=
  decide (z.length = ilInLen G (ilMaxN G z.length)) && (wordsOfLen (ilMaxN G z.length)).any (ilCheck G z)

/-- Membership of the Impagliazzo–Levin hashed preimage-bit language `ilLang G` in `InNP`. -/
theorem inNP_ilLang (G : OWFData) : InNP (ilLang G) := by
  refine core_verifier_implies_inNP (ilVer G) ?_ fun z => ?_
  · have hz := core_fst; have hw := core_snd
    have hn := core_comp (core_ilMaxN G) hz; have hin := core_ilInLen G hn
    have hbw := core_ilBW hn; have hl := core_ilL hn
    have hmt := core_ilMaxT hn; have hlkg := core_ilLenKG G hn; have hlkh := core_ilLenKH hn
    have hcW := core_takeUnary hbw hz; have hr1 := core_dropUnary hbw hz
    have hiW := core_takeUnary hbw hr1; have hr2 := core_dropUnary hbw hr1
    have hkG := core_takeUnary hlkg hr2; have hr3 := core_dropUnary hlkg hr2
    have hu := core_takeUnary hmt hr3; have hr4 := core_dropUnary hmt hr3
    have hkH := core_takeUnary hlkh hr4; have htail := core_dropUnary hlkh hr4
    have hbd : ∀ (f : Word → Word), (∀ p, (f p).length ≤ ilBW (ilMaxN G (fstWord p).length)) →
        ∀ p, wordToNat (f p) ≤ 2 * (List.replicate (ilMaxN G (fstWord p).length) true).length + 2 :=
      fun f hf p => by
        have h1 : wordToNat (f p) < 2 ^ (f p).length := wordToNat_lt_pow _
        have h2 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (hf p)
        have h3 := (ilBW_bounds (ilMaxN G (fstWord p).length)).2
        simp only [List.length_replicate]; omega
    have hcNat := core_wordToNatBounded hcW hn (hbd _ fun p => by
      simp only [takeUnary_eq, List.length_take, List.length_replicate]; exact Nat.min_le_left _ _)
    have hiNat := core_wordToNatBounded hiW hn (hbd _ fun p => by
      simp only [takeUnary_eq, List.length_take, List.length_replicate]; exact Nat.min_le_left _ _)
    have hc := core_iteBool (core_unaryLe hcNat hn) hcNat hn
    have htG := core_dropUnary hc hn
    have htH := core_append hc (core_append (core_append hl hl) (core_append hl hl))
    have hx := core_takeUnary hn hw
    have hgG := core_gf2Hash (core_owfOutLen G hn) htG hkG (core_owfPadG G hn (core_comp ⟨G.wg⟩ hx))
    have hgH := core_gf2Hash hn htH hkH hx
    have hokLen := core_eq (core_unaryId hz) hin
    have hokG := core_eq hgG (core_takeUnary htG hu); have hokH := core_eq hgH (core_takeUnary htH htail)
    have hbit := headBit_core_bool (core_dropUnary hiNat hx)
    have h1 := core_iteBool hokG (core_iteBool hokH hbit (core_const [false])) (core_const [false])
    refine (core_iteBool hokLen h1 (core_const [false])).of_eq fun p => ?_
    dsimp only [ilVer, ilCheck]
    simp only [takeUnary_eq, dropUnary_eq, apply_ite List.length, List.length_append,
      List.length_drop, List.length_replicate, unaryLe_eq, drop_headD_eq_getD]
    have hlen_eq : (List.replicate (fstWord p).length true ==
        List.replicate (ilInLen G (ilMaxN G (fstWord p).length)) true) =
        decide ((fstWord p).length = ilInLen G (ilMaxN G (fstWord p).length)) := by
      apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq]
    have hmin : (if decide (wordToNat ((fstWord p).take (ilBW (ilMaxN G (fstWord p).length))) ≤
        ilMaxN G (fstWord p).length) = true then
        wordToNat ((fstWord p).take (ilBW (ilMaxN G (fstWord p).length)))
      else ilMaxN G (fstWord p).length) =
        min (wordToNat ((fstWord p).take (ilBW (ilMaxN G (fstWord p).length))))
          (ilMaxN G (fstWord p).length) := by split_ifs with h <;> simp at h <;> omega
    have h4L : min (wordToNat ((fstWord p).take (ilBW (ilMaxN G (fstWord p).length))))
          (ilMaxN G (fstWord p).length) +
        ((ilL (ilMaxN G (fstWord p).length) + ilL (ilMaxN G (fstWord p).length)) +
          (ilL (ilMaxN G (fstWord p).length) + ilL (ilMaxN G (fstWord p).length))) =
        min (wordToNat ((fstWord p).take (ilBW (ilMaxN G (fstWord p).length))))
          (ilMaxN G (fstWord p).length) + 4 * ilL (ilMaxN G (fstWord p).length) := by omega
    rw [hlen_eq]
    cases decide ((fstWord p).length = ilInLen G (ilMaxN G (fstWord p).length))
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    · simp only [Bool.true_and, ↓reduceIte, hmin, h4L]
      cases gf2Hash (owfOutLen G (ilMaxN G (fstWord p).length)) _ _ _ == _ <;>
        cases gf2Hash (ilMaxN G (fstWord p).length) _ _ _ == _ <;>
        cases (List.take (ilMaxN G (fstWord p).length) (sndWord p)).getD _ false <;> rfl
  · dsimp only [ilLang, ilVer]; constructor
    · intro h; simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
      rcases h with ⟨hz, x, hx, hchk⟩
      have hxlen : x.length = ilMaxN G z.length := (mem_wordsOfLen_iff _ _).mp hx
      have hgt := ilInLen_gt G (ilMaxN G z.length); have hle : ilMaxN G z.length ≤ z.length := by omega
      refine ⟨x ++ List.replicate (z.length + 1 - ilMaxN G z.length) false, by simp [hxlen]; omega, ?_⟩
      rw [List.take_left' hxlen, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hz, hchk⟩
    · rintro ⟨w, hwlen, hver⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hver ⊢
      refine ⟨hver.1, ?_⟩
      have hgt := ilInLen_gt G (ilMaxN G z.length); have hle : ilMaxN G z.length ≤ w.length := by omega
      exact List.any_eq_true.mpr ⟨w.take (ilMaxN G z.length),
        (mem_wordsOfLen_iff _ _).mpr (by rw [List.length_take]; omega), hver.2⟩

/-- Weighted discrete Cauchy–Schwarz inequality `(∑ f * g)^2 ≤ (∑ f^2) * (∑ g^2)` over lists. -/
theorem weighted_cauchy_schwarz_sq {α : Type} (xs : List α) (f g : α → Int) :
    (xs.map fun x => f x * g x).sum ^ 2 ≤
      (xs.map fun x => f x ^ 2).sum * (xs.map fun x => g x ^ 2).sum := by
  have h0 : 0 ≤ (xs.map fun x => (xs.map fun y => (f x * g y - f y * g x) ^ 2).sum).sum := by
    refine List.sum_nonneg fun s hs => ?_
    rcases List.mem_map.mp hs with ⟨x, _, rfl⟩
    exact List.sum_nonneg fun v hv => by rcases List.mem_map.mp hv with ⟨y, _, rfl⟩; exact sq_nonneg _
  have hid : (xs.map fun x => (xs.map fun y => (f x * g y - f y * g x) ^ 2).sum).sum =
      2 * (xs.map fun x => f x ^ 2).sum * (xs.map fun x => g x ^ 2).sum -
        2 * (xs.map fun x => f x * g x).sum ^ 2 := by
    have hlinR : ∀ (ys : List α) (h : α → Int) (c : Int),
        (ys.map fun x => h x * c).sum = (ys.map h).sum * c := fun ys h c => by
      induction ys with | nil => simp | cons z zs iz => simp only [List.map_cons, List.sum_cons]; rw [iz]; ring
    have hadd : ∀ (ys : List α) (h1 h2 : α → Int),
        (ys.map fun x => h1 x + h2 x).sum = (ys.map h1).sum + (ys.map h2).sum := fun ys h1 h2 => by
      induction ys with | nil => simp | cons z zs iz => simp only [List.map_cons, List.sum_cons]; rw [iz]; ring
    have hsub : ∀ (ys : List α) (h1 h2 : α → Int),
        (ys.map fun x => h1 x - h2 x).sum = (ys.map h1).sum - (ys.map h2).sum := fun ys h1 h2 => by
      induction ys with | nil => simp | cons z zs iz => simp only [List.map_cons, List.sum_cons]; rw [iz]; ring
    have hrow : ∀ (ys : List α) (x : α), (ys.map fun y => (f x * g y - f y * g x) ^ 2).sum =
        f x ^ 2 * (ys.map fun y => g y ^ 2).sum - (2 * (f x * g x)) * (ys.map fun y => f y * g y).sum +
          g x ^ 2 * (ys.map fun y => f y ^ 2).sum := fun ys x => by
      induction ys with | nil => simp | cons y ys ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; ring
    simp_rw [hrow xs]
    rw [hadd xs, hsub xs, hlinR xs (fun x => f x ^ 2), hlinR xs (fun x => 2 * (f x * g x)),
      hlinR xs (fun x => g x ^ 2)]
    have h2 : ∀ ys : List α, (ys.map fun x => 2 * (f x * g x)).sum = 2 * (ys.map fun x => f x * g x).sum :=
      fun ys => by
        induction ys with | nil => simp | cons z zs iz => simp only [List.map_cons, List.sum_cons]; rw [iz]; ring
    rw [h2 xs]; ring
  linarith [h0, hid]

end PNP.ImpagliazzoFiveWorldsCore
