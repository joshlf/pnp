/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BEGY19RepairedNextFarkasCase2A0
import PNP.BEGY19RepairedNextFarkasCase2A1
import PNP.BEGY19RepairedNextFarkasCase2B0
import PNP.BEGY19RepairedNextFarkasCase2B1

/-!
# Case-2b (`w* > 2m`) Farkas Reflection Theorem for Repaired `[BEGY-E5b]` (BEGY '19 §4)

Kernel-checked pure-Lean Farkas infeasibility proof `arith_case2b_repaired` covering all `648` sound
branch combinations when Case 1 fails (`w* > 2*m`).

Reference: Mark Braverman, Klim Efremenko, Ran Gelles, and Michael A. Yitayew, *Optimal Short-Circuit
Resilient Formulas* (*CCC 2019*, LIPIcs Vol. 137, pp. 10:1–10:22,
`https://doi.org/10.4230/LIPIcs.CCC.2019.10`; full version `arXiv:1807.05014v2`,
`https://doi.org/10.48550/arXiv.1807.05014`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BEGY19RepairedNextFarkasCase2

open PNP.BEGY19RepairedNextFarkasCase2A0
open PNP.BEGY19RepairedNextFarkasCase2A1
open PNP.BEGY19RepairedNextFarkasCase2B0
open PNP.BEGY19RepairedNextFarkasCase2B1

/-- Pure arithmetic infeasibility certificate for repaired `[BEGY-E5b]` Case 2b (`w* > 2m`)
across all `648` sound structural branch cases. -/
theorem arith_case2b_repaired
    (isAlice strad : Bool)
    (L m uA1 cA1 uB1 cB1 uA_in uB_in uA_out cA_out uB_out cB_out d_out d_out_leM strad_fb bothTT remA remB eA_uu
      eA_uc eA_cu eA_cc eB_uu eB_uc eB_cu eB_cc cA_notA2 cA_0_ff mA_1 uA_fb_u uA_fb_c cA_1 cA_fb_c cA_fb_u
      uA_sk_ff cB_0_ff mB_1 uB_fb_u uB_fb_c cB_1 cB_fb_c cB_fb_u uB_sk_ff n_out TT_all remA_all remB_all eAa_uu
      eAa_uc eAa_cu eAa_cc eBa_uu eBa_uc eBa_cu eBa_cc cA_0_ffa mA_all uA_fb_ua uA_fb_ca cA_1_all cA_fb_ca
      cA_fb_ua uA_sk_ffa cB_0_ffa mB_all uB_fb_ua uB_fb_ca cB_1_all cB_fb_ca cB_fb_ua uB_sk_ffa bothFF exA exB
      exA_all exB_all FF_all cA_rA cB_rB cB_in cA_in : Nat)
    (hL : 1 ≤ L)
    (hmA : uA1 + cA1 = m) (hmB : uB1 + cB1 = m)
    (hbA : cA1 + cA_in + cA_out + L ≤ m) (hbB : cB1 + cB_in + cB_out + L ≤ m)
    (hPhi2m : (L % 2 = 0 → 2 * uB1 + 2 ≤ 2 * cA1 + L) ∧ (L % 2 = 1 → 2 * uB1 + 1 ≤ 2 * cA1 + L))
    (hPhiD2m : (L % 2 = 0 → 2 * uA1 + 2 ≤ 2 * cB1 + L) ∧ (L % 2 = 1 → 2 * uA1 + 1 ≤ 2 * cB1 + L))
    (hk_globA : uA1 + eA_uu + eA_uc + eA_cu + eB_uu + eB_uc + eB_cu + 1 ≤ cB1 + cB_in + cA_in + L)
    (hk_globB : uB1 + eA_uu + eA_uc + eA_cu + eB_uu + eB_uc + eB_cu + 1 ≤ cA1 + cA_in + cB_in + L)
    (hL1_eA : L = 1 → eA_uu + eA_cu ≤ cB_in)
    (hskA_uu : (L % 2 = 0 → 2 * uA1 + 2 * mA_1 + 2 * uA_fb_u + 2 * uA_fb_c + 2 * eA_uu + 2 ≤ 2 * cB1 + 2 * cB_in +
       L) ∧
      (L % 2 = 1 → 2 * uA1 + 2 * mA_1 + 2 * uA_fb_u + 2 * uA_fb_c + 2 * eA_uu + 1 ≤ 2 * cB1 + 2 * cB_in + L))
    (hskB_uu : (L % 2 = 0 → 2 * uB1 + 2 * mB_1 + 2 * uB_fb_u + 2 * uB_fb_c + 2 * eB_uu + 2 ≤ 2 * cA1 + 2 * cA_in +
       L) ∧
      (L % 2 = 1 → 2 * uB1 + 2 * mB_1 + 2 * uB_fb_u + 2 * uB_fb_c + 2 * eB_uu + 1 ≤ 2 * cA1 + 2 * cA_in + L))
    (heA_part : exA = eA_uu + eA_uc + eA_cu + eA_cc)
    (heB_part : exB = eB_uu + eB_uc + eB_cu + eB_cc)
    (heAa_part : exA_all = eAa_uu + eAa_uc + eAa_cu + eAa_cc)
    (heBa_part : exB_all = eBa_uu + eBa_uc + eBa_cu + eBa_cc)
    (hA_ff : bothFF = uA_sk_ff + cA_0_ff) (hAa_ff : FF_all = uA_sk_ffa + cA_0_ffa)
    (hcArA : cA_rA = cA_1 + cA_fb_c + cA_fb_u + cA_0_ff + eA_cu + eA_cc)
    (hcBrB : cB_rB = cB_1 + cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc)
    (hcB_in_eq : cB_in = cB_rB + eB_uc + eB_cc) (hcA_in_eq : cA_in = cA_notA2 + eA_uc + eA_cc)
    (hrcA_in : uA_in + cA_in = bothTT + bothFF + 2 * exA + exB + remA)
    (hrcB_in : uB_in + cB_in = bothTT + bothFF + exA + 2 * exB + remB)
    (hw_tot : n_out + 2 * bothTT + 2 * bothFF + 3 * exA + 3 * exB + remA + remB = 3 * m)
    (hw_gt2m : 1 ≤ 2 * bothTT + 2 * bothFF + 3 * exA + 3 * exB + remA + remB)
    (hep_all : 2 * TT_all + 2 * FF_all + 3 * exA_all + 3 * exB_all + remA_all + remB_all = 3 * m)
    (hrcA_all : uA_in + cA_in + uA_out + cA_out = TT_all + FF_all + 2 * exA_all + exB_all + remA_all)
    (hrcB_all : uB_in + cB_in + uB_out + cB_out = TT_all + FF_all + exA_all + 2 * exB_all + remB_all)
    (hrab_all : remB_all ≤ remA_all) (hra_all : remA_all ≤ 1)
    (hmTT : bothTT ≤ TT_all) (hmFF : bothFF ≤ FF_all) (hmEA : exA ≤ exA_all) (hmEB : exB ≤ exB_all)
    (hstrad_disj : (strad = false ∧ remA = 0 ∧ remB = 0 ∧ strad_fb = 0) ∨
      (isAlice = true ∧ strad = true ∧ remA = 1 ∧ remB = 0 ∧ strad_fb ≤ 1 ∧ strad_fb ≤ eA_uc + eA_cc) ∨
      (isAlice = false ∧ strad = true ∧ remA = 1 ∧ remB = 1 ∧ strad_fb ≤ 1 ∧ strad_fb ≤ eB_uc + eB_cc))
    (hpS_u : (isAlice = true → uA_out ≤ d_out) ∧ (isAlice = false → uB_out ≤ d_out))
    (hpS_d : (isAlice = true → d_out ≤ cA_out) ∧ (isAlice = false → d_out ≤ cB_out))
    (hd_leM_bd : d_out_leM ≤ d_out)
    (hd_disj : (isAlice = true → (m + 1 ≤ uA1 + uA_in → d_out_leM = 0) ∧
        (uA1 + uA_in ≤ m → uA1 + uA_in + d_out_leM ≤ m ∧ (d_out_leM = d_out ∨ uA1 + uA_in + d_out_leM = m))) ∧
      (isAlice = false → (m + 1 ≤ uB1 + uB_in → d_out_leM = 0) ∧
        (uB1 + uB_in ≤ m → uB1 + uB_in + d_out_leM ≤ m ∧ (d_out_leM = d_out ∨ uB1 + uB_in + d_out_leM = m))))
    (hSd2_a : isAlice = true → cA_1_all + uA_fb_ca + cA_fb_ca + d_out ≤ cA_1 + uA_fb_c + cA_fb_c + cA_out +
       d_out_leM + strad_fb)
    (hSd2_b : isAlice = false → cB_1_all + uB_fb_ca + cB_fb_ca + d_out ≤ cB_1 + uB_fb_c + cB_fb_c + cB_out +
       d_out_leM + strad_fb)
    (hA_sk : bothTT + exB = mA_1 + uA_fb_u + uA_fb_c + cA_1 + cA_fb_c + cA_fb_u)
    (hB_sk : bothTT + exA = mB_1 + uB_fb_u + uB_fb_c + cB_1 + cB_fb_c + cB_fb_u)
    (hB_ff : bothFF = uB_sk_ff + cB_0_ff)
    (hcAna2_disj : ((isAlice = true ∨ strad = false) → cA_notA2 = cA_rA) ∧
      (isAlice = false → strad = true → cA_notA2 ≤ cA_rA + 1 ∧ cA_rA ≤ cA_notA2))
    (huAfbu_1 : uA_fb_u ≤ 1) (huBfbu_1 : uB_fb_u ≤ 1)
    (hA_fbu_bd : uA_fb_u + cA_fb_u ≤ eA_cu) (hA_fbc_bd : uA_fb_c + cA_fb_c ≤ eA_uc + eA_cc)
    (hB_fbu_bd : uB_fb_u + cB_fb_u ≤ eB_cu) (hB_fbc_bd : uB_fb_c + cB_fb_c ≤ eB_uc + eB_cc)
    (huA_in_lb : mA_1 + uA_fb_u + uA_fb_c + uA_sk_ff + 2 * eA_uu + eA_uc + eA_cu ≤ uA_in)
    (huB_in_lb : mB_1 + uB_fb_u + uB_fb_c + uB_sk_ff + 2 * eB_uu + eB_uc + eB_cu ≤ uB_in)
    (hPhi : (L % 2 = 0 → 2 * uB1 + 2 * uB_in + 2 ≤ 2 * eB_uu + 2 * eB_uc + 2 * cA1 + 2 * cA_notA2 + L) ∧
      (L % 2 = 1 → 2 * uB1 + 2 * uB_in + 1 ≤ 2 * eB_uu + 2 * eB_uc + 2 * cA1 + 2 * cA_notA2 + L))
    (hPhiD_disj : ((isAlice = false ∨ strad = false) →
        (L % 2 = 0 → 2 * uA1 + 2 * uA_in + 2 ≤ 2 * eA_uu + 2 * eA_cu + 2 * cB1 + 2 * cB_in + L) ∧
        (L % 2 = 1 → 2 * uA1 + 2 * uA_in + 1 ≤ 2 * eA_uu + 2 * eA_cu + 2 * cB1 + 2 * cB_in + L)) ∧
      (isAlice = true → strad = true → (2 ≤ L ∧ 2 * uA1 + 2 * uA_in ≤ 2 * eA_uu + 2 * eA_cu + 2 * cB1 +
       2 * cB_in + L) ∨
        (L = 1 ∧ uA1 + uA_in ≤ eA_uu + eA_cu + cB1 + cB_in)))
    (hAm1 : mA_1 + uA_fb_u + cA_fb_u ≤ cA1) (hBm1 : mB_1 + uB_fb_u + cB_fb_u ≤ cB1)
    (hA_tail_fbu : uA_fb_ua + cA_fb_ua + eA_cu ≤ uA_fb_u + cA_fb_u + eAa_cu + 1)
    (hA_tail_fbc : uA_fb_ca + cA_fb_ca + eA_uc + eA_cc ≤ uA_fb_c + cA_fb_c + eAa_uc + eAa_cc + 1)
    (hB_tail_fbu : uB_fb_ua + cB_fb_ua + eB_cu ≤ uB_fb_u + cB_fb_u + eBa_cu + 1)
    (hB_tail_fbc : uB_fb_ca + cB_fb_ca + eB_uc + eB_cc ≤ uB_fb_c + cB_fb_c + eBa_uc + eBa_cc + 1)
    (heA_fb_gt : m + 1 ≤ uA1 + uA_in → eA_uu + eA_cu + m ≤ uA1 + uA_in + bothTT + exB + 1)
    (heA_fb_le : uA1 + uA_in ≤ m → eA_uu + eA_cu ≤ bothTT + exB + 1)
    (huA_gt_eff : m + 1 ≤ uA1 + uA_in → mA_all = mA_1 ∧ cA_fb_ua = cA_fb_u ∧
      ((strad = false ∧ uA_fb_ua = uA_fb_u) ∨ (strad = true ∧ uA_fb_ua ≤ uA_fb_u + 1)))
    (heB_fb_gt : m + 1 ≤ uB1 + uB_in → eB_uu + eB_cu + m ≤ uB1 + uB_in + bothTT + exA + 1)
    (heB_fb_le : uB1 + uB_in ≤ m → eB_uu + eB_cu ≤ bothTT + exA + 1)
    (huB_gt_eff : m + 1 ≤ uB1 + uB_in → mB_all = mB_1 ∧ cB_fb_ua = cB_fb_u ∧
      ((strad = false ∧ uB_fb_ua = uB_fb_u) ∨ (strad = true ∧ uB_fb_ua ≤ uB_fb_u + 1)))
    (hAu_in_impl : 1 ≤ uA_sk_ff + eA_uu + eA_uc + uA_fb_u + uA_fb_c → cA1 ≤ mA_1 + eA_cu)
    (hBu_in_impl : 1 ≤ uB_sk_ff + eB_uu + eB_uc + uB_fb_u + uB_fb_c → cB1 ≤ mB_1 + eB_cu)
    (hAa_sk : TT_all + exB_all = mA_all + uA_fb_ua + uA_fb_ca + cA_1_all + cA_fb_ca + cA_fb_ua)
    (hBa_sk : TT_all + exA_all = mB_all + uB_fb_ua + uB_fb_ca + cB_1_all + cB_fb_ca + cB_fb_ua)
    (hBa_ff : FF_all = uB_sk_ffa + cB_0_ffa)
    (huAfbu_a : uA_fb_ua ≤ 1) (huBfbu_a : uB_fb_ua ≤ 1)
    (hAa_fbu_bd : uA_fb_ua + cA_fb_ua ≤ eAa_cu) (hAa_fbc_bd : uA_fb_ca + cA_fb_ca ≤ eAa_uc + eAa_cc)
    (hBa_fbu_bd : uB_fb_ua + cB_fb_ua ≤ eBa_cu) (hBa_fbc_bd : uB_fb_ca + cB_fb_ca ≤ eBa_uc + eBa_cc)
    (hAa_c : cA_1_all + cA_fb_ca + cA_fb_ua + cA_0_ffa + eAa_cu + 2 * eAa_cc + eAa_uc ≤ cA_in + cA_out)
    (hBa_c : cB_1_all + cB_fb_ca + cB_fb_ua + cB_0_ffa + eBa_cu + 2 * eBa_cc + eBa_uc ≤ cB_in + cB_out)
    (hAa_u : mA_all + uA_fb_ua + uA_fb_ca + uA_sk_ffa + 2 * eAa_uu + eAa_uc + eAa_cu ≤ uA_in + uA_out)
    (hBa_u : mB_all + uB_fb_ua + uB_fb_ca + uB_sk_ffa + 2 * eBa_uu + eBa_uc + eBa_cu ≤ uB_in + uB_out)
    (hAa_m1 : mA_all + uA_fb_ua + cA_fb_ua ≤ cA1) (hBa_m1 : mB_all + uB_fb_ua + cB_fb_ua ≤ cB1)
    (hAu_a_impl : 1 ≤ uA_sk_ffa + eAa_uu + eAa_uc + uA_fb_ua + uA_fb_ca → cA1 ≤ mA_all + eAa_cu)
    (hBu_a_impl : 1 ≤ uB_sk_ffa + eBa_uu + eBa_uc + uB_fb_ua + uB_fb_ca → cB1 ≤ mB_all + eBa_cu)
    (m_eA_uu : eA_uu ≤ eAa_uu) (m_eA_uc : eA_uc ≤ eAa_uc) (m_eA_cu : eA_cu ≤ eAa_cu) (m_eA_cc : eA_cc ≤ eAa_cc)
    (m_eB_uu : eB_uu ≤ eBa_uu) (m_eB_uc : eB_uc ≤ eBa_uc) (m_eB_cu : eB_cu ≤ eBa_cu) (m_eB_cc : eB_cc ≤ eBa_cc)
    (m_mA_1 : mA_1 ≤ mA_all) (m_uA_fb_u : uA_fb_u ≤ uA_fb_ua) (m_uA_fb_c : uA_fb_c ≤ uA_fb_ca)
    (m_cA_1 : cA_1 ≤ cA_1_all) (m_cA_fb_c : cA_fb_c ≤ cA_fb_ca) (m_cA_fb_u : cA_fb_u ≤ cA_fb_ua)
    (m_cA_0_ff : cA_0_ff ≤ cA_0_ffa) (m_uA_sk_ff : uA_sk_ff ≤ uA_sk_ffa)
    (m_mB_1 : mB_1 ≤ mB_all) (m_uB_fb_u : uB_fb_u ≤ uB_fb_ua) (m_uB_fb_c : uB_fb_c ≤ uB_fb_ca)
    (m_cB_1 : cB_1 ≤ cB_1_all) (m_cB_fb_c : cB_fb_c ≤ cB_fb_ca) (m_cB_fb_u : cB_fb_u ≤ cB_fb_ua)
    (m_cB_0_ff : cB_0_ff ≤ cB_0_ffa) (m_uB_sk_ff : uB_sk_ff ≤ uB_sk_ffa)
    : False := by
  subst heA_part heB_part heAa_part heBa_part hA_ff hAa_ff hcB_in_eq hcA_in_eq hcArA hcBrB
  rcases hstrad_disj with ⟨hs0, hremA0, hremB0, hstr0⟩ |
      ⟨hisA, hs1, hremA1, hremB0, hstr1, hstre⟩ | ⟨hisB, hs1, hremA1, hremB1, hstr1, hstre⟩
  · cases hia : isAlice
    · exact arith_c2_b0 L m uA1 cA1 uB1 cB1 uA_in uB_in uA_out cA_out uB_out cB_out d_out d_out_leM strad_fb
        bothTT remA remB eA_uu eA_uc eA_cu eA_cc eB_uu eB_uc eB_cu eB_cc cA_notA2 cA_0_ff mA_1 uA_fb_u uA_fb_c
        cA_1 cA_fb_c cA_fb_u uA_sk_ff cB_0_ff mB_1 uB_fb_u uB_fb_c cB_1 cB_fb_c cB_fb_u uB_sk_ff n_out TT_all
        remA_all remB_all eAa_uu eAa_uc eAa_cu eAa_cc eBa_uu eBa_uc eBa_cu eBa_cc cA_0_ffa mA_all uA_fb_ua
        uA_fb_ca cA_1_all cA_fb_ca cA_fb_ua uA_sk_ffa cB_0_ffa mB_all uB_fb_ua uB_fb_ca cB_1_all cB_fb_ca cB_fb_ua
        uB_sk_ffa hL hmA hmB hbA hbB hk_globA hk_globB hrcA_in hrcB_in hw_tot hw_gt2m hep_all hrcA_all hrcB_all
        hrab_all hra_all hmTT hmFF hmEA hmEB hd_leM_bd hA_sk hB_sk hB_ff huAfbu_1 huBfbu_1 hA_fbu_bd hA_fbc_bd
        hB_fbu_bd hB_fbc_bd huA_in_lb huB_in_lb hAm1 hBm1 hA_tail_fbu hA_tail_fbc hB_tail_fbu hB_tail_fbc hAa_sk
        hBa_sk hBa_ff huAfbu_a huBfbu_a hAa_fbu_bd hAa_fbc_bd hBa_fbu_bd hBa_fbc_bd hAa_c hBa_c hAa_u hBa_u hAa_m1
        hBa_m1 m_eA_uu m_eA_uc m_eA_cu m_eA_cc m_eB_uu m_eB_uc m_eB_cu m_eB_cc m_mA_1 m_uA_fb_u m_uA_fb_c m_cA_1
        m_cA_fb_c m_cA_fb_u m_cA_0_ff m_uA_sk_ff m_mB_1 m_uB_fb_u m_uB_fb_c m_cB_1 m_cB_fb_c m_cB_fb_u m_cB_0_ff
        m_uB_sk_ff (fun h => ⟨hPhi2m.1 h, hPhiD2m.1 h⟩) hPhi2m.2 hPhiD2m.2 hL1_eA hskA_uu.1 hskA_uu.2 hskB_uu.1
        hskB_uu.2 hPhi.1 hPhi.2 (hpS_u.2 hia) (hpS_d.2 hia) (hSd2_b hia)
        (fun h => (hPhiD_disj.1 (Or.inl hia)).1 h) (fun h => (hPhiD_disj.1 (Or.inl hia)).2 h) hremA0 hremB0 hstr0
        (hcAna2_disj.1 (Or.inr hs0)) hAu_in_impl hBu_in_impl hAu_a_impl hBu_a_impl heA_fb_gt
        (fun h => (huA_gt_eff h).1) (fun h => (huA_gt_eff h).2.1)
        (fun h => ((huA_gt_eff h).2.2).elim (fun h1 => h1.2) (fun h1 => by rw [hs0] at h1; cases h1.1)) heA_fb_le
        heB_fb_gt (fun h => (huB_gt_eff h).1) (fun h => (huB_gt_eff h).2.1)
        (fun h => ((huB_gt_eff h).2.2).elim (fun h1 => h1.2) (fun h1 => by rw [hs0] at h1; cases h1.1)) heB_fb_le
        (hd_disj.2 hia).1 (hd_disj.2 hia).2
    · exact arith_c2_a0 L m uA1 cA1 uB1 cB1 uA_in uB_in uA_out cA_out uB_out cB_out d_out d_out_leM strad_fb
        bothTT remA remB eA_uu eA_uc eA_cu eA_cc eB_uu eB_uc eB_cu eB_cc cA_notA2 cA_0_ff mA_1 uA_fb_u uA_fb_c
        cA_1 cA_fb_c cA_fb_u uA_sk_ff cB_0_ff mB_1 uB_fb_u uB_fb_c cB_1 cB_fb_c cB_fb_u uB_sk_ff n_out TT_all
        remA_all remB_all eAa_uu eAa_uc eAa_cu eAa_cc eBa_uu eBa_uc eBa_cu eBa_cc cA_0_ffa mA_all uA_fb_ua
        uA_fb_ca cA_1_all cA_fb_ca cA_fb_ua uA_sk_ffa cB_0_ffa mB_all uB_fb_ua uB_fb_ca cB_1_all cB_fb_ca cB_fb_ua
        uB_sk_ffa hL hmA hmB hbA hbB hk_globA hk_globB hrcA_in hrcB_in hw_tot hw_gt2m hep_all hrcA_all hrcB_all
        hrab_all hra_all hmTT hmFF hmEA hmEB hd_leM_bd hA_sk hB_sk hB_ff huAfbu_1 huBfbu_1 hA_fbu_bd hA_fbc_bd
        hB_fbu_bd hB_fbc_bd huA_in_lb huB_in_lb hAm1 hBm1 hA_tail_fbu hA_tail_fbc hB_tail_fbu hB_tail_fbc hAa_sk
        hBa_sk hBa_ff huAfbu_a huBfbu_a hAa_fbu_bd hAa_fbc_bd hBa_fbu_bd hBa_fbc_bd hAa_c hBa_c hAa_u hBa_u hAa_m1
        hBa_m1 m_eA_uu m_eA_uc m_eA_cu m_eA_cc m_eB_uu m_eB_uc m_eB_cu m_eB_cc m_mA_1 m_uA_fb_u m_uA_fb_c m_cA_1
        m_cA_fb_c m_cA_fb_u m_cA_0_ff m_uA_sk_ff m_mB_1 m_uB_fb_u m_uB_fb_c m_cB_1 m_cB_fb_c m_cB_fb_u m_cB_0_ff
        m_uB_sk_ff (fun h => ⟨hPhi2m.1 h, hPhiD2m.1 h⟩) hPhi2m.2 hPhiD2m.2 hL1_eA hskA_uu.1 hskA_uu.2 hskB_uu.1
        hskB_uu.2 hPhi.1 hPhi.2 hremB0 (hpS_u.1 hia) (hpS_d.1 hia) (hSd2_a hia) (hcAna2_disj.1 (Or.inl hia))
        hremA0 hstr0 (fun h => (hPhiD_disj.1 (Or.inr hs0)).1 h) (fun h => (hPhiD_disj.1 (Or.inr hs0)).2 h)
        hAu_in_impl hBu_in_impl hAu_a_impl hBu_a_impl heA_fb_gt (fun h => (huA_gt_eff h).1)
        (fun h => (huA_gt_eff h).2.1)
        (fun h => ((huA_gt_eff h).2.2).elim (fun h1 => h1.2) (fun h1 => by rw [hs0] at h1; cases h1.1)) heA_fb_le
        heB_fb_gt (fun h => (huB_gt_eff h).1) (fun h => (huB_gt_eff h).2.1)
        (fun h => ((huB_gt_eff h).2.2).elim (fun h1 => h1.2) (fun h1 => by rw [hs0] at h1; cases h1.1)) heB_fb_le
        (hd_disj.1 hia).1 (hd_disj.1 hia).2
  · exact arith_c2_a1 L m uA1 cA1 uB1 cB1 uA_in uB_in uA_out cA_out uB_out cB_out d_out d_out_leM strad_fb bothTT
      remA remB eA_uu eA_uc eA_cu eA_cc eB_uu eB_uc eB_cu eB_cc cA_notA2 cA_0_ff mA_1 uA_fb_u uA_fb_c cA_1 cA_fb_c
      cA_fb_u uA_sk_ff cB_0_ff mB_1 uB_fb_u uB_fb_c cB_1 cB_fb_c cB_fb_u uB_sk_ff n_out TT_all remA_all remB_all
      eAa_uu eAa_uc eAa_cu eAa_cc eBa_uu eBa_uc eBa_cu eBa_cc cA_0_ffa mA_all uA_fb_ua uA_fb_ca cA_1_all cA_fb_ca
      cA_fb_ua uA_sk_ffa cB_0_ffa mB_all uB_fb_ua uB_fb_ca cB_1_all cB_fb_ca cB_fb_ua uB_sk_ffa hL hmA hmB hbA hbB
      hk_globA hk_globB hrcA_in hrcB_in hw_tot hw_gt2m hep_all hrcA_all hrcB_all hrab_all hra_all hmTT hmFF hmEA
      hmEB hd_leM_bd hA_sk hB_sk hB_ff huAfbu_1 huBfbu_1 hA_fbu_bd hA_fbc_bd hB_fbu_bd hB_fbc_bd huA_in_lb
      huB_in_lb hAm1 hBm1 hA_tail_fbu hA_tail_fbc hB_tail_fbu hB_tail_fbc hAa_sk hBa_sk hBa_ff huAfbu_a huBfbu_a
      hAa_fbu_bd hAa_fbc_bd hBa_fbu_bd hBa_fbc_bd hAa_c hBa_c hAa_u hBa_u hAa_m1 hBa_m1 m_eA_uu m_eA_uc m_eA_cu
      m_eA_cc m_eB_uu m_eB_uc m_eB_cu m_eB_cc m_mA_1 m_uA_fb_u m_uA_fb_c m_cA_1 m_cA_fb_c m_cA_fb_u m_cA_0_ff
      m_uA_sk_ff m_mB_1 m_uB_fb_u m_uB_fb_c m_cB_1 m_cB_fb_c m_cB_fb_u m_cB_0_ff m_uB_sk_ff
      (fun h => ⟨hPhi2m.1 h, hPhiD2m.1 h⟩) hPhi2m.2 hPhiD2m.2 hL1_eA hskA_uu.1 hskA_uu.2 hskB_uu.1 hskB_uu.2
      hPhi.1 hPhi.2 hremB0 (hpS_u.1 hisA) (hpS_d.1 hisA) (hSd2_a hisA) (hcAna2_disj.1 (Or.inl hisA)) hremA1 hstr1
      hstre (hPhiD_disj.2 hisA hs1) hAu_in_impl hBu_in_impl hAu_a_impl hBu_a_impl heA_fb_gt
      (fun h => (huA_gt_eff h).1) (fun h => (huA_gt_eff h).2.1)
      (fun h => ((huA_gt_eff h).2.2).elim (fun h1 => by rw [hs1] at h1; cases h1.1) (fun h1 => h1.2)) heA_fb_le
      heB_fb_gt (fun h => (huB_gt_eff h).1) (fun h => (huB_gt_eff h).2.1)
      (fun h => ((huB_gt_eff h).2.2).elim (fun h1 => by rw [hs1] at h1; cases h1.1) (fun h1 => h1.2)) heB_fb_le
      (hd_disj.1 hisA).1 (hd_disj.1 hisA).2
  · have hcr := hcAna2_disj.2 hisB hs1; exact arith_c2_b1 L m uA1 cA1 uB1 cB1 uA_in uB_in uA_out cA_out uB_out
      cB_out d_out d_out_leM strad_fb bothTT remA remB eA_uu eA_uc eA_cu eA_cc eB_uu eB_uc eB_cu eB_cc cA_notA2
      cA_0_ff mA_1 uA_fb_u uA_fb_c cA_1 cA_fb_c cA_fb_u uA_sk_ff cB_0_ff mB_1 uB_fb_u uB_fb_c cB_1 cB_fb_c cB_fb_u
      uB_sk_ff n_out TT_all remA_all remB_all eAa_uu eAa_uc eAa_cu eAa_cc eBa_uu eBa_uc eBa_cu eBa_cc cA_0_ffa
      mA_all uA_fb_ua uA_fb_ca cA_1_all cA_fb_ca cA_fb_ua uA_sk_ffa cB_0_ffa mB_all uB_fb_ua uB_fb_ca cB_1_all
      cB_fb_ca cB_fb_ua uB_sk_ffa hL hmA hmB hbA hbB hk_globA hk_globB hrcA_in hrcB_in hw_tot hw_gt2m hep_all
      hrcA_all hrcB_all hrab_all hra_all hmTT hmFF hmEA hmEB hd_leM_bd hA_sk hB_sk hB_ff huAfbu_1 huBfbu_1
      hA_fbu_bd hA_fbc_bd hB_fbu_bd hB_fbc_bd huA_in_lb huB_in_lb hAm1 hBm1 hA_tail_fbu hA_tail_fbc hB_tail_fbu
      hB_tail_fbc hAa_sk hBa_sk hBa_ff huAfbu_a huBfbu_a hAa_fbu_bd hAa_fbc_bd hBa_fbu_bd hBa_fbc_bd hAa_c hBa_c
      hAa_u hBa_u hAa_m1 hBa_m1 m_eA_uu m_eA_uc m_eA_cu m_eA_cc m_eB_uu m_eB_uc m_eB_cu m_eB_cc m_mA_1 m_uA_fb_u
      m_uA_fb_c m_cA_1 m_cA_fb_c m_cA_fb_u m_cA_0_ff m_uA_sk_ff m_mB_1 m_uB_fb_u m_uB_fb_c m_cB_1 m_cB_fb_c
      m_cB_fb_u m_cB_0_ff m_uB_sk_ff (fun h => ⟨hPhi2m.1 h, hPhiD2m.1 h⟩) hPhi2m.2 hPhiD2m.2 hL1_eA hskA_uu.1
      hskA_uu.2 hskB_uu.1 hskB_uu.2 hPhi.1 hPhi.2 (hpS_u.2 hisB) (hpS_d.2 hisB) (hSd2_b hisB)
      (fun h => (hPhiD_disj.1 (Or.inl hisB)).1 h) (fun h => (hPhiD_disj.1 (Or.inl hisB)).2 h) hremA1 hremB1 hstr1
      hstre hcr.1 hcr.2 hAu_in_impl hBu_in_impl hAu_a_impl hBu_a_impl heA_fb_gt (fun h => (huA_gt_eff h).1)
      (fun h => (huA_gt_eff h).2.1)
      (fun h => ((huA_gt_eff h).2.2).elim (fun h1 => by rw [hs1] at h1; cases h1.1) (fun h1 => h1.2)) heA_fb_le
      heB_fb_gt (fun h => (huB_gt_eff h).1) (fun h => (huB_gt_eff h).2.1)
      (fun h => ((huB_gt_eff h).2.2).elim (fun h1 => by rw [hs1] at h1; cases h1.1) (fun h1 => h1.2)) heB_fb_le
      (hd_disj.2 hisB).1 (hd_disj.2 hisB).2

end PNP.BEGY19RepairedNextFarkasCase2
