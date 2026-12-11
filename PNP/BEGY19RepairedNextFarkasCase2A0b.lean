/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BEGY19RepairedNextFarkasCase2Certs

/-!
# Case-2b (`w* > 2m`) Farkas Leaf Helpers (arith_c2_a0, part b) (BEGY '19 §4)

Kernel-checked Case-2b leaf helpers (3 x 27 branches) for `arith_c2_a0`.

Reference: Mark Braverman, Klim Efremenko, Ran Gelles, and Michael A. Yitayew, *Optimal Short-Circuit
Resilient Formulas* (*CCC 2019*, LIPIcs Vol. 137, pp. 10:1–10:22,
`https://doi.org/10.4230/LIPIcs.CCC.2019.10`; full version `arXiv:1807.05014v2`,
`https://doi.org/10.48550/arXiv.1807.05014`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BEGY19RepairedNextFarkasCase2A0b

open FarkasPos
open PNP.BEGY19RepairedNextFarkasCase2Defs
open PNP.BEGY19RepairedNextFarkasCase2CertsA
open PNP.BEGY19RepairedNextFarkasCase2CertsB
open PNP.BEGY19RepairedNextFarkasCase2CertsC
open PNP.BEGY19RepairedNextFarkasCase2Certs

set_option linter.unusedVariables false

/-- Case-2b leaf helper (`lMode = 1`, `uAskIn = False`). -/
theorem arith_c2_a0_leaf_1_F
    (L m uA1 cA1 uB1 cB1 uA_in uB_in uA_out cA_out uB_out cB_out d_out d_out_leM strad_fb bothTT remA remB eA_uu
      eA_uc eA_cu eA_cc eB_uu eB_uc eB_cu eB_cc cA_notA2 cA_0_ff mA_1 uA_fb_u uA_fb_c cA_1 cA_fb_c cA_fb_u
      uA_sk_ff cB_0_ff mB_1 uB_fb_u uB_fb_c cB_1 cB_fb_c cB_fb_u uB_sk_ff n_out TT_all remA_all remB_all eAa_uu
      eAa_uc eAa_cu eAa_cc eBa_uu eBa_uc eBa_cu eBa_cc cA_0_ffa mA_all uA_fb_ua uA_fb_ca cA_1_all cA_fb_ca
      cA_fb_ua uA_sk_ffa cB_0_ffa mB_all uB_fb_ua uB_fb_ca cB_1_all cB_fb_ca cB_fb_ua uB_sk_ffa : Nat)
    (hL : 1 ≤ L)
    (hmA : uA1 + cA1 = m) (hmB : uB1 + cB1 = m)
    (hbA : cA1 + (cA_notA2 + eA_uc + eA_cc) + cA_out + L ≤ m)
    (hbB : cB1 + ((cB_1 + cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc) + cB_out + L ≤ m)
    (hk_globA : uA1 + eA_uu + eA_uc + eA_cu + eB_uu + eB_uc + eB_cu + 1 ≤
      cB1 + ((cB_1 + cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc) + (cA_notA2 + eA_uc + eA_cc) +
       L)
    (hk_globB : uB1 + eA_uu + eA_uc + eA_cu + eB_uu + eB_uc + eB_cu + 1 ≤
      cA1 + (cA_notA2 + eA_uc + eA_cc) + ((cB_1 + cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc) +
       L)
    (hrcA_in : uA_in + (cA_notA2 + eA_uc + eA_cc) = bothTT + (uA_sk_ff + cA_0_ff) +
      2 * (eA_uu + eA_uc + eA_cu + eA_cc) + (eB_uu + eB_uc + eB_cu + eB_cc) + remA)
    (hrcB_in : uB_in + ((cB_1 + cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc) = bothTT +
      (uA_sk_ff + cA_0_ff) + (eA_uu + eA_uc + eA_cu + eA_cc) + 2 * (eB_uu + eB_uc + eB_cu + eB_cc) + remB)
    (hw_tot : n_out + 2 * bothTT + 2 * (uA_sk_ff + cA_0_ff) + 3 * (eA_uu + eA_uc + eA_cu + eA_cc) +
      3 * (eB_uu + eB_uc + eB_cu + eB_cc) + remA + remB = 3 * m)
    (hw_gt2m : 1 ≤ 2 * bothTT + 2 * (uA_sk_ff + cA_0_ff) + 3 * (eA_uu + eA_uc + eA_cu + eA_cc) +
      3 * (eB_uu + eB_uc + eB_cu + eB_cc) + remA + remB)
    (hep_all : 2 * TT_all + 2 * (uA_sk_ffa + cA_0_ffa) + 3 * (eAa_uu + eAa_uc + eAa_cu + eAa_cc) +
      3 * (eBa_uu + eBa_uc + eBa_cu + eBa_cc) + remA_all + remB_all = 3 * m)
    (hrcA_all : uA_in + (cA_notA2 + eA_uc + eA_cc) + uA_out + cA_out = TT_all + (uA_sk_ffa + cA_0_ffa) +
      2 * (eAa_uu + eAa_uc + eAa_cu + eAa_cc) + (eBa_uu + eBa_uc + eBa_cu + eBa_cc) + remA_all)
    (hrcB_all : uB_in + ((cB_1 + cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc) + uB_out +
       cB_out =
      TT_all + (uA_sk_ffa + cA_0_ffa) + (eAa_uu + eAa_uc + eAa_cu + eAa_cc) +
      2 * (eBa_uu + eBa_uc + eBa_cu + eBa_cc) + remB_all)
    (hrab_all : remB_all ≤ remA_all) (hra_all : remA_all ≤ 1)
    (hmTT : bothTT ≤ TT_all) (hmFF : uA_sk_ff + cA_0_ff ≤ uA_sk_ffa + cA_0_ffa)
    (hmEA : eA_uu + eA_uc + eA_cu + eA_cc ≤ eAa_uu + eAa_uc + eAa_cu + eAa_cc)
    (hmEB : eB_uu + eB_uc + eB_cu + eB_cc ≤ eBa_uu + eBa_uc + eBa_cu + eBa_cc)
    (hd_leM_bd : d_out_leM ≤ d_out)
    (hA_sk : bothTT + (eB_uu + eB_uc + eB_cu + eB_cc) = mA_1 + uA_fb_u + uA_fb_c + cA_1 + cA_fb_c + cA_fb_u)
    (hB_sk : bothTT + (eA_uu + eA_uc + eA_cu + eA_cc) = mB_1 + uB_fb_u + uB_fb_c + cB_1 + cB_fb_c + cB_fb_u)
    (hB_ff : uA_sk_ff + cA_0_ff = uB_sk_ff + cB_0_ff)
    (huAfbu_1 : uA_fb_u ≤ 1) (huBfbu_1 : uB_fb_u ≤ 1)
    (hA_fbu_bd : uA_fb_u + cA_fb_u ≤ eA_cu) (hA_fbc_bd : uA_fb_c + cA_fb_c ≤ eA_uc + eA_cc)
    (hB_fbu_bd : uB_fb_u + cB_fb_u ≤ eB_cu) (hB_fbc_bd : uB_fb_c + cB_fb_c ≤ eB_uc + eB_cc)
    (huA_in_lb : mA_1 + uA_fb_u + uA_fb_c + uA_sk_ff + 2 * eA_uu + eA_uc + eA_cu ≤ uA_in)
    (huB_in_lb : mB_1 + uB_fb_u + uB_fb_c + uB_sk_ff + 2 * eB_uu + eB_uc + eB_cu ≤ uB_in)
    (hAm1 : mA_1 + uA_fb_u + cA_fb_u ≤ cA1) (hBm1 : mB_1 + uB_fb_u + cB_fb_u ≤ cB1)
    (hA_tail_fbu : uA_fb_ua + cA_fb_ua + eA_cu ≤ uA_fb_u + cA_fb_u + eAa_cu + 1)
    (hA_tail_fbc : uA_fb_ca + cA_fb_ca + eA_uc + eA_cc ≤ uA_fb_c + cA_fb_c + eAa_uc + eAa_cc + 1)
    (hB_tail_fbu : uB_fb_ua + cB_fb_ua + eB_cu ≤ uB_fb_u + cB_fb_u + eBa_cu + 1)
    (hB_tail_fbc : uB_fb_ca + cB_fb_ca + eB_uc + eB_cc ≤ uB_fb_c + cB_fb_c + eBa_uc + eBa_cc + 1)
    (hAa_sk : TT_all + (eBa_uu + eBa_uc + eBa_cu + eBa_cc) = mA_all + uA_fb_ua + uA_fb_ca + cA_1_all +
      cA_fb_ca + cA_fb_ua)
    (hBa_sk : TT_all + (eAa_uu + eAa_uc + eAa_cu + eAa_cc) = mB_all + uB_fb_ua + uB_fb_ca + cB_1_all +
      cB_fb_ca + cB_fb_ua)
    (hBa_ff : uA_sk_ffa + cA_0_ffa = uB_sk_ffa + cB_0_ffa)
    (huAfbu_a : uA_fb_ua ≤ 1) (huBfbu_a : uB_fb_ua ≤ 1)
    (hAa_fbu_bd : uA_fb_ua + cA_fb_ua ≤ eAa_cu) (hAa_fbc_bd : uA_fb_ca + cA_fb_ca ≤ eAa_uc + eAa_cc)
    (hBa_fbu_bd : uB_fb_ua + cB_fb_ua ≤ eBa_cu) (hBa_fbc_bd : uB_fb_ca + cB_fb_ca ≤ eBa_uc + eBa_cc)
    (hAa_c : cA_1_all + cA_fb_ca + cA_fb_ua + cA_0_ffa + eAa_cu + 2 * eAa_cc + eAa_uc ≤
      (cA_notA2 + eA_uc + eA_cc) + cA_out)
    (hBa_c : cB_1_all + cB_fb_ca + cB_fb_ua + cB_0_ffa + eBa_cu + 2 * eBa_cc + eBa_uc ≤
      ((cB_1 + cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc) + cB_out)
    (hAa_u : mA_all + uA_fb_ua + uA_fb_ca + uA_sk_ffa + 2 * eAa_uu + eAa_uc + eAa_cu ≤ uA_in + uA_out)
    (hBa_u : mB_all + uB_fb_ua + uB_fb_ca + uB_sk_ffa + 2 * eBa_uu + eBa_uc + eBa_cu ≤ uB_in + uB_out)
    (hAa_m1 : mA_all + uA_fb_ua + cA_fb_ua ≤ cA1) (hBa_m1 : mB_all + uB_fb_ua + cB_fb_ua ≤ cB1)
    (m_eA_uu : eA_uu ≤ eAa_uu) (m_eA_uc : eA_uc ≤ eAa_uc) (m_eA_cu : eA_cu ≤ eAa_cu) (m_eA_cc : eA_cc ≤ eAa_cc)
    (m_eB_uu : eB_uu ≤ eBa_uu) (m_eB_uc : eB_uc ≤ eBa_uc) (m_eB_cu : eB_cu ≤ eBa_cu) (m_eB_cc : eB_cc ≤ eBa_cc)
    (m_mA_1 : mA_1 ≤ mA_all) (m_uA_fb_u : uA_fb_u ≤ uA_fb_ua) (m_uA_fb_c : uA_fb_c ≤ uA_fb_ca)
    (m_cA_1 : cA_1 ≤ cA_1_all) (m_cA_fb_c : cA_fb_c ≤ cA_fb_ca) (m_cA_fb_u : cA_fb_u ≤ cA_fb_ua)
    (m_cA_0_ff : cA_0_ff ≤ cA_0_ffa) (m_uA_sk_ff : uA_sk_ff ≤ uA_sk_ffa)
    (m_mB_1 : mB_1 ≤ mB_all) (m_uB_fb_u : uB_fb_u ≤ uB_fb_ua) (m_uB_fb_c : uB_fb_c ≤ uB_fb_ca)
    (m_cB_1 : cB_1 ≤ cB_1_all) (m_cB_fb_c : cB_fb_c ≤ cB_fb_ca) (m_cB_fb_u : cB_fb_u ≤ cB_fb_ua)
    (m_cB_0_ff : cB_0_ff ≤ cB_0_ffa) (m_uB_sk_ff : uB_sk_ff ≤ uB_sk_ffa)
    (hPhi2m_ev_impl : L % 2 = 0 → 2 * uB1 + 2 ≤ 2 * cA1 + L ∧ 2 * uA1 + 2 ≤ 2 * cB1 + L)
    (hPhi2m_od_impl : L % 2 = 1 → 2 * uB1 + 1 ≤ 2 * cA1 + L)
    (hPhiD2m_od_impl : L % 2 = 1 → 2 * uA1 + 1 ≤ 2 * cB1 + L)
    (hL1_eA_impl : L = 1 → eA_uu + eA_cu ≤ (cB_1 + cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc)
    (hskA_ev_impl : L % 2 = 0 → 2 * uA1 + 2 * mA_1 + 2 * uA_fb_u + 2 * uA_fb_c + 2 * eA_uu + 2 ≤ 2 * cB1 +
       2 * ((cB_1 + cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc) + L)
    (hskA_od_impl : L % 2 = 1 → 2 * uA1 + 2 * mA_1 + 2 * uA_fb_u + 2 * uA_fb_c + 2 * eA_uu + 1 ≤ 2 * cB1 +
       2 * ((cB_1 + cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc) + L)
    (hskB_ev_impl : L % 2 = 0 → 2 * uB1 + 2 * mB_1 + 2 * uB_fb_u + 2 * uB_fb_c + 2 * eB_uu + 2 ≤ 2 * cA1 +
       2 * (cA_notA2 + eA_uc + eA_cc) + L)
    (hskB_od_impl : L % 2 = 1 → 2 * uB1 + 2 * mB_1 + 2 * uB_fb_u + 2 * uB_fb_c + 2 * eB_uu + 1 ≤ 2 * cA1 +
       2 * (cA_notA2 + eA_uc + eA_cc) + L)
    (hPhi_ev_impl : L % 2 = 0 → 2 * uB1 + 2 * uB_in + 2 ≤ 2 * eB_uu + 2 * eB_uc + 2 * cA1 + 2 * cA_notA2 + L)
    (hPhi_od_impl : L % 2 = 1 → 2 * uB1 + 2 * uB_in + 1 ≤ 2 * eB_uu + 2 * eB_uc + 2 * cA1 + 2 * cA_notA2 + L)
    (hremB0 : remB = 0) (hpS_u : uA_out ≤ d_out) (hpS_d : d_out ≤ cA_out)
    (hSd2 : cA_1_all + uA_fb_ca + cA_fb_ca + d_out ≤ cA_1 + uA_fb_c + cA_fb_c + cA_out + d_out_leM + strad_fb)
    (hcAna2 : cA_notA2 = (cA_1 + cA_fb_c + cA_fb_u + cA_0_ff + eA_cu + eA_cc))
    (hremA0 : remA = 0) (hstr0 : strad_fb = 0)
    (hPhiD_ev_impl : L % 2 = 0 → 2 * uA1 + 2 * uA_in + 2 ≤ 2 * eA_uu + 2 * eA_cu + 2 * cB1 + 2 * ((cB_1 +
       cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc) + L)
    (hPhiD_od_impl : L % 2 = 1 → 2 * uA1 + 2 * uA_in + 1 ≤ 2 * eA_uu + 2 * eA_cu + 2 * cB1 + 2 * ((cB_1 +
       cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc) + L)
    (hAu_in_impl : 1 ≤ uA_sk_ff + eA_uu + eA_uc + uA_fb_u + uA_fb_c → cA1 ≤ mA_1 + eA_cu)
    (hBu_in_impl : 1 ≤ uB_sk_ff + eB_uu + eB_uc + uB_fb_u + uB_fb_c → cB1 ≤ mB_1 + eB_cu)
    (hAu_a_impl : 1 ≤ uA_sk_ffa + eAa_uu + eAa_uc + uA_fb_ua + uA_fb_ca → cA1 ≤ mA_all + eAa_cu)
    (hBu_a_impl : 1 ≤ uB_sk_ffa + eBa_uu + eBa_uc + uB_fb_ua + uB_fb_ca → cB1 ≤ mB_all + eBa_cu)
    (heA_fb_gt_impl : m + 1 ≤ uA1 + uA_in → eA_uu + eA_cu + m ≤ uA1 + uA_in + bothTT + (eB_uu + eB_uc + eB_cu +
       eB_cc) + 1)
    (hmA_eq_impl : m + 1 ≤ uA1 + uA_in → mA_all = mA_1)
    (hfbAc_eq_impl : m + 1 ≤ uA1 + uA_in → cA_fb_ua = cA_fb_u)
    (hfbAu_impl : m + 1 ≤ uA1 + uA_in → uA_fb_ua = uA_fb_u)
    (heA_fb_le_impl : uA1 + uA_in ≤ m → eA_uu + eA_cu ≤ bothTT + (eB_uu + eB_uc + eB_cu + eB_cc) + 1)
    (heB_fb_gt_impl : m + 1 ≤ uB1 + uB_in → eB_uu + eB_cu + m ≤ uB1 + uB_in + bothTT + (eA_uu + eA_uc + eA_cu +
       eA_cc) + 1)
    (hmB_eq_impl : m + 1 ≤ uB1 + uB_in → mB_all = mB_1)
    (hfbBc_eq_impl : m + 1 ≤ uB1 + uB_in → cB_fb_ua = cB_fb_u)
    (hfbBu_impl : m + 1 ≤ uB1 + uB_in → uB_fb_ua = uB_fb_u)
    (heB_fb_le_impl : uB1 + uB_in ≤ m → eB_uu + eB_cu ≤ bothTT + (eA_uu + eA_uc + eA_cu + eA_cc) + 1)
    (hd_gt_impl : m + 1 ≤ uA1 + uA_in → d_out_leM = 0)
    (hd_le_impl : uA1 + uA_in ≤ m → uA1 + uA_in + d_out_leM ≤ m ∧ (d_out_leM = d_out ∨ uA1 + uA_in +
       d_out_leM = m))
    (hL2 : 2 ≤ L) (hLev : L % 2 = 0)
    (hAi0 : uA_sk_ff + eA_uu + eA_uc + uA_fb_u + uA_fb_c = 0)
    : False := by
  let env := envC2 L m uA1 cA1 uB1 cB1 uA_in uB_in uA_out cA_out uB_out cB_out d_out d_out_leM strad_fb bothTT
    remA remB eA_uu eA_uc eA_cu eA_cc eB_uu eB_uc eB_cu eB_cc cA_notA2 cA_0_ff mA_1 uA_fb_u uA_fb_c cA_1 cA_fb_c
    cA_fb_u uA_sk_ff cB_0_ff mB_1 uB_fb_u uB_fb_c cB_1 cB_fb_c cB_fb_u uB_sk_ff n_out TT_all remA_all remB_all
    eAa_uu eAa_uc eAa_cu eAa_cc eBa_uu eBa_uc eBa_cu eBa_cc cA_0_ffa mA_all uA_fb_ua uA_fb_ca cA_1_all cA_fb_ca
    cA_fb_ua uA_sk_ffa cB_0_ffa mB_all uB_fb_ua uB_fb_ca cB_1_all cB_fb_ca cB_fb_ua uB_sk_ffa
  have mkH := mkHenC2 L m uA1 cA1 uB1 cB1 uA_in uB_in uA_out cA_out uB_out cB_out d_out d_out_leM strad_fb bothTT
    remA remB eA_uu eA_uc eA_cu eA_cc eB_uu eB_uc eB_cu eB_cc cA_notA2 cA_0_ff mA_1 uA_fb_u uA_fb_c cA_1 cA_fb_c
    cA_fb_u uA_sk_ff cB_0_ff mB_1 uB_fb_u uB_fb_c cB_1 cB_fb_c cB_fb_u uB_sk_ff n_out TT_all remA_all remB_all
    eAa_uu eAa_uc eAa_cu eAa_cc eBa_uu eBa_uc eBa_cu eBa_cc cA_0_ffa mA_all uA_fb_ua uA_fb_ca cA_1_all cA_fb_ca
    cA_fb_ua uA_sk_ffa cB_0_ffa mB_all uB_fb_ua uB_fb_ca cB_1_all cB_fb_ca cB_fb_ua uB_sk_ffa hmA hmB hbA hbB
    hk_globA hk_globB hrcA_in hrcB_in hw_tot hw_gt2m hep_all hrcA_all hrcB_all hrab_all hra_all hmTT hmFF hmEA
    hmEB hd_leM_bd hA_sk hB_sk hB_ff huAfbu_1 huBfbu_1 hA_fbu_bd hA_fbc_bd hB_fbu_bd hB_fbc_bd huA_in_lb huB_in_lb
    hAm1 hBm1 hA_tail_fbu hA_tail_fbc hB_tail_fbu hB_tail_fbc hAa_sk hBa_sk hBa_ff huAfbu_a huBfbu_a hAa_fbu_bd
    hAa_fbc_bd hBa_fbu_bd hBa_fbc_bd hAa_c hBa_c hAa_u hBa_u hAa_m1 hBa_m1 m_eA_uu m_eA_uc m_eA_cu m_eA_cc m_eB_uu
    m_eB_uc m_eB_cu m_eB_cc m_mA_1 m_uA_fb_u m_uA_fb_c m_cA_1 m_cA_fb_c m_cA_fb_u m_cA_0_ff m_uA_sk_ff m_mB_1
    m_uB_fb_u m_uB_fb_c m_cB_1 m_cB_fb_c m_cB_fb_u m_cB_0_ff m_uB_sk_ff
  have hBu_in_d : (1 ≤ uB_sk_ff + eB_uu + eB_uc + uB_fb_u + uB_fb_c) ∨
      (uB_sk_ff + eB_uu + eB_uc + uB_fb_u + uB_fb_c = 0) :=
    (Nat.eq_zero_or_pos _).elim Or.inr Or.inl
  have hAu_a_d : (1 ≤ uA_sk_ffa + eAa_uu + eAa_uc + uA_fb_ua + uA_fb_ca) ∨
      (uA_sk_ffa + eAa_uu + eAa_uc + uA_fb_ua + uA_fb_ca = 0) :=
    (Nat.eq_zero_or_pos _).elim Or.inr Or.inl
  have hBu_a_d : (1 ≤ uB_sk_ffa + eBa_uu + eBa_uc + uB_fb_ua + uB_fb_ca) ∨
      (uB_sk_ffa + eBa_uu + eBa_uc + uB_fb_ua + uB_fb_ca = 0) :=
    (Nat.eq_zero_or_pos _).elim Or.inr Or.inl
  have hAgt_d : (m + 1 ≤ uA1 + uA_in) ∨ (uA1 + uA_in ≤ m) := Nat.lt_or_ge m (uA1 + uA_in)
  have hBgt_d : (m + 1 ≤ uB1 + uB_in) ∨ (uB1 + uB_in ≤ m) := Nat.lt_or_ge m (uB1 + uB_in)
  rcases hBu_in_d with hBi1 | hBi0
  · rcases hAu_a_d with hAa1 | hAa0
    · have hBa1 := c2_mono_sk uB_sk_ff eB_uu eB_uc uB_fb_u uB_fb_c
        uB_sk_ffa eBa_uu eBa_uc uB_fb_ua uB_fb_ca
        m_uB_sk_ff m_eB_uu m_eB_uc m_uB_fb_u m_uB_fb_c hBi1
      rcases hAgt_d with hAgt | hAle
      · rcases hBgt_d with hBgt | hBle
        · have hd0 := hd_gt_impl hAgt
          exact checkCert_sound env tblC2
            (enC2 ⟨true, 1, false, false, true, true, true, true, true, 0⟩) (mkH
 ⟨true, 1, false, false, true, true, true, true, true, 0⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
              (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC (fun _ => hskB_ev_impl hLev)
              bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
              (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC (fun _ => hd0)
              (fun _ h => bC h) (fun h _ => bC h) nC (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
              (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev)
              bC (fun h _ => bC h) (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h)
              (fun _ h _ => bC h) (fun _ h _ => bC h) bC (fun _ => hAi0) (fun _ => ⟨hBi1, hBu_in_impl hBi1⟩) bC
              (fun _ => ⟨hAgt, heA_fb_gt_impl hAgt, hmA_eq_impl hAgt, hfbAc_eq_impl hAgt⟩) bC
              (fun _ _ => hfbAu_impl hAgt) (fun _ h => bC h)
              (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
              (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
              (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_143 c2Chk_72
        · have hd0 := hd_gt_impl hAgt
          exact checkCert_sound env tblC2
            (enC2 ⟨true, 1, false, false, true, true, true, true, false, 0⟩) (mkH
 ⟨true, 1, false, false, true, true, true, true, false, 0⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
              (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC (fun _ => hskB_ev_impl hLev)
              bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
              (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC (fun _ => hd0)
              (fun _ h => bC h) (fun h _ => bC h) nC (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
              (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev)
              bC (fun h _ => bC h) (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h)
              (fun _ h _ => bC h) (fun _ h _ => bC h) bC (fun _ => hAi0) (fun _ => ⟨hBi1, hBu_in_impl hBi1⟩) bC
              (fun _ => ⟨hAgt, heA_fb_gt_impl hAgt, hmA_eq_impl hAgt, hfbAc_eq_impl hAgt⟩) bC
              (fun _ _ => hfbAu_impl hAgt) (fun _ h => bC h) bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩)
              (fun h _ => bC h) (fun h _ => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
              (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_142 c2Chk_73
      · rcases hBgt_d with hBgt | hBle
        · rcases hd_le_impl hAle with ⟨hd_m, hd_eq | hd_m2⟩
          · exact checkCert_sound env tblC2
              (enC2 ⟨true, 1, false, false, true, true, true, false, true, 1⟩) (mkH
 ⟨true, 1, false, false, true, true, true, false, true, 1⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h) (fun _ => hd_eq)
                (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                (fun _ h _ => bC h) bC (fun _ => hAi0) (fun _ => ⟨hBi1, hBu_in_impl hBi1⟩) bC
                bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
                (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_140 c2Chk_74
          · exact checkCert_sound env tblC2
              (enC2 ⟨true, 1, false, false, true, true, true, false, true, 2⟩) (mkH
 ⟨true, 1, false, false, true, true, true, false, true, 2⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h) nC
                (fun _ _ => hd_m2) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                (fun _ h _ => bC h) bC (fun _ => hAi0) (fun _ => ⟨hBi1, hBu_in_impl hBi1⟩) bC
                bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
                (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_141 c2Chk_75
        · rcases hd_le_impl hAle with ⟨hd_m, hd_eq | hd_m2⟩
          · exact checkCert_sound env tblC2
              (enC2 ⟨true, 1, false, false, true, true, true, false, false, 1⟩) (mkH
 ⟨true, 1, false, false, true, true, true, false, false, 1⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h) (fun _ => hd_eq)
                (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                (fun _ h _ => bC h) bC (fun _ => hAi0) (fun _ => ⟨hBi1, hBu_in_impl hBi1⟩) bC
                bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩) (fun h _ => bC h) (fun h _ => bC h)
                (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_138 c2Chk_76
          · exact checkCert_sound env tblC2
              (enC2 ⟨true, 1, false, false, true, true, true, false, false, 2⟩) (mkH
 ⟨true, 1, false, false, true, true, true, false, false, 2⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h) nC
                (fun _ _ => hd_m2) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                (fun _ h _ => bC h) bC (fun _ => hAi0) (fun _ => ⟨hBi1, hBu_in_impl hBi1⟩) bC
                bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩) (fun h _ => bC h) (fun h _ => bC h)
                (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_139 c2Chk_77
    · have hBa1 := c2_mono_sk uB_sk_ff eB_uu eB_uc uB_fb_u uB_fb_c
        uB_sk_ffa eBa_uu eBa_uc uB_fb_ua uB_fb_ca
        m_uB_sk_ff m_eB_uu m_eB_uc m_uB_fb_u m_uB_fb_c hBi1
      rcases hAgt_d with hAgt | hAle
      · rcases hBgt_d with hBgt | hBle
        · have hd0 := hd_gt_impl hAgt
          exact checkCert_sound env tblC2
            (enC2 ⟨true, 1, false, false, true, false, true, true, true, 0⟩) (mkH
 ⟨true, 1, false, false, true, false, true, true, true, 0⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
              (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC (fun _ => hskB_ev_impl hLev)
              bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
              (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC (fun _ => hd0)
              (fun _ h => bC h) (fun h _ => bC h) nC (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
              (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev)
              bC (fun h _ => bC h) (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h)
              (fun _ h _ => bC h) (fun _ h _ => bC h) bC (fun _ => hAi0) (fun _ => ⟨hBi1, hBu_in_impl hBi1⟩) bC
              (fun _ => ⟨hAgt, heA_fb_gt_impl hAgt, hmA_eq_impl hAgt, hfbAc_eq_impl hAgt⟩) bC
              (fun _ _ => hfbAu_impl hAgt) (fun _ h => bC h)
              (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
              (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) bC (fun _ => hAa0)
              (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_137 c2Chk_78
        · have hd0 := hd_gt_impl hAgt
          exact checkCert_sound env tblC2
            (enC2 ⟨true, 1, false, false, true, false, true, true, false, 0⟩) (mkH
 ⟨true, 1, false, false, true, false, true, true, false, 0⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
              (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC (fun _ => hskB_ev_impl hLev)
              bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
              (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC (fun _ => hd0)
              (fun _ h => bC h) (fun h _ => bC h) nC (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
              (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev)
              bC (fun h _ => bC h) (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h)
              (fun _ h _ => bC h) (fun _ h _ => bC h) bC (fun _ => hAi0) (fun _ => ⟨hBi1, hBu_in_impl hBi1⟩) bC
              (fun _ => ⟨hAgt, heA_fb_gt_impl hAgt, hmA_eq_impl hAgt, hfbAc_eq_impl hAgt⟩) bC
              (fun _ _ => hfbAu_impl hAgt) (fun _ h => bC h) bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩)
              (fun h _ => bC h) (fun h _ => bC h) bC (fun _ => hAa0) (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC
              ) c2Cert_136 c2Chk_79
      · rcases hBgt_d with hBgt | hBle
        · rcases hd_le_impl hAle with ⟨hd_m, hd_eq | hd_m2⟩
          · exact checkCert_sound env tblC2
              (enC2 ⟨true, 1, false, false, true, false, true, false, true, 1⟩) (mkH
 ⟨true, 1, false, false, true, false, true, false, true, 1⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h) (fun _ => hd_eq)
                (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                (fun _ h _ => bC h) bC (fun _ => hAi0) (fun _ => ⟨hBi1, hBu_in_impl hBi1⟩) bC
                bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) bC (fun _ => hAa0)
                (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_134 c2Chk_80
          · exact checkCert_sound env tblC2
              (enC2 ⟨true, 1, false, false, true, false, true, false, true, 2⟩) (mkH
 ⟨true, 1, false, false, true, false, true, false, true, 2⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h) nC
                (fun _ _ => hd_m2) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                (fun _ h _ => bC h) bC (fun _ => hAi0) (fun _ => ⟨hBi1, hBu_in_impl hBi1⟩) bC
                bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) bC (fun _ => hAa0)
                (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_135 c2Chk_81
        · rcases hd_le_impl hAle with ⟨hd_m, hd_eq | hd_m2⟩
          · exact checkCert_sound env tblC2
              (enC2 ⟨true, 1, false, false, true, false, true, false, false, 1⟩) (mkH
 ⟨true, 1, false, false, true, false, true, false, false, 1⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h) (fun _ => hd_eq)
                (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                (fun _ h _ => bC h) bC (fun _ => hAi0) (fun _ => ⟨hBi1, hBu_in_impl hBi1⟩) bC
                bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩) (fun h _ => bC h) (fun h _ => bC h) bC (fun _ => hAa0)
                (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_132 c2Chk_82
          · exact checkCert_sound env tblC2
              (enC2 ⟨true, 1, false, false, true, false, true, false, false, 2⟩) (mkH
 ⟨true, 1, false, false, true, false, true, false, false, 2⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h) nC
                (fun _ _ => hd_m2) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                (fun _ h _ => bC h) bC (fun _ => hAi0) (fun _ => ⟨hBi1, hBu_in_impl hBi1⟩) bC
                bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩) (fun h _ => bC h) (fun h _ => bC h) bC (fun _ => hAa0)
                (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_133 c2Chk_83
  · rcases hAu_a_d with hAa1 | hAa0
    · rcases hBu_a_d with hBa1 | hBa0
      · rcases hAgt_d with hAgt | hAle
        · rcases hBgt_d with hBgt | hBle
          · have hd0 := hd_gt_impl hAgt
            exact checkCert_sound env tblC2
              (enC2 ⟨true, 1, false, false, false, true, true, true, true, 0⟩) (mkH
 ⟨true, 1, false, false, false, true, true, true, true, 0⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                (fun _ => hpS_u) (fun _ => hpS_d) bC bC (fun _ => hd0) (fun _ h => bC h) (fun h _ => bC h) nC
                (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                (fun _ => ⟨hAgt, heA_fb_gt_impl hAgt, hmA_eq_impl hAgt, hfbAc_eq_impl hAgt⟩) bC
                (fun _ _ => hfbAu_impl hAgt) (fun _ h => bC h)
                (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
                (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_131 c2Chk_84
          · have hd0 := hd_gt_impl hAgt
            exact checkCert_sound env tblC2
              (enC2 ⟨true, 1, false, false, false, true, true, true, false, 0⟩) (mkH
 ⟨true, 1, false, false, false, true, true, true, false, 0⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                (fun _ => hpS_u) (fun _ => hpS_d) bC bC (fun _ => hd0) (fun _ h => bC h) (fun h _ => bC h) nC
                (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                (fun _ => ⟨hAgt, heA_fb_gt_impl hAgt, hmA_eq_impl hAgt, hfbAc_eq_impl hAgt⟩) bC
                (fun _ _ => hfbAu_impl hAgt) (fun _ h => bC h) bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩)
                (fun h _ => bC h) (fun h _ => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
                (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_130 c2Chk_85
        · rcases hBgt_d with hBgt | hBle
          · rcases hd_le_impl hAle with ⟨hd_m, hd_eq | hd_m2⟩
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 1, false, false, false, true, true, false, true, 1⟩) (mkH
 ⟨true, 1, false, false, false, true, true, false, true, 1⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                  (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                  (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                  (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                  (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h) (fun _ => hd_eq)
                  (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                  (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                  (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                  (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                  bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                  (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
                  (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_128 c2Chk_86
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 1, false, false, false, true, true, false, true, 2⟩) (mkH
 ⟨true, 1, false, false, false, true, true, false, true, 2⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                  (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                  (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                  (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                  (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h) nC
                  (fun _ _ => hd_m2) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                  (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                  (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                  (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                  bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                  (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
                  (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_129 c2Chk_87
          · rcases hd_le_impl hAle with ⟨hd_m, hd_eq | hd_m2⟩
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 1, false, false, false, true, true, false, false, 1⟩) (mkH
 ⟨true, 1, false, false, false, true, true, false, false, 1⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                  (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                  (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                  (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                  (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h) (fun _ => hd_eq)
                  (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                  (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                  (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                  (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                  bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_126 c2Chk_88
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 1, false, false, false, true, true, false, false, 2⟩) (mkH
 ⟨true, 1, false, false, false, true, true, false, false, 2⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                  (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                  (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                  (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                  (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h) nC
                  (fun _ _ => hd_m2) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                  (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                  (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                  (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                  bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_127 c2Chk_89
      · rcases hAgt_d with hAgt | hAle
        · rcases hBgt_d with hBgt | hBle
          · have hd0 := hd_gt_impl hAgt
            exact checkCert_sound env tblC2
              (enC2 ⟨true, 1, false, false, false, true, false, true, true, 0⟩) (mkH
 ⟨true, 1, false, false, false, true, false, true, true, 0⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                (fun _ => hpS_u) (fun _ => hpS_d) bC bC (fun _ => hd0) (fun _ h => bC h) (fun h _ => bC h) nC
                (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                (fun _ => ⟨hAgt, heA_fb_gt_impl hAgt, hmA_eq_impl hAgt, hfbAc_eq_impl hAgt⟩) bC
                (fun _ _ => hfbAu_impl hAgt) (fun _ h => bC h)
                (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
                bC (fun _ => hBa0)) c2Cert_125 c2Chk_90
          · have hd0 := hd_gt_impl hAgt
            exact checkCert_sound env tblC2
              (enC2 ⟨true, 1, false, false, false, true, false, true, false, 0⟩) (mkH
 ⟨true, 1, false, false, false, true, false, true, false, 0⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                (fun _ => hpS_u) (fun _ => hpS_d) bC bC (fun _ => hd0) (fun _ h => bC h) (fun h _ => bC h) nC
                (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                (fun _ => ⟨hAgt, heA_fb_gt_impl hAgt, hmA_eq_impl hAgt, hfbAc_eq_impl hAgt⟩) bC
                (fun _ _ => hfbAu_impl hAgt) (fun _ h => bC h) bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩)
                (fun h _ => bC h) (fun h _ => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC bC (fun _ => hBa0)
                ) c2Cert_124 c2Chk_91
        · rcases hBgt_d with hBgt | hBle
          · rcases hd_le_impl hAle with ⟨hd_m, hd_eq | hd_m2⟩
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 1, false, false, false, true, false, false, true, 1⟩) (mkH
 ⟨true, 1, false, false, false, true, false, false, true, 1⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                  (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                  (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                  (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                  (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h) (fun _ => hd_eq)
                  (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                  (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                  (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                  (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                  bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                  (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
                  bC (fun _ => hBa0)) c2Cert_122 c2Chk_92
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 1, false, false, false, true, false, false, true, 2⟩) (mkH
 ⟨true, 1, false, false, false, true, false, false, true, 2⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                  (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                  (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                  (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                  (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h) nC
                  (fun _ _ => hd_m2) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                  (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                  (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                  (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                  bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                  (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
                  bC (fun _ => hBa0)) c2Cert_123 c2Chk_93
          · rcases hd_le_impl hAle with ⟨hd_m, hd_eq | hd_m2⟩
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 1, false, false, false, true, false, false, false, 1⟩) (mkH
 ⟨true, 1, false, false, false, true, false, false, false, 1⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                  (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                  (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                  (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                  (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h) (fun _ => hd_eq)
                  (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                  (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                  (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                  (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                  bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC bC (fun _ => hBa0)) c2Cert_120 c2Chk_94
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 1, false, false, false, true, false, false, false, 2⟩) (mkH
 ⟨true, 1, false, false, false, true, false, false, false, 2⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                  (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                  (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                  (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                  (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h) nC
                  (fun _ _ => hd_m2) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                  (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                  (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                  (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                  bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC bC (fun _ => hBa0)) c2Cert_121 c2Chk_95
    · rcases hBu_a_d with hBa1 | hBa0
      · rcases hAgt_d with hAgt | hAle
        · rcases hBgt_d with hBgt | hBle
          · have hd0 := hd_gt_impl hAgt
            exact checkCert_sound env tblC2
              (enC2 ⟨true, 1, false, false, false, false, true, true, true, 0⟩) (mkH
 ⟨true, 1, false, false, false, false, true, true, true, 0⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                (fun _ => hpS_u) (fun _ => hpS_d) bC bC (fun _ => hd0) (fun _ h => bC h) (fun h _ => bC h) nC
                (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                (fun _ => ⟨hAgt, heA_fb_gt_impl hAgt, hmA_eq_impl hAgt, hfbAc_eq_impl hAgt⟩) bC
                (fun _ _ => hfbAu_impl hAgt) (fun _ h => bC h)
                (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) bC (fun _ => hAa0)
                (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_119 c2Chk_96
          · have hd0 := hd_gt_impl hAgt
            exact checkCert_sound env tblC2
              (enC2 ⟨true, 1, false, false, false, false, true, true, false, 0⟩) (mkH
 ⟨true, 1, false, false, false, false, true, true, false, 0⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                (fun _ => hpS_u) (fun _ => hpS_d) bC bC (fun _ => hd0) (fun _ h => bC h) (fun h _ => bC h) nC
                (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                (fun _ => ⟨hAgt, heA_fb_gt_impl hAgt, hmA_eq_impl hAgt, hfbAc_eq_impl hAgt⟩) bC
                (fun _ _ => hfbAu_impl hAgt) (fun _ h => bC h) bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩)
                (fun h _ => bC h) (fun h _ => bC h) bC (fun _ => hAa0) (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC
                ) c2Cert_118 c2Chk_97
        · rcases hBgt_d with hBgt | hBle
          · rcases hd_le_impl hAle with ⟨hd_m, hd_eq | hd_m2⟩
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 1, false, false, false, false, true, false, true, 1⟩) (mkH
 ⟨true, 1, false, false, false, false, true, false, true, 1⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                  (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                  (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                  (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                  (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h) (fun _ => hd_eq)
                  (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                  (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                  (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                  (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                  bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                  (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) bC (fun _ => hAa0)
                  (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_116 c2Chk_98
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 1, false, false, false, false, true, false, true, 2⟩) (mkH
 ⟨true, 1, false, false, false, false, true, false, true, 2⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                  (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                  (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                  (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                  (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h) nC
                  (fun _ _ => hd_m2) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                  (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                  (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                  (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                  bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                  (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) bC (fun _ => hAa0)
                  (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_117 c2Chk_99
          · rcases hd_le_impl hAle with ⟨hd_m, hd_eq | hd_m2⟩
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 1, false, false, false, false, true, false, false, 1⟩) (mkH
 ⟨true, 1, false, false, false, false, true, false, false, 1⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                  (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                  (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                  (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                  (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h) (fun _ => hd_eq)
                  (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                  (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                  (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                  (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                  bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩) (fun h _ => bC h) (fun h _ => bC h) bC (fun _ => hAa0)
                  (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_114 c2Chk_100
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 1, false, false, false, false, true, false, false, 2⟩) (mkH
 ⟨true, 1, false, false, false, false, true, false, false, 2⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                  (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                  (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                  (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                  (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h) nC
                  (fun _ _ => hd_m2) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                  (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                  (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                  (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                  bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩) (fun h _ => bC h) (fun h _ => bC h) bC (fun _ => hAa0)
                  (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_115 c2Chk_101
      · rcases hAgt_d with hAgt | hAle
        · rcases hBgt_d with hBgt | hBle
          · have hd0 := hd_gt_impl hAgt
            exact checkCert_sound env tblC2
              (enC2 ⟨true, 1, false, false, false, false, false, true, true, 0⟩) (mkH
 ⟨true, 1, false, false, false, false, false, true, true, 0⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                (fun _ => hpS_u) (fun _ => hpS_d) bC bC (fun _ => hd0) (fun _ h => bC h) (fun h _ => bC h) nC
                (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                (fun _ => ⟨hAgt, heA_fb_gt_impl hAgt, hmA_eq_impl hAgt, hfbAc_eq_impl hAgt⟩) bC
                (fun _ _ => hfbAu_impl hAgt) (fun _ h => bC h)
                (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) bC (fun _ => hAa0) bC (fun _ => hBa0)
                ) c2Cert_113 c2Chk_102
          · have hd0 := hd_gt_impl hAgt
            exact checkCert_sound env tblC2
              (enC2 ⟨true, 1, false, false, false, false, false, true, false, 0⟩) (mkH
 ⟨true, 1, false, false, false, false, false, true, false, 0⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                (fun _ => hpS_u) (fun _ => hpS_d) bC bC (fun _ => hd0) (fun _ h => bC h) (fun h _ => bC h) nC
                (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                (fun _ => ⟨hAgt, heA_fb_gt_impl hAgt, hmA_eq_impl hAgt, hfbAc_eq_impl hAgt⟩) bC
                (fun _ _ => hfbAu_impl hAgt) (fun _ h => bC h) bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩)
                (fun h _ => bC h) (fun h _ => bC h) bC (fun _ => hAa0) bC (fun _ => hBa0)) c2Cert_112 c2Chk_103
        · rcases hBgt_d with hBgt | hBle
          · rcases hd_le_impl hAle with ⟨hd_m, hd_eq | hd_m2⟩
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 1, false, false, false, false, false, false, true, 1⟩) (mkH
 ⟨true, 1, false, false, false, false, false, false, true, 1⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                  (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                  (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                  (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                  (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h) (fun _ => hd_eq)
                  (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                  (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                  (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                  (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                  bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                  (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) bC (fun _ => hAa0) bC (fun _ => hBa0)
                  ) c2Cert_110 c2Chk_104
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 1, false, false, false, false, false, false, true, 2⟩) (mkH
 ⟨true, 1, false, false, false, false, false, false, true, 2⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                  (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                  (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                  (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                  (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h) nC
                  (fun _ _ => hd_m2) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                  (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                  (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                  (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                  bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                  (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) bC (fun _ => hAa0) bC (fun _ => hBa0)
                  ) c2Cert_111 c2Chk_105
          · rcases hd_le_impl hAle with ⟨hd_m, hd_eq | hd_m2⟩
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 1, false, false, false, false, false, false, false, 1⟩) (mkH
 ⟨true, 1, false, false, false, false, false, false, false, 1⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                  (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                  (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                  (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                  (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h) (fun _ => hd_eq)
                  (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                  (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                  (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                  (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                  bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩) (fun h _ => bC h) (fun h _ => bC h) bC (fun _ => hAa0)
                  bC (fun _ => hBa0)) c2Cert_108 c2Chk_106
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 1, false, false, false, false, false, false, false, 2⟩) (mkH
 ⟨true, 1, false, false, false, false, false, false, false, 2⟩ nC (fun _ => ⟨hL2, hLev⟩) nC
                  (fun _ => hPhi2m_ev_impl hLev) bC bC nC (fun _ => hskA_ev_impl hLev) bC
                  (fun _ => hskB_ev_impl hLev) bC (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                  (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                  (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h) nC
                  (fun _ _ => hd_m2) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                  (fun h _ => bC h) (fun h _ => bC h) (fun _ => hPhi_ev_impl hLev) bC (fun h _ => bC h)
                  (fun _ _ => hPhiD_ev_impl hLev) (fun _ h => bC h) (fun _ h => bC h) (fun _ h _ => bC h)
                  (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                  bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩) (fun h _ => bC h) (fun h _ => bC h) bC (fun _ => hAa0)
                  bC (fun _ => hBa0)) c2Cert_109 c2Chk_107

/-- Case-2b leaf helper (`lMode = 2`, `uAskIn = True`). -/
theorem arith_c2_a0_leaf_2_T
    (L m uA1 cA1 uB1 cB1 uA_in uB_in uA_out cA_out uB_out cB_out d_out d_out_leM strad_fb bothTT remA remB eA_uu
      eA_uc eA_cu eA_cc eB_uu eB_uc eB_cu eB_cc cA_notA2 cA_0_ff mA_1 uA_fb_u uA_fb_c cA_1 cA_fb_c cA_fb_u
      uA_sk_ff cB_0_ff mB_1 uB_fb_u uB_fb_c cB_1 cB_fb_c cB_fb_u uB_sk_ff n_out TT_all remA_all remB_all eAa_uu
      eAa_uc eAa_cu eAa_cc eBa_uu eBa_uc eBa_cu eBa_cc cA_0_ffa mA_all uA_fb_ua uA_fb_ca cA_1_all cA_fb_ca
      cA_fb_ua uA_sk_ffa cB_0_ffa mB_all uB_fb_ua uB_fb_ca cB_1_all cB_fb_ca cB_fb_ua uB_sk_ffa : Nat)
    (hL : 1 ≤ L)
    (hmA : uA1 + cA1 = m) (hmB : uB1 + cB1 = m)
    (hbA : cA1 + (cA_notA2 + eA_uc + eA_cc) + cA_out + L ≤ m)
    (hbB : cB1 + ((cB_1 + cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc) + cB_out + L ≤ m)
    (hk_globA : uA1 + eA_uu + eA_uc + eA_cu + eB_uu + eB_uc + eB_cu + 1 ≤
      cB1 + ((cB_1 + cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc) + (cA_notA2 + eA_uc + eA_cc) +
       L)
    (hk_globB : uB1 + eA_uu + eA_uc + eA_cu + eB_uu + eB_uc + eB_cu + 1 ≤
      cA1 + (cA_notA2 + eA_uc + eA_cc) + ((cB_1 + cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc) +
       L)
    (hrcA_in : uA_in + (cA_notA2 + eA_uc + eA_cc) = bothTT + (uA_sk_ff + cA_0_ff) +
      2 * (eA_uu + eA_uc + eA_cu + eA_cc) + (eB_uu + eB_uc + eB_cu + eB_cc) + remA)
    (hrcB_in : uB_in + ((cB_1 + cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc) = bothTT +
      (uA_sk_ff + cA_0_ff) + (eA_uu + eA_uc + eA_cu + eA_cc) + 2 * (eB_uu + eB_uc + eB_cu + eB_cc) + remB)
    (hw_tot : n_out + 2 * bothTT + 2 * (uA_sk_ff + cA_0_ff) + 3 * (eA_uu + eA_uc + eA_cu + eA_cc) +
      3 * (eB_uu + eB_uc + eB_cu + eB_cc) + remA + remB = 3 * m)
    (hw_gt2m : 1 ≤ 2 * bothTT + 2 * (uA_sk_ff + cA_0_ff) + 3 * (eA_uu + eA_uc + eA_cu + eA_cc) +
      3 * (eB_uu + eB_uc + eB_cu + eB_cc) + remA + remB)
    (hep_all : 2 * TT_all + 2 * (uA_sk_ffa + cA_0_ffa) + 3 * (eAa_uu + eAa_uc + eAa_cu + eAa_cc) +
      3 * (eBa_uu + eBa_uc + eBa_cu + eBa_cc) + remA_all + remB_all = 3 * m)
    (hrcA_all : uA_in + (cA_notA2 + eA_uc + eA_cc) + uA_out + cA_out = TT_all + (uA_sk_ffa + cA_0_ffa) +
      2 * (eAa_uu + eAa_uc + eAa_cu + eAa_cc) + (eBa_uu + eBa_uc + eBa_cu + eBa_cc) + remA_all)
    (hrcB_all : uB_in + ((cB_1 + cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc) + uB_out +
       cB_out =
      TT_all + (uA_sk_ffa + cA_0_ffa) + (eAa_uu + eAa_uc + eAa_cu + eAa_cc) +
      2 * (eBa_uu + eBa_uc + eBa_cu + eBa_cc) + remB_all)
    (hrab_all : remB_all ≤ remA_all) (hra_all : remA_all ≤ 1)
    (hmTT : bothTT ≤ TT_all) (hmFF : uA_sk_ff + cA_0_ff ≤ uA_sk_ffa + cA_0_ffa)
    (hmEA : eA_uu + eA_uc + eA_cu + eA_cc ≤ eAa_uu + eAa_uc + eAa_cu + eAa_cc)
    (hmEB : eB_uu + eB_uc + eB_cu + eB_cc ≤ eBa_uu + eBa_uc + eBa_cu + eBa_cc)
    (hd_leM_bd : d_out_leM ≤ d_out)
    (hA_sk : bothTT + (eB_uu + eB_uc + eB_cu + eB_cc) = mA_1 + uA_fb_u + uA_fb_c + cA_1 + cA_fb_c + cA_fb_u)
    (hB_sk : bothTT + (eA_uu + eA_uc + eA_cu + eA_cc) = mB_1 + uB_fb_u + uB_fb_c + cB_1 + cB_fb_c + cB_fb_u)
    (hB_ff : uA_sk_ff + cA_0_ff = uB_sk_ff + cB_0_ff)
    (huAfbu_1 : uA_fb_u ≤ 1) (huBfbu_1 : uB_fb_u ≤ 1)
    (hA_fbu_bd : uA_fb_u + cA_fb_u ≤ eA_cu) (hA_fbc_bd : uA_fb_c + cA_fb_c ≤ eA_uc + eA_cc)
    (hB_fbu_bd : uB_fb_u + cB_fb_u ≤ eB_cu) (hB_fbc_bd : uB_fb_c + cB_fb_c ≤ eB_uc + eB_cc)
    (huA_in_lb : mA_1 + uA_fb_u + uA_fb_c + uA_sk_ff + 2 * eA_uu + eA_uc + eA_cu ≤ uA_in)
    (huB_in_lb : mB_1 + uB_fb_u + uB_fb_c + uB_sk_ff + 2 * eB_uu + eB_uc + eB_cu ≤ uB_in)
    (hAm1 : mA_1 + uA_fb_u + cA_fb_u ≤ cA1) (hBm1 : mB_1 + uB_fb_u + cB_fb_u ≤ cB1)
    (hA_tail_fbu : uA_fb_ua + cA_fb_ua + eA_cu ≤ uA_fb_u + cA_fb_u + eAa_cu + 1)
    (hA_tail_fbc : uA_fb_ca + cA_fb_ca + eA_uc + eA_cc ≤ uA_fb_c + cA_fb_c + eAa_uc + eAa_cc + 1)
    (hB_tail_fbu : uB_fb_ua + cB_fb_ua + eB_cu ≤ uB_fb_u + cB_fb_u + eBa_cu + 1)
    (hB_tail_fbc : uB_fb_ca + cB_fb_ca + eB_uc + eB_cc ≤ uB_fb_c + cB_fb_c + eBa_uc + eBa_cc + 1)
    (hAa_sk : TT_all + (eBa_uu + eBa_uc + eBa_cu + eBa_cc) = mA_all + uA_fb_ua + uA_fb_ca + cA_1_all +
      cA_fb_ca + cA_fb_ua)
    (hBa_sk : TT_all + (eAa_uu + eAa_uc + eAa_cu + eAa_cc) = mB_all + uB_fb_ua + uB_fb_ca + cB_1_all +
      cB_fb_ca + cB_fb_ua)
    (hBa_ff : uA_sk_ffa + cA_0_ffa = uB_sk_ffa + cB_0_ffa)
    (huAfbu_a : uA_fb_ua ≤ 1) (huBfbu_a : uB_fb_ua ≤ 1)
    (hAa_fbu_bd : uA_fb_ua + cA_fb_ua ≤ eAa_cu) (hAa_fbc_bd : uA_fb_ca + cA_fb_ca ≤ eAa_uc + eAa_cc)
    (hBa_fbu_bd : uB_fb_ua + cB_fb_ua ≤ eBa_cu) (hBa_fbc_bd : uB_fb_ca + cB_fb_ca ≤ eBa_uc + eBa_cc)
    (hAa_c : cA_1_all + cA_fb_ca + cA_fb_ua + cA_0_ffa + eAa_cu + 2 * eAa_cc + eAa_uc ≤
      (cA_notA2 + eA_uc + eA_cc) + cA_out)
    (hBa_c : cB_1_all + cB_fb_ca + cB_fb_ua + cB_0_ffa + eBa_cu + 2 * eBa_cc + eBa_uc ≤
      ((cB_1 + cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc) + cB_out)
    (hAa_u : mA_all + uA_fb_ua + uA_fb_ca + uA_sk_ffa + 2 * eAa_uu + eAa_uc + eAa_cu ≤ uA_in + uA_out)
    (hBa_u : mB_all + uB_fb_ua + uB_fb_ca + uB_sk_ffa + 2 * eBa_uu + eBa_uc + eBa_cu ≤ uB_in + uB_out)
    (hAa_m1 : mA_all + uA_fb_ua + cA_fb_ua ≤ cA1) (hBa_m1 : mB_all + uB_fb_ua + cB_fb_ua ≤ cB1)
    (m_eA_uu : eA_uu ≤ eAa_uu) (m_eA_uc : eA_uc ≤ eAa_uc) (m_eA_cu : eA_cu ≤ eAa_cu) (m_eA_cc : eA_cc ≤ eAa_cc)
    (m_eB_uu : eB_uu ≤ eBa_uu) (m_eB_uc : eB_uc ≤ eBa_uc) (m_eB_cu : eB_cu ≤ eBa_cu) (m_eB_cc : eB_cc ≤ eBa_cc)
    (m_mA_1 : mA_1 ≤ mA_all) (m_uA_fb_u : uA_fb_u ≤ uA_fb_ua) (m_uA_fb_c : uA_fb_c ≤ uA_fb_ca)
    (m_cA_1 : cA_1 ≤ cA_1_all) (m_cA_fb_c : cA_fb_c ≤ cA_fb_ca) (m_cA_fb_u : cA_fb_u ≤ cA_fb_ua)
    (m_cA_0_ff : cA_0_ff ≤ cA_0_ffa) (m_uA_sk_ff : uA_sk_ff ≤ uA_sk_ffa)
    (m_mB_1 : mB_1 ≤ mB_all) (m_uB_fb_u : uB_fb_u ≤ uB_fb_ua) (m_uB_fb_c : uB_fb_c ≤ uB_fb_ca)
    (m_cB_1 : cB_1 ≤ cB_1_all) (m_cB_fb_c : cB_fb_c ≤ cB_fb_ca) (m_cB_fb_u : cB_fb_u ≤ cB_fb_ua)
    (m_cB_0_ff : cB_0_ff ≤ cB_0_ffa) (m_uB_sk_ff : uB_sk_ff ≤ uB_sk_ffa)
    (hPhi2m_ev_impl : L % 2 = 0 → 2 * uB1 + 2 ≤ 2 * cA1 + L ∧ 2 * uA1 + 2 ≤ 2 * cB1 + L)
    (hPhi2m_od_impl : L % 2 = 1 → 2 * uB1 + 1 ≤ 2 * cA1 + L)
    (hPhiD2m_od_impl : L % 2 = 1 → 2 * uA1 + 1 ≤ 2 * cB1 + L)
    (hL1_eA_impl : L = 1 → eA_uu + eA_cu ≤ (cB_1 + cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc)
    (hskA_ev_impl : L % 2 = 0 → 2 * uA1 + 2 * mA_1 + 2 * uA_fb_u + 2 * uA_fb_c + 2 * eA_uu + 2 ≤ 2 * cB1 +
       2 * ((cB_1 + cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc) + L)
    (hskA_od_impl : L % 2 = 1 → 2 * uA1 + 2 * mA_1 + 2 * uA_fb_u + 2 * uA_fb_c + 2 * eA_uu + 1 ≤ 2 * cB1 +
       2 * ((cB_1 + cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc) + L)
    (hskB_ev_impl : L % 2 = 0 → 2 * uB1 + 2 * mB_1 + 2 * uB_fb_u + 2 * uB_fb_c + 2 * eB_uu + 2 ≤ 2 * cA1 +
       2 * (cA_notA2 + eA_uc + eA_cc) + L)
    (hskB_od_impl : L % 2 = 1 → 2 * uB1 + 2 * mB_1 + 2 * uB_fb_u + 2 * uB_fb_c + 2 * eB_uu + 1 ≤ 2 * cA1 +
       2 * (cA_notA2 + eA_uc + eA_cc) + L)
    (hPhi_ev_impl : L % 2 = 0 → 2 * uB1 + 2 * uB_in + 2 ≤ 2 * eB_uu + 2 * eB_uc + 2 * cA1 + 2 * cA_notA2 + L)
    (hPhi_od_impl : L % 2 = 1 → 2 * uB1 + 2 * uB_in + 1 ≤ 2 * eB_uu + 2 * eB_uc + 2 * cA1 + 2 * cA_notA2 + L)
    (hremB0 : remB = 0) (hpS_u : uA_out ≤ d_out) (hpS_d : d_out ≤ cA_out)
    (hSd2 : cA_1_all + uA_fb_ca + cA_fb_ca + d_out ≤ cA_1 + uA_fb_c + cA_fb_c + cA_out + d_out_leM + strad_fb)
    (hcAna2 : cA_notA2 = (cA_1 + cA_fb_c + cA_fb_u + cA_0_ff + eA_cu + eA_cc))
    (hremA0 : remA = 0) (hstr0 : strad_fb = 0)
    (hPhiD_ev_impl : L % 2 = 0 → 2 * uA1 + 2 * uA_in + 2 ≤ 2 * eA_uu + 2 * eA_cu + 2 * cB1 + 2 * ((cB_1 +
       cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc) + L)
    (hPhiD_od_impl : L % 2 = 1 → 2 * uA1 + 2 * uA_in + 1 ≤ 2 * eA_uu + 2 * eA_cu + 2 * cB1 + 2 * ((cB_1 +
       cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc) + L)
    (hAu_in_impl : 1 ≤ uA_sk_ff + eA_uu + eA_uc + uA_fb_u + uA_fb_c → cA1 ≤ mA_1 + eA_cu)
    (hBu_in_impl : 1 ≤ uB_sk_ff + eB_uu + eB_uc + uB_fb_u + uB_fb_c → cB1 ≤ mB_1 + eB_cu)
    (hAu_a_impl : 1 ≤ uA_sk_ffa + eAa_uu + eAa_uc + uA_fb_ua + uA_fb_ca → cA1 ≤ mA_all + eAa_cu)
    (hBu_a_impl : 1 ≤ uB_sk_ffa + eBa_uu + eBa_uc + uB_fb_ua + uB_fb_ca → cB1 ≤ mB_all + eBa_cu)
    (heA_fb_gt_impl : m + 1 ≤ uA1 + uA_in → eA_uu + eA_cu + m ≤ uA1 + uA_in + bothTT + (eB_uu + eB_uc + eB_cu +
       eB_cc) + 1)
    (hmA_eq_impl : m + 1 ≤ uA1 + uA_in → mA_all = mA_1)
    (hfbAc_eq_impl : m + 1 ≤ uA1 + uA_in → cA_fb_ua = cA_fb_u)
    (hfbAu_impl : m + 1 ≤ uA1 + uA_in → uA_fb_ua = uA_fb_u)
    (heA_fb_le_impl : uA1 + uA_in ≤ m → eA_uu + eA_cu ≤ bothTT + (eB_uu + eB_uc + eB_cu + eB_cc) + 1)
    (heB_fb_gt_impl : m + 1 ≤ uB1 + uB_in → eB_uu + eB_cu + m ≤ uB1 + uB_in + bothTT + (eA_uu + eA_uc + eA_cu +
       eA_cc) + 1)
    (hmB_eq_impl : m + 1 ≤ uB1 + uB_in → mB_all = mB_1)
    (hfbBc_eq_impl : m + 1 ≤ uB1 + uB_in → cB_fb_ua = cB_fb_u)
    (hfbBu_impl : m + 1 ≤ uB1 + uB_in → uB_fb_ua = uB_fb_u)
    (heB_fb_le_impl : uB1 + uB_in ≤ m → eB_uu + eB_cu ≤ bothTT + (eA_uu + eA_uc + eA_cu + eA_cc) + 1)
    (hd_gt_impl : m + 1 ≤ uA1 + uA_in → d_out_leM = 0)
    (hd_le_impl : uA1 + uA_in ≤ m → uA1 + uA_in + d_out_leM ≤ m ∧ (d_out_leM = d_out ∨ uA1 + uA_in +
       d_out_leM = m))
    (hL3 : 3 ≤ L) (hLod : L % 2 = 1)
    (hAi1 : 1 ≤ uA_sk_ff + eA_uu + eA_uc + uA_fb_u + uA_fb_c)
    : False := by
  let env := envC2 L m uA1 cA1 uB1 cB1 uA_in uB_in uA_out cA_out uB_out cB_out d_out d_out_leM strad_fb bothTT
    remA remB eA_uu eA_uc eA_cu eA_cc eB_uu eB_uc eB_cu eB_cc cA_notA2 cA_0_ff mA_1 uA_fb_u uA_fb_c cA_1 cA_fb_c
    cA_fb_u uA_sk_ff cB_0_ff mB_1 uB_fb_u uB_fb_c cB_1 cB_fb_c cB_fb_u uB_sk_ff n_out TT_all remA_all remB_all
    eAa_uu eAa_uc eAa_cu eAa_cc eBa_uu eBa_uc eBa_cu eBa_cc cA_0_ffa mA_all uA_fb_ua uA_fb_ca cA_1_all cA_fb_ca
    cA_fb_ua uA_sk_ffa cB_0_ffa mB_all uB_fb_ua uB_fb_ca cB_1_all cB_fb_ca cB_fb_ua uB_sk_ffa
  have mkH := mkHenC2 L m uA1 cA1 uB1 cB1 uA_in uB_in uA_out cA_out uB_out cB_out d_out d_out_leM strad_fb bothTT
    remA remB eA_uu eA_uc eA_cu eA_cc eB_uu eB_uc eB_cu eB_cc cA_notA2 cA_0_ff mA_1 uA_fb_u uA_fb_c cA_1 cA_fb_c
    cA_fb_u uA_sk_ff cB_0_ff mB_1 uB_fb_u uB_fb_c cB_1 cB_fb_c cB_fb_u uB_sk_ff n_out TT_all remA_all remB_all
    eAa_uu eAa_uc eAa_cu eAa_cc eBa_uu eBa_uc eBa_cu eBa_cc cA_0_ffa mA_all uA_fb_ua uA_fb_ca cA_1_all cA_fb_ca
    cA_fb_ua uA_sk_ffa cB_0_ffa mB_all uB_fb_ua uB_fb_ca cB_1_all cB_fb_ca cB_fb_ua uB_sk_ffa hmA hmB hbA hbB
    hk_globA hk_globB hrcA_in hrcB_in hw_tot hw_gt2m hep_all hrcA_all hrcB_all hrab_all hra_all hmTT hmFF hmEA
    hmEB hd_leM_bd hA_sk hB_sk hB_ff huAfbu_1 huBfbu_1 hA_fbu_bd hA_fbc_bd hB_fbu_bd hB_fbc_bd huA_in_lb huB_in_lb
    hAm1 hBm1 hA_tail_fbu hA_tail_fbc hB_tail_fbu hB_tail_fbc hAa_sk hBa_sk hBa_ff huAfbu_a huBfbu_a hAa_fbu_bd
    hAa_fbc_bd hBa_fbu_bd hBa_fbc_bd hAa_c hBa_c hAa_u hBa_u hAa_m1 hBa_m1 m_eA_uu m_eA_uc m_eA_cu m_eA_cc m_eB_uu
    m_eB_uc m_eB_cu m_eB_cc m_mA_1 m_uA_fb_u m_uA_fb_c m_cA_1 m_cA_fb_c m_cA_fb_u m_cA_0_ff m_uA_sk_ff m_mB_1
    m_uB_fb_u m_uB_fb_c m_cB_1 m_cB_fb_c m_cB_fb_u m_cB_0_ff m_uB_sk_ff
  have hBu_in_d : (1 ≤ uB_sk_ff + eB_uu + eB_uc + uB_fb_u + uB_fb_c) ∨
      (uB_sk_ff + eB_uu + eB_uc + uB_fb_u + uB_fb_c = 0) :=
    (Nat.eq_zero_or_pos _).elim Or.inr Or.inl
  have hAu_a_d : (1 ≤ uA_sk_ffa + eAa_uu + eAa_uc + uA_fb_ua + uA_fb_ca) ∨
      (uA_sk_ffa + eAa_uu + eAa_uc + uA_fb_ua + uA_fb_ca = 0) :=
    (Nat.eq_zero_or_pos _).elim Or.inr Or.inl
  have hBu_a_d : (1 ≤ uB_sk_ffa + eBa_uu + eBa_uc + uB_fb_ua + uB_fb_ca) ∨
      (uB_sk_ffa + eBa_uu + eBa_uc + uB_fb_ua + uB_fb_ca = 0) :=
    (Nat.eq_zero_or_pos _).elim Or.inr Or.inl
  have hAgt_d : (m + 1 ≤ uA1 + uA_in) ∨ (uA1 + uA_in ≤ m) := Nat.lt_or_ge m (uA1 + uA_in)
  have hBgt_d : (m + 1 ≤ uB1 + uB_in) ∨ (uB1 + uB_in ≤ m) := Nat.lt_or_ge m (uB1 + uB_in)
  rcases hBu_in_d with hBi1 | hBi0
  · have hAa1 := c2_mono_sk uA_sk_ff eA_uu eA_uc uA_fb_u uA_fb_c
      uA_sk_ffa eAa_uu eAa_uc uA_fb_ua uA_fb_ca
      m_uA_sk_ff m_eA_uu m_eA_uc m_uA_fb_u m_uA_fb_c hAi1
    have hBa1 := c2_mono_sk uB_sk_ff eB_uu eB_uc uB_fb_u uB_fb_c
      uB_sk_ffa eBa_uu eBa_uc uB_fb_ua uB_fb_ca
      m_uB_sk_ff m_eB_uu m_eB_uc m_uB_fb_u m_uB_fb_c hBi1
    rcases hAgt_d with hAgt | hAle
    · rcases hBgt_d with hBgt | hBle
      · have hd0 := hd_gt_impl hAgt
        exact checkCert_sound env tblC2
          (enC2 ⟨true, 2, false, true, true, true, true, true, true, 0⟩) (mkH
 ⟨true, 2, false, true, true, true, true, true, true, 0⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
            (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod)
            (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
            (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC (fun _ => hd0)
            (fun _ h => bC h) (fun h _ => bC h) nC (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
            (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
            (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
            (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h)
            (fun _ => ⟨hAi1, hAu_in_impl hAi1⟩) bC (fun _ => ⟨hBi1, hBu_in_impl hBi1⟩) bC
            (fun _ => ⟨hAgt, heA_fb_gt_impl hAgt, hmA_eq_impl hAgt, hfbAc_eq_impl hAgt⟩) bC
            (fun _ _ => hfbAu_impl hAgt) (fun _ h => bC h)
            (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
            (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
            (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_269 c2Chk_108
      · have hd0 := hd_gt_impl hAgt
        exact checkCert_sound env tblC2
          (enC2 ⟨true, 2, false, true, true, true, true, true, false, 0⟩) (mkH
 ⟨true, 2, false, true, true, true, true, true, false, 0⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
            (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod)
            (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
            (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC (fun _ => hd0)
            (fun _ h => bC h) (fun h _ => bC h) nC (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
            (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
            (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
            (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h)
            (fun _ => ⟨hAi1, hAu_in_impl hAi1⟩) bC (fun _ => ⟨hBi1, hBu_in_impl hBi1⟩) bC
            (fun _ => ⟨hAgt, heA_fb_gt_impl hAgt, hmA_eq_impl hAgt, hfbAc_eq_impl hAgt⟩) bC
            (fun _ _ => hfbAu_impl hAgt) (fun _ h => bC h) bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩)
            (fun h _ => bC h) (fun h _ => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
            (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_268 c2Chk_109
    · rcases hBgt_d with hBgt | hBle
      · rcases hd_le_impl hAle with ⟨hd_m, hd_eq | hd_m2⟩
        · exact checkCert_sound env tblC2
            (enC2 ⟨true, 2, false, true, true, true, true, false, true, 1⟩) (mkH
 ⟨true, 2, false, true, true, true, true, false, true, 1⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
              (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod)
              (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
              (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m)
              (fun h _ => bC h) (fun _ => hd_eq) (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
              (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
              (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
              (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h)
              (fun _ => ⟨hAi1, hAu_in_impl hAi1⟩) bC (fun _ => ⟨hBi1, hBu_in_impl hBi1⟩) bC
              bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
              (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
              (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
              (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_266 c2Chk_110
        · exact checkCert_sound env tblC2
            (enC2 ⟨true, 2, false, true, true, true, true, false, true, 2⟩) (mkH
 ⟨true, 2, false, true, true, true, true, false, true, 2⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
              (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod)
              (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
              (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m)
              (fun h _ => bC h) nC (fun _ _ => hd_m2) (fun h _ => bC h) (fun _ => hSd2) bC
              (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
              (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
              (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h)
              (fun _ => ⟨hAi1, hAu_in_impl hAi1⟩) bC (fun _ => ⟨hBi1, hBu_in_impl hBi1⟩) bC
              bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
              (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
              (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
              (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_267 c2Chk_111
      · rcases hd_le_impl hAle with ⟨hd_m, hd_eq | hd_m2⟩
        · exact checkCert_sound env tblC2
            (enC2 ⟨true, 2, false, true, true, true, true, false, false, 1⟩) (mkH
 ⟨true, 2, false, true, true, true, true, false, false, 1⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
              (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod)
              (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
              (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m)
              (fun h _ => bC h) (fun _ => hd_eq) (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
              (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
              (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
              (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h)
              (fun _ => ⟨hAi1, hAu_in_impl hAi1⟩) bC (fun _ => ⟨hBi1, hBu_in_impl hBi1⟩) bC
              bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
              bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩) (fun h _ => bC h) (fun h _ => bC h)
              (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_264 c2Chk_112
        · exact checkCert_sound env tblC2
            (enC2 ⟨true, 2, false, true, true, true, true, false, false, 2⟩) (mkH
 ⟨true, 2, false, true, true, true, true, false, false, 2⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
              (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod)
              (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
              (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m)
              (fun h _ => bC h) nC (fun _ _ => hd_m2) (fun h _ => bC h) (fun _ => hSd2) bC
              (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
              (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
              (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h)
              (fun _ => ⟨hAi1, hAu_in_impl hAi1⟩) bC (fun _ => ⟨hBi1, hBu_in_impl hBi1⟩) bC
              bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
              bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩) (fun h _ => bC h) (fun h _ => bC h)
              (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_265 c2Chk_113
  · have hAa1 := c2_mono_sk uA_sk_ff eA_uu eA_uc uA_fb_u uA_fb_c
      uA_sk_ffa eAa_uu eAa_uc uA_fb_ua uA_fb_ca
      m_uA_sk_ff m_eA_uu m_eA_uc m_uA_fb_u m_uA_fb_c hAi1
    rcases hBu_a_d with hBa1 | hBa0
    · rcases hAgt_d with hAgt | hAle
      · rcases hBgt_d with hBgt | hBle
        · have hd0 := hd_gt_impl hAgt
          exact checkCert_sound env tblC2
            (enC2 ⟨true, 2, false, true, false, true, true, true, true, 0⟩) (mkH
 ⟨true, 2, false, true, false, true, true, true, true, 0⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
              (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod)
              (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
              (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC (fun _ => hd0)
              (fun _ h => bC h) (fun h _ => bC h) nC (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
              (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
              (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
              (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h)
              (fun _ => ⟨hAi1, hAu_in_impl hAi1⟩) bC bC (fun _ => hBi0)
              (fun _ => ⟨hAgt, heA_fb_gt_impl hAgt, hmA_eq_impl hAgt, hfbAc_eq_impl hAgt⟩) bC
              (fun _ _ => hfbAu_impl hAgt) (fun _ h => bC h)
              (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
              (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
              (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_263 c2Chk_114
        · have hd0 := hd_gt_impl hAgt
          exact checkCert_sound env tblC2
            (enC2 ⟨true, 2, false, true, false, true, true, true, false, 0⟩) (mkH
 ⟨true, 2, false, true, false, true, true, true, false, 0⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
              (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod)
              (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
              (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC (fun _ => hd0)
              (fun _ h => bC h) (fun h _ => bC h) nC (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
              (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
              (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
              (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h)
              (fun _ => ⟨hAi1, hAu_in_impl hAi1⟩) bC bC (fun _ => hBi0)
              (fun _ => ⟨hAgt, heA_fb_gt_impl hAgt, hmA_eq_impl hAgt, hfbAc_eq_impl hAgt⟩) bC
              (fun _ _ => hfbAu_impl hAgt) (fun _ h => bC h) bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩)
              (fun h _ => bC h) (fun h _ => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
              (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_262 c2Chk_115
      · rcases hBgt_d with hBgt | hBle
        · rcases hd_le_impl hAle with ⟨hd_m, hd_eq | hd_m2⟩
          · exact checkCert_sound env tblC2
              (enC2 ⟨true, 2, false, true, false, true, true, false, true, 1⟩) (mkH
 ⟨true, 2, false, true, false, true, true, false, true, 1⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
                (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod)
                (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
                (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m)
                (fun h _ => bC h) (fun _ => hd_eq) (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
                (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
                (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
                (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h)
                (fun _ => ⟨hAi1, hAu_in_impl hAi1⟩) bC bC (fun _ => hBi0)
                bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
                (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_260 c2Chk_116
          · exact checkCert_sound env tblC2
              (enC2 ⟨true, 2, false, true, false, true, true, false, true, 2⟩) (mkH
 ⟨true, 2, false, true, false, true, true, false, true, 2⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
                (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod)
                (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
                (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m)
                (fun h _ => bC h) nC (fun _ _ => hd_m2) (fun h _ => bC h) (fun _ => hSd2) bC
                (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
                (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
                (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h)
                (fun _ => ⟨hAi1, hAu_in_impl hAi1⟩) bC bC (fun _ => hBi0)
                bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
                (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_261 c2Chk_117
        · rcases hd_le_impl hAle with ⟨hd_m, hd_eq | hd_m2⟩
          · exact checkCert_sound env tblC2
              (enC2 ⟨true, 2, false, true, false, true, true, false, false, 1⟩) (mkH
 ⟨true, 2, false, true, false, true, true, false, false, 1⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
                (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod)
                (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
                (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m)
                (fun h _ => bC h) (fun _ => hd_eq) (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
                (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
                (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
                (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h)
                (fun _ => ⟨hAi1, hAu_in_impl hAi1⟩) bC bC (fun _ => hBi0)
                bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩) (fun h _ => bC h) (fun h _ => bC h)
                (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_258 c2Chk_118
          · exact checkCert_sound env tblC2
              (enC2 ⟨true, 2, false, true, false, true, true, false, false, 2⟩) (mkH
 ⟨true, 2, false, true, false, true, true, false, false, 2⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
                (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod)
                (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
                (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m)
                (fun h _ => bC h) nC (fun _ _ => hd_m2) (fun h _ => bC h) (fun _ => hSd2) bC
                (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
                (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
                (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h)
                (fun _ => ⟨hAi1, hAu_in_impl hAi1⟩) bC bC (fun _ => hBi0)
                bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩) (fun h _ => bC h) (fun h _ => bC h)
                (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_259 c2Chk_119
    · rcases hAgt_d with hAgt | hAle
      · rcases hBgt_d with hBgt | hBle
        · have hd0 := hd_gt_impl hAgt
          exact checkCert_sound env tblC2
            (enC2 ⟨true, 2, false, true, false, true, false, true, true, 0⟩) (mkH
 ⟨true, 2, false, true, false, true, false, true, true, 0⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
              (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod)
              (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
              (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC (fun _ => hd0)
              (fun _ h => bC h) (fun h _ => bC h) nC (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
              (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
              (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
              (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h)
              (fun _ => ⟨hAi1, hAu_in_impl hAi1⟩) bC bC (fun _ => hBi0)
              (fun _ => ⟨hAgt, heA_fb_gt_impl hAgt, hmA_eq_impl hAgt, hfbAc_eq_impl hAgt⟩) bC
              (fun _ _ => hfbAu_impl hAgt) (fun _ h => bC h)
              (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
              (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
              bC (fun _ => hBa0)) c2Cert_257 c2Chk_120
        · have hd0 := hd_gt_impl hAgt
          exact checkCert_sound env tblC2
            (enC2 ⟨true, 2, false, true, false, true, false, true, false, 0⟩) (mkH
 ⟨true, 2, false, true, false, true, false, true, false, 0⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
              (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod)
              (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
              (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC (fun _ => hd0)
              (fun _ h => bC h) (fun h _ => bC h) nC (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
              (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
              (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
              (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h)
              (fun _ => ⟨hAi1, hAu_in_impl hAi1⟩) bC bC (fun _ => hBi0)
              (fun _ => ⟨hAgt, heA_fb_gt_impl hAgt, hmA_eq_impl hAgt, hfbAc_eq_impl hAgt⟩) bC
              (fun _ _ => hfbAu_impl hAgt) (fun _ h => bC h) bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩)
              (fun h _ => bC h) (fun h _ => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC bC (fun _ => hBa0)
              ) c2Cert_256 c2Chk_121
      · rcases hBgt_d with hBgt | hBle
        · rcases hd_le_impl hAle with ⟨hd_m, hd_eq | hd_m2⟩
          · exact checkCert_sound env tblC2
              (enC2 ⟨true, 2, false, true, false, true, false, false, true, 1⟩) (mkH
 ⟨true, 2, false, true, false, true, false, false, true, 1⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
                (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod)
                (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
                (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m)
                (fun h _ => bC h) (fun _ => hd_eq) (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
                (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
                (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
                (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h)
                (fun _ => ⟨hAi1, hAu_in_impl hAi1⟩) bC bC (fun _ => hBi0)
                bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
                bC (fun _ => hBa0)) c2Cert_254 c2Chk_122
          · exact checkCert_sound env tblC2
              (enC2 ⟨true, 2, false, true, false, true, false, false, true, 2⟩) (mkH
 ⟨true, 2, false, true, false, true, false, false, true, 2⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
                (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod)
                (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
                (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m)
                (fun h _ => bC h) nC (fun _ _ => hd_m2) (fun h _ => bC h) (fun _ => hSd2) bC
                (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
                (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
                (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h)
                (fun _ => ⟨hAi1, hAu_in_impl hAi1⟩) bC bC (fun _ => hBi0)
                bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
                bC (fun _ => hBa0)) c2Cert_255 c2Chk_123
        · rcases hd_le_impl hAle with ⟨hd_m, hd_eq | hd_m2⟩
          · exact checkCert_sound env tblC2
              (enC2 ⟨true, 2, false, true, false, true, false, false, false, 1⟩) (mkH
 ⟨true, 2, false, true, false, true, false, false, false, 1⟩ nC nC (fun _ => hL3) nC
                (fun _ => hPhi2m_od_impl hLod) (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod)
                nC (fun _ => hskB_od_impl hLod) (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h) (fun _ => hd_eq)
                (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                (fun h _ => bC h) (fun h _ => bC h) nC (fun _ => hPhi_od_impl hLod) (fun h _ => bC h)
                (fun _ h => nC h) (fun h _ => bC h) (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h)
                (fun _ h _ => bC h) (fun _ => ⟨hAi1, hAu_in_impl hAi1⟩) bC bC (fun _ => hBi0)
                bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩) (fun h _ => bC h) (fun h _ => bC h)
                (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC bC (fun _ => hBa0)) c2Cert_252 c2Chk_124
          · exact checkCert_sound env tblC2
              (enC2 ⟨true, 2, false, true, false, true, false, false, false, 2⟩) (mkH
 ⟨true, 2, false, true, false, true, false, false, false, 2⟩ nC nC (fun _ => hL3) nC
                (fun _ => hPhi2m_od_impl hLod) (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod)
                nC (fun _ => hskB_od_impl hLod) (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h) nC
                (fun _ _ => hd_m2) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                (fun h _ => bC h) (fun h _ => bC h) nC (fun _ => hPhi_od_impl hLod) (fun h _ => bC h)
                (fun _ h => nC h) (fun h _ => bC h) (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h)
                (fun _ h _ => bC h) (fun _ => ⟨hAi1, hAu_in_impl hAi1⟩) bC bC (fun _ => hBi0)
                bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩) (fun h _ => bC h) (fun h _ => bC h)
                (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC bC (fun _ => hBa0)) c2Cert_253 c2Chk_125

/-- Case-2b leaf helper (`lMode = 2`, `uAskIn = False`). -/
theorem arith_c2_a0_leaf_2_F
    (L m uA1 cA1 uB1 cB1 uA_in uB_in uA_out cA_out uB_out cB_out d_out d_out_leM strad_fb bothTT remA remB eA_uu
      eA_uc eA_cu eA_cc eB_uu eB_uc eB_cu eB_cc cA_notA2 cA_0_ff mA_1 uA_fb_u uA_fb_c cA_1 cA_fb_c cA_fb_u
      uA_sk_ff cB_0_ff mB_1 uB_fb_u uB_fb_c cB_1 cB_fb_c cB_fb_u uB_sk_ff n_out TT_all remA_all remB_all eAa_uu
      eAa_uc eAa_cu eAa_cc eBa_uu eBa_uc eBa_cu eBa_cc cA_0_ffa mA_all uA_fb_ua uA_fb_ca cA_1_all cA_fb_ca
      cA_fb_ua uA_sk_ffa cB_0_ffa mB_all uB_fb_ua uB_fb_ca cB_1_all cB_fb_ca cB_fb_ua uB_sk_ffa : Nat)
    (hL : 1 ≤ L)
    (hmA : uA1 + cA1 = m) (hmB : uB1 + cB1 = m)
    (hbA : cA1 + (cA_notA2 + eA_uc + eA_cc) + cA_out + L ≤ m)
    (hbB : cB1 + ((cB_1 + cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc) + cB_out + L ≤ m)
    (hk_globA : uA1 + eA_uu + eA_uc + eA_cu + eB_uu + eB_uc + eB_cu + 1 ≤
      cB1 + ((cB_1 + cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc) + (cA_notA2 + eA_uc + eA_cc) +
       L)
    (hk_globB : uB1 + eA_uu + eA_uc + eA_cu + eB_uu + eB_uc + eB_cu + 1 ≤
      cA1 + (cA_notA2 + eA_uc + eA_cc) + ((cB_1 + cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc) +
       L)
    (hrcA_in : uA_in + (cA_notA2 + eA_uc + eA_cc) = bothTT + (uA_sk_ff + cA_0_ff) +
      2 * (eA_uu + eA_uc + eA_cu + eA_cc) + (eB_uu + eB_uc + eB_cu + eB_cc) + remA)
    (hrcB_in : uB_in + ((cB_1 + cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc) = bothTT +
      (uA_sk_ff + cA_0_ff) + (eA_uu + eA_uc + eA_cu + eA_cc) + 2 * (eB_uu + eB_uc + eB_cu + eB_cc) + remB)
    (hw_tot : n_out + 2 * bothTT + 2 * (uA_sk_ff + cA_0_ff) + 3 * (eA_uu + eA_uc + eA_cu + eA_cc) +
      3 * (eB_uu + eB_uc + eB_cu + eB_cc) + remA + remB = 3 * m)
    (hw_gt2m : 1 ≤ 2 * bothTT + 2 * (uA_sk_ff + cA_0_ff) + 3 * (eA_uu + eA_uc + eA_cu + eA_cc) +
      3 * (eB_uu + eB_uc + eB_cu + eB_cc) + remA + remB)
    (hep_all : 2 * TT_all + 2 * (uA_sk_ffa + cA_0_ffa) + 3 * (eAa_uu + eAa_uc + eAa_cu + eAa_cc) +
      3 * (eBa_uu + eBa_uc + eBa_cu + eBa_cc) + remA_all + remB_all = 3 * m)
    (hrcA_all : uA_in + (cA_notA2 + eA_uc + eA_cc) + uA_out + cA_out = TT_all + (uA_sk_ffa + cA_0_ffa) +
      2 * (eAa_uu + eAa_uc + eAa_cu + eAa_cc) + (eBa_uu + eBa_uc + eBa_cu + eBa_cc) + remA_all)
    (hrcB_all : uB_in + ((cB_1 + cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc) + uB_out +
       cB_out =
      TT_all + (uA_sk_ffa + cA_0_ffa) + (eAa_uu + eAa_uc + eAa_cu + eAa_cc) +
      2 * (eBa_uu + eBa_uc + eBa_cu + eBa_cc) + remB_all)
    (hrab_all : remB_all ≤ remA_all) (hra_all : remA_all ≤ 1)
    (hmTT : bothTT ≤ TT_all) (hmFF : uA_sk_ff + cA_0_ff ≤ uA_sk_ffa + cA_0_ffa)
    (hmEA : eA_uu + eA_uc + eA_cu + eA_cc ≤ eAa_uu + eAa_uc + eAa_cu + eAa_cc)
    (hmEB : eB_uu + eB_uc + eB_cu + eB_cc ≤ eBa_uu + eBa_uc + eBa_cu + eBa_cc)
    (hd_leM_bd : d_out_leM ≤ d_out)
    (hA_sk : bothTT + (eB_uu + eB_uc + eB_cu + eB_cc) = mA_1 + uA_fb_u + uA_fb_c + cA_1 + cA_fb_c + cA_fb_u)
    (hB_sk : bothTT + (eA_uu + eA_uc + eA_cu + eA_cc) = mB_1 + uB_fb_u + uB_fb_c + cB_1 + cB_fb_c + cB_fb_u)
    (hB_ff : uA_sk_ff + cA_0_ff = uB_sk_ff + cB_0_ff)
    (huAfbu_1 : uA_fb_u ≤ 1) (huBfbu_1 : uB_fb_u ≤ 1)
    (hA_fbu_bd : uA_fb_u + cA_fb_u ≤ eA_cu) (hA_fbc_bd : uA_fb_c + cA_fb_c ≤ eA_uc + eA_cc)
    (hB_fbu_bd : uB_fb_u + cB_fb_u ≤ eB_cu) (hB_fbc_bd : uB_fb_c + cB_fb_c ≤ eB_uc + eB_cc)
    (huA_in_lb : mA_1 + uA_fb_u + uA_fb_c + uA_sk_ff + 2 * eA_uu + eA_uc + eA_cu ≤ uA_in)
    (huB_in_lb : mB_1 + uB_fb_u + uB_fb_c + uB_sk_ff + 2 * eB_uu + eB_uc + eB_cu ≤ uB_in)
    (hAm1 : mA_1 + uA_fb_u + cA_fb_u ≤ cA1) (hBm1 : mB_1 + uB_fb_u + cB_fb_u ≤ cB1)
    (hA_tail_fbu : uA_fb_ua + cA_fb_ua + eA_cu ≤ uA_fb_u + cA_fb_u + eAa_cu + 1)
    (hA_tail_fbc : uA_fb_ca + cA_fb_ca + eA_uc + eA_cc ≤ uA_fb_c + cA_fb_c + eAa_uc + eAa_cc + 1)
    (hB_tail_fbu : uB_fb_ua + cB_fb_ua + eB_cu ≤ uB_fb_u + cB_fb_u + eBa_cu + 1)
    (hB_tail_fbc : uB_fb_ca + cB_fb_ca + eB_uc + eB_cc ≤ uB_fb_c + cB_fb_c + eBa_uc + eBa_cc + 1)
    (hAa_sk : TT_all + (eBa_uu + eBa_uc + eBa_cu + eBa_cc) = mA_all + uA_fb_ua + uA_fb_ca + cA_1_all +
      cA_fb_ca + cA_fb_ua)
    (hBa_sk : TT_all + (eAa_uu + eAa_uc + eAa_cu + eAa_cc) = mB_all + uB_fb_ua + uB_fb_ca + cB_1_all +
      cB_fb_ca + cB_fb_ua)
    (hBa_ff : uA_sk_ffa + cA_0_ffa = uB_sk_ffa + cB_0_ffa)
    (huAfbu_a : uA_fb_ua ≤ 1) (huBfbu_a : uB_fb_ua ≤ 1)
    (hAa_fbu_bd : uA_fb_ua + cA_fb_ua ≤ eAa_cu) (hAa_fbc_bd : uA_fb_ca + cA_fb_ca ≤ eAa_uc + eAa_cc)
    (hBa_fbu_bd : uB_fb_ua + cB_fb_ua ≤ eBa_cu) (hBa_fbc_bd : uB_fb_ca + cB_fb_ca ≤ eBa_uc + eBa_cc)
    (hAa_c : cA_1_all + cA_fb_ca + cA_fb_ua + cA_0_ffa + eAa_cu + 2 * eAa_cc + eAa_uc ≤
      (cA_notA2 + eA_uc + eA_cc) + cA_out)
    (hBa_c : cB_1_all + cB_fb_ca + cB_fb_ua + cB_0_ffa + eBa_cu + 2 * eBa_cc + eBa_uc ≤
      ((cB_1 + cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc) + cB_out)
    (hAa_u : mA_all + uA_fb_ua + uA_fb_ca + uA_sk_ffa + 2 * eAa_uu + eAa_uc + eAa_cu ≤ uA_in + uA_out)
    (hBa_u : mB_all + uB_fb_ua + uB_fb_ca + uB_sk_ffa + 2 * eBa_uu + eBa_uc + eBa_cu ≤ uB_in + uB_out)
    (hAa_m1 : mA_all + uA_fb_ua + cA_fb_ua ≤ cA1) (hBa_m1 : mB_all + uB_fb_ua + cB_fb_ua ≤ cB1)
    (m_eA_uu : eA_uu ≤ eAa_uu) (m_eA_uc : eA_uc ≤ eAa_uc) (m_eA_cu : eA_cu ≤ eAa_cu) (m_eA_cc : eA_cc ≤ eAa_cc)
    (m_eB_uu : eB_uu ≤ eBa_uu) (m_eB_uc : eB_uc ≤ eBa_uc) (m_eB_cu : eB_cu ≤ eBa_cu) (m_eB_cc : eB_cc ≤ eBa_cc)
    (m_mA_1 : mA_1 ≤ mA_all) (m_uA_fb_u : uA_fb_u ≤ uA_fb_ua) (m_uA_fb_c : uA_fb_c ≤ uA_fb_ca)
    (m_cA_1 : cA_1 ≤ cA_1_all) (m_cA_fb_c : cA_fb_c ≤ cA_fb_ca) (m_cA_fb_u : cA_fb_u ≤ cA_fb_ua)
    (m_cA_0_ff : cA_0_ff ≤ cA_0_ffa) (m_uA_sk_ff : uA_sk_ff ≤ uA_sk_ffa)
    (m_mB_1 : mB_1 ≤ mB_all) (m_uB_fb_u : uB_fb_u ≤ uB_fb_ua) (m_uB_fb_c : uB_fb_c ≤ uB_fb_ca)
    (m_cB_1 : cB_1 ≤ cB_1_all) (m_cB_fb_c : cB_fb_c ≤ cB_fb_ca) (m_cB_fb_u : cB_fb_u ≤ cB_fb_ua)
    (m_cB_0_ff : cB_0_ff ≤ cB_0_ffa) (m_uB_sk_ff : uB_sk_ff ≤ uB_sk_ffa)
    (hPhi2m_ev_impl : L % 2 = 0 → 2 * uB1 + 2 ≤ 2 * cA1 + L ∧ 2 * uA1 + 2 ≤ 2 * cB1 + L)
    (hPhi2m_od_impl : L % 2 = 1 → 2 * uB1 + 1 ≤ 2 * cA1 + L)
    (hPhiD2m_od_impl : L % 2 = 1 → 2 * uA1 + 1 ≤ 2 * cB1 + L)
    (hL1_eA_impl : L = 1 → eA_uu + eA_cu ≤ (cB_1 + cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc)
    (hskA_ev_impl : L % 2 = 0 → 2 * uA1 + 2 * mA_1 + 2 * uA_fb_u + 2 * uA_fb_c + 2 * eA_uu + 2 ≤ 2 * cB1 +
       2 * ((cB_1 + cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc) + L)
    (hskA_od_impl : L % 2 = 1 → 2 * uA1 + 2 * mA_1 + 2 * uA_fb_u + 2 * uA_fb_c + 2 * eA_uu + 1 ≤ 2 * cB1 +
       2 * ((cB_1 + cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc) + L)
    (hskB_ev_impl : L % 2 = 0 → 2 * uB1 + 2 * mB_1 + 2 * uB_fb_u + 2 * uB_fb_c + 2 * eB_uu + 2 ≤ 2 * cA1 +
       2 * (cA_notA2 + eA_uc + eA_cc) + L)
    (hskB_od_impl : L % 2 = 1 → 2 * uB1 + 2 * mB_1 + 2 * uB_fb_u + 2 * uB_fb_c + 2 * eB_uu + 1 ≤ 2 * cA1 +
       2 * (cA_notA2 + eA_uc + eA_cc) + L)
    (hPhi_ev_impl : L % 2 = 0 → 2 * uB1 + 2 * uB_in + 2 ≤ 2 * eB_uu + 2 * eB_uc + 2 * cA1 + 2 * cA_notA2 + L)
    (hPhi_od_impl : L % 2 = 1 → 2 * uB1 + 2 * uB_in + 1 ≤ 2 * eB_uu + 2 * eB_uc + 2 * cA1 + 2 * cA_notA2 + L)
    (hremB0 : remB = 0) (hpS_u : uA_out ≤ d_out) (hpS_d : d_out ≤ cA_out)
    (hSd2 : cA_1_all + uA_fb_ca + cA_fb_ca + d_out ≤ cA_1 + uA_fb_c + cA_fb_c + cA_out + d_out_leM + strad_fb)
    (hcAna2 : cA_notA2 = (cA_1 + cA_fb_c + cA_fb_u + cA_0_ff + eA_cu + eA_cc))
    (hremA0 : remA = 0) (hstr0 : strad_fb = 0)
    (hPhiD_ev_impl : L % 2 = 0 → 2 * uA1 + 2 * uA_in + 2 ≤ 2 * eA_uu + 2 * eA_cu + 2 * cB1 + 2 * ((cB_1 +
       cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc) + L)
    (hPhiD_od_impl : L % 2 = 1 → 2 * uA1 + 2 * uA_in + 1 ≤ 2 * eA_uu + 2 * eA_cu + 2 * cB1 + 2 * ((cB_1 +
       cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc) + L)
    (hAu_in_impl : 1 ≤ uA_sk_ff + eA_uu + eA_uc + uA_fb_u + uA_fb_c → cA1 ≤ mA_1 + eA_cu)
    (hBu_in_impl : 1 ≤ uB_sk_ff + eB_uu + eB_uc + uB_fb_u + uB_fb_c → cB1 ≤ mB_1 + eB_cu)
    (hAu_a_impl : 1 ≤ uA_sk_ffa + eAa_uu + eAa_uc + uA_fb_ua + uA_fb_ca → cA1 ≤ mA_all + eAa_cu)
    (hBu_a_impl : 1 ≤ uB_sk_ffa + eBa_uu + eBa_uc + uB_fb_ua + uB_fb_ca → cB1 ≤ mB_all + eBa_cu)
    (heA_fb_gt_impl : m + 1 ≤ uA1 + uA_in → eA_uu + eA_cu + m ≤ uA1 + uA_in + bothTT + (eB_uu + eB_uc + eB_cu +
       eB_cc) + 1)
    (hmA_eq_impl : m + 1 ≤ uA1 + uA_in → mA_all = mA_1)
    (hfbAc_eq_impl : m + 1 ≤ uA1 + uA_in → cA_fb_ua = cA_fb_u)
    (hfbAu_impl : m + 1 ≤ uA1 + uA_in → uA_fb_ua = uA_fb_u)
    (heA_fb_le_impl : uA1 + uA_in ≤ m → eA_uu + eA_cu ≤ bothTT + (eB_uu + eB_uc + eB_cu + eB_cc) + 1)
    (heB_fb_gt_impl : m + 1 ≤ uB1 + uB_in → eB_uu + eB_cu + m ≤ uB1 + uB_in + bothTT + (eA_uu + eA_uc + eA_cu +
       eA_cc) + 1)
    (hmB_eq_impl : m + 1 ≤ uB1 + uB_in → mB_all = mB_1)
    (hfbBc_eq_impl : m + 1 ≤ uB1 + uB_in → cB_fb_ua = cB_fb_u)
    (hfbBu_impl : m + 1 ≤ uB1 + uB_in → uB_fb_ua = uB_fb_u)
    (heB_fb_le_impl : uB1 + uB_in ≤ m → eB_uu + eB_cu ≤ bothTT + (eA_uu + eA_uc + eA_cu + eA_cc) + 1)
    (hd_gt_impl : m + 1 ≤ uA1 + uA_in → d_out_leM = 0)
    (hd_le_impl : uA1 + uA_in ≤ m → uA1 + uA_in + d_out_leM ≤ m ∧ (d_out_leM = d_out ∨ uA1 + uA_in +
       d_out_leM = m))
    (hL3 : 3 ≤ L) (hLod : L % 2 = 1)
    (hAi0 : uA_sk_ff + eA_uu + eA_uc + uA_fb_u + uA_fb_c = 0)
    : False := by
  let env := envC2 L m uA1 cA1 uB1 cB1 uA_in uB_in uA_out cA_out uB_out cB_out d_out d_out_leM strad_fb bothTT
    remA remB eA_uu eA_uc eA_cu eA_cc eB_uu eB_uc eB_cu eB_cc cA_notA2 cA_0_ff mA_1 uA_fb_u uA_fb_c cA_1 cA_fb_c
    cA_fb_u uA_sk_ff cB_0_ff mB_1 uB_fb_u uB_fb_c cB_1 cB_fb_c cB_fb_u uB_sk_ff n_out TT_all remA_all remB_all
    eAa_uu eAa_uc eAa_cu eAa_cc eBa_uu eBa_uc eBa_cu eBa_cc cA_0_ffa mA_all uA_fb_ua uA_fb_ca cA_1_all cA_fb_ca
    cA_fb_ua uA_sk_ffa cB_0_ffa mB_all uB_fb_ua uB_fb_ca cB_1_all cB_fb_ca cB_fb_ua uB_sk_ffa
  have mkH := mkHenC2 L m uA1 cA1 uB1 cB1 uA_in uB_in uA_out cA_out uB_out cB_out d_out d_out_leM strad_fb bothTT
    remA remB eA_uu eA_uc eA_cu eA_cc eB_uu eB_uc eB_cu eB_cc cA_notA2 cA_0_ff mA_1 uA_fb_u uA_fb_c cA_1 cA_fb_c
    cA_fb_u uA_sk_ff cB_0_ff mB_1 uB_fb_u uB_fb_c cB_1 cB_fb_c cB_fb_u uB_sk_ff n_out TT_all remA_all remB_all
    eAa_uu eAa_uc eAa_cu eAa_cc eBa_uu eBa_uc eBa_cu eBa_cc cA_0_ffa mA_all uA_fb_ua uA_fb_ca cA_1_all cA_fb_ca
    cA_fb_ua uA_sk_ffa cB_0_ffa mB_all uB_fb_ua uB_fb_ca cB_1_all cB_fb_ca cB_fb_ua uB_sk_ffa hmA hmB hbA hbB
    hk_globA hk_globB hrcA_in hrcB_in hw_tot hw_gt2m hep_all hrcA_all hrcB_all hrab_all hra_all hmTT hmFF hmEA
    hmEB hd_leM_bd hA_sk hB_sk hB_ff huAfbu_1 huBfbu_1 hA_fbu_bd hA_fbc_bd hB_fbu_bd hB_fbc_bd huA_in_lb huB_in_lb
    hAm1 hBm1 hA_tail_fbu hA_tail_fbc hB_tail_fbu hB_tail_fbc hAa_sk hBa_sk hBa_ff huAfbu_a huBfbu_a hAa_fbu_bd
    hAa_fbc_bd hBa_fbu_bd hBa_fbc_bd hAa_c hBa_c hAa_u hBa_u hAa_m1 hBa_m1 m_eA_uu m_eA_uc m_eA_cu m_eA_cc m_eB_uu
    m_eB_uc m_eB_cu m_eB_cc m_mA_1 m_uA_fb_u m_uA_fb_c m_cA_1 m_cA_fb_c m_cA_fb_u m_cA_0_ff m_uA_sk_ff m_mB_1
    m_uB_fb_u m_uB_fb_c m_cB_1 m_cB_fb_c m_cB_fb_u m_cB_0_ff m_uB_sk_ff
  have hBu_in_d : (1 ≤ uB_sk_ff + eB_uu + eB_uc + uB_fb_u + uB_fb_c) ∨
      (uB_sk_ff + eB_uu + eB_uc + uB_fb_u + uB_fb_c = 0) :=
    (Nat.eq_zero_or_pos _).elim Or.inr Or.inl
  have hAu_a_d : (1 ≤ uA_sk_ffa + eAa_uu + eAa_uc + uA_fb_ua + uA_fb_ca) ∨
      (uA_sk_ffa + eAa_uu + eAa_uc + uA_fb_ua + uA_fb_ca = 0) :=
    (Nat.eq_zero_or_pos _).elim Or.inr Or.inl
  have hBu_a_d : (1 ≤ uB_sk_ffa + eBa_uu + eBa_uc + uB_fb_ua + uB_fb_ca) ∨
      (uB_sk_ffa + eBa_uu + eBa_uc + uB_fb_ua + uB_fb_ca = 0) :=
    (Nat.eq_zero_or_pos _).elim Or.inr Or.inl
  have hAgt_d : (m + 1 ≤ uA1 + uA_in) ∨ (uA1 + uA_in ≤ m) := Nat.lt_or_ge m (uA1 + uA_in)
  have hBgt_d : (m + 1 ≤ uB1 + uB_in) ∨ (uB1 + uB_in ≤ m) := Nat.lt_or_ge m (uB1 + uB_in)
  rcases hBu_in_d with hBi1 | hBi0
  · rcases hAu_a_d with hAa1 | hAa0
    · have hBa1 := c2_mono_sk uB_sk_ff eB_uu eB_uc uB_fb_u uB_fb_c
        uB_sk_ffa eBa_uu eBa_uc uB_fb_ua uB_fb_ca
        m_uB_sk_ff m_eB_uu m_eB_uc m_uB_fb_u m_uB_fb_c hBi1
      rcases hAgt_d with hAgt | hAle
      · rcases hBgt_d with hBgt | hBle
        · have hd0 := hd_gt_impl hAgt
          exact checkCert_sound env tblC2
            (enC2 ⟨true, 2, false, false, true, true, true, true, true, 0⟩) (mkH
 ⟨true, 2, false, false, true, true, true, true, true, 0⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
              (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod)
              (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
              (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC (fun _ => hd0)
              (fun _ h => bC h) (fun h _ => bC h) nC (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
              (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
              (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
              (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h) bC (fun _ => hAi0)
              (fun _ => ⟨hBi1, hBu_in_impl hBi1⟩) bC
              (fun _ => ⟨hAgt, heA_fb_gt_impl hAgt, hmA_eq_impl hAgt, hfbAc_eq_impl hAgt⟩) bC
              (fun _ _ => hfbAu_impl hAgt) (fun _ h => bC h)
              (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
              (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
              (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_251 c2Chk_126
        · have hd0 := hd_gt_impl hAgt
          exact checkCert_sound env tblC2
            (enC2 ⟨true, 2, false, false, true, true, true, true, false, 0⟩) (mkH
 ⟨true, 2, false, false, true, true, true, true, false, 0⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
              (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod)
              (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
              (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC (fun _ => hd0)
              (fun _ h => bC h) (fun h _ => bC h) nC (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
              (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
              (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
              (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h) bC (fun _ => hAi0)
              (fun _ => ⟨hBi1, hBu_in_impl hBi1⟩) bC
              (fun _ => ⟨hAgt, heA_fb_gt_impl hAgt, hmA_eq_impl hAgt, hfbAc_eq_impl hAgt⟩) bC
              (fun _ _ => hfbAu_impl hAgt) (fun _ h => bC h) bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩)
              (fun h _ => bC h) (fun h _ => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
              (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_250 c2Chk_127
      · rcases hBgt_d with hBgt | hBle
        · rcases hd_le_impl hAle with ⟨hd_m, hd_eq | hd_m2⟩
          · exact checkCert_sound env tblC2
              (enC2 ⟨true, 2, false, false, true, true, true, false, true, 1⟩) (mkH
 ⟨true, 2, false, false, true, true, true, false, true, 1⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
                (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod)
                (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
                (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m)
                (fun h _ => bC h) (fun _ => hd_eq) (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
                (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
                (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
                (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h) bC (fun _ => hAi0)
                (fun _ => ⟨hBi1, hBu_in_impl hBi1⟩) bC bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩)
                (fun h _ => bC h) (fun h _ => bC h)
                (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
                (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_248 c2Chk_128
          · exact checkCert_sound env tblC2
              (enC2 ⟨true, 2, false, false, true, true, true, false, true, 2⟩) (mkH
 ⟨true, 2, false, false, true, true, true, false, true, 2⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
                (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod)
                (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
                (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m)
                (fun h _ => bC h) nC (fun _ _ => hd_m2) (fun h _ => bC h) (fun _ => hSd2) bC
                (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
                (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
                (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h) bC (fun _ => hAi0)
                (fun _ => ⟨hBi1, hBu_in_impl hBi1⟩) bC bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩)
                (fun h _ => bC h) (fun h _ => bC h)
                (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
                (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_249 c2Chk_129
        · rcases hd_le_impl hAle with ⟨hd_m, hd_eq | hd_m2⟩
          · exact checkCert_sound env tblC2
              (enC2 ⟨true, 2, false, false, true, true, true, false, false, 1⟩) (mkH
 ⟨true, 2, false, false, true, true, true, false, false, 1⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
                (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod)
                (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
                (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m)
                (fun h _ => bC h) (fun _ => hd_eq) (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
                (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
                (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
                (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h) bC (fun _ => hAi0)
                (fun _ => ⟨hBi1, hBu_in_impl hBi1⟩) bC bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩)
                (fun h _ => bC h) (fun h _ => bC h) bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩)
                (fun h _ => bC h) (fun h _ => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
                (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_246 c2Chk_130
          · exact checkCert_sound env tblC2
              (enC2 ⟨true, 2, false, false, true, true, true, false, false, 2⟩) (mkH
 ⟨true, 2, false, false, true, true, true, false, false, 2⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
                (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod)
                (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
                (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m)
                (fun h _ => bC h) nC (fun _ _ => hd_m2) (fun h _ => bC h) (fun _ => hSd2) bC
                (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
                (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
                (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h) bC (fun _ => hAi0)
                (fun _ => ⟨hBi1, hBu_in_impl hBi1⟩) bC bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩)
                (fun h _ => bC h) (fun h _ => bC h) bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩)
                (fun h _ => bC h) (fun h _ => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
                (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_247 c2Chk_131
    · have hBa1 := c2_mono_sk uB_sk_ff eB_uu eB_uc uB_fb_u uB_fb_c
        uB_sk_ffa eBa_uu eBa_uc uB_fb_ua uB_fb_ca
        m_uB_sk_ff m_eB_uu m_eB_uc m_uB_fb_u m_uB_fb_c hBi1
      rcases hAgt_d with hAgt | hAle
      · rcases hBgt_d with hBgt | hBle
        · have hd0 := hd_gt_impl hAgt
          exact checkCert_sound env tblC2
            (enC2 ⟨true, 2, false, false, true, false, true, true, true, 0⟩) (mkH
 ⟨true, 2, false, false, true, false, true, true, true, 0⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
              (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod)
              (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
              (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC (fun _ => hd0)
              (fun _ h => bC h) (fun h _ => bC h) nC (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
              (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
              (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
              (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h) bC (fun _ => hAi0)
              (fun _ => ⟨hBi1, hBu_in_impl hBi1⟩) bC
              (fun _ => ⟨hAgt, heA_fb_gt_impl hAgt, hmA_eq_impl hAgt, hfbAc_eq_impl hAgt⟩) bC
              (fun _ _ => hfbAu_impl hAgt) (fun _ h => bC h)
              (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
              (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) bC (fun _ => hAa0)
              (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_245 c2Chk_132
        · have hd0 := hd_gt_impl hAgt
          exact checkCert_sound env tblC2
            (enC2 ⟨true, 2, false, false, true, false, true, true, false, 0⟩) (mkH
 ⟨true, 2, false, false, true, false, true, true, false, 0⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
              (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod)
              (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
              (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC (fun _ => hd0)
              (fun _ h => bC h) (fun h _ => bC h) nC (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
              (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
              (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
              (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h) bC (fun _ => hAi0)
              (fun _ => ⟨hBi1, hBu_in_impl hBi1⟩) bC
              (fun _ => ⟨hAgt, heA_fb_gt_impl hAgt, hmA_eq_impl hAgt, hfbAc_eq_impl hAgt⟩) bC
              (fun _ _ => hfbAu_impl hAgt) (fun _ h => bC h) bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩)
              (fun h _ => bC h) (fun h _ => bC h) bC (fun _ => hAa0) (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC
              ) c2Cert_244 c2Chk_133
      · rcases hBgt_d with hBgt | hBle
        · rcases hd_le_impl hAle with ⟨hd_m, hd_eq | hd_m2⟩
          · exact checkCert_sound env tblC2
              (enC2 ⟨true, 2, false, false, true, false, true, false, true, 1⟩) (mkH
 ⟨true, 2, false, false, true, false, true, false, true, 1⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
                (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod)
                (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
                (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m)
                (fun h _ => bC h) (fun _ => hd_eq) (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
                (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
                (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
                (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h) bC (fun _ => hAi0)
                (fun _ => ⟨hBi1, hBu_in_impl hBi1⟩) bC bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩)
                (fun h _ => bC h) (fun h _ => bC h)
                (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) bC (fun _ => hAa0)
                (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_242 c2Chk_134
          · exact checkCert_sound env tblC2
              (enC2 ⟨true, 2, false, false, true, false, true, false, true, 2⟩) (mkH
 ⟨true, 2, false, false, true, false, true, false, true, 2⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
                (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod)
                (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
                (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m)
                (fun h _ => bC h) nC (fun _ _ => hd_m2) (fun h _ => bC h) (fun _ => hSd2) bC
                (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
                (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
                (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h) bC (fun _ => hAi0)
                (fun _ => ⟨hBi1, hBu_in_impl hBi1⟩) bC bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩)
                (fun h _ => bC h) (fun h _ => bC h)
                (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) bC (fun _ => hAa0)
                (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_243 c2Chk_135
        · rcases hd_le_impl hAle with ⟨hd_m, hd_eq | hd_m2⟩
          · exact checkCert_sound env tblC2
              (enC2 ⟨true, 2, false, false, true, false, true, false, false, 1⟩) (mkH
 ⟨true, 2, false, false, true, false, true, false, false, 1⟩ nC nC (fun _ => hL3) nC
                (fun _ => hPhi2m_od_impl hLod) (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod)
                nC (fun _ => hskB_od_impl hLod) (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h) (fun _ => hd_eq)
                (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                (fun h _ => bC h) (fun h _ => bC h) nC (fun _ => hPhi_od_impl hLod) (fun h _ => bC h)
                (fun _ h => nC h) (fun h _ => bC h) (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h)
                (fun _ h _ => bC h) bC (fun _ => hAi0) (fun _ => ⟨hBi1, hBu_in_impl hBi1⟩) bC
                bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩) (fun h _ => bC h) (fun h _ => bC h) bC (fun _ => hAa0)
                (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_240 c2Chk_136
          · exact checkCert_sound env tblC2
              (enC2 ⟨true, 2, false, false, true, false, true, false, false, 2⟩) (mkH
 ⟨true, 2, false, false, true, false, true, false, false, 2⟩ nC nC (fun _ => hL3) nC
                (fun _ => hPhi2m_od_impl hLod) (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod)
                nC (fun _ => hskB_od_impl hLod) (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h) nC
                (fun _ _ => hd_m2) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                (fun h _ => bC h) (fun h _ => bC h) nC (fun _ => hPhi_od_impl hLod) (fun h _ => bC h)
                (fun _ h => nC h) (fun h _ => bC h) (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h)
                (fun _ h _ => bC h) bC (fun _ => hAi0) (fun _ => ⟨hBi1, hBu_in_impl hBi1⟩) bC
                bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩) (fun h _ => bC h) (fun h _ => bC h) bC (fun _ => hAa0)
                (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_241 c2Chk_137
  · rcases hAu_a_d with hAa1 | hAa0
    · rcases hBu_a_d with hBa1 | hBa0
      · rcases hAgt_d with hAgt | hAle
        · rcases hBgt_d with hBgt | hBle
          · have hd0 := hd_gt_impl hAgt
            exact checkCert_sound env tblC2
              (enC2 ⟨true, 2, false, false, false, true, true, true, true, 0⟩) (mkH
 ⟨true, 2, false, false, false, true, true, true, true, 0⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
                (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod)
                (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
                (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC (fun _ => hd0)
                (fun _ h => bC h) (fun h _ => bC h) nC (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
                (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
                (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
                (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h) bC (fun _ => hAi0)
                bC (fun _ => hBi0) (fun _ => ⟨hAgt, heA_fb_gt_impl hAgt, hmA_eq_impl hAgt, hfbAc_eq_impl hAgt⟩) bC
                (fun _ _ => hfbAu_impl hAgt) (fun _ h => bC h)
                (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
                (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_239 c2Chk_138
          · have hd0 := hd_gt_impl hAgt
            exact checkCert_sound env tblC2
              (enC2 ⟨true, 2, false, false, false, true, true, true, false, 0⟩) (mkH
 ⟨true, 2, false, false, false, true, true, true, false, 0⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
                (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod)
                (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
                (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC (fun _ => hd0)
                (fun _ h => bC h) (fun h _ => bC h) nC (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
                (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
                (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
                (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h) bC (fun _ => hAi0)
                bC (fun _ => hBi0) (fun _ => ⟨hAgt, heA_fb_gt_impl hAgt, hmA_eq_impl hAgt, hfbAc_eq_impl hAgt⟩) bC
                (fun _ _ => hfbAu_impl hAgt) (fun _ h => bC h) bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩)
                (fun h _ => bC h) (fun h _ => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
                (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_238 c2Chk_139
        · rcases hBgt_d with hBgt | hBle
          · rcases hd_le_impl hAle with ⟨hd_m, hd_eq | hd_m2⟩
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 2, false, false, false, true, true, false, true, 1⟩) (mkH
 ⟨true, 2, false, false, false, true, true, false, true, 1⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
                  (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC
                  (fun _ => hskB_od_impl hLod) (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                  (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                  (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h) (fun _ => hd_eq)
                  (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                  (fun h _ => bC h) (fun h _ => bC h) nC (fun _ => hPhi_od_impl hLod) (fun h _ => bC h)
                  (fun _ h => nC h) (fun h _ => bC h) (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h)
                  (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                  bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                  (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
                  (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_236 c2Chk_140
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 2, false, false, false, true, true, false, true, 2⟩) (mkH
 ⟨true, 2, false, false, false, true, true, false, true, 2⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
                  (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC
                  (fun _ => hskB_od_impl hLod) (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                  (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                  (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h) nC
                  (fun _ _ => hd_m2) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                  (fun h _ => bC h) (fun h _ => bC h) nC (fun _ => hPhi_od_impl hLod) (fun h _ => bC h)
                  (fun _ h => nC h) (fun h _ => bC h) (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h)
                  (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                  bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                  (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
                  (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_237 c2Chk_141
          · rcases hd_le_impl hAle with ⟨hd_m, hd_eq | hd_m2⟩
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 2, false, false, false, true, true, false, false, 1⟩) (mkH
 ⟨true, 2, false, false, false, true, true, false, false, 1⟩ nC nC (fun _ => hL3) nC
                  (fun _ => hPhi2m_od_impl hLod) (fun _ => hPhiD2m_od_impl hLod) nC nC
                  (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod) (fun _ => hremA0)
                  (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h)
                  (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h)
                  (fun _ => hd_eq) (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
                  (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
                  (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
                  (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h) bC (fun _ => hAi0)
                  bC (fun _ => hBi0) bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_234 c2Chk_142
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 2, false, false, false, true, true, false, false, 2⟩) (mkH
 ⟨true, 2, false, false, false, true, true, false, false, 2⟩ nC nC (fun _ => hL3) nC
                  (fun _ => hPhi2m_od_impl hLod) (fun _ => hPhiD2m_od_impl hLod) nC nC
                  (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod) (fun _ => hremA0)
                  (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h)
                  (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h)
                  nC (fun _ _ => hd_m2) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                  (fun h _ => bC h) (fun h _ => bC h) nC (fun _ => hPhi_od_impl hLod) (fun h _ => bC h)
                  (fun _ h => nC h) (fun h _ => bC h) (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h)
                  (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                  bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_235 c2Chk_143
      · rcases hAgt_d with hAgt | hAle
        · rcases hBgt_d with hBgt | hBle
          · have hd0 := hd_gt_impl hAgt
            exact checkCert_sound env tblC2
              (enC2 ⟨true, 2, false, false, false, true, false, true, true, 0⟩) (mkH
 ⟨true, 2, false, false, false, true, false, true, true, 0⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
                (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod)
                (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
                (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC (fun _ => hd0)
                (fun _ h => bC h) (fun h _ => bC h) nC (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
                (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
                (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
                (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h) bC (fun _ => hAi0)
                bC (fun _ => hBi0) (fun _ => ⟨hAgt, heA_fb_gt_impl hAgt, hmA_eq_impl hAgt, hfbAc_eq_impl hAgt⟩) bC
                (fun _ _ => hfbAu_impl hAgt) (fun _ h => bC h)
                (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
                bC (fun _ => hBa0)) c2Cert_233 c2Chk_144
          · have hd0 := hd_gt_impl hAgt
            exact checkCert_sound env tblC2
              (enC2 ⟨true, 2, false, false, false, true, false, true, false, 0⟩) (mkH
 ⟨true, 2, false, false, false, true, false, true, false, 0⟩ nC nC (fun _ => hL3) nC
                (fun _ => hPhi2m_od_impl hLod) (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod)
                nC (fun _ => hskB_od_impl hLod) (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                (fun _ => hpS_u) (fun _ => hpS_d) bC bC (fun _ => hd0) (fun _ h => bC h) (fun h _ => bC h) nC
                (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                (fun h _ => bC h) (fun h _ => bC h) nC (fun _ => hPhi_od_impl hLod) (fun h _ => bC h)
                (fun _ h => nC h) (fun h _ => bC h) (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h)
                (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                (fun _ => ⟨hAgt, heA_fb_gt_impl hAgt, hmA_eq_impl hAgt, hfbAc_eq_impl hAgt⟩) bC
                (fun _ _ => hfbAu_impl hAgt) (fun _ h => bC h) bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩)
                (fun h _ => bC h) (fun h _ => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC bC (fun _ => hBa0)
                ) c2Cert_232 c2Chk_145
        · rcases hBgt_d with hBgt | hBle
          · rcases hd_le_impl hAle with ⟨hd_m, hd_eq | hd_m2⟩
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 2, false, false, false, true, false, false, true, 1⟩) (mkH
 ⟨true, 2, false, false, false, true, false, false, true, 1⟩ nC nC (fun _ => hL3) nC
                  (fun _ => hPhi2m_od_impl hLod) (fun _ => hPhiD2m_od_impl hLod) nC nC
                  (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod) (fun _ => hremA0)
                  (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h)
                  (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h)
                  (fun _ => hd_eq) (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
                  (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
                  (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
                  (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h) bC (fun _ => hAi0)
                  bC (fun _ => hBi0) bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                  (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
                  bC (fun _ => hBa0)) c2Cert_230 c2Chk_146
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 2, false, false, false, true, false, false, true, 2⟩) (mkH
 ⟨true, 2, false, false, false, true, false, false, true, 2⟩ nC nC (fun _ => hL3) nC
                  (fun _ => hPhi2m_od_impl hLod) (fun _ => hPhiD2m_od_impl hLod) nC nC
                  (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod) (fun _ => hremA0)
                  (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h)
                  (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h)
                  nC (fun _ _ => hd_m2) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                  (fun h _ => bC h) (fun h _ => bC h) nC (fun _ => hPhi_od_impl hLod) (fun h _ => bC h)
                  (fun _ h => nC h) (fun h _ => bC h) (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h)
                  (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                  bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                  (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC
                  bC (fun _ => hBa0)) c2Cert_231 c2Chk_147
          · rcases hd_le_impl hAle with ⟨hd_m, hd_eq | hd_m2⟩
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 2, false, false, false, true, false, false, false, 1⟩) (mkH
 ⟨true, 2, false, false, false, true, false, false, false, 1⟩ nC nC (fun _ => hL3) nC
                  (fun _ => hPhi2m_od_impl hLod) (fun _ => hPhiD2m_od_impl hLod) nC nC
                  (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod) (fun _ => hremA0)
                  (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h)
                  (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h)
                  (fun _ => hd_eq) (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
                  (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
                  (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
                  (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h) bC (fun _ => hAi0)
                  bC (fun _ => hBi0) bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC bC (fun _ => hBa0)) c2Cert_228 c2Chk_148
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 2, false, false, false, true, false, false, false, 2⟩) (mkH
 ⟨true, 2, false, false, false, true, false, false, false, 2⟩ nC nC (fun _ => hL3) nC
                  (fun _ => hPhi2m_od_impl hLod) (fun _ => hPhiD2m_od_impl hLod) nC nC
                  (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod) (fun _ => hremA0)
                  (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h)
                  (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h)
                  nC (fun _ _ => hd_m2) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                  (fun h _ => bC h) (fun h _ => bC h) nC (fun _ => hPhi_od_impl hLod) (fun h _ => bC h)
                  (fun _ h => nC h) (fun h _ => bC h) (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h)
                  (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                  bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  (fun _ => ⟨hAa1, hAu_a_impl hAa1⟩) bC bC (fun _ => hBa0)) c2Cert_229 c2Chk_149
    · rcases hBu_a_d with hBa1 | hBa0
      · rcases hAgt_d with hAgt | hAle
        · rcases hBgt_d with hBgt | hBle
          · have hd0 := hd_gt_impl hAgt
            exact checkCert_sound env tblC2
              (enC2 ⟨true, 2, false, false, false, false, true, true, true, 0⟩) (mkH
 ⟨true, 2, false, false, false, false, true, true, true, 0⟩ nC nC (fun _ => hL3) nC (fun _ => hPhi2m_od_impl hLod)
                (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod)
                (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC
                (fun _ h => bC h) (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC (fun _ => hd0)
                (fun _ h => bC h) (fun h _ => bC h) nC (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
                (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
                (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
                (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h) bC (fun _ => hAi0)
                bC (fun _ => hBi0) (fun _ => ⟨hAgt, heA_fb_gt_impl hAgt, hmA_eq_impl hAgt, hfbAc_eq_impl hAgt⟩) bC
                (fun _ _ => hfbAu_impl hAgt) (fun _ h => bC h)
                (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) bC (fun _ => hAa0)
                (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_227 c2Chk_150
          · have hd0 := hd_gt_impl hAgt
            exact checkCert_sound env tblC2
              (enC2 ⟨true, 2, false, false, false, false, true, true, false, 0⟩) (mkH
 ⟨true, 2, false, false, false, false, true, true, false, 0⟩ nC nC (fun _ => hL3) nC
                (fun _ => hPhi2m_od_impl hLod) (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod)
                nC (fun _ => hskB_od_impl hLod) (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                (fun _ => hpS_u) (fun _ => hpS_d) bC bC (fun _ => hd0) (fun _ h => bC h) (fun h _ => bC h) nC
                (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                (fun h _ => bC h) (fun h _ => bC h) nC (fun _ => hPhi_od_impl hLod) (fun h _ => bC h)
                (fun _ h => nC h) (fun h _ => bC h) (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h)
                (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                (fun _ => ⟨hAgt, heA_fb_gt_impl hAgt, hmA_eq_impl hAgt, hfbAc_eq_impl hAgt⟩) bC
                (fun _ _ => hfbAu_impl hAgt) (fun _ h => bC h) bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩)
                (fun h _ => bC h) (fun h _ => bC h) bC (fun _ => hAa0) (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC
                ) c2Cert_226 c2Chk_151
        · rcases hBgt_d with hBgt | hBle
          · rcases hd_le_impl hAle with ⟨hd_m, hd_eq | hd_m2⟩
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 2, false, false, false, false, true, false, true, 1⟩) (mkH
 ⟨true, 2, false, false, false, false, true, false, true, 1⟩ nC nC (fun _ => hL3) nC
                  (fun _ => hPhi2m_od_impl hLod) (fun _ => hPhiD2m_od_impl hLod) nC nC
                  (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod) (fun _ => hremA0)
                  (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h)
                  (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h)
                  (fun _ => hd_eq) (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
                  (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
                  (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
                  (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h) bC (fun _ => hAi0)
                  bC (fun _ => hBi0) bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                  (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) bC (fun _ => hAa0)
                  (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_224 c2Chk_152
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 2, false, false, false, false, true, false, true, 2⟩) (mkH
 ⟨true, 2, false, false, false, false, true, false, true, 2⟩ nC nC (fun _ => hL3) nC
                  (fun _ => hPhi2m_od_impl hLod) (fun _ => hPhiD2m_od_impl hLod) nC nC
                  (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod) (fun _ => hremA0)
                  (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h)
                  (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h)
                  nC (fun _ _ => hd_m2) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                  (fun h _ => bC h) (fun h _ => bC h) nC (fun _ => hPhi_od_impl hLod) (fun h _ => bC h)
                  (fun _ h => nC h) (fun h _ => bC h) (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h)
                  (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                  bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                  (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) bC (fun _ => hAa0)
                  (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_225 c2Chk_153
          · rcases hd_le_impl hAle with ⟨hd_m, hd_eq | hd_m2⟩
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 2, false, false, false, false, true, false, false, 1⟩) (mkH
 ⟨true, 2, false, false, false, false, true, false, false, 1⟩ nC nC (fun _ => hL3) nC
                  (fun _ => hPhi2m_od_impl hLod) (fun _ => hPhiD2m_od_impl hLod) nC nC
                  (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod) (fun _ => hremA0)
                  (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h)
                  (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h)
                  (fun _ => hd_eq) (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
                  (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
                  (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
                  (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h) bC (fun _ => hAi0)
                  bC (fun _ => hBi0) bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩) (fun h _ => bC h) (fun h _ => bC h) bC (fun _ => hAa0)
                  (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_222 c2Chk_154
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 2, false, false, false, false, true, false, false, 2⟩) (mkH
 ⟨true, 2, false, false, false, false, true, false, false, 2⟩ nC nC (fun _ => hL3) nC
                  (fun _ => hPhi2m_od_impl hLod) (fun _ => hPhiD2m_od_impl hLod) nC nC
                  (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod) (fun _ => hremA0)
                  (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h)
                  (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h)
                  nC (fun _ _ => hd_m2) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                  (fun h _ => bC h) (fun h _ => bC h) nC (fun _ => hPhi_od_impl hLod) (fun h _ => bC h)
                  (fun _ h => nC h) (fun h _ => bC h) (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h)
                  (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                  bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩) (fun h _ => bC h) (fun h _ => bC h) bC (fun _ => hAa0)
                  (fun _ => ⟨hBa1, hBu_a_impl hBa1⟩) bC) c2Cert_223 c2Chk_155
      · rcases hAgt_d with hAgt | hAle
        · rcases hBgt_d with hBgt | hBle
          · have hd0 := hd_gt_impl hAgt
            exact checkCert_sound env tblC2
              (enC2 ⟨true, 2, false, false, false, false, false, true, true, 0⟩) (mkH
 ⟨true, 2, false, false, false, false, false, true, true, 0⟩ nC nC (fun _ => hL3) nC
                (fun _ => hPhi2m_od_impl hLod) (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod)
                nC (fun _ => hskB_od_impl hLod) (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                (fun _ => hpS_u) (fun _ => hpS_d) bC bC (fun _ => hd0) (fun _ h => bC h) (fun h _ => bC h) nC
                (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                (fun h _ => bC h) (fun h _ => bC h) nC (fun _ => hPhi_od_impl hLod) (fun h _ => bC h)
                (fun _ h => nC h) (fun h _ => bC h) (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h)
                (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                (fun _ => ⟨hAgt, heA_fb_gt_impl hAgt, hmA_eq_impl hAgt, hfbAc_eq_impl hAgt⟩) bC
                (fun _ _ => hfbAu_impl hAgt) (fun _ h => bC h)
                (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) bC (fun _ => hAa0) bC (fun _ => hBa0)
                ) c2Cert_221 c2Chk_156
          · have hd0 := hd_gt_impl hAgt
            exact checkCert_sound env tblC2
              (enC2 ⟨true, 2, false, false, false, false, false, true, false, 0⟩) (mkH
 ⟨true, 2, false, false, false, false, false, true, false, 0⟩ nC nC (fun _ => hL3) nC
                (fun _ => hPhi2m_od_impl hLod) (fun _ => hPhiD2m_od_impl hLod) nC nC (fun _ => hskA_od_impl hLod)
                nC (fun _ => hskB_od_impl hLod) (fun _ => hremA0) (fun _ => hremB0) (fun _ => hremB0) bC
                (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h) (fun h _ => bC h)
                (fun _ => hpS_u) (fun _ => hpS_d) bC bC (fun _ => hd0) (fun _ h => bC h) (fun h _ => bC h) nC
                (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                (fun h _ => bC h) (fun h _ => bC h) nC (fun _ => hPhi_od_impl hLod) (fun h _ => bC h)
                (fun _ h => nC h) (fun h _ => bC h) (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h)
                (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                (fun _ => ⟨hAgt, heA_fb_gt_impl hAgt, hmA_eq_impl hAgt, hfbAc_eq_impl hAgt⟩) bC
                (fun _ _ => hfbAu_impl hAgt) (fun _ h => bC h) bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩)
                (fun h _ => bC h) (fun h _ => bC h) bC (fun _ => hAa0) bC (fun _ => hBa0)) c2Cert_220 c2Chk_157
        · rcases hBgt_d with hBgt | hBle
          · rcases hd_le_impl hAle with ⟨hd_m, hd_eq | hd_m2⟩
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 2, false, false, false, false, false, false, true, 1⟩) (mkH
 ⟨true, 2, false, false, false, false, false, false, true, 1⟩ nC nC (fun _ => hL3) nC
                  (fun _ => hPhi2m_od_impl hLod) (fun _ => hPhiD2m_od_impl hLod) nC nC
                  (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod) (fun _ => hremA0)
                  (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h)
                  (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h)
                  (fun _ => hd_eq) (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
                  (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
                  (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
                  (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h) bC (fun _ => hAi0)
                  bC (fun _ => hBi0) bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                  (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) bC (fun _ => hAa0) bC (fun _ => hBa0)
                  ) c2Cert_218 c2Chk_158
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 2, false, false, false, false, false, false, true, 2⟩) (mkH
 ⟨true, 2, false, false, false, false, false, false, true, 2⟩ nC nC (fun _ => hL3) nC
                  (fun _ => hPhi2m_od_impl hLod) (fun _ => hPhiD2m_od_impl hLod) nC nC
                  (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod) (fun _ => hremA0)
                  (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h)
                  (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h)
                  nC (fun _ _ => hd_m2) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                  (fun h _ => bC h) (fun h _ => bC h) nC (fun _ => hPhi_od_impl hLod) (fun h _ => bC h)
                  (fun _ h => nC h) (fun h _ => bC h) (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h)
                  (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                  bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  (fun _ => ⟨hBgt, heB_fb_gt_impl hBgt, hmB_eq_impl hBgt, hfbBc_eq_impl hBgt⟩) bC
                  (fun _ _ => hfbBu_impl hBgt) (fun _ h => bC h) bC (fun _ => hAa0) bC (fun _ => hBa0)
                  ) c2Cert_219 c2Chk_159
          · rcases hd_le_impl hAle with ⟨hd_m, hd_eq | hd_m2⟩
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 2, false, false, false, false, false, false, false, 1⟩) (mkH
 ⟨true, 2, false, false, false, false, false, false, false, 1⟩ nC nC (fun _ => hL3) nC
                  (fun _ => hPhi2m_od_impl hLod) (fun _ => hPhiD2m_od_impl hLod) nC nC
                  (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod) (fun _ => hremA0)
                  (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h)
                  (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h)
                  (fun _ => hd_eq) (fun _ h => nC h) (fun h _ => bC h) (fun _ => hSd2) bC
                  (fun _ => hcAna2) (fun _ => hcAna2) (fun h _ => bC h) (fun h _ => bC h) nC
                  (fun _ => hPhi_od_impl hLod) (fun h _ => bC h) (fun _ h => nC h) (fun h _ => bC h)
                  (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h) (fun _ h _ => bC h) bC (fun _ => hAi0)
                  bC (fun _ => hBi0) bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩) (fun h _ => bC h) (fun h _ => bC h) bC (fun _ => hAa0)
                  bC (fun _ => hBa0)) c2Cert_216 c2Chk_160
            · exact checkCert_sound env tblC2
                (enC2 ⟨true, 2, false, false, false, false, false, false, false, 2⟩) (mkH
 ⟨true, 2, false, false, false, false, false, false, false, 2⟩ nC nC (fun _ => hL3) nC
                  (fun _ => hPhi2m_od_impl hLod) (fun _ => hPhiD2m_od_impl hLod) nC nC
                  (fun _ => hskA_od_impl hLod) nC (fun _ => hskB_od_impl hLod) (fun _ => hremA0)
                  (fun _ => hremB0) (fun _ => hremB0) bC (fun h _ => bC h) (fun _ => hstr0) bC (fun _ h => bC h)
                  (fun h _ => bC h) (fun _ => hpS_u) (fun _ => hpS_d) bC bC nC (fun _ _ => hd_m) (fun h _ => bC h)
                  nC (fun _ _ => hd_m2) (fun h _ => bC h) (fun _ => hSd2) bC (fun _ => hcAna2) (fun _ => hcAna2)
                  (fun h _ => bC h) (fun h _ => bC h) nC (fun _ => hPhi_od_impl hLod) (fun h _ => bC h)
                  (fun _ h => nC h) (fun h _ => bC h) (fun _ _ => hPhiD_od_impl hLod) (fun _ h _ => bC h)
                  (fun _ h _ => bC h) bC (fun _ => hAi0) bC (fun _ => hBi0)
                  bC (fun _ => ⟨hAle, heA_fb_le_impl hAle⟩) (fun h _ => bC h) (fun h _ => bC h)
                  bC (fun _ => ⟨hBle, heB_fb_le_impl hBle⟩) (fun h _ => bC h) (fun h _ => bC h) bC (fun _ => hAa0)
                  bC (fun _ => hBa0)) c2Cert_217 c2Chk_161


end PNP.BEGY19RepairedNextFarkasCase2A0b
