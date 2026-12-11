/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BEGY19RepairedNextFarkasCase2A1a
import PNP.BEGY19RepairedNextFarkasCase2A1b

/-!
# Case-2b (`w* > 2m`) Farkas Helper (arith_c2_a1) (BEGY '19 §4)

Kernel-checked Case-2b Farkas helper `arith_c2_a1` dispatching over `162` branches.

Reference: Mark Braverman, Klim Efremenko, Ran Gelles, and Michael A. Yitayew, *Optimal Short-Circuit
Resilient Formulas* (*CCC 2019*, LIPIcs Vol. 137, pp. 10:1–10:22,
`https://doi.org/10.4230/LIPIcs.CCC.2019.10`; full version `arXiv:1807.05014v2`,
`https://doi.org/10.48550/arXiv.1807.05014`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BEGY19RepairedNextFarkasCase2A1

open PNP.BEGY19RepairedNextFarkasCase2A1a
open PNP.BEGY19RepairedNextFarkasCase2A1b

set_option linter.unusedVariables false

/-- Case-2b infeasibility helper for Alice (`strad = True`). -/
theorem arith_c2_a1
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
    (hremA1 : remA = 1) (hstr1 : strad_fb ≤ 1) (hstre : strad_fb ≤ eA_uc + eA_cc)
    (hPhiD_o : (2 ≤ L ∧ 2 * uA1 + 2 * uA_in ≤ 2 * eA_uu + 2 * eA_cu + 2 * cB1 + 2 * ((cB_1 + cB_fb_c + cB_fb_u +
       cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc) + L) ∨ (L = 1 ∧ uA1 + uA_in ≤ eA_uu + eA_cu + cB1 + ((cB_1 +
       cB_fb_c + cB_fb_u + cB_0_ff + eB_cu + eB_cc) + eB_uc + eB_cc)))
    (hAu_in_impl : 1 ≤ uA_sk_ff + eA_uu + eA_uc + uA_fb_u + uA_fb_c → cA1 ≤ mA_1 + eA_cu)
    (hBu_in_impl : 1 ≤ uB_sk_ff + eB_uu + eB_uc + uB_fb_u + uB_fb_c → cB1 ≤ mB_1 + eB_cu)
    (hAu_a_impl : 1 ≤ uA_sk_ffa + eAa_uu + eAa_uc + uA_fb_ua + uA_fb_ca → cA1 ≤ mA_all + eAa_cu)
    (hBu_a_impl : 1 ≤ uB_sk_ffa + eBa_uu + eBa_uc + uB_fb_ua + uB_fb_ca → cB1 ≤ mB_all + eBa_cu)
    (heA_fb_gt_impl : m + 1 ≤ uA1 + uA_in → eA_uu + eA_cu + m ≤ uA1 + uA_in + bothTT + (eB_uu + eB_uc + eB_cu +
       eB_cc) + 1)
    (hmA_eq_impl : m + 1 ≤ uA1 + uA_in → mA_all = mA_1)
    (hfbAc_eq_impl : m + 1 ≤ uA1 + uA_in → cA_fb_ua = cA_fb_u)
    (hfbAu_impl : m + 1 ≤ uA1 + uA_in → uA_fb_ua ≤ uA_fb_u + 1)
    (heA_fb_le_impl : uA1 + uA_in ≤ m → eA_uu + eA_cu ≤ bothTT + (eB_uu + eB_uc + eB_cu + eB_cc) + 1)
    (heB_fb_gt_impl : m + 1 ≤ uB1 + uB_in → eB_uu + eB_cu + m ≤ uB1 + uB_in + bothTT + (eA_uu + eA_uc + eA_cu +
       eA_cc) + 1)
    (hmB_eq_impl : m + 1 ≤ uB1 + uB_in → mB_all = mB_1)
    (hfbBc_eq_impl : m + 1 ≤ uB1 + uB_in → cB_fb_ua = cB_fb_u)
    (hfbBu_impl : m + 1 ≤ uB1 + uB_in → uB_fb_ua ≤ uB_fb_u + 1)
    (heB_fb_le_impl : uB1 + uB_in ≤ m → eB_uu + eB_cu ≤ bothTT + (eA_uu + eA_uc + eA_cu + eA_cc) + 1)
    (hd_gt_impl : m + 1 ≤ uA1 + uA_in → d_out_leM = 0)
    (hd_le_impl : uA1 + uA_in ≤ m → uA1 + uA_in + d_out_leM ≤ m ∧ (d_out_leM = d_out ∨ uA1 + uA_in +
       d_out_leM = m))
    : False := by
  have hAu_in_d : (1 ≤ uA_sk_ff + eA_uu + eA_uc + uA_fb_u + uA_fb_c) ∨
      (uA_sk_ff + eA_uu + eA_uc + uA_fb_u + uA_fb_c = 0) :=
    (Nat.eq_zero_or_pos _).elim Or.inr Or.inl
  have hL_d : L = 1 ∨ (2 ≤ L ∧ L % 2 = 0) ∨ (3 ≤ L ∧ L % 2 = 1) := by
    rcases Nat.eq_or_lt_of_le hL with h1 | h2
    · exact Or.inl h1.symm
    · rcases Nat.mod_two_eq_zero_or_one L with hm0 | hm1
      · exact Or.inr (Or.inl ⟨h2, hm0⟩)
      · rcases Nat.eq_or_lt_of_le h2 with h2e | h3
        · exact Or.inr (Or.inl ⟨h2, by rw [← h2e]⟩)
        · exact Or.inr (Or.inr ⟨h3, hm1⟩)
  rcases hL_d with hL1 | ⟨hL2, hLev⟩ | ⟨hL3, hLod⟩
  · have hLod : L % 2 = 1 := by rw [hL1]
    have hpd := hPhiD_o.elim
      (fun h => False.elim (by rw [hL1] at h; exact Nat.not_succ_le_self 1 h.1)) (fun h => h.2)
    rcases hAu_in_d with hAi1 | hAi0
    · exact arith_c2_a1_leaf_0_T L m uA1 cA1 uB1 cB1 uA_in uB_in uA_out cA_out uB_out cB_out d_out d_out_leM
        strad_fb bothTT remA remB eA_uu eA_uc eA_cu eA_cc eB_uu eB_uc eB_cu eB_cc cA_notA2 cA_0_ff mA_1 uA_fb_u
        uA_fb_c cA_1 cA_fb_c cA_fb_u uA_sk_ff cB_0_ff mB_1 uB_fb_u uB_fb_c cB_1 cB_fb_c cB_fb_u uB_sk_ff n_out
        TT_all remA_all remB_all eAa_uu eAa_uc eAa_cu eAa_cc eBa_uu eBa_uc eBa_cu eBa_cc cA_0_ffa mA_all uA_fb_ua
        uA_fb_ca cA_1_all cA_fb_ca cA_fb_ua uA_sk_ffa cB_0_ffa mB_all uB_fb_ua uB_fb_ca cB_1_all cB_fb_ca cB_fb_ua
        uB_sk_ffa hL hmA hmB hbA hbB hk_globA hk_globB hrcA_in hrcB_in hw_tot hw_gt2m hep_all hrcA_all hrcB_all
        hrab_all hra_all hmTT hmFF hmEA hmEB hd_leM_bd hA_sk hB_sk hB_ff huAfbu_1 huBfbu_1 hA_fbu_bd hA_fbc_bd
        hB_fbu_bd hB_fbc_bd huA_in_lb huB_in_lb hAm1 hBm1 hA_tail_fbu hA_tail_fbc hB_tail_fbu hB_tail_fbc hAa_sk
        hBa_sk hBa_ff huAfbu_a huBfbu_a hAa_fbu_bd hAa_fbc_bd hBa_fbu_bd hBa_fbc_bd hAa_c hBa_c hAa_u hBa_u hAa_m1
        hBa_m1 m_eA_uu m_eA_uc m_eA_cu m_eA_cc m_eB_uu m_eB_uc m_eB_cu m_eB_cc m_mA_1 m_uA_fb_u m_uA_fb_c m_cA_1
        m_cA_fb_c m_cA_fb_u m_cA_0_ff m_uA_sk_ff m_mB_1 m_uB_fb_u m_uB_fb_c m_cB_1 m_cB_fb_c m_cB_fb_u m_cB_0_ff
        m_uB_sk_ff hPhi2m_ev_impl hPhi2m_od_impl hPhiD2m_od_impl hL1_eA_impl hskA_ev_impl hskA_od_impl
        hskB_ev_impl hskB_od_impl hPhi_ev_impl hPhi_od_impl hremB0 hpS_u hpS_d hSd2 hcAna2 hremA1 hstr1 hstre
        hPhiD_o hAu_in_impl hBu_in_impl hAu_a_impl hBu_a_impl heA_fb_gt_impl hmA_eq_impl hfbAc_eq_impl hfbAu_impl
        heA_fb_le_impl heB_fb_gt_impl hmB_eq_impl hfbBc_eq_impl hfbBu_impl heB_fb_le_impl hd_gt_impl hd_le_impl
        hL1 hLod hpd hAi1
    · exact arith_c2_a1_leaf_0_F L m uA1 cA1 uB1 cB1 uA_in uB_in uA_out cA_out uB_out cB_out d_out d_out_leM
        strad_fb bothTT remA remB eA_uu eA_uc eA_cu eA_cc eB_uu eB_uc eB_cu eB_cc cA_notA2 cA_0_ff mA_1 uA_fb_u
        uA_fb_c cA_1 cA_fb_c cA_fb_u uA_sk_ff cB_0_ff mB_1 uB_fb_u uB_fb_c cB_1 cB_fb_c cB_fb_u uB_sk_ff n_out
        TT_all remA_all remB_all eAa_uu eAa_uc eAa_cu eAa_cc eBa_uu eBa_uc eBa_cu eBa_cc cA_0_ffa mA_all uA_fb_ua
        uA_fb_ca cA_1_all cA_fb_ca cA_fb_ua uA_sk_ffa cB_0_ffa mB_all uB_fb_ua uB_fb_ca cB_1_all cB_fb_ca cB_fb_ua
        uB_sk_ffa hL hmA hmB hbA hbB hk_globA hk_globB hrcA_in hrcB_in hw_tot hw_gt2m hep_all hrcA_all hrcB_all
        hrab_all hra_all hmTT hmFF hmEA hmEB hd_leM_bd hA_sk hB_sk hB_ff huAfbu_1 huBfbu_1 hA_fbu_bd hA_fbc_bd
        hB_fbu_bd hB_fbc_bd huA_in_lb huB_in_lb hAm1 hBm1 hA_tail_fbu hA_tail_fbc hB_tail_fbu hB_tail_fbc hAa_sk
        hBa_sk hBa_ff huAfbu_a huBfbu_a hAa_fbu_bd hAa_fbc_bd hBa_fbu_bd hBa_fbc_bd hAa_c hBa_c hAa_u hBa_u hAa_m1
        hBa_m1 m_eA_uu m_eA_uc m_eA_cu m_eA_cc m_eB_uu m_eB_uc m_eB_cu m_eB_cc m_mA_1 m_uA_fb_u m_uA_fb_c m_cA_1
        m_cA_fb_c m_cA_fb_u m_cA_0_ff m_uA_sk_ff m_mB_1 m_uB_fb_u m_uB_fb_c m_cB_1 m_cB_fb_c m_cB_fb_u m_cB_0_ff
        m_uB_sk_ff hPhi2m_ev_impl hPhi2m_od_impl hPhiD2m_od_impl hL1_eA_impl hskA_ev_impl hskA_od_impl
        hskB_ev_impl hskB_od_impl hPhi_ev_impl hPhi_od_impl hremB0 hpS_u hpS_d hSd2 hcAna2 hremA1 hstr1 hstre
        hPhiD_o hAu_in_impl hBu_in_impl hAu_a_impl hBu_a_impl heA_fb_gt_impl hmA_eq_impl hfbAc_eq_impl hfbAu_impl
        heA_fb_le_impl heB_fb_gt_impl hmB_eq_impl hfbBc_eq_impl hfbBu_impl heB_fb_le_impl hd_gt_impl hd_le_impl
        hL1 hLod hpd hAi0
  · have hpd := hPhiD_o.elim (fun h => h.2)
      (fun h => False.elim (by rw [h.1] at hL2; exact Nat.not_succ_le_self 1 hL2))
    rcases hAu_in_d with hAi1 | hAi0
    · exact arith_c2_a1_leaf_1_T L m uA1 cA1 uB1 cB1 uA_in uB_in uA_out cA_out uB_out cB_out d_out d_out_leM
        strad_fb bothTT remA remB eA_uu eA_uc eA_cu eA_cc eB_uu eB_uc eB_cu eB_cc cA_notA2 cA_0_ff mA_1 uA_fb_u
        uA_fb_c cA_1 cA_fb_c cA_fb_u uA_sk_ff cB_0_ff mB_1 uB_fb_u uB_fb_c cB_1 cB_fb_c cB_fb_u uB_sk_ff n_out
        TT_all remA_all remB_all eAa_uu eAa_uc eAa_cu eAa_cc eBa_uu eBa_uc eBa_cu eBa_cc cA_0_ffa mA_all uA_fb_ua
        uA_fb_ca cA_1_all cA_fb_ca cA_fb_ua uA_sk_ffa cB_0_ffa mB_all uB_fb_ua uB_fb_ca cB_1_all cB_fb_ca cB_fb_ua
        uB_sk_ffa hL hmA hmB hbA hbB hk_globA hk_globB hrcA_in hrcB_in hw_tot hw_gt2m hep_all hrcA_all hrcB_all
        hrab_all hra_all hmTT hmFF hmEA hmEB hd_leM_bd hA_sk hB_sk hB_ff huAfbu_1 huBfbu_1 hA_fbu_bd hA_fbc_bd
        hB_fbu_bd hB_fbc_bd huA_in_lb huB_in_lb hAm1 hBm1 hA_tail_fbu hA_tail_fbc hB_tail_fbu hB_tail_fbc hAa_sk
        hBa_sk hBa_ff huAfbu_a huBfbu_a hAa_fbu_bd hAa_fbc_bd hBa_fbu_bd hBa_fbc_bd hAa_c hBa_c hAa_u hBa_u hAa_m1
        hBa_m1 m_eA_uu m_eA_uc m_eA_cu m_eA_cc m_eB_uu m_eB_uc m_eB_cu m_eB_cc m_mA_1 m_uA_fb_u m_uA_fb_c m_cA_1
        m_cA_fb_c m_cA_fb_u m_cA_0_ff m_uA_sk_ff m_mB_1 m_uB_fb_u m_uB_fb_c m_cB_1 m_cB_fb_c m_cB_fb_u m_cB_0_ff
        m_uB_sk_ff hPhi2m_ev_impl hPhi2m_od_impl hPhiD2m_od_impl hL1_eA_impl hskA_ev_impl hskA_od_impl
        hskB_ev_impl hskB_od_impl hPhi_ev_impl hPhi_od_impl hremB0 hpS_u hpS_d hSd2 hcAna2 hremA1 hstr1 hstre
        hPhiD_o hAu_in_impl hBu_in_impl hAu_a_impl hBu_a_impl heA_fb_gt_impl hmA_eq_impl hfbAc_eq_impl hfbAu_impl
        heA_fb_le_impl heB_fb_gt_impl hmB_eq_impl hfbBc_eq_impl hfbBu_impl heB_fb_le_impl hd_gt_impl hd_le_impl
        hL2 hLev hpd hAi1
    · exact arith_c2_a1_leaf_1_F L m uA1 cA1 uB1 cB1 uA_in uB_in uA_out cA_out uB_out cB_out d_out d_out_leM
        strad_fb bothTT remA remB eA_uu eA_uc eA_cu eA_cc eB_uu eB_uc eB_cu eB_cc cA_notA2 cA_0_ff mA_1 uA_fb_u
        uA_fb_c cA_1 cA_fb_c cA_fb_u uA_sk_ff cB_0_ff mB_1 uB_fb_u uB_fb_c cB_1 cB_fb_c cB_fb_u uB_sk_ff n_out
        TT_all remA_all remB_all eAa_uu eAa_uc eAa_cu eAa_cc eBa_uu eBa_uc eBa_cu eBa_cc cA_0_ffa mA_all uA_fb_ua
        uA_fb_ca cA_1_all cA_fb_ca cA_fb_ua uA_sk_ffa cB_0_ffa mB_all uB_fb_ua uB_fb_ca cB_1_all cB_fb_ca cB_fb_ua
        uB_sk_ffa hL hmA hmB hbA hbB hk_globA hk_globB hrcA_in hrcB_in hw_tot hw_gt2m hep_all hrcA_all hrcB_all
        hrab_all hra_all hmTT hmFF hmEA hmEB hd_leM_bd hA_sk hB_sk hB_ff huAfbu_1 huBfbu_1 hA_fbu_bd hA_fbc_bd
        hB_fbu_bd hB_fbc_bd huA_in_lb huB_in_lb hAm1 hBm1 hA_tail_fbu hA_tail_fbc hB_tail_fbu hB_tail_fbc hAa_sk
        hBa_sk hBa_ff huAfbu_a huBfbu_a hAa_fbu_bd hAa_fbc_bd hBa_fbu_bd hBa_fbc_bd hAa_c hBa_c hAa_u hBa_u hAa_m1
        hBa_m1 m_eA_uu m_eA_uc m_eA_cu m_eA_cc m_eB_uu m_eB_uc m_eB_cu m_eB_cc m_mA_1 m_uA_fb_u m_uA_fb_c m_cA_1
        m_cA_fb_c m_cA_fb_u m_cA_0_ff m_uA_sk_ff m_mB_1 m_uB_fb_u m_uB_fb_c m_cB_1 m_cB_fb_c m_cB_fb_u m_cB_0_ff
        m_uB_sk_ff hPhi2m_ev_impl hPhi2m_od_impl hPhiD2m_od_impl hL1_eA_impl hskA_ev_impl hskA_od_impl
        hskB_ev_impl hskB_od_impl hPhi_ev_impl hPhi_od_impl hremB0 hpS_u hpS_d hSd2 hcAna2 hremA1 hstr1 hstre
        hPhiD_o hAu_in_impl hBu_in_impl hAu_a_impl hBu_a_impl heA_fb_gt_impl hmA_eq_impl hfbAc_eq_impl hfbAu_impl
        heA_fb_le_impl heB_fb_gt_impl hmB_eq_impl hfbBc_eq_impl hfbBu_impl heB_fb_le_impl hd_gt_impl hd_le_impl
        hL2 hLev hpd hAi0
  · have hpd := hPhiD_o.elim (fun h => h.2)
      (fun h => False.elim (by rw [h.1] at hL3; exact Nat.not_succ_le_self 1 (Nat.le_trans (by decide) hL3)))
    rcases hAu_in_d with hAi1 | hAi0
    · exact arith_c2_a1_leaf_2_T L m uA1 cA1 uB1 cB1 uA_in uB_in uA_out cA_out uB_out cB_out d_out d_out_leM
        strad_fb bothTT remA remB eA_uu eA_uc eA_cu eA_cc eB_uu eB_uc eB_cu eB_cc cA_notA2 cA_0_ff mA_1 uA_fb_u
        uA_fb_c cA_1 cA_fb_c cA_fb_u uA_sk_ff cB_0_ff mB_1 uB_fb_u uB_fb_c cB_1 cB_fb_c cB_fb_u uB_sk_ff n_out
        TT_all remA_all remB_all eAa_uu eAa_uc eAa_cu eAa_cc eBa_uu eBa_uc eBa_cu eBa_cc cA_0_ffa mA_all uA_fb_ua
        uA_fb_ca cA_1_all cA_fb_ca cA_fb_ua uA_sk_ffa cB_0_ffa mB_all uB_fb_ua uB_fb_ca cB_1_all cB_fb_ca cB_fb_ua
        uB_sk_ffa hL hmA hmB hbA hbB hk_globA hk_globB hrcA_in hrcB_in hw_tot hw_gt2m hep_all hrcA_all hrcB_all
        hrab_all hra_all hmTT hmFF hmEA hmEB hd_leM_bd hA_sk hB_sk hB_ff huAfbu_1 huBfbu_1 hA_fbu_bd hA_fbc_bd
        hB_fbu_bd hB_fbc_bd huA_in_lb huB_in_lb hAm1 hBm1 hA_tail_fbu hA_tail_fbc hB_tail_fbu hB_tail_fbc hAa_sk
        hBa_sk hBa_ff huAfbu_a huBfbu_a hAa_fbu_bd hAa_fbc_bd hBa_fbu_bd hBa_fbc_bd hAa_c hBa_c hAa_u hBa_u hAa_m1
        hBa_m1 m_eA_uu m_eA_uc m_eA_cu m_eA_cc m_eB_uu m_eB_uc m_eB_cu m_eB_cc m_mA_1 m_uA_fb_u m_uA_fb_c m_cA_1
        m_cA_fb_c m_cA_fb_u m_cA_0_ff m_uA_sk_ff m_mB_1 m_uB_fb_u m_uB_fb_c m_cB_1 m_cB_fb_c m_cB_fb_u m_cB_0_ff
        m_uB_sk_ff hPhi2m_ev_impl hPhi2m_od_impl hPhiD2m_od_impl hL1_eA_impl hskA_ev_impl hskA_od_impl
        hskB_ev_impl hskB_od_impl hPhi_ev_impl hPhi_od_impl hremB0 hpS_u hpS_d hSd2 hcAna2 hremA1 hstr1 hstre
        hPhiD_o hAu_in_impl hBu_in_impl hAu_a_impl hBu_a_impl heA_fb_gt_impl hmA_eq_impl hfbAc_eq_impl hfbAu_impl
        heA_fb_le_impl heB_fb_gt_impl hmB_eq_impl hfbBc_eq_impl hfbBu_impl heB_fb_le_impl hd_gt_impl hd_le_impl
        hL3 hLod hpd hAi1
    · exact arith_c2_a1_leaf_2_F L m uA1 cA1 uB1 cB1 uA_in uB_in uA_out cA_out uB_out cB_out d_out d_out_leM
        strad_fb bothTT remA remB eA_uu eA_uc eA_cu eA_cc eB_uu eB_uc eB_cu eB_cc cA_notA2 cA_0_ff mA_1 uA_fb_u
        uA_fb_c cA_1 cA_fb_c cA_fb_u uA_sk_ff cB_0_ff mB_1 uB_fb_u uB_fb_c cB_1 cB_fb_c cB_fb_u uB_sk_ff n_out
        TT_all remA_all remB_all eAa_uu eAa_uc eAa_cu eAa_cc eBa_uu eBa_uc eBa_cu eBa_cc cA_0_ffa mA_all uA_fb_ua
        uA_fb_ca cA_1_all cA_fb_ca cA_fb_ua uA_sk_ffa cB_0_ffa mB_all uB_fb_ua uB_fb_ca cB_1_all cB_fb_ca cB_fb_ua
        uB_sk_ffa hL hmA hmB hbA hbB hk_globA hk_globB hrcA_in hrcB_in hw_tot hw_gt2m hep_all hrcA_all hrcB_all
        hrab_all hra_all hmTT hmFF hmEA hmEB hd_leM_bd hA_sk hB_sk hB_ff huAfbu_1 huBfbu_1 hA_fbu_bd hA_fbc_bd
        hB_fbu_bd hB_fbc_bd huA_in_lb huB_in_lb hAm1 hBm1 hA_tail_fbu hA_tail_fbc hB_tail_fbu hB_tail_fbc hAa_sk
        hBa_sk hBa_ff huAfbu_a huBfbu_a hAa_fbu_bd hAa_fbc_bd hBa_fbu_bd hBa_fbc_bd hAa_c hBa_c hAa_u hBa_u hAa_m1
        hBa_m1 m_eA_uu m_eA_uc m_eA_cu m_eA_cc m_eB_uu m_eB_uc m_eB_cu m_eB_cc m_mA_1 m_uA_fb_u m_uA_fb_c m_cA_1
        m_cA_fb_c m_cA_fb_u m_cA_0_ff m_uA_sk_ff m_mB_1 m_uB_fb_u m_uB_fb_c m_cB_1 m_cB_fb_c m_cB_fb_u m_cB_0_ff
        m_uB_sk_ff hPhi2m_ev_impl hPhi2m_od_impl hPhiD2m_od_impl hL1_eA_impl hskA_ev_impl hskA_od_impl
        hskB_ev_impl hskB_od_impl hPhi_ev_impl hPhi_od_impl hremB0 hpS_u hpS_d hSd2 hcAna2 hremA1 hstr1 hstre
        hPhiD_o hAu_in_impl hBu_in_impl hAu_a_impl hBu_a_impl heA_fb_gt_impl hmA_eq_impl hfbAc_eq_impl hfbAu_impl
        heA_fb_le_impl heB_fb_gt_impl hmB_eq_impl hfbBc_eq_impl hfbBu_impl heB_fb_le_impl hd_gt_impl hd_le_impl
        hL3 hLod hpd hAi0

end PNP.BEGY19RepairedNextFarkasCase2A1
