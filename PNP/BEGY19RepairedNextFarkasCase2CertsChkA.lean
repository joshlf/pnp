/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BEGY19RepairedNextFarkasCase2CertsA
import PNP.BEGY19RepairedNextFarkasCase2CertsB
import PNP.BEGY19RepairedNextFarkasCase2CertsC

/-!
# Case-2b Certificate Checks Part A (0..161) (BEGY '19 §4)

Kernel-checked `rfl` verification lemmas split from `BEGY19RepairedNextFarkasCase2Certs` so
each module stays well below per-file compilation budgets.

Reference: Mark Braverman, Klim Efremenko, Ran Gelles, and Michael A. Yitayew, *Optimal Short-Circuit
Resilient Formulas* (*CCC 2019*, LIPIcs Vol. 137, pp. 10:1–10:22,
`https://doi.org/10.4230/LIPIcs.CCC.2019.10`; full version `arXiv:1807.05014v2`,
`https://doi.org/10.48550/arXiv.1807.05014`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BEGY19RepairedNextFarkasCase2Certs

open FarkasPos
open PNP.BEGY19RepairedNextFarkasCase2Defs
open PNP.BEGY19RepairedNextFarkasCase2CertsA
open PNP.BEGY19RepairedNextFarkasCase2CertsB
open PNP.BEGY19RepairedNextFarkasCase2CertsC

/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_0 :
    checkCert tblC2 (enC2 ⟨true, 0, false, true, true, true, true, true, true, 0⟩) c2Cert_53 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_1 :
    checkCert tblC2 (enC2 ⟨true, 0, false, true, true, true, true, true, false, 0⟩) c2Cert_52 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_2 :
    checkCert tblC2 (enC2 ⟨true, 0, false, true, true, true, true, false, true, 1⟩) c2Cert_50 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_3 :
    checkCert tblC2 (enC2 ⟨true, 0, false, true, true, true, true, false, true, 2⟩) c2Cert_51 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_4 :
    checkCert tblC2 (enC2 ⟨true, 0, false, true, true, true, true, false, false, 1⟩) c2Cert_48 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_5 :
    checkCert tblC2 (enC2 ⟨true, 0, false, true, true, true, true, false, false, 2⟩) c2Cert_49 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_6 :
    checkCert tblC2 (enC2 ⟨true, 0, false, true, false, true, true, true, true, 0⟩) c2Cert_47 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_7 :
    checkCert tblC2 (enC2 ⟨true, 0, false, true, false, true, true, true, false, 0⟩) c2Cert_46 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_8 :
    checkCert tblC2 (enC2 ⟨true, 0, false, true, false, true, true, false, true, 1⟩) c2Cert_44 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_9 :
    checkCert tblC2 (enC2 ⟨true, 0, false, true, false, true, true, false, true, 2⟩) c2Cert_45 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_10 :
    checkCert tblC2 (enC2 ⟨true, 0, false, true, false, true, true, false, false, 1⟩) c2Cert_42 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_11 :
    checkCert tblC2 (enC2 ⟨true, 0, false, true, false, true, true, false, false, 2⟩) c2Cert_43 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_12 :
    checkCert tblC2 (enC2 ⟨true, 0, false, true, false, true, false, true, true, 0⟩) c2Cert_41 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_13 :
    checkCert tblC2 (enC2 ⟨true, 0, false, true, false, true, false, true, false, 0⟩) c2Cert_40 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_14 :
    checkCert tblC2 (enC2 ⟨true, 0, false, true, false, true, false, false, true, 1⟩) c2Cert_38 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_15 :
    checkCert tblC2 (enC2 ⟨true, 0, false, true, false, true, false, false, true, 2⟩) c2Cert_39 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_16 :
    checkCert tblC2 (enC2 ⟨true, 0, false, true, false, true, false, false, false, 1⟩) c2Cert_36 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_17 :
    checkCert tblC2 (enC2 ⟨true, 0, false, true, false, true, false, false, false, 2⟩) c2Cert_37 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_18 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, true, true, true, true, true, 0⟩) c2Cert_35 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_19 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, true, true, true, true, false, 0⟩) c2Cert_34 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_20 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, true, true, true, false, true, 1⟩) c2Cert_32 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_21 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, true, true, true, false, true, 2⟩) c2Cert_33 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_22 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, true, true, true, false, false, 1⟩) c2Cert_30 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_23 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, true, true, true, false, false, 2⟩) c2Cert_31 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_24 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, true, false, true, true, true, 0⟩) c2Cert_29 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_25 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, true, false, true, true, false, 0⟩) c2Cert_28 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_26 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, true, false, true, false, true, 1⟩) c2Cert_26 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_27 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, true, false, true, false, true, 2⟩) c2Cert_27 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_28 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, true, false, true, false, false, 1⟩) c2Cert_24 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_29 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, true, false, true, false, false, 2⟩) c2Cert_25 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_30 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, false, true, true, true, true, 0⟩) c2Cert_23 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_31 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, false, true, true, true, false, 0⟩) c2Cert_22 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_32 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, false, true, true, false, true, 1⟩) c2Cert_20 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_33 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, false, true, true, false, true, 2⟩) c2Cert_21 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_34 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, false, true, true, false, false, 1⟩) c2Cert_18 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_35 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, false, true, true, false, false, 2⟩) c2Cert_19 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_36 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, false, true, false, true, true, 0⟩) c2Cert_17 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_37 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, false, true, false, true, false, 0⟩) c2Cert_16 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_38 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, false, true, false, false, true, 1⟩) c2Cert_14 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_39 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, false, true, false, false, true, 2⟩) c2Cert_15 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_40 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, false, true, false, false, false, 1⟩) c2Cert_12 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_41 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, false, true, false, false, false, 2⟩) c2Cert_13 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_42 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, false, false, true, true, true, 0⟩) c2Cert_11 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_43 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, false, false, true, true, false, 0⟩) c2Cert_10 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_44 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, false, false, true, false, true, 1⟩) c2Cert_8 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_45 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, false, false, true, false, true, 2⟩) c2Cert_9 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_46 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, false, false, true, false, false, 1⟩) c2Cert_6 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_47 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, false, false, true, false, false, 2⟩) c2Cert_7 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_48 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, false, false, false, true, true, 0⟩) c2Cert_5 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_49 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, false, false, false, true, false, 0⟩) c2Cert_4 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_50 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, false, false, false, false, true, 1⟩) c2Cert_2 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_51 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, false, false, false, false, true, 2⟩) c2Cert_3 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_52 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, false, false, false, false, false, 1⟩) c2Cert_0 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_53 :
    checkCert tblC2 (enC2 ⟨true, 0, false, false, false, false, false, false, false, 2⟩) c2Cert_1 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_54 :
    checkCert tblC2 (enC2 ⟨true, 1, false, true, true, true, true, true, true, 0⟩) c2Cert_161 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_55 :
    checkCert tblC2 (enC2 ⟨true, 1, false, true, true, true, true, true, false, 0⟩) c2Cert_160 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_56 :
    checkCert tblC2 (enC2 ⟨true, 1, false, true, true, true, true, false, true, 1⟩) c2Cert_158 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_57 :
    checkCert tblC2 (enC2 ⟨true, 1, false, true, true, true, true, false, true, 2⟩) c2Cert_159 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_58 :
    checkCert tblC2 (enC2 ⟨true, 1, false, true, true, true, true, false, false, 1⟩) c2Cert_156 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_59 :
    checkCert tblC2 (enC2 ⟨true, 1, false, true, true, true, true, false, false, 2⟩) c2Cert_157 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_60 :
    checkCert tblC2 (enC2 ⟨true, 1, false, true, false, true, true, true, true, 0⟩) c2Cert_155 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_61 :
    checkCert tblC2 (enC2 ⟨true, 1, false, true, false, true, true, true, false, 0⟩) c2Cert_154 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_62 :
    checkCert tblC2 (enC2 ⟨true, 1, false, true, false, true, true, false, true, 1⟩) c2Cert_152 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_63 :
    checkCert tblC2 (enC2 ⟨true, 1, false, true, false, true, true, false, true, 2⟩) c2Cert_153 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_64 :
    checkCert tblC2 (enC2 ⟨true, 1, false, true, false, true, true, false, false, 1⟩) c2Cert_150 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_65 :
    checkCert tblC2 (enC2 ⟨true, 1, false, true, false, true, true, false, false, 2⟩) c2Cert_151 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_66 :
    checkCert tblC2 (enC2 ⟨true, 1, false, true, false, true, false, true, true, 0⟩) c2Cert_149 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_67 :
    checkCert tblC2 (enC2 ⟨true, 1, false, true, false, true, false, true, false, 0⟩) c2Cert_148 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_68 :
    checkCert tblC2 (enC2 ⟨true, 1, false, true, false, true, false, false, true, 1⟩) c2Cert_146 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_69 :
    checkCert tblC2 (enC2 ⟨true, 1, false, true, false, true, false, false, true, 2⟩) c2Cert_147 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_70 :
    checkCert tblC2 (enC2 ⟨true, 1, false, true, false, true, false, false, false, 1⟩) c2Cert_144 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_71 :
    checkCert tblC2 (enC2 ⟨true, 1, false, true, false, true, false, false, false, 2⟩) c2Cert_145 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_72 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, true, true, true, true, true, 0⟩) c2Cert_143 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_73 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, true, true, true, true, false, 0⟩) c2Cert_142 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_74 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, true, true, true, false, true, 1⟩) c2Cert_140 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_75 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, true, true, true, false, true, 2⟩) c2Cert_141 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_76 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, true, true, true, false, false, 1⟩) c2Cert_138 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_77 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, true, true, true, false, false, 2⟩) c2Cert_139 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_78 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, true, false, true, true, true, 0⟩) c2Cert_137 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_79 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, true, false, true, true, false, 0⟩) c2Cert_136 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_80 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, true, false, true, false, true, 1⟩) c2Cert_134 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_81 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, true, false, true, false, true, 2⟩) c2Cert_135 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_82 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, true, false, true, false, false, 1⟩) c2Cert_132 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_83 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, true, false, true, false, false, 2⟩) c2Cert_133 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_84 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, false, true, true, true, true, 0⟩) c2Cert_131 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_85 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, false, true, true, true, false, 0⟩) c2Cert_130 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_86 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, false, true, true, false, true, 1⟩) c2Cert_128 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_87 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, false, true, true, false, true, 2⟩) c2Cert_129 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_88 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, false, true, true, false, false, 1⟩) c2Cert_126 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_89 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, false, true, true, false, false, 2⟩) c2Cert_127 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_90 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, false, true, false, true, true, 0⟩) c2Cert_125 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_91 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, false, true, false, true, false, 0⟩) c2Cert_124 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_92 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, false, true, false, false, true, 1⟩) c2Cert_122 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_93 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, false, true, false, false, true, 2⟩) c2Cert_123 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_94 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, false, true, false, false, false, 1⟩) c2Cert_120 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_95 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, false, true, false, false, false, 2⟩) c2Cert_121 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_96 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, false, false, true, true, true, 0⟩) c2Cert_119 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_97 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, false, false, true, true, false, 0⟩) c2Cert_118 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_98 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, false, false, true, false, true, 1⟩) c2Cert_116 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_99 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, false, false, true, false, true, 2⟩) c2Cert_117 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_100 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, false, false, true, false, false, 1⟩) c2Cert_114 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_101 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, false, false, true, false, false, 2⟩) c2Cert_115 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_102 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, false, false, false, true, true, 0⟩) c2Cert_113 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_103 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, false, false, false, true, false, 0⟩) c2Cert_112 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_104 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, false, false, false, false, true, 1⟩) c2Cert_110 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_105 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, false, false, false, false, true, 2⟩) c2Cert_111 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_106 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, false, false, false, false, false, 1⟩) c2Cert_108 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_107 :
    checkCert tblC2 (enC2 ⟨true, 1, false, false, false, false, false, false, false, 2⟩) c2Cert_109 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_108 :
    checkCert tblC2 (enC2 ⟨true, 2, false, true, true, true, true, true, true, 0⟩) c2Cert_269 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_109 :
    checkCert tblC2 (enC2 ⟨true, 2, false, true, true, true, true, true, false, 0⟩) c2Cert_268 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_110 :
    checkCert tblC2 (enC2 ⟨true, 2, false, true, true, true, true, false, true, 1⟩) c2Cert_266 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_111 :
    checkCert tblC2 (enC2 ⟨true, 2, false, true, true, true, true, false, true, 2⟩) c2Cert_267 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_112 :
    checkCert tblC2 (enC2 ⟨true, 2, false, true, true, true, true, false, false, 1⟩) c2Cert_264 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_113 :
    checkCert tblC2 (enC2 ⟨true, 2, false, true, true, true, true, false, false, 2⟩) c2Cert_265 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_114 :
    checkCert tblC2 (enC2 ⟨true, 2, false, true, false, true, true, true, true, 0⟩) c2Cert_263 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_115 :
    checkCert tblC2 (enC2 ⟨true, 2, false, true, false, true, true, true, false, 0⟩) c2Cert_262 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_116 :
    checkCert tblC2 (enC2 ⟨true, 2, false, true, false, true, true, false, true, 1⟩) c2Cert_260 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_117 :
    checkCert tblC2 (enC2 ⟨true, 2, false, true, false, true, true, false, true, 2⟩) c2Cert_261 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_118 :
    checkCert tblC2 (enC2 ⟨true, 2, false, true, false, true, true, false, false, 1⟩) c2Cert_258 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_119 :
    checkCert tblC2 (enC2 ⟨true, 2, false, true, false, true, true, false, false, 2⟩) c2Cert_259 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_120 :
    checkCert tblC2 (enC2 ⟨true, 2, false, true, false, true, false, true, true, 0⟩) c2Cert_257 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_121 :
    checkCert tblC2 (enC2 ⟨true, 2, false, true, false, true, false, true, false, 0⟩) c2Cert_256 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_122 :
    checkCert tblC2 (enC2 ⟨true, 2, false, true, false, true, false, false, true, 1⟩) c2Cert_254 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_123 :
    checkCert tblC2 (enC2 ⟨true, 2, false, true, false, true, false, false, true, 2⟩) c2Cert_255 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_124 :
    checkCert tblC2 (enC2 ⟨true, 2, false, true, false, true, false, false, false, 1⟩) c2Cert_252 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_125 :
    checkCert tblC2 (enC2 ⟨true, 2, false, true, false, true, false, false, false, 2⟩) c2Cert_253 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_126 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, true, true, true, true, true, 0⟩) c2Cert_251 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_127 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, true, true, true, true, false, 0⟩) c2Cert_250 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_128 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, true, true, true, false, true, 1⟩) c2Cert_248 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_129 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, true, true, true, false, true, 2⟩) c2Cert_249 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_130 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, true, true, true, false, false, 1⟩) c2Cert_246 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_131 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, true, true, true, false, false, 2⟩) c2Cert_247 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_132 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, true, false, true, true, true, 0⟩) c2Cert_245 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_133 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, true, false, true, true, false, 0⟩) c2Cert_244 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_134 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, true, false, true, false, true, 1⟩) c2Cert_242 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_135 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, true, false, true, false, true, 2⟩) c2Cert_243 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_136 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, true, false, true, false, false, 1⟩) c2Cert_240 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_137 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, true, false, true, false, false, 2⟩) c2Cert_241 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_138 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, false, true, true, true, true, 0⟩) c2Cert_239 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_139 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, false, true, true, true, false, 0⟩) c2Cert_238 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_140 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, false, true, true, false, true, 1⟩) c2Cert_236 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_141 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, false, true, true, false, true, 2⟩) c2Cert_237 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_142 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, false, true, true, false, false, 1⟩) c2Cert_234 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_143 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, false, true, true, false, false, 2⟩) c2Cert_235 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_144 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, false, true, false, true, true, 0⟩) c2Cert_233 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_145 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, false, true, false, true, false, 0⟩) c2Cert_232 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_146 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, false, true, false, false, true, 1⟩) c2Cert_230 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_147 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, false, true, false, false, true, 2⟩) c2Cert_231 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_148 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, false, true, false, false, false, 1⟩) c2Cert_228 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_149 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, false, true, false, false, false, 2⟩) c2Cert_229 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_150 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, false, false, true, true, true, 0⟩) c2Cert_227 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_151 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, false, false, true, true, false, 0⟩) c2Cert_226 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_152 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, false, false, true, false, true, 1⟩) c2Cert_224 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_153 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, false, false, true, false, true, 2⟩) c2Cert_225 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_154 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, false, false, true, false, false, 1⟩) c2Cert_222 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_155 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, false, false, true, false, false, 2⟩) c2Cert_223 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_156 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, false, false, false, true, true, 0⟩) c2Cert_221 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_157 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, false, false, false, true, false, 0⟩) c2Cert_220 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_158 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, false, false, false, false, true, 1⟩) c2Cert_218 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_159 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, false, false, false, false, true, 2⟩) c2Cert_219 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_160 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, false, false, false, false, false, 1⟩) c2Cert_216 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_161 :
    checkCert tblC2 (enC2 ⟨true, 2, false, false, false, false, false, false, false, 2⟩) c2Cert_217 = true := rfl

end PNP.BEGY19RepairedNextFarkasCase2Certs
