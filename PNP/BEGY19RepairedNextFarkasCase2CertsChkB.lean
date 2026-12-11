/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BEGY19RepairedNextFarkasCase2CertsA
import PNP.BEGY19RepairedNextFarkasCase2CertsB
import PNP.BEGY19RepairedNextFarkasCase2CertsC

/-!
# Case-2b Certificate Checks Part B (162..323) (BEGY '19 §4)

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
theorem c2Chk_162 :
    checkCert tblC2 (enC2 ⟨true, 0, true, true, true, true, true, true, true, 0⟩) c2Cert_107 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_163 :
    checkCert tblC2 (enC2 ⟨true, 0, true, true, true, true, true, true, false, 0⟩) c2Cert_106 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_164 :
    checkCert tblC2 (enC2 ⟨true, 0, true, true, true, true, true, false, true, 1⟩) c2Cert_104 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_165 :
    checkCert tblC2 (enC2 ⟨true, 0, true, true, true, true, true, false, true, 2⟩) c2Cert_105 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_166 :
    checkCert tblC2 (enC2 ⟨true, 0, true, true, true, true, true, false, false, 1⟩) c2Cert_102 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_167 :
    checkCert tblC2 (enC2 ⟨true, 0, true, true, true, true, true, false, false, 2⟩) c2Cert_103 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_168 :
    checkCert tblC2 (enC2 ⟨true, 0, true, true, false, true, true, true, true, 0⟩) c2Cert_101 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_169 :
    checkCert tblC2 (enC2 ⟨true, 0, true, true, false, true, true, true, false, 0⟩) c2Cert_100 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_170 :
    checkCert tblC2 (enC2 ⟨true, 0, true, true, false, true, true, false, true, 1⟩) c2Cert_98 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_171 :
    checkCert tblC2 (enC2 ⟨true, 0, true, true, false, true, true, false, true, 2⟩) c2Cert_99 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_172 :
    checkCert tblC2 (enC2 ⟨true, 0, true, true, false, true, true, false, false, 1⟩) c2Cert_96 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_173 :
    checkCert tblC2 (enC2 ⟨true, 0, true, true, false, true, true, false, false, 2⟩) c2Cert_97 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_174 :
    checkCert tblC2 (enC2 ⟨true, 0, true, true, false, true, false, true, true, 0⟩) c2Cert_95 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_175 :
    checkCert tblC2 (enC2 ⟨true, 0, true, true, false, true, false, true, false, 0⟩) c2Cert_94 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_176 :
    checkCert tblC2 (enC2 ⟨true, 0, true, true, false, true, false, false, true, 1⟩) c2Cert_92 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_177 :
    checkCert tblC2 (enC2 ⟨true, 0, true, true, false, true, false, false, true, 2⟩) c2Cert_93 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_178 :
    checkCert tblC2 (enC2 ⟨true, 0, true, true, false, true, false, false, false, 1⟩) c2Cert_90 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_179 :
    checkCert tblC2 (enC2 ⟨true, 0, true, true, false, true, false, false, false, 2⟩) c2Cert_91 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_180 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, true, true, true, true, true, 0⟩) c2Cert_89 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_181 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, true, true, true, true, false, 0⟩) c2Cert_88 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_182 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, true, true, true, false, true, 1⟩) c2Cert_86 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_183 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, true, true, true, false, true, 2⟩) c2Cert_87 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_184 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, true, true, true, false, false, 1⟩) c2Cert_84 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_185 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, true, true, true, false, false, 2⟩) c2Cert_85 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_186 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, true, false, true, true, true, 0⟩) c2Cert_83 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_187 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, true, false, true, true, false, 0⟩) c2Cert_82 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_188 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, true, false, true, false, true, 1⟩) c2Cert_80 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_189 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, true, false, true, false, true, 2⟩) c2Cert_81 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_190 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, true, false, true, false, false, 1⟩) c2Cert_78 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_191 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, true, false, true, false, false, 2⟩) c2Cert_79 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_192 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, false, true, true, true, true, 0⟩) c2Cert_77 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_193 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, false, true, true, true, false, 0⟩) c2Cert_76 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_194 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, false, true, true, false, true, 1⟩) c2Cert_74 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_195 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, false, true, true, false, true, 2⟩) c2Cert_75 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_196 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, false, true, true, false, false, 1⟩) c2Cert_72 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_197 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, false, true, true, false, false, 2⟩) c2Cert_73 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_198 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, false, true, false, true, true, 0⟩) c2Cert_71 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_199 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, false, true, false, true, false, 0⟩) c2Cert_70 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_200 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, false, true, false, false, true, 1⟩) c2Cert_68 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_201 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, false, true, false, false, true, 2⟩) c2Cert_69 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_202 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, false, true, false, false, false, 1⟩) c2Cert_66 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_203 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, false, true, false, false, false, 2⟩) c2Cert_67 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_204 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, false, false, true, true, true, 0⟩) c2Cert_65 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_205 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, false, false, true, true, false, 0⟩) c2Cert_64 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_206 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, false, false, true, false, true, 1⟩) c2Cert_62 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_207 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, false, false, true, false, true, 2⟩) c2Cert_63 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_208 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, false, false, true, false, false, 1⟩) c2Cert_60 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_209 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, false, false, true, false, false, 2⟩) c2Cert_61 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_210 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, false, false, false, true, true, 0⟩) c2Cert_59 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_211 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, false, false, false, true, false, 0⟩) c2Cert_58 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_212 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, false, false, false, false, true, 1⟩) c2Cert_56 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_213 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, false, false, false, false, true, 2⟩) c2Cert_57 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_214 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, false, false, false, false, false, 1⟩) c2Cert_54 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_215 :
    checkCert tblC2 (enC2 ⟨true, 0, true, false, false, false, false, false, false, 2⟩) c2Cert_55 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_216 :
    checkCert tblC2 (enC2 ⟨true, 1, true, true, true, true, true, true, true, 0⟩) c2Cert_215 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_217 :
    checkCert tblC2 (enC2 ⟨true, 1, true, true, true, true, true, true, false, 0⟩) c2Cert_214 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_218 :
    checkCert tblC2 (enC2 ⟨true, 1, true, true, true, true, true, false, true, 1⟩) c2Cert_212 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_219 :
    checkCert tblC2 (enC2 ⟨true, 1, true, true, true, true, true, false, true, 2⟩) c2Cert_213 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_220 :
    checkCert tblC2 (enC2 ⟨true, 1, true, true, true, true, true, false, false, 1⟩) c2Cert_210 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_221 :
    checkCert tblC2 (enC2 ⟨true, 1, true, true, true, true, true, false, false, 2⟩) c2Cert_211 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_222 :
    checkCert tblC2 (enC2 ⟨true, 1, true, true, false, true, true, true, true, 0⟩) c2Cert_209 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_223 :
    checkCert tblC2 (enC2 ⟨true, 1, true, true, false, true, true, true, false, 0⟩) c2Cert_208 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_224 :
    checkCert tblC2 (enC2 ⟨true, 1, true, true, false, true, true, false, true, 1⟩) c2Cert_206 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_225 :
    checkCert tblC2 (enC2 ⟨true, 1, true, true, false, true, true, false, true, 2⟩) c2Cert_207 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_226 :
    checkCert tblC2 (enC2 ⟨true, 1, true, true, false, true, true, false, false, 1⟩) c2Cert_204 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_227 :
    checkCert tblC2 (enC2 ⟨true, 1, true, true, false, true, true, false, false, 2⟩) c2Cert_205 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_228 :
    checkCert tblC2 (enC2 ⟨true, 1, true, true, false, true, false, true, true, 0⟩) c2Cert_203 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_229 :
    checkCert tblC2 (enC2 ⟨true, 1, true, true, false, true, false, true, false, 0⟩) c2Cert_202 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_230 :
    checkCert tblC2 (enC2 ⟨true, 1, true, true, false, true, false, false, true, 1⟩) c2Cert_200 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_231 :
    checkCert tblC2 (enC2 ⟨true, 1, true, true, false, true, false, false, true, 2⟩) c2Cert_201 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_232 :
    checkCert tblC2 (enC2 ⟨true, 1, true, true, false, true, false, false, false, 1⟩) c2Cert_198 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_233 :
    checkCert tblC2 (enC2 ⟨true, 1, true, true, false, true, false, false, false, 2⟩) c2Cert_199 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_234 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, true, true, true, true, true, 0⟩) c2Cert_197 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_235 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, true, true, true, true, false, 0⟩) c2Cert_196 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_236 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, true, true, true, false, true, 1⟩) c2Cert_194 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_237 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, true, true, true, false, true, 2⟩) c2Cert_195 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_238 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, true, true, true, false, false, 1⟩) c2Cert_192 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_239 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, true, true, true, false, false, 2⟩) c2Cert_193 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_240 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, true, false, true, true, true, 0⟩) c2Cert_191 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_241 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, true, false, true, true, false, 0⟩) c2Cert_190 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_242 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, true, false, true, false, true, 1⟩) c2Cert_188 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_243 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, true, false, true, false, true, 2⟩) c2Cert_189 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_244 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, true, false, true, false, false, 1⟩) c2Cert_186 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_245 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, true, false, true, false, false, 2⟩) c2Cert_187 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_246 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, false, true, true, true, true, 0⟩) c2Cert_185 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_247 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, false, true, true, true, false, 0⟩) c2Cert_184 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_248 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, false, true, true, false, true, 1⟩) c2Cert_182 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_249 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, false, true, true, false, true, 2⟩) c2Cert_183 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_250 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, false, true, true, false, false, 1⟩) c2Cert_180 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_251 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, false, true, true, false, false, 2⟩) c2Cert_181 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_252 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, false, true, false, true, true, 0⟩) c2Cert_179 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_253 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, false, true, false, true, false, 0⟩) c2Cert_178 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_254 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, false, true, false, false, true, 1⟩) c2Cert_176 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_255 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, false, true, false, false, true, 2⟩) c2Cert_177 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_256 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, false, true, false, false, false, 1⟩) c2Cert_174 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_257 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, false, true, false, false, false, 2⟩) c2Cert_175 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_258 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, false, false, true, true, true, 0⟩) c2Cert_173 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_259 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, false, false, true, true, false, 0⟩) c2Cert_172 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_260 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, false, false, true, false, true, 1⟩) c2Cert_170 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_261 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, false, false, true, false, true, 2⟩) c2Cert_171 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_262 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, false, false, true, false, false, 1⟩) c2Cert_168 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_263 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, false, false, true, false, false, 2⟩) c2Cert_169 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_264 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, false, false, false, true, true, 0⟩) c2Cert_167 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_265 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, false, false, false, true, false, 0⟩) c2Cert_166 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_266 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, false, false, false, false, true, 1⟩) c2Cert_164 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_267 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, false, false, false, false, true, 2⟩) c2Cert_165 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_268 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, false, false, false, false, false, 1⟩) c2Cert_162 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_269 :
    checkCert tblC2 (enC2 ⟨true, 1, true, false, false, false, false, false, false, 2⟩) c2Cert_163 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_270 :
    checkCert tblC2 (enC2 ⟨true, 2, true, true, true, true, true, true, true, 0⟩) c2Cert_323 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_271 :
    checkCert tblC2 (enC2 ⟨true, 2, true, true, true, true, true, true, false, 0⟩) c2Cert_322 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_272 :
    checkCert tblC2 (enC2 ⟨true, 2, true, true, true, true, true, false, true, 1⟩) c2Cert_320 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_273 :
    checkCert tblC2 (enC2 ⟨true, 2, true, true, true, true, true, false, true, 2⟩) c2Cert_321 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_274 :
    checkCert tblC2 (enC2 ⟨true, 2, true, true, true, true, true, false, false, 1⟩) c2Cert_318 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_275 :
    checkCert tblC2 (enC2 ⟨true, 2, true, true, true, true, true, false, false, 2⟩) c2Cert_319 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_276 :
    checkCert tblC2 (enC2 ⟨true, 2, true, true, false, true, true, true, true, 0⟩) c2Cert_317 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_277 :
    checkCert tblC2 (enC2 ⟨true, 2, true, true, false, true, true, true, false, 0⟩) c2Cert_316 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_278 :
    checkCert tblC2 (enC2 ⟨true, 2, true, true, false, true, true, false, true, 1⟩) c2Cert_314 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_279 :
    checkCert tblC2 (enC2 ⟨true, 2, true, true, false, true, true, false, true, 2⟩) c2Cert_315 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_280 :
    checkCert tblC2 (enC2 ⟨true, 2, true, true, false, true, true, false, false, 1⟩) c2Cert_312 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_281 :
    checkCert tblC2 (enC2 ⟨true, 2, true, true, false, true, true, false, false, 2⟩) c2Cert_313 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_282 :
    checkCert tblC2 (enC2 ⟨true, 2, true, true, false, true, false, true, true, 0⟩) c2Cert_311 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_283 :
    checkCert tblC2 (enC2 ⟨true, 2, true, true, false, true, false, true, false, 0⟩) c2Cert_310 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_284 :
    checkCert tblC2 (enC2 ⟨true, 2, true, true, false, true, false, false, true, 1⟩) c2Cert_308 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_285 :
    checkCert tblC2 (enC2 ⟨true, 2, true, true, false, true, false, false, true, 2⟩) c2Cert_309 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_286 :
    checkCert tblC2 (enC2 ⟨true, 2, true, true, false, true, false, false, false, 1⟩) c2Cert_306 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_287 :
    checkCert tblC2 (enC2 ⟨true, 2, true, true, false, true, false, false, false, 2⟩) c2Cert_307 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_288 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, true, true, true, true, true, 0⟩) c2Cert_305 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_289 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, true, true, true, true, false, 0⟩) c2Cert_304 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_290 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, true, true, true, false, true, 1⟩) c2Cert_302 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_291 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, true, true, true, false, true, 2⟩) c2Cert_303 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_292 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, true, true, true, false, false, 1⟩) c2Cert_300 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_293 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, true, true, true, false, false, 2⟩) c2Cert_301 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_294 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, true, false, true, true, true, 0⟩) c2Cert_299 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_295 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, true, false, true, true, false, 0⟩) c2Cert_298 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_296 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, true, false, true, false, true, 1⟩) c2Cert_296 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_297 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, true, false, true, false, true, 2⟩) c2Cert_297 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_298 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, true, false, true, false, false, 1⟩) c2Cert_294 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_299 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, true, false, true, false, false, 2⟩) c2Cert_295 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_300 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, false, true, true, true, true, 0⟩) c2Cert_293 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_301 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, false, true, true, true, false, 0⟩) c2Cert_292 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_302 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, false, true, true, false, true, 1⟩) c2Cert_290 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_303 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, false, true, true, false, true, 2⟩) c2Cert_291 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_304 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, false, true, true, false, false, 1⟩) c2Cert_288 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_305 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, false, true, true, false, false, 2⟩) c2Cert_289 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_306 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, false, true, false, true, true, 0⟩) c2Cert_287 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_307 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, false, true, false, true, false, 0⟩) c2Cert_286 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_308 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, false, true, false, false, true, 1⟩) c2Cert_284 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_309 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, false, true, false, false, true, 2⟩) c2Cert_285 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_310 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, false, true, false, false, false, 1⟩) c2Cert_282 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_311 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, false, true, false, false, false, 2⟩) c2Cert_283 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_312 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, false, false, true, true, true, 0⟩) c2Cert_281 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_313 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, false, false, true, true, false, 0⟩) c2Cert_280 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_314 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, false, false, true, false, true, 1⟩) c2Cert_278 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_315 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, false, false, true, false, true, 2⟩) c2Cert_279 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_316 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, false, false, true, false, false, 1⟩) c2Cert_276 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_317 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, false, false, true, false, false, 2⟩) c2Cert_277 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_318 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, false, false, false, true, true, 0⟩) c2Cert_275 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_319 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, false, false, false, true, false, 0⟩) c2Cert_274 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_320 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, false, false, false, false, true, 1⟩) c2Cert_272 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_321 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, false, false, false, false, true, 2⟩) c2Cert_273 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_322 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, false, false, false, false, false, 1⟩) c2Cert_270 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_323 :
    checkCert tblC2 (enC2 ⟨true, 2, true, false, false, false, false, false, false, 2⟩) c2Cert_271 = true := rfl

end PNP.BEGY19RepairedNextFarkasCase2Certs
