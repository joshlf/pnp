# Artifact Map for `lifting-algebraic-barriers-catalytic-frege-and-clocked-soundness-lean4`

*Authored by an AI agent acting on Josh Liebow-Feeser's behalf.*

- **Public Repository & Pinned Commit Range:** [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp), covering all **285 newly audited live Lean 4.34.0 modules** added between baseline commit `0ad9201607a3c134452da62a0e7e9dbf9ea90448` (`4,619` audited modules, `1,542,136` environment-audited declarations) and target commit `c05b0231ed621943136586f1493efe8263a1854a` (`4,904` audited modules, `1,636,953` environment-audited declarations, `8,268,499` physical lines / `8,268,451` POSIX `wc -l` lines across all `4,905` tracked `PNP/*.lean` files, `8,263,544` POSIX lines across the `4,904` audited modules, `0` `sorry`, strictly within `{propext, Classical.choice, Quot.sound}`, and `8/8` passing negative audit regression tests recorded in `docs/verification.json`).
- **285-Module Expansion Metrics:** `66` clusters and soundness-repair stages across `6` tracks: `612,568` POSIX `wc -l` lines (`612,574` physical lines; `6/285` files omit a trailing newline), `542,074` logical lines outside comments (`LLoC`), `22,267` user-written declarations, `94,875` native Lean 4.34.0 `CoreM`-audited owned declarations (`57,779` exported, `93,645` computable [`98.70%`], `1,230` `noncomputable` [`936` exported + `294` private], `99/285` modules `100%` computable, `69,626` kernel theorems/lemmas, `23,465` definitions/structures/inductives), `130/285` (`45.61%`) zero direct `import Mathlib.*` modules (`1,254` direct Mathlib import lines total), `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `maxHeartbeats` or `maxRecDepth` overrides, `0` custom `axiom`s, `0` `implemented_by`, and `1,827,031,928` bytes (`1,742.39` MiB) of precompiled `.olean` artifacts.
- **Audit & Verification Methodology:** Module ownership (`env.getModuleIdxFor?`), export status, computability (`!Lean.isNoncomputable`), and constant kinds were measured natively inside Lean 4.34.0 `CoreM` against the precompiled `.olean` build at `c05b0231`; repository-wide axiom closure (`{propext, Classical.choice, Quot.sound}`) and `-DwarningAsError=true` compilation are enforced by `scripts/check.sh` (`PNP/AxiomAudit.lean`, `docs/verification.json`). Every module filename (`PNP/<Module>.lean`), declaration identifier, and 1-based line anchor (`L<n>`) listed in `main.tex` and below was verified verbatim against the tracked Git tree at `c05b0231ed621943136586f1493efe8263a1854a`.
- **Zero-Precedence Policy:** Consistent with companion papers in this repository, this artifact map and monograph make **no Lean 4 or cross-prover precedence claims** on any formalized theorem, lemma, or proof technique.

---

## 1. Six-Track and 66-Cluster Native Lean `CoreM` Summary

| Track / Cluster | Modules | `wc -l` | `LLoC` | `Usr` | `Owned` | `Exp.` | `Comp.` (%) | `nc` (`e/p`) | `thm` | `def` | `ZM` | `100%C` | `.olean` (MiB) |
|---|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|
| `Rossman19` | 6 | 16,213 | 14,654 | 513 | 2,399 | 1,639 | 2,377 (99.08%) | 22 (20/2) | 1,508 | 864 | 1/6 | 1/6 | 40.27 |
| `BM25` | 4 | 7,454 | 6,371 | 250 | 864 | 698 | 847 (98.03%) | 17 (17/0) | 690 | 167 | 1/4 | 2/4 | 16.67 |
| `AGGM25` | 5 | 13,436 | 12,405 | 295 | 1,159 | 1,000 | 1,114 (96.12%) | 45 (42/3) | 827 | 326 | 1/5 | 1/5 | 31.52 |
| `Kumar23` | 8 | 12,441 | 10,497 | 666 | 2,256 | 1,610 | 2,252 (99.82%) | 4 (4/0) | 1,477 | 709 | 1/8 | 7/8 | 28.96 |
| `DKP23` | 4 | 9,496 | 8,483 | 314 | 1,388 | 948 | 1,384 (99.71%) | 4 (4/0) | 1,142 | 231 | 3/4 | 2/4 | 22.55 |
| `LRT22` | 4 | 5,091 | 4,416 | 197 | 641 | 478 | 623 (97.19%) | 18 (13/5) | 530 | 102 | 1/4 | 1/4 | 13.82 |
| `GPPST24` | 4 | 7,090 | 6,181 | 308 | 1,017 | 775 | 970 (95.38%) | 47 (42/5) | 762 | 240 | 1/4 | 0/4 | 18.94 |
| `CGJWX16` | 3 | 6,492 | 5,874 | 220 | 936 | 611 | 921 (98.40%) | 15 (7/8) | 758 | 166 | 2/3 | 1/3 | 17.65 |
| `GKR12` | 3 | 5,074 | 4,339 | 194 | 520 | 438 | 508 (97.69%) | 12 (12/0) | 451 | 69 | 0/3 | 0/3 | 10.96 |
| `DINUR23` | 2 | 6,990 | 6,221 | 318 | 1,034 | 476 | 988 (95.55%) | 46 (39/7) | 755 | 267 | 2/2 | 0/2 | 19.94 |
| `RAZGON17` | 4 | 7,864 | 6,961 | 333 | 1,387 | 1,023 | 1,370 (98.77%) | 17 (11/6) | 990 | 362 | 1/4 | 2/4 | 21.50 |
| `GR20` | 3 | 5,096 | 4,216 | 206 | 901 | 770 | 899 (99.78%) | 2 (2/0) | 659 | 228 | 1/3 | 2/3 | 10.66 |
| `HR15` | 5 | 8,383 | 7,202 | 247 | 1,250 | 936 | 1,235 (98.80%) | 15 (14/1) | 937 | 281 | 1/5 | 1/5 | 22.03 |
| **Track 1 --- Non-Monotone Boolean Circuits, Switching, Medium Fan-In, and Comparator Lower Bounds** | **55** | **111,120** | **97,820** | **4,061** | **15,752** | **11,402** | **15,488 (98.32%)** | **264 (227/37)** | **11,486** | **4,012** | **16/55** | **20/55** | **275.48** |
| `KST16` | 4 | 8,031 | 7,007 | 245 | 989 | 565 | 967 (97.78%) | 22 (18/4) | 830 | 150 | 2/4 | 1/4 | 25.30 |
| `CH23` | 4 | 9,752 | 8,718 | 276 | 1,403 | 1,038 | 1,373 (97.86%) | 30 (30/0) | 1,203 | 188 | 1/4 | 1/4 | 26.45 |
| `KS22` | 4 | 8,177 | 7,311 | 272 | 1,401 | 693 | 1,379 (98.43%) | 22 (18/4) | 1,064 | 313 | 1/4 | 1/4 | 20.13 |
| `BDS22` | 5 | 10,736 | 9,534 | 362 | 1,815 | 1,256 | 1,807 (99.56%) | 8 (8/0) | 1,418 | 375 | 4/5 | 1/5 | 31.12 |
| `KOS19` | 5 | 9,949 | 8,933 | 425 | 1,729 | 906 | 1,697 (98.15%) | 32 (29/3) | 1,145 | 543 | 2/5 | 1/5 | 26.64 |
| `FMT21` | 4 | 11,119 | 10,065 | 394 | 1,747 | 1,063 | 1,736 (99.37%) | 11 (8/3) | 1,226 | 500 | 1/4 | 2/4 | 26.91 |
| `CKV24` | 2 | 5,082 | 4,648 | 165 | 728 | 365 | 715 (98.21%) | 13 (11/2) | 599 | 117 | 0/2 | 0/2 | 13.29 |
| `KS15` | 4 | 6,355 | 5,558 | 206 | 602 | 411 | 575 (95.51%) | 27 (27/0) | 506 | 93 | 1/4 | 2/4 | 16.12 |
| `LST22` | 6 | 16,329 | 14,917 | 448 | 1,959 | 1,234 | 1,919 (97.96%) | 40 (19/21) | 1,547 | 386 | 2/6 | 1/6 | 39.55 |
| `ACDM18` | 5 | 11,827 | 10,478 | 569 | 1,516 | 981 | 1,489 (98.22%) | 27 (26/1) | 1,092 | 409 | 2/5 | 0/5 | 31.08 |
| `CJZ18` | 4 | 6,131 | 5,059 | 250 | 703 | 611 | 692 (98.44%) | 11 (11/0) | 553 | 147 | 1/4 | 2/4 | 12.04 |
| **Track 2 --- Algebraic Circuits, Uniform Depth-3 PIT, Tensor Rank, and Algebraic Proof Barriers** | **47** | **103,488** | **92,228** | **3,612** | **14,592** | **9,123** | **14,349 (98.33%)** | **243 (205/38)** | **11,183** | **3,221** | **17/47** | **12/47** | **268.63** |
| `CHHS23` | 4 | 5,299 | 4,567 | 177 | 664 | 554 | 652 (98.19%) | 12 (10/2) | 470 | 179 | 1/4 | 1/4 | 12.00 |
| `MYZ25` | 4 | 7,004 | 6,203 | 221 | 999 | 595 | 991 (99.20%) | 8 (5/3) | 694 | 276 | 1/4 | 2/4 | 16.37 |
| `BB19` | 4 | 7,026 | 6,199 | 320 | 1,150 | 389 | 1,126 (97.91%) | 24 (18/6) | 690 | 452 | 2/4 | 2/4 | 19.47 |
| `BGKW20` | 4 | 9,392 | 8,514 | 295 | 1,102 | 605 | 1,086 (98.55%) | 16 (8/8) | 804 | 295 | 2/4 | 1/4 | 24.00 |
| `GHR25` | 4 | 7,652 | 6,803 | 275 | 1,018 | 457 | 1,007 (98.92%) | 11 (4/7) | 694 | 310 | 1/4 | 1/4 | 18.58 |
| `RS17` | 4 | 8,769 | 7,940 | 251 | 1,173 | 670 | 1,163 (99.15%) | 10 (7/3) | 884 | 259 | 1/4 | 2/4 | 24.25 |
| `YZ24` | 2 | 4,159 | 3,654 | 139 | 550 | 544 | 544 (98.91%) | 6 (6/0) | 416 | 125 | 1/2 | 0/2 | 8.79 |
| `KP20` | 4 | 7,157 | 6,135 | 327 | 1,942 | 1,125 | 1,937 (99.74%) | 5 (0/5) | 1,325 | 571 | 4/4 | 2/4 | 34.05 |
| `HHLO24` | 2 | 4,810 | 4,404 | 143 | 497 | 261 | 485 (97.59%) | 12 (5/7) | 421 | 73 | 0/2 | 0/2 | 10.15 |
| `RSSY25` | 4 | 7,144 | 6,383 | 196 | 816 | 416 | 788 (96.57%) | 28 (13/15) | 501 | 271 | 1/4 | 1/4 | 19.40 |
| `HHL20` | 4 | 4,748 | 4,032 | 131 | 560 | 467 | 551 (98.39%) | 9 (9/0) | 513 | 41 | 1/4 | 2/4 | 13.00 |
| `AFS24` | 4 | 9,818 | 8,532 | 371 | 1,289 | 924 | 1,269 (98.45%) | 20 (18/2) | 886 | 389 | 1/4 | 2/4 | 22.80 |
| **Track 3 --- Communication Complexity, Query Composition, Sign-Rank, and Lifting Dichotomies** | **44** | **82,978** | **73,366** | **2,846** | **11,760** | **7,007** | **11,599 (98.63%)** | **161 (103/58)** | **8,298** | **3,241** | **16/44** | **16/44** | **222.87** |
| `LPV22` | 4 | 10,864 | 9,661 | 327 | 1,284 | 896 | 1,268 (98.75%) | 16 (16/0) | 1,120 | 158 | 1/4 | 0/4 | 27.56 |
| `HPV24` | 5 | 11,226 | 9,730 | 420 | 1,664 | 1,427 | 1,646 (98.92%) | 18 (17/1) | 1,203 | 455 | 1/5 | 2/5 | 28.75 |
| `GPT22` | 5 | 11,526 | 10,520 | 411 | 2,039 | 629 | 2,016 (98.87%) | 23 (11/12) | 1,625 | 388 | 3/5 | 0/5 | 44.66 |
| `HozaLv25SumINW` | 4 | 8,485 | 7,557 | 281 | 1,051 | 732 | 1,019 (96.96%) | 32 (19/13) | 822 | 223 | 1/4 | 1/4 | 21.10 |
| `HL25ProbUniform` | 3 | 8,084 | 7,353 | 248 | 1,010 | 570 | 997 (98.71%) | 13 (10/3) | 780 | 227 | 2/3 | 0/3 | 25.12 |
| `SS01` | 3 | 9,265 | 8,392 | 385 | 1,430 | 696 | 1,404 (98.18%) | 26 (7/19) | 986 | 417 | 1/3 | 0/3 | 23.80 |
| `PSW25` | 4 | 8,201 | 7,356 | 248 | 1,251 | 921 | 1,242 (99.28%) | 9 (4/5) | 971 | 251 | 1/4 | 2/4 | 28.27 |
| `TZ24` | 4 | 6,033 | 4,980 | 292 | 546 | 532 | 514 (94.14%) | 32 (32/0) | 398 | 145 | 1/4 | 1/4 | 12.57 |
| **Track 4 --- Small-Space Computation, Catalytic Communication, and Spectral Expander Derandomization** | **32** | **73,684** | **65,549** | **2,612** | **10,275** | **6,403** | **10,106 (98.36%)** | **169 (116/53)** | **7,905** | **2,264** | **11/32** | **6/32** | **211.83** |
| `Alekseev21` | 4 | 7,311 | 6,189 | 296 | 1,227 | 917 | 1,180 (96.17%) | 47 (39/8) | 889 | 301 | 3/4 | 1/4 | 24.59 |
| `BKT14` | 5 | 15,145 | 13,401 | 470 | 2,559 | 1,897 | 2,559 (100.00%) | 0 (0/0) | 1,739 | 711 | 2/5 | 5/5 | 40.21 |
| `Sokolov24` | 4 | 6,782 | 5,693 | 201 | 764 | 645 | 749 (98.04%) | 15 (14/1) | 556 | 178 | 1/4 | 1/4 | 15.09 |
| `PZ24` | 4 | 7,771 | 6,885 | 292 | 1,219 | 690 | 1,214 (99.59%) | 5 (5/0) | 938 | 266 | 1/4 | 2/4 | 17.13 |
| `Mouli24` | 4 | 12,141 | 11,129 | 351 | 1,153 | 634 | 1,114 (96.62%) | 39 (26/13) | 926 | 219 | 4/4 | 0/4 | 32.25 |
| `Khaniki22` | 4 | 10,558 | 9,404 | 372 | 1,329 | 777 | 1,276 (96.01%) | 53 (42/11) | 990 | 313 | 4/4 | 1/4 | 27.77 |
| `Sokolov22` | 4 | 7,446 | 6,519 | 217 | 636 | 557 | 602 (94.65%) | 34 (34/0) | 500 | 116 | 1/4 | 1/4 | 16.37 |
| `TR15` | 4 | 8,927 | 7,959 | 281 | 1,028 | 857 | 1,026 (99.81%) | 2 (1/1) | 779 | 231 | 3/4 | 3/4 | 19.95 |
| `IN14` | 2 | 4,185 | 3,563 | 186 | 732 | 599 | 715 (97.68%) | 17 (17/0) | 495 | 224 | 1/2 | 0/2 | 8.73 |
| `GI17` | 2 | 6,543 | 6,018 | 215 | 778 | 309 | 760 (97.69%) | 18 (7/11) | 580 | 189 | 1/2 | 0/2 | 15.44 |
| `PM23` | 4 | 8,318 | 7,335 | 375 | 1,686 | 962 | 1,683 (99.82%) | 3 (0/3) | 1,069 | 553 | 4/4 | 2/4 | 21.92 |
| `GT24` | 5 | 13,154 | 11,687 | 472 | 2,606 | 1,491 | 2,595 (99.58%) | 11 (9/2) | 1,942 | 633 | 2/5 | 2/5 | 48.70 |
| **Track 5 --- Proof Complexity, Bounded Arithmetic, and Bounded-Depth Frege** | **46** | **108,281** | **95,782** | **3,728** | **15,717** | **10,335** | **15,473 (98.45%)** | **244 (194/50)** | **11,403** | **3,934** | **27/46** | **18/46** | **288.15** |
| `Stage2-AK06-Ko83` | 18 | 47,889 | 43,216 | 1,714 | 9,886 | 5,112 | 9,828 (99.41%) | 58 (45/13) | 7,828 | 1,911 | 17/18 | 2/18 | 234.57 |
| `Stage2b-DerandSpace` | 5 | 10,659 | 9,152 | 350 | 1,947 | 1,360 | 1,947 (100.00%) | 0 (0/0) | 1,194 | 647 | 1/5 | 5/5 | 29.03 |
| `Stage2d-ProofV10` | 4 | 6,907 | 5,541 | 290 | 1,022 | 859 | 1,014 (99.22%) | 8 (7/1) | 665 | 324 | 4/4 | 3/4 | 11.13 |
| `Stage2e-Catalytic` | 6 | 14,502 | 12,845 | 615 | 3,184 | 1,403 | 3,170 (99.56%) | 14 (1/13) | 2,128 | 973 | 2/6 | 2/6 | 36.22 |
| `Stage2fA-Cook74Heller86` | 10 | 23,472 | 21,450 | 960 | 4,762 | 1,612 | 4,741 (99.56%) | 21 (13/8) | 3,591 | 1,116 | 9/10 | 6/10 | 95.20 |
| `Stage2fB-OS17IW01` | 5 | 9,260 | 7,998 | 421 | 1,845 | 993 | 1,831 (99.24%) | 14 (8/6) | 1,117 | 650 | 1/5 | 1/5 | 23.12 |
| `Stage2g-Lee02PolyMethod` | 4 | 7,324 | 6,243 | 343 | 1,365 | 723 | 1,359 (99.56%) | 6 (4/2) | 983 | 353 | 1/4 | 2/4 | 16.81 |
| `Stage2h-KST92ParallelKt` | 5 | 9,076 | 7,771 | 504 | 1,847 | 939 | 1,834 (99.30%) | 13 (7/6) | 1,182 | 600 | 5/5 | 3/5 | 19.88 |
| `Stage2i-ResXorSETH` | 2 | 2,204 | 1,758 | 99 | 285 | 166 | 285 (100.00%) | 0 (0/0) | 204 | 75 | 2/2 | 2/2 | 3.05 |
| `Stage2j-SymVNP` | 2 | 1,724 | 1,355 | 112 | 636 | 342 | 621 (97.64%) | 15 (6/9) | 459 | 144 | 1/2 | 1/2 | 6.41 |
| **Track 6 --- Clocked Complexity Soundness Repair Program (Stages 2 and 2b--2j)** | **61** | **133,017** | **117,329** | **5,408** | **26,779** | **13,509** | **26,630 (99.44%)** | **149 (91/58)** | **19,351** | **6,793** | **43/61** | **27/61** | **475.44** |
| **Total (66 clusters/stages, 285 modules)** | **285** | **612,568** | **542,074** | **22,267** | **94,875** | **57,779** | **93,645 (98.70%)** | **1,230 (936/294)** | **69,626** | **23,465** | **130/285** | **99/285** | **1,742.39** |

*Note on declaration accounting:* Repository-wide environment-audited declarations grow from `1,542,136` at `0ad92016` to `1,636,953` at `c05b0231` (`+94,817`), whereas summing `env.getModuleIdxFor?` over the `285` modules in a merged environment yields `94,875` owned declarations; the `58`-declaration difference reflects merged-environment attribution of compiler-generated auxiliary lemmas. Note also that Track 6 Stage `2c` landed prior to `0ad92016` and is upgraded by Stage `2f-B` (`stage2fB_upgrades_stage2c_bfnw_dichotomy` in `PNP/ClockedIW01BFNWUniformSubexpRepairCore.lean`).

---

## 2. Complete 285-Module Native Lean `CoreM` Audit Table

All `285` modules are imported by both `PNP.lean` and `PNP/AxiomAudit.lean` at `c05b0231ed621943136586f1493efe8263a1854a`. Comment-stripped source scans across all `285` files confirm `0` occurrences of `sorry`, `admit`, `native_decide`, `maxHeartbeats`, `maxRecDepth`, `axiom`, or `implemented_by`.

| No. | Track | Cluster / Stage | Tracked File (`PNP/*.lean`) | `wc -l` | `LLoC` | `Usr` | `Owned` | `Exp.` | `Comp.` | `nc` (`e/p`) | `thm` | `def` | Mathlib imps | `.olean` bytes |
|---:|---|---|---|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|
| 1 | `T1` | `Rossman19` | `PNP/Rossman19CriticalityCore.lean` | 3,215 | 2,862 | 118 | 344 | 278 | 336 | 8 (7/1) | 265 | 79 | 6 | 7,318,832 |
| 2 | `T1` | `Rossman19` | `PNP/Rossman19CanonicalTreeUnpackCore.lean` | 2,958 | 2,751 | 90 | 440 | 255 | 439 | 1 (1/0) | 247 | 181 | 1 | 8,350,888 |
| 3 | `T1` | `Rossman19` | `PNP/Rossman19CriticalityDTSizeCore.lean` | 3,056 | 2,747 | 110 | 568 | 457 | 562 | 6 (6/0) | 340 | 219 | 1 | 10,009,600 |
| 4 | `T1` | `Rossman19` | `PNP/Rossman19SizeDNFSwitchingAndAvgSensCore.lean` | 3,110 | 2,837 | 89 | 485 | 403 | 482 | 3 (3/0) | 317 | 168 | 4 | 6,865,360 |
| 5 | `T1` | `Rossman19` | `PNP/Rossman19RegularFormulaCriticalityTheorem.lean` | 3,323 | 3,064 | 94 | 546 | 230 | 542 | 4 (3/1) | 323 | 217 | 3 | 9,345,656 |
| 6 | `T1` | `Rossman19` | `PNP/RegularFormulaCriticalityRossman19Atlas.lean` | 551 | 393 | 12 | 16 | 16 | 16 | 0 (0/0) | 16 | 0 | 0 | 337,160 |
| 7 | `T1` | `BM25` | `PNP/BM25ProperLiftingComparisonCore.lean` | 1,827 | 1,560 | 69 | 151 | 142 | 144 | 7 (7/0) | 123 | 28 | 12 | 3,504,952 |
| 8 | `T1` | `BM25` | `PNP/BM25RobustCliqueSunflowerApproximationCore.lean` | 2,538 | 2,229 | 81 | 348 | 292 | 338 | 10 (10/0) | 266 | 75 | 11 | 6,774,632 |
| 9 | `T1` | `BM25` | `PNP/BM25MonotoneCliqueGapUpperBoundCore.lean` | 2,616 | 2,292 | 91 | 348 | 247 | 348 | 0 (0/0) | 286 | 62 | 1 | 6,980,048 |
| 10 | `T1` | `BM25` | `PNP/MonotoneCliqueApproximationDichotomyAtlas.lean` | 473 | 290 | 9 | 17 | 17 | 17 | 0 (0/0) | 15 | 2 | 0 | 215,392 |
| 11 | `T1` | `AGGM25` | `PNP/AGGM25LocalCouplingCore.lean` | 2,666 | 2,396 | 84 | 240 | 228 | 229 | 11 (11/0) | 142 | 92 | 6 | 5,342,680 |
| 12 | `T1` | `AGGM25` | `PNP/AGGM25RandomDNFRefutationCore.lean` | 3,290 | 3,007 | 94 | 335 | 323 | 327 | 8 (8/0) | 240 | 95 | 3 | 8,350,080 |
| 13 | `T1` | `AGGM25` | `PNP/AGGM25LocalCouplingSeparations.lean` | 3,493 | 3,323 | 51 | 283 | 181 | 269 | 14 (11/3) | 241 | 42 | 2 | 9,677,088 |
| 14 | `T1` | `AGGM25` | `PNP/AGGM25MonotoneCircuitSeparations.lean` | 3,474 | 3,281 | 62 | 296 | 263 | 284 | 12 (12/0) | 199 | 97 | 2 | 9,403,408 |
| 15 | `T1` | `AGGM25` | `PNP/GLNDNFRefutationLocalCouplingAtlas.lean` | 513 | 398 | 4 | 5 | 5 | 5 | 0 (0/0) | 5 | 0 | 0 | 278,768 |
| 16 | `T1` | `Kumar23` | `PNP/Kumar23GC0AndLTFBalanceCore.lean` | 2,927 | 2,460 | 170 | 751 | 598 | 751 | 0 (0/0) | 394 | 314 | 8 | 6,286,896 |
| 17 | `T1` | `Kumar23` | `PNP/Kumar23SingleSwitchingBase.lean` | 2,782 | 2,528 | 94 | 460 | 312 | 460 | 0 (0/0) | 280 | 161 | 10 | 6,876,368 |
| 18 | `T1` | `Kumar23` | `PNP/Kumar23MultiSwitchingAndDepthCollapseCore.lean` | 2,065 | 1,921 | 58 | 271 | 109 | 271 | 0 (0/0) | 180 | 83 | 10 | 6,317,584 |
| 19 | `T1` | `Kumar23` | `PNP/Kumar23ParityCorrelationAndTightnessTheorem.lean` | 782 | 630 | 44 | 108 | 63 | 104 | 4 (4/0) | 79 | 29 | 7 | 1,984,360 |
| 20 | `T1` | `Kumar23` | `PNP/Kumar23BlockParityTightnessCore.lean` | 1,408 | 1,056 | 136 | 363 | 247 | 363 | 0 (0/0) | 275 | 88 | 5 | 3,332,928 |
| 21 | `T1` | `Kumar23` | `PNP/Kumar23FourierTailBase.lean` | 1,732 | 1,389 | 128 | 237 | 220 | 237 | 0 (0/0) | 207 | 30 | 14 | 3,437,248 |
| 22 | `T1` | `Kumar23` | `PNP/Kumar23FourierSpectrumCore.lean` | 522 | 397 | 27 | 57 | 52 | 57 | 0 (0/0) | 53 | 4 | 2 | 1,960,576 |
| 23 | `T1` | `Kumar23` | `PNP/GC0ThresholdInterpolationAtlas.lean` | 223 | 116 | 9 | 9 | 9 | 9 | 0 (0/0) | 9 | 0 | 0 | 175,008 |
| 24 | `T1` | `DKP23` | `PNP/DKP23KComparatorNetAndAccessCore.lean` | 2,361 | 2,032 | 110 | 361 | 335 | 360 | 1 (1/0) | 273 | 79 | 6 | 4,103,832 |
| 25 | `T1` | `DKP23` | `PNP/DKP23Depth3CubesAndExactArityCore.lean` | 3,086 | 2,833 | 88 | 497 | 286 | 497 | 0 (0/0) | 453 | 44 | 0 | 8,977,304 |
| 26 | `T1` | `DKP23` | `PNP/DKP23Depth4CubeUpperAndSecondCubesCore.lean` | 3,240 | 2,979 | 82 | 437 | 311 | 434 | 3 (3/0) | 353 | 78 | 0 | 9,503,096 |
| 27 | `T1` | `DKP23` | `PNP/DKP23ConstantDepthSortingAtlas.lean` | 809 | 639 | 34 | 93 | 16 | 93 | 0 (0/0) | 63 | 30 | 0 | 1,065,640 |
| 28 | `T1` | `LRT22` | `PNP/LRT22EntropyAndInfoTheoryCore.lean` | 1,231 | 1,014 | 71 | 158 | 153 | 147 | 11 (11/0) | 130 | 25 | 18 | 2,782,896 |
| 29 | `T1` | `LRT22` | `PNP/LRT22CompositionAndPartialHWCore.lean` | 1,400 | 1,249 | 37 | 159 | 154 | 158 | 1 (1/0) | 132 | 24 | 10 | 3,777,008 |
| 30 | `T1` | `LRT22` | `PNP/LRT22MajorityCompositionAndBPTheorem.lean` | 1,874 | 1,693 | 62 | 273 | 158 | 273 | 0 (0/0) | 226 | 44 | 13 | 7,101,912 |
| 31 | `T1` | `LRT22` | `PNP/LRT22MajorityCompositionAtlas.lean` | 586 | 460 | 27 | 51 | 13 | 45 | 6 (1/5) | 42 | 9 | 0 | 830,776 |
| 32 | `T1` | `GPPST24` | `PNP/GPPST24TransversalTreeCore.lean` | 1,797 | 1,483 | 106 | 368 | 315 | 354 | 14 (14/0) | 194 | 162 | 10 | 4,451,912 |
| 33 | `T1` | `GPPST24` | `PNP/GPPST24MonotoneAndFullnessRecurrence.lean` | 2,636 | 2,412 | 87 | 330 | 292 | 307 | 23 (20/3) | 293 | 37 | 9 | 9,330,656 |
| 34 | `T1` | `GPPST24` | `PNP/GPPST24LocalEnumAndMajorityLBTheorem.lean` | 2,171 | 1,926 | 100 | 288 | 155 | 281 | 7 (7/0) | 247 | 38 | 6 | 5,242,080 |
| 35 | `T1` | `GPPST24` | `PNP/GPPST24LocalEnumMajorityAtlas.lean` | 486 | 360 | 15 | 31 | 13 | 28 | 3 (1/2) | 28 | 3 | 0 | 837,824 |
| 36 | `T1` | `CGJWX16` | `PNP/CGJWXAC0Mod2MomentMatchingCore.lean` | 1,720 | 1,470 | 83 | 334 | 273 | 324 | 10 (6/4) | 221 | 101 | 14 | 4,521,752 |
| 37 | `T1` | `CGJWX16` | `PNP/CGJWXDepth4IPLowerBoundTheorem.lean` | 1,598 | 1,423 | 51 | 179 | 99 | 179 | 0 (0/0) | 162 | 17 | 0 | 4,435,984 |
| 38 | `T1` | `CGJWX16` | `PNP/CGJWXBentDeterministicRestrTheorem.lean` | 3,174 | 2,981 | 86 | 423 | 239 | 418 | 5 (1/4) | 375 | 48 | 0 | 9,546,768 |
| 39 | `T1` | `GKR12` | `PNP/DeMorganGeneralizedKhrapchenkoCore.lean` | 1,254 | 1,012 | 65 | 156 | 155 | 152 | 4 (4/0) | 141 | 15 | 15 | 2,696,640 |
| 40 | `T1` | `GKR12` | `PNP/DeMorganNoiseStabilityFourierTheorem.lean` | 1,538 | 1,314 | 53 | 144 | 143 | 138 | 6 (6/0) | 131 | 13 | 18 | 3,770,728 |
| 41 | `T1` | `GKR12` | `PNP/DeMorganAdversarySpectrumBridge.lean` | 2,282 | 2,013 | 76 | 220 | 140 | 218 | 2 (2/0) | 179 | 41 | 13 | 5,029,288 |
| 42 | `T1` | `DINUR23` | `PNP/Dinur23HellingerAndMissingElementCore.lean` | 3,499 | 3,046 | 162 | 465 | 329 | 426 | 39 (34/5) | 316 | 140 | 0 | 9,541,240 |
| 43 | `T1` | `DINUR23` | `PNP/Dinur23RandomQueryBPLowerBounds.lean` | 3,491 | 3,175 | 156 | 569 | 147 | 562 | 7 (5/2) | 439 | 127 | 0 | 11,364,136 |
| 44 | `T1` | `RAZGON17` | `PNP/PartialMatchingWidthCore.lean` | 3,488 | 3,087 | 166 | 679 | 516 | 672 | 7 (1/6) | 508 | 159 | 6 | 10,498,112 |
| 45 | `T1` | `RAZGON17` | `PNP/SolutionCountingDecisionTreeCore.lean` | 1,782 | 1,531 | 92 | 339 | 308 | 329 | 10 (10/0) | 220 | 108 | 4 | 4,505,424 |
| 46 | `T1` | `RAZGON17` | `PNP/BoundedTreewidthNROBPLowerBoundTheorem.lean` | 2,209 | 2,038 | 65 | 324 | 159 | 324 | 0 (0/0) | 230 | 85 | 1 | 7,093,760 |
| 47 | `T1` | `RAZGON17` | `PNP/PartialMatchingWidthNROBPAtlas.lean` | 385 | 305 | 10 | 45 | 40 | 45 | 0 (0/0) | 32 | 10 | 0 | 449,680 |
| 48 | `T1` | `GR20` | `PNP/GR20NechiporukLowerBoundsAndModelsCore.lean` | 2,032 | 1,743 | 71 | 365 | 343 | 365 | 0 (0/0) | 288 | 74 | 17 | 5,142,896 |
| 49 | `T1` | `GR20` | `PNP/GR20ComparatorCircuitLowerBoundsCore.lean` | 2,585 | 2,143 | 129 | 527 | 418 | 525 | 2 (2/0) | 362 | 154 | 12 | 5,766,520 |
| 50 | `T1` | `GR20` | `PNP/NonMonotoneComparatorCircuitsAtlas.lean` | 479 | 330 | 6 | 9 | 9 | 9 | 0 (0/0) | 9 | 0 | 0 | 271,432 |
| 51 | `T1` | `HR15` | `PNP/HR15MediumFanInCore.lean` | 2,234 | 1,892 | 105 | 467 | 412 | 464 | 3 (3/0) | 302 | 148 | 16 | 5,679,496 |
| 52 | `T1` | `HR15` | `PNP/HR15Depth2AndFormulaLBTheorem.lean` | 1,663 | 1,450 | 41 | 269 | 221 | 267 | 2 (2/0) | 206 | 57 | 19 | 4,845,712 |
| 53 | `T1` | `HR15` | `PNP/HR15MediumFanInNOFTheorem.lean` | 2,118 | 1,900 | 37 | 243 | 144 | 235 | 8 (8/0) | 211 | 29 | 17 | 7,072,456 |
| 54 | `T1` | `HR15` | `PNP/HR15CrossModelBridgesTheorem.lean` | 2,024 | 1,778 | 53 | 248 | 136 | 246 | 2 (1/1) | 201 | 44 | 17 | 5,194,864 |
| 55 | `T1` | `HR15` | `PNP/HR15MediumFanInAtlas.lean` | 344 | 182 | 11 | 23 | 23 | 23 | 0 (0/0) | 17 | 3 | 0 | 309,544 |
| 56 | `T2` | `KST16` | `PNP/KST16ComposedNWPolynomialCore.lean` | 3,385 | 3,090 | 80 | 410 | 155 | 401 | 9 (7/2) | 335 | 72 | 5 | 13,462,720 |
| 57 | `T2` | `KST16` | `PNP/KST16ShiftedPartialsAndPruningCore.lean` | 1,922 | 1,601 | 89 | 284 | 214 | 278 | 6 (4/2) | 239 | 42 | 2 | 5,210,184 |
| 58 | `T2` | `KST16` | `PNP/KST16AlmostCubicAndHighDegLBTheorem.lean` | 2,484 | 2,198 | 71 | 289 | 190 | 282 | 7 (7/0) | 250 | 36 | 0 | 7,511,520 |
| 59 | `T2` | `KST16` | `PNP/AlmostCubicDepth3ArithmeticKST16Atlas.lean` | 240 | 118 | 5 | 6 | 6 | 6 | 0 (0/0) | 6 | 0 | 0 | 343,984 |
| 60 | `T2` | `CH23` | `PNP/CH23NonCommWeightedChainRuleCore.lean` | 3,274 | 2,891 | 121 | 515 | 327 | 506 | 9 (9/0) | 375 | 128 | 6 | 7,471,136 |
| 61 | `T2` | `CH23` | `PNP/CH23BivariateAndMultivarCircuitLBCore.lean` | 3,243 | 2,919 | 92 | 482 | 447 | 467 | 15 (15/0) | 444 | 38 | 7 | 8,629,912 |
| 62 | `T2` | `CH23` | `PNP/CH23OrderedSetSplittingAndKaratsubaTheorem.lean` | 2,788 | 2,571 | 58 | 399 | 257 | 393 | 6 (6/0) | 377 | 22 | 5 | 11,248,280 |
| 63 | `T2` | `CH23` | `PNP/HomogNonCommCircuitLowerBoundsAtlas.lean` | 447 | 337 | 5 | 7 | 7 | 7 | 0 (0/0) | 7 | 0 | 0 | 386,128 |
| 64 | `T2` | `KS22` | `PNP/KS22NWSetMultilinearCore.lean` | 2,897 | 2,564 | 121 | 673 | 484 | 653 | 20 (16/4) | 453 | 204 | 11 | 6,656,216 |
| 65 | `T2` | `KS22` | `PNP/KS22ClubbingAndBinomialCore.lean` | 2,263 | 2,054 | 73 | 353 | 120 | 352 | 1 (1/0) | 330 | 23 | 4 | 7,794,232 |
| 66 | `T2` | `KS22` | `PNP/KS22SetMultilinearFormulaLBTheorem.lean` | 2,696 | 2,466 | 74 | 370 | 84 | 369 | 1 (1/0) | 276 | 86 | 4 | 6,459,888 |
| 67 | `T2` | `KS22` | `PNP/KS22SetMultilinearSharpnessAtlas.lean` | 321 | 227 | 4 | 5 | 5 | 5 | 0 (0/0) | 5 | 0 | 0 | 196,296 |
| 68 | `T2` | `BDS22` | `PNP/BDS22FibonacciDiophantineCore.lean` | 2,457 | 2,170 | 102 | 599 | 530 | 598 | 1 (1/0) | 516 | 83 | 8 | 10,440,536 |
| 69 | `T2` | `BDS22` | `PNP/BDS22DirichletFractionalCostCore.lean` | 3,428 | 3,022 | 148 | 535 | 406 | 532 | 3 (3/0) | 406 | 123 | 0 | 8,414,424 |
| 70 | `T2` | `BDS22` | `PNP/BDS22RankMaxFormulaCore.lean` | 3,029 | 2,778 | 71 | 491 | 217 | 488 | 3 (3/0) | 321 | 154 | 0 | 8,865,440 |
| 71 | `T2` | `BDS22` | `PNP/BDS22RelativeRankBarrierCore.lean` | 1,379 | 1,251 | 33 | 179 | 92 | 178 | 1 (1/0) | 164 | 15 | 0 | 4,595,680 |
| 72 | `T2` | `BDS22` | `PNP/BDS22GoldenRatioLSTAndBarrierAtlas.lean` | 443 | 313 | 8 | 11 | 11 | 11 | 0 (0/0) | 11 | 0 | 0 | 316,736 |
| 73 | `T2` | `KOS19` | `PNP/KOS19EdgeFrontierBase.lean` | 1,554 | 1,330 | 96 | 363 | 222 | 357 | 6 (6/0) | 207 | 144 | 2 | 4,343,608 |
| 74 | `T2` | `KOS19` | `PNP/KOS19EdgeFrontierQuotientCore.lean` | 2,534 | 2,307 | 132 | 442 | 294 | 437 | 5 (5/0) | 291 | 134 | 2 | 5,528,448 |
| 75 | `T2` | `KOS19` | `PNP/KOS19RightHeavyMultiKicBalanceCore.lean` | 2,596 | 2,401 | 86 | 379 | 105 | 369 | 10 (7/3) | 275 | 101 | 2 | 7,171,144 |
| 76 | `T2` | `KOS19` | `PNP/KOS19DepthDeltaReductionCore.lean` | 3,026 | 2,773 | 106 | 540 | 280 | 529 | 11 (11/0) | 367 | 164 | 0 | 9,980,728 |
| 77 | `T2` | `KOS19` | `PNP/KOS19MultilinearDepthReductionAtlas.lean` | 239 | 122 | 5 | 5 | 5 | 5 | 0 (0/0) | 5 | 0 | 0 | 906,176 |
| 78 | `T2` | `FMT21` | `PNP/FMT21HidingProjectionBase.lean` | 2,197 | 2,000 | 70 | 172 | 90 | 172 | 0 (0/0) | 123 | 49 | 21 | 4,463,792 |
| 79 | `T2` | `FMT21` | `PNP/FMT21HidingProjectionShrinkageCore.lean` | 3,395 | 3,136 | 130 | 434 | 162 | 428 | 6 (5/1) | 354 | 80 | 15 | 10,435,288 |
| 80 | `T2` | `FMT21` | `PNP/FMT21FormulaBalanceAndFixingCore.lean` | 3,052 | 2,778 | 101 | 617 | 437 | 612 | 5 (3/2) | 406 | 197 | 19 | 8,700,520 |
| 81 | `T2` | `FMT21` | `PNP/FMT21AC0CubicFormulaLBTheorem.lean` | 2,475 | 2,151 | 93 | 524 | 374 | 524 | 0 (0/0) | 343 | 174 | 0 | 4,615,736 |
| 82 | `T2` | `CKV24` | `PNP/CKV24RegularDetNormalFormAndWidthCore.lean` | 2,363 | 2,111 | 94 | 365 | 314 | 354 | 11 (11/0) | 272 | 84 | 7 | 5,907,664 |
| 83 | `T2` | `CKV24` | `PNP/CKV24DetToHomogABPTheorem.lean` | 2,719 | 2,537 | 71 | 363 | 51 | 361 | 2 (0/2) | 327 | 33 | 2 | 8,029,800 |
| 84 | `T2` | `KS15` | `PNP/KS15MultiKicHardPolyCore.lean` | 2,226 | 1,952 | 92 | 281 | 138 | 269 | 12 (12/0) | 206 | 72 | 9 | 6,653,192 |
| 85 | `T2` | `KS15` | `PNP/KS15GreedyColoringAndChernoffCore.lean` | 2,191 | 1,942 | 75 | 218 | 198 | 203 | 15 (15/0) | 199 | 19 | 6 | 3,950,824 |
| 86 | `T2` | `KS15` | `PNP/KS15MultiKicDepth3LowerBound.lean` | 1,614 | 1,455 | 32 | 96 | 68 | 96 | 0 (0/0) | 94 | 2 | 7 | 5,749,440 |
| 87 | `T2` | `KS15` | `PNP/KS15MultiKicDepth3Atlas.lean` | 324 | 209 | 7 | 7 | 7 | 7 | 0 (0/0) | 7 | 0 | 0 | 548,784 |
| 88 | `T2` | `LST22` | `PNP/LST22TreebiasDirichletCore.lean` | 2,948 | 2,635 | 102 | 519 | 358 | 514 | 5 (4/1) | 405 | 108 | 2 | 7,248,232 |
| 89 | `T2` | `LST22` | `PNP/LST22UPTAndIMMLopsidedCore.lean` | 3,297 | 2,939 | 100 | 598 | 538 | 592 | 6 (6/0) | 417 | 164 | 1 | 7,217,720 |
| 90 | `T2` | `LST22` | `PNP/LST22DyadicTightnessAndIMMLem7Core.lean` | 3,485 | 3,227 | 116 | 399 | 158 | 383 | 16 (3/13) | 343 | 56 | 0 | 9,065,952 |
| 91 | `T2` | `LST22` | `PNP/LST22HigherDepthBarrierCore.lean` | 3,239 | 3,074 | 64 | 232 | 95 | 226 | 6 (6/0) | 208 | 24 | 3 | 10,374,832 |
| 92 | `T2` | `LST22` | `PNP/LST22LopsidedOptimalBarrierTheorem.lean` | 3,041 | 2,882 | 56 | 190 | 64 | 183 | 7 (0/7) | 159 | 31 | 2 | 7,190,912 |
| 93 | `T2` | `LST22` | `PNP/LST22LopsidedBarrierAtlas.lean` | 319 | 160 | 10 | 21 | 21 | 21 | 0 (0/0) | 15 | 3 | 0 | 376,040 |
| 94 | `T2` | `ACDM18` | `PNP/ACDM18ScaledHadamardRyserCore.lean` | 1,817 | 1,557 | 82 | 278 | 226 | 268 | 10 (9/1) | 181 | 88 | 4 | 4,160,232 |
| 95 | `T2` | `ACDM18` | `PNP/ACDM18ExplicitPHFCharLeqPITTheorem.lean` | 2,766 | 2,460 | 101 | 308 | 213 | 296 | 12 (12/0) | 219 | 89 | 1 | 5,210,704 |
| 96 | `T2` | `ACDM18` | `PNP/ACDM18UniformBMWordArithCore.lean` | 3,035 | 2,629 | 176 | 439 | 387 | 438 | 1 (1/0) | 311 | 122 | 1 | 9,945,104 |
| 97 | `T2` | `ACDM18` | `PNP/ACDM18UniformBMAndBarrierBridge.lean` | 2,600 | 2,357 | 140 | 311 | 135 | 309 | 2 (2/0) | 249 | 62 | 0 | 8,476,576 |
| 98 | `T2` | `ACDM18` | `PNP/ACDM18PITBarrierAtlas.lean` | 1,609 | 1,475 | 70 | 180 | 20 | 178 | 2 (2/0) | 132 | 48 | 0 | 4,798,200 |
| 99 | `T2` | `CJZ18` | `PNP/CJZ18TensorDegenerationAndDeborderingCore.lean` | 3,050 | 2,617 | 128 | 319 | 270 | 312 | 7 (7/0) | 236 | 83 | 15 | 6,072,416 |
| 100 | `T2` | `CJZ18` | `PNP/CJZ18TensorRankNonMultiplicativity.lean` | 1,463 | 1,216 | 45 | 260 | 240 | 260 | 0 (0/0) | 220 | 37 | 12 | 3,955,520 |
| 101 | `T2` | `CJZ18` | `PNP/CJZ18GeneralizedFlatteningMultiplicativity.lean` | 1,300 | 1,006 | 73 | 120 | 97 | 116 | 4 (4/0) | 93 | 27 | 3 | 2,368,440 |
| 102 | `T2` | `CJZ18` | `PNP/TensorRankNonMultiplicativityCJZ18Atlas.lean` | 318 | 220 | 4 | 4 | 4 | 4 | 0 (0/0) | 4 | 0 | 0 | 226,280 |
| 103 | `T3` | `CHHS23` | `PNP/CHHS23PointLineCRTProtocolCore.lean` | 1,358 | 1,126 | 72 | 357 | 298 | 356 | 1 (1/0) | 207 | 138 | 12 | 3,533,200 |
| 104 | `T3` | `CHHS23` | `PNP/CHHS23FourierFourthMomentCore.lean` | 1,614 | 1,454 | 49 | 111 | 110 | 104 | 7 (7/0) | 99 | 12 | 16 | 2,771,088 |
| 105 | `T3` | `CHHS23` | `PNP/CHHS23Gamma2AndEqOracleSeparationTheorem.lean` | 1,983 | 1,793 | 47 | 176 | 126 | 172 | 4 (2/2) | 150 | 26 | 11 | 6,029,352 |
| 106 | `T3` | `CHHS23` | `PNP/FactorizationNormVsRandomizedCommAtlas.lean` | 344 | 194 | 9 | 20 | 20 | 20 | 0 (0/0) | 14 | 3 | 0 | 246,584 |
| 107 | `T3` | `MYZ25` | `PNP/MYZ25DensityRestoringCore.lean` | 1,407 | 1,214 | 52 | 194 | 124 | 191 | 3 (2/1) | 133 | 58 | 6 | 3,550,376 |
| 108 | `T3` | `MYZ25` | `PNP/MYZ25PointerChasingProtocolCore.lean` | 2,679 | 2,396 | 99 | 525 | 346 | 525 | 0 (0/0) | 341 | 173 | 2 | 6,577,488 |
| 109 | `T3` | `MYZ25` | `PNP/MYZ25GadgetlessLiftingTheorem.lean` | 2,267 | 2,083 | 61 | 207 | 52 | 202 | 5 (3/2) | 171 | 33 | 4 | 6,634,544 |
| 110 | `T3` | `MYZ25` | `PNP/MYZ25GadgetlessPointerChasingAtlas.lean` | 651 | 510 | 9 | 73 | 73 | 73 | 0 (0/0) | 49 | 12 | 0 | 406,416 |
| 111 | `T3` | `BB19` | `PNP/BB19ResilientPtrSeparationCore.lean` | 3,496 | 3,132 | 190 | 785 | 230 | 773 | 12 (9/3) | 457 | 320 | 2 | 12,486,160 |
| 112 | `T3` | `BB19` | `PNP/BB19AbortMinimaxDirectSumCore.lean` | 2,018 | 1,821 | 75 | 196 | 85 | 184 | 12 (9/3) | 124 | 72 | 1 | 5,213,824 |
| 113 | `T3` | `BB19` | `PNP/BB19DirectSumQueryAndCommCore.lean` | 1,080 | 895 | 53 | 167 | 72 | 167 | 0 (0/0) | 107 | 60 | 0 | 2,520,888 |
| 114 | `T3` | `BB19` | `PNP/RandomizedQuerySepAndDirectSumAtlas.lean` | 432 | 351 | 2 | 2 | 2 | 2 | 0 (0/0) | 2 | 0 | 0 | 199,424 |
| 115 | `T3` | `BGKW20` | `PNP/BGKW20NoisyQueryCore.lean` | 2,380 | 2,037 | 127 | 355 | 231 | 354 | 1 (1/0) | 204 | 148 | 0 | 5,933,160 |
| 116 | `T3` | `BGKW20` | `PNP/BGKW20PostBPPXorGapMajSep.lean` | 3,356 | 3,146 | 82 | 353 | 145 | 348 | 5 (4/1) | 260 | 93 | 2 | 8,507,400 |
| 117 | `T3` | `BGKW20` | `PNP/BGKW20WAPPOrGapOrSep.lean` | 3,168 | 2,949 | 74 | 350 | 193 | 340 | 10 (3/7) | 297 | 53 | 3 | 9,823,672 |
| 118 | `T3` | `BGKW20` | `PNP/BGKW20NoisyCompositionAtlas.lean` | 488 | 382 | 12 | 44 | 36 | 44 | 0 (0/0) | 43 | 1 | 0 | 903,920 |
| 119 | `T3` | `GHR25` | `PNP/GHR25RankOneEqualityCore.lean` | 1,782 | 1,532 | 85 | 237 | 132 | 236 | 1 (1/0) | 168 | 69 | 16 | 4,662,592 |
| 120 | `T3` | `GHR25` | `PNP/GHR25Gamma2AndFourierSeparationTheorem.lean` | 2,011 | 1,854 | 47 | 125 | 61 | 124 | 1 (1/0) | 101 | 24 | 12 | 4,092,600 |
| 121 | `T3` | `GHR25` | `PNP/GHR25BlockyCoverNDEqAndHDkTheorem.lean` | 3,490 | 3,193 | 133 | 635 | 243 | 626 | 9 (2/7) | 410 | 214 | 9 | 10,450,912 |
| 122 | `T3` | `GHR25` | `PNP/GHR25EqualityOracleSeparationAtlas.lean` | 369 | 224 | 10 | 21 | 21 | 21 | 0 (0/0) | 15 | 3 | 0 | 280,744 |
| 123 | `T3` | `RS17` | `PNP/RS17ProbPolyFormulaCore.lean` | 3,197 | 2,959 | 90 | 557 | 269 | 551 | 6 (5/1) | 384 | 154 | 8 | 7,402,800 |
| 124 | `T3` | `RS17` | `PNP/RS17MonotoneApproxMajCircuitCore.lean` | 3,488 | 3,227 | 102 | 390 | 232 | 386 | 4 (2/2) | 305 | 74 | 9 | 12,489,496 |
| 125 | `T3` | `RS17` | `PNP/RS17ApproxMajFormulaLBTheorem.lean` | 996 | 865 | 24 | 91 | 74 | 91 | 0 (0/0) | 87 | 4 | 8 | 3,314,872 |
| 126 | `T3` | `RS17` | `PNP/AC0XorFormulaVsCircuitRS17Atlas.lean` | 1,088 | 889 | 35 | 135 | 95 | 135 | 0 (0/0) | 108 | 27 | 0 | 2,219,464 |
| 127 | `T3` | `YZ24` | `PNP/YZ24NOERandomizedOBPCore.lean` | 2,629 | 2,315 | 99 | 377 | 371 | 374 | 3 (3/0) | 255 | 113 | 1 | 5,539,336 |
| 128 | `T3` | `YZ24` | `PNP/YZ24DeterministicOBPTradeoffTheorem.lean` | 1,530 | 1,339 | 40 | 173 | 173 | 170 | 3 (3/0) | 161 | 12 | 0 | 3,679,840 |
| 129 | `T3` | `KP20` | `PNP/KP20DAGProtocolAndHypothesisCore.lean` | 1,641 | 1,326 | 106 | 738 | 355 | 736 | 2 (0/2) | 471 | 235 | 0 | 15,244,432 |
| 130 | `T3` | `KP20` | `PNP/KP20MultipartyKWThresholdEquivTheorem.lean` | 1,478 | 1,268 | 68 | 262 | 138 | 259 | 3 (0/3) | 203 | 59 | 0 | 7,334,984 |
| 131 | `T3` | `KP20` | `PNP/KP20ExplicitMaj3AndThresholdTheorem.lean` | 3,494 | 3,119 | 139 | 890 | 580 | 890 | 0 (0/0) | 609 | 270 | 0 | 12,443,376 |
| 132 | `T3` | `KP20` | `PNP/KP20ThresholdKWAtlas.lean` | 544 | 422 | 14 | 52 | 52 | 52 | 0 (0/0) | 42 | 7 | 0 | 684,800 |
| 133 | `T3` | `HHLO24` | `PNP/TR23203LogRankRefutationXOR.lean` | 2,563 | 2,356 | 69 | 231 | 93 | 221 | 10 (4/6) | 200 | 28 | 11 | 5,146,448 |
| 134 | `T3` | `HHLO24` | `PNP/TR23203FoldingTreeCounterexamples.lean` | 2,247 | 2,048 | 74 | 266 | 168 | 264 | 2 (1/1) | 221 | 45 | 7 | 5,493,920 |
| 135 | `T3` | `RSSY25` | `PNP/RSSY25AdaptiveBernsteinAndSubcubeCore.lean` | 3,373 | 3,129 | 98 | 465 | 178 | 451 | 14 (4/10) | 258 | 185 | 10 | 7,714,720 |
| 136 | `T3` | `RSSY25` | `PNP/RSSY25ExpanderClosureAndBipartiteCore.lean` | 1,583 | 1,395 | 55 | 260 | 172 | 251 | 9 (4/5) | 166 | 75 | 1 | 7,897,576 |
| 137 | `T3` | `RSSY25` | `PNP/RSSY25RandomCNFPartitionCore.lean` | 1,925 | 1,734 | 33 | 70 | 45 | 65 | 5 (5/0) | 62 | 8 | 2 | 4,374,712 |
| 138 | `T3` | `RSSY25` | `PNP/RSSY25RandomLogCNFRandCommAtlas.lean` | 263 | 125 | 10 | 21 | 21 | 21 | 0 (0/0) | 15 | 3 | 0 | 356,488 |
| 139 | `T3` | `HHL20` | `PNP/HHL20ZpExponentialSumCore.lean` | 2,238 | 2,020 | 59 | 280 | 221 | 273 | 7 (7/0) | 271 | 9 | 8 | 6,908,408 |
| 140 | `T3` | `HHL20` | `PNP/HHL20SignRankThreeHardDistCore.lean` | 1,164 | 990 | 42 | 125 | 114 | 123 | 2 (2/0) | 94 | 28 | 4 | 3,119,320 |
| 141 | `T3` | `HHL20` | `PNP/HHL20SignRankVsDiscrepancyTheorem.lean` | 1,032 | 870 | 25 | 101 | 78 | 101 | 0 (0/0) | 100 | 1 | 13 | 3,306,120 |
| 142 | `T3` | `HHL20` | `PNP/HHL20SignRankVsDiscrepancyAtlas.lean` | 314 | 152 | 5 | 54 | 54 | 54 | 0 (0/0) | 48 | 3 | 0 | 293,776 |
| 143 | `T3` | `AFS24` | `PNP/AFS24TreeAndConjunctionDichotomyCore.lean` | 3,475 | 2,967 | 168 | 646 | 419 | 636 | 10 (8/2) | 434 | 204 | 8 | 9,091,496 |
| 144 | `T3` | `AFS24` | `PNP/AFS24ParityDecisionTreeCore.lean` | 2,512 | 2,179 | 115 | 316 | 256 | 306 | 10 (10/0) | 202 | 108 | 5 | 6,075,160 |
| 145 | `T3` | `AFS24` | `PNP/AFS24ParityDTLiftingAndLogRankTheorem.lean` | 2,189 | 1,962 | 43 | 145 | 115 | 145 | 0 (0/0) | 112 | 33 | 2 | 5,034,360 |
| 146 | `T3` | `AFS24` | `PNP/AFS24RandomizedCommDichotomyTheorem.lean` | 1,642 | 1,424 | 45 | 182 | 134 | 182 | 0 (0/0) | 138 | 44 | 0 | 3,703,480 |
| 147 | `T4` | `LPV22` | `PNP/LPV22RegularROBPFirstLevelCore.lean` | 3,495 | 3,058 | 126 | 456 | 388 | 447 | 9 (9/0) | 382 | 68 | 19 | 7,463,448 |
| 148 | `T4` | `LPV22` | `PNP/LPV22UnboundedWidthFourierCore.lean` | 3,344 | 3,052 | 65 | 322 | 298 | 319 | 3 (3/0) | 303 | 19 | 23 | 9,347,128 |
| 149 | `T4` | `LPV22` | `PNP/LPV22CoinAndPermPRGTheorem.lean` | 3,489 | 3,187 | 120 | 487 | 191 | 485 | 2 (2/0) | 420 | 67 | 25 | 11,772,728 |
| 150 | `T4` | `LPV22` | `PNP/RegularROBPFourierGrowthAtlas.lean` | 536 | 364 | 16 | 19 | 19 | 17 | 2 (2/0) | 15 | 4 | 0 | 315,112 |
| 151 | `T4` | `HPV24` | `PNP/HPV24SpectralINWLowerBoundCore.lean` | 2,823 | 2,351 | 150 | 401 | 395 | 390 | 11 (11/0) | 289 | 109 | 22 | 6,468,024 |
| 152 | `T4` | `HPV24` | `PNP/HPV24ReversibleBacktrackingAndSpectralNorm.lean` | 3,037 | 2,655 | 92 | 471 | 459 | 470 | 1 (1/0) | 318 | 153 | 27 | 9,276,792 |
| 153 | `T4` | `HPV24` | `PNP/HPV24WidthHSGAndOptimalINWExistence.lean` | 3,348 | 2,978 | 129 | 546 | 410 | 540 | 6 (5/1) | 389 | 154 | 26 | 9,316,136 |
| 154 | `T4` | `HPV24` | `PNP/HPV24GeneralROBPsAndPRGLowerBounds.lean` | 1,513 | 1,389 | 39 | 233 | 150 | 233 | 0 (0/0) | 194 | 39 | 17 | 4,835,744 |
| 155 | `T4` | `HPV24` | `PNP/HPV24INWSpectralLimitationsAtlas.lean` | 505 | 357 | 10 | 13 | 13 | 13 | 0 (0/0) | 13 | 0 | 0 | 244,896 |
| 156 | `T4` | `GPT22` | `PNP/GPT22DirectionalAffineExtractorCore.lean` | 1,385 | 1,173 | 80 | 198 | 101 | 186 | 12 (9/3) | 166 | 32 | 5 | 3,057,664 |
| 157 | `T4` | `GPT22` | `PNP/GPT22LinearBPAndAffineMixedCore.lean` | 2,686 | 2,404 | 120 | 627 | 320 | 626 | 1 (0/1) | 430 | 183 | 0 | 8,251,208 |
| 158 | `T4` | `GPT22` | `PNP/GPT22FullBPAndRefutationCore.lean` | 2,792 | 2,623 | 86 | 498 | 49 | 492 | 6 (1/5) | 452 | 46 | 0 | 14,626,400 |
| 159 | `T4` | `GPT22` | `PNP/GPT22AverageCaseAndRegularResXorCore.lean` | 3,413 | 3,207 | 79 | 367 | 145 | 365 | 2 (1/1) | 254 | 104 | 3 | 11,130,408 |
| 160 | `T4` | `GPT22` | `PNP/LinearBPAndDirectionalAffineExtractorsAtlas.lean` | 1,250 | 1,113 | 46 | 349 | 14 | 347 | 2 (0/2) | 323 | 23 | 0 | 9,760,440 |
| 161 | `T4` | `HozaLv25SumINW` | `PNP/HozaLv25SumOfINWRobustCore.lean` | 1,865 | 1,579 | 80 | 234 | 225 | 226 | 8 (8/0) | 145 | 86 | 20 | 3,794,536 |
| 162 | `T4` | `HozaLv25SumINW` | `PNP/HozaLv25SumsetSmallBiasBarrier.lean` | 2,560 | 2,314 | 81 | 311 | 284 | 303 | 8 (8/0) | 245 | 66 | 21 | 6,022,496 |
| 163 | `T4` | `HozaLv25SumINW` | `PNP/HozaLv25INWIncomparabilityCore.lean` | 3,498 | 3,237 | 110 | 492 | 209 | 476 | 16 (3/13) | 419 | 70 | 20 | 11,905,408 |
| 164 | `T4` | `HozaLv25SumINW` | `PNP/HozaLv25SumOfINWAtlas.lean` | 562 | 427 | 10 | 14 | 14 | 14 | 0 (0/0) | 13 | 1 | 0 | 404,344 |
| 165 | `T4` | `HL25ProbUniform` | `PNP/HL25ProbablyUniformPRGCore.lean` | 3,488 | 3,156 | 115 | 423 | 274 | 414 | 9 (6/3) | 328 | 95 | 2 | 10,441,512 |
| 166 | `T4` | `HL25ProbUniform` | `PNP/HL25SmallBiasBarrierBase.lean` | 1,604 | 1,404 | 83 | 319 | 186 | 317 | 2 (2/0) | 219 | 97 | 0 | 5,726,088 |
| 167 | `T4` | `HL25ProbUniform` | `PNP/HL25DecisionTreeAndSmallBiasBarrier.lean` | 2,992 | 2,793 | 50 | 268 | 110 | 266 | 2 (2/0) | 233 | 35 | 0 | 10,171,792 |
| 168 | `T4` | `SS01` | `PNP/SavickySielingRestrictedBPModelCore.lean` | 3,225 | 2,845 | 170 | 703 | 441 | 685 | 18 (6/12) | 420 | 256 | 13 | 8,999,632 |
| 169 | `T4` | `SS01` | `PNP/SavickySielingFullDegSensitiveLBTheorem.lean` | 2,548 | 2,299 | 97 | 303 | 163 | 297 | 6 (1/5) | 231 | 72 | 1 | 6,521,328 |
| 170 | `T4` | `SS01` | `PNP/SavickySielingOBDDHierarchyTheorem.lean` | 3,492 | 3,248 | 118 | 424 | 92 | 422 | 2 (0/2) | 335 | 89 | 0 | 9,435,280 |
| 171 | `T4` | `PSW25` | `PNP/PSW25CatalyticCommAndF2RankCore.lean` | 2,801 | 2,526 | 86 | 385 | 357 | 382 | 3 (3/0) | 294 | 82 | 15 | 7,699,832 |
| 172 | `T4` | `PSW25` | `PNP/PSW25FullRuzsaSzemerediEqualityCore.lean` | 1,478 | 1,322 | 29 | 202 | 143 | 202 | 0 (0/0) | 165 | 31 | 8 | 10,064,112 |
| 173 | `T4` | `PSW25` | `PNP/PSW25DivisiveIndexingAndTC0Core.lean` | 3,488 | 3,167 | 125 | 652 | 410 | 646 | 6 (1/5) | 501 | 137 | 8 | 11,429,184 |
| 174 | `T4` | `PSW25` | `PNP/CatalyticCommunicationComplexityAtlas.lean` | 434 | 341 | 8 | 12 | 11 | 12 | 0 (0/0) | 11 | 1 | 0 | 454,680 |
| 175 | `T4` | `TZ24` | `PNP/TZ24FlowMatrixCalculusCore.lean` | 1,852 | 1,430 | 154 | 284 | 278 | 271 | 13 (13/0) | 208 | 73 | 20 | 3,571,144 |
| 176 | `T4` | `TZ24` | `PNP/TZ24UnbalancedExpanderConfinementCore.lean` | 2,356 | 2,058 | 74 | 159 | 154 | 152 | 7 (7/0) | 113 | 46 | 16 | 6,071,248 |
| 177 | `T4` | `TZ24` | `PNP/TZ24SumModDFoolingAndBiasTheorem.lean` | 1,441 | 1,226 | 54 | 93 | 90 | 81 | 12 (12/0) | 67 | 26 | 21 | 3,315,112 |
| 178 | `T4` | `TZ24` | `PNP/TZ24UnbalancedExpanderAtlas.lean` | 384 | 266 | 10 | 10 | 10 | 10 | 0 (0/0) | 10 | 0 | 0 | 222,736 |
| 179 | `T5` | `Alekseev21` | `PNP/Alekseev21ExtPCRadicalCore.lean` | 1,769 | 1,400 | 113 | 404 | 358 | 380 | 24 (23/1) | 257 | 128 | 17 | 3,727,736 |
| 180 | `T5` | `Alekseev21` | `PNP/Alekseev21RationalToIntClearingLB.lean` | 1,993 | 1,763 | 61 | 184 | 109 | 172 | 12 (10/2) | 149 | 35 | 0 | 5,682,864 |
| 181 | `T5` | `Alekseev21` | `PNP/Alekseev21ResLinSimulationCore.lean` | 3,183 | 2,848 | 113 | 619 | 430 | 608 | 11 (6/5) | 469 | 135 | 0 | 16,027,872 |
| 182 | `T5` | `Alekseev21` | `PNP/ExtPCRadicalAndResLinBVPAtlas.lean` | 366 | 178 | 9 | 20 | 20 | 20 | 0 (0/0) | 14 | 3 | 0 | 342,992 |
| 183 | `T5` | `BKT14` | `PNP/BKT14HerbrandizedOrderingAndStudentTeacherCore.lean` | 3,464 | 2,974 | 155 | 704 | 594 | 704 | 0 (0/0) | 404 | 219 | 0 | 8,254,552 |
| 184 | `T5` | `BKT14` | `PNP/BKT14T12InjectiveWPHPAndWRAMSeparation.lean` | 3,500 | 3,120 | 99 | 518 | 371 | 518 | 0 (0/0) | 413 | 99 | 1 | 10,376,304 |
| 185 | `T5` | `BKT14` | `PNP/BKT14PV1SurjectivePV2Lemma13Core.lean` | 3,114 | 2,753 | 81 | 491 | 386 | 491 | 0 (0/0) | 373 | 112 | 1 | 9,155,400 |
| 186 | `T5` | `BKT14` | `PNP/BKT14PV1SurjectivePV2StudentTeacherSep.lean` | 2,007 | 1,838 | 53 | 348 | 215 | 348 | 0 (0/0) | 224 | 118 | 1 | 6,611,304 |
| 187 | `T5` | `BKT14` | `PNP/BKT14BoundedArithmeticHOPRandPLSAtlas.lean` | 3,060 | 2,716 | 82 | 498 | 331 | 498 | 0 (0/0) | 325 | 163 | 0 | 7,764,576 |
| 188 | `T5` | `Sokolov24` | `PNP/Sokolov24TwoWidthTriangleDAGCore.lean` | 2,061 | 1,661 | 109 | 441 | 391 | 431 | 10 (9/1) | 266 | 151 | 8 | 4,802,344 |
| 189 | `T5` | `Sokolov24` | `PNP/Sokolov24BottleneckCountingLB.lean` | 1,075 | 873 | 31 | 75 | 67 | 71 | 4 (4/0) | 60 | 12 | 2 | 2,158,968 |
| 190 | `T5` | `Sokolov24` | `PNP/Sokolov24RandomLogCNFCuttingPlanes.lean` | 3,188 | 2,902 | 52 | 228 | 167 | 227 | 1 (1/0) | 216 | 12 | 3 | 8,428,520 |
| 191 | `T5` | `Sokolov24` | `PNP/TightRandomLogCNFCuttingPlanesAtlas.lean` | 458 | 257 | 9 | 20 | 20 | 20 | 0 (0/0) | 14 | 3 | 0 | 434,416 |
| 192 | `T5` | `PZ24` | `PNP/PZ24NullstellensatzCoeffLPAndDualCore.lean` | 2,937 | 2,634 | 110 | 385 | 264 | 381 | 4 (4/0) | 274 | 99 | 17 | 6,465,136 |
| 193 | `T5` | `PZ24` | `PNP/PZ24PHPUnaryNullstellensatzUBCore.lean` | 1,281 | 1,106 | 64 | 260 | 154 | 259 | 1 (1/0) | 188 | 72 | 4 | 3,441,832 |
| 194 | `T5` | `PZ24` | `PNP/PZ24CoeffSizeSeparationAndORDUB.lean` | 2,943 | 2,682 | 102 | 543 | 249 | 543 | 0 (0/0) | 447 | 93 | 4 | 7,344,560 |
| 195 | `T5` | `PZ24` | `PNP/NullstellensatzTotalCoeffSizeAtlas.lean` | 610 | 463 | 16 | 31 | 23 | 31 | 0 (0/0) | 29 | 2 | 0 | 711,192 |
| 196 | `T5` | `Mouli24` | `PNP/FourierBasisBOPCore.lean` | 3,121 | 2,899 | 86 | 367 | 165 | 364 | 3 (1/2) | 271 | 92 | 0 | 9,041,112 |
| 197 | `T5` | `Mouli24` | `PNP/FourierSplitQuadDegreeCore.lean` | 3,415 | 3,167 | 92 | 321 | 168 | 311 | 10 (8/2) | 266 | 51 | 0 | 10,596,872 |
| 198 | `T5` | `Mouli24` | `PNP/BOPSpecialDegreeLowerBound.lean` | 2,107 | 1,811 | 89 | 164 | 150 | 149 | 15 (14/1) | 138 | 26 | 0 | 4,040,640 |
| 199 | `T5` | `Mouli24` | `PNP/FourierVsBooleanPCAtlas.lean` | 3,498 | 3,252 | 84 | 301 | 151 | 290 | 11 (3/8) | 251 | 50 | 0 | 10,142,480 |
| 200 | `T5` | `Khaniki22` | `PNP/ResPCRingSystemCore.lean` | 3,232 | 2,862 | 134 | 546 | 432 | 511 | 35 (27/8) | 336 | 184 | 0 | 7,573,800 |
| 201 | `T5` | `Khaniki22` | `PNP/ResPCExtensionSimulation.lean` | 3,477 | 3,081 | 145 | 478 | 257 | 461 | 17 (15/2) | 382 | 96 | 0 | 10,666,928 |
| 202 | `T5` | `Khaniki22` | `PNP/ResPCSizeWidthTradeoff.lean` | 2,631 | 2,455 | 59 | 203 | 24 | 202 | 1 (0/1) | 170 | 33 | 0 | 7,953,400 |
| 203 | `T5` | `Khaniki22` | `PNP/ResPCFiniteFieldLowerBoundsAtlas.lean` | 1,218 | 1,006 | 34 | 102 | 64 | 102 | 0 (0/0) | 102 | 0 | 0 | 2,926,264 |
| 204 | `T5` | `Sokolov22` | `PNP/SokolovHeavyWidthFunctionalCore.lean` | 2,371 | 1,994 | 118 | 272 | 238 | 247 | 25 (25/0) | 208 | 61 | 10 | 4,319,448 |
| 205 | `T5` | `Sokolov22` | `PNP/SokolovHeavyWidthClosureGameCore.lean` | 2,161 | 1,995 | 33 | 91 | 83 | 89 | 2 (2/0) | 71 | 9 | 10 | 6,042,872 |
| 206 | `T5` | `Sokolov22` | `PNP/SokolovHeavyWidthSelfReductionCore.lean` | 2,602 | 2,374 | 54 | 261 | 224 | 254 | 7 (7/0) | 209 | 46 | 9 | 6,409,216 |
| 207 | `T5` | `Sokolov22` | `PNP/SokolovHeavyWidthPRGAtlas.lean` | 312 | 156 | 12 | 12 | 12 | 12 | 0 (0/0) | 12 | 0 | 0 | 393,056 |
| 208 | `T5` | `TR15` | `PNP/RelativizedCliqueCore.lean` | 3,417 | 3,107 | 98 | 393 | 371 | 393 | 0 (0/0) | 278 | 103 | 0 | 8,355,480 |
| 209 | `T5` | `TR15` | `PNP/ExpanderCliqueSoSDegreeLB.lean` | 1,953 | 1,723 | 87 | 221 | 162 | 221 | 0 (0/0) | 171 | 50 | 0 | 3,391,744 |
| 210 | `T5` | `TR15` | `PNP/RelativizedSoSSizeLB.lean` | 2,971 | 2,672 | 87 | 377 | 292 | 375 | 2 (1/1) | 293 | 78 | 3 | 8,484,168 |
| 211 | `T5` | `TR15` | `PNP/TightSoSSizeDegreeAtlas.lean` | 586 | 457 | 9 | 37 | 32 | 37 | 0 (0/0) | 37 | 0 | 0 | 683,152 |
| 212 | `T5` | `IN14` | `PNP/IwamaNagao14TEPRoboCore.lean` | 2,657 | 2,238 | 138 | 549 | 454 | 544 | 5 (5/0) | 351 | 185 | 9 | 6,207,984 |
| 213 | `T5` | `IN14` | `PNP/IwamaNagao14TEPBPLowerBoundTheorem.lean` | 1,528 | 1,325 | 48 | 183 | 145 | 171 | 12 (12/0) | 144 | 39 | 0 | 2,948,344 |
| 214 | `T5` | `GI17` | `PNP/GlinskihItsyksonTseitinNBPCore.lean` | 3,448 | 3,157 | 117 | 433 | 210 | 423 | 10 (5/5) | 307 | 117 | 3 | 8,602,624 |
| 215 | `T5` | `GI17` | `PNP/GlinskihItsyksonExpanderLBTheorem.lean` | 3,095 | 2,861 | 98 | 345 | 99 | 337 | 8 (2/6) | 273 | 72 | 0 | 7,592,184 |
| 216 | `T5` | `PM23` | `PNP/PM23CutFreeSequentWidthAndDynSatCore.lean` | 2,471 | 2,184 | 132 | 817 | 620 | 816 | 1 (0/1) | 458 | 308 | 0 | 6,513,664 |
| 217 | `T5` | `PM23` | `PNP/PM23DisjunctiveProductAndMSpaceGapCore.lean` | 2,642 | 2,344 | 132 | 485 | 184 | 483 | 2 (0/2) | 325 | 147 | 0 | 8,745,896 |
| 218 | `T5` | `PM23` | `PNP/PM23CutFreeSizeWidthAndSuperpolySep.lean` | 2,835 | 2,600 | 89 | 362 | 136 | 362 | 0 (0/0) | 264 | 98 | 0 | 7,438,200 |
| 219 | `T5` | `PM23` | `PNP/CutFreeSequentVsResolutionSepAtlas.lean` | 370 | 207 | 22 | 22 | 22 | 22 | 0 (0/0) | 22 | 0 | 0 | 283,240 |
| 220 | `T5` | `GT24` | `PNP/GT24FormulaAssignmentsCore.lean` | 2,957 | 2,631 | 127 | 618 | 446 | 618 | 0 (0/0) | 407 | 204 | 0 | 6,124,712 |
| 221 | `T5` | `GT24` | `PNP/GT24FregeUnificationAndShoenfield.lean` | 3,000 | 2,671 | 149 | 983 | 334 | 983 | 0 (0/0) | 756 | 221 | 2 | 25,091,584 |
| 222 | `T5` | `GT24` | `PNP/GT24WeakExpanderClosureCore.lean` | 2,065 | 1,787 | 87 | 326 | 236 | 323 | 3 (3/0) | 186 | 125 | 3 | 4,473,192 |
| 223 | `T5` | `GT24` | `PNP/GT24ForcedSemanticCompilation.lean` | 2,036 | 1,864 | 41 | 404 | 270 | 398 | 6 (4/2) | 346 | 55 | 0 | 8,395,328 |
| 224 | `T5` | `GT24` | `PNP/GT24DetRestrRandom3CNFFregeLB.lean` | 3,096 | 2,734 | 68 | 275 | 205 | 273 | 2 (2/0) | 247 | 28 | 2 | 6,976,784 |
| 225 | `T6` | `Stage2-AK06-Ko83` | `PNP/ClockedAK06GapPAndSPPLownessRepair.lean` | 3,381 | 2,867 | 177 | 461 | 409 | 454 | 7 (7/0) | 336 | 119 | 0 | 5,646,552 |
| 226 | `T6` | `Stage2-AK06-Ko83` | `PNP/ClockedAK06OracleSPPLownessTheorem.lean` | 3,497 | 3,148 | 111 | 488 | 362 | 487 | 1 (1/0) | 381 | 101 | 0 | 13,107,616 |
| 227 | `T6` | `Stage2-AK06-Ko83` | `PNP/ClockedGZ97AndFL93InteractiveRepair.lean` | 3,498 | 3,122 | 112 | 334 | 245 | 331 | 3 (3/0) | 222 | 103 | 0 | 6,813,400 |
| 228 | `T6` | `Stage2-AK06-Ko83` | `PNP/ClockedFL93InteractiveAndATISPRepair.lean` | 3,350 | 3,050 | 100 | 1,095 | 818 | 1,093 | 2 (2/0) | 740 | 294 | 1 | 15,721,504 |
| 229 | `T6` | `Stage2-AK06-Ko83` | `PNP/ClockedFL93LogSpaceArithCore.lean` | 3,458 | 3,066 | 145 | 829 | 651 | 827 | 2 (2/0) | 725 | 101 | 0 | 24,504,144 |
| 230 | `T6` | `Stage2-AK06-Ko83` | `PNP/ClockedFL93GridVerifierCore.lean` | 2,927 | 2,628 | 91 | 553 | 457 | 550 | 3 (3/0) | 472 | 72 | 0 | 19,415,152 |
| 231 | `T6` | `Stage2-AK06-Ko83` | `PNP/ClockedFL93GridCompilerBody.lean` | 3,497 | 3,374 | 50 | 572 | 245 | 566 | 6 (5/1) | 521 | 51 | 0 | 27,337,056 |
| 232 | `T6` | `Stage2-AK06-Ko83` | `PNP/ClockedFL93TapeATMToGridCore.lean` | 3,183 | 2,892 | 124 | 531 | 427 | 530 | 1 (1/0) | 404 | 120 | 0 | 28,388,032 |
| 233 | `T6` | `Stage2-AK06-Ko83` | `PNP/ClockedFL93RuzzoATMGridCore.lean` | 800 | 698 | 33 | 153 | 117 | 152 | 1 (1/0) | 99 | 51 | 0 | 2,619,376 |
| 234 | `T6` | `Stage2-AK06-Ko83` | `PNP/ClockedFL93RuzzoATISPToIPCore.lean` | 2,868 | 2,738 | 66 | 1,311 | 34 | 1,308 | 3 (3/0) | 1,232 | 79 | 0 | 27,316,984 |
| 235 | `T6` | `Stage2-AK06-Ko83` | `PNP/ClockedFL93ATISPToIPTheorem.lean` | 3,231 | 3,076 | 79 | 561 | 24 | 556 | 5 (1/4) | 459 | 102 | 0 | 19,426,312 |
| 236 | `T6` | `Stage2-AK06-Ko83` | `PNP/ClockedFL93PublicCoinIPTheorem.lean` | 3,492 | 3,173 | 108 | 1,140 | 688 | 1,127 | 13 (13/0) | 936 | 190 | 0 | 25,991,056 |
| 237 | `T6` | `Stage2-AK06-Ko83` | `PNP/ClockedCF91BarringtonCompilerCore.lean` | 1,447 | 1,279 | 83 | 176 | 63 | 169 | 7 (0/7) | 130 | 46 | 0 | 3,350,112 |
| 238 | `T6` | `Stage2-AK06-Ko83` | `PNP/ClockedCF91BottleneckToPSpaceCore.lean` | 2,733 | 2,533 | 125 | 628 | 71 | 628 | 0 (0/0) | 486 | 142 | 0 | 10,637,680 |
| 239 | `T6` | `Stage2-AK06-Ko83` | `PNP/ClockedCF91PSpaceEquivTheorem.lean` | 3,492 | 3,258 | 139 | 488 | 27 | 488 | 0 (0/0) | 373 | 112 | 0 | 10,464,104 |
| 240 | `T6` | `Stage2-AK06-Ko83` | `PNP/ClockedBF99ProbabilisticOracleRepair.lean` | 1,097 | 834 | 74 | 287 | 249 | 285 | 2 (1/1) | 160 | 110 | 0 | 2,022,656 |
| 241 | `T6` | `Stage2-AK06-Ko83` | `PNP/ClockedCF91BF99AndKV87SpaceRepair.lean` | 1,390 | 1,110 | 62 | 231 | 184 | 230 | 1 (1/0) | 130 | 92 | 0 | 2,515,720 |
| 242 | `T6` | `Stage2-AK06-Ko83` | `PNP/ClockedClassSoundnessRepairStage2Atlas.lean` | 548 | 370 | 35 | 48 | 41 | 47 | 1 (1/0) | 22 | 26 | 0 | 684,776 |
| 243 | `T6` | `Stage2b-DerandSpace` | `PNP/ClockedDerandCRTYAndLiuPassRepair.lean` | 3,492 | 2,975 | 138 | 684 | 456 | 684 | 0 (0/0) | 412 | 239 | 6 | 9,989,992 |
| 244 | `T6` | `Stage2b-DerandSpace` | `PNP/ClockedSpaceDoronTellAndDPTW25Repair.lean` | 2,292 | 1,927 | 59 | 660 | 463 | 660 | 0 (0/0) | 409 | 202 | 7 | 7,268,872 |
| 245 | `T6` | `Stage2b-DerandSpace` | `PNP/ClockedILW23AvoidAMAndPratt75Repair.lean` | 2,792 | 2,465 | 85 | 386 | 306 | 386 | 0 (0/0) | 201 | 164 | 5 | 7,876,392 |
| 246 | `T6` | `Stage2b-DerandSpace` | `PNP/ClockedPratt75PrimalityRepair.lean` | 1,642 | 1,476 | 63 | 211 | 129 | 211 | 0 (0/0) | 166 | 42 | 3 | 5,109,104 |
| 247 | `T6` | `Stage2b-DerandSpace` | `PNP/ClockedClassSoundnessRepairStage2bAtlas.lean` | 441 | 309 | 5 | 6 | 6 | 6 | 0 (0/0) | 6 | 0 | 0 | 198,512 |
| 248 | `T6` | `Stage2d-ProofV10` | `PNP/ClockedAADK25ProofAnalysisRefutationAndCore.lean` | 2,191 | 1,759 | 96 | 327 | 287 | 319 | 8 (7/1) | 213 | 102 | 0 | 4,088,200 |
| 249 | `T6` | `Stage2d-ProofV10` | `PNP/ClockedAADK25ProofAnalysisReanchor.lean` | 1,559 | 1,258 | 30 | 114 | 107 | 114 | 0 (0/0) | 74 | 34 | 0 | 2,509,360 |
| 250 | `T6` | `Stage2d-ProofV10` | `PNP/NonstandardV10CutFoldingRepair.lean` | 2,830 | 2,295 | 162 | 578 | 462 | 578 | 0 (0/0) | 375 | 188 | 0 | 4,862,120 |
| 251 | `T6` | `Stage2d-ProofV10` | `PNP/ClockedClassSoundnessRepairStage2dAtlas.lean` | 327 | 229 | 2 | 3 | 3 | 3 | 0 (0/0) | 3 | 0 | 0 | 215,848 |
| 252 | `T6` | `Stage2e-Catalytic` | `PNP/ClockedStage2eRefutationsAndCatalyticCore.lean` | 3,271 | 2,780 | 142 | 666 | 520 | 665 | 1 (1/0) | 363 | 273 | 0 | 6,779,472 |
| 253 | `T6` | `Stage2e-Catalytic` | `PNP/ClockedFMST25HammingBlockRepair.lean` | 2,362 | 2,215 | 88 | 614 | 179 | 609 | 5 (0/5) | 485 | 111 | 5 | 8,676,664 |
| 254 | `T6` | `Stage2e-Catalytic` | `PNP/ClockedFMST25LossyCompressionRepair.lean` | 3,436 | 3,211 | 157 | 702 | 141 | 698 | 4 (0/4) | 542 | 149 | 2 | 9,904,200 |
| 255 | `T6` | `Stage2e-Catalytic` | `PNP/ClockedGW02AndGGR13DerandRepair.lean` | 3,418 | 3,077 | 129 | 704 | 286 | 700 | 4 (0/4) | 445 | 241 | 4 | 8,087,568 |
| 256 | `T6` | `Stage2e-Catalytic` | `PNP/ClockedBerman80Chan16KRRRepair.lean` | 1,738 | 1,414 | 92 | 491 | 270 | 491 | 0 (0/0) | 286 | 199 | 4 | 4,207,304 |
| 257 | `T6` | `Stage2e-Catalytic` | `PNP/ClockedClassSoundnessRepairStage2eAtlas.lean` | 277 | 148 | 7 | 7 | 7 | 7 | 0 (0/0) | 7 | 0 | 0 | 328,224 |
| 258 | `T6` | `Stage2fA-Cook74Heller86` | `PNP/ClockedGameInductionAndAlgebrizationIPRepairCore.lean` | 1,586 | 1,372 | 57 | 174 | 113 | 173 | 1 (1/0) | 104 | 70 | 0 | 2,518,728 |
| 259 | `T6` | `Stage2fA-Cook74Heller86` | `PNP/ClockedCook74SpaceTimeTMRepairCore.lean` | 2,759 | 2,437 | 152 | 720 | 280 | 716 | 4 (0/4) | 472 | 233 | 3 | 9,272,992 |
| 260 | `T6` | `Stage2fA-Cook74Heller86` | `PNP/ClockedCook74ReductionBase.lean` | 2,898 | 2,670 | 156 | 816 | 217 | 816 | 0 (0/0) | 616 | 200 | 0 | 18,255,288 |
| 261 | `T6` | `Stage2fA-Cook74Heller86` | `PNP/ClockedCook74ReductionCore.lean` | 2,021 | 1,928 | 47 | 275 | 11 | 275 | 0 (0/0) | 246 | 29 | 0 | 10,859,528 |
| 262 | `T6` | `Stage2fA-Cook74Heller86` | `PNP/ClockedCook74ReductionEvalPhases.lean` | 2,957 | 2,790 | 99 | 886 | 408 | 886 | 0 (0/0) | 649 | 209 | 0 | 15,988,768 |
| 263 | `T6` | `Stage2fA-Cook74Heller86` | `PNP/ClockedCook74PathSystemsCompletenessCore.lean` | 2,676 | 2,575 | 98 | 600 | 4 | 600 | 0 (0/0) | 561 | 39 | 0 | 11,796,272 |
| 264 | `T6` | `Stage2fA-Cook74Heller86` | `PNP/ClockedHeller86OracleCollapseCore.lean` | 3,462 | 3,255 | 103 | 473 | 207 | 462 | 11 (10/1) | 398 | 75 | 0 | 15,305,336 |
| 265 | `T6` | `Stage2fA-Cook74Heller86` | `PNP/ClockedHeller86BPPExpRepairCore.lean` | 3,050 | 2,801 | 131 | 408 | 162 | 408 | 0 (0/0) | 315 | 93 | 0 | 10,897,368 |
| 266 | `T6` | `Stage2fA-Cook74Heller86` | `PNP/ClockedHeller86AndCatalyticSiblingsRepairCore.lean` | 1,740 | 1,452 | 110 | 403 | 203 | 398 | 5 (2/3) | 223 | 168 | 0 | 4,699,536 |
| 267 | `T6` | `Stage2fA-Cook74Heller86` | `PNP/ClockedClassSoundnessRepairStage2fAAtlas.lean` | 323 | 170 | 7 | 7 | 7 | 7 | 0 (0/0) | 7 | 0 | 0 | 228,808 |
| 268 | `T6` | `Stage2fB-OS17IW01` | `PNP/ClockedOS17AndCLORS23PseudodetRepairBase.lean` | 2,165 | 1,795 | 117 | 446 | 301 | 438 | 8 (3/5) | 240 | 182 | 7 | 4,913,136 |
| 269 | `T6` | `Stage2fB-OS17IW01` | `PNP/ClockedOS17AndCLORS23PseudodetRepairCore.lean` | 1,732 | 1,579 | 123 | 460 | 80 | 458 | 2 (2/0) | 350 | 110 | 7 | 7,248,000 |
| 270 | `T6` | `Stage2fB-OS17IW01` | `PNP/ClockedCT21CTW23TargetedDerandRepairCore.lean` | 2,997 | 2,618 | 89 | 602 | 470 | 600 | 2 (1/1) | 299 | 258 | 5 | 6,452,248 |
| 271 | `T6` | `Stage2fB-OS17IW01` | `PNP/ClockedIW01BFNWUniformSubexpRepairCore.lean` | 1,749 | 1,518 | 87 | 332 | 137 | 330 | 2 (2/0) | 223 | 100 | 9 | 5,363,384 |
| 272 | `T6` | `Stage2fB-OS17IW01` | `PNP/ClockedClassSoundnessRepairStage2fBAtlas.lean` | 617 | 488 | 5 | 5 | 5 | 5 | 0 (0/0) | 5 | 0 | 0 | 271,496 |
| 273 | `T6` | `Stage2g-Lee02PolyMethod` | `PNP/ClockedLee02CFGParsingAndBMMRepairCore.lean` | 3,482 | 3,112 | 152 | 837 | 424 | 836 | 1 (1/0) | 636 | 187 | 4 | 11,815,128 |
| 274 | `T6` | `Stage2g-Lee02PolyMethod` | `PNP/ClockedAllender87PPrintableAndPRGRepairCore.lean` | 2,846 | 2,447 | 158 | 467 | 244 | 462 | 5 (3/2) | 307 | 148 | 8 | 5,050,856 |
| 275 | `T6` | `Stage2g-Lee02PolyMethod` | `PNP/ClockedWilliamsPolyMethodAndONPRepairCore.lean` | 687 | 490 | 26 | 54 | 48 | 54 | 0 (0/0) | 33 | 18 | 1 | 429,560 |
| 276 | `T6` | `Stage2g-Lee02PolyMethod` | `PNP/ClockedClassSoundnessRepairStage2gAtlas.lean` | 309 | 194 | 7 | 7 | 7 | 7 | 0 (0/0) | 7 | 0 | 0 | 331,656 |
| 277 | `T6` | `Stage2h-KST92ParallelKt` | `PNP/ClockedKST92GapPBasisBase.lean` | 1,530 | 1,280 | 107 | 292 | 253 | 292 | 0 (0/0) | 215 | 77 | 0 | 4,029,008 |
| 278 | `T6` | `Stage2h-KST92ParallelKt` | `PNP/ClockedKST92GapPBasisAndRefutationRepairCore.lean` | 3,250 | 2,915 | 165 | 460 | 128 | 457 | 3 (1/2) | 331 | 123 | 0 | 7,186,040 |
| 279 | `T6` | `Stage2h-KST92ParallelKt` | `PNP/ClockedParallelKtAndSNARGRepairCore.lean` | 1,903 | 1,642 | 105 | 362 | 196 | 362 | 0 (0/0) | 204 | 140 | 0 | 3,625,936 |
| 280 | `T6` | `Stage2h-KST92ParallelKt` | `PNP/ClockedBGH90AndPichCountingRepairCore.lean` | 2,032 | 1,679 | 120 | 726 | 355 | 716 | 10 (6/4) | 425 | 260 | 0 | 5,761,856 |
| 281 | `T6` | `Stage2h-KST92ParallelKt` | `PNP/ClockedClassSoundnessRepairStage2hAtlas.lean` | 361 | 255 | 7 | 7 | 7 | 7 | 0 (0/0) | 7 | 0 | 0 | 247,520 |
| 282 | `T6` | `Stage2i-ResXorSETH` | `PNP/ClockedResXorSETHRepairCore.lean` | 1,889 | 1,576 | 92 | 276 | 157 | 276 | 0 (0/0) | 196 | 74 | 0 | 2,923,376 |
| 283 | `T6` | `Stage2i-ResXorSETH` | `PNP/ClockedClassSoundnessRepairStage2iAtlas.lean` | 315 | 182 | 7 | 9 | 9 | 9 | 0 (0/0) | 8 | 1 | 0 | 275,536 |
| 284 | `T6` | `Stage2j-SymVNP` | `PNP/ClockedSymVNPRepairCore.lean` | 1,484 | 1,231 | 106 | 630 | 336 | 615 | 15 (6/9) | 453 | 144 | 2 | 6,479,728 |
| 285 | `T6` | `Stage2j-SymVNP` | `PNP/ClockedClassSoundnessRepairStage2jAtlas.lean` | 240 | 124 | 6 | 6 | 6 | 6 | 0 (0/0) | 6 | 0 | 0 | 243,024 |
|  | **Total** | **66 clusters/stages** | **285 tracked modules** | **612,568** | **542,074** | **22,267** | **94,875** | **57,779** | **93,645** | **1,230 (936/294)** | **69,626** | **23,465** | **130/285 zero (1,254)** | **1,827,031,928** |

---

## 3. Complete One-to-One Claim-to-Declaration Map for `main.tex`

Every Lean declaration cited in `main.tex` is verified verbatim against the tracked Git tree at `c05b0231ed621943136586f1493efe8263a1854a`: **594** declarations across the **285** newly audited modules (covering **195** directly cited new module names) plus **22** pre-existing tracked repository modules, machine carriers, and audit entry points.

### 3.1 Track 1 --- Non-Monotone Boolean Circuits, Switching, Medium Fan-In, and Comparator Lower Bounds (137 cited declarations)

| Cluster / Stage | Tracked File | Declaration Identifier | Kind | Line |
|---|---|---|---|---:|
| `Rossman19` | `PNP/Rossman19CriticalityDTSizeCore.lean` | `rossman19_prop13_dtSize_bound` | `theorem` | `L827` |
| `Rossman19` | `PNP/Rossman19CriticalityDTSizeCore.lean` | `rossman19_theorem2_dtSize_bound` | `theorem` | `L1102` |
| `Rossman19` | `PNP/Rossman19CriticalityDTSizeCore.lean` | `rossman19_theorem14_parity_correlation` | `theorem` | `L1392` |
| `Rossman19` | `PNP/Rossman19CriticalityCore.lean` | `rossman19_theorem14_fourier_tail_sharp` | `theorem` | `L2436` |
| `Rossman19` | `PNP/Rossman19CriticalityCore.lean` | `rossman19_theorem14_fourier_tail_lmn` | `theorem` | `L2521` |
| `Rossman19` | `PNP/Rossman19CriticalityCore.lean` | `rossman19_thm14_lmn_printed_bound_refutation` | `theorem` | `L2533` |
| `Rossman19` | `PNP/Rossman19CriticalityCore.lean` | `lemma12_unguarded_counterexample` | `theorem` | `L1900` |
| `Rossman19` | `PNP/Rossman19CriticalityCore.lean` | `rossman19_prop15_point_mass_refutation` | `theorem` | `L3060` |
| `Rossman19` | `PNP/Rossman19CriticalityCore.lean` | `rossman19_prop15_repaired` | `theorem` | `L2785` |
| `Rossman19` | `PNP/Rossman19SizeDNFSwitchingAndAvgSensCore.lean` | `rossman19_lemma17_size_dnf_switching` | `theorem` | `L1952` |
| `Rossman19` | `PNP/Rossman19SizeDNFSwitchingAndAvgSensCore.lean` | `rossman19_cor18_size_dnf_criticality` | `theorem` | `L2161` |
| `Rossman19` | `PNP/Rossman19SizeDNFSwitchingAndAvgSensCore.lean` | `rossman19_theorem31_dnf_avgSens` | `theorem` | `L2615` |
| `Rossman19` | `PNP/Rossman19SizeDNFSwitchingAndAvgSensCore.lean` | `rossman19_theorem31_sharpness_witness` | `theorem` | `L2932` |
| `Rossman19` | `PNP/Rossman19CanonicalTreeUnpackCore.lean` | `rossman19_lemma26_serial_unpack` | `theorem` | `L1734` |
| `Rossman19` | `PNP/Rossman19CanonicalTreeUnpackCore.lean` | `rossman19_lemma24_unpack` | `theorem` | `L1744` |
| `Rossman19` | `PNP/Rossman19RegularFormulaCriticalityTheorem.lean` | `rossman19_prop27_serial_switching` | `theorem` | `L1576` |
| `Rossman19` | `PNP/Rossman19RegularFormulaCriticalityTheorem.lean` | `rossman19_prop25_depth_d_switching` | `theorem` | `L1867` |
| `Rossman19` | `PNP/Rossman19RegularFormulaCriticalityTheorem.lean` | `rossman19_theorem3_regular_formula_criticality` | `theorem` | `L2915` |
| `Rossman19` | `PNP/Rossman19RegularFormulaCriticalityTheorem.lean` | `deMorganAC0_criticality_bound` | `theorem` | `L3273` |
| `Rossman19` | `PNP/RegularFormulaCriticalityRossman19Atlas.lean` | `ac0Circuit_criticality_bound` | `theorem` | `L279` |
| `Rossman19` | `PNP/Rossman19RegularFormulaCriticalityTheorem.lean` | `rossman19_sec9_monotonicity_refutation` | `theorem` | `L3297` |
| `BM25` | `PNP/BM25ProperLiftingComparisonCore.lean` | `bm25_thm12_rcb_le_rb` | `theorem` | `L1463` |
| `BM25` | `PNP/BM25ProperLiftingComparisonCore.lean` | `bm25_cor13_rcb_upper_bound` | `theorem` | `L1553` |
| `BM25` | `PNP/BM25ProperLiftingComparisonCore.lean` | `bm25_lemma10_sunflower_robust_clique` | `theorem` | `L1647` |
| `BM25` | `PNP/BM25RobustCliqueSunflowerApproximationCore.lean` | `bm25_thm3_dist_clique_lb` | `theorem` | `L2006` |
| `BM25` | `PNP/BM25RobustCliqueSunflowerApproximationCore.lean` | `bm25_thm3_gap_clique_lb` | `theorem` | `L2153` |
| `BM25` | `PNP/BM25RobustCliqueSunflowerApproximationCore.lean` | `bm25_cor5_clique_exp_sqrt_lb` | `theorem` | `L2202` |
| `BM25` | `PNP/BM25RobustCliqueSunflowerApproximationCore.lean` | `bm25_g_n_half_superpoly_lb` | `theorem` | `L2437` |
| `BM25` | `PNP/BM25MonotoneCliqueGapUpperBoundCore.lean` | `bm25_thm4_repaired_upper_bound` | `theorem` | `L2205` |
| `BM25` | `PNP/BM25MonotoneCliqueGapUpperBoundCore.lean` | `bm25_g_n_half_poly_ub` | `theorem` | `L2377` |
| `BM25` | `PNP/BM25MonotoneCliqueGapUpperBoundCore.lean` | `bm25_thm4_printed_half_exponent_refutation` | `theorem` | `L1230` |
| `BM25` | `PNP/BM25MonotoneCliqueGapUpperBoundCore.lean` | `bm25_lemma30_equality_refutation` | `theorem` | `L1096` |
| `BM25` | `PNP/MonotoneCliqueApproximationDichotomyAtlas.lean` | `bm25_monotone_clique_approximation_dichotomy` | `theorem` | `L127` |
| `AGGM25` | `PNP/AGGM25LocalCouplingCore.lean` | `aggm25_lemma9_coupling_tv_le` | `theorem` | `L656` |
| `AGGM25` | `PNP/AGGM25LocalCouplingCore.lean` | `aggm25_lemma9_printed_sign_bug_refutation` | `theorem` | `L493` |
| `AGGM25` | `PNP/AGGM25LocalCouplingCore.lean` | `aggm25_thm3_local_coupling_fools_decision_list` | `theorem` | `L2524` |
| `AGGM25` | `PNP/AGGM25LocalCouplingCore.lean` | `aggm25_thm3_local_coupling_fools_dnf` | `theorem` | `L2600` |
| `AGGM25` | `PNP/AGGM25LocalCouplingCore.lean` | `aggm25_thm3_local_coupling_fools_cnf` | `theorem` | `L2622` |
| `AGGM25` | `PNP/AGGM25RandomDNFRefutationCore.lean` | `aggm25_thm1_parametric` | `theorem` | `L3052` |
| `AGGM25` | `PNP/AGGM25RandomDNFRefutationCore.lean` | `aggm25_thm1_gln_refutation_dnf` | `theorem` | `L3229` |
| `AGGM25` | `PNP/AGGM25MonotoneCircuitSeparations.lean` | `aggm25_thm14_w_xor_tradeoff` | `theorem` | `L2688` |
| `AGGM25` | `PNP/AGGM25MonotoneCircuitSeparations.lean` | `aggm25_thm1_monotone_circuit_witness` | `theorem` | `L2938` |
| `AGGM25` | `PNP/AGGM25LocalCouplingSeparations.lean` | `aggm25_thm16_surj_indep_and_depth3` | `theorem` | `L1220` |
| `AGGM25` | `PNP/AGGM25LocalCouplingSeparations.lean` | `aggm25_thm19_semicoupling_fails_dnf` | `theorem` | `L3361` |
| `AGGM25` | `PNP/AGGM25LocalCouplingSeparations.lean` | `aggm25_lemma18_l895_refutation` | `theorem` | `L1782` |
| `Kumar23` | `PNP/Kumar23GC0AndLTFBalanceCore.lean` | `tc0BoundedBalance_subseteq_gc0` | `theorem` | `L2786` |
| `Kumar23` | `PNP/Kumar23GC0AndLTFBalanceCore.lean` | `kumar_odd_cutoff_counterexample` | `theorem` | `L371` |
| `Kumar23` | `PNP/Kumar23SingleSwitchingBase.lean` | `kumar23_single_switching_subset` | `theorem` | `L2589` |
| `Kumar23` | `PNP/Kumar23MultiSwitchingAndDepthCollapseCore.lean` | `kumar23_multi_switching_subset` | `theorem` | `L942` |
| `Kumar23` | `PNP/Kumar23MultiSwitchingAndDepthCollapseCore.lean` | `kumar23_thm31_depth_collapse` | `theorem` | `L1629` |
| `Kumar23` | `PNP/Kumar23MultiSwitchingAndDepthCollapseCore.lean` | `kumar23_cor32_layered_collapse` | `theorem` | `L2008` |
| `Kumar23` | `PNP/Kumar23ParityCorrelationAndTightnessTheorem.lean` | `kumar23_thm33_parity_correlation` | `theorem` | `L139` |
| `Kumar23` | `PNP/Kumar23ParityCorrelationAndTightnessTheorem.lean` | `kumar23_cor34_parity_size_lb` | `theorem` | `L222` |
| `Kumar23` | `PNP/Kumar23BlockParityTightnessCore.lean` | `kumar23_thm54_general` | `theorem` | `L1302` |
| `Kumar23` | `PNP/Kumar23BlockParityTightnessCore.lean` | `kumar23_thm55_blockParity` | `theorem` | `L1013` |
| `Kumar23` | `PNP/Kumar23ParityCorrelationAndTightnessTheorem.lean` | `kumar23_thm52_switching_tightness` | `theorem` | `L614` |
| `Kumar23` | `PNP/Kumar23ParityCorrelationAndTightnessTheorem.lean` | `kumar23_thm52_printed_bound_refuted` | `theorem` | `L728` |
| `Kumar23` | `PNP/Kumar23FourierSpectrumCore.lean` | `kumar23_thm47_esft` | `theorem` | `L365` |
| `Kumar23` | `PNP/Kumar23FourierSpectrumCore.lean` | `kumar23_thm47_L1` | `theorem` | `L397` |
| `Kumar23` | `PNP/Kumar23FourierSpectrumCore.lean` | `kumar23_thm50_gc0` | `theorem` | `L482` |
| `DKP23` | `PNP/DKP23KComparatorNetAndAccessCore.lean` | `dkp23_lemma3_access_stability` | `theorem` | `L1493` |
| `DKP23` | `PNP/DKP23KComparatorNetAndAccessCore.lean` | `dkp23_theorem4_general_arity_lb` | `theorem` | `L1756` |
| `DKP23` | `PNP/DKP23KComparatorNetAndAccessCore.lean` | `dkp23_prop7_depth_le_two_eq_n` | `theorem` | `L2166` |
| `DKP23` | `PNP/DKP23Depth3CubesAndExactArityCore.lean` | `dkp23_depth3_upper_bound` | `theorem` | `L790` |
| `DKP23` | `PNP/DKP23Depth3CubesAndExactArityCore.lean` | `dkp23_depth3_lower_bound` | `theorem` | `L2861` |
| `DKP23` | `PNP/DKP23Depth3CubesAndExactArityCore.lean` | `dkp23_theorem8_depth3_exact` | `theorem` | `L3067` |
| `DKP23` | `PNP/DKP23Depth4CubeUpperAndSecondCubesCore.lean` | `dkp24_lemma15_depth4_upper_bound` | `theorem` | `L957` |
| `DKP23` | `PNP/DKP23Depth4CubeUpperAndSecondCubesCore.lean` | `dkp23_lemma12_hoeffding_substacks` | `theorem` | `L1744` |
| `DKP23` | `PNP/DKP23Depth4CubeUpperAndSecondCubesCore.lean` | `dkp23_theorem11_depth4_tight` | `theorem` | `L3185` |
| `DKP23` | `PNP/DKP23Depth4CubeUpperAndSecondCubesCore.lean` | `naive_threshold_8e6_union_bound_fails` | `theorem` | `L1540` |
| `DKP23` | `PNP/DKP23ConstantDepthSortingAtlas.lean` | `amano18_maj7_spec` | `theorem` | `L304` |
| `DKP23` | `PNP/DKP23ConstantDepthSortingAtlas.lean` | `dkp23_vs_monoThreshold_and_aks83_separation` | `theorem` | `L335` |
| `LRT22` | `PNP/LRT22EntropyAndInfoTheoryCore.lean` | `binEntropy_half_sub_le` | `theorem` | `L316` |
| `LRT22` | `PNP/LRT22CompositionAndPartialHWCore.lean` | `lemma11_varDeg_eq` | `theorem` | `L497` |
| `LRT22` | `PNP/LRT22CompositionAndPartialHWCore.lean` | `lemma26_partial_hw_condEntropy_le` | `theorem` | `L967` |
| `LRT22` | `PNP/LRT22CompositionAndPartialHWCore.lean` | `thm24_hw_compComplexity_lb` | `theorem` | `L1308` |
| `LRT22` | `PNP/LRT22MajorityCompositionAndBPTheorem.lean` | `lrt22_theorem28_maj_composition_lb` | `theorem` | `L863` |
| `LRT22` | `PNP/LRT22MajorityCompositionAndBPTheorem.lean` | `lrt22_theorem1_maj_subpoly_lb` | `theorem` | `L1018` |
| `LRT22` | `PNP/LRT22MajorityCompositionAndBPTheorem.lean` | `maj_compComplexity_ub` | `theorem` | `L1157` |
| `LRT22` | `PNP/LRT22MajorityCompositionAndBPTheorem.lean` | `lrt22_theorem3_bounded_width_bp_length_lb` | `theorem` | `L1865` |
| `GPPST24` | `PNP/GPPST24LocalEnumAndMajorityLBTheorem.lean` | `gppst24_theorem4_local_enum_3` | `theorem` | `L1541` |
| `GPPST24` | `PNP/GPPST24LocalEnumAndMajorityLBTheorem.lean` | `card_alphaMinimal_le_thm4` | `theorem` | `L1668` |
| `GPPST24` | `PNP/GPPST24LocalEnumAndMajorityLBTheorem.lean` | `gppst24_proposition3_sigma3_cover` | `theorem` | `L1739` |
| `GPPST24` | `PNP/GPPST24LocalEnumAndMajorityLBTheorem.lean` | `gppst24_corollary5_maj_sigma3_3_lb` | `theorem` | `L2045` |
| `GPPST24` | `PNP/GPPST24LocalEnumAndMajorityLBTheorem.lean` | `gppst24_turan_RPlus_three_bound` | `theorem` | `L2133` |
| `GPPST24` | `PNP/GPPST24LocalEnumMajorityAtlas.lean` | `gppst24_vs_allender89_maj_contrast` | `theorem` | `L219` |
| `CGJWX16` | `PNP/CGJWXAC0Mod2MomentMatchingCore.lean` | `cgjwx_moment_matching_sample_bound` | `theorem` | `L637` |
| `CGJWX16` | `PNP/CGJWXAC0Mod2MomentMatchingCore.lean` | `subspace_codim_trim_spec` | `theorem` | `L1351` |
| `CGJWX16` | `PNP/CGJWXDepth4IPLowerBoundTheorem.lean` | `cgjwx_thm3_depth4_ac0_mod2_ip_lb` | `theorem` | `L1526` |
| `CGJWX16` | `PNP/CGJWXBentDeterministicRestrTheorem.lean` | `cgjwx_lemA1_bent_nonconstant_on_linear_subspace` | `theorem` | `L256` |
| `CGJWX16` | `PNP/CGJWXBentDeterministicRestrTheorem.lean` | `cgjwx_thm31_34_arbitrary_depth_bent_lb` | `theorem` | `L1787` |
| `CGJWX16` | `PNP/CGJWXBentDeterministicRestrTheorem.lean` | `cgjwx_thm31_ip_lb` | `theorem` | `L1895` |
| `GKR12` | `PNP/DeMorganGeneralizedKhrapchenkoCore.lean` | `ns_p_sq_sub_le` | `theorem` | `L1026` |
| `GKR12` | `PNP/DeMorganNoiseStabilityFourierTheorem.lean` | `cor84_avgSensitivity_le_minLeafSize` | `theorem` | `L861` |
| `GKR12` | `PNP/DeMorganNoiseStabilityFourierTheorem.lean` | `thm14_fourier_concentration_repaired` | `theorem` | `L969` |
| `GKR12` | `PNP/DeMorganNoiseStabilityFourierTheorem.lean` | `cor81_l2_approx_poly` | `theorem` | `L1454` |
| `GKR12` | `PNP/DeMorganNoiseStabilityFourierTheorem.lean` | `rev1_literal_thm14_parity2_counterexample` | `theorem` | `L1052` |
| `GKR12` | `PNP/DeMorganAdversarySpectrumBridge.lean` | `lemma52_Hp_sq_le_adv` | `theorem` | `L1048` |
| `GKR12` | `PNP/DeMorganAdversarySpectrumBridge.lean` | `thm14_fourier_concentration_of_adv` | `theorem` | `L1395` |
| `DINUR23` | `PNP/Dinur23HellingerAndMissingElementCore.lean` | `prop12_pub_cost_lb_const_err` | `theorem` | `L3306` |
| `DINUR23` | `PNP/Dinur23HellingerAndMissingElementCore.lean` | `prop13_pub_cost_lb_near_half` | `theorem` | `L3425` |
| `DINUR23` | `PNP/Dinur23RandomQueryBPLowerBounds.lean` | `prop14_me_from_rqbp` | `theorem` | `L2548` |
| `DINUR23` | `PNP/Dinur23RandomQueryBPLowerBounds.lean` | `thm2_rqbp_time_space_lb` | `theorem` | `L3116` |
| `DINUR23` | `PNP/Dinur23RandomQueryBPLowerBounds.lean` | `thm3_majority_time_space_lb` | `theorem` | `L3388` |
| `RAZGON17` | `PNP/PartialMatchingWidthCore.lean` | `theorem1_completeTernary_witnessing` | `theorem` | `L3122` |
| `RAZGON17` | `PNP/PartialMatchingWidthCore.lean` | `theorem2_bounded_tw_partialMatchingWidth` | `theorem` | `L3359` |
| `RAZGON17` | `PNP/SolutionCountingDecisionTreeCore.lean` | `theorem6_scdt_weight_le_alphaU` | `theorem` | `L1342` |
| `RAZGON17` | `PNP/SolutionCountingDecisionTreeCore.lean` | `theorem4_solution_counting_bound` | `theorem` | `L1710` |
| `RAZGON17` | `PNP/BoundedTreewidthNROBPLowerBoundTheorem.lean` | `prop1_uniformOneNBP_path_vars_eq` | `theorem` | `L894` |
| `RAZGON17` | `PNP/BoundedTreewidthNROBPLowerBoundTheorem.lean` | `lemma8_multi_bottleneck_trace` | `theorem` | `L1680` |
| `RAZGON17` | `PNP/BoundedTreewidthNROBPLowerBoundTheorem.lean` | `theorem3_bounded_tw_nrobp_lower_bound` | `theorem` | `L2073` |
| `RAZGON17` | `PNP/BoundedTreewidthNROBPLowerBoundTheorem.lean` | `exists_bounded_tw_class_hard_for_nrobp` | `theorem` | `L2178` |
| `GR20` | `PNP/GR20ComparatorCircuitLowerBoundsCore.lean` | `SeqCompCircuit` | `structure` | `L370` |
| `GR20` | `PNP/GR20ComparatorCircuitLowerBoundsCore.lean` | `proposition4_remove_useless_gates` | `theorem` | `L1139` |
| `GR20` | `PNP/GR20ComparatorCircuitLowerBoundsCore.lean` | `gr20E1_naive_corrupts_witness` | `theorem` | `L1007` |
| `GR20` | `PNP/GR20ComparatorCircuitLowerBoundsCore.lean` | `gr20E1_missing_outWire_witness` | `theorem` | `L1016` |
| `GR20` | `PNP/GR20ComparatorCircuitLowerBoundsCore.lean` | `theorem2_useful_gates_le_choose` | `theorem` | `L1450` |
| `GR20` | `PNP/GR20ComparatorCircuitLowerBoundsCore.lean` | `bubblesortCircuit_allUseful` | `theorem` | `L1727` |
| `GR20` | `PNP/GR20NechiporukLowerBoundsAndModelsCore.lean` | `theorem1_compCircuit_real_lb` | `theorem` | `L843` |
| `GR20` | `PNP/GR20NechiporukLowerBoundsAndModelsCore.lean` | `isa_comparator_lb` | `theorem` | `L1023` |
| `GR20` | `PNP/GR20NechiporukLowerBoundsAndModelsCore.lean` | `parity_formula_vs_comparator_separation` | `theorem` | `L1600` |
| `HR15` | `PNP/HR15MediumFanInCore.lean` | `MedFanInCircuit` | `structure` | `L107` |
| `HR15` | `PNP/HR15MediumFanInCore.lean` | `hr15_prop4_depth2_simulation` | `theorem` | `L694` |
| `HR15` | `PNP/HR15MediumFanInCore.lean` | `hr15_prop5_ptr_circuit_ub` | `theorem` | `L1725` |
| `HR15` | `PNP/HR15MediumFanInCore.lean` | `hr15_b2Circuit_embedding` | `theorem` | `L2086` |
| `HR15` | `PNP/HR15Depth2AndFormulaLBTheorem.lean` | `hr15_claim3_falsify_ell_128` | `theorem` | `L1167` |
| `HR15` | `PNP/HR15Depth2AndFormulaLBTheorem.lean` | `hr15_claim3_repaired_4096` | `theorem` | `L1409` |
| `HR15` | `PNP/HR15Depth2AndFormulaLBTheorem.lean` | `hr15_theorem3_formula_nechiporuk_lb` | `theorem` | `L760` |
| `HR15` | `PNP/HR15Depth2AndFormulaLBTheorem.lean` | `hr15_theorem2_depth2_ptr_lb` | `theorem` | `L1527` |
| `HR15` | `PNP/HR15Depth2AndFormulaLBTheorem.lean` | `hr15_exponential_depth2_vs_general_separation` | `theorem` | `L1643` |
| `HR15` | `PNP/HR15MediumFanInNOFTheorem.lean` | `hr15_lemma6_repaired_two_phase` | `theorem` | `L763` |
| `HR15` | `PNP/HR15MediumFanInNOFTheorem.lean` | `medFanInCircuit_to_nofProtocol` | `theorem` | `L1093` |
| `HR15` | `PNP/HR15MediumFanInNOFTheorem.lean` | `hr15_theorem1_gip_circuit_lb` | `theorem` | `L1932` |
| `HR15` | `PNP/HR15CrossModelBridgesTheorem.lean` | `hr15_prop7_valiant_b2_depth_bridge` | `theorem` | `L911` |
| `HR15` | `PNP/HR15CrossModelBridgesTheorem.lean` | `hr15_prop8_oblivious_bp_timespace_lb` | `theorem` | `L1322` |
| `HR15` | `PNP/HR15CrossModelBridgesTheorem.lean` | `hr15_prop9_depth3_ac0_simulation` | `theorem` | `L1551` |
| `HR15` | `PNP/HR15CrossModelBridgesTheorem.lean` | `hr15_prop10_f2_variety_extractor_bridge` | `theorem` | `L1813` |

### 3.2 Track 2 --- Algebraic Circuits, Uniform Depth-3 PIT, Tensor Rank, and Algebraic Proof Barriers (103 cited declarations)

| Cluster / Stage | Tracked File | Declaration Identifier | Kind | Line |
|---|---|---|---|---:|
| `KST16` | `PNP/KST16ComposedNWPolynomialCore.lean` | `kstPolyFamily_inVNP` | `theorem` | `L2914` |
| `KST16` | `PNP/KST16ComposedNWPolynomialCore.lean` | `kst16_theorem5_sspDim_lb` | `theorem` | `L3295` |
| `KST16` | `PNP/KST16ComposedNWPolynomialCore.lean` | `bertrand_ceil_overshoot_counterexample` | `theorem` | `L155` |
| `KST16` | `PNP/KST16ShiftedPartialsAndPruningCore.lean` | `kst16_lemma6_and_cor7_affine_pruning` | `theorem` | `L1600` |
| `KST16` | `PNP/KST16ShiftedPartialsAndPruningCore.lean` | `kst16_prop19_cone_intersection` | `theorem` | `L1825` |
| `KST16` | `PNP/KST16ShiftedPartialsAndPruningCore.lean` | `lemma21_zero_factor_counterexample` | `theorem` | `L229` |
| `KST16` | `PNP/KST16ShiftedPartialsAndPruningCore.lean` | `obs9_lemma22_small_blocks_counterexample` | `theorem` | `L810` |
| `KST16` | `PNP/KST16AlmostCubicAndHighDegLBTheorem.lean` | `kst16_theorem1_vnp_almost_cubic_package` | `theorem` | `L722` |
| `KST16` | `PNP/KST16AlmostCubicAndHighDegLBTheorem.lean` | `kst16_theorem2_symmetric_circuit_lb_anyField` | `theorem` | `L814` |
| `KST16` | `PNP/KST16AlmostCubicAndHighDegLBTheorem.lean` | `kst16_theorem3_high_deg_homog_depth3_lb` | `theorem` | `L2303` |
| `KST16` | `PNP/KST16AlmostCubicAndHighDegLBTheorem.lean` | `claim25_closed_ball_overshoot_counterexample` | `theorem` | `L1559` |
| `CH23` | `PNP/CH23NonCommWeightedChainRuleCore.lean` | `lemma11_homogNCCircuit_firstDeriv` | `theorem` | `L3254` |
| `CH23` | `PNP/CH23NonCommWeightedChainRuleCore.lean` | `claim12_zero_weight_chain_rule_counterexample` | `theorem` | `L1769` |
| `CH23` | `PNP/CH23BivariateAndMultivarCircuitLBCore.lean` | `thm1_bivariate_homogNCCircuit_lb` | `theorem` | `L2178` |
| `CH23` | `PNP/CH23BivariateAndMultivarCircuitLBCore.lean` | `thm2_multivar_homogNCCircuit_lb` | `theorem` | `L3224` |
| `CH23` | `PNP/CH23OrderedSetSplittingAndKaratsubaTheorem.lean` | `thm3_central_orderedSymPoly_homogNCCircuit_lb` | `theorem` | `L725` |
| `CH23` | `PNP/CH23OrderedSetSplittingAndKaratsubaTheorem.lean` | `prop4b_karatsuba_char2_ub` | `theorem` | `L2292` |
| `CH23` | `PNP/CH23OrderedSetSplittingAndKaratsubaTheorem.lean` | `prop4b_karatsuba_separates_homog_centrally` | `theorem` | `L2303` |
| `CH23` | `PNP/CH23OrderedSetSplittingAndKaratsubaTheorem.lean` | `prop4b_vandermonde_nonscalar_ub` | `theorem` | `L2766` |
| `KS15` | `PNP/KS15MultiKicHardPolyCore.lean` | `IsMultiKicSPS` | `def` | `L164` |
| `KS15` | `PNP/KS15MultiKicHardPolyCore.lean` | `ks15_lemma4_evalDim_mul` | `theorem` | `L346` |
| `KS15` | `PNP/KS15MultiKicHardPolyCore.lean` | `ks15_lemma5_evalDim_hardPoly_infinite` | `theorem` | `L2182` |
| `KS15` | `PNP/KS15MultiKicHardPolyCore.lean` | `ks15_e1_zmod2_counterexample` | `theorem` | `L2198` |
| `KS15` | `PNP/KS15MultiKicDepth3LowerBound.lean` | `ks15_lemma11_term_evalDim_bound` | `theorem` | `L681` |
| `KS15` | `PNP/KS15MultiKicDepth3LowerBound.lean` | `ks15_thm2_multiKic_depth3_exp_lb` | `theorem` | `L1600` |
| `KS15` | `PNP/KS15MultiKicDepth3LowerBound.lean` | `ks15_catch1_k1_counterexample` | `theorem` | `L633` |
| `KS22` | `PNP/KS22NWSetMultilinearCore.lean` | `binarize_spec` | `theorem` | `L2884` |
| `KS22` | `PNP/KS22ClubbingAndBinomialCore.lean` | `ks22_claim11_clubbed_weight_concentration` | `theorem` | `L2076` |
| `KS22` | `PNP/KS22SetMultilinearFormulaLBTheorem.lean` | `ks22_nw_boundedDepth_treeDAG_circuit_lb` | `theorem` | `L1166` |
| `KS22` | `PNP/KS22SetMultilinearFormulaLBTheorem.lean` | `ks22_nw_unbounded_setMultilin_formula_lb` | `theorem` | `L2593` |
| `KS22` | `PNP/KS22SetMultilinearFormulaLBTheorem.lean` | `ks22_nw_unbounded_treeDAG_circuit_lb` | `theorem` | `L2607` |
| `KS22` | `PNP/KS22SetMultilinearFormulaLBTheorem.lean` | `ks22_erratum_e1_odd_degree_counterexample` | `theorem` | `L2625` |
| `KS22` | `PNP/KS22SetMultilinearFormulaLBTheorem.lean` | `ks22_erratum_e2_delta1_counterexample` | `theorem` | `L2639` |
| `KOS19` | `PNP/KOS19EdgeFrontierQuotientCore.lean` | `kos19_lemma41_val_decomp` | `theorem` | `L1393` |
| `KOS19` | `PNP/KOS19EdgeFrontierQuotientCore.lean` | `kos19_lemma41_quot_decomp` | `theorem` | `L1750` |
| `KOS19` | `PNP/KOS19EdgeFrontierQuotientCore.lean` | `kos19_erratum_e5_t2_m1_counterexample` | `theorem` | `L2241` |
| `KOS19` | `PNP/KOS19RightHeavyMultiKicBalanceCore.lean` | `kos19_theorem51_balance` | `theorem` | `L2439` |
| `KOS19` | `PNP/KOS19DepthDeltaReductionCore.lean` | `kos19_theorem18_depth_delta_reduction` | `theorem` | `L2413` |
| `KOS19` | `PNP/KOS19DepthDeltaReductionCore.lean` | `kos19_theorem17_depth4_reduction` | `theorem` | `L2594` |
| `KOS19` | `PNP/KOS19DepthDeltaReductionCore.lean` | `kos19_corollary19_multilin_lb` | `theorem` | `L2851` |
| `CKV24` | `PNP/CKV24RegularDetNormalFormAndWidthCore.lean` | `ckv24_thm3_1_rdc1_width_s_sub_1` | `theorem` | `L1748` |
| `CKV24` | `PNP/CKV24RegularDetNormalFormAndWidthCore.lean` | `ckv24_thm3_1_of_rank_sub_one` | `theorem` | `L2350` |
| `CKV24` | `PNP/CKV24DetToHomogABPTheorem.lean` | `ckv24_obs4_5_sharpness_witness` | `theorem` | `L172` |
| `CKV24` | `PNP/CKV24DetToHomogABPTheorem.lean` | `ckv24_cor4_4_const_rank_ge_s_sub_d` | `theorem` | `L460` |
| `CKV24` | `PNP/CKV24DetToHomogABPTheorem.lean` | `ckv24_thm5_6_r_regular_dc_to_habp` | `theorem` | `L2387` |
| `CKV24` | `PNP/CKV24DetToHomogABPTheorem.lean` | `ckv24_thm4_1_dc_to_habp` | `theorem` | `L2522` |
| `CKV24` | `PNP/CKV24DetToHomogABPTheorem.lean` | `ckv24_polyDetComp_subset_inVBP` | `theorem` | `L2577` |
| `FMT21` | `PNP/FMT21FormulaBalanceAndFixingCore.lean` | `fmt21_thm3_6_fixing_shrinkage` | `theorem` | `L2848` |
| `FMT21` | `PNP/FMT21HidingProjectionBase.lean` | `fmt21_thm4_5_hiding_shrinkage` | `theorem` | `L1265` |
| `FMT21` | `PNP/FMT21HidingProjectionBase.lean` | `fmt21_lemma5_3_join_hiding` | `theorem` | `L1657` |
| `FMT21` | `PNP/FMT21HidingProjectionShrinkageCore.lean` | `fmt21_krw_thm7_1_m4` | `theorem` | `L2264` |
| `FMT21` | `PNP/FMT21AC0CubicFormulaLBTheorem.lean` | `fmt21_thm7_6_ac0_cubic_formula_lb` | `theorem` | `L1994` |
| `FMT21` | `PNP/FMT21AC0CubicFormulaLBTheorem.lean` | `fmt21_remark7_8_cubic_ceiling` | `theorem` | `L2013` |
| `FMT21` | `PNP/FMT21AC0CubicFormulaLBTheorem.lean` | `fmt21_thm7_9_general_andreev` | `theorem` | `L2283` |
| `BDS22` | `PNP/BDS22FibonacciDiophantineCore.lean` | `bds22_lemma17_c_bounds` | `theorem` | `L872` |
| `BDS22` | `PNP/BDS22FibonacciDiophantineCore.lean` | `bds22_lemma18` | `theorem` | `L1385` |
| `BDS22` | `PNP/BDS22DirichletFractionalCostCore.lean` | `bds22_lemma14_multiWeight` | `theorem` | `L2688` |
| `BDS22` | `PNP/BDS22FibonacciDiophantineCore.lean` | `bds22_erratum_e1_lambda2_counterexample` | `theorem` | `L1036` |
| `BDS22` | `PNP/BDS22DirichletFractionalCostCore.lean` | `bds22_erratum_e5_rational_fc_zero` | `theorem` | `L825` |
| `BDS22` | `PNP/BDS22RankMaxFormulaCore.lean` | `bds22_lemma11_twoWeight` | `theorem` | `L2248` |
| `BDS22` | `PNP/BDS22RankMaxFormulaCore.lean` | `bds22_claim15_multiWeight` | `theorem` | `L2852` |
| `BDS22` | `PNP/BDS22RelativeRankBarrierCore.lean` | `bds22_theorem2_setMultilin_lb` | `theorem` | `L1046` |
| `BDS22` | `PNP/BDS22RelativeRankBarrierCore.lean` | `bds22_theorem1_general_circuit_lb` | `theorem` | `L1128` |
| `BDS22` | `PNP/BDS22RelativeRankBarrierCore.lean` | `bds22_theorem3_multiSize_barrier` | `theorem` | `L1248` |
| `BDS22` | `PNP/BDS22RelativeRankBarrierCore.lean` | `bds22_corollary4_relative_rank_barrier` | `theorem` | `L1342` |
| `LST22` | `PNP/LST22TreebiasDirichletCore.lean` | `lst22_prop17_nodeBias_treeBias_equiv` | `theorem` | `L2398` |
| `LST22` | `PNP/LST22TreebiasDirichletCore.lean` | `lst22_lemma9_generalized_dirichlet` | `theorem` | `L2473` |
| `LST22` | `PNP/LST22UPTAndIMMLopsidedCore.lean` | `lst22_theorem3_part1_circuit` | `theorem` | `L2023` |
| `LST22` | `PNP/LST22DyadicTightnessAndIMMLem7Core.lean` | `lst22_theorem3_part2_wordSig` | `theorem` | `L1545` |
| `LST22` | `PNP/LST22DyadicTightnessAndIMMLem7Core.lean` | `lst22_lemma7_imm_constDepth_lb` | `theorem` | `L3463` |
| `LST22` | `PNP/LST22LopsidedOptimalBarrierTheorem.lean` | `lst22_theorem23_depth3_nodebias_ub` | `theorem` | `L2890` |
| `LST22` | `PNP/LST22HigherDepthBarrierCore.lean` | `lst22_prop25_depth3_nodebias_lb` | `theorem` | `L338` |
| `LST22` | `PNP/LST22HigherDepthBarrierCore.lean` | `lst22_theorem4_optimal_depth3` | `theorem` | `L691` |
| `LST22` | `PNP/LST22HigherDepthBarrierCore.lean` | `lst22_theorem27_higher_depth_barrier` | `theorem` | `L3125` |
| `LST22` | `PNP/LST22HigherDepthBarrierCore.lean` | `lst22_orig_C_delta_fails_13_14` | `theorem` | `L801` |
| `LST22` | `PNP/LST22HigherDepthBarrierCore.lean` | `lst22_repaired_C_delta_passes_12_13_14` | `theorem` | `L1239` |
| `ACDM18` | `PNP/ACDM18ScaledHadamardRyserCore.lean` | `lemma1_nc_ryser_eq` | `theorem` | `L565` |
| `ACDM18` | `PNP/ACDM18ScaledHadamardRyserCore.lean` | `lemma3_scaledHadamard_prod_perm` | `theorem` | `L1075` |
| `ACDM18` | `PNP/ACDM18ScaledHadamardRyserCore.lean` | `acdm18_thm1_rat_pit` | `theorem` | `L1590` |
| `ACDM18` | `PNP/ACDM18ScaledHadamardRyserCore.lean` | `acdm18_thm1_gaussRat_pit` | `theorem` | `L1606` |
| `ACDM18` | `PNP/ACDM18ScaledHadamardRyserCore.lean` | `acdm18_e4_unpadded_homog_counterexample` | `theorem` | `L435` |
| `ACDM18` | `PNP/ACDM18ExplicitPHFCharLeqPITTheorem.lean` | `acdm18_thm2_opCount_gamma3` | `theorem` | `L660` |
| `ACDM18` | `PNP/ACDM18ExplicitPHFCharLeqPITTheorem.lean` | `acdm18_thm3_smallChar_pit` | `theorem` | `L2373` |
| `ACDM18` | `PNP/ACDM18ExplicitPHFCharLeqPITTheorem.lean` | `acdm18_e1_gf2_buggy_counterexample` | `theorem` | `L2650` |
| `ACDM18` | `PNP/ACDM18ExplicitPHFCharLeqPITTheorem.lean` | `acdm18_e2_iterated_hadamard_degree_counterexample` | `theorem` | `L2714` |
| `ACDM18` | `PNP/ACDM18UniformBMAndBarrierBridge.lean` | `acdm18_thm1_rat_fpt_bm` | `theorem` | `L1156` |
| `ACDM18` | `PNP/ACDM18UniformBMAndBarrierBridge.lean` | `acdm18_thm1_gaussRat_in_BM_P_and_fpt` | `theorem` | `L1193` |
| `ACDM18` | `PNP/ACDM18UniformBMAndBarrierBridge.lean` | `acdm18_thm2_zmod_in_BM_P_and_fpt` | `theorem` | `L2529` |
| `ACDM18` | `PNP/ACDM18PITBarrierAtlas.lean` | `acdm18_thm3_zmod_in_BM_P_and_fpt` | `theorem` | `L1404` |
| `ACDM18` | `PNP/ACDM18PITBarrierAtlas.lean` | `acdm18_thm3_gf2_in_BM_P_and_fpt` | `theorem` | `L1479` |
| `CJZ18` | `PNP/CJZ18TensorDegenerationAndDeborderingCore.lean` | `cjz18_cor_10_part1` | `theorem` | `L2476` |
| `CJZ18` | `PNP/CJZ18TensorDegenerationAndDeborderingCore.lean` | `cjz18_cor_11_square` | `theorem` | `L2581` |
| `CJZ18` | `PNP/CJZ18TensorDegenerationAndDeborderingCore.lean` | `cjz18_cor_12` | `theorem` | `L3025` |
| `CJZ18` | `PNP/CJZ18TensorRankNonMultiplicativity.lean` | `cjz18_prop_13` | `theorem` | `L453` |
| `CJZ18` | `PNP/CJZ18TensorRankNonMultiplicativity.lean` | `cjz18_prop_14_ratSqrt2` | `theorem` | `L881` |
| `CJZ18` | `PNP/CJZ18TensorRankNonMultiplicativity.lean` | `cjz18_prop_14_zmod7` | `theorem` | `L893` |
| `CJZ18` | `PNP/CJZ18TensorRankNonMultiplicativity.lean` | `cjz18_prop_17_q7_zmod5` | `theorem` | `L1434` |
| `CJZ18` | `PNP/CJZ18TensorRankNonMultiplicativity.lean` | `cjz18_prop_17_threshold_sharp` | `theorem` | `L1459` |
| `CJZ18` | `PNP/CJZ18GeneralizedFlatteningMultiplicativity.lean` | `cjz18_prop_20_geom` | `theorem` | `L807` |
| `CJZ18` | `PNP/CJZ18GeneralizedFlatteningMultiplicativity.lean` | `cjz18_generalized_flattening_barrier` | `theorem` | `L875` |
| `CJZ18` | `PNP/CJZ18GeneralizedFlatteningMultiplicativity.lean` | `cjz18_prop_20_koszul` | `theorem` | `L1037` |
| `CJZ18` | `PNP/CJZ18GeneralizedFlatteningMultiplicativity.lean` | `cjz18_lem_19_gf2_pointwise_lt_geom` | `theorem` | `L1292` |
| `CJZ18` | `PNP/CJZ18GeneralizedFlatteningMultiplicativity.lean` | `cjz18_prop_20_pointwise` | `theorem` | `L830` |

### 3.3 Track 3 --- Communication Complexity, Query Composition, Sign-Rank, and Lifting Dichotomies (103 cited declarations)

| Cluster / Stage | Tracked File | Declaration Identifier | Kind | Line |
|---|---|---|---|---:|
| `CHHS23` | `PNP/CHHS23PointLineCRTProtocolCore.lean` | `pl_hasPrivCoRPCost` | `theorem` | `L694` |
| `CHHS23` | `PNP/CHHS23PointLineCRTProtocolCore.lean` | `plZp_hasPrivCoRPCost` | `theorem` | `L816` |
| `CHHS23` | `PNP/CHHS23PointLineCRTProtocolCore.lean` | `iip_hasPrivCoRPCost` | `theorem` | `L1110` |
| `CHHS23` | `PNP/CHHS23PointLineCRTProtocolCore.lean` | `plZp_sqrt_sharp_counterexample` | `theorem` | `L160` |
| `CHHS23` | `PNP/CHHS23PointLineCRTProtocolCore.lean` | `pl_2p_modulus_counterexample` | `theorem` | `L806` |
| `CHHS23` | `PNP/CHHS23FourierFourthMomentCore.lean` | `phi4_eq_card_le` | `theorem` | `L1098` |
| `CHHS23` | `PNP/CHHS23FourierFourthMomentCore.lean` | `exists_negClosed_S_opNorm_lt` | `theorem` | `L1524` |
| `CHHS23` | `PNP/CHHS23Gamma2AndEqOracleSeparationTheorem.lean` | `theorem3_sharp_threshold_132_negctrl` | `theorem` | `L1643` |
| `CHHS23` | `PNP/CHHS23Gamma2AndEqOracleSeparationTheorem.lean` | `theorem3_gamma2Norm_pow32_gt` | `theorem` | `L1724` |
| `CHHS23` | `PNP/CHHS23Gamma2AndEqOracleSeparationTheorem.lean` | `theorem3_in_corpcc` | `theorem` | `L1832` |
| `CHHS23` | `PNP/CHHS23Gamma2AndEqOracleSeparationTheorem.lean` | `corollary6_approxGamma2_poly_vs_gamma2_exp` | `theorem` | `L1843` |
| `CHHS23` | `PNP/CHHS23Gamma2AndEqOracleSeparationTheorem.lean` | `corollaries7_8_upeq_linear_lb` | `theorem` | `L1862` |
| `CHHS23` | `PNP/CHHS23Gamma2AndEqOracleSeparationTheorem.lean` | `corollary10_iip_ge3_separation` | `theorem` | `L1898` |
| `GHR25` | `PNP/GHR25RankOneEqualityCore.lean` | `rankOneBool_hasCoRPPDT_32_eps` | `theorem` | `L1298` |
| `GHR25` | `PNP/GHR25RankOneEqualityCore.lean` | `hasCoRPCost_rankOne_le_64` | `theorem` | `L1404` |
| `GHR25` | `PNP/GHR25RankOneEqualityCore.lean` | `rankOneFamily_in_coRP0cc` | `theorem` | `L1771` |
| `GHR25` | `PNP/GHR25Gamma2AndFourierSeparationTheorem.lean` | `thm9_gamma2_rankOne_sq_ge` | `theorem` | `L1236` |
| `GHR25` | `PNP/GHR25Gamma2AndFourierSeparationTheorem.lean` | `thm4_bpp0_not_subset_peq` | `theorem` | `L1450` |
| `GHR25` | `PNP/GHR25Gamma2AndFourierSeparationTheorem.lean` | `cor18_rankOne_approx_vs_exact_fourierL1` | `theorem` | `L1786` |
| `GHR25` | `PNP/GHR25Gamma2AndFourierSeparationTheorem.lean` | `cor19_rankOne_pdt_size_exp_lb` | `theorem` | `L1980` |
| `GHR25` | `PNP/GHR25BlockyCoverNDEqAndHDkTheorem.lean` | `thm12_bc_rankOne_exp_lb` | `theorem` | `L1298` |
| `GHR25` | `PNP/GHR25BlockyCoverNDEqAndHDkTheorem.lean` | `thm12_bpp0_not_subset_npeq` | `theorem` | `L1529` |
| `GHR25` | `PNP/GHR25BlockyCoverNDEqAndHDkTheorem.lean` | `fhhh24_prop4_1_submatrix_hdk_to_deq` | `theorem` | `L3274` |
| `GHR25` | `PNP/GHR25BlockyCoverNDEqAndHDkTheorem.lean` | `cor5_rankOne_not_in_PHDkcc` | `theorem` | `L3461` |
| `HHLO24` | `PNP/TR23203LogRankRefutationXOR.lean` | `lemma2_3_exists_goodSubspaceTuple` | `theorem` | `L1266` |
| `HHLO24` | `PNP/TR23203LogRankRefutationXOR.lean` | `lemma2_3_parameter_guard_sharp` | `theorem` | `L1350` |
| `HHLO24` | `PNP/TR23203LogRankRefutationXOR.lean` | `claim2_6_folding_bound_repaired` | `theorem` | `L1977` |
| `HHLO24` | `PNP/TR23203LogRankRefutationXOR.lean` | `theorem2_1_greedy_folding_refutation` | `theorem` | `L2348` |
| `HHLO24` | `PNP/TR23203LogRankRefutationXOR.lean` | `subspaceAddrFn_greedy_step_drop_le` | `theorem` | `L2545` |
| `HHLO24` | `PNP/TR23203FoldingTreeCounterexamples.lean` | `claim4_2_lca_depth_bound` | `theorem` | `L860` |
| `HHLO24` | `PNP/TR23203FoldingTreeCounterexamples.lean` | `theorem4_1_folding_tree_counterexample` | `theorem` | `L1104` |
| `MYZ25` | `PNP/MYZ25DensityRestoringCore.lean` | `myz25_lemma8_density_restoring_partition` | `theorem` | `L987` |
| `MYZ25` | `PNP/MYZ25DensityRestoringCore.lean` | `myz25_e4_buggy_alg2_57pt_counterexample` | `theorem` | `L1114` |
| `MYZ25` | `PNP/MYZ25PointerChasingProtocolCore.lean` | `padToExactRounds_ccCost_le` | `theorem` | `L425` |
| `MYZ25` | `PNP/MYZ25PointerChasingProtocolCore.lean` | `myz25_lemma11_loop_invariant` | `theorem` | `L1807` |
| `MYZ25` | `PNP/MYZ25GadgetlessLiftingTheorem.lean` | `myz25_p2_catch3_n3_claim13_refutation` | `theorem` | `L249` |
| `MYZ25` | `PNP/MYZ25GadgetlessLiftingTheorem.lean` | `myz25_lemma15_avg_fixed_le` | `theorem` | `L1792` |
| `MYZ25` | `PNP/MYZ25GadgetlessLiftingTheorem.lean` | `myz25_thm2_uniform_distributional_lb_exact` | `theorem` | `L1886` |
| `MYZ25` | `PNP/MYZ25GadgetlessLiftingTheorem.lean` | `myz25_cor3_randomized_pc_lb` | `theorem` | `L2180` |
| `RSSY25` | `PNP/RSSY25AdaptiveBernsteinAndSubcubeCore.lean` | `adaptive_bernstein_bound` | `theorem` | `L2970` |
| `RSSY25` | `PNP/RSSY25AdaptiveBernsteinAndSubcubeCore.lean` | `general_to_subcube` | `theorem` | `L3259` |
| `RSSY25` | `PNP/RSSY25ExpanderClosureAndBipartiteCore.lean` | `subcube_bipartite_cnf_error_le` | `theorem` | `L1425` |
| `RSSY25` | `PNP/RSSY25RandomCNFPartitionCore.lean` | `rssy25_theorem4_c_ge_40` | `theorem` | `L1720` |
| `RSSY25` | `PNP/RSSY25RandomCNFPartitionCore.lean` | `rssy25_theorem4_c_gt_800` | `theorem` | `L1772` |
| `RSSY25` | `PNP/RSSY25RandomCNFPartitionCore.lean` | `rssy25_theorem4_canonical_log_cnf` | `theorem` | `L1826` |
| `YZ24` | `PNP/YZ24NOERandomizedOBPCore.lean` | `noe_randomized_upper_bound` | `theorem` | `L2267` |
| `YZ24` | `PNP/YZ24NOERandomizedOBPCore.lean` | `noe_randomized_upper_bound_square` | `theorem` | `L2610` |
| `YZ24` | `PNP/YZ24DeterministicOBPTradeoffTheorem.lean` | `lemma7_det_obp_lower_bound` | `theorem` | `L1105` |
| `YZ24` | `PNP/YZ24DeterministicOBPTradeoffTheorem.lean` | `theorem2_noe_rand_vs_det_separation` | `theorem` | `L1412` |
| `BB19` | `PNP/BB19ResilientPtrSeparationCore.lean` | `theorem12_gv_resilient_code` | `theorem` | `L2334` |
| `BB19` | `PNP/BB19ResilientPtrSeparationCore.lean` | `theorem1_bounded_error_separation` | `theorem` | `L3306` |
| `BB19` | `PNP/BB19ResilientPtrSeparationCore.lean` | `gapID_eps_near_half_counterexample` | `theorem` | `L886` |
| `BB19` | `PNP/BB19AbortMinimaxDirectSumCore.lean` | `lemma15_abort_yao_minimax` | `theorem` | `L933` |
| `BB19` | `PNP/BB19AbortMinimaxDirectSumCore.lean` | `theorem2_strong_direct_sum` | `theorem` | `L1661` |
| `BB19` | `PNP/BB19AbortMinimaxDirectSumCore.lean` | `shaltiel_dist_direct_sum_counterexample` | `theorem` | `L1870` |
| `BB19` | `PNP/BB19DirectSumQueryAndCommCore.lean` | `gpw_bpp_lifting_poly_tight` | `theorem` | `L472` |
| `BB19` | `PNP/BB19DirectSumQueryAndCommCore.lean` | `corollary3_bb19_tight_query_direct_sum` | `theorem` | `L709` |
| `BB19` | `PNP/BB19DirectSumQueryAndCommCore.lean` | `corollary4_bb19_comm_direct_sum` | `theorem` | `L1002` |
| `BGKW20` | `PNP/BGKW20NoisyQueryCore.lean` | `theorem2_bppStar_or_le_30n` | `theorem` | `L2319` |
| `BGKW20` | `PNP/BGKW20NoisyQueryCore.lean` | `theorem2_or_compose_bpp_le` | `theorem` | `L2373` |
| `BGKW20` | `PNP/BGKW20PostBPPXorGapMajSep.lean` | `theorem3_postBPP_xor_gapMaj_gt_logb` | `theorem` | `L2559` |
| `BGKW20` | `PNP/BGKW20PostBPPXorGapMajSep.lean` | `fact5_e1_plus_typo_refuted` | `theorem` | `L713` |
| `BGKW20` | `PNP/BGKW20WAPPOrGapOrSep.lean` | `theorem4_wapp_maj_gapOr_gt_logb` | `theorem` | `L2490` |
| `BGKW20` | `PNP/BGKW20WAPPOrGapOrSep.lean` | `fact8_e3_eps_three_tenths_refuted` | `theorem` | `L481` |
| `BGKW20` | `PNP/BGKW20NoisyCompositionAtlas.lean` | `bgkw20_lifted_xor_gapMaj_bpp_cc_lb` | `theorem` | `L232` |
| `BGKW20` | `PNP/BGKW20NoisyCompositionAtlas.lean` | `bgkw20_lifted_maj_gapOr_bpp_cc_lb` | `theorem` | `L273` |
| `KP20` | `PNP/KP20DAGProtocolAndHypothesisCore.lean` | `prop4_qk_iff` | `theorem` | `L1607` |
| `KP20` | `PNP/KP20DAGProtocolAndHypothesisCore.lean` | `prop5_rk_iff` | `theorem` | `L1627` |
| `KP20` | `PNP/KP20MultipartyKWThresholdEquivTheorem.lean` | `theorem6_qk_depth_equivalence` | `theorem` | `L940` |
| `KP20` | `PNP/KP20MultipartyKWThresholdEquivTheorem.lean` | `theorem21_effective_qk_protocol_to_circuit` | `theorem` | `L1449` |
| `KP20` | `PNP/KP20MultipartyKWThresholdEquivTheorem.lean` | `theorem23_effective_rk_protocol_to_circuit` | `theorem` | `L1466` |
| `KP20` | `PNP/KP20ExplicitMaj3AndThresholdTheorem.lean` | `theorem2_sharp_maj3_from_monoFormula` | `theorem` | `L1277` |
| `KP20` | `PNP/KP20ExplicitMaj3AndThresholdTheorem.lean` | `theorem1_aks83_maj3_log_depth` | `theorem` | `L1405` |
| `KP20` | `PNP/KP20ExplicitMaj3AndThresholdTheorem.lean` | `theorem3_thr_kn1_n1_over_kp1_2` | `theorem` | `L3476` |
| `RS17` | `PNP/RS17ProbPolyFormulaCore.lean` | `rs17_ac0p_formula_prob_poly` | `theorem` | `L3179` |
| `RS17` | `PNP/RS17ApproxMajFormulaLBTheorem.lean` | `rs17_approx_maj_ac0xor_formula_exp_lb` | `theorem` | `L725` |
| `RS17` | `PNP/RS17ApproxMajFormulaLBTheorem.lean` | `rs17_parity_ac0modp_formula_depth_lb` | `theorem` | `L826` |
| `RS17` | `PNP/RS17MonotoneApproxMajCircuitCore.lean` | `rs17_monotone_ac0_approx_maj_ub` | `theorem` | `L3068` |
| `RS17` | `PNP/AC0XorFormulaVsCircuitRS17Atlas.lean` | `rs17_theorem1_i_optimal_formula_vs_circuit_sep` | `theorem` | `L554` |
| `RS17` | `PNP/AC0XorFormulaVsCircuitRS17Atlas.lean` | `rs17_theorem1_ii_ac0xor_formula_ssub_circuit` | `theorem` | `L614` |
| `HHL20` | `PNP/HHL20ZpExponentialSumCore.lean` | `published_lemma11_slip_counterexample` | `theorem` | `L903` |
| `HHL20` | `PNP/HHL20ZpExponentialSumCore.lean` | `hhl20_lemma11_zp_ratio_sum` | `theorem` | `L1411` |
| `HHL20` | `PNP/HHL20ZpExponentialSumCore.lean` | `hhl20_lemma8_shift_tv_bound_2257` | `theorem` | `L2221` |
| `HHL20` | `PNP/HHL20SignRankThreeHardDistCore.lean` | `hhlBool_hasSignRankLe_three` | `theorem` | `L129` |
| `HHL20` | `PNP/HHL20SignRankThreeHardDistCore.lean` | `hhlBool_hasUPPCost_four` | `theorem` | `L167` |
| `HHL20` | `PNP/HHL20SignRankThreeHardDistCore.lean` | `signRank_two_rectDisc_lb` | `theorem` | `L1137` |
| `HHL20` | `PNP/HHL20SignRankVsDiscrepancyTheorem.lean` | `hhl20_theorem7_hardDist_rectDisc_2257` | `theorem` | `L160` |
| `HHL20` | `PNP/HHL20SignRankVsDiscrepancyTheorem.lean` | `hhlBool_signRank_eq_three` | `theorem` | `L333` |
| `HHL20` | `PNP/HHL20SignRankVsDiscrepancyTheorem.lean` | `hhl20_pp_cost_exp_lb` | `theorem` | `L463` |
| `HHL20` | `PNP/HHL20SignRankVsDiscrepancyTheorem.lean` | `hhl20_corollary5_ppcc_strict_subset_uppcc` | `theorem` | `L655` |
| `HHL20` | `PNP/HHL20SignRankVsDiscrepancyTheorem.lean` | `hhl20_alphaApproxRank_exponential_lb` | `theorem` | `L985` |
| `AFS24` | `PNP/AFS24TreeAndConjunctionDichotomyCore.lean` | `afs24_lemma3_8_gadget_dichotomy` | `theorem` | `L1755` |
| `AFS24` | `PNP/AFS24TreeAndConjunctionDichotomyCore.lean` | `afs24_thm3_9_dt_dichotomy` | `theorem` | `L1985` |
| `AFS24` | `PNP/AFS24TreeAndConjunctionDichotomyCore.lean` | `afs24_thm4_3_conjDAG_dichotomy` | `theorem` | `L3426` |
| `AFS24` | `PNP/AFS24ParityDecisionTreeCore.lean` | `afs24_thm5_11_andOr_pdtSize_lb` | `theorem` | `L1877` |
| `AFS24` | `PNP/AFS24ParityDecisionTreeCore.lean` | `afs24_appA_cmss22_kStifling_pdtSize_lb` | `theorem` | `L2208` |
| `AFS24` | `PNP/AFS24ParityDTLiftingAndLogRankTheorem.lean` | `afs24_thm5_14_pdt_trichotomy` | `theorem` | `L1426` |
| `AFS24` | `PNP/AFS24ParityDTLiftingAndLogRankTheorem.lean` | `afs24_thm5_6_or_cert_cubic_lifting` | `theorem` | `L1006` |
| `AFS24` | `PNP/AFS24ParityDTLiftingAndLogRankTheorem.lean` | `afs24_thm5_15_or_pdt_quartic_lifting` | `theorem` | `L2101` |
| `AFS24` | `PNP/AFS24ParityDTLiftingAndLogRankTheorem.lean` | `afs24_thm5_16_log_rank_or_xor` | `theorem` | `L2141` |
| `AFS24` | `PNP/AFS24ParityDTLiftingAndLogRankTheorem.lean` | `afs24_e1_paper_or_sign_bug` | `theorem` | `L1655` |
| `AFS24` | `PNP/AFS24RandomizedCommDichotomyTheorem.lean` | `afs24_thm6_7_randomized_comm_dichotomy` | `theorem` | `L1458` |
| `AFS24` | `PNP/AFS24RandomizedCommDichotomyTheorem.lean` | `afs24_cor6_5_6_alice_dictator_counterexample` | `theorem` | `L867` |

### 3.4 Track 4 --- Small-Space Computation, Catalytic Communication, and Spectral Expander Derandomization (71 cited declarations)

| Cluster / Stage | Tracked File | Declaration Identifier | Kind | Line |
|---|---|---|---|---:|
| `LPV22` | `PNP/LPV22RegularROBPFirstLevelCore.lean` | `lpv22_lemma18_first_level_bound` | `theorem` | `L1224` |
| `LPV22` | `PNP/LPV22RegularROBPFirstLevelCore.lean` | `lpv22_theorem20_bounded_width_fourier` | `theorem` | `L1580` |
| `LPV22` | `PNP/LPV22RegularROBPFirstLevelCore.lean` | `orNonRegROBP_violates_lemma18` | `theorem` | `L1873` |
| `LPV22` | `PNP/LPV22RegularROBPFirstLevelCore.lean` | `lpv22_corollary16_group_product_fourier` | `theorem` | `L3142` |
| `LPV22` | `PNP/LPV22UnboundedWidthFourierCore.lean` | `lpv22_theorem6_dual_fourier_growth` | `theorem` | `L2372` |
| `LPV22` | `PNP/LPV22UnboundedWidthFourierCore.lean` | `lpv22_proposition7_tightness` | `theorem` | `L3032` |
| `LPV22` | `PNP/LPV22UnboundedWidthFourierCore.lean` | `lpv22_erratum_f_lpv_2_counterexample` | `theorem` | `L2239` |
| `LPV22` | `PNP/LPV22CoinAndPermPRGTheorem.lean` | `lpv22_corollary8_regular_coin_dual_bound` | `theorem` | `L297` |
| `LPV22` | `PNP/LPV22CoinAndPermPRGTheorem.lean` | `lpv22_theorem13_unbounded_perm_prg` | `theorem` | `L3383` |
| `LPV22` | `PNP/RegularROBPFourierGrowthAtlas.lean` | `lpv22_corollary12_perm_robp_prg` | `theorem` | `L122` |
| `LPV22` | `PNP/RegularROBPFourierGrowthAtlas.lean` | `lpv22_corollary17_group_product_prg` | `theorem` | `L167` |
| `SS01` | `PNP/SavickySielingRestrictedBPModelCore.lean` | `rect_density_induction` | `theorem` | `L2875` |
| `SS01` | `PNP/SavickySielingFullDegSensitiveLBTheorem.lean` | `ss01_thm3_xor_k_bp_lb` | `theorem` | `L980` |
| `SS01` | `PNP/SavickySielingFullDegSensitiveLBTheorem.lean` | `ss01_thm12_fnk_xor_k_lb` | `theorem` | `L1617` |
| `SS01` | `PNP/SavickySielingFullDegSensitiveLBTheorem.lean` | `ss01_thm13_gnk_or_k_lb` | `theorem` | `L1630` |
| `SS01` | `PNP/SavickySielingOBDDHierarchyTheorem.lean` | `ss01_thm14_multipointer_obdd_ub` | `theorem` | `L2145` |
| `SS01` | `PNP/SavickySielingOBDDHierarchyTheorem.lean` | `ss01_thm15_strict_hierarchy_xor_or_and` | `theorem` | `L2343` |
| `GPT22` | `PNP/GPT22DirectionalAffineExtractorCore.lean` | `gpt22_lemma13_bent_is_affine_extractor` | `theorem` | `L446` |
| `GPT22` | `PNP/GPT22DirectionalAffineExtractorCore.lean` | `gpt22_thm15_cubic_trace_dae` | `theorem` | `L1334` |
| `GPT22` | `PNP/GPT22LinearBPAndAffineMixedCore.lean` | `gpt22_thm11_strongly_ro_worst_case_lb` | `theorem` | `L2634` |
| `GPT22` | `PNP/GPT22FullBPAndRefutationCore.lean` | `gpt22_lemma16_strongly_ro_refutation` | `theorem` | `L2690` |
| `GPT22` | `PNP/GPT22FullBPAndRefutationCore.lean` | `gpt22_lemma16_repaired_full_bp` | `theorem` | `L2089` |
| `GPT22` | `PNP/GPT22FullBPAndRefutationCore.lean` | `ce11_repaired_downstream_orthogonal` | `theorem` | `L2786` |
| `GPT22` | `PNP/GPT22AverageCaseAndRegularResXorCore.lean` | `gpt22_thm17_strongly_ro_average_case_lb` | `theorem` | `L954` |
| `GPT22` | `PNP/GPT22AverageCaseAndRegularResXorCore.lean` | `gpt22_cor19_cubic_trace_average_case_lb` | `theorem` | `L1564` |
| `GPT22` | `PNP/GPT22AverageCaseAndRegularResXorCore.lean` | `gpt22_thm20_part1_resXor_to_linearBP` | `theorem` | `L1941` |
| `GPT22` | `PNP/GPT22AverageCaseAndRegularResXorCore.lean` | `gpt22_thm20_part2_weaklyRO_to_regularResXor` | `theorem` | `L3207` |
| `GPT22` | `PNP/GPT22AverageCaseAndRegularResXorCore.lean` | `thm20_case1_three_node_counterexample` | `theorem` | `L2551` |
| `HPV24` | `PNP/HPV24SpectralINWLowerBoundCore.lean` | `hpv24_theorem3_1` | `theorem` | `L2639` |
| `HPV24` | `PNP/HPV24SpectralINWLowerBoundCore.lean` | `petersenGraph_refutes_printed_prop2_6` | `theorem` | `L1080` |
| `HPV24` | `PNP/HPV24SpectralINWLowerBoundCore.lean` | `cycle5Graph_refutes_printed_prop2_6` | `theorem` | `L1119` |
| `HPV24` | `PNP/HPV24ReversibleBacktrackingAndSpectralNorm.lean` | `hpv24_theorem4_9` | `theorem` | `L2237` |
| `HPV24` | `PNP/HPV24ReversibleBacktrackingAndSpectralNorm.lean` | `hpv24_theorem4_12` | `theorem` | `L3003` |
| `HPV24` | `PNP/HPV24WidthHSGAndOptimalINWExistence.lean` | `hpv24_theorem5_2` | `theorem` | `L2258` |
| `HPV24` | `PNP/HPV24WidthHSGAndOptimalINWExistence.lean` | `hpv24_theorem_B1` | `theorem` | `L3146` |
| `HPV24` | `PNP/HPV24GeneralROBPsAndPRGLowerBounds.lean` | `hpv24_theorem_A1` | `theorem` | `L612` |
| `HPV24` | `PNP/HPV24GeneralROBPsAndPRGLowerBounds.lean` | `hpv24_prop_C1` | `theorem` | `L1286` |
| `HozaLv25SumINW` | `PNP/HozaLv25SumOfINWRobustCore.lean` | `hozaLv25_thm1_7` | `theorem` | `L1581` |
| `HozaLv25SumINW` | `PNP/HozaLv25SumOfINWRobustCore.lean` | `hozaLv25_thm1_7_explicit_seed` | `theorem` | `L1752` |
| `HozaLv25SumINW` | `PNP/HozaLv25SumsetSmallBiasBarrier.lean` | `hozaLv25_thm1_8` | `theorem` | `L2468` |
| `HozaLv25SumINW` | `PNP/HozaLv25INWIncomparabilityCore.lean` | `hozaLv25_thm1_9` | `theorem` | `L1683` |
| `HozaLv25SumINW` | `PNP/HozaLv25INWIncomparabilityCore.lean` | `hozaLv25_thm1_10` | `theorem` | `L3217` |
| `HozaLv25SumINW` | `PNP/HozaLv25INWIncomparabilityCore.lean` | `hozalv25_f1_thm1_10_pigeonhole_refutation` | `theorem` | `L3475` |
| `HL25ProbUniform` | `PNP/HL25ProbablyUniformPRGCore.lean` | `lemma4_1_genFamily` | `theorem` | `L3364` |
| `HL25ProbUniform` | `PNP/HL25DecisionTreeAndSmallBiasBarrier.lean` | `theorem5_3_fool_subcubePartition` | `theorem` | `L2342` |
| `HL25ProbUniform` | `PNP/HL25DecisionTreeAndSmallBiasBarrier.lean` | `theorem1_5_fool_decisionTree` | `theorem` | `L2460` |
| `HL25ProbUniform` | `PNP/HL25DecisionTreeAndSmallBiasBarrier.lean` | `theorem1_7_smallBias_seed_lower_bound` | `theorem` | `L2665` |
| `HL25ProbUniform` | `PNP/HL25DecisionTreeAndSmallBiasBarrier.lean` | `corollary6_6_smallBias_cannot_prove_hl25` | `theorem` | `L2736` |
| `PSW25` | `PNP/PSW25CatalyticCommAndF2RankCore.lean` | `CatProtocol` | `structure` | `L78` |
| `PSW25` | `PNP/PSW25CatalyticCommAndF2RankCore.lean` | `thm1_cc31_f2Rank_char` | `theorem` | `L2769` |
| `PSW25` | `PNP/PSW25CatalyticCommAndF2RankCore.lean` | `separation_ip_vs_eq` | `theorem` | `L2789` |
| `PSW25` | `PNP/PSW25CatalyticCommAndF2RankCore.lean` | `footnote3_monotone_refuted_r5` | `theorem` | `L2122` |
| `PSW25` | `PNP/PSW25CatalyticCommAndF2RankCore.lean` | `claim2_l558_dropped_l_refuted` | `theorem` | `L2147` |
| `PSW25` | `PNP/PSW25FullRuzsaSzemerediEqualityCore.lean` | `thm2_eq_3round_2clean_upper_bound` | `theorem` | `L973` |
| `PSW25` | `PNP/PSW25FullRuzsaSzemerediEqualityCore.lean` | `lemma5_claim_2c_minus_s_refuted` | `theorem` | `L1023` |
| `PSW25` | `PNP/PSW25FullRuzsaSzemerediEqualityCore.lean` | `lemma5_repaired_catEq_to_rsGraph` | `theorem` | `L1036` |
| `PSW25` | `PNP/PSW25DivisiveIndexingAndTC0Core.lean` | `thm4_indexing_lower_bound` | `theorem` | `L664` |
| `PSW25` | `PNP/PSW25DivisiveIndexingAndTC0Core.lean` | `alg2_power_fails_at_k1` | `theorem` | `L1188` |
| `PSW25` | `PNP/PSW25DivisiveIndexingAndTC0Core.lean` | `odd_prime_parity_trick_fails` | `theorem` | `L1227` |
| `PSW25` | `PNP/PSW25DivisiveIndexingAndTC0Core.lean` | `thm5_inTC0_constant_round_s3` | `theorem` | `L3425` |
| `PSW25` | `PNP/PSW25DivisiveIndexingAndTC0Core.lean` | `maj3_s3_17round_witness` | `theorem` | `L3457` |
| `TZ24` | `PNP/TZ24FlowMatrixCalculusCore.lean` | `tz24_lemma_2_1_xor` | `theorem` | `L1801` |
| `TZ24` | `PNP/TZ24UnbalancedExpanderConfinementCore.lean` | `tz24_theorem_1_3` | `theorem` | `L1499` |
| `TZ24` | `PNP/TZ24UnbalancedExpanderConfinementCore.lean` | `tz24_theorem_1_4` | `theorem` | `L1935` |
| `TZ24` | `PNP/TZ24UnbalancedExpanderConfinementCore.lean` | `tz24_cor1_1_printed_counterexample` | `theorem` | `L2290` |
| `TZ24` | `PNP/TZ24UnbalancedExpanderConfinementCore.lean` | `tz24_corollary_1_1_repaired` | `theorem` | `L2158` |
| `TZ24` | `PNP/TZ24SumModDFoolingAndBiasTheorem.lean` | `tz24_theorem_1_5` | `theorem` | `L942` |
| `TZ24` | `PNP/TZ24SumModDFoolingAndBiasTheorem.lean` | `tz24_corollary_6_1` | `theorem` | `L1052` |
| `TZ24` | `PNP/TZ24SumModDFoolingAndBiasTheorem.lean` | `tz24_prop_1_6` | `theorem` | `L1280` |
| `PSW25` | `PNP/PSW25CatalyticCommAndF2RankCore.lean` | `repaired_claim2_expansion` | `theorem` | `L2201` |
| `HPV24` | `PNP/HPV24SpectralINWLowerBoundCore.lean` | `prop2_6_log_deg_ge` | `theorem` | `L874` |

### 3.5 Track 5 --- Proof Complexity, Bounded Arithmetic, and Bounded-Depth Frege (79 cited declarations)

| Cluster / Stage | Tracked File | Declaration Identifier | Kind | Line |
|---|---|---|---|---:|
| `Alekseev21` | `PNP/Alekseev21ExtPCRadicalCore.lean` | `alekseev21_thm9_extPCInt_sqrt_bvp_lb` | `theorem` | `L1736` |
| `Alekseev21` | `PNP/Alekseev21RationalToIntClearingLB.lean` | `alekseev21_thm11_extPCRat_sqrt_bvp_lb` | `theorem` | `L1789` |
| `Alekseev21` | `PNP/Alekseev21RationalToIntClearingLB.lean` | `alekseev21_thm22_extPCRat_noSqrt_bvpSq_to_bvp_lb` | `theorem` | `L1894` |
| `Alekseev21` | `PNP/Alekseev21RationalToIntClearingLB.lean` | `bvpSq_to_bvp_sqrt_two_step_size` | `theorem` | `L1981` |
| `Alekseev21` | `PNP/Alekseev21ResLinSimulationCore.lean` | `alekseev21_thm17_extPCRat_sqrt_p_simulates_resLinB` | `theorem` | `L1623` |
| `Alekseev21` | `PNP/Alekseev21ResLinSimulationCore.lean` | `alekseev21_cor2_thm21_resLinB_bvp_exp_lb` | `theorem` | `L1716` |
| `Alekseev21` | `PNP/Alekseev21ResLinSimulationCore.lean` | `alekseev21_thm19_sigmaPiSigmaPC_p_simulates_resLinU` | `theorem` | `L2752` |
| `PZ24` | `PNP/PZ24NullstellensatzCoeffLPAndDualCore.lean` | `pz24_erratum_e3_complementary_guard` | `theorem` | `L1243` |
| `PZ24` | `PNP/PZ24NullstellensatzCoeffLPAndDualCore.lean` | `theorem1_php_fphp_stirling_lb` | `theorem` | `L2816` |
| `PZ24` | `PNP/PZ24PHPUnaryNullstellensatzUBCore.lean` | `pz24_erratum_e1_published_recurrence_loops` | `theorem` | `L58` |
| `PZ24` | `PNP/PZ24PHPUnaryNullstellensatzUBCore.lean` | `theorem2_php_unary_ns_upper_bound` | `theorem` | `L1173` |
| `PZ24` | `PNP/PZ24CoeffSizeSeparationAndORDUB.lean` | `remark3_appendix_a_separation` | `theorem` | `L751` |
| `PZ24` | `PNP/PZ24CoeffSizeSeparationAndORDUB.lean` | `theorem4_theorem32_ord_unary_ub` | `theorem` | `L2816` |
| `PZ24` | `PNP/PZ24CoeffSizeSeparationAndORDUB.lean` | `pz24_erratum_e2_published_case_swap` | `theorem` | `L2913` |
| `Mouli24` | `PNP/FourierBasisBOPCore.lean` | `expanderMod2CNF_fourierPC_linear_ub` | `theorem` | `L941` |
| `Mouli24` | `PNP/FourierBasisBOPCore.lean` | `bopOrCNF_pcr_poly_ub` | `theorem` | `L3106` |
| `Mouli24` | `PNP/BOPSpecialDegreeLowerBound.lean` | `bopOrCNF_specialDegree_lower_bound` | `theorem` | `L1965` |
| `Mouli24` | `PNP/FourierVsBooleanPCAtlas.lean` | `bopOrCNF_fourierPC_exp_lb` | `theorem` | `L3010` |
| `Mouli24` | `PNP/FourierVsBooleanPCAtlas.lean` | `mouli_fourierPC_vs_pcr_incomparable` | `theorem` | `L3310` |
| `Mouli24` | `PNP/FourierVsBooleanPCAtlas.lean` | `mouli_fourierPC_vs_dagRes_incomparable` | `theorem` | `L3324` |
| `Mouli24` | `PNP/FourierSplitQuadDegreeCore.lean` | `sokolov_naive_max_deg_counterexample` | `theorem` | `L2896` |
| `Khaniki22` | `PNP/ResPCRingSystemCore.lean` | `dagResPC_cnf_sound` | `theorem` | `L702` |
| `Khaniki22` | `PNP/ResPCExtensionSimulation.lean` | `lemma3_3_dag_pullback` | `theorem` | `L3459` |
| `Khaniki22` | `PNP/ResPCSizeWidthTradeoff.lean` | `lemma4_1_fails_over_zmod6_at_120800` | `theorem` | `L2585` |
| `Khaniki22` | `PNP/ResPCFiniteFieldLowerBoundsAtlas.lean` | `resPC_bgip_prime_fields_separation` | `theorem` | `L833` |
| `TR15` | `PNP/ExpanderCliqueSoSDegreeLB.lean` | `expanderClique_sos_domainDeg_lb` | `theorem` | `L1901` |
| `TR15` | `PNP/RelativizedSoSSizeLB.lean` | `relativizeClique_sos_size_of_domainDeg_lb` | `theorem` | `L2618` |
| `TR15` | `PNP/TightSoSSizeDegreeAtlas.lean` | `tight_sos_size_degree_matched` | `theorem` | `L188` |
| `Sokolov24` | `PNP/Sokolov24TwoWidthTriangleDAGCore.lean` | `TriangleDAGOver` | `structure` | `L158` |
| `Sokolov24` | `PNP/Sokolov24BottleneckCountingLB.lean` | `sokolov24_thm41_semCP_lb` | `theorem` | `L1047` |
| `Sokolov24` | `PNP/Sokolov24BottleneckCountingLB.lean` | `sokolov24_thm41_cp_lb` | `theorem` | `L1063` |
| `Sokolov24` | `PNP/Sokolov24RandomLogCNFCuttingPlanes.lean` | `sokolov24_thm42_general_c_gt_1` | `theorem` | `L2716` |
| `Sokolov24` | `PNP/Sokolov24RandomLogCNFCuttingPlanes.lean` | `sokolov24_thm13_thm42_tight_c_gt_800` | `theorem` | `L2917` |
| `Sokolov24` | `PNP/Sokolov24RandomLogCNFCuttingPlanes.lean` | `sokolov24_thm13_canonical_log_cnf` | `theorem` | `L3121` |
| `Sokolov22` | `PNP/SokolovHeavyWidthSelfReductionCore.lean` | `exists_vertex_and_boundary_expander_nat` | `theorem` | `L696` |
| `Sokolov22` | `PNP/SokolovHeavyWidthClosureGameCore.lean` | `IterMaxFrom` | `def` | `L229` |
| `Sokolov22` | `PNP/SokolovHeavyWidthClosureGameCore.lean` | `heavyWidth_lower_bound` | `theorem` | `L1001` |
| `Sokolov22` | `PNP/SokolovHeavyWidthClosureGameCore.lean` | `sokolov22_thm14_universal` | `theorem` | `L1436` |
| `Sokolov22` | `PNP/SokolovHeavyWidthClosureGameCore.lean` | `sokolov22_thm15_asymptotic` | `theorem` | `L1626` |
| `PM23` | `PNP/PM23CutFreeSequentWidthAndDynSatCore.lean` | `pm23_thm4_1_analytically_k_consistent_iff` | `theorem` | `L1007` |
| `PM23` | `PNP/PM23CutFreeSequentWidthAndDynSatCore.lean` | `pm23_thm6_1_dyn_sat_iff` | `theorem` | `L1936` |
| `PM23` | `PNP/PM23CutFreeSequentWidthAndDynSatCore.lean` | `pm23_e5_redownload_counterexample` | `theorem` | `L2459` |
| `PM23` | `PNP/PM23DisjunctiveProductAndMSpaceGapCore.lean` | `pm23_thm8_2_res_width_vs_pcr_mspace_gap` | `theorem` | `L2294` |
| `PM23` | `PNP/PM23CutFreeSizeWidthAndSuperpolySep.lean` | `pm23_thm9_3_lk_bsw_width_to_size` | `theorem` | `L1509` |
| `PM23` | `PNP/PM23CutFreeSizeWidthAndSuperpolySep.lean` | `pm23_thm9_4_superpoly_sep_absrw` | `theorem` | `L1716` |
| `PM23` | `PNP/PM23CutFreeSizeWidthAndSuperpolySep.lean` | `pm23_binary_disj_dichotomy_absrw` | `theorem` | `L2807` |
| `BKT14` | `PNP/BKT14HerbrandizedOrderingAndStudentTeacherCore.lean` | `bkt14_prop4_relT22_proves_hop` | `theorem` | `L1474` |
| `BKT14` | `PNP/BKT14HerbrandizedOrderingAndStudentTeacherCore.lean` | `bkt14_thm6_generalized_student_teacher` | `theorem` | `L2462` |
| `BKT14` | `PNP/BKT14T12InjectiveWPHPAndWRAMSeparation.lean` | `bkt14_thm8_t12_iwphp_unprovable_hop` | `theorem` | `L2096` |
| `BKT14` | `PNP/BKT14T12InjectiveWPHPAndWRAMSeparation.lean` | `bkt14_thm10_pls_refutation` | `theorem` | `L3102` |
| `BKT14` | `PNP/BKT14PV1SurjectivePV2Lemma13Core.lean` | `bkt14_lem13_literal_counterexamples` | `theorem` | `L1213` |
| `BKT14` | `PNP/BKT14PV1SurjectivePV2Lemma13Core.lean` | `bkt14_lem13_repaired` | `theorem` | `L2922` |
| `BKT14` | `PNP/BKT14PV1SurjectivePV2StudentTeacherSep.lean` | `bkt14_thm14_pv1_sphp_pv2_unprovable_hop` | `theorem` | `L1153` |
| `BKT14` | `PNP/BKT14BoundedArithmeticHOPRandPLSAtlas.lean` | `bkt14_thm20_t12_swphp_to_randRes` | `theorem` | `L1779` |
| `BKT14` | `PNP/BKT14BoundedArithmeticHOPRandPLSAtlas.lean` | `bkt14_bitgraph_iwphp_treelike_randRes_lb` | `theorem` | `L2766` |
| `IN14` | `PNP/IwamaNagao14TEPBPLowerBoundTheorem.lean` | `in14_theorem8_all_heights` | `theorem` | `L1300` |
| `IN14` | `PNP/IwamaNagao14TEPBPLowerBoundTheorem.lean` | `in14_theorem9_general_bp_lb` | `theorem` | `L1329` |
| `IN14` | `PNP/IwamaNagao14TEPRoboCore.lean` | `composite_lemma5_counterexamples` | `theorem` | `L912` |
| `GI17` | `PNP/GlinskihItsyksonExpanderLBTheorem.lean` | `glinskih_itsykson_explicit_const_deg_oneNBP_lb` | `theorem` | `L691` |
| `GI17` | `PNP/GlinskihItsyksonExpanderLBTheorem.lean` | `tseitin_exponential_model_separation` | `theorem` | `L2943` |
| `GI17` | `PNP/GlinskihItsyksonExpanderLBTheorem.lean` | `claim18_at_most_counterexample` | `theorem` | `L1928` |
| `GT24` | `PNP/GT24FregeUnificationAndShoenfield.lean` | `gt24_prop3_mgu_distinct_subformulas` | `theorem` | `L2334` |
| `GT24` | `PNP/GT24FregeUnificationAndShoenfield.lean` | `gt24_prop4_normalize_to_shoenfield` | `theorem` | `L2939` |
| `GT24` | `PNP/GT24FregeUnificationAndShoenfield.lean` | `gt24_shoenfield_p_equiv_any_gt24_frege` | `theorem` | `L2976` |
| `GT24` | `PNP/GT24FregeUnificationAndShoenfield.lean` | `gt24_shoenfield_em_polarity_witness` | `theorem` | `L570` |
| `GT24` | `PNP/GT24FormulaAssignmentsCore.lean` | `gt24_lemma30_idemp` | `theorem` | `L2113` |
| `GT24` | `PNP/GT24FormulaAssignmentsCore.lean` | `gt24_lemma31_mkOr` | `theorem` | `L2289` |
| `GT24` | `PNP/GT24WeakExpanderClosureCore.lean` | `gt24_lemma17_local_sat` | `theorem` | `L1175` |
| `GT24` | `PNP/GT24WeakExpanderClosureCore.lean` | `gt24_lemma14_weak_expander_res_width` | `theorem` | `L1505` |
| `GT24` | `PNP/GT24WeakExpanderClosureCore.lean` | `gt24_lemma2_sem_refutation_to_narrow_res` | `theorem` | `L1760` |
| `GT24` | `PNP/GT24ForcedSemanticCompilation.lean` | `gt24_prop16_forced_semDeriv` | `def` | `L639` |
| `GT24` | `PNP/GT24ForcedSemanticCompilation.lean` | `gt24_lemma18_2_formulaRestrict` | `theorem` | `L233` |
| `GT24` | `PNP/GT24DetRestrRandom3CNFFregeLB.lean` | `gt24_lemma21_regularization` | `theorem` | `L2186` |
| `GT24` | `PNP/GT24DetRestrRandom3CNFFregeLB.lean` | `gt24_e3_initial_expander_closure_bound` | `theorem` | `L2537` |
| `GT24` | `PNP/GT24DetRestrRandom3CNFFregeLB.lean` | `gt24_theorem1_shoenfield_random_3cnf_frege_lb` | `theorem` | `L2771` |
| `GT24` | `PNP/GT24DetRestrRandom3CNFFregeLB.lean` | `gt24_theorem1_general_frege_random_3cnf_lb` | `theorem` | `L2894` |
| `GT24` | `PNP/GT24DetRestrRandom3CNFFregeLB.lean` | `gt24_errata_and_repair_witnesses` | `theorem` | `L2966` |
| `Khaniki22` | `PNP/ResPCSizeWidthTradeoff.lean` | `resPC_tree_to_pcr_field` | `theorem` | `L1449` |
| `Mouli24` | `PNP/FourierSplitQuadDegreeCore.lean` | `pcr_qDeg_with_size_bound` | `theorem` | `L2873` |

### 3.6 Track 6 --- Clocked Complexity Soundness Repair Program (Stages 2 and 2b--2j) (101 cited declarations)

| Cluster / Stage | Tracked File | Declaration Identifier | Kind | Line |
|---|---|---|---|---:|
| `Stage2-AK06-Ko83` | `PNP/ClockedFL93InteractiveAndATISPRepair.lean` | `ClockedTapeATM` | `structure` | `L997` |
| `Stage2e-Catalytic` | `PNP/ClockedStage2eRefutationsAndCatalyticCore.lean` | `ClockedCatTM` | `structure` | `L807` |
| `Stage2j-SymVNP` | `PNP/ClockedSymVNPRepairCore.lean` | `SymKernelCircuit` | `structure` | `L176` |
| `Stage2i-ResXorSETH` | `PNP/ClockedResXorSETHRepairCore.lean` | `ClockedKSATAlgo` | `structure` | `L401` |
| `Stage2i-ResXorSETH` | `PNP/ClockedResXorSETHRepairCore.lean` | `bruteForceKSAT` | `def` | `L107` |
| `Stage2i-ResXorSETH` | `PNP/ClockedResXorSETHRepairCore.lean` | `bruteForceKSAT_refutes_seth_bound` | `theorem` | `L121` |
| `Stage2j-SymVNP` | `PNP/ClockedSymVNPRepairCore.lean` | `f_step` | `def` | `L85` |
| `Stage2j-SymVNP` | `PNP/ClockedSymVNPRepairCore.lean` | `f_exp` | `def` | `L91` |
| `Stage2j-SymVNP` | `PNP/ClockedSymVNPRepairCore.lean` | `symvnp_legacy_collapses_all_invariant` | `theorem` | `L118` |
| `Stage2g-Lee02PolyMethod` | `PNP/ClockedLee02CFGParsingAndBMMRepairCore.lean` | `ClockedBMMSolver` | `structure` | `L331` |
| `Stage2j-SymVNP` | `PNP/ClockedSymVNPRepairCore.lean` | `ClockedInSymVNP` | `def` | `L418` |
| `Stage2fB-OS17IW01` | `PNP/ClockedIW01BFNWUniformSubexpRepairCore.lean` | `stage2fB_upgrades_stage2c_bfnw_dichotomy` | `theorem` | `L1694` |
| `Stage2-AK06-Ko83` | `PNP/ClockedClassSoundnessRepairStage2Atlas.lean` | `clocked_stage2_legacy_refutation_ledger` | `theorem` | `L409` |
| `Stage2-AK06-Ko83` | `PNP/ClockedAK06GapPAndSPPLownessRepair.lean` | `clocked_gapp_anti_collapse` | `theorem` | `L958` |
| `Stage2-AK06-Ko83` | `PNP/ClockedFL93InteractiveAndATISPRepair.lean` | `clocked_fl93_atisp_anti_collapse` | `theorem` | `L1312` |
| `Stage2-AK06-Ko83` | `PNP/ClockedCF91BF99AndKV87SpaceRepair.lean` | `clocked_cf91_pspace_not_all` | `theorem` | `L1025` |
| `Stage2-AK06-Ko83` | `PNP/ClockedClassSoundnessRepairStage2Atlas.lean` | `clocked_ko83_pSel_anti_collapse` | `theorem` | `L295` |
| `Stage2-AK06-Ko83` | `PNP/ClockedAK06GapPAndSPPLownessRepair.lean` | `clocked_ak06_gi_in_spp` | `theorem` | `L3339` |
| `Stage2-AK06-Ko83` | `PNP/ClockedAK06OracleSPPLownessTheorem.lean` | `clocked_ak06_gi_low_for_counting_classes` | `theorem` | `L3485` |
| `Stage2-AK06-Ko83` | `PNP/ClockedGZ97AndFL93InteractiveRepair.lean` | `clocked_gz97_bpp_subset_sigma2_inter_pi2` | `theorem` | `L1761` |
| `Stage2-AK06-Ko83` | `PNP/ClockedFL93ATISPToIPTheorem.lean` | `clocked_fl93_ruzzo_nc_in_ip_poly_logspace` | `theorem` | `L3220` |
| `Stage2-AK06-Ko83` | `PNP/ClockedCF91PSpaceEquivTheorem.lean` | `clocked_cf91_pspace_eq_width5_perm_bottleneck` | `theorem` | `L2362` |
| `Stage2-AK06-Ko83` | `PNP/ClockedBF99ProbabilisticOracleRepair.lean` | `clocked_bf99_oracle_bpp_not_in_rp_cup_corp` | `theorem` | `L1045` |
| `Stage2-AK06-Ko83` | `PNP/ClockedCF91BF99AndKV87SpaceRepair.lean` | `clocked_kv87_mc_space_hierarchy` | `theorem` | `L686` |
| `Stage2-AK06-Ko83` | `PNP/ClockedClassSoundnessRepairStage2Atlas.lean` | `clocked_ko83_pSel_in_pPoly` | `theorem` | `L253` |
| `Stage2b-DerandSpace` | `PNP/ClockedClassSoundnessRepairStage2bAtlas.lean` | `clocked_stage2b_legacy_refutation_ledger` | `theorem` | `L95` |
| `Stage2b-DerandSpace` | `PNP/ClockedSpaceDoronTellAndDPTW25Repair.lean` | `dptw25_unclocked_uspace_isolation_collapse` | `theorem` | `L1817` |
| `Stage2b-DerandSpace` | `PNP/ClockedPratt75PrimalityRepair.lean` | `pratt75_succinct_np_total_collapse` | `theorem` | `L339` |
| `Stage2b-DerandSpace` | `PNP/ClockedPratt75PrimalityRepair.lean` | `clocked_pratt75_nat_np_countable_diag` | `theorem` | `L1560` |
| `Stage2b-DerandSpace` | `PNP/ClockedDerandCRTYAndLiuPassRepair.lean` | `clocked_liupass23_char_equiv` | `theorem` | `L2255` |
| `Stage2b-DerandSpace` | `PNP/ClockedSpaceDoronTellAndDPTW25Repair.lean` | `clocked_doronTell23_catalytic_1plus_derand` | `theorem` | `L1761` |
| `Stage2b-DerandSpace` | `PNP/ClockedSpaceDoronTellAndDPTW25Repair.lean` | `clocked_dptw25_uspace_isolation_implies_nspace_eq_uspace` | `theorem` | `L2252` |
| `Stage2b-DerandSpace` | `PNP/ClockedILW23AvoidAMAndPratt75Repair.lean` | `clocked_oneQuery_avoid_in_am_inter_coam` | `theorem` | `L1594` |
| `Stage2b-DerandSpace` | `PNP/ClockedPratt75PrimalityRepair.lean` | `clocked_pratt75_primes_in_np_inter_conp` | `theorem` | `L1535` |
| `Stage2b-DerandSpace` | `PNP/ClockedPratt75PrimalityRepair.lean` | `clocked_pratt75_concrete_witnesses_and_carmichael561` | `theorem` | `L1612` |
| `Stage2d-ProofV10` | `PNP/ClockedAADK25ProofAnalysisRefutationAndCore.lean` | `aadk25_unclocked_papDecider_collapses_all` | `theorem` | `L201` |
| `Stage2d-ProofV10` | `PNP/ClockedAADK25ProofAnalysisRefutationAndCore.lean` | `cantor_anti_collapse_bmPolyTimeFn` | `theorem` | `L2158` |
| `Stage2d-ProofV10` | `PNP/NonstandardV10CutFoldingRepair.lean` | `khaniki22_idempotent_natPair_mul_le_mul_refuted` | `theorem` | `L141` |
| `Stage2d-ProofV10` | `PNP/ClockedAADK25ProofAnalysisReanchor.lean` | `clocked_aadk25_prop_3_6` | `theorem` | `L662` |
| `Stage2d-ProofV10` | `PNP/ClockedAADK25ProofAnalysisReanchor.lean` | `clocked_aadk25_theorem_8_2` | `theorem` | `L1035` |
| `Stage2d-ProofV10` | `PNP/ClockedAADK25ProofAnalysisReanchor.lean` | `clocked_aadk25_corollary_9_11` | `theorem` | `L1438` |
| `Stage2d-ProofV10` | `PNP/NonstandardV10CutFoldingRepair.lean` | `repaired_khaniki_v10_model_falsifies_tauNW` | `theorem` | `L2623` |
| `Stage2e-Catalytic` | `PNP/ClockedClassSoundnessRepairStage2eAtlas.lean` | `stage2e_all_six_legacy_refutations` | `theorem` | `L89` |
| `Stage2e-Catalytic` | `PNP/ClockedClassSoundnessRepairStage2eAtlas.lean` | `stage2e_all_six_clocked_anti_collapse` | `theorem` | `L117` |
| `Stage2e-Catalytic` | `PNP/ClockedStage2eRefutationsAndCatalyticCore.lean` | `clocked_cat_t0_cannot_decide_parity` | `theorem` | `L1977` |
| `Stage2e-Catalytic` | `PNP/ClockedFMST25LossyCompressionRepair.lean` | `clocked_fmst25_t0_blindness` | `theorem` | `L2329` |
| `Stage2e-Catalytic` | `PNP/ClockedStage2eRefutationsAndCatalyticCore.lean` | `clocked_l_subset_cl` | `theorem` | `L2003` |
| `Stage2e-Catalytic` | `PNP/ClockedFMST25LossyCompressionRepair.lean` | `clocked_cnl_subset_zpp` | `theorem` | `L2217` |
| `Stage2e-Catalytic` | `PNP/ClockedFMST25HammingBlockRepair.lean` | `clocked_fmst25_hamming_block_compression` | `theorem` | `L2047` |
| `Stage2e-Catalytic` | `PNP/ClockedFMST25LossyCompressionRepair.lean` | `clocked_fmst25_const_lossy_cl_equiv` | `theorem` | `L3389` |
| `Stage2e-Catalytic` | `PNP/ClockedGW02AndGGR13DerandRepair.lean` | `clocked_gw02_bpp_to_heur_p_from_short_seed_extractor` | `theorem` | `L2067` |
| `Stage2e-Catalytic` | `PNP/ClockedGW02AndGGR13DerandRepair.lean` | `clocked_ggr13_psbpp_eq_fp_iff_prbpp_eq_prp` | `theorem` | `L3157` |
| `Stage2e-Catalytic` | `PNP/ClockedBerman80Chan16KRRRepair.lean` | `clocked_krr_one_round_requires_subexp_pir` | `theorem` | `L1727` |
| `Stage2fA-Cook74Heller86` | `PNP/ClockedClassSoundnessRepairStage2fAAtlas.lean` | `stage2fa_legacy_collapse_refutations_atlas` | `theorem` | `L107` |
| `Stage2fA-Cook74Heller86` | `PNP/ClockedCook74SpaceTimeTMRepairCore.lean` | `refute_cook74_inP_SpaceTime_universal` | `theorem` | `L222` |
| `Stage2fA-Cook74Heller86` | `PNP/ClockedHeller86BPPExpRepairCore.lean` | `refute_heller86_emptyOracle_all_computable` | `theorem` | `L44` |
| `Stage2fA-Cook74Heller86` | `PNP/ClockedHeller86BPPExpRepairCore.lean` | `clocked_heller86_all9_cantor_anti_collapse` | `theorem` | `L1148` |
| `Stage2fA-Cook74Heller86` | `PNP/ClockedGameInductionAndAlgebrizationIPRepairCore.lean` | `clocked_giK_strictly_below_pspace_oracle` | `theorem` | `L747` |
| `Stage2fA-Cook74Heller86` | `PNP/ClockedGameInductionAndAlgebrizationIPRepairCore.lean` | `clocked_sumcheck_algOracleMachine_algebrizes` | `theorem` | `L1424` |
| `Stage2fA-Cook74Heller86` | `PNP/ClockedCook74ReductionCore.lean` | `clocked_cook74_path_systems_p_complete` | `theorem` | `L1950` |
| `Stage2fA-Cook74Heller86` | `PNP/ClockedHeller86OracleCollapseCore.lean` | `clocked_heller86_oracle_bpp_eq_nexp` | `theorem` | `L3405` |
| `Stage2fA-Cook74Heller86` | `PNP/ClockedHeller86AndCatalyticSiblingsRepairCore.lean` | `inBM_L_subset_clockedInCatLogspace` | `theorem` | `L1272` |
| `Stage2fB-OS17IW01` | `PNP/ClockedClassSoundnessRepairStage2fBAtlas.lean` | `clocked_repair_legacy_refutations_atlas` | `theorem` | `L102` |
| `Stage2fB-OS17IW01` | `PNP/ClockedOS17AndCLORS23PseudodetRepairBase.lean` | `clocked_os17_t0_blindness` | `theorem` | `L894` |
| `Stage2fB-OS17IW01` | `PNP/ClockedCT21CTW23TargetedDerandRepairCore.lean` | `clocked_polyCAPP_t_le_1_isEmpty` | `theorem` | `L1165` |
| `Stage2fB-OS17IW01` | `PNP/ClockedCT21CTW23TargetedDerandRepairCore.lean` | `clocked_ct_cantor_anti_collapse` | `theorem` | `L1351` |
| `Stage2fB-OS17IW01` | `PNP/ClockedOS17AndCLORS23PseudodetRepairCore.lean` | `clocked_os17_win_win_dichotomy` | `theorem` | `L1618` |
| `Stage2fB-OS17IW01` | `PNP/ClockedOS17AndCLORS23PseudodetRepairCore.lean` | `clocked_clors23_io_pseudodet_primes_bridge` | `theorem` | `L1704` |
| `Stage2fB-OS17IW01` | `PNP/ClockedCT21CTW23TargetedDerandRepairCore.lean` | `clocked_ctw23_capp_implies_ae_refutation` | `theorem` | `L2171` |
| `Stage2fB-OS17IW01` | `PNP/ClockedCT21CTW23TargetedDerandRepairCore.lean` | `clocked_ct23_superfast_ma_am_derand` | `theorem` | `L2595` |
| `Stage2fB-OS17IW01` | `PNP/ClockedIW01BFNWUniformSubexpRepairCore.lean` | `clocked_iw01_win_win_case_split` | `theorem` | `L1632` |
| `Stage2g-Lee02PolyMethod` | `PNP/ClockedClassSoundnessRepairStage2gAtlas.lean` | `legacy_collapse_ledger_atlas` | `theorem` | `L84` |
| `Stage2g-Lee02PolyMethod` | `PNP/ClockedLee02CFGParsingAndBMMRepairCore.lean` | `lee02_legacy_equivalence_vacuous_collapse` | `theorem` | `L114` |
| `Stage2g-Lee02PolyMethod` | `PNP/ClockedAllender87PPrintableAndPRGRepairCore.lean` | `allender87_legacy_all_polySparse_collapse` | `theorem` | `L121` |
| `Stage2g-Lee02PolyMethod` | `PNP/ClockedWilliamsPolyMethodAndONPRepairCore.lean` | `clockedBatchSAT_zero_budget_falsified` | `theorem` | `L190` |
| `Stage2g-Lee02PolyMethod` | `PNP/ClockedWilliamsPolyMethodAndONPRepairCore.lean` | `clocked_bm_om_lattice_anti_collapse` | `theorem` | `L672` |
| `Stage2g-Lee02PolyMethod` | `PNP/ClockedLee02CFGParsingAndBMMRepairCore.lean` | `clocked_lee02_cfg_to_bmm_subcubic` | `theorem` | `L3371` |
| `Stage2g-Lee02PolyMethod` | `PNP/ClockedAllender87PPrintableAndPRGRepairCore.lean` | `clocked_allender87_log_seed_bpp_in_p` | `theorem` | `L2702` |
| `Stage2g-Lee02PolyMethod` | `PNP/ClockedAllender87PPrintableAndPRGRepairCore.lean` | `clocked_allender87_prg_implies_not_in_ppoly` | `theorem` | `L2691` |
| `Stage2g-Lee02PolyMethod` | `PNP/ClockedWilliamsPolyMethodAndONPRepairCore.lean` | `clocked_mw18_poly_method_and_capp_bridge` | `theorem` | `L415` |
| `Stage2g-Lee02PolyMethod` | `PNP/ClockedWilliamsPolyMethodAndONPRepairCore.lean` | `clocked_uniform_bm_om_synthesis` | `theorem` | `L597` |
| `Stage2h-KST92ParallelKt` | `PNP/ClockedClassSoundnessRepairStage2hAtlas.lean` | `stage2h_legacy_collapse_ledger_atlas` | `theorem` | `L79` |
| `Stage2h-KST92ParallelKt` | `PNP/ClockedKST92GapPBasisAndRefutationRepairCore.lean` | `kst92_gapPBasis_universal_collapse` | `theorem` | `L99` |
| `Stage2h-KST92ParallelKt` | `PNP/ClockedParallelKtAndSNARGRepairCore.lean` | `parallelKt_erratum_generatorSuccinctArg_bound_violated` | `theorem` | `L272` |
| `Stage2h-KST92ParallelKt` | `PNP/ClockedBGH90AndPichCountingRepairCore.lean` | `bgh90_legacy_inPSpaceCounting_collapses_length_langs` | `theorem` | `L104` |
| `Stage2h-KST92ParallelKt` | `PNP/ClockedKST92GapPBasisAndRefutationRepairCore.lean` | `clocked_kst92_SPP_low_for_GapP` | `theorem` | `L1670` |
| `Stage2h-KST92ParallelKt` | `PNP/ClockedKST92GapPBasisAndRefutationRepairCore.lean` | `clocked_kst92_gi_in_LWPP` | `theorem` | `L3203` |
| `Stage2h-KST92ParallelKt` | `PNP/ClockedParallelKtAndSNARGRepairCore.lean` | `clocked_succinct_argument_iff_unprovable_lb` | `theorem` | `L1743` |
| `Stage2h-KST92ParallelKt` | `PNP/ClockedBGH90AndPichCountingRepairCore.lean` | `clocked_bgh90_counting_classes_in_pspace` | `theorem` | `L398` |
| `Stage2h-KST92ParallelKt` | `PNP/ClockedBGH90AndPichCountingRepairCore.lean` | `clocked_ief_superpoly_lb_implies_sharpP_not_in_fppoly` | `theorem` | `L1297` |
| `Stage2h-KST92ParallelKt` | `PNP/ClockedBGH90AndPichCountingRepairCore.lean` | `clocked_fll23_solver_transfers_to_inBM_P` | `theorem` | `L1947` |
| `Stage2i-ResXorSETH` | `PNP/ClockedResXorSETHRepairCore.lean` | `clockedKSAT_cannot_run_in_zero_steps` | `theorem` | `L502` |
| `Stage2i-ResXorSETH` | `PNP/ClockedResXorSETHRepairCore.lean` | `solve2SAT_correct` | `theorem` | `L1534` |
| `Stage2i-ResXorSETH` | `PNP/ClockedResXorSETHRepairCore.lean` | `clocked_ei25_seth_implies_bounded_depth_resxor_exp_lb` | `theorem` | `L1579` |
| `Stage2i-ResXorSETH` | `PNP/ClockedClassSoundnessRepairStage2iAtlas.lean` | `stage2i_repaired_resxor_transfer_and_stifling_ledger` | `theorem` | `L156` |
| `Stage2j-SymVNP` | `PNP/ClockedSymVNPRepairCore.lean` | `clocked_symVNP_not_collapse_step` | `theorem` | `L1394` |
| `Stage2j-SymVNP` | `PNP/ClockedSymVNPRepairCore.lean` | `clocked_symVNP_not_collapse_exp` | `theorem` | `L1426` |
| `Stage2j-SymVNP` | `PNP/ClockedSymVNPRepairCore.lean` | `inSymVP_subset_clockedInSymVNP` | `theorem` | `L888` |
| `Stage2j-SymVNP` | `PNP/ClockedSymVNPRepairCore.lean` | `clocked_perm_in_symVNP` | `theorem` | `L1206` |
| `Stage2j-SymVNP` | `PNP/ClockedSymVNPRepairCore.lean` | `clocked_det_in_symVP_and_perm_in_symVNP_not_symVP` | `theorem` | `L1219` |
| `Stage2j-SymVNP` | `PNP/ClockedSymVNPRepairCore.lean` | `clocked_symVNP_strictly_stronger_than_legacy` | `theorem` | `L1478` |

### 3.7 Pre-Existing Tracked Repository Modules, Legacy Carriers, and Audit Symbols (22 cited identifiers)

These symbols reside in tracked repository files committed prior to `0ad92016` (or represent inductive constructors inside the `285` modules) and are referenced in `main.tex` as machine kernels, legacy unclocked carriers audited by Track 6, or audit infrastructure:

| Identifier | Tracked File | Role | Anchor |
|---|---|---|---|
| `BinaryMachine` | `PNP/BinaryMachine.lean` | pre-existing module | `-` |
| `OfflineSpaceTM` | `PNP/SHL65OfflineSpaceTMCore.lean` | structure | `L149` |
| `OracleTapeMachine` | `PNP/OracleTapeMachine.lean` | pre-existing module | `-` |
| `KoszulFlatteningTensorCore` | `PNP/KoszulFlatteningTensorCore.lean` | pre-existing module | `-` |
| `InSPP` | `PNP/AK06UniqueSGSTableAndSPPCore.lean` | def | `L1102` |
| `InPSPACE` | `PNP/CF91A5CommutatorAndSafeStorageCore.lean` | def | `L1880` |
| `InPublicCoinIP` | `PNP/FL93PublicCoinInteractiveCore.lean` | def | `L958` |
| `InATISP` | `PNP/FL93PublicCoinInteractiveCore.lean` | def | `L1231` |
| `InNC` | `PNP/FL93InteractiveAlternationTheorem.lean` | def | `L112` |
| `InCNL` | `PNP/BKLS16CatalyticNondetAndHierarchyCore.lean` | def | `L229` |
| `InCatLogspace` | `PNP/DalLagoSchoeppLogspaceGoICore.lean` | def | `L887` |
| `InHeurPOnSlice` | `PNP/GW02PairwiseExtractorAndAvgBPPDerandCore.lean` | def | `L413` |
| `InSTA_Pres` | `PNP/Berman80AlternatingComplexityTheorem.lean` | def | `L595` |
| `InAlgIP` | `PNP/MachineAlgebrizationCore.lean` | def | `L711` |
| `InSymVNP` | `PNP/DawarPagoSeppeltSymVPCore.lean` | def | `L512` |
| `InP_SpaceTime` | `PNP/Cook74PCompletenessAndTradeoffTheorem.lean` | def | `L1124` |
| `GapPBasis` | `PNP/KST92StabilizerTowerAndGapPCore.lean` | structure | `L1686` |
| `BinaryMachine.Program` | `PNP/BinaryMachine.lean` | abbrev | `L63` |
| `RuzzoATM` | `PNP/Ruzzo81UniformCircuitCore.lean` | structure | `L762` |
| `.mulPair` | `PNP/ClockedSymVNPRepairCore.lean` | constructor | `L169` |
| `.mulSet` | `PNP/ClockedSymVNPRepairCore.lean` | constructor | `L171` |
| `PNP.Audit.checkModules` | `PNP/AuditSupport.lean` | def | `L30` |

---

## 4. Primary-Literature Errata Index, Clocked Soundness Program, and Citation Hygiene

### 4.1 Curated Primary-Literature Errata Counterexamples and Repairs (Table 3 of `main.tex`)

All `28` curated errata rows in Table 3 of `main.tex` pair a formal Lean 4 counterexample refuting the printed statement with a verified repaired theorem in the same cluster. Every declaration and line number in Table 3 is included in the verified Section 3 tables above.

### 4.2 Clocked Complexity Soundness Repair Program (Track 6: Stages 2 and 2b--2j)

Track 6 (`10` stages, `61` modules, `133,017` LoC, `26,779` owned declarations, `99.44%` computable, `43/61` zero-Mathlib) follows a strictly additive three-part contract without mutating historical legacy files:

1. **Formal additive refutation** proving that each legacy unclocked existential class collapses universally (or trivializes hypotheses such as unclocked `SETH`).
2. **Strictly `Type 0`, countable, resource-charged replacement kernel** (`BinaryMachine.Program`, `OfflineSpaceTM`, `ClockedTapeATM`, `RuzzoATM`, `ClockedCatTM`, `OracleTapeMachine`, `ClockedBMMSolver`, `SymKernelCircuit`, `ClockedKSATAlgo`) accompanied by Cantor diagonalization or root-counting anti-collapse and `T = 0` / `T <= 1` prefix-blindness theorems.
3. **Complete theorem re-anchoring** re-proving inclusions, completeness reductions, lowness results, win-win derandomization dichotomies, and oracle/algebraic separations over the sound clocked carriers.

### 4.3 Frozen Source-Docstring Bibliographic Corrections

Because source modules at `c05b0231` are frozen, four minor bibliographic metadata discrepancies discovered during live Crossref/DataCite verification of `references.bib` are corrected in `references.bib` and recorded transparently here and in Section 8.2 of `main.tex`:

1. **`CKV24` (`10.4230/LIPIcs.ITCS.2024.27`):** DataCite author is *Abhranil Chatterjee* (frozen source headers write "Pranjal Chatterjee").
2. **`ClockedFL93*` (`Ruzzo 1981`):** Correct JCSS DOI is `10.1016/0022-0000(81)90038-6` (frozen headers cite `10.1016/0022-0000(81)90033-7`, which belongs to Wegman--Carter 1981).
3. **`HPV24` (`Pyne--Vadhan 2021` / `Hoza--Pyne--Vadhan 2024`):** COCOON 2021 (`10.1007/978-3-030-89543-3_1`) is authored by Pyne and Vadhan; Hoza joined for the Algorithmica 2024 journal version (`10.1007/s00453-024-01251-2`).
4. **`BGH92` (`Beigel--Gill 1992`):** TCS 1992 (`10.1016/0304-3975(92)90084-s`) is authored by Beigel and Gill (Hertrampf coauthored the STACS 1990 preliminary version).

