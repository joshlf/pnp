/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BEGY19RepairedNextFarkasCore

/-!
# Case-1 (`w* ≤ 2m`) Farkas Reflection Theorem for Repaired `[BEGY-E5]` / `[BEGY-E5b]` (BEGY '19 §4)

Kernel-checked pure-Lean Farkas infeasibility proof `arith_case1_repaired` covering all `144` sound
case-splits when Alice or Bob exhausts uncorrupted longest-chain rounds inside the `2*m`-round prefix.

Reference: Mark Braverman, Klim Efremenko, Ran Gelles, and Michael A. Yitayew, *Optimal Short-Circuit
Resilient Formulas* (*CCC 2019*, LIPIcs Vol. 137, pp. 10:1–10:22,
`https://doi.org/10.4230/LIPIcs.CCC.2019.10`; full version `arXiv:1807.05014v2`,
`https://doi.org/10.48550/arXiv.1807.05014`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PNP.BEGY19RepairedNextFarkas

open FarkasPos

private structure BranchC1 where
  isAlice : Bool
  lMode : Nat
  strad : Bool
  uS_first : Bool
  uO_first : Bool
  oMode : Nat

private def tblC1 : Nat → Bool × LinForm × LinForm
  | 0 => (true, (0, [(.H, 1)]), (1, []))
  | 1 => (false, (2, []), (0, [(.H, 1)]))
  | 2 => (false, (3, []), (0, [(.H, 1)]))
  | 3 => (true, (0, [((.O (.I .H)), 1), ((.I (.I .H)), 1)]), (1, [((.O (.O (.O (.I .H)))), 1),
      ((.I (.O (.O (.I .H)))), 1)]))
  | 4 => (true, (0, [((.O (.I .H)), 1), ((.I (.I .H)), 1)]), (0, [((.O (.O (.O (.I .H)))), 1),
      ((.I (.O (.O (.I .H)))), 1)]))
  | 5 => (false, (0, [((.O (.I .H)), 1)]), (0, [((.I (.O (.O (.I .H)))), 1)]))
  | 6 => (false, (0, [((.O (.I .H)), 2)]), (0, [(.H, 1), ((.I (.O (.O (.I .H)))), 2)]))
  | 7 => (false, (1, [((.O (.I .H)), 2)]), (0, [(.H, 1), ((.I (.O (.O (.I .H)))), 2)]))
  | 8 => (true, (0, [((.O (.I .H)), 1), ((.I (.I .H)), 1), ((.O (.O (.I .H))), 1), ((.I (.O (.I .H))), 1)]), (0,
      [((.I .H), 1)]))
  | 9 => (true, (0, [((.O (.O (.O (.I .H)))), 1), ((.I (.O (.O (.I .H)))), 1), ((.O (.I (.O (.I .H)))), 1),
      ((.I (.I (.O (.I .H)))), 1)]), (0, [((.I .H), 1)]))
  | 10 => (true, (0, [((.I (.O (.O (.O (.I .H))))), 2), ((.I (.O (.I (.O (.I .H))))), 1),
      ((.O (.I (.I (.O (.I .H))))), 1), ((.I (.O (.I (.I (.I .H))))), 2), ((.O (.I (.I (.I (.I .H))))), 2),
      ((.I (.I (.I (.I (.I .H))))), 3), ((.O (.O (.O (.O (.O (.I .H)))))), 3), ((.I (.O (.O (.O (.O (.I .H)))))),
      3), ((.O (.I (.O (.O (.O (.I .H)))))), 3), ((.I (.I (.O (.I (.O (.I .H)))))), 3),
      ((.O (.O (.I (.I (.O (.I .H)))))), 3), ((.I (.O (.I (.I (.O (.I .H)))))), 3),
      ((.O (.I (.I (.I (.O (.I .H)))))), 3)]), (0, [((.I .H), 3)]))
  | 11 => (true, (0, [((.O (.I (.I .H))), 1), ((.I (.I (.I .H))), 1)]), (0, [((.I (.O (.O (.O (.I .H))))), 1),
      ((.I (.O (.I (.O (.I .H))))), 1), ((.I (.O (.I (.I (.I .H))))), 1), ((.O (.I (.I (.I (.I .H))))), 1),
      ((.I (.I (.I (.I (.I .H))))), 2), ((.O (.O (.O (.O (.O (.I .H)))))), 2), ((.I (.O (.O (.O (.O (.I .H)))))),
      2), ((.O (.I (.O (.O (.O (.I .H)))))), 2), ((.I (.I (.O (.I (.O (.I .H)))))), 1),
      ((.O (.O (.I (.I (.O (.I .H)))))), 1), ((.I (.O (.I (.I (.O (.I .H)))))), 1),
      ((.O (.I (.I (.I (.O (.I .H)))))), 1)]))
  | 12 => (true, (0, [((.O (.O (.I (.I .H)))), 1), ((.I (.O (.I (.I .H)))), 1)]), (0,
      [((.I (.O (.O (.O (.I .H))))), 1), ((.O (.I (.I (.O (.I .H))))), 1), ((.I (.O (.I (.I (.I .H))))), 1),
      ((.O (.I (.I (.I (.I .H))))), 1), ((.I (.I (.I (.I (.I .H))))), 1), ((.O (.O (.O (.O (.O (.I .H)))))), 1),
      ((.I (.O (.O (.O (.O (.I .H)))))), 1), ((.O (.I (.O (.O (.O (.I .H)))))), 1),
      ((.I (.I (.O (.I (.O (.I .H)))))), 2), ((.O (.O (.I (.I (.O (.I .H)))))), 2),
      ((.I (.O (.I (.I (.O (.I .H)))))), 2), ((.O (.I (.I (.I (.O (.I .H)))))), 2)]))
  | 13 => (false, (0, [(.H, 1), ((.I (.I .H)), 1), ((.I (.O (.I .H))), 1), ((.I (.I (.I .H))), 1)]), (0,
      [((.I .H), 1)]))
  | 14 => (false, (0, [(.H, 1), ((.I (.O (.O (.I .H)))), 1), ((.I (.I (.O (.I .H)))), 1),
      ((.I (.O (.I (.I .H)))), 1)]), (0, [((.I .H), 1)]))
  | 15 => (false, (0, [((.O (.I (.I (.O (.I .H))))), 1)]), (0, [((.I (.O (.I (.O (.I .H))))), 1)]))
  | 16 => (false, (0, [((.I (.O (.I (.O (.I .H))))), 1)]), (1, []))
  | 17 => (false, (0, [((.I (.O (.I (.O (.I .H))))), 1)]), (0, [((.O (.I (.I (.O (.I .H))))), 1)]))
  | 18 => (false, (0, [((.O (.I (.I (.O (.I .H))))), 1)]), (1, []))
  | 19 => (false, (0, [((.O (.I (.I (.I .H)))), 1)]), (0, [((.I (.O (.I .H))), 1)]))
  | 20 => (false, (0, [((.I (.I (.I (.I .H)))), 1)]), (0, [((.I (.I (.I .H))), 1)]))
  | 21 => (false, (0, [((.O (.O (.I .H))), 1), ((.O (.I (.I .H))), 1)]), (0, [((.O (.I (.I (.I .H)))), 1),
      ((.I (.I (.I (.I .H)))), 1)]))
  | 22 => (false, (0, [((.O (.O (.O (.O (.I .H))))), 1)]), (0, [((.I (.I (.I (.I .H)))), 1)]))
  | 23 => (false, (0, [((.O (.I .H)), 1), ((.O (.I (.I (.I .H)))), 1), ((.O (.O (.O (.O (.I .H))))), 1)]), (0,
      [((.I .H), 1)]))
  | 24 => (false, (0, [((.I (.I (.I (.I .H)))), 1), ((.I (.O (.O (.I (.I .H))))), 1),
      ((.O (.I (.O (.I (.I .H))))), 1), ((.I (.I (.O (.I (.I .H))))), 1)]), (0, [((.I (.I (.I .H))), 1),
      ((.O (.O (.O (.O (.I .H))))), 1)]))
  | 25 => (true, (0, [((.I (.O (.O (.O (.I .H))))), 1), ((.I (.I (.O (.I (.O (.I .H)))))), 1),
      ((.O (.O (.I (.I (.O (.I .H)))))), 1), ((.I (.O (.I (.I (.O (.I .H)))))), 1),
      ((.O (.I (.I (.I (.O (.I .H)))))), 1)]), (0, [((.I (.I (.I (.O (.I .H))))), 1),
      ((.O (.O (.O (.I (.I .H))))), 1), ((.I (.O (.O (.I (.I .H))))), 1), ((.O (.I (.O (.I (.I .H))))), 1),
      ((.I (.I (.O (.I (.I .H))))), 1), ((.O (.O (.I (.I (.I .H))))), 1)]))
  | 26 => (true, (0, [((.I (.O (.I (.I (.I .H))))), 1), ((.O (.I (.I (.I (.I .H))))), 1)]), (0,
      [((.I (.O (.I (.I (.I .H))))), 1), ((.O (.I (.I (.I (.I .H))))), 1)]))
  | 27 => (true, (0, [((.I (.O (.I (.I (.I .H))))), 1), ((.O (.I (.I (.I (.I .H))))), 1)]), (0,
      [((.I (.O (.O (.I (.O (.I .H)))))), 1), ((.O (.I (.O (.I (.O (.I .H)))))), 1)]))
  | 28 => (false, (0, [((.I (.I (.I (.O (.I .H))))), 1), ((.O (.O (.O (.I (.I .H))))), 1),
      ((.I (.O (.O (.I (.I .H))))), 1), ((.I (.O (.I (.I (.I .H))))), 1), ((.I (.I (.I (.I (.I .H))))), 2),
      ((.O (.O (.O (.O (.O (.I .H)))))), 1), ((.I (.O (.O (.O (.O (.I .H)))))), 1)]), (0, [((.O (.I (.I .H))),
      1)]))
  | 29 => (false, (0, [((.O (.I (.O (.I (.I .H))))), 1), ((.I (.I (.O (.I (.I .H))))), 1),
      ((.O (.O (.I (.I (.I .H))))), 1), ((.O (.I (.I (.I (.I .H))))), 1), ((.O (.O (.O (.O (.O (.I .H)))))), 1),
      ((.I (.O (.O (.O (.O (.I .H)))))), 1), ((.O (.I (.O (.O (.O (.I .H)))))), 2)]), (0, [((.I (.I (.I .H))),
      1)]))
  | 30 => (false, (0, [((.O (.O (.O (.I (.I .H))))), 1)]), (1, []))
  | 31 => (false, (0, [((.O (.O (.O (.I (.I .H))))), 1), ((.O (.O (.I (.I (.I .H))))), 1)]), (0,
      [((.I (.O (.O (.O (.O (.I .H)))))), 1)]))
  | 32 => (false, (0, [((.I (.O (.O (.I (.I .H))))), 1), ((.I (.I (.O (.I (.I .H))))), 1)]), (0,
      [((.O (.O (.O (.O (.O (.I .H)))))), 1), ((.O (.I (.O (.O (.O (.I .H)))))), 1)]))
  | 33 => (false, (0, [((.I (.I (.I (.O (.I .H))))), 1), ((.O (.O (.O (.I (.I .H))))), 1),
      ((.O (.O (.I (.I (.I .H))))), 1)]), (0, [((.I (.I .H)), 1), ((.I (.O (.I .H))), 1)]))
  | 34 => (false, (1, []), (0, [((.O (.O (.O (.I (.I .H))))), 1), ((.I (.O (.O (.I (.I .H))))), 1),
      ((.I (.O (.I (.I (.I .H))))), 1), ((.I (.I (.I (.I (.I .H))))), 1), ((.O (.O (.O (.O (.O (.I .H)))))),
      1)]))
  | 35 => (false, (0, [((.I (.I .H)), 1), ((.I (.O (.I .H))), 1)]), (0, [((.I (.I (.I (.O (.I .H))))), 1),
      ((.I (.O (.O (.O (.O (.I .H)))))), 1)]))
  | 36 => (true, (0, [((.O (.O (.O (.I (.I .H))))), 1), ((.I (.O (.O (.I (.I .H))))), 1),
      ((.I (.O (.I (.I (.I .H))))), 1), ((.I (.I (.I (.I (.I .H))))), 1), ((.O (.O (.O (.O (.O (.I .H)))))),
      1)]), (0, []))
  | 37 => (true, (0, [((.I (.O (.O (.O (.I .H))))), 1), ((.I (.I (.I (.I (.I .H))))), 1),
      ((.O (.O (.O (.O (.O (.I .H)))))), 1), ((.I (.O (.O (.O (.O (.I .H)))))), 1),
      ((.O (.I (.O (.O (.O (.I .H)))))), 1)]), (0, [((.I (.I (.O (.O (.O (.I .H)))))), 1),
      ((.O (.O (.I (.O (.O (.I .H)))))), 1), ((.I (.O (.I (.O (.O (.I .H)))))), 1),
      ((.O (.I (.I (.O (.O (.I .H)))))), 1), ((.I (.I (.I (.O (.O (.I .H)))))), 1),
      ((.O (.O (.O (.I (.O (.I .H)))))), 1)]))
  | 38 => (false, (0, [((.I (.I (.O (.O (.O (.I .H)))))), 1), ((.O (.O (.I (.O (.O (.I .H)))))), 1),
      ((.I (.O (.I (.O (.O (.I .H)))))), 1), ((.I (.O (.O (.I (.O (.I .H)))))), 1),
      ((.I (.I (.O (.I (.O (.I .H)))))), 2), ((.O (.O (.I (.I (.O (.I .H)))))), 1),
      ((.I (.O (.I (.I (.O (.I .H)))))), 1)]), (0, [((.O (.O (.I (.I .H)))), 1)]))
  | 39 => (false, (0, [((.O (.I (.I (.O (.O (.I .H)))))), 1), ((.I (.I (.I (.O (.O (.I .H)))))), 1),
      ((.O (.O (.O (.I (.O (.I .H)))))), 1), ((.O (.I (.O (.I (.O (.I .H)))))), 1),
      ((.O (.O (.I (.I (.O (.I .H)))))), 1), ((.I (.O (.I (.I (.O (.I .H)))))), 1),
      ((.O (.I (.I (.I (.O (.I .H)))))), 2)]), (0, [((.I (.O (.I (.I .H)))), 1)]))
  | 40 => (false, (0, [((.O (.O (.I (.O (.O (.I .H)))))), 1)]), (1, []))
  | 41 => (false, (0, [((.O (.O (.I (.O (.O (.I .H)))))), 1), ((.O (.O (.O (.I (.O (.I .H)))))), 1)]), (0,
      [((.I (.O (.I (.I (.O (.I .H)))))), 1)]))
  | 42 => (false, (0, [((.I (.O (.I (.O (.O (.I .H)))))), 1), ((.I (.I (.I (.O (.O (.I .H)))))), 1)]), (0,
      [((.O (.O (.I (.I (.O (.I .H)))))), 1), ((.O (.I (.I (.I (.O (.I .H)))))), 1)]))
  | 43 => (false, (0, [((.I (.I (.O (.O (.O (.I .H)))))), 1), ((.O (.O (.I (.O (.O (.I .H)))))), 1),
      ((.O (.O (.O (.I (.O (.I .H)))))), 1)]), (0, [((.I (.O (.O (.I .H)))), 1), ((.I (.I (.O (.I .H)))), 1)]))
  | 44 => (false, (1, []), (0, [((.O (.O (.I (.O (.O (.I .H)))))), 1), ((.I (.O (.I (.O (.O (.I .H)))))), 1),
      ((.I (.O (.O (.I (.O (.I .H)))))), 1), ((.I (.I (.O (.I (.O (.I .H)))))), 1),
      ((.O (.O (.I (.I (.O (.I .H)))))), 1)]))
  | 45 => (false, (0, [((.I (.O (.O (.I .H)))), 1), ((.I (.I (.O (.I .H)))), 1)]), (0,
      [((.I (.I (.O (.O (.O (.I .H)))))), 1), ((.I (.O (.I (.I (.O (.I .H)))))), 1)]))
  | 46 => (true, (0, [((.O (.O (.I (.O (.O (.I .H)))))), 1), ((.I (.O (.I (.O (.O (.I .H)))))), 1),
      ((.I (.O (.O (.I (.O (.I .H)))))), 1), ((.I (.I (.O (.I (.O (.I .H)))))), 1),
      ((.O (.O (.I (.I (.O (.I .H)))))), 1)]), (0, []))
  | 47 => (true, (0, [((.I (.O (.I (.I (.I .H))))), 1), ((.O (.I (.I (.I (.I .H))))), 1),
      ((.O (.O (.I (.O (.O (.I .H)))))), 1), ((.I (.O (.I (.O (.O (.I .H)))))), 1),
      ((.I (.I (.I (.O (.O (.I .H)))))), 1), ((.O (.O (.O (.I (.O (.I .H)))))), 1),
      ((.I (.I (.O (.I (.O (.I .H)))))), 1), ((.O (.O (.I (.I (.O (.I .H)))))), 1),
      ((.I (.O (.I (.I (.O (.I .H)))))), 1), ((.O (.I (.I (.I (.O (.I .H)))))), 1)]), (0, []))
  | 48 => (false, (0, [((.O (.I (.O (.I .H)))), 1)]), (0, [((.O (.I (.I (.O (.O (.I .H)))))), 1)]))
  | 49 => (false, (0, [((.I (.O (.O (.I .H)))), 1)]), (0, [((.O (.I (.I (.O (.O (.I .H)))))), 1)]))
  | 50 => (false, (0, [((.I (.O (.O (.I .H)))), 1), ((.I (.I (.O (.I .H)))), 1)]), (0,
      [((.I (.I (.O (.O (.O (.I .H)))))), 1), ((.O (.I (.I (.O (.O (.I .H)))))), 1)]))
  | _ => (false, (0, []), (0, []))

private def enC1 (b : BranchC1) : Nat → Bool
  | 0 => b.lMode == 0
  | 1 => b.lMode == 1
  | 2 => b.lMode == 2
  | 3 => b.isAlice && b.strad
  | 4 => !b.isAlice || !b.strad
  | 5 => b.isAlice && b.strad && b.lMode == 0
  | 6 => b.isAlice && b.strad && b.lMode != 0
  | 7 => !b.isAlice || !b.strad
  | 15 => b.isAlice
  | 16 => b.isAlice
  | 17 => !b.isAlice
  | 18 => !b.isAlice
  | 34 => b.uS_first
  | 35 => b.uS_first
  | 36 => !b.uS_first
  | 44 => b.uO_first
  | 45 => b.uO_first
  | 46 => !b.uO_first
  | 47 => b.oMode == 0
  | 48 => b.oMode == 1
  | 49 => b.oMode == 2
  | 50 => b.oMode == 3
  | n => Nat.blt n 51

private def envC1 (L m u1l c1l u1g c1g u2 c2 uOl cOl uOg cOg uO2 cO2 d1 d2 d2leM bothTT bothFF exSame exOpp rem1
    rem2 mS_1 uS_fb_u uS_fb_c cS_1 cS_fb_c cS_fb_u uS_ns_ff cS_ns_ff eS_uu eS_uc eS_cu eS_cc mO_1 uO_fb_u uO_fb_c
    cO_1 cO_fb_c cO_fb_u uO_ns_ff cO_ns_ff eO_uu eO_uc eO_cu eO_cc : Nat) : Nat → Nat
  | 0 => L
  | 1 => m
  | 2 => u1l
  | 3 => c1l
  | 4 => u1g
  | 5 => c1g
  | 6 => u2
  | 7 => c2
  | 8 => uOl
  | 9 => cOl
  | 10 => uOg
  | 11 => cOg
  | 12 => uO2
  | 13 => cO2
  | 14 => d1
  | 15 => d2
  | 16 => d2leM
  | 17 => bothTT
  | 18 => bothFF
  | 19 => exSame
  | 20 => exOpp
  | 21 => rem1
  | 22 => rem2
  | 23 => mS_1
  | 24 => uS_fb_u
  | 25 => uS_fb_c
  | 26 => cS_1
  | 27 => cS_fb_c
  | 28 => cS_fb_u
  | 29 => uS_ns_ff
  | 30 => cS_ns_ff
  | 31 => eS_uu
  | 32 => eS_uc
  | 33 => eS_cu
  | 34 => eS_cc
  | 35 => mO_1
  | 36 => uO_fb_u
  | 37 => uO_fb_c
  | 38 => cO_1
  | 39 => cO_fb_c
  | 40 => cO_fb_u
  | 41 => uO_ns_ff
  | 42 => cO_ns_ff
  | 43 => eO_uu
  | 44 => eO_uc
  | 45 => eO_cu
  | 46 => eO_cc
  | _ => 0

private theorem c1Row_0 (L : Nat)
    (hp : L = 1) :
    0 + (1 * L + (0)) =
    1 + (0) := by omega

private theorem c1Row_1 (L : Nat)
    (hp : 2 ≤ L) :
    2 + (0) ≤
    0 + (1 * L + (0)) := by omega

private theorem c1Row_2 (L : Nat)
    (hp : 3 ≤ L) :
    3 + (0) ≤
    0 + (1 * L + (0)) := by omega

private theorem c1Row_3 (u1l c1l uOl cOl : Nat)
    (hp : u1l + c1l = uOl + cOl + 1) :
    0 + (1 * u1l + (1 * c1l + (0))) =
    1 + (1 * uOl + (1 * cOl + (0))) := by omega

private theorem c1Row_4 (u1l c1l uOl cOl : Nat)
    (hp : u1l + c1l = uOl + cOl) :
    0 + (1 * u1l + (1 * c1l + (0))) =
    0 + (1 * uOl + (1 * cOl + (0))) := by omega

private theorem c1Row_5 (u1l cOl : Nat)
    (hp : u1l ≤ cOl) :
    0 + (1 * u1l + (0)) ≤
    0 + (1 * cOl + (0)) := by omega

private theorem c1Row_6 (L u1l cOl : Nat)
    (hp : 2 * u1l ≤ 2 * cOl + L) :
    0 + (2 * u1l + (0)) ≤
    0 + (1 * L + (2 * cOl + (0))) := by omega

private theorem c1Row_7 (L u1l cOl : Nat)
    (hp : 2 * u1l + 1 ≤ 2 * cOl + L) :
    1 + (2 * u1l + (0)) ≤
    0 + (1 * L + (2 * cOl + (0))) := by omega

private theorem c1Row_8 (m u1l c1l u1g c1g : Nat)
    (hp : u1l + c1l + u1g + c1g = m) :
    0 + (1 * u1l + (1 * c1l + (1 * u1g + (1 * c1g + (0))))) =
    0 + (1 * m + (0)) := by omega

private theorem c1Row_9 (m uOl cOl uOg cOg : Nat)
    (hp : uOl + cOl + uOg + cOg = m) :
    0 + (1 * uOl + (1 * cOl + (1 * uOg + (1 * cOg + (0))))) =
    0 + (1 * m + (0)) := by omega

private theorem c1Row_10 (m bothTT rem1 rem2 uS_ns_ff cS_ns_ff eS_uu eS_uc eS_cu eS_cc eO_uu eO_uc eO_cu eO_cc
    : Nat)
    (hp : 2 * bothTT + 2 * (uS_ns_ff + cS_ns_ff) + 3 * (eS_uu + eS_uc + eS_cu + eS_cc) + 3 * (eO_uu + eO_uc +
       eO_cu + eO_cc) + rem1 + rem2 = 3 * m) :
    0 + (2 * bothTT + (1 * rem1 + (1 * rem2 + (2 * uS_ns_ff + (2 * cS_ns_ff + (3 * eS_uu + (3 * eS_uc + (
      3 * eS_cu + (3 * eS_cc + (3 * eO_uu + (3 * eO_uc + (3 * eO_cu + (3 * eO_cc + (0)))))))))))))) =
    0 + (3 * m + (0)) := by omega

private theorem c1Row_11 (u2 c2 bothTT rem1 uS_ns_ff cS_ns_ff eS_uu eS_uc eS_cu eS_cc eO_uu eO_uc eO_cu eO_cc : Nat)
    (hp : u2 + c2 = bothTT + (uS_ns_ff + cS_ns_ff) + 2 * (eS_uu + eS_uc + eS_cu + eS_cc) + (eO_uu + eO_uc +
       eO_cu + eO_cc) + rem1) :
    0 + (1 * u2 + (1 * c2 + (0))) =
    0 + (1 * bothTT + (1 * rem1 + (1 * uS_ns_ff + (1 * cS_ns_ff + (2 * eS_uu + (2 * eS_uc + (2 * eS_cu + (
      2 * eS_cc + (1 * eO_uu + (1 * eO_uc + (1 * eO_cu + (1 * eO_cc + (0))))))))))))) := by omega

private theorem c1Row_12 (uO2 cO2 bothTT rem2 uS_ns_ff cS_ns_ff eS_uu eS_uc eS_cu eS_cc eO_uu eO_uc eO_cu eO_cc
    : Nat)
    (hp : uO2 + cO2 = bothTT + (uS_ns_ff + cS_ns_ff) + (eS_uu + eS_uc + eS_cu + eS_cc) + 2 * (eO_uu + eO_uc +
       eO_cu + eO_cc) + rem2) :
    0 + (1 * uO2 + (1 * cO2 + (0))) =
    0 + (1 * bothTT + (1 * rem2 + (1 * uS_ns_ff + (1 * cS_ns_ff + (1 * eS_uu + (1 * eS_uc + (1 * eS_cu + (
      1 * eS_cc + (2 * eO_uu + (2 * eO_uc + (2 * eO_cu + (2 * eO_cc + (0))))))))))))) := by omega

private theorem c1Row_13 (L m c1l c1g c2 : Nat)
    (hp : c1l + c1g + c2 + L ≤ m) :
    0 + (1 * L + (1 * c1l + (1 * c1g + (1 * c2 + (0))))) ≤
    0 + (1 * m + (0)) := by omega

private theorem c1Row_14 (L m cOl cOg cO2 : Nat)
    (hp : cOl + cOg + cO2 + L ≤ m) :
    0 + (1 * L + (1 * cOl + (1 * cOg + (1 * cO2 + (0))))) ≤
    0 + (1 * m + (0)) := by omega

private theorem c1Row_15 (rem1 rem2 : Nat)
    (hp : rem2 ≤ rem1) :
    0 + (1 * rem2 + (0)) ≤
    0 + (1 * rem1 + (0)) := by omega

private theorem c1Row_16 (rem1 : Nat)
    (hp : rem1 ≤ 1) :
    0 + (1 * rem1 + (0)) ≤
    1 + (0) := by omega

private theorem c1Row_17 (rem1 rem2 : Nat)
    (hp : rem1 ≤ rem2) :
    0 + (1 * rem1 + (0)) ≤
    0 + (1 * rem2 + (0)) := by omega

private theorem c1Row_18 (rem2 : Nat)
    (hp : rem2 ≤ 1) :
    0 + (1 * rem2 + (0)) ≤
    1 + (0) := by omega

private theorem c1Row_19 (c1g d1 : Nat)
    (hp : d1 ≤ c1g) :
    0 + (1 * d1 + (0)) ≤
    0 + (1 * c1g + (0)) := by omega

private theorem c1Row_20 (c2 d2 : Nat)
    (hp : d2 ≤ c2) :
    0 + (1 * d2 + (0)) ≤
    0 + (1 * c2 + (0)) := by omega

private theorem c1Row_21 (u1g u2 d1 d2 : Nat)
    (hp : u1g + u2 ≤ d1 + d2) :
    0 + (1 * u1g + (1 * u2 + (0))) ≤
    0 + (1 * d1 + (1 * d2 + (0))) := by omega

private theorem c1Row_22 (d2 d2leM : Nat)
    (hp : d2leM ≤ d2) :
    0 + (1 * d2leM + (0)) ≤
    0 + (1 * d2 + (0)) := by omega

private theorem c1Row_23 (m u1l d1 d2leM : Nat)
    (hp : u1l + d1 + d2leM ≤ m) :
    0 + (1 * u1l + (1 * d1 + (1 * d2leM + (0)))) ≤
    0 + (1 * m + (0)) := by omega

private theorem c1Row_24 (c2 d2 d2leM uS_fb_c cS_1 cS_fb_c : Nat)
    (hp : cS_1 + uS_fb_c + cS_fb_c + d2 ≤ c2 + d2leM) :
    0 + (1 * d2 + (1 * uS_fb_c + (1 * cS_1 + (1 * cS_fb_c + (0))))) ≤
    0 + (1 * c2 + (1 * d2leM + (0))) := by omega

private theorem c1Row_25 (bothTT mS_1 uS_fb_u uS_fb_c cS_1 cS_fb_c cS_fb_u eO_uu eO_uc eO_cu eO_cc : Nat)
    (hp : bothTT + (eO_uu + eO_uc + eO_cu + eO_cc) = mS_1 + uS_fb_u + uS_fb_c + cS_1 + cS_fb_c + cS_fb_u) :
    0 + (1 * bothTT + (1 * eO_uu + (1 * eO_uc + (1 * eO_cu + (1 * eO_cc + (0)))))) =
    0 + (1 * mS_1 + (1 * uS_fb_u + (1 * uS_fb_c + (1 * cS_1 + (1 * cS_fb_c + (1 * cS_fb_u + (
      0))))))) := by omega

private theorem c1Row_26 (uS_ns_ff cS_ns_ff : Nat)
    (hp : (uS_ns_ff + cS_ns_ff) = uS_ns_ff + cS_ns_ff) :
    0 + (1 * uS_ns_ff + (1 * cS_ns_ff + (0))) =
    0 + (1 * uS_ns_ff + (1 * cS_ns_ff + (0))) := by omega

private theorem c1Row_27 (uS_ns_ff cS_ns_ff uO_ns_ff cO_ns_ff : Nat)
    (hp : (uS_ns_ff + cS_ns_ff) = uO_ns_ff + cO_ns_ff) :
    0 + (1 * uS_ns_ff + (1 * cS_ns_ff + (0))) =
    0 + (1 * uO_ns_ff + (1 * cO_ns_ff + (0))) := by omega

private theorem c1Row_28 (u2 mS_1 uS_fb_u uS_fb_c uS_ns_ff eS_uu eS_uc eS_cu : Nat)
    (hp : mS_1 + uS_fb_u + uS_fb_c + uS_ns_ff + 2 * eS_uu + eS_uc + eS_cu ≤ u2) :
    0 + (1 * mS_1 + (1 * uS_fb_u + (1 * uS_fb_c + (1 * uS_ns_ff + (2 * eS_uu + (1 * eS_uc + (1 * eS_cu + (
      0)))))))) ≤
    0 + (1 * u2 + (0)) := by omega

private theorem c1Row_29 (c2 cS_1 cS_fb_c cS_fb_u cS_ns_ff eS_uc eS_cu eS_cc : Nat)
    (hp : cS_1 + cS_fb_c + cS_fb_u + cS_ns_ff + eS_cu + eS_cc + eS_uc + eS_cc ≤ c2) :
    0 + (1 * cS_1 + (1 * cS_fb_c + (1 * cS_fb_u + (1 * cS_ns_ff + (1 * eS_uc + (1 * eS_cu + (2 * eS_cc + (
      0)))))))) ≤
    0 + (1 * c2 + (0)) := by omega

private theorem c1Row_30 (uS_fb_u : Nat)
    (hp : uS_fb_u ≤ 1) :
    0 + (1 * uS_fb_u + (0)) ≤
    1 + (0) := by omega

private theorem c1Row_31 (uS_fb_u cS_fb_u eS_cu : Nat)
    (hp : uS_fb_u + cS_fb_u ≤ eS_cu) :
    0 + (1 * uS_fb_u + (1 * cS_fb_u + (0))) ≤
    0 + (1 * eS_cu + (0)) := by omega

private theorem c1Row_32 (uS_fb_c cS_fb_c eS_uc eS_cc : Nat)
    (hp : uS_fb_c + cS_fb_c ≤ eS_uc + eS_cc) :
    0 + (1 * uS_fb_c + (1 * cS_fb_c + (0))) ≤
    0 + (1 * eS_uc + (1 * eS_cc + (0))) := by omega

private theorem c1Row_33 (c1l c1g mS_1 uS_fb_u cS_fb_u : Nat)
    (hp : mS_1 + uS_fb_u + cS_fb_u ≤ c1l + c1g) :
    0 + (1 * mS_1 + (1 * uS_fb_u + (1 * cS_fb_u + (0)))) ≤
    0 + (1 * c1l + (1 * c1g + (0))) := by omega

private theorem c1Row_34 (uS_fb_u uS_fb_c uS_ns_ff eS_uu eS_uc : Nat)
    (hp : 1 ≤ uS_ns_ff + eS_uu + eS_uc + uS_fb_u + uS_fb_c) :
    1 + (0) ≤
    0 + (1 * uS_fb_u + (1 * uS_fb_c + (1 * uS_ns_ff + (1 * eS_uu + (1 * eS_uc + (0)))))) := by omega

private theorem c1Row_35 (c1l c1g mS_1 eS_cu : Nat)
    (hp : c1l + c1g ≤ mS_1 + eS_cu) :
    0 + (1 * c1l + (1 * c1g + (0))) ≤
    0 + (1 * mS_1 + (1 * eS_cu + (0))) := by omega

private theorem c1Row_36 (uS_fb_u uS_fb_c uS_ns_ff eS_uu eS_uc : Nat)
    (hp : uS_ns_ff + eS_uu + eS_uc + uS_fb_u + uS_fb_c = 0) :
    0 + (1 * uS_fb_u + (1 * uS_fb_c + (1 * uS_ns_ff + (1 * eS_uu + (1 * eS_uc + (0)))))) =
    0 + (0) := by omega

private theorem c1Row_37 (bothTT eS_uu eS_uc eS_cu eS_cc mO_1 uO_fb_u uO_fb_c cO_1 cO_fb_c cO_fb_u : Nat)
    (hp : bothTT + (eS_uu + eS_uc + eS_cu + eS_cc) = mO_1 + uO_fb_u + uO_fb_c + cO_1 + cO_fb_c + cO_fb_u) :
    0 + (1 * bothTT + (1 * eS_uu + (1 * eS_uc + (1 * eS_cu + (1 * eS_cc + (0)))))) =
    0 + (1 * mO_1 + (1 * uO_fb_u + (1 * uO_fb_c + (1 * cO_1 + (1 * cO_fb_c + (1 * cO_fb_u + (
      0))))))) := by omega

private theorem c1Row_38 (uO2 mO_1 uO_fb_u uO_fb_c uO_ns_ff eO_uu eO_uc eO_cu : Nat)
    (hp : mO_1 + uO_fb_u + uO_fb_c + uO_ns_ff + 2 * eO_uu + eO_uc + eO_cu ≤ uO2) :
    0 + (1 * mO_1 + (1 * uO_fb_u + (1 * uO_fb_c + (1 * uO_ns_ff + (2 * eO_uu + (1 * eO_uc + (1 * eO_cu + (
      0)))))))) ≤
    0 + (1 * uO2 + (0)) := by omega

private theorem c1Row_39 (cO2 cO_1 cO_fb_c cO_fb_u cO_ns_ff eO_uc eO_cu eO_cc : Nat)
    (hp : cO_1 + cO_fb_c + cO_fb_u + cO_ns_ff + eO_cu + eO_cc + eO_uc + eO_cc ≤ cO2) :
    0 + (1 * cO_1 + (1 * cO_fb_c + (1 * cO_fb_u + (1 * cO_ns_ff + (1 * eO_uc + (1 * eO_cu + (2 * eO_cc + (
      0)))))))) ≤
    0 + (1 * cO2 + (0)) := by omega

private theorem c1Row_40 (uO_fb_u : Nat)
    (hp : uO_fb_u ≤ 1) :
    0 + (1 * uO_fb_u + (0)) ≤
    1 + (0) := by omega

private theorem c1Row_41 (uO_fb_u cO_fb_u eO_cu : Nat)
    (hp : uO_fb_u + cO_fb_u ≤ eO_cu) :
    0 + (1 * uO_fb_u + (1 * cO_fb_u + (0))) ≤
    0 + (1 * eO_cu + (0)) := by omega

private theorem c1Row_42 (uO_fb_c cO_fb_c eO_uc eO_cc : Nat)
    (hp : uO_fb_c + cO_fb_c ≤ eO_uc + eO_cc) :
    0 + (1 * uO_fb_c + (1 * cO_fb_c + (0))) ≤
    0 + (1 * eO_uc + (1 * eO_cc + (0))) := by omega

private theorem c1Row_43 (cOl cOg mO_1 uO_fb_u cO_fb_u : Nat)
    (hp : mO_1 + uO_fb_u + cO_fb_u ≤ cOl + cOg) :
    0 + (1 * mO_1 + (1 * uO_fb_u + (1 * cO_fb_u + (0)))) ≤
    0 + (1 * cOl + (1 * cOg + (0))) := by omega

private theorem c1Row_44 (uO_fb_u uO_fb_c uO_ns_ff eO_uu eO_uc : Nat)
    (hp : 1 ≤ uO_ns_ff + eO_uu + eO_uc + uO_fb_u + uO_fb_c) :
    1 + (0) ≤
    0 + (1 * uO_fb_u + (1 * uO_fb_c + (1 * uO_ns_ff + (1 * eO_uu + (1 * eO_uc + (0)))))) := by omega

private theorem c1Row_45 (cOl cOg mO_1 eO_cu : Nat)
    (hp : cOl + cOg ≤ mO_1 + eO_cu) :
    0 + (1 * cOl + (1 * cOg + (0))) ≤
    0 + (1 * mO_1 + (1 * eO_cu + (0))) := by omega

private theorem c1Row_46 (uO_fb_u uO_fb_c uO_ns_ff eO_uu eO_uc : Nat)
    (hp : uO_ns_ff + eO_uu + eO_uc + uO_fb_u + uO_fb_c = 0) :
    0 + (1 * uO_fb_u + (1 * uO_fb_c + (1 * uO_ns_ff + (1 * eO_uu + (1 * eO_uc + (0)))))) =
    0 + (0) := by omega

private theorem c1Row_47 (uS_ns_ff cS_ns_ff uO_fb_u uO_fb_c cO_fb_c cO_fb_u eO_uu eO_uc eO_cu eO_cc : Nat)
    (hp : (uS_ns_ff + cS_ns_ff) + (eO_uu + eO_uc + eO_cu + eO_cc) + uO_fb_u + uO_fb_c + cO_fb_c + cO_fb_u = 0) :
    0 + (1 * uS_ns_ff + (1 * cS_ns_ff + (1 * uO_fb_u + (1 * uO_fb_c + (1 * cO_fb_c + (1 * cO_fb_u + (
      1 * eO_uu + (1 * eO_uc + (1 * eO_cu + (1 * eO_cc + (0))))))))))) =
    0 + (0) := by omega

private theorem c1Row_48 (uOg cO_1 : Nat)
    (hp : uOg ≤ cO_1) :
    0 + (1 * uOg + (0)) ≤
    0 + (1 * cO_1 + (0)) := by omega

private theorem c1Row_49 (cOl cO_1 : Nat)
    (hp : cOl ≤ cO_1) :
    0 + (1 * cOl + (0)) ≤
    0 + (1 * cO_1 + (0)) := by omega

private theorem c1Row_50 (cOl cOg mO_1 cO_1 : Nat)
    (hp : cOl + cOg ≤ mO_1 + cO_1) :
    0 + (1 * cOl + (1 * cOg + (0))) ≤
    0 + (1 * mO_1 + (1 * cO_1 + (0))) := by omega

private def c1Cert_0 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (10, false, 13), (3, false, 15), (1, false, 16), (3, false, 19), (3, false, 20), (5, false,
   21), (2, false, 23), (2, false, 24), (2, false, 33), (5, false, 44), (1, false, 45), (5, true, 0), (5, true,
   3), (3, true, 8)],
  [(3, true, 10), (5, true, 11), (2, false, 25), (5, true, 26), (5, true, 27), (1, true, 37), (7, false, 47)]
]
private def c1Cert_1 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (4, false, 13), (1, false, 14), (1, false, 15), (1, false, 19), (1, false, 20), (2, false, 21),
   (1, false, 23), (1, false, 24), (1, false, 33), (1, false, 39), (1, false, 45), (2, false, 48), (2, true, 0),
   (2, true, 3)],
  [(1, true, 8), (2, true, 9), (1, true, 10), (2, true, 11), (1, false, 25), (2, true, 26), (1, true, 37)]
]
private def c1Cert_2 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (4, false, 13), (1, false, 15), (1, false, 19), (1, false, 20), (2, false, 21), (1, false, 23),
   (1, false, 24), (1, false, 33), (1, false, 49), (2, true, 0), (1, true, 3), (2, true, 8), (1, true, 10), (2,
   true, 11)],
  [(1, false, 25), (2, true, 26), (1, true, 37)]
]
private def c1Cert_3 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (4, false, 13), (1, false, 15), (1, false, 19), (1, false, 20), (2, false, 21), (1, false, 23),
   (1, false, 24), (1, false, 33), (1, false, 50), (2, true, 0), (1, true, 3), (2, true, 8), (1, true, 10), (2,
   true, 11)],
  [(1, false, 25), (2, true, 26), (1, true, 37)]
]
private def c1Cert_4 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 5), (6, false, 13), (2, false, 15), (1, false, 16), (2, false, 19), (2, false, 20), (3, false, 21),
   (1, false, 23), (1, false, 24), (1, false, 33), (4, true, 0), (4, true, 3), (1, true, 8), (2, true, 10), (3,
   true, 11)],
  [(1, false, 25), (4, true, 26), (2, false, 47)]
]
private def c1Cert_5 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 5), (6, false, 13), (4, false, 14), (2, false, 15), (1, false, 16), (2, false, 19), (2, false, 20),
   (3, false, 21), (1, false, 23), (1, false, 24), (1, false, 33), (4, false, 39), (2, false, 41), (4, false,
   48), (4, true, 0)],
  [(4, true, 3), (1, true, 8), (4, true, 9), (2, true, 10), (3, true, 11), (1, false, 25), (4, true, 26), (2,
   false, 27), (2, false, 46)]
]
private def c1Cert_6 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 5), (8, false, 13), (2, false, 14), (2, false, 15), (4, false, 19), (4, false, 20), (4, false, 21),
   (2, false, 31), (1, false, 32), (1, false, 34), (2, false, 39), (2, false, 49), (4, true, 0), (4, true, 3),
   (4, true, 8)],
  [(2, true, 10), (4, true, 11), (4, true, 26), (2, false, 27), (2, false, 46)]
]
private def c1Cert_7 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 5), (6, false, 13), (2, false, 15), (1, false, 16), (2, false, 19), (2, false, 20), (3, false, 21),
   (1, false, 23), (1, false, 24), (1, false, 33), (4, true, 0), (4, true, 3), (1, true, 8), (2, true, 10), (3,
   true, 11)],
  [(1, false, 25), (4, true, 26), (1, true, 27), (2, false, 47)]
]
private def c1Cert_8 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 5), (6, false, 13), (4, false, 14), (2, false, 15), (1, false, 16), (2, false, 19), (2, false, 20),
   (3, false, 21), (1, false, 23), (1, false, 24), (1, false, 33), (4, false, 39), (4, false, 48), (4, true, 0),
   (4, true, 3)],
  [(1, true, 8), (4, true, 9), (2, true, 10), (3, true, 11), (1, false, 25), (4, true, 26), (2, false, 27), (2,
   false, 46)]
]
private def c1Cert_9 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 5), (4, false, 13), (1, false, 14), (1, false, 15), (2, false, 19), (2, false, 20), (2, false, 21),
   (1, false, 32), (1, false, 39), (1, false, 49), (2, true, 0), (2, true, 3), (2, true, 8), (1, true, 10), (2,
   true, 11)],
  [(2, true, 26), (1, false, 46)]
]
private def c1Cert_10 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 7), (4, false, 13), (1, false, 15), (1, false, 19), (1, false, 20), (2, false, 21), (1, false, 23),
   (1, false, 24), (1, false, 33), (2, false, 44), (1, false, 45), (2, true, 0), (1, true, 4), (2, true, 8), (1,
   true, 10)],
  [(2, true, 11), (1, false, 25), (2, true, 26), (2, true, 27), (1, true, 37), (2, false, 47)]
]
private def c1Cert_11 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 7), (4, false, 13), (1, false, 14), (1, false, 15), (1, false, 19), (1, false, 20), (2, false, 21),
   (1, false, 23), (1, false, 24), (1, false, 33), (1, false, 39), (1, false, 42), (1, false, 45), (2, false,
   48), (2, true, 0)],
  [(2, true, 4), (1, true, 8), (2, true, 9), (1, true, 10), (2, true, 11), (1, false, 25), (2, true, 26), (1,
   true, 37)]
]
private def c1Cert_12 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 7), (4, false, 13), (1, false, 15), (1, false, 19), (1, false, 20), (2, false, 21), (1, false, 23),
   (1, false, 24), (1, false, 33), (1, false, 49), (2, true, 0), (1, true, 4), (2, true, 8), (1, true, 10), (2,
   true, 11)],
  [(1, false, 25), (2, true, 26), (1, true, 37)]
]
private def c1Cert_13 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 7), (4, false, 13), (1, false, 15), (1, false, 19), (1, false, 20), (2, false, 21), (1, false, 23),
   (1, false, 24), (1, false, 33), (1, false, 50), (2, true, 0), (1, true, 4), (2, true, 8), (1, true, 10), (2,
   true, 11)],
  [(1, false, 25), (2, true, 26), (1, true, 37)]
]
private def c1Cert_14 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 7), (6, false, 13), (2, false, 15), (1, false, 16), (2, false, 19), (2, false, 20), (3, false, 21),
   (1, false, 23), (1, false, 24), (1, false, 33), (3, true, 0), (2, true, 4), (3, true, 8), (2, false, 9), (2,
   true, 10)],
  [(3, true, 11), (1, false, 25), (3, true, 26), (1, true, 27), (2, false, 47)]
]
private def c1Cert_15 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 7), (6, false, 13), (4, false, 14), (2, false, 15), (1, false, 16), (2, false, 19), (2, false, 20),
   (3, false, 21), (1, false, 23), (1, false, 24), (1, false, 33), (3, false, 39), (3, false, 48), (3, true, 0),
   (3, true, 4)],
  [(2, true, 8), (3, true, 9), (2, true, 10), (3, true, 11), (1, false, 25), (3, true, 26), (1, false, 27), (2,
   false, 46)]
]
private def c1Cert_16 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 7), (8, false, 13), (2, false, 14), (2, false, 15), (4, false, 19), (4, false, 20), (4, false, 21),
   (1, false, 31), (1, false, 32), (1, false, 34), (2, false, 39), (2, false, 49), (4, true, 0), (4, true, 4),
   (4, true, 8)],
  [(2, true, 10), (4, true, 11), (4, true, 26), (2, false, 27), (2, false, 46)]
]
private def c1Cert_17 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 7), (4, false, 13), (1, false, 14), (1, false, 15), (1, false, 19), (1, false, 20), (2, false, 21),
   (1, false, 23), (1, false, 24), (1, false, 33), (1, false, 39), (1, false, 45), (2, false, 48), (2, true, 0),
   (2, true, 4)],
  [(1, true, 8), (2, true, 9), (1, true, 10), (2, true, 11), (1, false, 25), (2, true, 26), (1, true, 37)]
]
private def c1Cert_18 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 7), (6, false, 13), (2, false, 14), (2, false, 15), (1, false, 16), (2, false, 19), (2, false, 20),
   (3, false, 21), (1, false, 23), (1, false, 24), (1, false, 33), (2, false, 39), (3, true, 0), (2, true, 4),
   (3, true, 8)],
  [(2, true, 10), (3, true, 11), (1, false, 25), (3, true, 26), (2, false, 27), (2, false, 46)]
]
private def c1Cert_19 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 7), (4, false, 13), (1, false, 14), (1, false, 15), (2, false, 19), (2, false, 20), (2, false, 21),
   (1, false, 32), (1, false, 39), (1, false, 49), (2, true, 0), (2, true, 4), (2, true, 8), (1, true, 10), (2,
   true, 11)],
  [(2, true, 26), (1, false, 46)]
]
private def c1Cert_20 : List (List (Nat × Bool × Nat)) := [
  [(5, false, 1), (3, false, 6), (10, false, 13), (3, false, 15), (1, false, 16), (3, false, 19), (3, false, 20),
   (5, false, 21), (2, false, 23), (2, false, 24), (2, false, 33), (5, false, 44), (1, false, 45), (5, true, 3),
   (3, true, 8)],
  [(3, true, 10), (5, true, 11), (2, false, 25), (5, true, 26), (5, true, 27), (1, true, 37), (7, false, 47)]
]
private def c1Cert_21 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (1, false, 6), (4, false, 13), (1, false, 14), (1, false, 15), (1, false, 19), (1, false, 20),
   (2, false, 21), (1, false, 23), (1, false, 24), (1, false, 33), (1, false, 39), (1, false, 45), (2, false,
   48), (2, true, 3)],
  [(1, true, 8), (2, true, 9), (1, true, 10), (2, true, 11), (1, false, 25), (2, true, 26), (1, true, 37)]
]
private def c1Cert_22 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (1, false, 6), (4, false, 13), (1, false, 15), (1, false, 19), (1, false, 20), (2, false, 21),
   (1, false, 23), (1, false, 24), (1, false, 33), (1, false, 49), (1, true, 3), (2, true, 8), (1, true, 10), (2,
   true, 11)],
  [(1, false, 25), (2, true, 26), (1, true, 37)]
]
private def c1Cert_23 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (1, false, 6), (4, false, 13), (1, false, 15), (1, false, 19), (1, false, 20), (2, false, 21),
   (1, false, 23), (1, false, 24), (1, false, 33), (1, false, 50), (1, true, 3), (2, true, 8), (1, true, 10), (2,
   true, 11)],
  [(1, false, 25), (2, true, 26), (1, true, 37)]
]
private def c1Cert_24 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (2, false, 6), (6, false, 13), (2, false, 15), (1, false, 16), (2, false, 19), (2, false, 20),
   (3, false, 21), (1, false, 23), (1, false, 24), (1, false, 33), (4, true, 3), (1, true, 8), (2, true, 10), (3,
   true, 11)],
  [(1, false, 25), (4, true, 26), (2, false, 47)]
]
private def c1Cert_25 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (2, false, 6), (6, false, 13), (4, false, 14), (2, false, 15), (1, false, 16), (2, false, 19),
   (2, false, 20), (3, false, 21), (1, false, 23), (1, false, 24), (1, false, 33), (4, false, 39), (2, false,
   41), (4, false, 48)],
  [(4, true, 3), (1, true, 8), (4, true, 9), (2, true, 10), (3, true, 11), (1, false, 25), (4, true, 26), (2,
   false, 27), (2, false, 46)]
]
private def c1Cert_26 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (4, false, 6), (8, false, 13), (2, false, 14), (2, false, 15), (4, false, 19), (4, false, 20),
   (4, false, 21), (2, false, 31), (1, false, 32), (1, false, 34), (2, false, 39), (2, false, 49), (4, true, 3),
   (4, true, 8)],
  [(2, true, 10), (4, true, 11), (4, true, 26), (1, false, 27), (2, false, 46)]
]
private def c1Cert_27 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (2, false, 6), (6, false, 13), (4, false, 14), (2, false, 15), (1, false, 16), (2, false, 19),
   (2, false, 20), (3, false, 21), (1, false, 23), (1, false, 24), (1, false, 33), (4, false, 39), (4, false,
   48), (4, true, 3)],
  [(1, true, 8), (4, true, 9), (2, true, 10), (3, true, 11), (1, false, 25), (4, true, 26), (2, false, 27), (2,
   false, 46)]
]
private def c1Cert_28 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (2, false, 6), (4, false, 13), (1, false, 14), (1, false, 15), (2, false, 19), (2, false, 20),
   (2, false, 21), (1, false, 32), (1, false, 39), (1, false, 49), (2, true, 3), (2, true, 8), (1, true, 10), (2,
   true, 11)],
  [(2, true, 26), (1, false, 46)]
]
private def c1Cert_29 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (1, false, 7), (4, false, 13), (1, false, 15), (1, false, 19), (1, false, 20), (2, false, 21),
   (1, false, 23), (1, false, 24), (1, false, 33), (2, false, 44), (1, false, 45), (1, true, 4), (2, true, 8),
   (1, true, 10)],
  [(2, true, 11), (1, false, 25), (2, true, 26), (2, true, 27), (1, true, 37), (2, false, 47)]
]
private def c1Cert_30 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (1, false, 7), (4, false, 13), (1, false, 14), (1, false, 15), (1, false, 19), (1, false, 20),
   (2, false, 21), (1, false, 23), (1, false, 24), (1, false, 33), (1, false, 39), (1, false, 42), (1, false,
   45), (2, false, 48)],
  [(2, true, 4), (1, true, 8), (2, true, 9), (1, true, 10), (2, true, 11), (1, false, 25), (2, true, 26), (1,
   true, 37)]
]
private def c1Cert_31 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (1, false, 7), (4, false, 13), (1, false, 15), (1, false, 19), (1, false, 20), (2, false, 21),
   (1, false, 23), (1, false, 24), (1, false, 33), (1, false, 49), (1, true, 4), (2, true, 8), (1, true, 10), (2,
   true, 11)],
  [(1, false, 25), (2, true, 26), (1, true, 37)]
]
private def c1Cert_32 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (1, false, 7), (4, false, 13), (1, false, 15), (1, false, 19), (1, false, 20), (2, false, 21),
   (1, false, 23), (1, false, 24), (1, false, 33), (1, false, 50), (1, true, 4), (2, true, 8), (1, true, 10), (2,
   true, 11)],
  [(1, false, 25), (2, true, 26), (1, true, 37)]
]
private def c1Cert_33 : List (List (Nat × Bool × Nat)) := [
  [(3, false, 1), (2, false, 7), (6, false, 13), (2, false, 15), (1, false, 16), (2, false, 19), (2, false, 20),
   (3, false, 21), (1, false, 23), (1, false, 24), (1, false, 33), (2, true, 4), (3, true, 8), (2, false, 9), (2,
   true, 10)],
  [(3, true, 11), (1, false, 25), (3, true, 26), (1, true, 27), (2, false, 47)]
]
private def c1Cert_34 : List (List (Nat × Bool × Nat)) := [
  [(3, false, 1), (2, false, 7), (6, false, 13), (4, false, 14), (2, false, 15), (1, false, 16), (2, false, 19),
   (2, false, 20), (3, false, 21), (1, false, 23), (1, false, 24), (1, false, 33), (3, false, 39), (3, false,
   48), (3, true, 4)],
  [(2, true, 8), (3, true, 9), (2, true, 10), (3, true, 11), (1, false, 25), (3, true, 26), (1, false, 27), (2,
   false, 46)]
]
private def c1Cert_35 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (4, false, 7), (8, false, 13), (2, false, 14), (2, false, 15), (4, false, 19), (4, false, 20),
   (4, false, 21), (1, false, 31), (1, false, 32), (1, false, 34), (2, false, 39), (2, false, 49), (4, true, 4),
   (4, true, 8)],
  [(2, true, 10), (4, true, 11), (4, true, 26), (2, false, 27), (2, false, 46)]
]
private def c1Cert_36 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (1, false, 7), (4, false, 13), (1, false, 14), (1, false, 15), (1, false, 19), (1, false, 20),
   (2, false, 21), (1, false, 23), (1, false, 24), (1, false, 33), (1, false, 39), (1, false, 45), (2, false,
   48), (2, true, 4)],
  [(1, true, 8), (2, true, 9), (1, true, 10), (2, true, 11), (1, false, 25), (2, true, 26), (1, true, 37)]
]
private def c1Cert_37 : List (List (Nat × Bool × Nat)) := [
  [(3, false, 1), (2, false, 7), (6, false, 13), (2, false, 14), (2, false, 15), (1, false, 16), (2, false, 19),
   (2, false, 20), (3, false, 21), (1, false, 23), (1, false, 24), (1, false, 33), (2, false, 39), (2, true, 4),
   (3, true, 8)],
  [(2, true, 10), (3, true, 11), (1, false, 25), (3, true, 26), (2, false, 27), (2, false, 46)]
]
private def c1Cert_38 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (2, false, 7), (4, false, 13), (1, false, 14), (1, false, 15), (2, false, 19), (2, false, 20),
   (2, false, 21), (1, false, 32), (1, false, 39), (1, false, 49), (2, true, 4), (2, true, 8), (1, true, 10), (2,
   true, 11)],
  [(2, true, 26), (1, false, 46)]
]
private def c1Cert_39 : List (List (Nat × Bool × Nat)) := [
  [(5, false, 2), (3, false, 6), (10, false, 13), (3, false, 15), (1, false, 16), (3, false, 19), (3, false, 20),
   (5, false, 21), (2, false, 23), (2, false, 24), (2, false, 33), (5, false, 44), (1, false, 45), (5, true, 3),
   (3, true, 8)],
  [(3, true, 10), (5, true, 11), (2, false, 25), (5, true, 26), (5, true, 27), (1, true, 37), (7, false, 47)]
]
private def c1Cert_40 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (1, false, 6), (4, false, 13), (1, false, 14), (1, false, 15), (1, false, 19), (1, false, 20),
   (2, false, 21), (1, false, 23), (1, false, 24), (1, false, 33), (1, false, 39), (1, false, 45), (2, false,
   48), (2, true, 3)],
  [(1, true, 8), (2, true, 9), (1, true, 10), (2, true, 11), (1, false, 25), (2, true, 26), (1, true, 37)]
]
private def c1Cert_41 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (1, false, 6), (4, false, 13), (1, false, 15), (1, false, 19), (1, false, 20), (2, false, 21),
   (1, false, 23), (1, false, 24), (1, false, 33), (1, false, 49), (1, true, 3), (2, true, 8), (1, true, 10), (2,
   true, 11)],
  [(1, false, 25), (2, true, 26), (1, true, 37)]
]
private def c1Cert_42 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (1, false, 6), (4, false, 13), (1, false, 15), (1, false, 19), (1, false, 20), (2, false, 21),
   (1, false, 23), (1, false, 24), (1, false, 33), (1, false, 50), (1, true, 3), (2, true, 8), (1, true, 10), (2,
   true, 11)],
  [(1, false, 25), (2, true, 26), (1, true, 37)]
]
private def c1Cert_43 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (2, false, 6), (6, false, 13), (2, false, 15), (1, false, 16), (2, false, 19), (2, false, 20),
   (3, false, 21), (1, false, 23), (1, false, 24), (1, false, 33), (4, true, 3), (1, true, 8), (2, true, 10), (3,
   true, 11)],
  [(1, false, 25), (4, true, 26), (2, false, 47)]
]
private def c1Cert_44 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (2, false, 6), (6, false, 13), (4, false, 14), (2, false, 15), (1, false, 16), (2, false, 19),
   (2, false, 20), (3, false, 21), (1, false, 23), (1, false, 24), (1, false, 33), (4, false, 39), (2, false,
   41), (4, false, 48)],
  [(4, true, 3), (1, true, 8), (4, true, 9), (2, true, 10), (3, true, 11), (1, false, 25), (4, true, 26), (2,
   false, 27), (2, false, 46)]
]
private def c1Cert_45 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (4, false, 6), (8, false, 13), (2, false, 14), (2, false, 15), (4, false, 19), (4, false, 20),
   (4, false, 21), (2, false, 31), (1, false, 32), (1, false, 34), (2, false, 39), (2, false, 49), (4, true, 3),
   (4, true, 8)],
  [(2, true, 10), (4, true, 11), (4, true, 26), (1, false, 27), (2, false, 46)]
]
private def c1Cert_46 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (2, false, 6), (6, false, 13), (4, false, 14), (2, false, 15), (1, false, 16), (2, false, 19),
   (2, false, 20), (3, false, 21), (1, false, 23), (1, false, 24), (1, false, 33), (4, false, 39), (4, false,
   48), (4, true, 3)],
  [(1, true, 8), (4, true, 9), (2, true, 10), (3, true, 11), (1, false, 25), (4, true, 26), (2, false, 27), (2,
   false, 46)]
]
private def c1Cert_47 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (2, false, 6), (4, false, 13), (1, false, 14), (1, false, 15), (2, false, 19), (2, false, 20),
   (2, false, 21), (1, false, 32), (1, false, 39), (1, false, 49), (2, true, 3), (2, true, 8), (1, true, 10), (2,
   true, 11)],
  [(2, true, 26), (1, false, 46)]
]
private def c1Cert_48 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (1, false, 7), (4, false, 13), (1, false, 15), (1, false, 19), (1, false, 20), (2, false, 21),
   (1, false, 23), (1, false, 24), (1, false, 33), (2, false, 44), (1, false, 45), (1, true, 4), (2, true, 8),
   (1, true, 10)],
  [(2, true, 11), (1, false, 25), (2, true, 26), (2, true, 27), (1, true, 37), (2, false, 47)]
]
private def c1Cert_49 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (1, false, 7), (4, false, 13), (1, false, 14), (1, false, 15), (1, false, 19), (1, false, 20),
   (2, false, 21), (1, false, 23), (1, false, 24), (1, false, 33), (1, false, 39), (1, false, 42), (1, false,
   45), (2, false, 48)],
  [(2, true, 4), (1, true, 8), (2, true, 9), (1, true, 10), (2, true, 11), (1, false, 25), (2, true, 26), (1,
   true, 37)]
]
private def c1Cert_50 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (1, false, 7), (4, false, 13), (1, false, 15), (1, false, 19), (1, false, 20), (2, false, 21),
   (1, false, 23), (1, false, 24), (1, false, 33), (1, false, 49), (1, true, 4), (2, true, 8), (1, true, 10), (2,
   true, 11)],
  [(1, false, 25), (2, true, 26), (1, true, 37)]
]
private def c1Cert_51 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (1, false, 7), (4, false, 13), (1, false, 15), (1, false, 19), (1, false, 20), (2, false, 21),
   (1, false, 23), (1, false, 24), (1, false, 33), (1, false, 50), (1, true, 4), (2, true, 8), (1, true, 10), (2,
   true, 11)],
  [(1, false, 25), (2, true, 26), (1, true, 37)]
]
private def c1Cert_52 : List (List (Nat × Bool × Nat)) := [
  [(3, false, 2), (2, false, 7), (6, false, 13), (2, false, 15), (1, false, 16), (2, false, 19), (2, false, 20),
   (3, false, 21), (1, false, 23), (1, false, 24), (1, false, 33), (2, true, 4), (3, true, 8), (2, false, 9), (2,
   true, 10)],
  [(3, true, 11), (1, false, 25), (3, true, 26), (1, true, 27), (2, false, 47)]
]
private def c1Cert_53 : List (List (Nat × Bool × Nat)) := [
  [(3, false, 2), (2, false, 7), (6, false, 13), (4, false, 14), (2, false, 15), (1, false, 16), (2, false, 19),
   (2, false, 20), (3, false, 21), (1, false, 23), (1, false, 24), (1, false, 33), (3, false, 39), (3, false,
   48), (3, true, 4)],
  [(2, true, 8), (3, true, 9), (2, true, 10), (3, true, 11), (1, false, 25), (3, true, 26), (1, false, 27), (2,
   false, 46)]
]
private def c1Cert_54 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (4, false, 7), (8, false, 13), (2, false, 14), (2, false, 15), (4, false, 19), (4, false, 20),
   (4, false, 21), (1, false, 31), (1, false, 32), (1, false, 34), (2, false, 39), (2, false, 49), (4, true, 4),
   (4, true, 8)],
  [(2, true, 10), (4, true, 11), (4, true, 26), (2, false, 27), (2, false, 46)]
]
private def c1Cert_55 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (1, false, 7), (4, false, 13), (1, false, 14), (1, false, 15), (1, false, 19), (1, false, 20),
   (2, false, 21), (1, false, 23), (1, false, 24), (1, false, 33), (1, false, 39), (1, false, 45), (2, false,
   48), (2, true, 4)],
  [(1, true, 8), (2, true, 9), (1, true, 10), (2, true, 11), (1, false, 25), (2, true, 26), (1, true, 37)]
]
private def c1Cert_56 : List (List (Nat × Bool × Nat)) := [
  [(3, false, 2), (2, false, 7), (6, false, 13), (2, false, 14), (2, false, 15), (1, false, 16), (2, false, 19),
   (2, false, 20), (3, false, 21), (1, false, 23), (1, false, 24), (1, false, 33), (2, false, 39), (2, true, 4),
   (3, true, 8)],
  [(2, true, 10), (3, true, 11), (1, false, 25), (3, true, 26), (2, false, 27), (2, false, 46)]
]
private def c1Cert_57 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (2, false, 7), (4, false, 13), (1, false, 14), (1, false, 15), (2, false, 19), (2, false, 20),
   (2, false, 21), (1, false, 32), (1, false, 39), (1, false, 49), (2, true, 4), (2, true, 8), (1, true, 10), (2,
   true, 11)],
  [(2, true, 26), (1, false, 46)]
]
private def c1Cert_58 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 7), (2, false, 13), (2, false, 14), (1, false, 18), (1, false, 19), (1, false, 20), (1, false, 21),
   (1, false, 39), (1, false, 43), (1, false, 44), (1, true, 0), (1, true, 4), (1, true, 8), (1, true, 10), (1,
   true, 11)],
  [(1, true, 26), (1, true, 27), (1, false, 37), (3, false, 47)]
]
private def c1Cert_59 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 7), (8, false, 13), (2, false, 14), (2, false, 18), (2, false, 19), (2, false, 20), (4, false, 21),
   (2, false, 23), (2, false, 24), (1, false, 28), (1, false, 29), (2, false, 33), (2, false, 39), (2, false,
   42), (2, false, 45)],
  [(4, false, 48), (3, true, 0), (3, true, 4), (3, true, 8), (3, true, 9), (2, true, 10), (3, true, 11), (3,
   false, 25), (3, true, 26), (2, true, 37)]
]
private def c1Cert_60 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 7), (4, false, 13), (1, false, 18), (1, false, 19), (1, false, 20), (2, false, 21), (1, false, 23),
   (1, false, 24), (1, false, 33), (1, false, 49), (2, true, 0), (1, true, 4), (2, true, 8), (1, true, 10), (2,
   true, 11)],
  [(1, false, 25), (2, true, 26), (1, true, 37)]
]
private def c1Cert_61 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 7), (4, false, 13), (1, false, 18), (1, false, 19), (1, false, 20), (2, false, 21), (1, false, 23),
   (1, false, 24), (1, false, 33), (1, false, 50), (2, true, 0), (1, true, 4), (2, true, 8), (1, true, 10), (2,
   true, 11)],
  [(1, false, 25), (2, true, 26), (1, true, 37)]
]
private def c1Cert_62 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 7), (12, false, 13), (4, false, 18), (4, false, 19), (4, false, 20), (6, false, 21), (2, false,
   23), (2, false, 24), (1, false, 28), (1, false, 29), (2, false, 33), (5, true, 0), (5, true, 4), (5, true, 8),
   (3, false, 9)],
  [(4, true, 10), (5, true, 11), (3, false, 25), (5, true, 26), (2, true, 27), (4, false, 47)]
]
private def c1Cert_63 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 7), (12, false, 13), (8, false, 14), (4, false, 18), (4, false, 19), (4, false, 20), (6, false,
   21), (2, false, 23), (2, false, 24), (1, false, 28), (1, false, 29), (2, false, 33), (5, false, 39), (5,
   false, 48), (5, true, 0)],
  [(5, true, 4), (5, true, 8), (5, true, 9), (4, true, 10), (5, true, 11), (3, false, 25), (5, true, 26), (2,
   false, 27), (4, false, 46)]
]
private def c1Cert_64 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 7), (3, false, 13), (2, false, 14), (1, false, 18), (2, false, 19), (2, false, 20), (2, false, 21),
   (1, false, 28), (1, false, 34), (1, false, 35), (2, false, 39), (1, false, 43), (1, false, 49), (2, true, 0),
   (2, true, 4)],
  [(2, true, 8), (1, true, 10), (1, true, 11), (2, true, 26), (2, false, 27), (1, false, 37), (2, false, 46)]
]
private def c1Cert_65 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 7), (2, false, 13), (2, false, 14), (1, false, 18), (1, false, 19), (1, false, 20), (1, false, 21),
   (2, false, 39), (1, false, 43), (1, true, 0), (1, true, 4), (1, true, 8), (1, true, 10), (1, true, 11), (1,
   true, 26)],
  [(2, false, 27), (1, false, 37), (2, false, 46)]
]
private def c1Cert_66 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 7), (4, false, 13), (1, false, 18), (1, false, 19), (1, false, 20), (1, false, 21), (2, false, 29),
   (2, false, 33), (1, false, 44), (1, false, 45), (1, true, 0), (1, true, 4), (1, true, 8), (1, true, 10), (1,
   true, 11)],
  [(2, false, 25), (1, true, 26), (1, true, 27), (2, false, 36), (1, true, 37), (1, false, 47)]
]
private def c1Cert_67 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 7), (4, false, 13), (1, false, 14), (1, false, 18), (1, false, 19), (1, false, 20), (1, false, 21),
   (2, false, 29), (2, false, 32), (2, false, 33), (1, false, 39), (1, false, 45), (1, false, 48), (1, true, 0),
   (1, true, 4)],
  [(1, true, 8), (1, true, 9), (1, true, 10), (1, true, 11), (2, false, 25), (1, true, 26), (1, true, 27), (2,
   false, 36), (1, true, 37)]
]
private def c1Cert_68 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 7), (4, false, 13), (1, false, 18), (1, false, 19), (1, false, 20), (1, false, 21), (2, false, 29),
   (2, false, 32), (2, false, 33), (1, false, 49), (1, true, 0), (1, true, 4), (1, true, 8), (1, true, 10), (1,
   true, 11)],
  [(2, false, 25), (1, true, 26), (1, true, 27), (2, false, 36), (1, true, 37)]
]
private def c1Cert_69 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 7), (4, false, 13), (1, false, 18), (1, false, 19), (1, false, 20), (1, false, 21), (2, false, 29),
   (2, false, 32), (2, false, 33), (1, false, 50), (1, true, 0), (1, true, 4), (1, true, 8), (1, true, 10), (1,
   true, 11)],
  [(2, false, 25), (1, true, 26), (1, true, 27), (2, false, 36), (1, true, 37)]
]
private def c1Cert_70 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 7), (3, false, 13), (1, false, 14), (1, false, 18), (1, false, 19), (1, false, 20), (1, false, 21),
   (1, false, 29), (1, false, 33), (1, false, 39), (1, true, 0), (1, true, 4), (1, true, 8), (1, true, 10), (1,
   true, 11)],
  [(1, false, 25), (1, true, 26), (1, false, 27), (1, false, 36), (1, false, 46)]
]
private def c1Cert_71 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 7), (3, false, 13), (2, false, 14), (1, false, 18), (1, false, 19), (1, false, 20), (1, false, 21),
   (1, false, 29), (1, false, 32), (1, false, 33), (1, false, 39), (1, false, 48), (1, true, 0), (1, true, 4),
   (1, true, 8)],
  [(1, true, 9), (1, true, 10), (1, true, 11), (1, false, 25), (1, true, 26), (1, false, 36), (1, false, 46)]
]
private def c1Cert_72 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 7), (4, false, 13), (1, false, 14), (1, false, 18), (2, false, 19), (2, false, 20), (2, false, 21),
   (1, false, 32), (1, false, 39), (1, false, 49), (2, true, 0), (2, true, 4), (2, true, 8), (1, true, 10), (2,
   true, 11)],
  [(2, true, 26), (1, false, 46)]
]
private def c1Cert_73 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 1), (1, false, 7), (2, false, 13), (2, false, 14), (1, false, 18), (1, false, 19), (1, false, 20),
   (1, false, 21), (1, false, 39), (1, false, 43), (1, false, 44), (1, true, 4), (1, true, 8), (1, true, 10), (1,
   true, 11)],
  [(1, true, 26), (1, true, 27), (1, false, 37), (3, false, 47)]
]
private def c1Cert_74 : List (List (Nat × Bool × Nat)) := [
  [(3, false, 1), (2, false, 7), (8, false, 13), (2, false, 14), (2, false, 18), (2, false, 19), (2, false, 20),
   (4, false, 21), (2, false, 23), (2, false, 24), (1, false, 28), (1, false, 29), (2, false, 33), (2, false,
   39), (2, false, 42)],
  [(2, false, 45), (4, false, 48), (3, true, 4), (3, true, 8), (3, true, 9), (2, true, 10), (3, true, 11), (3,
   false, 25), (3, true, 26), (2, true, 37)]
]
private def c1Cert_75 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (1, false, 7), (4, false, 13), (1, false, 18), (1, false, 19), (1, false, 20), (2, false, 21),
   (1, false, 23), (1, false, 24), (1, false, 33), (1, false, 49), (1, true, 4), (2, true, 8), (1, true, 10), (2,
   true, 11)],
  [(1, false, 25), (2, true, 26), (1, true, 37)]
]
private def c1Cert_76 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (1, false, 7), (4, false, 13), (1, false, 18), (1, false, 19), (1, false, 20), (2, false, 21),
   (1, false, 23), (1, false, 24), (1, false, 33), (1, false, 50), (1, true, 4), (2, true, 8), (1, true, 10), (2,
   true, 11)],
  [(1, false, 25), (2, true, 26), (1, true, 37)]
]
private def c1Cert_77 : List (List (Nat × Bool × Nat)) := [
  [(5, false, 1), (4, false, 7), (12, false, 13), (4, false, 18), (4, false, 19), (4, false, 20), (6, false, 21),
   (2, false, 23), (2, false, 24), (1, false, 28), (1, false, 29), (2, false, 33), (5, true, 4), (5, true, 8),
   (3, false, 9)],
  [(4, true, 10), (5, true, 11), (3, false, 25), (5, true, 26), (2, true, 27), (4, false, 47)]
]
private def c1Cert_78 : List (List (Nat × Bool × Nat)) := [
  [(5, false, 1), (4, false, 7), (12, false, 13), (8, false, 14), (4, false, 18), (4, false, 19), (4, false, 20),
   (6, false, 21), (2, false, 23), (2, false, 24), (1, false, 28), (1, false, 29), (2, false, 33), (5, false,
   39), (5, false, 48)],
  [(5, true, 4), (5, true, 8), (5, true, 9), (4, true, 10), (5, true, 11), (3, false, 25), (5, true, 26), (2,
   false, 27), (4, false, 46)]
]
private def c1Cert_79 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (2, false, 7), (3, false, 13), (2, false, 14), (1, false, 18), (2, false, 19), (2, false, 20),
   (2, false, 21), (1, false, 28), (1, false, 34), (1, false, 35), (2, false, 39), (1, false, 43), (1, false,
   49), (2, true, 4)],
  [(2, true, 8), (1, true, 10), (1, true, 11), (2, true, 26), (2, false, 27), (1, false, 37), (2, false, 46)]
]
private def c1Cert_80 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 1), (1, false, 7), (2, false, 13), (2, false, 14), (1, false, 18), (1, false, 19), (1, false, 20),
   (1, false, 21), (2, false, 39), (1, false, 43), (1, true, 4), (1, true, 8), (1, true, 10), (1, true, 11), (1,
   true, 26)],
  [(2, false, 27), (1, false, 37), (2, false, 46)]
]
private def c1Cert_81 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 1), (1, false, 7), (4, false, 13), (1, false, 18), (1, false, 19), (1, false, 20), (1, false, 21),
   (2, false, 29), (2, false, 33), (1, false, 44), (1, false, 45), (1, true, 4), (1, true, 8), (1, true, 10), (1,
   true, 11)],
  [(2, false, 25), (1, true, 26), (1, true, 27), (2, false, 36), (1, true, 37), (1, false, 47)]
]
private def c1Cert_82 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 1), (1, false, 7), (4, false, 13), (1, false, 14), (1, false, 18), (1, false, 19), (1, false, 20),
   (1, false, 21), (2, false, 29), (2, false, 32), (2, false, 33), (1, false, 39), (1, false, 45), (1, false,
   48), (1, true, 4)],
  [(1, true, 8), (1, true, 9), (1, true, 10), (1, true, 11), (2, false, 25), (1, true, 26), (1, true, 27), (2,
   false, 36), (1, true, 37)]
]
private def c1Cert_83 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 1), (1, false, 7), (4, false, 13), (1, false, 18), (1, false, 19), (1, false, 20), (1, false, 21),
   (2, false, 29), (2, false, 32), (2, false, 33), (1, false, 49), (1, true, 4), (1, true, 8), (1, true, 10), (1,
   true, 11)],
  [(2, false, 25), (1, true, 26), (1, true, 27), (2, false, 36), (1, true, 37)]
]
private def c1Cert_84 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 1), (1, false, 7), (4, false, 13), (1, false, 18), (1, false, 19), (1, false, 20), (1, false, 21),
   (2, false, 29), (2, false, 32), (2, false, 33), (1, false, 50), (1, true, 4), (1, true, 8), (1, true, 10), (1,
   true, 11)],
  [(2, false, 25), (1, true, 26), (1, true, 27), (2, false, 36), (1, true, 37)]
]
private def c1Cert_85 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 1), (1, false, 7), (3, false, 13), (1, false, 14), (1, false, 18), (1, false, 19), (1, false, 20),
   (1, false, 21), (1, false, 29), (1, false, 33), (1, false, 39), (1, true, 4), (1, true, 8), (1, true, 10), (1,
   true, 11)],
  [(1, false, 25), (1, true, 26), (1, false, 27), (1, false, 36), (1, false, 46)]
]
private def c1Cert_86 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 1), (1, false, 7), (3, false, 13), (2, false, 14), (1, false, 18), (1, false, 19), (1, false, 20),
   (1, false, 21), (1, false, 29), (1, false, 32), (1, false, 33), (1, false, 39), (1, false, 48), (1, true, 4),
   (1, true, 8)],
  [(1, true, 9), (1, true, 10), (1, true, 11), (1, false, 25), (1, true, 26), (1, false, 36), (1, false, 46)]
]
private def c1Cert_87 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (2, false, 7), (4, false, 13), (1, false, 14), (1, false, 18), (2, false, 19), (2, false, 20),
   (2, false, 21), (1, false, 32), (1, false, 39), (1, false, 49), (2, true, 4), (2, true, 8), (1, true, 10), (2,
   true, 11)],
  [(2, true, 26), (1, false, 46)]
]
private def c1Cert_88 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 2), (1, false, 7), (2, false, 13), (2, false, 14), (1, false, 18), (1, false, 19), (1, false, 20),
   (1, false, 21), (1, false, 39), (1, false, 43), (1, false, 44), (1, true, 4), (1, true, 8), (1, true, 10), (1,
   true, 11)],
  [(1, true, 26), (1, true, 27), (1, false, 37), (3, false, 47)]
]
private def c1Cert_89 : List (List (Nat × Bool × Nat)) := [
  [(3, false, 2), (2, false, 7), (8, false, 13), (2, false, 14), (2, false, 18), (2, false, 19), (2, false, 20),
   (4, false, 21), (2, false, 23), (2, false, 24), (1, false, 28), (1, false, 29), (2, false, 33), (2, false,
   39), (2, false, 42)],
  [(2, false, 45), (4, false, 48), (3, true, 4), (3, true, 8), (3, true, 9), (2, true, 10), (3, true, 11), (3,
   false, 25), (3, true, 26), (2, true, 37)]
]
private def c1Cert_90 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (1, false, 7), (4, false, 13), (1, false, 18), (1, false, 19), (1, false, 20), (2, false, 21),
   (1, false, 23), (1, false, 24), (1, false, 33), (1, false, 49), (1, true, 4), (2, true, 8), (1, true, 10), (2,
   true, 11)],
  [(1, false, 25), (2, true, 26), (1, true, 37)]
]
private def c1Cert_91 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (1, false, 7), (4, false, 13), (1, false, 18), (1, false, 19), (1, false, 20), (2, false, 21),
   (1, false, 23), (1, false, 24), (1, false, 33), (1, false, 50), (1, true, 4), (2, true, 8), (1, true, 10), (2,
   true, 11)],
  [(1, false, 25), (2, true, 26), (1, true, 37)]
]
private def c1Cert_92 : List (List (Nat × Bool × Nat)) := [
  [(5, false, 2), (4, false, 7), (12, false, 13), (4, false, 18), (4, false, 19), (4, false, 20), (6, false, 21),
   (2, false, 23), (2, false, 24), (1, false, 28), (1, false, 29), (2, false, 33), (5, true, 4), (5, true, 8),
   (3, false, 9)],
  [(4, true, 10), (5, true, 11), (3, false, 25), (5, true, 26), (2, true, 27), (4, false, 47)]
]
private def c1Cert_93 : List (List (Nat × Bool × Nat)) := [
  [(5, false, 2), (4, false, 7), (12, false, 13), (8, false, 14), (4, false, 18), (4, false, 19), (4, false, 20),
   (6, false, 21), (2, false, 23), (2, false, 24), (1, false, 28), (1, false, 29), (2, false, 33), (5, false,
   39), (5, false, 48)],
  [(5, true, 4), (5, true, 8), (5, true, 9), (4, true, 10), (5, true, 11), (3, false, 25), (5, true, 26), (2,
   false, 27), (4, false, 46)]
]
private def c1Cert_94 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (2, false, 7), (3, false, 13), (2, false, 14), (1, false, 18), (2, false, 19), (2, false, 20),
   (2, false, 21), (1, false, 28), (1, false, 34), (1, false, 35), (2, false, 39), (1, false, 43), (1, false,
   49), (2, true, 4)],
  [(2, true, 8), (1, true, 10), (1, true, 11), (2, true, 26), (2, false, 27), (1, false, 37), (2, false, 46)]
]
private def c1Cert_95 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 2), (1, false, 7), (2, false, 13), (2, false, 14), (1, false, 18), (1, false, 19), (1, false, 20),
   (1, false, 21), (2, false, 39), (1, false, 43), (1, true, 4), (1, true, 8), (1, true, 10), (1, true, 11), (1,
   true, 26)],
  [(2, false, 27), (1, false, 37), (2, false, 46)]
]
private def c1Cert_96 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 2), (1, false, 7), (4, false, 13), (1, false, 18), (1, false, 19), (1, false, 20), (1, false, 21),
   (2, false, 29), (2, false, 33), (1, false, 44), (1, false, 45), (1, true, 4), (1, true, 8), (1, true, 10), (1,
   true, 11)],
  [(2, false, 25), (1, true, 26), (1, true, 27), (2, false, 36), (1, true, 37), (1, false, 47)]
]
private def c1Cert_97 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 2), (1, false, 7), (4, false, 13), (1, false, 14), (1, false, 18), (1, false, 19), (1, false, 20),
   (1, false, 21), (2, false, 29), (2, false, 32), (2, false, 33), (1, false, 39), (1, false, 45), (1, false,
   48), (1, true, 4)],
  [(1, true, 8), (1, true, 9), (1, true, 10), (1, true, 11), (2, false, 25), (1, true, 26), (1, true, 27), (2,
   false, 36), (1, true, 37)]
]
private def c1Cert_98 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 2), (1, false, 7), (4, false, 13), (1, false, 18), (1, false, 19), (1, false, 20), (1, false, 21),
   (2, false, 29), (2, false, 32), (2, false, 33), (1, false, 49), (1, true, 4), (1, true, 8), (1, true, 10), (1,
   true, 11)],
  [(2, false, 25), (1, true, 26), (1, true, 27), (2, false, 36), (1, true, 37)]
]
private def c1Cert_99 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 2), (1, false, 7), (4, false, 13), (1, false, 18), (1, false, 19), (1, false, 20), (1, false, 21),
   (2, false, 29), (2, false, 32), (2, false, 33), (1, false, 50), (1, true, 4), (1, true, 8), (1, true, 10), (1,
   true, 11)],
  [(2, false, 25), (1, true, 26), (1, true, 27), (2, false, 36), (1, true, 37)]
]
private def c1Cert_100 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 2), (1, false, 7), (3, false, 13), (1, false, 14), (1, false, 18), (1, false, 19), (1, false, 20),
   (1, false, 21), (1, false, 29), (1, false, 33), (1, false, 39), (1, true, 4), (1, true, 8), (1, true, 10), (1,
   true, 11)],
  [(1, false, 25), (1, true, 26), (1, false, 27), (1, false, 36), (1, false, 46)]
]
private def c1Cert_101 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 2), (1, false, 7), (3, false, 13), (2, false, 14), (1, false, 18), (1, false, 19), (1, false, 20),
   (1, false, 21), (1, false, 29), (1, false, 32), (1, false, 33), (1, false, 39), (1, false, 48), (1, true, 4),
   (1, true, 8)],
  [(1, true, 9), (1, true, 10), (1, true, 11), (1, false, 25), (1, true, 26), (1, false, 36), (1, false, 46)]
]
private def c1Cert_102 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (2, false, 7), (4, false, 13), (1, false, 14), (1, false, 18), (2, false, 19), (2, false, 20),
   (2, false, 21), (1, false, 32), (1, false, 39), (1, false, 49), (2, true, 4), (2, true, 8), (1, true, 10), (2,
   true, 11)],
  [(2, true, 26), (1, false, 46)]
]

private theorem c1Chk_0 : checkCert tblC1 (enC1 ⟨true, 0, true, true, true, 0⟩) c1Cert_0 = true := rfl
private theorem c1Chk_1 : checkCert tblC1 (enC1 ⟨true, 0, true, true, true, 1⟩) c1Cert_1 = true := rfl
private theorem c1Chk_2 : checkCert tblC1 (enC1 ⟨true, 0, true, true, true, 2⟩) c1Cert_2 = true := rfl
private theorem c1Chk_3 : checkCert tblC1 (enC1 ⟨true, 0, true, true, true, 3⟩) c1Cert_3 = true := rfl
private theorem c1Chk_4 : checkCert tblC1 (enC1 ⟨true, 0, true, true, false, 0⟩) c1Cert_4 = true := rfl
private theorem c1Chk_5 : checkCert tblC1 (enC1 ⟨true, 0, true, true, false, 1⟩) c1Cert_5 = true := rfl
private theorem c1Chk_6 : checkCert tblC1 (enC1 ⟨true, 0, true, true, false, 2⟩) c1Cert_6 = true := rfl
private theorem c1Chk_7 : checkCert tblC1 (enC1 ⟨true, 0, true, true, false, 3⟩) c1Cert_3 = true := rfl
private theorem c1Chk_8 : checkCert tblC1 (enC1 ⟨true, 0, true, false, true, 0⟩) c1Cert_0 = true := rfl
private theorem c1Chk_9 : checkCert tblC1 (enC1 ⟨true, 0, true, false, true, 1⟩) c1Cert_1 = true := rfl
private theorem c1Chk_10 : checkCert tblC1 (enC1 ⟨true, 0, true, false, true, 2⟩) c1Cert_2 = true := rfl
private theorem c1Chk_11 : checkCert tblC1 (enC1 ⟨true, 0, true, false, true, 3⟩) c1Cert_3 = true := rfl
private theorem c1Chk_12 : checkCert tblC1 (enC1 ⟨true, 0, true, false, false, 0⟩) c1Cert_7 = true := rfl
private theorem c1Chk_13 : checkCert tblC1 (enC1 ⟨true, 0, true, false, false, 1⟩) c1Cert_8 = true := rfl
private theorem c1Chk_14 : checkCert tblC1 (enC1 ⟨true, 0, true, false, false, 2⟩) c1Cert_9 = true := rfl
private theorem c1Chk_15 : checkCert tblC1 (enC1 ⟨true, 0, true, false, false, 3⟩) c1Cert_3 = true := rfl
private theorem c1Chk_16 : checkCert tblC1 (enC1 ⟨true, 0, false, true, true, 0⟩) c1Cert_10 = true := rfl
private theorem c1Chk_17 : checkCert tblC1 (enC1 ⟨true, 0, false, true, true, 1⟩) c1Cert_11 = true := rfl
private theorem c1Chk_18 : checkCert tblC1 (enC1 ⟨true, 0, false, true, true, 2⟩) c1Cert_12 = true := rfl
private theorem c1Chk_19 : checkCert tblC1 (enC1 ⟨true, 0, false, true, true, 3⟩) c1Cert_13 = true := rfl
private theorem c1Chk_20 : checkCert tblC1 (enC1 ⟨true, 0, false, true, false, 0⟩) c1Cert_14 = true := rfl
private theorem c1Chk_21 : checkCert tblC1 (enC1 ⟨true, 0, false, true, false, 1⟩) c1Cert_15 = true := rfl
private theorem c1Chk_22 : checkCert tblC1 (enC1 ⟨true, 0, false, true, false, 2⟩) c1Cert_16 = true := rfl
private theorem c1Chk_23 : checkCert tblC1 (enC1 ⟨true, 0, false, true, false, 3⟩) c1Cert_13 = true := rfl
private theorem c1Chk_24 : checkCert tblC1 (enC1 ⟨true, 0, false, false, true, 0⟩) c1Cert_10 = true := rfl
private theorem c1Chk_25 : checkCert tblC1 (enC1 ⟨true, 0, false, false, true, 1⟩) c1Cert_17 = true := rfl
private theorem c1Chk_26 : checkCert tblC1 (enC1 ⟨true, 0, false, false, true, 2⟩) c1Cert_12 = true := rfl
private theorem c1Chk_27 : checkCert tblC1 (enC1 ⟨true, 0, false, false, true, 3⟩) c1Cert_13 = true := rfl
private theorem c1Chk_28 : checkCert tblC1 (enC1 ⟨true, 0, false, false, false, 0⟩) c1Cert_18 = true := rfl
private theorem c1Chk_29 : checkCert tblC1 (enC1 ⟨true, 0, false, false, false, 1⟩) c1Cert_15 = true := rfl
private theorem c1Chk_30 : checkCert tblC1 (enC1 ⟨true, 0, false, false, false, 2⟩) c1Cert_19 = true := rfl
private theorem c1Chk_31 : checkCert tblC1 (enC1 ⟨true, 0, false, false, false, 3⟩) c1Cert_13 = true := rfl
private theorem c1Chk_32 : checkCert tblC1 (enC1 ⟨true, 1, true, true, true, 0⟩) c1Cert_20 = true := rfl
private theorem c1Chk_33 : checkCert tblC1 (enC1 ⟨true, 1, true, true, true, 1⟩) c1Cert_21 = true := rfl
private theorem c1Chk_34 : checkCert tblC1 (enC1 ⟨true, 1, true, true, true, 2⟩) c1Cert_22 = true := rfl
private theorem c1Chk_35 : checkCert tblC1 (enC1 ⟨true, 1, true, true, true, 3⟩) c1Cert_23 = true := rfl
private theorem c1Chk_36 : checkCert tblC1 (enC1 ⟨true, 1, true, true, false, 0⟩) c1Cert_24 = true := rfl
private theorem c1Chk_37 : checkCert tblC1 (enC1 ⟨true, 1, true, true, false, 1⟩) c1Cert_25 = true := rfl
private theorem c1Chk_38 : checkCert tblC1 (enC1 ⟨true, 1, true, true, false, 2⟩) c1Cert_26 = true := rfl
private theorem c1Chk_39 : checkCert tblC1 (enC1 ⟨true, 1, true, true, false, 3⟩) c1Cert_23 = true := rfl
private theorem c1Chk_40 : checkCert tblC1 (enC1 ⟨true, 1, true, false, true, 0⟩) c1Cert_20 = true := rfl
private theorem c1Chk_41 : checkCert tblC1 (enC1 ⟨true, 1, true, false, true, 1⟩) c1Cert_21 = true := rfl
private theorem c1Chk_42 : checkCert tblC1 (enC1 ⟨true, 1, true, false, true, 2⟩) c1Cert_22 = true := rfl
private theorem c1Chk_43 : checkCert tblC1 (enC1 ⟨true, 1, true, false, true, 3⟩) c1Cert_23 = true := rfl
private theorem c1Chk_44 : checkCert tblC1 (enC1 ⟨true, 1, true, false, false, 0⟩) c1Cert_24 = true := rfl
private theorem c1Chk_45 : checkCert tblC1 (enC1 ⟨true, 1, true, false, false, 1⟩) c1Cert_27 = true := rfl
private theorem c1Chk_46 : checkCert tblC1 (enC1 ⟨true, 1, true, false, false, 2⟩) c1Cert_28 = true := rfl
private theorem c1Chk_47 : checkCert tblC1 (enC1 ⟨true, 1, true, false, false, 3⟩) c1Cert_23 = true := rfl
private theorem c1Chk_48 : checkCert tblC1 (enC1 ⟨true, 1, false, true, true, 0⟩) c1Cert_29 = true := rfl
private theorem c1Chk_49 : checkCert tblC1 (enC1 ⟨true, 1, false, true, true, 1⟩) c1Cert_30 = true := rfl
private theorem c1Chk_50 : checkCert tblC1 (enC1 ⟨true, 1, false, true, true, 2⟩) c1Cert_31 = true := rfl
private theorem c1Chk_51 : checkCert tblC1 (enC1 ⟨true, 1, false, true, true, 3⟩) c1Cert_32 = true := rfl
private theorem c1Chk_52 : checkCert tblC1 (enC1 ⟨true, 1, false, true, false, 0⟩) c1Cert_33 = true := rfl
private theorem c1Chk_53 : checkCert tblC1 (enC1 ⟨true, 1, false, true, false, 1⟩) c1Cert_34 = true := rfl
private theorem c1Chk_54 : checkCert tblC1 (enC1 ⟨true, 1, false, true, false, 2⟩) c1Cert_35 = true := rfl
private theorem c1Chk_55 : checkCert tblC1 (enC1 ⟨true, 1, false, true, false, 3⟩) c1Cert_32 = true := rfl
private theorem c1Chk_56 : checkCert tblC1 (enC1 ⟨true, 1, false, false, true, 0⟩) c1Cert_29 = true := rfl
private theorem c1Chk_57 : checkCert tblC1 (enC1 ⟨true, 1, false, false, true, 1⟩) c1Cert_36 = true := rfl
private theorem c1Chk_58 : checkCert tblC1 (enC1 ⟨true, 1, false, false, true, 2⟩) c1Cert_31 = true := rfl
private theorem c1Chk_59 : checkCert tblC1 (enC1 ⟨true, 1, false, false, true, 3⟩) c1Cert_32 = true := rfl
private theorem c1Chk_60 : checkCert tblC1 (enC1 ⟨true, 1, false, false, false, 0⟩) c1Cert_37 = true := rfl
private theorem c1Chk_61 : checkCert tblC1 (enC1 ⟨true, 1, false, false, false, 1⟩) c1Cert_34 = true := rfl
private theorem c1Chk_62 : checkCert tblC1 (enC1 ⟨true, 1, false, false, false, 2⟩) c1Cert_38 = true := rfl
private theorem c1Chk_63 : checkCert tblC1 (enC1 ⟨true, 1, false, false, false, 3⟩) c1Cert_32 = true := rfl
private theorem c1Chk_64 : checkCert tblC1 (enC1 ⟨true, 2, true, true, true, 0⟩) c1Cert_39 = true := rfl
private theorem c1Chk_65 : checkCert tblC1 (enC1 ⟨true, 2, true, true, true, 1⟩) c1Cert_40 = true := rfl
private theorem c1Chk_66 : checkCert tblC1 (enC1 ⟨true, 2, true, true, true, 2⟩) c1Cert_41 = true := rfl
private theorem c1Chk_67 : checkCert tblC1 (enC1 ⟨true, 2, true, true, true, 3⟩) c1Cert_42 = true := rfl
private theorem c1Chk_68 : checkCert tblC1 (enC1 ⟨true, 2, true, true, false, 0⟩) c1Cert_43 = true := rfl
private theorem c1Chk_69 : checkCert tblC1 (enC1 ⟨true, 2, true, true, false, 1⟩) c1Cert_44 = true := rfl
private theorem c1Chk_70 : checkCert tblC1 (enC1 ⟨true, 2, true, true, false, 2⟩) c1Cert_45 = true := rfl
private theorem c1Chk_71 : checkCert tblC1 (enC1 ⟨true, 2, true, true, false, 3⟩) c1Cert_42 = true := rfl
private theorem c1Chk_72 : checkCert tblC1 (enC1 ⟨true, 2, true, false, true, 0⟩) c1Cert_39 = true := rfl
private theorem c1Chk_73 : checkCert tblC1 (enC1 ⟨true, 2, true, false, true, 1⟩) c1Cert_40 = true := rfl
private theorem c1Chk_74 : checkCert tblC1 (enC1 ⟨true, 2, true, false, true, 2⟩) c1Cert_41 = true := rfl
private theorem c1Chk_75 : checkCert tblC1 (enC1 ⟨true, 2, true, false, true, 3⟩) c1Cert_42 = true := rfl
private theorem c1Chk_76 : checkCert tblC1 (enC1 ⟨true, 2, true, false, false, 0⟩) c1Cert_43 = true := rfl
private theorem c1Chk_77 : checkCert tblC1 (enC1 ⟨true, 2, true, false, false, 1⟩) c1Cert_46 = true := rfl
private theorem c1Chk_78 : checkCert tblC1 (enC1 ⟨true, 2, true, false, false, 2⟩) c1Cert_47 = true := rfl
private theorem c1Chk_79 : checkCert tblC1 (enC1 ⟨true, 2, true, false, false, 3⟩) c1Cert_42 = true := rfl
private theorem c1Chk_80 : checkCert tblC1 (enC1 ⟨true, 2, false, true, true, 0⟩) c1Cert_48 = true := rfl
private theorem c1Chk_81 : checkCert tblC1 (enC1 ⟨true, 2, false, true, true, 1⟩) c1Cert_49 = true := rfl
private theorem c1Chk_82 : checkCert tblC1 (enC1 ⟨true, 2, false, true, true, 2⟩) c1Cert_50 = true := rfl
private theorem c1Chk_83 : checkCert tblC1 (enC1 ⟨true, 2, false, true, true, 3⟩) c1Cert_51 = true := rfl
private theorem c1Chk_84 : checkCert tblC1 (enC1 ⟨true, 2, false, true, false, 0⟩) c1Cert_52 = true := rfl
private theorem c1Chk_85 : checkCert tblC1 (enC1 ⟨true, 2, false, true, false, 1⟩) c1Cert_53 = true := rfl
private theorem c1Chk_86 : checkCert tblC1 (enC1 ⟨true, 2, false, true, false, 2⟩) c1Cert_54 = true := rfl
private theorem c1Chk_87 : checkCert tblC1 (enC1 ⟨true, 2, false, true, false, 3⟩) c1Cert_51 = true := rfl
private theorem c1Chk_88 : checkCert tblC1 (enC1 ⟨true, 2, false, false, true, 0⟩) c1Cert_48 = true := rfl
private theorem c1Chk_89 : checkCert tblC1 (enC1 ⟨true, 2, false, false, true, 1⟩) c1Cert_55 = true := rfl
private theorem c1Chk_90 : checkCert tblC1 (enC1 ⟨true, 2, false, false, true, 2⟩) c1Cert_50 = true := rfl
private theorem c1Chk_91 : checkCert tblC1 (enC1 ⟨true, 2, false, false, true, 3⟩) c1Cert_51 = true := rfl
private theorem c1Chk_92 : checkCert tblC1 (enC1 ⟨true, 2, false, false, false, 0⟩) c1Cert_56 = true := rfl
private theorem c1Chk_93 : checkCert tblC1 (enC1 ⟨true, 2, false, false, false, 1⟩) c1Cert_53 = true := rfl
private theorem c1Chk_94 : checkCert tblC1 (enC1 ⟨true, 2, false, false, false, 2⟩) c1Cert_57 = true := rfl
private theorem c1Chk_95 : checkCert tblC1 (enC1 ⟨true, 2, false, false, false, 3⟩) c1Cert_51 = true := rfl
private theorem c1Chk_96 : checkCert tblC1 (enC1 ⟨false, 0, false, true, true, 0⟩) c1Cert_58 = true := rfl
private theorem c1Chk_97 : checkCert tblC1 (enC1 ⟨false, 0, false, true, true, 1⟩) c1Cert_59 = true := rfl
private theorem c1Chk_98 : checkCert tblC1 (enC1 ⟨false, 0, false, true, true, 2⟩) c1Cert_60 = true := rfl
private theorem c1Chk_99 : checkCert tblC1 (enC1 ⟨false, 0, false, true, true, 3⟩) c1Cert_61 = true := rfl
private theorem c1Chk_100 : checkCert tblC1 (enC1 ⟨false, 0, false, true, false, 0⟩) c1Cert_62 = true := rfl
private theorem c1Chk_101 : checkCert tblC1 (enC1 ⟨false, 0, false, true, false, 1⟩) c1Cert_63 = true := rfl
private theorem c1Chk_102 : checkCert tblC1 (enC1 ⟨false, 0, false, true, false, 2⟩) c1Cert_64 = true := rfl
private theorem c1Chk_103 : checkCert tblC1 (enC1 ⟨false, 0, false, true, false, 3⟩) c1Cert_65 = true := rfl
private theorem c1Chk_104 : checkCert tblC1 (enC1 ⟨false, 0, false, false, true, 0⟩) c1Cert_66 = true := rfl
private theorem c1Chk_105 : checkCert tblC1 (enC1 ⟨false, 0, false, false, true, 1⟩) c1Cert_67 = true := rfl
private theorem c1Chk_106 : checkCert tblC1 (enC1 ⟨false, 0, false, false, true, 2⟩) c1Cert_68 = true := rfl
private theorem c1Chk_107 : checkCert tblC1 (enC1 ⟨false, 0, false, false, true, 3⟩) c1Cert_69 = true := rfl
private theorem c1Chk_108 : checkCert tblC1 (enC1 ⟨false, 0, false, false, false, 0⟩) c1Cert_70 = true := rfl
private theorem c1Chk_109 : checkCert tblC1 (enC1 ⟨false, 0, false, false, false, 1⟩) c1Cert_71 = true := rfl
private theorem c1Chk_110 : checkCert tblC1 (enC1 ⟨false, 0, false, false, false, 2⟩) c1Cert_72 = true := rfl
private theorem c1Chk_111 : checkCert tblC1 (enC1 ⟨false, 0, false, false, false, 3⟩) c1Cert_69 = true := rfl
private theorem c1Chk_112 : checkCert tblC1 (enC1 ⟨false, 1, false, true, true, 0⟩) c1Cert_73 = true := rfl
private theorem c1Chk_113 : checkCert tblC1 (enC1 ⟨false, 1, false, true, true, 1⟩) c1Cert_74 = true := rfl
private theorem c1Chk_114 : checkCert tblC1 (enC1 ⟨false, 1, false, true, true, 2⟩) c1Cert_75 = true := rfl
private theorem c1Chk_115 : checkCert tblC1 (enC1 ⟨false, 1, false, true, true, 3⟩) c1Cert_76 = true := rfl
private theorem c1Chk_116 : checkCert tblC1 (enC1 ⟨false, 1, false, true, false, 0⟩) c1Cert_77 = true := rfl
private theorem c1Chk_117 : checkCert tblC1 (enC1 ⟨false, 1, false, true, false, 1⟩) c1Cert_78 = true := rfl
private theorem c1Chk_118 : checkCert tblC1 (enC1 ⟨false, 1, false, true, false, 2⟩) c1Cert_79 = true := rfl
private theorem c1Chk_119 : checkCert tblC1 (enC1 ⟨false, 1, false, true, false, 3⟩) c1Cert_80 = true := rfl
private theorem c1Chk_120 : checkCert tblC1 (enC1 ⟨false, 1, false, false, true, 0⟩) c1Cert_81 = true := rfl
private theorem c1Chk_121 : checkCert tblC1 (enC1 ⟨false, 1, false, false, true, 1⟩) c1Cert_82 = true := rfl
private theorem c1Chk_122 : checkCert tblC1 (enC1 ⟨false, 1, false, false, true, 2⟩) c1Cert_83 = true := rfl
private theorem c1Chk_123 : checkCert tblC1 (enC1 ⟨false, 1, false, false, true, 3⟩) c1Cert_84 = true := rfl
private theorem c1Chk_124 : checkCert tblC1 (enC1 ⟨false, 1, false, false, false, 0⟩) c1Cert_85 = true := rfl
private theorem c1Chk_125 : checkCert tblC1 (enC1 ⟨false, 1, false, false, false, 1⟩) c1Cert_86 = true := rfl
private theorem c1Chk_126 : checkCert tblC1 (enC1 ⟨false, 1, false, false, false, 2⟩) c1Cert_87 = true := rfl
private theorem c1Chk_127 : checkCert tblC1 (enC1 ⟨false, 1, false, false, false, 3⟩) c1Cert_84 = true := rfl
private theorem c1Chk_128 : checkCert tblC1 (enC1 ⟨false, 2, false, true, true, 0⟩) c1Cert_88 = true := rfl
private theorem c1Chk_129 : checkCert tblC1 (enC1 ⟨false, 2, false, true, true, 1⟩) c1Cert_89 = true := rfl
private theorem c1Chk_130 : checkCert tblC1 (enC1 ⟨false, 2, false, true, true, 2⟩) c1Cert_90 = true := rfl
private theorem c1Chk_131 : checkCert tblC1 (enC1 ⟨false, 2, false, true, true, 3⟩) c1Cert_91 = true := rfl
private theorem c1Chk_132 : checkCert tblC1 (enC1 ⟨false, 2, false, true, false, 0⟩) c1Cert_92 = true := rfl
private theorem c1Chk_133 : checkCert tblC1 (enC1 ⟨false, 2, false, true, false, 1⟩) c1Cert_93 = true := rfl
private theorem c1Chk_134 : checkCert tblC1 (enC1 ⟨false, 2, false, true, false, 2⟩) c1Cert_94 = true := rfl
private theorem c1Chk_135 : checkCert tblC1 (enC1 ⟨false, 2, false, true, false, 3⟩) c1Cert_95 = true := rfl
private theorem c1Chk_136 : checkCert tblC1 (enC1 ⟨false, 2, false, false, true, 0⟩) c1Cert_96 = true := rfl
private theorem c1Chk_137 : checkCert tblC1 (enC1 ⟨false, 2, false, false, true, 1⟩) c1Cert_97 = true := rfl
private theorem c1Chk_138 : checkCert tblC1 (enC1 ⟨false, 2, false, false, true, 2⟩) c1Cert_98 = true := rfl
private theorem c1Chk_139 : checkCert tblC1 (enC1 ⟨false, 2, false, false, true, 3⟩) c1Cert_99 = true := rfl
private theorem c1Chk_140 : checkCert tblC1 (enC1 ⟨false, 2, false, false, false, 0⟩) c1Cert_100 = true := rfl
private theorem c1Chk_141 : checkCert tblC1 (enC1 ⟨false, 2, false, false, false, 1⟩) c1Cert_101 = true := rfl
private theorem c1Chk_142 : checkCert tblC1 (enC1 ⟨false, 2, false, false, false, 2⟩) c1Cert_102 = true := rfl
private theorem c1Chk_143 : checkCert tblC1 (enC1 ⟨false, 2, false, false, false, 3⟩) c1Cert_99 = true := rfl

private theorem mkHenC1
    (L m u1l c1l u1g c1g u2 c2 uOl cOl uOg cOg uO2 cO2 d1 d2 d2leM bothTT bothFF exSame exOpp rem1 rem2 mS_1
      uS_fb_u uS_fb_c cS_1 cS_fb_c cS_fb_u uS_ns_ff cS_ns_ff eS_uu eS_uc eS_cu eS_cc mO_1 uO_fb_u uO_fb_c cO_1
      cO_fb_c cO_fb_u uO_ns_ff cO_ns_ff eO_uu eO_uc eO_cu eO_cc : Nat)
    (hm1 : u1l + c1l + u1g + c1g = m) (hmO : uOl + cOl + uOg + cOg = m)
    (hep : 2 * bothTT + 2 * (uS_ns_ff + cS_ns_ff) + 3 * (eS_uu + eS_uc + eS_cu + eS_cc) + 3 * (eO_uu + eO_uc +
       eO_cu + eO_cc) + rem1 + rem2 = 3 * m)
    (hrc1 : u2 + c2 = bothTT + (uS_ns_ff + cS_ns_ff) + 2 * (eS_uu + eS_uc + eS_cu + eS_cc) + (eO_uu + eO_uc +
       eO_cu + eO_cc) + rem1)
    (hrcO : uO2 + cO2 = bothTT + (uS_ns_ff + cS_ns_ff) + (eS_uu + eS_uc + eS_cu + eS_cc) + 2 * (eO_uu + eO_uc +
       eO_cu + eO_cc) + rem2)
    (hb1 : c1l + c1g + c2 + L ≤ m) (hbO : cOl + cOg + cO2 + L ≤ m)
    (hd1 : d1 ≤ c1g) (hd2 : d2 ≤ c2) (hpS : u1g + u2 ≤ d1 + d2)
    (hd2leM_bd : d2leM ≤ d2) (hd2leM_m : u1l + d1 + d2leM ≤ m)
    (hcS_d2eff : cS_1 + uS_fb_c + cS_fb_c + d2 ≤ c2 + d2leM)
    (hS_sk : bothTT + (eO_uu + eO_uc + eO_cu + eO_cc) = mS_1 + uS_fb_u + uS_fb_c + cS_1 + cS_fb_c + cS_fb_u)
    (hS_ff : uS_ns_ff + cS_ns_ff = uS_ns_ff + cS_ns_ff)
    (hO_ff : (uS_ns_ff + cS_ns_ff) = uO_ns_ff + cO_ns_ff)
    (hu2_lb : mS_1 + uS_fb_u + uS_fb_c + uS_ns_ff + 2 * eS_uu + eS_uc + eS_cu ≤ u2)
    (hcS_part : cS_1 + cS_fb_c + cS_fb_u + cS_ns_ff + eS_cu + eS_cc + eS_uc + eS_cc ≤ c2)
    (huSfbu1 : uS_fb_u ≤ 1) (hS_fbu : uS_fb_u + cS_fb_u ≤ eS_cu) (hS_fbc : uS_fb_c + cS_fb_c ≤ eS_uc + eS_cc)
    (hSm1 : mS_1 + uS_fb_u + cS_fb_u ≤ c1l + c1g)
    (hO_sk : bothTT + (eS_uu + eS_uc + eS_cu + eS_cc) = mO_1 + uO_fb_u + uO_fb_c + cO_1 + cO_fb_c + cO_fb_u)
    (huO2_lb : mO_1 + uO_fb_u + uO_fb_c + uO_ns_ff + 2 * eO_uu + eO_uc + eO_cu ≤ uO2)
    (hcO_part : cO_1 + cO_fb_c + cO_fb_u + cO_ns_ff + eO_cu + eO_cc + eO_uc + eO_cc ≤ cO2)
    (huOfbu1 : uO_fb_u ≤ 1) (hO_fbu : uO_fb_u + cO_fb_u ≤ eO_cu) (hO_fbc : uO_fb_c + cO_fb_c ≤ eO_uc + eO_cc)
    (hOm1 : mO_1 + uO_fb_u + cO_fb_u ≤ cOl + cOg)
    (b : BranchC1)
    (hL0 : b.lMode = 0 → L = 1) (hL1 : b.lMode = 1 → 2 ≤ L) (hL2 : b.lMode = 2 → 3 ≤ L)
    (hk_st : b.isAlice = true → b.strad = true → u1l + c1l = uOl + cOl + 1)
    (hk_ev : (b.isAlice = false ∨ b.strad = false) → u1l + c1l = uOl + cOl)
    (hPhi_st1 : b.isAlice = true → b.strad = true → b.lMode = 0 → u1l ≤ cOl)
    (hPhi_st2 : b.isAlice = true → b.strad = true → (b.lMode != 0) = true → 2 * u1l ≤ 2 * cOl + L)
    (hPhi_ns : (b.isAlice = false ∨ b.strad = false) → 2 * u1l + 1 ≤ 2 * cOl + L)
    (hrem_a : b.isAlice = true → rem2 ≤ rem1 ∧ rem1 ≤ 1)
    (hrem_b : b.isAlice = false → rem1 ≤ rem2 ∧ rem2 ≤ 1)
    (hSf_t : b.uS_first = true → (1 ≤ uS_ns_ff + eS_uu + eS_uc + uS_fb_u + uS_fb_c) ∧ (c1l + c1g ≤ mS_1 +
       eS_cu))
    (hSf_f : b.uS_first = false → uS_ns_ff + eS_uu + eS_uc + uS_fb_u + uS_fb_c = 0)
    (hOf_t : b.uO_first = true → (1 ≤ uO_ns_ff + eO_uu + eO_uc + uO_fb_u + uO_fb_c) ∧ (cOl + cOg ≤ mO_1 +
       eO_cu))
    (hOf_f : b.uO_first = false → uO_ns_ff + eO_uu + eO_uc + uO_fb_u + uO_fb_c = 0)
    (hO_raw0 : b.oMode = 0 → uS_ns_ff + cS_ns_ff + (eO_uu + eO_uc + eO_cu + eO_cc) + uO_fb_u + uO_fb_c + cO_fb_c +
       cO_fb_u = 0)
    (hO_rawA : b.oMode = 1 → uOg ≤ cO_1)
    (hO_rawB : b.oMode = 2 → cOl ≤ cO_1)
    (hO_rawC : b.oMode = 3 → cOl + cOg ≤ mO_1 + cO_1) :
    let env := envC1 L m u1l c1l u1g c1g u2 c2 uOl cOl uOg cOg uO2 cO2 d1 d2 d2leM bothTT bothFF exSame exOpp rem1
      rem2 mS_1 uS_fb_u uS_fb_c cS_1 cS_fb_c cS_fb_u uS_ns_ff cS_ns_ff eS_uu eS_uc eS_cu eS_cc mO_1 uO_fb_u
      uO_fb_c cO_1 cO_fb_c cO_fb_u uO_ns_ff cO_ns_ff eO_uu eO_uc eO_cu eO_cc;
    ∀ id, enC1 b id = true →
      if (tblC1 id).1 then evalLinPos env (tblC1 id).2.1 = evalLinPos env (tblC1 id).2.2
      else evalLinPos env (tblC1 id).2.1 ≤ evalLinPos env (tblC1 id).2.2 := by
  intro env id hfl
  match id with
  | 0 =>
    have hL : evalLinPos env (tblC1 0).2.1 = 0 + (1 * L + (0)) := rfl
    have hR : evalLinPos env (tblC1 0).2.2 = 1 + (0) := rfl
    have hB : (tblC1 0).1 = true := rfl
    rw [hB, hL, hR]
    have hfl : (b.lMode == 0) = true := hfl
    have hp : L = 1 :=
      hL0 (natBeq hfl)
    exact c1Row_0 L hp
  | 1 =>
    have hL : evalLinPos env (tblC1 1).2.1 = 2 + (0) := rfl
    have hR : evalLinPos env (tblC1 1).2.2 = 0 + (1 * L + (0)) := rfl
    have hB : (tblC1 1).1 = false := rfl
    rw [hB, hL, hR]
    have hfl : (b.lMode == 1) = true := hfl
    have hp : 2 ≤ L :=
      hL1 (natBeq hfl)
    exact c1Row_1 L hp
  | 2 =>
    have hL : evalLinPos env (tblC1 2).2.1 = 3 + (0) := rfl
    have hR : evalLinPos env (tblC1 2).2.2 = 0 + (1 * L + (0)) := rfl
    have hB : (tblC1 2).1 = false := rfl
    rw [hB, hL, hR]
    have hfl : (b.lMode == 2) = true := hfl
    have hp : 3 ≤ L :=
      hL2 (natBeq hfl)
    exact c1Row_2 L hp
  | 3 =>
    have hL : evalLinPos env (tblC1 3).2.1 = 0 + (1 * u1l + (1 * c1l + (0))) := rfl
    have hR : evalLinPos env (tblC1 3).2.2 = 1 + (1 * uOl + (1 * cOl + (0))) := rfl
    have hB : (tblC1 3).1 = true := rfl
    rw [hB, hL, hR]
    have hfl : (b.isAlice && b.strad) = true := hfl
    have hp : u1l + c1l = uOl + cOl + 1 :=
      (let hb := Bool.and_eq_true_iff.mp hfl; hk_st hb.1 hb.2)
    exact c1Row_3 u1l c1l uOl cOl hp
  | 4 =>
    have hL : evalLinPos env (tblC1 4).2.1 = 0 + (1 * u1l + (1 * c1l + (0))) := rfl
    have hR : evalLinPos env (tblC1 4).2.2 = 0 + (1 * uOl + (1 * cOl + (0))) := rfl
    have hB : (tblC1 4).1 = true := rfl
    rw [hB, hL, hR]
    have hfl : (!b.isAlice || !b.strad) = true := hfl
    have hp : u1l + c1l = uOl + cOl :=
      (let hb := Bool.or_eq_true_iff.mp hfl;
      hk_ev (hb.elim (fun h => Or.inl (boolNot h)) (fun h => Or.inr (boolNot h))))
    exact c1Row_4 u1l c1l uOl cOl hp
  | 5 =>
    have hL : evalLinPos env (tblC1 5).2.1 = 0 + (1 * u1l + (0)) := rfl
    have hR : evalLinPos env (tblC1 5).2.2 = 0 + (1 * cOl + (0)) := rfl
    have hB : (tblC1 5).1 = false := rfl
    rw [hB, hL, hR]
    have hfl : (b.isAlice && b.strad && b.lMode == 0) = true := hfl
    have hp : u1l ≤ cOl :=
      (let hb := Bool.and_eq_true_iff.mp hfl; let ha := Bool.and_eq_true_iff.mp hb.1;
      hPhi_st1 ha.1 ha.2 (natBeq hb.2))
    exact c1Row_5 u1l cOl hp
  | 6 =>
    have hL : evalLinPos env (tblC1 6).2.1 = 0 + (2 * u1l + (0)) := rfl
    have hR : evalLinPos env (tblC1 6).2.2 = 0 + (1 * L + (2 * cOl + (0))) := rfl
    have hB : (tblC1 6).1 = false := rfl
    rw [hB, hL, hR]
    have hfl : (b.isAlice && b.strad && b.lMode != 0) = true := hfl
    have hp : 2 * u1l ≤ 2 * cOl + L :=
      (let hb := Bool.and_eq_true_iff.mp hfl; let ha := Bool.and_eq_true_iff.mp hb.1;
      hPhi_st2 ha.1 ha.2 hb.2)
    exact c1Row_6 L u1l cOl hp
  | 7 =>
    have hL : evalLinPos env (tblC1 7).2.1 = 1 + (2 * u1l + (0)) := rfl
    have hR : evalLinPos env (tblC1 7).2.2 = 0 + (1 * L + (2 * cOl + (0))) := rfl
    have hB : (tblC1 7).1 = false := rfl
    rw [hB, hL, hR]
    have hfl : (!b.isAlice || !b.strad) = true := hfl
    have hp : 2 * u1l + 1 ≤ 2 * cOl + L :=
      (let hb := Bool.or_eq_true_iff.mp hfl;
      hPhi_ns (hb.elim (fun h => Or.inl (boolNot h)) (fun h => Or.inr (boolNot h))))
    exact c1Row_7 L u1l cOl hp
  | 8 =>
    have hL : evalLinPos env (tblC1 8).2.1 = 0 + (1 * u1l + (1 * c1l + (1 * u1g + (1 * c1g + (0))))) := rfl
    have hR : evalLinPos env (tblC1 8).2.2 = 0 + (1 * m + (0)) := rfl
    have hB : (tblC1 8).1 = true := rfl
    rw [hB, hL, hR]
    exact c1Row_8 m u1l c1l u1g c1g hm1
  | 9 =>
    have hL : evalLinPos env (tblC1 9).2.1 = 0 + (1 * uOl + (1 * cOl + (1 * uOg + (1 * cOg + (0))))) := rfl
    have hR : evalLinPos env (tblC1 9).2.2 = 0 + (1 * m + (0)) := rfl
    have hB : (tblC1 9).1 = true := rfl
    rw [hB, hL, hR]
    exact c1Row_9 m uOl cOl uOg cOg hmO
  | 10 =>
    have hL : evalLinPos env (tblC1 10).2.1 = 0 + (2 * bothTT + (1 * rem1 + (1 * rem2 + (2 * uS_ns_ff + (
        2 * cS_ns_ff + (3 * eS_uu + (3 * eS_uc + (3 * eS_cu + (3 * eS_cc + (3 * eO_uu + (3 * eO_uc + (
        3 * eO_cu + (3 * eO_cc + (0)))))))))))))) := rfl
    have hR : evalLinPos env (tblC1 10).2.2 = 0 + (3 * m + (0)) := rfl
    have hB : (tblC1 10).1 = true := rfl
    rw [hB, hL, hR]
    exact c1Row_10 m bothTT rem1 rem2 uS_ns_ff cS_ns_ff eS_uu eS_uc eS_cu eS_cc eO_uu eO_uc eO_cu eO_cc hep
  | 11 =>
    have hL : evalLinPos env (tblC1 11).2.1 = 0 + (1 * u2 + (1 * c2 + (0))) := rfl
    have hR : evalLinPos env (tblC1 11).2.2 = 0 + (1 * bothTT + (1 * rem1 + (1 * uS_ns_ff + (1 * cS_ns_ff + (
        2 * eS_uu + (2 * eS_uc + (2 * eS_cu + (2 * eS_cc + (1 * eO_uu + (1 * eO_uc + (1 * eO_cu + (1 * eO_cc + (
        0))))))))))))) := rfl
    have hB : (tblC1 11).1 = true := rfl
    rw [hB, hL, hR]
    exact c1Row_11 u2 c2 bothTT rem1 uS_ns_ff cS_ns_ff eS_uu eS_uc eS_cu eS_cc eO_uu eO_uc eO_cu eO_cc hrc1
  | 12 =>
    have hL : evalLinPos env (tblC1 12).2.1 = 0 + (1 * uO2 + (1 * cO2 + (0))) := rfl
    have hR : evalLinPos env (tblC1 12).2.2 = 0 + (1 * bothTT + (1 * rem2 + (1 * uS_ns_ff + (1 * cS_ns_ff + (
        1 * eS_uu + (1 * eS_uc + (1 * eS_cu + (1 * eS_cc + (2 * eO_uu + (2 * eO_uc + (2 * eO_cu + (2 * eO_cc + (
        0))))))))))))) := rfl
    have hB : (tblC1 12).1 = true := rfl
    rw [hB, hL, hR]
    exact c1Row_12 uO2 cO2 bothTT rem2 uS_ns_ff cS_ns_ff eS_uu eS_uc eS_cu eS_cc eO_uu eO_uc eO_cu eO_cc hrcO
  | 13 =>
    have hL : evalLinPos env (tblC1 13).2.1 = 0 + (1 * L + (1 * c1l + (1 * c1g + (1 * c2 + (0))))) := rfl
    have hR : evalLinPos env (tblC1 13).2.2 = 0 + (1 * m + (0)) := rfl
    have hB : (tblC1 13).1 = false := rfl
    rw [hB, hL, hR]
    exact c1Row_13 L m c1l c1g c2 hb1
  | 14 =>
    have hL : evalLinPos env (tblC1 14).2.1 = 0 + (1 * L + (1 * cOl + (1 * cOg + (1 * cO2 + (0))))) := rfl
    have hR : evalLinPos env (tblC1 14).2.2 = 0 + (1 * m + (0)) := rfl
    have hB : (tblC1 14).1 = false := rfl
    rw [hB, hL, hR]
    exact c1Row_14 L m cOl cOg cO2 hbO
  | 15 =>
    have hL : evalLinPos env (tblC1 15).2.1 = 0 + (1 * rem2 + (0)) := rfl
    have hR : evalLinPos env (tblC1 15).2.2 = 0 + (1 * rem1 + (0)) := rfl
    have hB : (tblC1 15).1 = false := rfl
    rw [hB, hL, hR]
    have hfl : (b.isAlice) = true := hfl
    have hp : rem2 ≤ rem1 :=
      (hrem_a hfl).1
    exact c1Row_15 rem1 rem2 hp
  | 16 =>
    have hL : evalLinPos env (tblC1 16).2.1 = 0 + (1 * rem1 + (0)) := rfl
    have hR : evalLinPos env (tblC1 16).2.2 = 1 + (0) := rfl
    have hB : (tblC1 16).1 = false := rfl
    rw [hB, hL, hR]
    have hfl : (b.isAlice) = true := hfl
    have hp : rem1 ≤ 1 :=
      (hrem_a hfl).2
    exact c1Row_16 rem1 hp
  | 17 =>
    have hL : evalLinPos env (tblC1 17).2.1 = 0 + (1 * rem1 + (0)) := rfl
    have hR : evalLinPos env (tblC1 17).2.2 = 0 + (1 * rem2 + (0)) := rfl
    have hB : (tblC1 17).1 = false := rfl
    rw [hB, hL, hR]
    have hfl : (!b.isAlice) = true := hfl
    have hp : rem1 ≤ rem2 :=
      (hrem_b (boolNot hfl)).1
    exact c1Row_17 rem1 rem2 hp
  | 18 =>
    have hL : evalLinPos env (tblC1 18).2.1 = 0 + (1 * rem2 + (0)) := rfl
    have hR : evalLinPos env (tblC1 18).2.2 = 1 + (0) := rfl
    have hB : (tblC1 18).1 = false := rfl
    rw [hB, hL, hR]
    have hfl : (!b.isAlice) = true := hfl
    have hp : rem2 ≤ 1 :=
      (hrem_b (boolNot hfl)).2
    exact c1Row_18 rem2 hp
  | 19 =>
    have hL : evalLinPos env (tblC1 19).2.1 = 0 + (1 * d1 + (0)) := rfl
    have hR : evalLinPos env (tblC1 19).2.2 = 0 + (1 * c1g + (0)) := rfl
    have hB : (tblC1 19).1 = false := rfl
    rw [hB, hL, hR]
    exact c1Row_19 c1g d1 hd1
  | 20 =>
    have hL : evalLinPos env (tblC1 20).2.1 = 0 + (1 * d2 + (0)) := rfl
    have hR : evalLinPos env (tblC1 20).2.2 = 0 + (1 * c2 + (0)) := rfl
    have hB : (tblC1 20).1 = false := rfl
    rw [hB, hL, hR]
    exact c1Row_20 c2 d2 hd2
  | 21 =>
    have hL : evalLinPos env (tblC1 21).2.1 = 0 + (1 * u1g + (1 * u2 + (0))) := rfl
    have hR : evalLinPos env (tblC1 21).2.2 = 0 + (1 * d1 + (1 * d2 + (0))) := rfl
    have hB : (tblC1 21).1 = false := rfl
    rw [hB, hL, hR]
    exact c1Row_21 u1g u2 d1 d2 hpS
  | 22 =>
    have hL : evalLinPos env (tblC1 22).2.1 = 0 + (1 * d2leM + (0)) := rfl
    have hR : evalLinPos env (tblC1 22).2.2 = 0 + (1 * d2 + (0)) := rfl
    have hB : (tblC1 22).1 = false := rfl
    rw [hB, hL, hR]
    exact c1Row_22 d2 d2leM hd2leM_bd
  | 23 =>
    have hL : evalLinPos env (tblC1 23).2.1 = 0 + (1 * u1l + (1 * d1 + (1 * d2leM + (0)))) := rfl
    have hR : evalLinPos env (tblC1 23).2.2 = 0 + (1 * m + (0)) := rfl
    have hB : (tblC1 23).1 = false := rfl
    rw [hB, hL, hR]
    exact c1Row_23 m u1l d1 d2leM hd2leM_m
  | 24 =>
    have hL : evalLinPos env (tblC1 24).2.1 = 0 + (1 * d2 + (1 * uS_fb_c + (1 * cS_1 + (1 * cS_fb_c + (
        0))))) := rfl
    have hR : evalLinPos env (tblC1 24).2.2 = 0 + (1 * c2 + (1 * d2leM + (0))) := rfl
    have hB : (tblC1 24).1 = false := rfl
    rw [hB, hL, hR]
    exact c1Row_24 c2 d2 d2leM uS_fb_c cS_1 cS_fb_c hcS_d2eff
  | 25 =>
    have hL : evalLinPos env (tblC1 25).2.1 = 0 + (1 * bothTT + (1 * eO_uu + (1 * eO_uc + (1 * eO_cu + (
        1 * eO_cc + (0)))))) := rfl
    have hR : evalLinPos env (tblC1 25).2.2 = 0 + (1 * mS_1 + (1 * uS_fb_u + (1 * uS_fb_c + (1 * cS_1 + (
        1 * cS_fb_c + (1 * cS_fb_u + (0))))))) := rfl
    have hB : (tblC1 25).1 = true := rfl
    rw [hB, hL, hR]
    exact c1Row_25 bothTT mS_1 uS_fb_u uS_fb_c cS_1 cS_fb_c cS_fb_u eO_uu eO_uc eO_cu eO_cc hS_sk
  | 26 =>
    have hL : evalLinPos env (tblC1 26).2.1 = 0 + (1 * uS_ns_ff + (1 * cS_ns_ff + (0))) := rfl
    have hR : evalLinPos env (tblC1 26).2.2 = 0 + (1 * uS_ns_ff + (1 * cS_ns_ff + (0))) := rfl
    have hB : (tblC1 26).1 = true := rfl
    rw [hB, hL, hR]
    exact c1Row_26 uS_ns_ff cS_ns_ff hS_ff
  | 27 =>
    have hL : evalLinPos env (tblC1 27).2.1 = 0 + (1 * uS_ns_ff + (1 * cS_ns_ff + (0))) := rfl
    have hR : evalLinPos env (tblC1 27).2.2 = 0 + (1 * uO_ns_ff + (1 * cO_ns_ff + (0))) := rfl
    have hB : (tblC1 27).1 = true := rfl
    rw [hB, hL, hR]
    exact c1Row_27 uS_ns_ff cS_ns_ff uO_ns_ff cO_ns_ff hO_ff
  | 28 =>
    have hL : evalLinPos env (tblC1 28).2.1 = 0 + (1 * mS_1 + (1 * uS_fb_u + (1 * uS_fb_c + (1 * uS_ns_ff + (
        2 * eS_uu + (1 * eS_uc + (1 * eS_cu + (0)))))))) := rfl
    have hR : evalLinPos env (tblC1 28).2.2 = 0 + (1 * u2 + (0)) := rfl
    have hB : (tblC1 28).1 = false := rfl
    rw [hB, hL, hR]
    exact c1Row_28 u2 mS_1 uS_fb_u uS_fb_c uS_ns_ff eS_uu eS_uc eS_cu hu2_lb
  | 29 =>
    have hL : evalLinPos env (tblC1 29).2.1 = 0 + (1 * cS_1 + (1 * cS_fb_c + (1 * cS_fb_u + (1 * cS_ns_ff + (
        1 * eS_uc + (1 * eS_cu + (2 * eS_cc + (0)))))))) := rfl
    have hR : evalLinPos env (tblC1 29).2.2 = 0 + (1 * c2 + (0)) := rfl
    have hB : (tblC1 29).1 = false := rfl
    rw [hB, hL, hR]
    exact c1Row_29 c2 cS_1 cS_fb_c cS_fb_u cS_ns_ff eS_uc eS_cu eS_cc hcS_part
  | 30 =>
    have hL : evalLinPos env (tblC1 30).2.1 = 0 + (1 * uS_fb_u + (0)) := rfl
    have hR : evalLinPos env (tblC1 30).2.2 = 1 + (0) := rfl
    have hB : (tblC1 30).1 = false := rfl
    rw [hB, hL, hR]
    exact c1Row_30 uS_fb_u huSfbu1
  | 31 =>
    have hL : evalLinPos env (tblC1 31).2.1 = 0 + (1 * uS_fb_u + (1 * cS_fb_u + (0))) := rfl
    have hR : evalLinPos env (tblC1 31).2.2 = 0 + (1 * eS_cu + (0)) := rfl
    have hB : (tblC1 31).1 = false := rfl
    rw [hB, hL, hR]
    exact c1Row_31 uS_fb_u cS_fb_u eS_cu hS_fbu
  | 32 =>
    have hL : evalLinPos env (tblC1 32).2.1 = 0 + (1 * uS_fb_c + (1 * cS_fb_c + (0))) := rfl
    have hR : evalLinPos env (tblC1 32).2.2 = 0 + (1 * eS_uc + (1 * eS_cc + (0))) := rfl
    have hB : (tblC1 32).1 = false := rfl
    rw [hB, hL, hR]
    exact c1Row_32 uS_fb_c cS_fb_c eS_uc eS_cc hS_fbc
  | 33 =>
    have hL : evalLinPos env (tblC1 33).2.1 = 0 + (1 * mS_1 + (1 * uS_fb_u + (1 * cS_fb_u + (0)))) := rfl
    have hR : evalLinPos env (tblC1 33).2.2 = 0 + (1 * c1l + (1 * c1g + (0))) := rfl
    have hB : (tblC1 33).1 = false := rfl
    rw [hB, hL, hR]
    exact c1Row_33 c1l c1g mS_1 uS_fb_u cS_fb_u hSm1
  | 34 =>
    have hL : evalLinPos env (tblC1 34).2.1 = 1 + (0) := rfl
    have hR : evalLinPos env (tblC1 34).2.2 = 0 + (1 * uS_fb_u + (1 * uS_fb_c + (1 * uS_ns_ff + (1 * eS_uu + (
        1 * eS_uc + (0)))))) := rfl
    have hB : (tblC1 34).1 = false := rfl
    rw [hB, hL, hR]
    have hfl : (b.uS_first) = true := hfl
    have hp : 1 ≤ uS_ns_ff + eS_uu + eS_uc + uS_fb_u + uS_fb_c :=
      (hSf_t hfl).1
    exact c1Row_34 uS_fb_u uS_fb_c uS_ns_ff eS_uu eS_uc hp
  | 35 =>
    have hL : evalLinPos env (tblC1 35).2.1 = 0 + (1 * c1l + (1 * c1g + (0))) := rfl
    have hR : evalLinPos env (tblC1 35).2.2 = 0 + (1 * mS_1 + (1 * eS_cu + (0))) := rfl
    have hB : (tblC1 35).1 = false := rfl
    rw [hB, hL, hR]
    have hfl : (b.uS_first) = true := hfl
    have hp : c1l + c1g ≤ mS_1 + eS_cu :=
      (hSf_t hfl).2
    exact c1Row_35 c1l c1g mS_1 eS_cu hp
  | 36 =>
    have hL : evalLinPos env (tblC1 36).2.1 = 0 + (1 * uS_fb_u + (1 * uS_fb_c + (1 * uS_ns_ff + (1 * eS_uu + (
        1 * eS_uc + (0)))))) := rfl
    have hR : evalLinPos env (tblC1 36).2.2 = 0 + (0) := rfl
    have hB : (tblC1 36).1 = true := rfl
    rw [hB, hL, hR]
    have hfl : (!b.uS_first) = true := hfl
    have hp : uS_ns_ff + eS_uu + eS_uc + uS_fb_u + uS_fb_c = 0 :=
      hSf_f (boolNot hfl)
    exact c1Row_36 uS_fb_u uS_fb_c uS_ns_ff eS_uu eS_uc hp
  | 37 =>
    have hL : evalLinPos env (tblC1 37).2.1 = 0 + (1 * bothTT + (1 * eS_uu + (1 * eS_uc + (1 * eS_cu + (
        1 * eS_cc + (0)))))) := rfl
    have hR : evalLinPos env (tblC1 37).2.2 = 0 + (1 * mO_1 + (1 * uO_fb_u + (1 * uO_fb_c + (1 * cO_1 + (
        1 * cO_fb_c + (1 * cO_fb_u + (0))))))) := rfl
    have hB : (tblC1 37).1 = true := rfl
    rw [hB, hL, hR]
    exact c1Row_37 bothTT eS_uu eS_uc eS_cu eS_cc mO_1 uO_fb_u uO_fb_c cO_1 cO_fb_c cO_fb_u hO_sk
  | 38 =>
    have hL : evalLinPos env (tblC1 38).2.1 = 0 + (1 * mO_1 + (1 * uO_fb_u + (1 * uO_fb_c + (1 * uO_ns_ff + (
        2 * eO_uu + (1 * eO_uc + (1 * eO_cu + (0)))))))) := rfl
    have hR : evalLinPos env (tblC1 38).2.2 = 0 + (1 * uO2 + (0)) := rfl
    have hB : (tblC1 38).1 = false := rfl
    rw [hB, hL, hR]
    exact c1Row_38 uO2 mO_1 uO_fb_u uO_fb_c uO_ns_ff eO_uu eO_uc eO_cu huO2_lb
  | 39 =>
    have hL : evalLinPos env (tblC1 39).2.1 = 0 + (1 * cO_1 + (1 * cO_fb_c + (1 * cO_fb_u + (1 * cO_ns_ff + (
        1 * eO_uc + (1 * eO_cu + (2 * eO_cc + (0)))))))) := rfl
    have hR : evalLinPos env (tblC1 39).2.2 = 0 + (1 * cO2 + (0)) := rfl
    have hB : (tblC1 39).1 = false := rfl
    rw [hB, hL, hR]
    exact c1Row_39 cO2 cO_1 cO_fb_c cO_fb_u cO_ns_ff eO_uc eO_cu eO_cc hcO_part
  | 40 =>
    have hL : evalLinPos env (tblC1 40).2.1 = 0 + (1 * uO_fb_u + (0)) := rfl
    have hR : evalLinPos env (tblC1 40).2.2 = 1 + (0) := rfl
    have hB : (tblC1 40).1 = false := rfl
    rw [hB, hL, hR]
    exact c1Row_40 uO_fb_u huOfbu1
  | 41 =>
    have hL : evalLinPos env (tblC1 41).2.1 = 0 + (1 * uO_fb_u + (1 * cO_fb_u + (0))) := rfl
    have hR : evalLinPos env (tblC1 41).2.2 = 0 + (1 * eO_cu + (0)) := rfl
    have hB : (tblC1 41).1 = false := rfl
    rw [hB, hL, hR]
    exact c1Row_41 uO_fb_u cO_fb_u eO_cu hO_fbu
  | 42 =>
    have hL : evalLinPos env (tblC1 42).2.1 = 0 + (1 * uO_fb_c + (1 * cO_fb_c + (0))) := rfl
    have hR : evalLinPos env (tblC1 42).2.2 = 0 + (1 * eO_uc + (1 * eO_cc + (0))) := rfl
    have hB : (tblC1 42).1 = false := rfl
    rw [hB, hL, hR]
    exact c1Row_42 uO_fb_c cO_fb_c eO_uc eO_cc hO_fbc
  | 43 =>
    have hL : evalLinPos env (tblC1 43).2.1 = 0 + (1 * mO_1 + (1 * uO_fb_u + (1 * cO_fb_u + (0)))) := rfl
    have hR : evalLinPos env (tblC1 43).2.2 = 0 + (1 * cOl + (1 * cOg + (0))) := rfl
    have hB : (tblC1 43).1 = false := rfl
    rw [hB, hL, hR]
    exact c1Row_43 cOl cOg mO_1 uO_fb_u cO_fb_u hOm1
  | 44 =>
    have hL : evalLinPos env (tblC1 44).2.1 = 1 + (0) := rfl
    have hR : evalLinPos env (tblC1 44).2.2 = 0 + (1 * uO_fb_u + (1 * uO_fb_c + (1 * uO_ns_ff + (1 * eO_uu + (
        1 * eO_uc + (0)))))) := rfl
    have hB : (tblC1 44).1 = false := rfl
    rw [hB, hL, hR]
    have hfl : (b.uO_first) = true := hfl
    have hp : 1 ≤ uO_ns_ff + eO_uu + eO_uc + uO_fb_u + uO_fb_c :=
      (hOf_t hfl).1
    exact c1Row_44 uO_fb_u uO_fb_c uO_ns_ff eO_uu eO_uc hp
  | 45 =>
    have hL : evalLinPos env (tblC1 45).2.1 = 0 + (1 * cOl + (1 * cOg + (0))) := rfl
    have hR : evalLinPos env (tblC1 45).2.2 = 0 + (1 * mO_1 + (1 * eO_cu + (0))) := rfl
    have hB : (tblC1 45).1 = false := rfl
    rw [hB, hL, hR]
    have hfl : (b.uO_first) = true := hfl
    have hp : cOl + cOg ≤ mO_1 + eO_cu :=
      (hOf_t hfl).2
    exact c1Row_45 cOl cOg mO_1 eO_cu hp
  | 46 =>
    have hL : evalLinPos env (tblC1 46).2.1 = 0 + (1 * uO_fb_u + (1 * uO_fb_c + (1 * uO_ns_ff + (1 * eO_uu + (
        1 * eO_uc + (0)))))) := rfl
    have hR : evalLinPos env (tblC1 46).2.2 = 0 + (0) := rfl
    have hB : (tblC1 46).1 = true := rfl
    rw [hB, hL, hR]
    have hfl : (!b.uO_first) = true := hfl
    have hp : uO_ns_ff + eO_uu + eO_uc + uO_fb_u + uO_fb_c = 0 :=
      hOf_f (boolNot hfl)
    exact c1Row_46 uO_fb_u uO_fb_c uO_ns_ff eO_uu eO_uc hp
  | 47 =>
    have hL : evalLinPos env (tblC1 47).2.1 = 0 + (1 * uS_ns_ff + (1 * cS_ns_ff + (1 * uO_fb_u + (
        1 * uO_fb_c + (1 * cO_fb_c + (1 * cO_fb_u + (1 * eO_uu + (1 * eO_uc + (1 * eO_cu + (1 * eO_cc + (
        0))))))))))) := rfl
    have hR : evalLinPos env (tblC1 47).2.2 = 0 + (0) := rfl
    have hB : (tblC1 47).1 = true := rfl
    rw [hB, hL, hR]
    have hfl : (b.oMode == 0) = true := hfl
    have hp : (uS_ns_ff + cS_ns_ff) + (eO_uu + eO_uc + eO_cu + eO_cc) + uO_fb_u + uO_fb_c + cO_fb_c +
       cO_fb_u = 0 :=
      hO_raw0 (natBeq hfl)
    exact c1Row_47 uS_ns_ff cS_ns_ff uO_fb_u uO_fb_c cO_fb_c cO_fb_u eO_uu eO_uc eO_cu eO_cc hp
  | 48 =>
    have hL : evalLinPos env (tblC1 48).2.1 = 0 + (1 * uOg + (0)) := rfl
    have hR : evalLinPos env (tblC1 48).2.2 = 0 + (1 * cO_1 + (0)) := rfl
    have hB : (tblC1 48).1 = false := rfl
    rw [hB, hL, hR]
    have hfl : (b.oMode == 1) = true := hfl
    have hp : uOg ≤ cO_1 :=
      hO_rawA (natBeq hfl)
    exact c1Row_48 uOg cO_1 hp
  | 49 =>
    have hL : evalLinPos env (tblC1 49).2.1 = 0 + (1 * cOl + (0)) := rfl
    have hR : evalLinPos env (tblC1 49).2.2 = 0 + (1 * cO_1 + (0)) := rfl
    have hB : (tblC1 49).1 = false := rfl
    rw [hB, hL, hR]
    have hfl : (b.oMode == 2) = true := hfl
    have hp : cOl ≤ cO_1 :=
      hO_rawB (natBeq hfl)
    exact c1Row_49 cOl cO_1 hp
  | 50 =>
    have hL : evalLinPos env (tblC1 50).2.1 = 0 + (1 * cOl + (1 * cOg + (0))) := rfl
    have hR : evalLinPos env (tblC1 50).2.2 = 0 + (1 * mO_1 + (1 * cO_1 + (0))) := rfl
    have hB : (tblC1 50).1 = false := rfl
    rw [hB, hL, hR]
    have hfl : (b.oMode == 3) = true := hfl
    have hp : cOl + cOg ≤ mO_1 + cO_1 :=
      hO_rawC (natBeq hfl)
    exact c1Row_50 cOl cOg mO_1 cO_1 hp
  | k + 51 =>
    exfalso; have hblt : Nat.ble (k + 51 + 1) 51 = true := hfl
    exact absurd (Nat.le_of_ble_eq_true hblt) (by omega)

/-- Pure arithmetic infeasibility certificate for repaired `[BEGY-E5]` / `[BEGY-E5b]` Case 1
(`w* ≤ 2*m`) across all `144` sound branch combinations. -/
theorem arith_case1_repaired
    (isAlice : Bool)
    (L m u1l c1l u1g c1g u2 c2 uOl cOl uOg cOg uO2 cO2 d1 d2 d2leM : Nat)
    (bothTT bothFF exSame exOpp rem1 rem2 : Nat)
    (mS_1 uS_fb_u uS_fb_c cS_1 cS_fb_c cS_fb_u uS_ns_ff cS_ns_ff : Nat)
    (eS_uu eS_uc eS_cu eS_cc : Nat)
    (mO_1 uO_fb_u uO_fb_c cO_1 cO_fb_c cO_fb_u uO_ns_ff cO_ns_ff : Nat)
    (eO_uu eO_uc eO_cu eO_cc cS_rS cO_rO : Nat)
    (hL : 1 ≤ L)
    (hphi_disj : (isAlice = true ∧ u1l + c1l = uOl + cOl + 1 ∧
        ((2 ≤ L ∧ 2 * u1l ≤ 2 * cOl + L) ∨ (L = 1 ∧ u1l ≤ cOl))) ∨
      (u1l + c1l = uOl + cOl ∧ 2 * u1l + 1 ≤ 2 * cOl + L))
    (hm1 : u1l + c1l + u1g + c1g = m) (hmO : uOl + cOl + uOg + cOg = m)
    (hep : 2 * bothTT + 2 * bothFF + 3 * exSame + 3 * exOpp + rem1 + rem2 = 3 * m)
    (hrc1 : u2 + c2 = bothTT + bothFF + 2 * exSame + exOpp + rem1)
    (hrcO : uO2 + cO2 = bothTT + bothFF + exSame + 2 * exOpp + rem2)
    (hb1 : c1l + c1g + c2 + L ≤ m) (hbO : cOl + cOg + cO2 + L ≤ m)
    (hrem_disj : (isAlice = true ∧ rem2 ≤ rem1 ∧ rem1 ≤ 1) ∨
      (isAlice = false ∧ rem1 ≤ rem2 ∧ rem2 ≤ 1))
    (hd1 : d1 ≤ c1g) (hd2 : d2 ≤ c2) (hpS : u1g + u2 ≤ d1 + d2)
    (hd2leM_bd : d2leM ≤ d2) (hd2leM_m : u1l + d1 + d2leM ≤ m)
    (hcS_d2eff : cS_1 + uS_fb_c + cS_fb_c + d2 ≤ c2 + d2leM)
    (hS_sk_eq : bothTT + exOpp = mS_1 + uS_fb_u + uS_fb_c + cS_1 + cS_fb_c + cS_fb_u)
    (hS_ff_eq : bothFF = uS_ns_ff + cS_ns_ff)
    (heS_eq : exSame = eS_uu + eS_uc + eS_cu + eS_cc)
    (hu2_lb : mS_1 + uS_fb_u + uS_fb_c + uS_ns_ff + 2 * eS_uu + eS_uc + eS_cu ≤ u2)
    (hcS_rS_eq : cS_rS = cS_1 + cS_fb_c + cS_fb_u + cS_ns_ff + eS_cu + eS_cc)
    (hcS_part : cS_rS + eS_uc + eS_cc ≤ c2)
    (huSfbu_1 : uS_fb_u ≤ 1) (hS_fbu_bd : uS_fb_u + cS_fb_u ≤ eS_cu)
    (hS_fbc_bd : uS_fb_c + cS_fb_c ≤ eS_uc + eS_cc)
    (hSm1 : mS_1 + uS_fb_u + cS_fb_u ≤ c1l + c1g)
    (hS_first_impl : 1 ≤ uS_ns_ff + eS_uu + eS_uc + uS_fb_u + uS_fb_c →
      c1l + c1g ≤ mS_1 + eS_cu)
    (hO_sk_eq : bothTT + exSame = mO_1 + uO_fb_u + uO_fb_c + cO_1 + cO_fb_c + cO_fb_u)
    (hO_ff_eq : bothFF = uO_ns_ff + cO_ns_ff)
    (heO_eq : exOpp = eO_uu + eO_uc + eO_cu + eO_cc)
    (huO2_lb : mO_1 + uO_fb_u + uO_fb_c + uO_ns_ff + 2 * eO_uu + eO_uc + eO_cu ≤ uO2)
    (hcO_rO_eq : cO_rO = cO_1 + cO_fb_c + cO_fb_u + cO_ns_ff + eO_cu + eO_cc)
    (hcO_part : cO_rO + eO_uc + eO_cc ≤ cO2)
    (huOfbu_1 : uO_fb_u ≤ 1) (hO_fbu_bd : uO_fb_u + cO_fb_u ≤ eO_cu)
    (hO_fbc_bd : uO_fb_c + cO_fb_c ≤ eO_uc + eO_cc)
    (hOm1 : mO_1 + uO_fb_u + cO_fb_u ≤ cOl + cOg)
    (hO_first_impl : 1 ≤ uO_ns_ff + eO_uu + eO_uc + uO_fb_u + uO_fb_c →
      cOl + cOg ≤ mO_1 + eO_cu)
    (hO_raw_disj :
      (bothFF + exOpp + uO_fb_u + uO_fb_c + cO_fb_c + cO_fb_u = 0) ∨
      uOg ≤ cO_1 ∨
      cOl ≤ cO_1 ∨
      cOl + cOg ≤ mO_1 + cO_1)
    : False := by
  subst hcS_rS_eq hcO_rO_eq heS_eq heO_eq hS_ff_eq
  have hS_ff_rfl : uS_ns_ff + cS_ns_ff = uS_ns_ff + cS_ns_ff := rfl
  let env := envC1 L m u1l c1l u1g c1g u2 c2 uOl cOl uOg cOg uO2 cO2 d1 d2 d2leM bothTT (uS_ns_ff +
         cS_ns_ff)
    (eS_uu + eS_uc + eS_cu + eS_cc) (eO_uu + eO_uc + eO_cu +
         eO_cc) rem1 rem2 mS_1 uS_fb_u uS_fb_c cS_1 cS_fb_c
    cS_fb_u uS_ns_ff cS_ns_ff eS_uu eS_uc eS_cu eS_cc mO_1 uO_fb_u uO_fb_c cO_1 cO_fb_c cO_fb_u uO_ns_ff cO_ns_ff
    eO_uu eO_uc eO_cu eO_cc
  have mkH := mkHenC1 L m u1l c1l u1g c1g u2 c2 uOl cOl uOg cOg uO2 cO2 d1 d2 d2leM bothTT (uS_ns_ff +
         cS_ns_ff)
    (eS_uu + eS_uc + eS_cu + eS_cc) (eO_uu + eO_uc + eO_cu +
         eO_cc) rem1 rem2 mS_1 uS_fb_u uS_fb_c cS_1 cS_fb_c
    cS_fb_u uS_ns_ff cS_ns_ff eS_uu eS_uc eS_cu eS_cc mO_1 uO_fb_u uO_fb_c cO_1 cO_fb_c cO_fb_u uO_ns_ff cO_ns_ff
    eO_uu eO_uc eO_cu eO_cc hm1 hmO hep hrc1 hrcO hb1 hbO hd1 hd2 hpS hd2leM_bd hd2leM_m hcS_d2eff hS_sk_eq
    hS_ff_rfl hO_ff_eq hu2_lb hcS_part huSfbu_1 hS_fbu_bd hS_fbc_bd hSm1 hO_sk_eq huO2_lb hcO_part huOfbu_1
    hO_fbu_bd hO_fbc_bd hOm1
  have hSf_d : (1 ≤ uS_ns_ff + eS_uu + eS_uc + uS_fb_u + uS_fb_c) ∨
      (uS_ns_ff + eS_uu + eS_uc + uS_fb_u + uS_fb_c = 0) :=
    (Nat.eq_zero_or_pos _).elim Or.inr Or.inl
  have hOf_d : (1 ≤ uO_ns_ff + eO_uu + eO_uc + uO_fb_u + uO_fb_c) ∨
      (uO_ns_ff + eO_uu + eO_uc + uO_fb_u + uO_fb_c = 0) :=
    (Nat.eq_zero_or_pos _).elim Or.inr Or.inl
  have hL_d : L = 1 ∨ (2 ≤ L ∧ L % 2 = 0) ∨ (3 ≤ L ∧ L % 2 = 1) := by
    rcases Nat.eq_or_lt_of_le hL with h1 | h2
    · exact Or.inl h1.symm
    · rcases Nat.mod_two_eq_zero_or_one L with hm0 | hm1
      · exact Or.inr (Or.inl ⟨h2, hm0⟩)
      · rcases Nat.eq_or_lt_of_le h2 with h2e | h3
        · exact Or.inr (Or.inl ⟨h2, by rw [← h2e]⟩)
        · exact Or.inr (Or.inr ⟨h3, hm1⟩)
  rcases hrem_disj with ⟨hisA, hremA1, hremA2⟩ | ⟨hisB, hremB1, hremB2⟩
  · rcases hphi_disj with ⟨_, hk_st, hphi_st⟩ | ⟨hk_ns, hphi_ns⟩
    · rcases hL_d with hL1 | ⟨hL2, hLev⟩ | ⟨hL3, hLod⟩
      · have hLod : L % 2 = 1 := by rw [hL1]
        have hps1 := hphi_st.elim
          (fun h => False.elim (by rw [hL1] at h; exact Nat.not_succ_le_self 1 h.1)) (fun h => h.2)
        rcases hSf_d with hS1 | hS0
        · rcases hOf_d with hO1 | hO0
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, true, true, true, 0⟩) (mkH
 ⟨true, 0, true, true, true, 0⟩ (fun _ => hL1) natContra natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ _ => hps1)
                  (fun _ _ h => boolContra h)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra (fun _ => hOr0) natContra natContra natContra
                  ) c1Cert_0 c1Chk_0
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, true, true, true, 1⟩) (mkH
 ⟨true, 0, true, true, true, 1⟩ (fun _ => hL1) natContra natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ _ => hps1)
                  (fun _ _ h => boolContra h)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra (fun _ => hOrA) natContra natContra
                  ) c1Cert_1 c1Chk_1
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, true, true, true, 2⟩) (mkH
 ⟨true, 0, true, true, true, 2⟩ (fun _ => hL1) natContra natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ _ => hps1)
                  (fun _ _ h => boolContra h)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra (fun _ => hOrB) natContra
                  ) c1Cert_2 c1Chk_2
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, true, true, true, 3⟩) (mkH
 ⟨true, 0, true, true, true, 3⟩ (fun _ => hL1) natContra natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ _ => hps1)
                  (fun _ _ h => boolContra h)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra natContra (fun _ => hOrC)
                  ) c1Cert_3 c1Chk_3
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, true, true, false, 0⟩) (mkH
 ⟨true, 0, true, true, false, 0⟩ (fun _ => hL1) natContra natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ _ => hps1)
                  (fun _ _ h => boolContra h)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) (fun _ => hOr0) natContra natContra natContra) c1Cert_4 c1Chk_4
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, true, true, false, 1⟩) (mkH
 ⟨true, 0, true, true, false, 1⟩ (fun _ => hL1) natContra natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ _ => hps1)
                  (fun _ _ h => boolContra h)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) natContra (fun _ => hOrA) natContra natContra) c1Cert_5 c1Chk_5
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, true, true, false, 2⟩) (mkH
 ⟨true, 0, true, true, false, 2⟩ (fun _ => hL1) natContra natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ _ => hps1)
                  (fun _ _ h => boolContra h)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) natContra natContra (fun _ => hOrB) natContra) c1Cert_6 c1Chk_6
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, true, true, false, 3⟩) (mkH
 ⟨true, 0, true, true, false, 3⟩ (fun _ => hL1) natContra natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ _ => hps1)
                  (fun _ _ h => boolContra h)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) natContra natContra natContra (fun _ => hOrC)) c1Cert_3 c1Chk_7
        · rcases hOf_d with hO1 | hO0
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, true, false, true, 0⟩) (mkH
 ⟨true, 0, true, false, true, 0⟩ (fun _ => hL1) natContra natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ _ => hps1)
                  (fun _ _ h => boolContra h)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra (fun _ => hOr0) natContra natContra natContra
                  ) c1Cert_0 c1Chk_8
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, true, false, true, 1⟩) (mkH
 ⟨true, 0, true, false, true, 1⟩ (fun _ => hL1) natContra natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ _ => hps1)
                  (fun _ _ h => boolContra h)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra (fun _ => hOrA) natContra natContra
                  ) c1Cert_1 c1Chk_9
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, true, false, true, 2⟩) (mkH
 ⟨true, 0, true, false, true, 2⟩ (fun _ => hL1) natContra natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ _ => hps1)
                  (fun _ _ h => boolContra h)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra (fun _ => hOrB) natContra
                  ) c1Cert_2 c1Chk_10
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, true, false, true, 3⟩) (mkH
 ⟨true, 0, true, false, true, 3⟩ (fun _ => hL1) natContra natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ _ => hps1)
                  (fun _ _ h => boolContra h)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra natContra (fun _ => hOrC)
                  ) c1Cert_3 c1Chk_11
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, true, false, false, 0⟩) (mkH
 ⟨true, 0, true, false, false, 0⟩ (fun _ => hL1) natContra natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ _ => hps1)
                  (fun _ _ h => boolContra h)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  (fun _ => hOr0) natContra natContra natContra) c1Cert_7 c1Chk_12
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, true, false, false, 1⟩) (mkH
 ⟨true, 0, true, false, false, 1⟩ (fun _ => hL1) natContra natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ _ => hps1)
                  (fun _ _ h => boolContra h)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  natContra (fun _ => hOrA) natContra natContra) c1Cert_8 c1Chk_13
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, true, false, false, 2⟩) (mkH
 ⟨true, 0, true, false, false, 2⟩ (fun _ => hL1) natContra natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ _ => hps1)
                  (fun _ _ h => boolContra h)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  natContra natContra (fun _ => hOrB) natContra) c1Cert_9 c1Chk_14
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, true, false, false, 3⟩) (mkH
 ⟨true, 0, true, false, false, 3⟩ (fun _ => hL1) natContra natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ _ => hps1)
                  (fun _ _ h => boolContra h)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  natContra natContra natContra (fun _ => hOrC)) c1Cert_3 c1Chk_15
      · have hps2 := hphi_st.elim (fun h => h.2)
          (fun h => False.elim (by rw [h.1] at hL2; exact Nat.not_succ_le_self 1 hL2))
        rcases hSf_d with hS1 | hS0
        · rcases hOf_d with hO1 | hO0
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, true, true, true, 0⟩) (mkH
 ⟨true, 1, true, true, true, 0⟩ natContra (fun _ => hL2) natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra (fun _ => hOr0) natContra natContra natContra
                  ) c1Cert_20 c1Chk_32
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, true, true, true, 1⟩) (mkH
 ⟨true, 1, true, true, true, 1⟩ natContra (fun _ => hL2) natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra (fun _ => hOrA) natContra natContra
                  ) c1Cert_21 c1Chk_33
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, true, true, true, 2⟩) (mkH
 ⟨true, 1, true, true, true, 2⟩ natContra (fun _ => hL2) natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra (fun _ => hOrB) natContra
                  ) c1Cert_22 c1Chk_34
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, true, true, true, 3⟩) (mkH
 ⟨true, 1, true, true, true, 3⟩ natContra (fun _ => hL2) natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra natContra (fun _ => hOrC)
                  ) c1Cert_23 c1Chk_35
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, true, true, false, 0⟩) (mkH
 ⟨true, 1, true, true, false, 0⟩ natContra (fun _ => hL2) natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) (fun _ => hOr0) natContra natContra natContra) c1Cert_24 c1Chk_36
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, true, true, false, 1⟩) (mkH
 ⟨true, 1, true, true, false, 1⟩ natContra (fun _ => hL2) natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) natContra (fun _ => hOrA) natContra natContra) c1Cert_25 c1Chk_37
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, true, true, false, 2⟩) (mkH
 ⟨true, 1, true, true, false, 2⟩ natContra (fun _ => hL2) natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) natContra natContra (fun _ => hOrB) natContra) c1Cert_26 c1Chk_38
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, true, true, false, 3⟩) (mkH
 ⟨true, 1, true, true, false, 3⟩ natContra (fun _ => hL2) natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) natContra natContra natContra (fun _ => hOrC)) c1Cert_23 c1Chk_39
        · rcases hOf_d with hO1 | hO0
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, true, false, true, 0⟩) (mkH
 ⟨true, 1, true, false, true, 0⟩ natContra (fun _ => hL2) natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra (fun _ => hOr0) natContra natContra natContra
                  ) c1Cert_20 c1Chk_40
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, true, false, true, 1⟩) (mkH
 ⟨true, 1, true, false, true, 1⟩ natContra (fun _ => hL2) natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra (fun _ => hOrA) natContra natContra
                  ) c1Cert_21 c1Chk_41
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, true, false, true, 2⟩) (mkH
 ⟨true, 1, true, false, true, 2⟩ natContra (fun _ => hL2) natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra (fun _ => hOrB) natContra
                  ) c1Cert_22 c1Chk_42
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, true, false, true, 3⟩) (mkH
 ⟨true, 1, true, false, true, 3⟩ natContra (fun _ => hL2) natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra natContra (fun _ => hOrC)
                  ) c1Cert_23 c1Chk_43
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, true, false, false, 0⟩) (mkH
 ⟨true, 1, true, false, false, 0⟩ natContra (fun _ => hL2) natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  (fun _ => hOr0) natContra natContra natContra) c1Cert_24 c1Chk_44
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, true, false, false, 1⟩) (mkH
 ⟨true, 1, true, false, false, 1⟩ natContra (fun _ => hL2) natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  natContra (fun _ => hOrA) natContra natContra) c1Cert_27 c1Chk_45
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, true, false, false, 2⟩) (mkH
 ⟨true, 1, true, false, false, 2⟩ natContra (fun _ => hL2) natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  natContra natContra (fun _ => hOrB) natContra) c1Cert_28 c1Chk_46
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, true, false, false, 3⟩) (mkH
 ⟨true, 1, true, false, false, 3⟩ natContra (fun _ => hL2) natContra (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  natContra natContra natContra (fun _ => hOrC)) c1Cert_23 c1Chk_47
      · have hps2 := hphi_st.elim (fun h => h.2)
          (fun h => False.elim (by rw [h.1] at hL3; exact Nat.not_succ_le_self 1 (Nat.le_trans (by decide) hL3)))
        rcases hSf_d with hS1 | hS0
        · rcases hOf_d with hO1 | hO0
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, true, true, true, 0⟩) (mkH
 ⟨true, 2, true, true, true, 0⟩ natContra natContra (fun _ => hL3) (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra (fun _ => hOr0) natContra natContra natContra
                  ) c1Cert_39 c1Chk_64
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, true, true, true, 1⟩) (mkH
 ⟨true, 2, true, true, true, 1⟩ natContra natContra (fun _ => hL3) (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra (fun _ => hOrA) natContra natContra
                  ) c1Cert_40 c1Chk_65
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, true, true, true, 2⟩) (mkH
 ⟨true, 2, true, true, true, 2⟩ natContra natContra (fun _ => hL3) (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra (fun _ => hOrB) natContra
                  ) c1Cert_41 c1Chk_66
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, true, true, true, 3⟩) (mkH
 ⟨true, 2, true, true, true, 3⟩ natContra natContra (fun _ => hL3) (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra natContra (fun _ => hOrC)
                  ) c1Cert_42 c1Chk_67
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, true, true, false, 0⟩) (mkH
 ⟨true, 2, true, true, false, 0⟩ natContra natContra (fun _ => hL3) (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) (fun _ => hOr0) natContra natContra natContra) c1Cert_43 c1Chk_68
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, true, true, false, 1⟩) (mkH
 ⟨true, 2, true, true, false, 1⟩ natContra natContra (fun _ => hL3) (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) natContra (fun _ => hOrA) natContra natContra) c1Cert_44 c1Chk_69
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, true, true, false, 2⟩) (mkH
 ⟨true, 2, true, true, false, 2⟩ natContra natContra (fun _ => hL3) (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) natContra natContra (fun _ => hOrB) natContra) c1Cert_45 c1Chk_70
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, true, true, false, 3⟩) (mkH
 ⟨true, 2, true, true, false, 3⟩ natContra natContra (fun _ => hL3) (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) natContra natContra natContra (fun _ => hOrC)) c1Cert_42 c1Chk_71
        · rcases hOf_d with hO1 | hO0
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, true, false, true, 0⟩) (mkH
 ⟨true, 2, true, false, true, 0⟩ natContra natContra (fun _ => hL3) (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra (fun _ => hOr0) natContra natContra natContra
                  ) c1Cert_39 c1Chk_72
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, true, false, true, 1⟩) (mkH
 ⟨true, 2, true, false, true, 1⟩ natContra natContra (fun _ => hL3) (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra (fun _ => hOrA) natContra natContra
                  ) c1Cert_40 c1Chk_73
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, true, false, true, 2⟩) (mkH
 ⟨true, 2, true, false, true, 2⟩ natContra natContra (fun _ => hL3) (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra (fun _ => hOrB) natContra
                  ) c1Cert_41 c1Chk_74
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, true, false, true, 3⟩) (mkH
 ⟨true, 2, true, false, true, 3⟩ natContra natContra (fun _ => hL3) (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra natContra (fun _ => hOrC)
                  ) c1Cert_42 c1Chk_75
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, true, false, false, 0⟩) (mkH
 ⟨true, 2, true, false, false, 0⟩ natContra natContra (fun _ => hL3) (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  (fun _ => hOr0) natContra natContra natContra) c1Cert_43 c1Chk_76
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, true, false, false, 1⟩) (mkH
 ⟨true, 2, true, false, false, 1⟩ natContra natContra (fun _ => hL3) (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  natContra (fun _ => hOrA) natContra natContra) c1Cert_46 c1Chk_77
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, true, false, false, 2⟩) (mkH
 ⟨true, 2, true, false, false, 2⟩ natContra natContra (fun _ => hL3) (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  natContra natContra (fun _ => hOrB) natContra) c1Cert_47 c1Chk_78
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, true, false, false, 3⟩) (mkH
 ⟨true, 2, true, false, false, 3⟩ natContra natContra (fun _ => hL3) (fun _ _ => hk_st)
                  (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1)) (fun _ _ h => natContra h)
                  (fun _ _ _ => hps2) (fun h => h.elim (fun h1 => boolContra h1) (fun h1 => boolContra h1))
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  natContra natContra natContra (fun _ => hOrC)) c1Cert_42 c1Chk_79
    · rcases hL_d with hL1 | ⟨hL2, hLev⟩ | ⟨hL3, hLod⟩
      · have hLod : L % 2 = 1 := by rw [hL1]
        rcases hSf_d with hS1 | hS0
        · rcases hOf_d with hO1 | hO0
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, false, true, true, 0⟩) (mkH
 ⟨true, 0, false, true, true, 0⟩ (fun _ => hL1) natContra natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra (fun _ => hOr0) natContra natContra natContra
                  ) c1Cert_10 c1Chk_16
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, false, true, true, 1⟩) (mkH
 ⟨true, 0, false, true, true, 1⟩ (fun _ => hL1) natContra natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra (fun _ => hOrA) natContra natContra
                  ) c1Cert_11 c1Chk_17
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, false, true, true, 2⟩) (mkH
 ⟨true, 0, false, true, true, 2⟩ (fun _ => hL1) natContra natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra (fun _ => hOrB) natContra
                  ) c1Cert_12 c1Chk_18
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, false, true, true, 3⟩) (mkH
 ⟨true, 0, false, true, true, 3⟩ (fun _ => hL1) natContra natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra natContra (fun _ => hOrC)
                  ) c1Cert_13 c1Chk_19
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, false, true, false, 0⟩) (mkH
 ⟨true, 0, false, true, false, 0⟩ (fun _ => hL1) natContra natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) (fun _ => hOr0) natContra natContra natContra) c1Cert_14 c1Chk_20
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, false, true, false, 1⟩) (mkH
 ⟨true, 0, false, true, false, 1⟩ (fun _ => hL1) natContra natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) natContra (fun _ => hOrA) natContra natContra) c1Cert_15 c1Chk_21
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, false, true, false, 2⟩) (mkH
 ⟨true, 0, false, true, false, 2⟩ (fun _ => hL1) natContra natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) natContra natContra (fun _ => hOrB) natContra) c1Cert_16 c1Chk_22
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, false, true, false, 3⟩) (mkH
 ⟨true, 0, false, true, false, 3⟩ (fun _ => hL1) natContra natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) natContra natContra natContra (fun _ => hOrC)) c1Cert_13 c1Chk_23
        · rcases hOf_d with hO1 | hO0
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, false, false, true, 0⟩) (mkH
 ⟨true, 0, false, false, true, 0⟩ (fun _ => hL1) natContra natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra (fun _ => hOr0) natContra natContra natContra
                  ) c1Cert_10 c1Chk_24
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, false, false, true, 1⟩) (mkH
 ⟨true, 0, false, false, true, 1⟩ (fun _ => hL1) natContra natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra (fun _ => hOrA) natContra natContra
                  ) c1Cert_17 c1Chk_25
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, false, false, true, 2⟩) (mkH
 ⟨true, 0, false, false, true, 2⟩ (fun _ => hL1) natContra natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra (fun _ => hOrB) natContra
                  ) c1Cert_12 c1Chk_26
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, false, false, true, 3⟩) (mkH
 ⟨true, 0, false, false, true, 3⟩ (fun _ => hL1) natContra natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra natContra (fun _ => hOrC)
                  ) c1Cert_13 c1Chk_27
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, false, false, false, 0⟩) (mkH
 ⟨true, 0, false, false, false, 0⟩ (fun _ => hL1) natContra natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  (fun _ => hOr0) natContra natContra natContra) c1Cert_18 c1Chk_28
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, false, false, false, 1⟩) (mkH
 ⟨true, 0, false, false, false, 1⟩ (fun _ => hL1) natContra natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  natContra (fun _ => hOrA) natContra natContra) c1Cert_15 c1Chk_29
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, false, false, false, 2⟩) (mkH
 ⟨true, 0, false, false, false, 2⟩ (fun _ => hL1) natContra natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  natContra natContra (fun _ => hOrB) natContra) c1Cert_19 c1Chk_30
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 0, false, false, false, 3⟩) (mkH
 ⟨true, 0, false, false, false, 3⟩ (fun _ => hL1) natContra natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  natContra natContra natContra (fun _ => hOrC)) c1Cert_13 c1Chk_31
      · rcases hSf_d with hS1 | hS0
        · rcases hOf_d with hO1 | hO0
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, false, true, true, 0⟩) (mkH
 ⟨true, 1, false, true, true, 0⟩ natContra (fun _ => hL2) natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra (fun _ => hOr0) natContra natContra natContra
                  ) c1Cert_29 c1Chk_48
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, false, true, true, 1⟩) (mkH
 ⟨true, 1, false, true, true, 1⟩ natContra (fun _ => hL2) natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra (fun _ => hOrA) natContra natContra
                  ) c1Cert_30 c1Chk_49
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, false, true, true, 2⟩) (mkH
 ⟨true, 1, false, true, true, 2⟩ natContra (fun _ => hL2) natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra (fun _ => hOrB) natContra
                  ) c1Cert_31 c1Chk_50
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, false, true, true, 3⟩) (mkH
 ⟨true, 1, false, true, true, 3⟩ natContra (fun _ => hL2) natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra natContra (fun _ => hOrC)
                  ) c1Cert_32 c1Chk_51
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, false, true, false, 0⟩) (mkH
 ⟨true, 1, false, true, false, 0⟩ natContra (fun _ => hL2) natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) (fun _ => hOr0) natContra natContra natContra) c1Cert_33 c1Chk_52
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, false, true, false, 1⟩) (mkH
 ⟨true, 1, false, true, false, 1⟩ natContra (fun _ => hL2) natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) natContra (fun _ => hOrA) natContra natContra) c1Cert_34 c1Chk_53
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, false, true, false, 2⟩) (mkH
 ⟨true, 1, false, true, false, 2⟩ natContra (fun _ => hL2) natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) natContra natContra (fun _ => hOrB) natContra) c1Cert_35 c1Chk_54
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, false, true, false, 3⟩) (mkH
 ⟨true, 1, false, true, false, 3⟩ natContra (fun _ => hL2) natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) natContra natContra natContra (fun _ => hOrC)) c1Cert_32 c1Chk_55
        · rcases hOf_d with hO1 | hO0
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, false, false, true, 0⟩) (mkH
 ⟨true, 1, false, false, true, 0⟩ natContra (fun _ => hL2) natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra (fun _ => hOr0) natContra natContra natContra
                  ) c1Cert_29 c1Chk_56
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, false, false, true, 1⟩) (mkH
 ⟨true, 1, false, false, true, 1⟩ natContra (fun _ => hL2) natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra (fun _ => hOrA) natContra natContra
                  ) c1Cert_36 c1Chk_57
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, false, false, true, 2⟩) (mkH
 ⟨true, 1, false, false, true, 2⟩ natContra (fun _ => hL2) natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra (fun _ => hOrB) natContra
                  ) c1Cert_31 c1Chk_58
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, false, false, true, 3⟩) (mkH
 ⟨true, 1, false, false, true, 3⟩ natContra (fun _ => hL2) natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra natContra (fun _ => hOrC)
                  ) c1Cert_32 c1Chk_59
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, false, false, false, 0⟩) (mkH
 ⟨true, 1, false, false, false, 0⟩ natContra (fun _ => hL2) natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  (fun _ => hOr0) natContra natContra natContra) c1Cert_37 c1Chk_60
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, false, false, false, 1⟩) (mkH
 ⟨true, 1, false, false, false, 1⟩ natContra (fun _ => hL2) natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  natContra (fun _ => hOrA) natContra natContra) c1Cert_34 c1Chk_61
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, false, false, false, 2⟩) (mkH
 ⟨true, 1, false, false, false, 2⟩ natContra (fun _ => hL2) natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  natContra natContra (fun _ => hOrB) natContra) c1Cert_38 c1Chk_62
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 1, false, false, false, 3⟩) (mkH
 ⟨true, 1, false, false, false, 3⟩ natContra (fun _ => hL2) natContra (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  natContra natContra natContra (fun _ => hOrC)) c1Cert_32 c1Chk_63
      · rcases hSf_d with hS1 | hS0
        · rcases hOf_d with hO1 | hO0
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, false, true, true, 0⟩) (mkH
 ⟨true, 2, false, true, true, 0⟩ natContra natContra (fun _ => hL3) (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra (fun _ => hOr0) natContra natContra natContra
                  ) c1Cert_48 c1Chk_80
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, false, true, true, 1⟩) (mkH
 ⟨true, 2, false, true, true, 1⟩ natContra natContra (fun _ => hL3) (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra (fun _ => hOrA) natContra natContra
                  ) c1Cert_49 c1Chk_81
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, false, true, true, 2⟩) (mkH
 ⟨true, 2, false, true, true, 2⟩ natContra natContra (fun _ => hL3) (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra (fun _ => hOrB) natContra
                  ) c1Cert_50 c1Chk_82
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, false, true, true, 3⟩) (mkH
 ⟨true, 2, false, true, true, 3⟩ natContra natContra (fun _ => hL3) (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra natContra (fun _ => hOrC)
                  ) c1Cert_51 c1Chk_83
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, false, true, false, 0⟩) (mkH
 ⟨true, 2, false, true, false, 0⟩ natContra natContra (fun _ => hL3) (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) (fun _ => hOr0) natContra natContra natContra) c1Cert_52 c1Chk_84
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, false, true, false, 1⟩) (mkH
 ⟨true, 2, false, true, false, 1⟩ natContra natContra (fun _ => hL3) (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) natContra (fun _ => hOrA) natContra natContra) c1Cert_53 c1Chk_85
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, false, true, false, 2⟩) (mkH
 ⟨true, 2, false, true, false, 2⟩ natContra natContra (fun _ => hL3) (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) natContra natContra (fun _ => hOrB) natContra) c1Cert_54 c1Chk_86
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, false, true, false, 3⟩) (mkH
 ⟨true, 2, false, true, false, 3⟩ natContra natContra (fun _ => hL3) (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) natContra natContra natContra (fun _ => hOrC)) c1Cert_51 c1Chk_87
        · rcases hOf_d with hO1 | hO0
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, false, false, true, 0⟩) (mkH
 ⟨true, 2, false, false, true, 0⟩ natContra natContra (fun _ => hL3) (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra (fun _ => hOr0) natContra natContra natContra
                  ) c1Cert_48 c1Chk_88
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, false, false, true, 1⟩) (mkH
 ⟨true, 2, false, false, true, 1⟩ natContra natContra (fun _ => hL3) (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra (fun _ => hOrA) natContra natContra
                  ) c1Cert_55 c1Chk_89
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, false, false, true, 2⟩) (mkH
 ⟨true, 2, false, false, true, 2⟩ natContra natContra (fun _ => hL3) (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra (fun _ => hOrB) natContra
                  ) c1Cert_50 c1Chk_90
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, false, false, true, 3⟩) (mkH
 ⟨true, 2, false, false, true, 3⟩ natContra natContra (fun _ => hL3) (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra natContra (fun _ => hOrC)
                  ) c1Cert_51 c1Chk_91
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, false, false, false, 0⟩) (mkH
 ⟨true, 2, false, false, false, 0⟩ natContra natContra (fun _ => hL3) (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  (fun _ => hOr0) natContra natContra natContra) c1Cert_56 c1Chk_92
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, false, false, false, 1⟩) (mkH
 ⟨true, 2, false, false, false, 1⟩ natContra natContra (fun _ => hL3) (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  natContra (fun _ => hOrA) natContra natContra) c1Cert_53 c1Chk_93
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, false, false, false, 2⟩) (mkH
 ⟨true, 2, false, false, false, 2⟩ natContra natContra (fun _ => hL3) (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  natContra natContra (fun _ => hOrB) natContra) c1Cert_57 c1Chk_94
            · exact checkCert_sound env tblC1
                (enC1 ⟨true, 2, false, false, false, 3⟩) (mkH
 ⟨true, 2, false, false, false, 3⟩ natContra natContra (fun _ => hL3) (fun _ h => boolContra h) (fun _ => hk_ns)
                  (fun _ h _ => boolContra h) (fun _ h _ => boolContra h) (fun _ => hphi_ns)
                  (fun _ => ⟨hremA1, hremA2⟩) boolContra boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  natContra natContra natContra (fun _ => hOrC)) c1Cert_51 c1Chk_95
  · rcases hphi_disj with ⟨hbad, _⟩ | ⟨hk_ns, hphi_ns⟩
    · rw [hisB] at hbad; cases hbad
    · rcases hL_d with hL1 | ⟨hL2, hLev⟩ | ⟨hL3, hLod⟩
      · have hLod : L % 2 = 1 := by rw [hL1]
        rcases hSf_d with hS1 | hS0
        · rcases hOf_d with hO1 | hO0
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 0, false, true, true, 0⟩) (mkH
 ⟨false, 0, false, true, true, 0⟩ (fun _ => hL1) natContra natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra (fun _ => hOr0) natContra natContra natContra
                  ) c1Cert_58 c1Chk_96
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 0, false, true, true, 1⟩) (mkH
 ⟨false, 0, false, true, true, 1⟩ (fun _ => hL1) natContra natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra (fun _ => hOrA) natContra natContra
                  ) c1Cert_59 c1Chk_97
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 0, false, true, true, 2⟩) (mkH
 ⟨false, 0, false, true, true, 2⟩ (fun _ => hL1) natContra natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra (fun _ => hOrB) natContra
                  ) c1Cert_60 c1Chk_98
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 0, false, true, true, 3⟩) (mkH
 ⟨false, 0, false, true, true, 3⟩ (fun _ => hL1) natContra natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra natContra (fun _ => hOrC)
                  ) c1Cert_61 c1Chk_99
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 0, false, true, false, 0⟩) (mkH
 ⟨false, 0, false, true, false, 0⟩ (fun _ => hL1) natContra natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) (fun _ => hOr0) natContra natContra natContra) c1Cert_62 c1Chk_100
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 0, false, true, false, 1⟩) (mkH
 ⟨false, 0, false, true, false, 1⟩ (fun _ => hL1) natContra natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) natContra (fun _ => hOrA) natContra natContra) c1Cert_63 c1Chk_101
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 0, false, true, false, 2⟩) (mkH
 ⟨false, 0, false, true, false, 2⟩ (fun _ => hL1) natContra natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) natContra natContra (fun _ => hOrB) natContra) c1Cert_64 c1Chk_102
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 0, false, true, false, 3⟩) (mkH
 ⟨false, 0, false, true, false, 3⟩ (fun _ => hL1) natContra natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) natContra natContra natContra (fun _ => hOrC)) c1Cert_65 c1Chk_103
        · rcases hOf_d with hO1 | hO0
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 0, false, false, true, 0⟩) (mkH
 ⟨false, 0, false, false, true, 0⟩ (fun _ => hL1) natContra natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra (fun _ => hOr0) natContra natContra natContra
                  ) c1Cert_66 c1Chk_104
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 0, false, false, true, 1⟩) (mkH
 ⟨false, 0, false, false, true, 1⟩ (fun _ => hL1) natContra natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra (fun _ => hOrA) natContra natContra
                  ) c1Cert_67 c1Chk_105
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 0, false, false, true, 2⟩) (mkH
 ⟨false, 0, false, false, true, 2⟩ (fun _ => hL1) natContra natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra (fun _ => hOrB) natContra
                  ) c1Cert_68 c1Chk_106
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 0, false, false, true, 3⟩) (mkH
 ⟨false, 0, false, false, true, 3⟩ (fun _ => hL1) natContra natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra natContra (fun _ => hOrC)
                  ) c1Cert_69 c1Chk_107
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 0, false, false, false, 0⟩) (mkH
 ⟨false, 0, false, false, false, 0⟩ (fun _ => hL1) natContra natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  (fun _ => hOr0) natContra natContra natContra) c1Cert_70 c1Chk_108
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 0, false, false, false, 1⟩) (mkH
 ⟨false, 0, false, false, false, 1⟩ (fun _ => hL1) natContra natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  natContra (fun _ => hOrA) natContra natContra) c1Cert_71 c1Chk_109
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 0, false, false, false, 2⟩) (mkH
 ⟨false, 0, false, false, false, 2⟩ (fun _ => hL1) natContra natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  natContra natContra (fun _ => hOrB) natContra) c1Cert_72 c1Chk_110
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 0, false, false, false, 3⟩) (mkH
 ⟨false, 0, false, false, false, 3⟩ (fun _ => hL1) natContra natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  natContra natContra natContra (fun _ => hOrC)) c1Cert_69 c1Chk_111
      · rcases hSf_d with hS1 | hS0
        · rcases hOf_d with hO1 | hO0
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 1, false, true, true, 0⟩) (mkH
 ⟨false, 1, false, true, true, 0⟩ natContra (fun _ => hL2) natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra (fun _ => hOr0) natContra natContra natContra
                  ) c1Cert_73 c1Chk_112
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 1, false, true, true, 1⟩) (mkH
 ⟨false, 1, false, true, true, 1⟩ natContra (fun _ => hL2) natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra (fun _ => hOrA) natContra natContra
                  ) c1Cert_74 c1Chk_113
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 1, false, true, true, 2⟩) (mkH
 ⟨false, 1, false, true, true, 2⟩ natContra (fun _ => hL2) natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra (fun _ => hOrB) natContra
                  ) c1Cert_75 c1Chk_114
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 1, false, true, true, 3⟩) (mkH
 ⟨false, 1, false, true, true, 3⟩ natContra (fun _ => hL2) natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra natContra (fun _ => hOrC)
                  ) c1Cert_76 c1Chk_115
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 1, false, true, false, 0⟩) (mkH
 ⟨false, 1, false, true, false, 0⟩ natContra (fun _ => hL2) natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) (fun _ => hOr0) natContra natContra natContra) c1Cert_77 c1Chk_116
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 1, false, true, false, 1⟩) (mkH
 ⟨false, 1, false, true, false, 1⟩ natContra (fun _ => hL2) natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) natContra (fun _ => hOrA) natContra natContra) c1Cert_78 c1Chk_117
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 1, false, true, false, 2⟩) (mkH
 ⟨false, 1, false, true, false, 2⟩ natContra (fun _ => hL2) natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) natContra natContra (fun _ => hOrB) natContra) c1Cert_79 c1Chk_118
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 1, false, true, false, 3⟩) (mkH
 ⟨false, 1, false, true, false, 3⟩ natContra (fun _ => hL2) natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) natContra natContra natContra (fun _ => hOrC)) c1Cert_80 c1Chk_119
        · rcases hOf_d with hO1 | hO0
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 1, false, false, true, 0⟩) (mkH
 ⟨false, 1, false, false, true, 0⟩ natContra (fun _ => hL2) natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra (fun _ => hOr0) natContra natContra natContra
                  ) c1Cert_81 c1Chk_120
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 1, false, false, true, 1⟩) (mkH
 ⟨false, 1, false, false, true, 1⟩ natContra (fun _ => hL2) natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra (fun _ => hOrA) natContra natContra
                  ) c1Cert_82 c1Chk_121
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 1, false, false, true, 2⟩) (mkH
 ⟨false, 1, false, false, true, 2⟩ natContra (fun _ => hL2) natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra (fun _ => hOrB) natContra
                  ) c1Cert_83 c1Chk_122
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 1, false, false, true, 3⟩) (mkH
 ⟨false, 1, false, false, true, 3⟩ natContra (fun _ => hL2) natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra natContra (fun _ => hOrC)
                  ) c1Cert_84 c1Chk_123
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 1, false, false, false, 0⟩) (mkH
 ⟨false, 1, false, false, false, 0⟩ natContra (fun _ => hL2) natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  (fun _ => hOr0) natContra natContra natContra) c1Cert_85 c1Chk_124
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 1, false, false, false, 1⟩) (mkH
 ⟨false, 1, false, false, false, 1⟩ natContra (fun _ => hL2) natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  natContra (fun _ => hOrA) natContra natContra) c1Cert_86 c1Chk_125
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 1, false, false, false, 2⟩) (mkH
 ⟨false, 1, false, false, false, 2⟩ natContra (fun _ => hL2) natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  natContra natContra (fun _ => hOrB) natContra) c1Cert_87 c1Chk_126
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 1, false, false, false, 3⟩) (mkH
 ⟨false, 1, false, false, false, 3⟩ natContra (fun _ => hL2) natContra (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  natContra natContra natContra (fun _ => hOrC)) c1Cert_84 c1Chk_127
      · rcases hSf_d with hS1 | hS0
        · rcases hOf_d with hO1 | hO0
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 2, false, true, true, 0⟩) (mkH
 ⟨false, 2, false, true, true, 0⟩ natContra natContra (fun _ => hL3) (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra (fun _ => hOr0) natContra natContra natContra
                  ) c1Cert_88 c1Chk_128
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 2, false, true, true, 1⟩) (mkH
 ⟨false, 2, false, true, true, 1⟩ natContra natContra (fun _ => hL3) (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra (fun _ => hOrA) natContra natContra
                  ) c1Cert_89 c1Chk_129
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 2, false, true, true, 2⟩) (mkH
 ⟨false, 2, false, true, true, 2⟩ natContra natContra (fun _ => hL3) (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra (fun _ => hOrB) natContra
                  ) c1Cert_90 c1Chk_130
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 2, false, true, true, 3⟩) (mkH
 ⟨false, 2, false, true, true, 3⟩ natContra natContra (fun _ => hL3) (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra natContra (fun _ => hOrC)
                  ) c1Cert_91 c1Chk_131
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 2, false, true, false, 0⟩) (mkH
 ⟨false, 2, false, true, false, 0⟩ natContra natContra (fun _ => hL3) (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) (fun _ => hOr0) natContra natContra natContra) c1Cert_92 c1Chk_132
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 2, false, true, false, 1⟩) (mkH
 ⟨false, 2, false, true, false, 1⟩ natContra natContra (fun _ => hL3) (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) natContra (fun _ => hOrA) natContra natContra) c1Cert_93 c1Chk_133
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 2, false, true, false, 2⟩) (mkH
 ⟨false, 2, false, true, false, 2⟩ natContra natContra (fun _ => hL3) (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) natContra natContra (fun _ => hOrB) natContra) c1Cert_94 c1Chk_134
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 2, false, true, false, 3⟩) (mkH
 ⟨false, 2, false, true, false, 3⟩ natContra natContra (fun _ => hL3) (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) (fun _ => ⟨hS1, hS_first_impl hS1⟩) boolContra
                  boolContra (fun _ => hO0) natContra natContra natContra (fun _ => hOrC)) c1Cert_95 c1Chk_135
        · rcases hOf_d with hO1 | hO0
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 2, false, false, true, 0⟩) (mkH
 ⟨false, 2, false, false, true, 0⟩ natContra natContra (fun _ => hL3) (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra (fun _ => hOr0) natContra natContra natContra
                  ) c1Cert_96 c1Chk_136
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 2, false, false, true, 1⟩) (mkH
 ⟨false, 2, false, false, true, 1⟩ natContra natContra (fun _ => hL3) (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra (fun _ => hOrA) natContra natContra
                  ) c1Cert_97 c1Chk_137
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 2, false, false, true, 2⟩) (mkH
 ⟨false, 2, false, false, true, 2⟩ natContra natContra (fun _ => hL3) (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra (fun _ => hOrB) natContra
                  ) c1Cert_98 c1Chk_138
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 2, false, false, true, 3⟩) (mkH
 ⟨false, 2, false, false, true, 3⟩ natContra natContra (fun _ => hL3) (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) boolContra (fun _ => hS0)
                  (fun _ => ⟨hO1, hO_first_impl hO1⟩) boolContra natContra natContra natContra (fun _ => hOrC)
                  ) c1Cert_99 c1Chk_139
          · rcases hO_raw_disj with hOr0 | hOrA | hOrB | hOrC
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 2, false, false, false, 0⟩) (mkH
 ⟨false, 2, false, false, false, 0⟩ natContra natContra (fun _ => hL3) (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  (fun _ => hOr0) natContra natContra natContra) c1Cert_100 c1Chk_140
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 2, false, false, false, 1⟩) (mkH
 ⟨false, 2, false, false, false, 1⟩ natContra natContra (fun _ => hL3) (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  natContra (fun _ => hOrA) natContra natContra) c1Cert_101 c1Chk_141
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 2, false, false, false, 2⟩) (mkH
 ⟨false, 2, false, false, false, 2⟩ natContra natContra (fun _ => hL3) (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  natContra natContra (fun _ => hOrB) natContra) c1Cert_102 c1Chk_142
            · exact checkCert_sound env tblC1
                (enC1 ⟨false, 2, false, false, false, 3⟩) (mkH
 ⟨false, 2, false, false, false, 3⟩ natContra natContra (fun _ => hL3) (fun h _ => boolContra h) (fun _ => hk_ns)
                  (fun h _ _ => boolContra h) (fun h _ _ => boolContra h) (fun _ => hphi_ns)
                  boolContra (fun _ => ⟨hremB1, hremB2⟩) boolContra (fun _ => hS0) boolContra (fun _ => hO0)
                  natContra natContra natContra (fun _ => hOrC)) c1Cert_99 c1Chk_143

end PNP.BEGY19RepairedNextFarkas
