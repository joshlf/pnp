/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BEGY19RepairedNextFarkasCase2Defs

/-!
# Case-2b (`w* > 2m`) Precomputed Farkas Certificates (Part 1) (BEGY '19 §4)

Slice (`0..211`) of `636` precomputed Case-2b Farkas certificates.

Reference: Mark Braverman, Klim Efremenko, Ran Gelles, and Michael A. Yitayew, *Optimal Short-Circuit
Resilient Formulas* (*CCC 2019*, LIPIcs Vol. 137, pp. 10:1–10:22,
`https://doi.org/10.4230/LIPIcs.CCC.2019.10`; full version `arXiv:1807.05014v2`,
`https://doi.org/10.48550/arXiv.1807.05014`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BEGY19RepairedNextFarkasCase2CertsA

/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_0 : List (List (Nat × Bool × Nat)) := [
  [(18, false, 5), (12, false, 6), (2, false, 12), (2, false, 21), (6, false, 25), (12, false, 39), (6, false,
   40), (6, false, 43), (6, false, 45), (12, false, 64), (5, false, 67), (6, false, 110), (6, false, 123), (6,
   false, 128), (6, false, 140)],
  [(6, false, 141), (6, false, 142), (6, false, 143), (12, true, 0), (6, true, 3), (12, true, 4), (18, false,
   18), (10, true, 19), (6, true, 22), (12, true, 23), (20, false, 31), (8, true, 32), (12, true, 47), (12,
   false, 52), (12, true, 55)],
  [(6, false, 76), (6, false, 79), (6, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_1 : List (List (Nat × Bool × Nat)) := [
  [(18, false, 5), (12, false, 6), (3, false, 11), (1, false, 12), (1, false, 21), (6, false, 25), (3, false,
   26), (6, false, 30), (9, false, 39), (6, false, 40), (12, false, 45), (3, false, 50), (6, false, 64), (4,
   false, 67), (12, false, 110)],
  [(3, false, 113), (12, false, 126), (12, false, 128), (6, false, 135), (12, false, 138), (9, false, 139), (12,
   false, 140), (12, false, 141), (12, false, 142), (3, false, 143), (9, true, 0), (6, true, 3), (9, true, 4),
   (12, false, 18), (8, true, 19)],
  [(6, true, 22), (9, true, 23), (13, false, 31), (7, true, 32), (3, false, 35), (9, true, 48), (6, false, 52),
   (9, true, 54), (9, true, 55), (9, false, 76), (9, true, 79), (3, false, 100), (9, false, 102), (12, false,
   120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_2 : List (List (Nat × Bool × Nat)) := [
  [(18, false, 5), (12, false, 6), (4, false, 11), (4, false, 25), (2, false, 26), (4, false, 27), (12, false,
   39), (12, false, 40), (6, false, 43), (6, false, 67), (1, false, 69), (6, false, 92), (3, false, 107), (9,
   false, 110), (6, false, 111)],
  [(6, false, 122), (12, false, 123), (12, false, 128), (6, false, 129), (3, false, 140), (3, false, 141), (7,
   false, 143), (6, true, 0), (6, true, 3), (6, true, 4), (10, false, 18), (6, true, 19), (4, true, 22), (6,
   true, 23), (10, false, 31)],
  [(6, true, 32), (6, true, 47), (6, false, 52), (6, true, 53), (2, true, 54), (6, true, 55), (18, false, 76),
   (9, false, 79), (6, false, 96), (6, true, 97), (6, true, 98), (6, false, 101), (2, false, 102), (6, true,
   117), (9, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_3 : List (List (Nat × Bool × Nat)) := [
  [(18, false, 5), (16, false, 6), (2, false, 10), (4, false, 13), (1, false, 15), (4, false, 25), (2, false,
   26), (8, false, 39), (12, false, 40), (4, false, 43), (2, false, 45), (6, false, 67), (2, false, 69), (6,
   false, 92), (1, false, 107)],
  [(11, false, 110), (2, false, 122), (6, false, 123), (12, false, 128), (4, false, 129), (5, false, 140), (5,
   false, 141), (5, false, 143), (6, true, 0), (6, true, 3), (6, true, 4), (6, false, 18), (6, true, 19), (4,
   true, 22), (6, true, 23)],
  [(6, false, 31), (6, true, 32), (6, true, 48), (6, false, 52), (6, true, 53), (6, true, 54), (6, true, 55),
   (10, false, 76), (11, false, 79), (6, false, 96), (6, true, 97), (6, true, 98), (4, true, 100), (6, false,
   101), (6, false, 102)],
  [(4, true, 117), (11, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_4 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 5), (16, false, 6), (2, false, 10), (4, false, 13), (4, false, 25), (2, false, 26), (4, false,
   27), (6, false, 39), (6, false, 50), (2, false, 64), (3, false, 67), (3, false, 69), (4, false, 84), (2,
   false, 110), (12, false, 121)],
  [(12, false, 122), (4, false, 126), (4, false, 128), (6, false, 131), (12, false, 136), (2, false, 140), (2,
   false, 141), (2, false, 142), (6, true, 0), (6, true, 3), (6, true, 4), (6, false, 18), (6, true, 19), (4,
   true, 22), (6, true, 23)],
  [(6, false, 31), (6, true, 32), (6, false, 35), (6, false, 44), (4, true, 52), (2, true, 54), (6, true, 55),
   (6, true, 76), (4, false, 79), (6, false, 88), (6, false, 89), (6, true, 90), (6, false, 100), (2, false,
   102), (12, false, 117)],
  [(2, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_5 : List (List (Nat × Bool × Nat)) := [
  [(18, false, 5), (16, false, 6), (2, false, 10), (4, false, 13), (4, false, 25), (2, false, 26), (6, false,
   27), (4, false, 30), (8, false, 39), (8, false, 50), (2, false, 61), (6, false, 64), (6, false, 67), (3,
   false, 69), (4, false, 84)],
  [(6, false, 92), (2, false, 107), (4, false, 109), (6, false, 121), (18, false, 122), (2, false, 128), (2,
   false, 136), (4, false, 140), (4, false, 141), (2, false, 143), (6, true, 0), (6, true, 3), (6, true, 4), (10,
   false, 18), (6, true, 19)],
  [(4, true, 22), (6, true, 23), (10, false, 31), (6, true, 32), (8, false, 35), (8, false, 44), (6, true, 52),
   (4, false, 53), (2, false, 54), (6, true, 55), (6, true, 76), (12, false, 79), (12, false, 88), (8, false,
   89), (6, true, 90)],
  [(4, true, 96), (6, true, 97), (4, true, 98), (12, false, 100), (4, true, 101), (2, true, 102), (18, false,
   117), (2, true, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_6 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 5), (3, false, 6), (1, false, 21), (3, false, 25), (9, false, 39), (3, false, 40), (6, false, 45),
   (6, false, 64), (3, false, 67), (3, false, 109), (3, false, 110), (3, false, 111), (3, false, 119), (6, false,
   123), (3, false, 126)],
  [(6, false, 128), (6, false, 140), (6, false, 141), (6, false, 142), (6, false, 143), (6, true, 0), (6, true,
   3), (6, true, 4), (9, false, 18), (6, true, 19), (3, true, 22), (6, true, 23), (10, false, 31), (5, true, 32),
   (6, true, 47)],
  [(6, false, 52), (6, true, 55), (3, false, 76), (3, false, 79), (3, false, 100), (3, true, 101), (3, true,
   102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_7 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 5), (3, false, 6), (1, false, 21), (3, false, 25), (6, false, 39), (3, false, 40), (9, false, 45),
   (3, false, 50), (3, false, 64), (3, false, 67), (3, false, 110), (3, false, 113), (3, false, 119), (6, false,
   128), (6, false, 140)],
  [(6, false, 141), (6, false, 142), (3, false, 143), (6, true, 0), (3, true, 3), (6, true, 4), (6, false, 18),
   (6, true, 19), (3, true, 22), (6, true, 23), (7, false, 31), (5, true, 32), (3, false, 35), (6, true, 48), (3,
   false, 52)],
  [(3, true, 54), (6, true, 55), (3, false, 76), (6, false, 79), (3, false, 100), (3, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_8 : List (List (Nat × Bool × Nat)) := [
  [(28, false, 5), (4, false, 6), (1, false, 10), (2, false, 11), (4, false, 25), (2, false, 27), (2, false, 28),
   (12, false, 29), (14, false, 39), (10, false, 40), (4, false, 43), (4, false, 45), (8, false, 64), (8, false,
   67), (8, false, 92)],
  [(10, false, 109), (2, false, 110), (6, false, 111), (4, false, 113), (6, false, 118), (8, false, 119), (4,
   false, 122), (2, false, 126), (10, false, 128), (10, false, 140), (8, false, 141), (10, false, 143), (2,
   false, 144), (8, true, 0), (8, true, 3)],
  [(8, true, 4), (18, false, 18), (8, true, 19), (4, true, 22), (8, true, 23), (18, false, 31), (8, true, 32),
   (8, true, 47), (8, false, 52), (2, false, 54), (8, true, 55), (14, false, 79), (8, true, 97), (2, true, 98),
   (10, false, 100)],
  [(8, true, 101), (8, true, 102), (4, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_9 : List (List (Nat × Bool × Nat)) := [
  [(28, false, 5), (8, false, 6), (1, false, 10), (2, false, 11), (4, false, 25), (8, false, 29), (12, false,
   39), (12, false, 40), (8, false, 45), (6, false, 64), (8, false, 67), (2, false, 69), (8, false, 92), (8,
   false, 109), (4, false, 110)],
  [(4, false, 111), (4, false, 113), (4, false, 118), (8, false, 119), (4, false, 122), (4, false, 124), (4,
   false, 126), (12, false, 128), (4, false, 134), (12, false, 140), (10, false, 141), (2, false, 142), (12,
   false, 143), (8, true, 0), (8, true, 3)],
  [(8, true, 4), (14, false, 18), (8, true, 19), (4, true, 22), (8, true, 23), (14, false, 31), (8, true, 32),
   (8, true, 48), (6, false, 52), (2, false, 54), (8, true, 55), (2, false, 76), (12, false, 79), (8, true, 97),
   (4, true, 98)],
  [(8, false, 100), (8, true, 101), (8, true, 102), (4, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_10 : List (List (Nat × Bool × Nat)) := [
  [(10, false, 5), (4, false, 6), (1, false, 10), (2, false, 25), (2, false, 27), (4, false, 39), (4, false, 50),
   (4, false, 64), (2, false, 65), (3, false, 67), (1, false, 69), (2, false, 106), (2, false, 109), (2, false,
   118), (4, false, 119)],
  [(4, false, 121), (4, false, 128), (6, false, 131), (4, false, 136), (2, false, 139), (4, false, 140), (4,
   false, 141), (4, false, 142), (2, false, 143), (4, true, 0), (4, true, 3), (4, true, 4), (6, false, 18), (4,
   true, 19), (2, true, 22)],
  [(4, true, 23), (6, false, 31), (4, true, 32), (4, false, 35), (4, false, 44), (2, true, 52), (2, false, 53),
   (2, true, 54), (4, true, 55), (4, true, 76), (6, false, 79), (6, false, 88), (4, false, 89), (6, false, 100),
   (4, true, 101)],
  [(2, true, 102), (6, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_11 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 25), (4, false, 27), (2, false, 29),
   (4, false, 39), (4, false, 50), (6, false, 64), (4, false, 67), (2, false, 69), (2, false, 84), (4, false,
   92), (4, false, 109)],
  [(4, false, 118), (2, false, 119), (2, false, 121), (6, false, 122), (4, false, 124), (2, false, 126), (4,
   false, 127), (6, false, 128), (4, false, 140), (4, false, 141), (4, false, 143), (4, true, 0), (4, true, 3),
   (4, true, 4), (8, false, 18)],
  [(4, true, 19), (2, true, 22), (4, true, 23), (8, false, 31), (4, true, 32), (4, false, 35), (4, false, 44),
   (2, true, 52), (2, false, 53), (2, false, 54), (4, true, 55), (4, true, 76), (10, false, 79), (8, false, 88),
   (4, false, 89)],
  [(2, false, 90), (2, true, 96), (4, true, 97), (8, false, 100), (4, true, 101), (4, true, 102), (6, false,
   117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_12 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (4, false, 6), (2, false, 12), (2, false, 25), (2, false, 30), (6, false, 39), (2, false, 40),
   (4, false, 45), (4, false, 64), (1, false, 67), (1, false, 105), (1, false, 106), (4, false, 110), (2, false,
   111), (3, false, 115)],
  [(2, false, 116), (1, false, 124), (4, false, 128), (1, false, 133), (1, false, 134), (4, false, 135), (4,
   false, 140), (4, false, 141), (4, false, 142), (4, true, 0), (4, true, 3), (4, true, 4), (6, false, 18), (2,
   true, 19), (2, true, 22)],
  [(4, true, 23), (6, false, 31), (2, true, 32), (4, true, 47), (4, false, 52), (4, true, 54), (4, true, 55), (4,
   false, 76), (4, false, 102), (4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_13 : List (List (Nat × Bool × Nat)) := [
  [(18, false, 5), (12, false, 6), (3, false, 11), (1, false, 12), (1, false, 21), (6, false, 25), (3, false,
   26), (9, false, 39), (6, false, 40), (12, false, 45), (3, false, 50), (6, false, 64), (4, false, 67), (6,
   false, 110), (3, false, 113)],
  [(6, false, 128), (6, false, 140), (6, false, 141), (6, false, 142), (3, false, 143), (9, true, 0), (6, true,
   3), (9, true, 4), (12, false, 18), (8, true, 19), (6, true, 22), (9, true, 23), (13, false, 31), (7, true,
   32), (3, false, 35)],
  [(9, true, 48), (6, false, 52), (3, true, 54), (9, true, 55), (3, false, 76), (3, false, 79), (3, false, 100),
   (3, false, 102), (6, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_14 : List (List (Nat × Bool × Nat)) := [
  [(10, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (1, false, 15), (2, false, 25), (2, false, 27),
   (6, false, 39), (6, false, 40), (4, false, 43), (2, false, 61), (2, false, 65), (4, false, 67), (4, false,
   92), (6, false, 110)],
  [(2, false, 111), (4, false, 115), (2, false, 116), (6, false, 122), (8, false, 123), (8, false, 124), (6,
   false, 128), (4, false, 129), (2, false, 131), (2, false, 132), (4, false, 134), (6, false, 135), (4, true,
   0), (4, true, 3), (4, true, 4)],
  [(6, false, 18), (2, true, 19), (2, true, 22), (4, true, 23), (6, false, 31), (2, true, 32), (4, true, 47), (6,
   false, 52), (4, true, 53), (4, true, 54), (4, true, 55), (10, false, 76), (6, false, 79), (6, false, 96), (4,
   true, 98)],
  [(4, true, 100), (6, false, 101), (6, false, 102), (10, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_15 : List (List (Nat × Bool × Nat)) := [
  [(18, false, 5), (16, false, 6), (2, false, 10), (4, false, 13), (4, false, 25), (2, false, 26), (4, false,
   27), (8, false, 39), (12, false, 40), (4, false, 43), (2, false, 45), (4, false, 65), (6, false, 67), (3,
   false, 69), (6, false, 92)],
  [(10, false, 110), (2, false, 111), (6, false, 115), (6, false, 122), (12, false, 123), (10, false, 128), (6,
   false, 129), (4, false, 135), (4, false, 143), (6, true, 0), (6, true, 3), (6, true, 4), (6, false, 18), (2,
   true, 19), (4, true, 22)],
  [(6, true, 23), (6, false, 31), (2, true, 32), (6, true, 48), (6, false, 52), (6, true, 53), (2, true, 54), (6,
   true, 55), (18, false, 76), (10, false, 79), (10, false, 96), (4, true, 100), (10, false, 101), (6, false,
   102), (10, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_16 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 5), (16, false, 6), (2, false, 10), (4, false, 13), (1, false, 15), (4, false, 25), (2, false,
   26), (6, false, 30), (6, false, 39), (4, false, 40), (2, false, 50), (3, false, 67), (2, false, 69), (4,
   false, 84), (10, false, 110)],
  [(10, false, 126), (10, false, 128), (10, false, 138), (6, false, 139), (10, false, 140), (10, false, 141),
   (10, false, 142), (8, false, 143), (6, true, 0), (6, true, 3), (6, true, 4), (6, false, 18), (6, true, 19),
   (4, true, 22), (6, true, 23)],
  [(6, false, 31), (6, true, 32), (2, false, 35), (2, false, 44), (6, true, 54), (6, true, 55), (6, false, 76),
   (6, true, 79), (2, false, 88), (2, false, 89), (2, false, 90), (2, false, 100), (2, false, 102), (10, false,
   120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_17 : List (List (Nat × Bool × Nat)) := [
  [(18, false, 5), (16, false, 6), (2, false, 10), (4, false, 13), (4, false, 25), (2, false, 26), (4, false,
   27), (8, false, 29), (12, false, 39), (12, false, 40), (6, false, 65), (6, false, 67), (3, false, 69), (4,
   false, 84), (6, false, 92)],
  [(12, false, 110), (2, false, 111), (6, false, 115), (6, false, 123), (6, false, 125), (16, false, 126), (12,
   false, 128), (2, false, 129), (6, false, 132), (6, false, 133), (6, false, 135), (6, true, 0), (6, true, 3),
   (6, true, 4), (6, false, 18)],
  [(4, true, 22), (6, true, 23), (6, false, 31), (8, false, 52), (6, true, 53), (6, true, 54), (6, true, 55),
   (12, false, 76), (6, true, 79), (6, true, 88), (6, true, 89), (2, true, 90), (12, false, 96), (6, true, 98),
   (6, true, 100)],
  [(12, false, 101), (8, false, 102), (18, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_18 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 5), (3, false, 6), (1, false, 21), (3, false, 25), (9, false, 39), (3, false, 40), (3, false, 43),
   (6, false, 45), (3, false, 50), (3, false, 64), (3, false, 67), (3, false, 105), (3, false, 110), (3, false,
   111), (3, false, 115)],
  [(3, false, 119), (3, false, 126), (6, false, 128), (6, false, 140), (6, false, 141), (6, false, 142), (3,
   false, 143), (6, true, 0), (6, true, 3), (6, true, 4), (6, false, 18), (6, true, 19), (3, true, 22), (6, true,
   23), (7, false, 31)],
  [(5, true, 32), (3, false, 35), (6, true, 47), (3, false, 52), (3, true, 54), (6, true, 55), (3, false, 76),
   (3, false, 79), (3, false, 100), (3, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_19 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 5), (3, false, 6), (1, false, 21), (3, false, 25), (6, false, 39), (3, false, 40), (9, false, 45),
   (3, false, 50), (3, false, 64), (3, false, 67), (3, false, 110), (3, false, 113), (3, false, 119), (3, false,
   126), (6, false, 128)],
  [(6, false, 140), (6, false, 141), (6, false, 142), (3, false, 143), (6, true, 0), (3, true, 3), (6, true, 4),
   (6, false, 18), (6, true, 19), (3, true, 22), (6, true, 23), (7, false, 31), (5, true, 32), (3, false, 35),
   (6, true, 48)],
  [(3, false, 52), (3, true, 54), (6, true, 55), (3, false, 76), (3, false, 79), (3, false, 100), (3, true,
   101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_20 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (2, false, 39), (1, false, 40), (1, false, 45), (1, false, 64), (1, false, 67), (1, false, 92),
   (1, false, 111), (1, false, 115), (1, false, 116), (1, false, 118), (1, false, 119), (2, false, 121), (1,
   false, 123), (1, false, 128)],
  [(1, false, 140), (1, false, 141), (1, false, 143), (1, true, 0), (1, true, 3), (1, true, 4), (2, false, 18),
   (1, true, 19), (1, true, 23), (2, false, 31), (1, true, 32), (1, true, 47), (1, false, 52), (1, true, 55), (2,
   false, 79)],
  [(1, true, 97), (1, true, 101), (1, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_21 : List (List (Nat × Bool × Nat)) := [
  [(38, false, 5), (8, false, 6), (1, false, 10), (2, false, 11), (4, false, 25), (25, false, 39), (21, false,
   40), (18, false, 45), (4, false, 50), (13, false, 67), (2, false, 69), (13, false, 92), (4, false, 105), (8,
   false, 110), (12, false, 111)],
  [(12, false, 115), (1, false, 116), (5, false, 118), (13, false, 119), (5, false, 122), (12, false, 123), (21,
   false, 128), (7, false, 129), (17, false, 140), (17, false, 141), (4, false, 142), (13, false, 143), (13,
   true, 0), (13, true, 3), (13, true, 4)],
  [(16, false, 18), (13, true, 19), (4, true, 22), (13, true, 23), (16, false, 31), (13, true, 32), (4, false,
   35), (13, true, 48), (7, false, 52), (4, true, 53), (6, true, 54), (13, true, 55), (25, false, 76), (26,
   false, 79), (4, false, 96)],
  [(13, true, 97), (4, true, 98), (4, false, 100), (9, true, 101), (5, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_22 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (1, false, 15), (2, false, 25), (2, false, 27),
   (4, false, 39), (4, false, 50), (2, false, 67), (1, false, 69), (2, false, 84), (2, false, 119), (2, false,
   126), (2, false, 128)],
  [(2, false, 140), (2, false, 141), (2, false, 142), (4, true, 0), (4, true, 3), (4, true, 4), (4, false, 18),
   (4, true, 19), (2, true, 22), (4, true, 23), (4, false, 31), (4, true, 32), (4, false, 35), (4, false, 44),
   (2, true, 52)],
  [(2, true, 54), (4, true, 55), (2, false, 76), (2, false, 79), (4, false, 88), (4, false, 89), (4, false, 90),
   (4, false, 100), (2, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_23 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 25), (3, false, 27), (3, false, 30),
   (7, false, 39), (1, false, 40), (6, false, 50), (4, false, 67), (2, false, 69), (2, false, 84), (4, false,
   92), (1, false, 109)],
  [(3, false, 111), (2, false, 115), (1, false, 118), (2, false, 119), (2, false, 123), (2, false, 128), (4,
   false, 140), (4, false, 141), (1, false, 143), (4, true, 0), (4, true, 3), (4, true, 4), (5, false, 18), (4,
   true, 19), (2, true, 22)],
  [(4, true, 23), (5, false, 31), (4, true, 32), (6, false, 35), (6, false, 44), (4, true, 52), (2, false, 53),
   (1, true, 54), (4, true, 55), (6, false, 76), (8, false, 79), (4, false, 88), (6, false, 89), (6, false, 90),
   (2, true, 96)],
  [(4, true, 97), (3, true, 98), (7, false, 100), (4, true, 101), (1, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_24 : List (List (Nat × Bool × Nat)) := [
  [(16, false, 5), (4, false, 6), (1, false, 10), (2, false, 11), (4, false, 25), (8, false, 39), (4, false, 40),
   (8, false, 43), (4, false, 45), (4, false, 50), (2, false, 64), (2, false, 67), (4, false, 77), (8, false,
   78), (4, false, 93)],
  [(4, false, 113), (4, false, 137), (4, false, 140), (2, false, 141), (4, false, 142), (8, true, 0), (8, true,
   3), (8, true, 4), (6, false, 18), (8, true, 19), (4, true, 22), (8, true, 23), (6, false, 31), (8, true, 32),
   (4, false, 35)],
  [(8, true, 47), (2, false, 52), (4, true, 53), (8, true, 54), (8, true, 55), (4, false, 76), (4, false, 100),
   (4, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_25 : List (List (Nat × Bool × Nat)) := [
  [(16, false, 5), (4, false, 6), (1, false, 10), (2, false, 11), (4, false, 25), (4, false, 27), (4, false, 29),
   (8, false, 39), (4, false, 40), (12, false, 45), (4, false, 50), (2, false, 64), (2, false, 67), (4, false,
   77), (8, false, 78)],
  [(4, false, 93), (4, false, 113), (8, true, 0), (8, true, 3), (8, true, 4), (6, false, 18), (8, true, 19), (4,
   true, 22), (8, true, 23), (6, false, 31), (8, true, 32), (4, false, 35), (8, true, 48), (2, false, 52), (8,
   true, 53)],
  [(8, true, 54), (8, true, 55), (4, false, 76), (4, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_26 : List (List (Nat × Bool × Nat)) := [
  [(20, false, 5), (8, false, 6), (1, false, 10), (2, false, 11), (4, false, 25), (4, false, 29), (8, false, 39),
   (8, false, 40), (8, false, 43), (6, false, 64), (4, false, 67), (2, false, 69), (8, false, 78), (4, false,
   109), (4, false, 110)],
  [(4, false, 113), (4, false, 126), (4, false, 127), (8, false, 128), (4, false, 134), (8, false, 140), (8,
   false, 141), (8, false, 143), (4, false, 144), (8, true, 0), (8, true, 3), (8, true, 4), (10, false, 18), (8,
   true, 19), (4, true, 22)],
  [(8, true, 23), (10, false, 31), (8, true, 32), (8, true, 47), (6, false, 52), (4, true, 53), (2, true, 54),
   (8, true, 55), (2, false, 76), (4, true, 96), (8, true, 97), (4, true, 98), (4, false, 100), (4, true, 101),
   (4, true, 102)],
  [(4, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_27 : List (List (Nat × Bool × Nat)) := [
  [(20, false, 5), (8, false, 6), (1, false, 10), (2, false, 11), (4, false, 25), (8, false, 39), (8, false, 40),
   (4, false, 43), (8, false, 45), (4, false, 50), (2, false, 64), (4, false, 67), (2, false, 69), (8, false,
   78), (4, false, 113)],
  [(4, false, 140), (4, false, 141), (8, true, 0), (8, true, 3), (8, true, 4), (6, false, 18), (8, true, 19), (4,
   true, 22), (8, true, 23), (6, false, 31), (8, true, 32), (4, false, 35), (8, true, 48), (2, false, 52), (4,
   true, 53)],
  [(6, true, 54), (8, true, 55), (6, false, 76), (4, true, 96), (4, true, 97), (4, true, 98), (4, false, 100),
   (4, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_28 : List (List (Nat × Bool × Nat)) := [
  [(16, false, 5), (12, false, 6), (1, false, 10), (2, false, 11), (4, false, 15), (4, false, 25), (4, false,
   27), (2, false, 29), (8, false, 39), (8, false, 50), (12, false, 61), (2, false, 64), (2, false, 67), (8,
   false, 77), (10, false, 78)],
  [(8, false, 93), (2, false, 119), (20, false, 121), (20, false, 122), (2, false, 126), (2, false, 128), (2,
   false, 131), (20, false, 136), (2, false, 140), (2, false, 141), (2, false, 142), (12, true, 0), (12, true,
   3), (12, true, 4), (10, false, 18)],
  [(12, true, 19), (4, true, 22), (8, true, 23), (10, false, 31), (12, true, 32), (8, false, 35), (8, false, 44),
   (4, false, 52), (10, true, 53), (10, true, 54), (12, true, 55), (12, true, 76), (6, false, 88), (6, false,
   89), (12, true, 90)],
  [(6, false, 100), (2, true, 101), (20, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_29 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 5), (6, false, 6), (2, false, 11), (2, false, 25), (4, false, 39), (2, false, 40), (2, false, 50),
   (4, false, 64), (2, false, 67), (1, false, 69), (4, false, 78), (2, false, 114), (6, false, 121), (6, false,
   131), (6, false, 136)],
  [(2, false, 139), (2, false, 140), (2, false, 141), (4, true, 0), (4, true, 3), (4, true, 4), (6, false, 18),
   (4, true, 19), (2, true, 22), (4, true, 23), (6, false, 31), (4, true, 32), (2, false, 35), (2, false, 44),
   (2, false, 52)],
  [(2, true, 54), (4, true, 55), (4, true, 76), (2, false, 88), (2, false, 89), (4, true, 90), (4, true, 96), (4,
   true, 97), (4, true, 98), (2, false, 100), (2, true, 101), (6, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_30 : List (List (Nat × Bool × Nat)) := [
  [(28, false, 5), (8, false, 6), (1, false, 10), (2, false, 11), (4, false, 25), (4, false, 27), (31, false,
   39), (16, false, 40), (8, false, 43), (15, false, 45), (13, false, 64), (8, false, 67), (2, false, 69), (7,
   false, 77), (23, false, 78)],
  [(7, false, 93), (4, false, 105), (4, false, 106), (19, false, 111), (23, false, 115), (11, false, 116), (16,
   false, 123), (8, false, 129), (4, false, 135), (23, true, 0), (23, true, 3), (23, true, 4), (25, false, 18),
   (23, true, 19), (4, true, 22)],
  [(12, true, 23), (25, false, 31), (23, true, 32), (23, true, 47), (21, false, 52), (23, true, 53), (23, true,
   54), (23, true, 55), (26, false, 76)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_31 : List (List (Nat × Bool × Nat)) := [
  [(24, false, 5), (8, false, 6), (1, false, 10), (2, false, 11), (1, false, 15), (4, false, 25), (4, false, 27),
   (16, false, 39), (12, false, 40), (16, false, 45), (4, false, 50), (6, false, 67), (1, false, 69), (12, false,
   78), (4, false, 105)],
  [(8, false, 111), (8, false, 115), (8, false, 123), (4, false, 129), (12, true, 0), (12, true, 3), (12, true,
   4), (10, false, 18), (12, true, 19), (4, true, 22), (8, true, 23), (10, false, 31), (12, true, 32), (4, false,
   35), (12, true, 48)],
  [(6, false, 52), (12, true, 53), (10, true, 54), (12, true, 55), (18, false, 76), (4, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_32 : List (List (Nat × Bool × Nat)) := [
  [(28, false, 5), (8, false, 6), (1, false, 10), (2, false, 11), (2, false, 15), (4, false, 25), (4, false, 27),
   (24, false, 39), (16, false, 40), (10, false, 43), (8, false, 45), (2, false, 50), (8, false, 67), (16, false,
   78), (4, false, 105)],
  [(2, false, 106), (14, false, 111), (16, false, 115), (4, false, 116), (14, false, 123), (6, false, 124), (8,
   false, 129), (2, false, 133), (2, false, 135), (16, true, 0), (16, true, 3), (16, true, 4), (16, false, 18),
   (16, true, 19), (4, true, 22)],
  [(10, true, 23), (16, false, 31), (16, true, 32), (2, false, 35), (16, true, 47), (12, false, 52), (16, true,
   53), (16, true, 54), (16, true, 55), (26, false, 76), (2, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_33 : List (List (Nat × Bool × Nat)) := [
  [(24, false, 5), (8, false, 6), (1, false, 10), (2, false, 11), (1, false, 15), (4, false, 25), (4, false, 27),
   (16, false, 39), (12, false, 40), (16, false, 45), (4, false, 50), (6, false, 67), (1, false, 69), (12, false,
   78), (4, false, 105)],
  [(8, false, 111), (8, false, 115), (12, false, 121), (8, false, 123), (4, false, 124), (4, false, 129), (12,
   true, 0), (12, true, 3), (12, true, 4), (10, false, 18), (12, true, 19), (4, true, 22), (8, true, 23), (10,
   false, 31), (12, true, 32)],
  [(4, false, 35), (12, true, 48), (6, false, 52), (12, true, 53), (10, true, 54), (12, true, 55), (8, false,
   76), (4, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_34 : List (List (Nat × Bool × Nat)) := [
  [(24, false, 5), (12, false, 6), (1, false, 10), (2, false, 11), (1, false, 15), (4, false, 25), (16, false,
   27), (12, false, 30), (16, false, 39), (16, false, 50), (6, false, 67), (3, false, 69), (12, false, 78), (8,
   false, 111), (8, false, 115)],
  [(4, false, 122), (12, false, 123), (12, true, 0), (12, true, 3), (12, true, 4), (10, false, 18), (12, true,
   19), (4, true, 22), (8, true, 23), (10, false, 31), (12, true, 32), (16, false, 35), (16, false, 44), (6,
   true, 52), (12, true, 53)],
  [(12, true, 54), (12, true, 55), (22, false, 76), (8, false, 88), (16, false, 89), (16, false, 90), (16, false,
   100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_35 : List (List (Nat × Bool × Nat)) := [
  [(24, false, 5), (12, false, 6), (1, false, 10), (2, false, 11), (1, false, 15), (4, false, 25), (12, false,
   27), (2, false, 30), (16, false, 39), (16, false, 50), (6, false, 67), (3, false, 69), (12, false, 78), (8,
   false, 110), (8, false, 111)],
  [(8, false, 115), (8, false, 123), (18, false, 126), (18, false, 127), (26, false, 128), (12, false, 140), (10,
   false, 141), (6, false, 143), (12, true, 0), (12, true, 3), (12, true, 4), (10, false, 18), (12, true, 19),
   (4, true, 22), (8, true, 23)],
  [(10, false, 31), (12, true, 32), (16, false, 35), (16, false, 44), (6, true, 52), (8, true, 53), (12, true,
   54), (12, true, 55), (18, false, 76), (8, false, 88), (16, false, 89), (16, false, 90), (4, true, 96), (12,
   true, 97), (4, true, 98)],
  [(16, false, 100), (4, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_36 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (3, false, 6), (1, false, 25), (2, false, 39), (2, false, 45), (4, false, 64), (1, false, 67),
   (2, false, 74), (1, false, 75), (2, false, 110), (1, false, 114), (1, false, 115), (1, false, 116), (1, false,
   121), (1, false, 123)],
  [(2, false, 126), (2, false, 128), (1, false, 134), (1, false, 139), (1, false, 140), (1, false, 141), (2,
   false, 142), (1, false, 143), (2, true, 0), (2, true, 3), (2, true, 4), (4, false, 18), (2, true, 19), (1,
   true, 22), (2, true, 23)],
  [(4, false, 31), (2, true, 32), (2, true, 47), (2, false, 52), (2, true, 55), (1, true, 100), (1, false, 101),
   (1, false, 102), (2, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_37 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 5), (14, false, 6), (1, false, 8), (1, false, 10), (4, false, 13), (4, false, 25), (2, false, 26),
   (6, false, 39), (4, false, 40), (22, false, 45), (2, false, 50), (4, false, 62), (20, false, 64), (5, false,
   67), (12, false, 74)],
  [(14, false, 75), (4, false, 110), (2, false, 113), (4, false, 128), (4, false, 140), (4, false, 141), (2,
   false, 143), (12, true, 0), (12, true, 3), (12, true, 4), (16, false, 18), (10, true, 19), (4, true, 22), (6,
   true, 23), (16, false, 31)],
  [(10, true, 32), (2, false, 35), (12, true, 48), (6, false, 52), (2, true, 54), (12, true, 55), (4, false, 79),
   (2, false, 100), (2, false, 102), (4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_38 : List (List (Nat × Bool × Nat)) := [
  [(14, false, 5), (14, false, 6), (1, false, 8), (2, false, 13), (4, false, 25), (6, false, 27), (10, false,
   29), (14, false, 39), (6, false, 40), (8, false, 45), (4, false, 61), (16, false, 64), (7, false, 67), (4,
   false, 74), (2, false, 75)],
  [(8, false, 92), (2, false, 107), (8, false, 108), (14, false, 110), (6, false, 114), (8, false, 115), (8,
   false, 116), (8, false, 128), (8, false, 132), (8, false, 134), (8, false, 135), (8, false, 141), (6, false,
   143), (8, true, 0), (8, true, 3)],
  [(8, true, 4), (16, false, 18), (6, true, 19), (4, true, 22), (8, true, 23), (16, false, 31), (6, true, 32),
   (8, true, 47), (12, false, 52), (8, true, 53), (2, true, 54), (8, true, 55), (14, false, 79), (8, false, 96),
   (8, true, 97)],
  [(8, true, 98), (8, true, 100), (14, false, 101), (8, false, 102), (14, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_39 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 5), (3, false, 6), (1, false, 25), (2, false, 39), (2, false, 40), (4, false, 45), (4, false, 64),
   (2, false, 67), (1, false, 74), (2, false, 92), (3, false, 110), (1, false, 114), (2, false, 115), (2, false,
   116), (1, false, 122)],
  [(1, false, 123), (3, false, 124), (1, false, 128), (1, false, 132), (1, false, 133), (2, false, 134), (1,
   false, 135), (1, false, 140), (1, false, 141), (1, false, 143), (2, true, 0), (2, true, 3), (2, true, 4), (4,
   false, 18), (2, true, 19)],
  [(1, true, 22), (2, true, 23), (4, false, 31), (2, true, 32), (2, true, 48), (3, false, 52), (1, true, 53), (1,
   true, 54), (2, true, 55), (3, false, 79), (1, false, 96), (2, true, 97), (2, true, 98), (2, true, 100), (2,
   false, 101)],
  [(2, false, 102), (3, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_40 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 25), (1, false, 26), (3, false, 39),
   (2, false, 40), (1, false, 50), (4, false, 64), (2, false, 67), (1, false, 69), (2, false, 74), (2, false,
   75), (2, false, 110)],
  [(2, false, 128), (2, false, 140), (2, false, 141), (2, false, 142), (1, false, 143), (4, true, 0), (4, true,
   3), (4, true, 4), (5, false, 18), (4, true, 19), (2, true, 22), (3, true, 23), (5, false, 31), (4, true, 32),
   (1, false, 35)],
  [(1, false, 44), (1, false, 52), (1, true, 54), (4, true, 55), (2, false, 79), (1, false, 88), (1, false, 89),
   (1, false, 90), (1, false, 100), (1, false, 102), (2, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_41 : List (List (Nat × Bool × Nat)) := [
  [(10, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 25), (4, false, 29), (2, false, 30),
   (6, false, 39), (6, false, 40), (2, false, 61), (4, false, 64), (4, false, 67), (1, false, 69), (2, false,
   75), (4, false, 92)],
  [(8, false, 110), (2, false, 115), (2, false, 123), (2, false, 124), (8, false, 128), (2, false, 132), (4,
   false, 133), (4, false, 140), (4, false, 141), (6, false, 143), (4, true, 0), (4, true, 3), (4, true, 4), (6,
   false, 18), (4, true, 19)],
  [(2, true, 22), (4, true, 23), (6, false, 31), (4, true, 32), (6, false, 52), (4, true, 53), (2, true, 54), (4,
   true, 55), (6, false, 79), (4, true, 88), (4, true, 89), (2, true, 90), (4, false, 96), (4, true, 97), (4,
   true, 98)],
  [(4, true, 100), (4, false, 101), (2, false, 102), (8, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_42 : List (List (Nat × Bool × Nat)) := [
  [(7, false, 5), (2, false, 6), (1, false, 25), (5, false, 29), (6, false, 39), (6, false, 45), (12, false, 64),
   (3, false, 67), (6, false, 74), (6, false, 75), (1, false, 106), (1, false, 109), (1, false, 113), (4, false,
   118), (4, false, 119)],
  [(1, false, 123), (4, false, 128), (1, false, 134), (4, false, 140), (4, false, 141), (4, false, 142), (4,
   false, 143), (6, true, 0), (6, true, 3), (6, true, 4), (12, false, 18), (6, true, 19), (1, true, 22), (6,
   true, 23), (12, false, 31)],
  [(6, true, 32), (6, true, 47), (6, false, 52), (6, true, 55), (4, false, 79), (1, false, 100), (4, true, 101),
   (4, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_43 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 5), (4, false, 6), (2, false, 25), (4, false, 39), (2, false, 40), (12, false, 45), (2, false, 50),
   (2, false, 61), (4, false, 62), (10, false, 64), (3, false, 67), (6, false, 74), (6, false, 75), (2, false,
   110), (2, false, 113)],
  [(2, false, 119), (4, false, 128), (4, false, 140), (4, false, 141), (2, false, 143), (6, true, 0), (6, true,
   3), (6, true, 4), (8, false, 18), (6, true, 19), (2, true, 22), (4, true, 23), (8, false, 31), (6, true, 32),
   (2, false, 35)],
  [(6, true, 48), (4, false, 52), (2, true, 54), (6, true, 55), (2, false, 79), (2, false, 100), (2, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_44 : List (List (Nat × Bool × Nat)) := [
  [(14, false, 5), (3, false, 6), (1, false, 25), (1, false, 27), (1, false, 28), (11, false, 39), (4, false,
   40), (7, false, 45), (13, false, 64), (7, false, 67), (7, false, 74), (6, false, 75), (7, false, 92), (3,
   false, 109), (4, false, 111)],
  [(1, false, 115), (1, false, 116), (7, false, 118), (4, false, 119), (11, false, 121), (10, false, 122), (10,
   false, 123), (3, false, 127), (7, false, 128), (7, false, 140), (7, false, 141), (7, false, 143), (7, true,
   0), (7, true, 3), (7, true, 4)],
  [(17, false, 18), (7, true, 19), (1, true, 22), (7, true, 23), (17, false, 31), (7, true, 32), (7, true, 47),
   (6, false, 52), (3, false, 53), (3, false, 54), (7, true, 55), (15, false, 79), (3, true, 96), (7, true, 97),
   (3, false, 100)],
  [(7, true, 101), (7, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_45 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (1, false, 39), (1, false, 40), (2, false, 45), (2, false, 64), (1, false, 67), (1, false, 74),
   (1, false, 75), (1, false, 92), (1, false, 118), (1, false, 119), (1, false, 121), (1, false, 123), (1, false,
   128), (1, false, 140)],
  [(1, false, 141), (1, false, 143), (1, true, 0), (1, true, 3), (1, true, 4), (2, false, 18), (1, true, 19), (1,
   true, 23), (2, false, 31), (1, true, 32), (1, true, 48), (1, false, 52), (1, true, 55), (2, false, 79), (1,
   true, 97)],
  [(1, true, 101), (1, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_46 : List (List (Nat × Bool × Nat)) := [
  [(10, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 25), (2, false, 27), (5, false, 39),
   (5, false, 50), (6, false, 64), (3, false, 67), (2, false, 69), (2, false, 74), (2, false, 75), (1, false,
   118), (4, false, 119)],
  [(4, false, 128), (4, false, 140), (4, false, 141), (4, false, 142), (1, false, 143), (6, true, 0), (6, true,
   3), (6, true, 4), (7, false, 18), (6, true, 19), (2, true, 22), (5, true, 23), (7, false, 31), (6, true, 32),
   (5, false, 35)],
  [(5, false, 44), (1, true, 52), (3, true, 54), (6, true, 55), (6, false, 79), (5, false, 88), (5, false, 89),
   (5, false, 90), (5, false, 100), (4, true, 101), (1, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_47 : List (List (Nat × Bool × Nat)) := [
  [(16, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 25), (6, false, 27), (8, false, 39),
   (8, false, 50), (6, false, 64), (6, false, 67), (2, false, 69), (2, false, 74), (2, false, 75), (6, false,
   92), (2, false, 109)],
  [(2, false, 111), (4, false, 118), (4, false, 119), (4, false, 121), (4, false, 122), (4, false, 123), (6,
   false, 127), (10, false, 128), (6, false, 140), (6, false, 141), (4, false, 143), (6, true, 0), (6, true, 3),
   (6, true, 4), (10, false, 18)],
  [(6, true, 19), (2, true, 22), (6, true, 23), (10, false, 31), (6, true, 32), (8, false, 35), (8, false, 44),
   (4, true, 52), (2, false, 53), (6, true, 55), (18, false, 79), (8, false, 88), (8, false, 89), (8, false, 90),
   (2, true, 96)],
  [(6, true, 97), (2, true, 98), (10, false, 100), (6, true, 101), (4, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_48 : List (List (Nat × Bool × Nat)) := [
  [(3, false, 5), (2, false, 6), (1, false, 25), (1, false, 27), (4, false, 39), (1, false, 43), (4, false, 45),
   (1, false, 50), (7, false, 64), (1, false, 67), (4, false, 74), (4, false, 75), (2, false, 77), (2, false,
   78), (2, false, 93)],
  [(1, false, 106), (1, false, 113), (1, false, 123), (1, false, 131), (4, true, 0), (4, true, 3), (4, true, 4),
   (5, false, 18), (4, true, 19), (1, true, 22), (2, true, 23), (5, false, 31), (4, true, 32), (1, false, 35),
   (4, true, 47)],
  [(3, false, 52), (2, true, 53), (2, true, 54), (4, true, 55), (1, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_49 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 5), (4, false, 6), (1, false, 10), (2, false, 25), (2, false, 27), (2, false, 29), (4, false, 39),
   (2, false, 40), (14, false, 45), (2, false, 50), (2, false, 61), (10, false, 64), (1, false, 67), (1, false,
   69), (5, false, 74)],
  [(5, false, 75), (7, false, 77), (9, false, 78), (7, false, 93), (2, false, 113), (9, true, 0), (9, true, 3),
   (9, true, 4), (7, false, 18), (9, true, 19), (2, true, 22), (4, true, 23), (7, false, 31), (9, true, 32), (2,
   false, 35)],
  [(9, true, 48), (5, false, 52), (9, true, 53), (7, true, 54), (9, true, 55), (2, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_50 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (6, false, 6), (2, false, 12), (2, false, 25), (4, false, 29), (6, false, 39), (6, false, 45),
   (12, false, 64), (2, false, 67), (6, false, 74), (6, false, 75), (3, false, 78), (1, false, 110), (3, false,
   114), (1, false, 126)],
  [(1, false, 127), (2, false, 139), (3, false, 140), (3, false, 141), (3, false, 143), (2, false, 144), (6,
   true, 0), (6, true, 3), (6, true, 4), (12, false, 18), (4, true, 19), (2, true, 22), (6, true, 23), (12,
   false, 31), (4, true, 32)],
  [(6, true, 47), (6, false, 52), (2, false, 53), (2, false, 54), (6, true, 55), (5, true, 96), (6, true, 97),
   (5, true, 98), (2, true, 101), (2, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_51 : List (List (Nat × Bool × Nat)) := [
  [(22, false, 5), (11, false, 6), (3, false, 12), (4, false, 25), (11, false, 39), (10, false, 40), (42, false,
   45), (1, false, 50), (1, false, 61), (41, false, 64), (9, false, 67), (21, false, 74), (21, false, 75), (18,
   false, 78), (9, false, 110)],
  [(1, false, 113), (8, false, 114), (6, false, 122), (6, false, 123), (9, false, 126), (9, false, 127), (13,
   false, 128), (13, false, 140), (13, false, 141), (12, false, 143), (21, true, 0), (21, true, 3), (21, true,
   4), (31, false, 18), (18, true, 19)],
  [(4, true, 22), (11, true, 23), (31, false, 31), (18, true, 32), (1, false, 35), (21, true, 48), (20, false,
   52), (6, true, 53), (7, true, 54), (21, true, 55), (12, true, 96), (21, true, 97), (12, true, 98), (1, false,
   100), (4, true, 101)],
  [(3, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_52 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 5), (6, false, 6), (2, false, 25), (2, false, 27), (4, false, 39), (2, false, 40), (2, false, 50),
   (6, false, 64), (1, false, 67), (3, false, 69), (4, false, 77), (6, false, 78), (4, false, 93), (2, false,
   121), (2, false, 122)],
  [(2, false, 123), (6, true, 0), (6, true, 3), (6, true, 4), (4, false, 18), (6, true, 19), (2, true, 22), (4,
   true, 23), (4, false, 31), (6, true, 32), (2, false, 35), (2, false, 44), (4, false, 52), (6, true, 53), (6,
   true, 54)],
  [(6, true, 55), (2, false, 88), (2, false, 89), (2, false, 90), (2, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_53 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 5), (6, false, 6), (2, false, 11), (2, false, 25), (4, false, 39), (2, false, 40), (2, false, 50),
   (4, false, 64), (2, false, 67), (1, false, 69), (4, false, 78), (2, false, 114), (2, false, 140), (2, false,
   141), (4, true, 0)],
  [(4, true, 3), (4, true, 4), (6, false, 18), (4, true, 19), (2, true, 22), (4, true, 23), (6, false, 31), (4,
   true, 32), (2, false, 35), (2, false, 44), (2, false, 52), (2, true, 54), (4, true, 55), (2, false, 88), (2,
   false, 89)],
  [(2, false, 90), (4, true, 96), (4, true, 97), (4, true, 98), (2, false, 100), (2, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_54 : List (List (Nat × Bool × Nat)) := [
  [(16, false, 5), (6, false, 6), (1, false, 8), (2, false, 12), (6, false, 25), (6, false, 28), (6, false, 29),
   (16, false, 39), (4, false, 40), (12, false, 45), (2, false, 71), (6, false, 110), (12, false, 121), (12,
   false, 122), (8, false, 125)],
  [(12, false, 126), (6, false, 128), (12, false, 130), (12, false, 131), (12, false, 136), (14, false, 138),
   (14, false, 139), (6, false, 140), (6, false, 141), (4, false, 142), (4, false, 144), (12, true, 0), (12,
   true, 3), (4, true, 4), (2, true, 18)],
  [(6, true, 22), (12, true, 23), (2, true, 33), (12, true, 47), (8, true, 54), (12, true, 76), (12, true, 79),
   (6, false, 102), (12, false, 117), (14, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_55 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (4, false, 6), (2, false, 25), (1, false, 26), (2, false, 28), (1, false, 30), (6, false, 37),
   (3, false, 39), (2, false, 40), (6, false, 45), (1, false, 50), (4, false, 71), (3, false, 110), (1, false,
   113), (6, false, 121)],
  [(6, false, 122), (2, false, 125), (5, false, 126), (3, false, 128), (6, false, 130), (6, false, 131), (6,
   false, 136), (5, false, 138), (5, false, 139), (3, false, 140), (3, false, 141), (3, false, 142), (5, true,
   0), (5, true, 3), (2, true, 18)],
  [(2, true, 22), (3, true, 23), (2, true, 33), (5, true, 48), (5, true, 54), (1, true, 55), (5, true, 76), (5,
   true, 79), (1, false, 100), (3, false, 102), (6, false, 117), (5, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_56 : List (List (Nat × Bool × Nat)) := [
  [(3, false, 5), (2, false, 6), (1, false, 25), (1, false, 26), (2, false, 29), (1, false, 39), (1, false, 45),
   (1, false, 67), (1, false, 71), (1, false, 92), (2, false, 109), (2, false, 110), (2, false, 122), (2, false,
   124), (1, false, 125)],
  [(3, false, 126), (2, false, 128), (2, false, 131), (2, false, 132), (2, false, 133), (2, false, 134), (1,
   false, 140), (1, false, 141), (3, false, 143), (2, false, 144), (1, true, 0), (1, true, 3), (1, true, 4), (1,
   true, 18), (1, true, 19)],
  [(1, true, 22), (1, true, 23), (1, true, 32), (1, true, 33), (1, true, 47), (1, true, 52), (1, true, 53), (1,
   false, 54), (3, false, 55), (1, true, 76), (1, true, 79), (1, false, 96), (1, true, 97), (1, false, 101), (1,
   true, 102)],
  [(2, false, 117), (3, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_57 : List (List (Nat × Bool × Nat)) := [
  [(30, false, 5), (20, false, 6), (1, false, 8), (4, false, 12), (8, false, 25), (12, false, 26), (18, false,
   29), (4, false, 39), (4, false, 40), (14, false, 45), (2, false, 65), (7, false, 67), (10, false, 71), (10,
   false, 92), (22, false, 109)],
  [(20, false, 110), (22, false, 122), (22, false, 124), (4, false, 125), (22, false, 126), (20, false, 128),
   (22, false, 131), (22, false, 132), (22, false, 133), (22, false, 134), (8, false, 140), (8, false, 141), (28,
   false, 143), (20, false, 144), (10, true, 0)],
  [(10, true, 3), (10, true, 4), (10, true, 18), (2, true, 19), (8, true, 22), (4, true, 23), (2, true, 32), (10,
   true, 33), (10, true, 48), (2, true, 52), (10, true, 53), (12, false, 54), (24, false, 55), (2, true, 76),
   (10, true, 79)],
  [(12, false, 96), (8, true, 97), (12, false, 101), (10, true, 102), (22, false, 117), (24, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_58 : List (List (Nat × Bool × Nat)) := [
  [(24, false, 5), (30, false, 6), (3, false, 8), (6, false, 13), (8, false, 25), (10, false, 26), (20, false,
   28), (12, false, 30), (6, false, 39), (6, false, 40), (6, false, 65), (3, false, 67), (18, false, 71), (6,
   false, 84), (12, false, 109)],
  [(18, false, 110), (6, false, 121), (18, false, 122), (18, false, 126), (18, false, 128), (6, false, 131), (12,
   false, 138), (12, false, 139), (18, false, 140), (18, false, 141), (18, false, 142), (12, true, 0), (12, true,
   3), (12, true, 4), (6, true, 18)],
  [(8, true, 22), (6, true, 23), (6, true, 33), (12, true, 52), (6, false, 53), (12, true, 54), (6, false, 55),
   (12, true, 76), (12, true, 79), (12, false, 88), (12, false, 100), (18, false, 102), (18, false, 117), (18,
   false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_59 : List (List (Nat × Bool × Nat)) := [
  [(18, false, 5), (16, false, 6), (1, false, 8), (1, false, 10), (4, false, 13), (4, false, 25), (10, false,
   26), (6, false, 27), (8, false, 28), (6, false, 29), (8, false, 30), (16, false, 37), (8, false, 39), (8,
   false, 40), (2, false, 61)],
  [(4, false, 65), (5, false, 67), (8, false, 71), (4, false, 84), (6, false, 92), (12, false, 109), (16, false,
   110), (12, false, 122), (12, false, 124), (16, false, 126), (16, false, 128), (2, false, 132), (6, false,
   140), (6, false, 141), (10, false, 143)],
  [(6, true, 0), (6, true, 3), (6, true, 4), (6, true, 18), (4, true, 22), (2, false, 23), (6, true, 33), (6,
   true, 52), (6, true, 53), (6, true, 54), (8, false, 55), (6, true, 76), (6, true, 79), (6, false, 88), (6,
   true, 89)],
  [(10, false, 96), (6, true, 97), (6, false, 100), (10, false, 101), (6, false, 102), (12, false, 117), (16,
   false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_60 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 5), (2, false, 6), (2, false, 25), (2, false, 29), (4, false, 37), (4, false, 39), (2, false, 40),
   (2, false, 43), (2, false, 45), (4, false, 61), (1, false, 67), (2, false, 71), (2, false, 109), (2, false,
   110), (2, false, 113)],
  [(2, false, 119), (4, false, 121), (6, false, 122), (2, false, 124), (2, false, 126), (4, false, 128), (4,
   false, 130), (2, false, 134), (2, false, 136), (4, false, 140), (4, false, 141), (4, false, 142), (4, false,
   143), (4, true, 0), (4, true, 3)],
  [(2, true, 4), (2, true, 19), (2, true, 22), (4, true, 23), (2, true, 32), (4, true, 47), (4, true, 76), (2,
   false, 100), (2, true, 101), (2, true, 102), (6, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_61 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 5), (2, false, 6), (2, false, 25), (8, false, 37), (4, false, 39), (2, false, 40), (6, false, 45),
   (2, false, 50), (1, false, 67), (2, false, 71), (2, false, 110), (2, false, 113), (2, false, 119), (6, false,
   121), (6, false, 122)],
  [(2, false, 126), (4, false, 128), (6, false, 130), (6, false, 131), (4, false, 136), (4, false, 140), (4,
   false, 141), (4, false, 142), (2, false, 143), (4, true, 0), (4, true, 3), (2, true, 4), (2, true, 19), (2,
   true, 22), (4, true, 23)],
  [(2, true, 32), (4, true, 48), (2, true, 54), (2, true, 55), (4, true, 76), (2, false, 100), (2, true, 101),
   (6, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_62 : List (List (Nat × Bool × Nat)) := [
  [(7, false, 5), (1, false, 25), (1, false, 27), (1, false, 28), (4, false, 39), (2, false, 40), (2, false, 45),
   (2, false, 67), (2, false, 92), (3, false, 109), (2, false, 111), (1, false, 113), (2, false, 118), (2, false,
   119), (5, false, 122)],
  [(4, false, 123), (2, false, 128), (1, false, 134), (2, false, 140), (2, false, 141), (2, false, 143), (2,
   true, 0), (2, true, 3), (2, true, 4), (2, false, 18), (2, true, 19), (1, true, 22), (2, true, 23), (2, true,
   32), (2, false, 33)],
  [(2, true, 47), (2, false, 76), (4, false, 79), (2, true, 97), (3, false, 100), (2, true, 101), (2, true, 102),
   (1, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_63 : List (List (Nat × Bool × Nat)) := [
  [(7, false, 5), (1, false, 6), (1, false, 25), (1, false, 37), (4, false, 39), (3, false, 40), (3, false, 45),
   (1, false, 50), (2, false, 67), (1, false, 71), (2, false, 92), (1, false, 109), (1, false, 110), (1, false,
   111), (1, false, 113)],
  [(1, false, 118), (2, false, 119), (1, false, 122), (1, false, 123), (1, false, 126), (3, false, 128), (3,
   false, 140), (3, false, 141), (1, false, 142), (2, false, 143), (2, true, 0), (2, true, 3), (2, true, 4), (1,
   false, 18), (2, true, 19)],
  [(1, true, 22), (2, true, 23), (2, true, 32), (1, false, 33), (2, true, 48), (1, true, 54), (1, true, 55), (1,
   false, 76), (3, false, 79), (2, true, 97), (2, false, 100), (2, true, 101), (1, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_64 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 5), (6, false, 6), (2, false, 15), (2, false, 25), (2, false, 26), (2, false, 27), (2, false, 37),
   (2, false, 39), (2, false, 50), (3, false, 67), (2, false, 71), (8, false, 109), (6, false, 118), (6, false,
   119), (2, false, 121)],
  [(10, false, 122), (8, false, 124), (6, false, 128), (2, false, 131), (2, false, 136), (6, false, 140), (6,
   false, 141), (6, false, 142), (4, false, 143), (6, true, 0), (6, true, 3), (6, true, 4), (6, true, 19), (2,
   true, 22), (2, true, 23)],
  [(6, true, 32), (2, false, 44), (6, true, 52), (2, true, 54), (4, false, 55), (6, true, 76), (6, false, 79),
   (10, false, 88), (2, false, 89), (10, false, 100), (6, true, 101), (6, true, 102), (10, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_65 : List (List (Nat × Bool × Nat)) := [
  [(18, false, 5), (6, false, 6), (1, false, 15), (2, false, 25), (2, false, 27), (2, false, 28), (4, false, 29),
   (6, false, 39), (6, false, 40), (6, false, 67), (4, false, 71), (6, false, 92), (8, false, 109), (6, false,
   118), (6, false, 119)],
  [(8, false, 122), (6, false, 128), (6, false, 140), (6, false, 141), (6, false, 143), (6, true, 0), (6, true,
   3), (6, true, 4), (6, true, 19), (2, true, 22), (4, true, 23), (6, true, 32), (6, true, 52), (2, true, 54),
   (6, false, 55)],
  [(6, true, 76), (12, false, 79), (8, false, 88), (6, true, 97), (8, false, 100), (6, true, 101), (6, true,
   102), (8, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_66 : List (List (Nat × Bool × Nat)) := [
  [(16, false, 5), (16, false, 6), (6, false, 12), (8, false, 25), (16, false, 39), (16, false, 45), (1, false,
   67), (4, false, 105), (4, false, 106), (16, false, 110), (8, false, 114), (12, false, 115), (8, false, 116),
   (12, false, 124), (8, false, 125)],
  [(24, false, 126), (16, false, 128), (8, false, 132), (12, false, 133), (12, false, 134), (16, false, 135),
   (16, false, 138), (16, false, 139), (8, false, 140), (8, false, 141), (8, false, 142), (6, false, 144), (16,
   true, 0), (16, true, 3), (8, true, 4)],
  [(2, true, 19), (8, true, 22), (16, true, 23), (2, true, 32), (16, true, 47), (10, true, 54), (8, false, 55),
   (8, false, 76), (16, true, 79), (8, true, 100), (8, false, 101), (16, false, 102), (24, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_67 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (4, false, 6), (2, false, 25), (1, false, 26), (6, false, 37), (3, false, 39), (2, false, 40),
   (6, false, 45), (1, false, 50), (4, false, 71), (2, false, 110), (1, false, 113), (2, false, 126), (2, false,
   128), (1, false, 135)],
  [(2, false, 140), (2, false, 141), (2, false, 142), (5, true, 0), (5, true, 3), (2, true, 18), (2, true, 22),
   (3, true, 23), (2, true, 33), (5, true, 48), (4, true, 54), (1, true, 55), (2, false, 76), (1, false, 100),
   (2, false, 102)],
  [(2, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_68 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 5), (6, false, 6), (1, false, 8), (2, false, 13), (2, false, 25), (2, false, 27), (4, false, 29),
   (4, false, 39), (4, false, 45), (2, false, 65), (3, false, 67), (2, false, 71), (4, false, 92), (6, false,
   110), (4, false, 115)],
  [(4, false, 116), (4, false, 124), (4, false, 125), (10, false, 126), (6, false, 128), (4, false, 132), (4,
   false, 133), (4, false, 134), (6, false, 135), (4, true, 0), (4, true, 3), (4, true, 4), (2, true, 18), (2,
   true, 22), (4, true, 23)],
  [(2, true, 33), (4, true, 47), (4, true, 53), (4, true, 54), (4, false, 55), (2, false, 76), (4, true, 79), (6,
   false, 96), (4, true, 100), (6, false, 101), (6, false, 102), (10, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_69 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 5), (6, false, 6), (1, false, 8), (2, false, 13), (2, false, 25), (2, false, 27), (4, false, 39),
   (4, false, 40), (8, false, 45), (2, false, 65), (3, false, 67), (2, false, 71), (4, false, 92), (6, false,
   110), (4, false, 115)],
  [(4, false, 116), (4, false, 122), (4, false, 123), (8, false, 124), (4, false, 125), (10, false, 126), (6,
   false, 128), (4, false, 132), (4, false, 133), (4, false, 134), (6, false, 135), (4, true, 0), (4, true, 3),
   (4, true, 4), (2, true, 18)],
  [(2, true, 22), (4, true, 23), (2, true, 33), (4, true, 48), (4, true, 53), (4, true, 54), (4, false, 55), (2,
   false, 76), (4, true, 79), (6, false, 96), (4, true, 100), (6, false, 101), (6, false, 102), (10, false,
   120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_70 : List (List (Nat × Bool × Nat)) := [
  [(24, false, 5), (30, false, 6), (3, false, 8), (6, false, 13), (8, false, 25), (4, false, 26), (6, false, 28),
   (10, false, 30), (4, false, 37), (12, false, 39), (8, false, 40), (4, false, 50), (6, false, 65), (3, false,
   67), (18, false, 71)],
  [(6, false, 84), (4, false, 91), (18, false, 110), (18, false, 126), (18, false, 128), (18, false, 138), (18,
   false, 139), (18, false, 140), (18, false, 141), (18, false, 142), (12, true, 0), (12, true, 3), (12, true,
   4), (8, true, 22), (12, true, 23)],
  [(4, false, 44), (4, true, 52), (6, false, 53), (12, true, 54), (6, true, 55), (6, false, 76), (12, true, 79),
   (4, false, 88), (4, false, 89), (4, false, 100), (10, false, 102), (18, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_71 : List (List (Nat × Bool × Nat)) := [
  [(18, false, 5), (16, false, 6), (1, false, 8), (1, false, 10), (4, false, 13), (4, false, 25), (6, false, 26),
   (4, false, 27), (10, false, 39), (16, false, 40), (6, false, 43), (2, false, 61), (10, false, 65), (5, false,
   67), (8, false, 71)],
  [(4, false, 84), (6, false, 92), (16, false, 110), (6, false, 115), (2, false, 122), (8, false, 123), (16,
   false, 126), (16, false, 128), (2, false, 132), (2, false, 135), (4, false, 143), (6, true, 0), (6, true, 3),
   (6, true, 4), (2, true, 18)],
  [(6, false, 19), (4, true, 22), (2, true, 23), (6, false, 32), (2, true, 33), (6, true, 44), (6, false, 52),
   (6, true, 53), (2, true, 54), (4, true, 55), (12, false, 76), (6, true, 79), (6, true, 88), (6, true, 89),
   (16, false, 96)],
  [(6, true, 100), (16, false, 101), (12, false, 102), (16, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_72 : List (List (Nat × Bool × Nat)) := [
  [(16, false, 5), (4, false, 6), (2, false, 12), (4, false, 25), (19, false, 39), (4, false, 40), (15, false,
   45), (3, false, 67), (4, false, 105), (4, false, 106), (4, false, 110), (7, false, 111), (11, false, 115), (7,
   false, 116), (4, false, 119)],
  [(4, false, 126), (8, false, 128), (4, false, 133), (4, false, 134), (4, false, 135), (8, false, 140), (8,
   false, 141), (8, false, 142), (4, false, 143), (15, true, 0), (15, true, 3), (8, true, 4), (4, false, 18), (6,
   true, 19), (4, true, 22)],
  [(12, true, 23), (6, true, 32), (4, false, 33), (15, true, 47), (4, true, 54), (2, false, 76), (4, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_73 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 5), (2, false, 6), (2, false, 25), (8, false, 37), (4, false, 39), (2, false, 40), (6, false, 45),
   (2, false, 50), (1, false, 67), (2, false, 71), (2, false, 110), (2, false, 113), (2, false, 119), (4, false,
   128), (4, false, 140)],
  [(4, false, 141), (4, false, 142), (2, false, 143), (4, true, 0), (4, true, 3), (2, true, 4), (2, true, 19),
   (2, true, 22), (4, true, 23), (2, true, 32), (4, true, 48), (4, true, 54), (2, true, 55), (2, false, 76), (2,
   false, 79)],
  [(2, false, 100), (2, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_74 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (1, false, 29), (2, false, 39), (1, false, 40), (1, false, 45), (1, false, 67), (1, false, 92),
   (1, false, 111), (1, false, 115), (1, false, 116), (1, false, 118), (1, false, 119), (1, false, 128), (1,
   false, 140), (1, false, 141)],
  [(1, false, 143), (1, true, 0), (1, true, 3), (1, true, 4), (1, false, 18), (1, true, 19), (1, true, 23), (1,
   true, 32), (1, false, 33), (1, true, 47), (2, false, 79), (1, true, 97), (1, true, 101), (1, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_75 : List (List (Nat × Bool × Nat)) := [
  [(30, false, 5), (6, false, 6), (1, false, 8), (2, false, 13), (2, false, 25), (2, false, 37), (22, false, 39),
   (20, false, 40), (26, false, 45), (2, false, 50), (13, false, 67), (2, false, 71), (14, false, 92), (2, false,
   105), (6, false, 110)],
  [(14, false, 111), (14, false, 115), (12, false, 116), (4, false, 118), (10, false, 119), (4, false, 122), (4,
   false, 123), (6, false, 126), (16, false, 128), (12, false, 140), (12, false, 141), (10, false, 143), (14,
   true, 0), (14, true, 3), (14, true, 4)],
  [(8, false, 18), (12, true, 19), (2, true, 22), (8, true, 23), (12, true, 32), (8, false, 33), (14, true, 48),
   (4, true, 53), (8, true, 54), (4, true, 55), (8, false, 76), (20, false, 79), (4, false, 96), (12, true, 97),
   (2, false, 100)],
  [(6, true, 101), (4, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_76 : List (List (Nat × Bool × Nat)) := [
  [(10, false, 5), (3, false, 6), (2, false, 25), (3, false, 37), (5, false, 39), (2, false, 40), (3, false, 50),
   (2, false, 67), (3, false, 71), (1, false, 109), (2, false, 110), (1, false, 111), (3, false, 113), (1, false,
   118), (4, false, 119)],
  [(6, false, 128), (3, false, 139), (6, false, 140), (6, false, 141), (6, false, 142), (2, false, 143), (4,
   true, 0), (3, true, 3), (4, true, 4), (2, false, 18), (4, true, 19), (2, true, 22), (4, true, 23), (4, true,
   32), (2, false, 33)],
  [(3, false, 44), (4, true, 54), (3, true, 55), (3, false, 76), (4, false, 79), (4, false, 100), (4, true, 101),
   (1, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_77 : List (List (Nat × Bool × Nat)) := [
  [(7, false, 5), (2, false, 6), (1, false, 25), (1, false, 37), (4, false, 39), (3, false, 40), (1, false, 50),
   (2, false, 67), (2, false, 71), (2, false, 92), (1, false, 109), (1, false, 110), (2, false, 111), (1, false,
   113), (1, false, 115)],
  [(1, false, 118), (2, false, 119), (2, false, 123), (3, false, 128), (3, false, 140), (3, false, 141), (1,
   false, 142), (2, false, 143), (2, true, 0), (2, true, 3), (2, true, 4), (2, false, 18), (2, true, 19), (1,
   true, 22), (2, true, 23)],
  [(2, true, 32), (2, false, 33), (1, false, 44), (1, false, 52), (2, true, 54), (2, true, 55), (4, false, 76),
   (4, false, 79), (1, true, 88), (2, true, 97), (2, false, 100), (2, true, 101), (1, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_78 : List (List (Nat × Bool × Nat)) := [
  [(3, false, 5), (1, false, 25), (3, false, 29), (3, false, 39), (3, false, 45), (3, false, 77), (3, false, 78),
   (3, false, 93), (3, false, 122), (3, false, 130), (3, false, 131), (3, false, 136), (1, false, 143), (1,
   false, 144), (3, true, 0)],
  [(3, true, 3), (3, true, 4), (3, true, 19), (1, true, 22), (3, true, 23), (3, true, 32), (3, true, 47), (3,
   true, 53), (2, true, 54), (3, true, 76), (1, true, 102), (3, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_79 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 5), (2, false, 6), (2, false, 25), (6, false, 37), (4, false, 39), (2, false, 40), (11, false, 45),
   (2, false, 50), (1, false, 67), (2, false, 71), (7, false, 77), (9, false, 78), (7, false, 93), (2, false,
   113), (11, false, 121)],
  [(11, false, 122), (9, false, 130), (11, false, 131), (11, false, 136), (2, false, 137), (2, false, 138), (2,
   false, 141), (9, true, 0), (4, true, 3), (9, true, 4), (9, true, 19), (2, true, 22), (4, true, 23), (9, true,
   32), (9, true, 48)],
  [(9, true, 53), (9, true, 54), (2, true, 55), (9, true, 76), (2, false, 100), (2, true, 101), (11, false,
   117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_80 : List (List (Nat × Bool × Nat)) := [
  [(5, false, 5), (1, false, 6), (1, false, 25), (3, false, 29), (2, false, 39), (1, false, 40), (1, false, 43),
   (1, false, 45), (1, false, 67), (1, false, 71), (2, false, 78), (2, false, 109), (1, false, 113), (2, false,
   122), (2, false, 124)],
  [(1, false, 131), (1, false, 132), (1, false, 133), (2, false, 134), (2, false, 143), (2, true, 0), (2, true,
   3), (2, true, 4), (2, true, 19), (1, true, 22), (2, true, 23), (2, true, 32), (2, true, 47), (2, true, 53),
   (1, false, 55)],
  [(1, false, 100), (2, true, 102), (2, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_81 : List (List (Nat × Bool × Nat)) := [
  [(5, false, 5), (1, false, 25), (2, false, 29), (2, false, 39), (2, false, 40), (4, false, 45), (1, false, 67),
   (2, false, 78), (1, false, 109), (1, false, 113), (1, false, 122), (1, false, 124), (1, false, 134), (1,
   false, 143), (1, false, 144)],
  [(2, true, 0), (2, true, 3), (2, true, 4), (2, true, 19), (1, true, 22), (2, true, 23), (2, true, 32), (2,
   true, 48), (2, true, 53), (2, true, 54), (1, false, 100), (1, true, 102), (1, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_82 : List (List (Nat × Bool × Nat)) := [
  [(3, false, 5), (3, false, 6), (1, false, 25), (2, false, 26), (1, false, 27), (3, false, 71), (3, false, 77),
   (3, false, 78), (3, false, 93), (3, false, 109), (3, false, 122), (3, true, 0), (3, true, 3), (3, true, 4),
   (3, true, 18)],
  [(3, true, 19), (1, true, 22), (3, true, 32), (3, true, 33), (3, true, 52), (3, true, 53), (3, true, 54), (3,
   false, 55), (3, true, 76), (3, false, 88), (3, false, 100), (3, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_83 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 5), (6, false, 6), (2, false, 25), (4, false, 26), (2, false, 28), (4, false, 29), (3, false, 67),
   (6, false, 71), (6, false, 78), (12, false, 109), (12, false, 122), (12, false, 124), (6, false, 131), (6,
   false, 132), (6, false, 133)],
  [(2, false, 140), (2, false, 141), (6, false, 143), (6, false, 144), (6, true, 0), (6, true, 3), (6, true, 4),
   (6, true, 18), (6, true, 19), (2, true, 22), (6, true, 32), (6, true, 33), (6, true, 52), (4, true, 53), (12,
   false, 55)],
  [(6, true, 76), (6, false, 88), (6, true, 89), (2, true, 96), (2, true, 97), (6, false, 100), (2, true, 101),
   (6, true, 102), (12, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_84 : List (List (Nat × Bool × Nat)) := [
  [(5, false, 5), (2, false, 6), (1, false, 25), (1, false, 29), (5, false, 37), (6, false, 39), (2, false, 40),
   (3, false, 43), (4, false, 45), (1, false, 50), (1, false, 67), (2, false, 71), (4, false, 77), (6, false,
   78), (4, false, 93)],
  [(1, false, 105), (4, false, 111), (4, false, 115), (3, false, 116), (6, true, 0), (6, true, 3), (6, true, 4),
   (6, true, 19), (1, true, 22), (2, true, 23), (6, true, 32), (6, true, 47), (6, true, 53), (6, true, 54), (1,
   true, 55)],
  [(1, false, 76), (1, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_85 : List (List (Nat × Bool × Nat)) := [
  [(11, false, 5), (2, false, 6), (1, false, 25), (1, false, 37), (9, false, 39), (8, false, 40), (16, false,
   45), (1, false, 50), (1, false, 61), (4, false, 67), (2, false, 71), (1, false, 77), (9, false, 78), (1,
   false, 93), (1, false, 105)],
  [(7, false, 111), (7, false, 115), (6, false, 116), (2, false, 121), (1, false, 123), (9, true, 0), (9, true,
   3), (9, true, 4), (9, true, 19), (1, true, 22), (2, true, 23), (9, true, 32), (9, true, 48), (9, true, 53),
   (9, true, 54)],
  [(1, true, 55), (1, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_86 : List (List (Nat × Bool × Nat)) := [
  [(13, false, 5), (2, false, 6), (1, false, 25), (1, false, 29), (13, false, 37), (12, false, 39), (4, false,
   40), (3, false, 43), (8, false, 45), (1, false, 50), (5, false, 67), (2, false, 71), (10, false, 78), (1,
   false, 105), (10, false, 111)],
  [(10, false, 115), (7, false, 116), (2, false, 123), (2, false, 129), (10, true, 0), (10, true, 3), (10, true,
   4), (2, false, 18), (10, true, 19), (1, true, 22), (2, true, 23), (10, true, 32), (2, false, 33), (10, true,
   47), (2, false, 52)],
  [(10, true, 53), (10, true, 54), (3, true, 55), (5, false, 76), (1, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_87 : List (List (Nat × Bool × Nat)) := [
  [(13, false, 5), (2, false, 6), (1, false, 25), (13, false, 37), (11, false, 39), (10, false, 40), (18, false,
   45), (1, false, 50), (5, false, 67), (2, false, 71), (10, false, 78), (1, false, 105), (8, false, 111), (8,
   false, 115), (7, false, 116)],
  [(1, false, 140), (1, false, 141), (10, true, 0), (10, true, 3), (10, true, 4), (10, true, 19), (1, true, 22),
   (2, true, 23), (10, true, 32), (10, true, 48), (9, true, 53), (10, true, 54), (1, true, 55), (1, false, 76),
   (1, true, 96)],
  [(1, true, 97), (1, false, 100), (1, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_88 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 5), (6, false, 6), (2, false, 25), (2, false, 37), (4, false, 39), (2, false, 40), (2, false, 50),
   (1, false, 67), (6, false, 71), (11, false, 77), (13, false, 78), (2, false, 80), (11, false, 93), (2, false,
   122), (13, true, 0)],
  [(6, true, 3), (13, true, 4), (2, true, 18), (13, true, 19), (2, true, 22), (4, true, 23), (13, true, 32), (2,
   true, 33), (2, false, 44), (2, true, 52), (13, true, 53), (13, true, 54), (2, false, 76), (2, false, 88), (2,
   false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_89 : List (List (Nat × Bool × Nat)) := [
  [(5, false, 5), (2, false, 6), (1, false, 25), (1, false, 29), (2, false, 39), (2, false, 40), (1, false, 67),
   (2, false, 71), (2, false, 78), (1, false, 106), (1, false, 109), (1, false, 113), (1, false, 123), (1, false,
   135), (2, true, 0)],
  [(2, true, 3), (2, true, 4), (2, true, 19), (1, true, 22), (2, true, 23), (2, true, 32), (2, true, 53), (2,
   true, 54), (1, false, 76), (1, true, 89), (1, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_90 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 5), (4, false, 6), (1, false, 8), (1, false, 13), (2, false, 25), (4, false, 39), (6, false, 45),
   (1, false, 67), (4, false, 74), (4, false, 75), (1, false, 105), (1, false, 106), (2, false, 110), (1, false,
   115), (1, false, 123)],
  [(1, false, 124), (4, false, 125), (5, false, 126), (2, false, 128), (1, false, 133), (1, false, 134), (4,
   false, 138), (4, false, 139), (2, false, 140), (2, false, 141), (1, false, 142), (1, false, 143), (5, false,
   144), (4, true, 0), (4, true, 3)],
  [(4, true, 4), (2, true, 18), (2, true, 19), (2, true, 22), (4, true, 23), (2, true, 32), (2, true, 33), (4,
   true, 47), (4, true, 52), (4, false, 55), (4, true, 79), (1, false, 102), (6, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_91 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (5, false, 6), (1, false, 12), (2, false, 25), (1, false, 26), (3, false, 37), (3, false, 39),
   (2, false, 40), (16, false, 45), (1, false, 50), (1, false, 61), (2, false, 67), (8, false, 74), (8, false,
   75), (2, false, 110)],
  [(1, false, 113), (2, false, 128), (2, false, 140), (2, false, 141), (2, false, 142), (1, false, 143), (1,
   false, 144), (8, true, 0), (8, true, 3), (5, true, 4), (5, true, 18), (4, true, 19), (2, true, 22), (3, true,
   23), (4, true, 32)],
  [(5, true, 33), (8, true, 48), (8, true, 52), (1, true, 54), (7, false, 55), (1, false, 100), (1, false, 102),
   (2, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_92 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (6, false, 6), (1, false, 8), (2, false, 13), (2, false, 25), (2, false, 27), (2, false, 28),
   (4, false, 29), (6, false, 39), (2, false, 40), (6, false, 45), (2, false, 63), (3, false, 67), (2, false,
   73), (4, false, 74)],
  [(4, false, 75), (4, false, 92), (4, false, 110), (2, false, 115), (2, false, 116), (2, false, 124), (8, false,
   125), (12, false, 126), (4, false, 128), (2, false, 132), (2, false, 133), (2, false, 134), (2, false, 135),
   (2, false, 144), (4, true, 0)],
  [(4, true, 3), (4, true, 4), (2, true, 18), (2, true, 19), (2, true, 22), (4, true, 23), (2, true, 32), (2,
   true, 33), (4, true, 47), (4, true, 52), (2, true, 53), (2, true, 54), (6, false, 55), (4, true, 79), (4,
   false, 96)],
  [(2, true, 100), (4, false, 101), (4, false, 102), (12, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_93 : List (List (Nat × Bool × Nat)) := [
  [(10, false, 5), (6, false, 6), (1, false, 8), (2, false, 13), (2, false, 25), (6, false, 39), (6, false, 40),
   (14, false, 45), (2, false, 63), (5, false, 67), (6, false, 74), (6, false, 75), (6, false, 92), (4, false,
   110), (2, false, 115)],
  [(2, false, 116), (2, false, 123), (4, false, 124), (4, false, 128), (2, false, 132), (2, false, 133), (2,
   false, 134), (2, false, 135), (2, false, 140), (2, false, 143), (6, true, 0), (6, true, 3), (6, true, 4), (4,
   true, 18), (4, true, 19)],
  [(2, true, 22), (4, true, 23), (4, true, 32), (4, true, 33), (6, true, 48), (6, true, 52), (2, true, 53), (2,
   true, 54), (8, false, 55), (10, false, 79), (2, false, 96), (2, true, 97), (2, true, 100), (2, false, 101),
   (2, false, 102)],
  [(4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_94 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (8, false, 6), (1, false, 8), (2, false, 13), (2, false, 25), (1, false, 26), (1, false, 37),
   (3, false, 39), (2, false, 40), (1, false, 50), (1, false, 67), (4, false, 71), (2, false, 74), (2, false,
   75), (1, false, 103)],
  [(2, false, 110), (2, false, 128), (2, false, 140), (2, false, 141), (2, false, 142), (1, false, 143), (4,
   true, 0), (4, true, 3), (4, true, 4), (1, true, 18), (2, true, 19), (2, true, 22), (3, true, 23), (2, true,
   32), (1, true, 33)],
  [(1, false, 44), (3, true, 52), (1, true, 54), (2, false, 79), (1, false, 88), (1, false, 89), (1, false, 100),
   (1, false, 102), (2, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_95 : List (List (Nat × Bool × Nat)) := [
  [(10, false, 5), (8, false, 6), (1, false, 8), (2, false, 13), (2, false, 25), (2, false, 26), (2, false, 27),
   (4, false, 39), (8, false, 40), (4, false, 43), (2, false, 61), (4, false, 65), (3, false, 67), (4, false,
   71), (2, false, 74)],
  [(2, false, 75), (4, false, 92), (8, false, 110), (6, false, 121), (6, false, 122), (6, false, 123), (8, false,
   128), (4, false, 130), (4, false, 131), (2, false, 132), (6, false, 143), (4, true, 0), (4, true, 3), (4,
   true, 4), (2, true, 18)],
  [(2, false, 19), (2, true, 22), (2, true, 23), (2, false, 32), (2, true, 33), (4, true, 44), (2, false, 52),
   (4, true, 53), (2, false, 54), (6, false, 79), (4, true, 88), (4, true, 89), (8, false, 96), (4, true, 100),
   (8, false, 101)],
  [(2, false, 102), (8, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_96 : List (List (Nat × Bool × Nat)) := [
  [(10, false, 5), (2, false, 6), (1, false, 8), (2, false, 25), (4, false, 29), (4, false, 37), (10, false, 39),
   (10, false, 45), (2, false, 50), (2, false, 61), (3, false, 67), (8, false, 74), (8, false, 75), (2, false,
   110), (2, false, 113)],
  [(4, false, 118), (6, false, 119), (8, false, 128), (8, false, 140), (6, false, 141), (6, false, 142), (6,
   false, 143), (8, true, 0), (8, true, 3), (8, true, 4), (2, true, 18), (6, true, 19), (2, true, 22), (8, true,
   23), (6, true, 32)],
  [(2, true, 33), (8, true, 47), (8, true, 52), (6, false, 55), (6, false, 79), (2, false, 100), (6, true, 101),
   (4, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_97 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 5), (4, false, 6), (1, false, 8), (2, false, 25), (2, false, 37), (4, false, 39), (2, false, 40),
   (18, false, 45), (2, false, 50), (2, false, 61), (2, false, 67), (9, false, 74), (9, false, 75), (2, false,
   110), (2, false, 113)],
  [(2, false, 119), (4, false, 128), (4, false, 140), (2, false, 141), (4, false, 142), (2, false, 143), (9,
   true, 0), (9, true, 3), (6, true, 4), (5, true, 18), (4, true, 19), (2, true, 22), (4, true, 23), (4, true,
   32), (5, true, 33)],
  [(9, true, 48), (9, true, 52), (5, false, 55), (2, false, 79), (2, false, 100), (2, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_98 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (1, false, 37), (2, false, 39), (1, false, 40), (1, false, 45), (1, false, 67), (1, false, 74),
   (1, false, 75), (1, false, 92), (1, false, 118), (1, false, 119), (1, false, 122), (1, false, 123), (1, false,
   128), (1, false, 140)],
  [(1, false, 141), (1, false, 143), (1, true, 0), (1, true, 3), (1, true, 4), (1, true, 19), (1, true, 23), (1,
   true, 32), (1, true, 47), (1, true, 52), (1, false, 55), (2, false, 79), (1, true, 97), (1, true, 101), (1,
   true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_99 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (1, false, 39), (1, false, 40), (2, false, 45), (1, false, 67), (1, false, 74), (1, false, 75),
   (1, false, 92), (1, false, 118), (1, false, 119), (1, false, 121), (1, false, 122), (1, false, 123), (1,
   false, 128), (1, false, 140)],
  [(1, false, 141), (1, false, 143), (1, true, 0), (1, true, 3), (1, true, 4), (1, true, 19), (1, true, 23), (1,
   true, 32), (1, true, 48), (1, true, 52), (1, false, 55), (2, false, 79), (1, true, 97), (1, true, 101), (1,
   true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_100 : List (List (Nat × Bool × Nat)) := [
  [(16, false, 5), (16, false, 6), (1, false, 8), (1, false, 10), (4, false, 13), (4, false, 25), (12, false,
   37), (8, false, 39), (8, false, 50), (4, false, 67), (8, false, 71), (4, false, 74), (4, false, 75), (4,
   false, 91), (4, false, 110)],
  [(4, false, 119), (8, false, 128), (4, false, 131), (4, false, 132), (8, false, 140), (8, false, 141), (8,
   false, 142), (4, false, 143), (10, true, 0), (10, true, 3), (10, true, 4), (8, true, 19), (4, true, 22), (8,
   true, 23), (8, true, 32)],
  [(8, false, 44), (8, true, 52), (4, true, 54), (8, false, 79), (4, false, 88), (4, false, 89), (4, false, 100),
   (4, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_101 : List (List (Nat × Bool × Nat)) := [
  [(16, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 25), (2, false, 37), (4, false, 39),
   (10, false, 40), (8, false, 43), (2, false, 50), (6, false, 67), (4, false, 71), (2, false, 74), (2, false,
   75), (6, false, 92)],
  [(2, false, 103), (4, false, 110), (4, false, 119), (8, false, 128), (6, false, 140), (6, false, 141), (4,
   false, 143), (6, true, 0), (6, true, 3), (6, true, 4), (6, true, 19), (2, true, 22), (4, true, 23), (6, true,
   32), (6, true, 44)],
  [(4, true, 52), (2, true, 53), (4, true, 54), (12, false, 79), (2, false, 88), (2, false, 89), (2, false, 96),
   (6, true, 97), (2, false, 100), (2, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_102 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (2, false, 6), (1, false, 8), (2, false, 25), (2, false, 27), (2, false, 29), (6, false, 39),
   (8, false, 45), (1, false, 67), (6, false, 74), (6, false, 75), (2, false, 77), (4, false, 78), (2, false,
   93), (2, false, 106)],
  [(2, false, 109), (2, false, 113), (2, false, 123), (2, false, 124), (2, false, 134), (6, true, 0), (6, true,
   3), (6, true, 4), (4, true, 18), (4, true, 19), (2, true, 22), (4, true, 23), (4, true, 32), (4, true, 33),
   (6, true, 47)],
  [(6, true, 52), (4, true, 53), (2, true, 54), (6, false, 55), (2, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_103 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 5), (2, false, 6), (1, false, 8), (2, false, 25), (2, false, 37), (4, false, 39), (2, false, 40),
   (16, false, 45), (2, false, 50), (2, false, 61), (2, false, 67), (7, false, 74), (7, false, 75), (1, false,
   77), (5, false, 78)],
  [(1, false, 93), (2, false, 113), (2, false, 137), (2, false, 140), (7, true, 0), (7, true, 3), (7, true, 4),
   (5, true, 18), (5, true, 19), (2, true, 22), (4, true, 23), (5, true, 32), (5, true, 33), (7, true, 48), (7,
   true, 52)],
  [(3, true, 53), (3, true, 54), (5, false, 55), (2, false, 100), (2, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_104 : List (List (Nat × Bool × Nat)) := [
  [(10, false, 5), (2, false, 6), (1, false, 8), (2, false, 25), (2, false, 27), (2, false, 37), (14, false, 39),
   (4, false, 40), (10, false, 45), (2, false, 50), (2, false, 61), (3, false, 67), (8, false, 74), (8, false,
   75), (6, false, 78)],
  [(2, false, 113), (2, false, 123), (8, true, 0), (8, true, 3), (8, true, 4), (6, true, 18), (6, true, 19), (2,
   true, 22), (4, true, 23), (6, true, 32), (6, true, 33), (8, true, 47), (8, true, 52), (6, true, 53), (4, true,
   54)],
  [(6, false, 55), (2, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_105 : List (List (Nat × Bool × Nat)) := [
  [(10, false, 5), (2, false, 6), (1, false, 8), (2, false, 25), (2, false, 27), (4, false, 39), (4, false, 40),
   (18, false, 45), (3, false, 67), (8, false, 74), (8, false, 75), (6, false, 78), (2, false, 106), (2, false,
   109), (2, false, 113)],
  [(2, false, 122), (4, false, 123), (2, false, 133), (2, false, 135), (8, true, 0), (8, true, 3), (8, true, 4),
   (6, true, 18), (6, true, 19), (2, true, 22), (4, true, 23), (6, true, 32), (6, true, 33), (8, true, 48), (8,
   true, 52)],
  [(6, true, 53), (4, true, 54), (8, false, 55), (2, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_106 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 5), (6, false, 6), (2, false, 25), (2, false, 27), (6, false, 37), (4, false, 39), (2, false, 40),
   (2, false, 50), (1, false, 67), (6, false, 71), (11, false, 77), (13, false, 78), (2, false, 80), (11, false,
   93), (2, false, 121)],
  [(2, false, 122), (13, true, 0), (6, true, 3), (13, true, 4), (2, true, 18), (13, true, 19), (2, true, 22), (4,
   true, 23), (13, true, 32), (2, true, 33), (2, false, 44), (2, true, 52), (13, true, 53), (13, true, 54), (2,
   false, 88)],
  [(2, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_107 : List (List (Nat × Bool × Nat)) := [
  [(15, false, 5), (3, false, 6), (1, false, 25), (1, false, 27), (1, false, 29), (2, false, 39), (2, false, 40),
   (6, false, 67), (3, false, 71), (12, false, 78), (1, false, 80), (1, false, 106), (11, false, 109), (10,
   false, 123), (21, false, 124)],
  [(10, false, 132), (11, false, 133), (10, false, 135), (12, true, 0), (3, true, 3), (12, true, 4), (1, true,
   18), (12, true, 19), (1, true, 22), (2, true, 23), (12, true, 32), (1, true, 33), (1, true, 52), (12, true,
   53), (12, true, 54)],
  [(11, false, 55), (1, false, 88), (11, true, 89), (1, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_108 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 1), (18, false, 5), (10, false, 6), (1, false, 9), (2, false, 21), (6, false, 25), (4, false, 26),
   (8, false, 28), (12, false, 39), (6, false, 40), (2, false, 43), (6, false, 45), (6, false, 64), (2, false,
   65), (5, false, 66)],
  [(4, false, 109), (8, false, 110), (4, false, 111), (6, false, 122), (6, false, 123), (10, false, 128), (8,
   false, 140), (8, false, 141), (8, false, 142), (8, true, 3), (8, true, 4), (12, false, 18), (8, true, 19), (6,
   true, 22), (8, true, 23)],
  [(14, false, 31), (6, true, 32), (8, true, 47), (6, false, 52), (2, false, 53), (8, true, 54), (8, true, 55),
   (8, false, 76), (10, false, 79), (4, false, 100), (8, false, 102), (8, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_109 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 1), (36, false, 5), (18, false, 6), (3, false, 9), (2, false, 21), (12, false, 25), (12, false,
   26), (6, false, 30), (18, false, 39), (12, false, 40), (18, false, 45), (6, false, 50), (6, false, 62), (6,
   false, 65), (9, false, 66)],
  [(6, false, 109), (18, false, 110), (6, false, 111), (6, false, 113), (6, false, 125), (24, false, 126), (18,
   false, 128), (6, false, 138), (12, false, 139), (18, false, 140), (18, false, 141), (18, false, 142), (6,
   false, 143), (12, true, 3), (12, true, 4)],
  [(12, false, 18), (12, true, 19), (12, true, 22), (12, true, 23), (14, false, 31), (10, true, 32), (6, false,
   35), (12, true, 48), (6, false, 53), (6, true, 54), (12, true, 55), (12, false, 76), (12, true, 79), (12,
   false, 100), (6, false, 102)],
  [(24, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_110 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (8, false, 5), (4, false, 6), (1, false, 9), (1, false, 16), (2, false, 25), (2, false, 26),
   (2, false, 27), (6, false, 29), (2, false, 39), (2, false, 40), (2, false, 43), (4, false, 64), (2, false,
   66), (2, false, 92)],
  [(4, false, 109), (4, false, 110), (4, false, 128), (2, false, 132), (4, false, 133), (2, false, 134), (6,
   false, 143), (2, true, 3), (2, true, 4), (6, false, 18), (2, true, 19), (2, true, 22), (2, true, 23), (6,
   false, 31), (2, true, 32)],
  [(2, true, 47), (4, false, 52), (2, true, 53), (4, false, 54), (2, true, 55), (4, false, 79), (4, false, 96),
   (2, true, 98), (4, false, 101), (2, true, 102), (4, false, 117), (6, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_111 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (8, false, 5), (4, false, 6), (1, false, 7), (2, false, 25), (2, false, 26), (6, false, 39),
   (6, false, 40), (2, false, 45), (2, false, 66), (1, false, 68), (2, false, 92), (4, false, 110), (2, false,
   125), (6, false, 126)],
  [(4, false, 128), (2, false, 140), (2, false, 141), (2, false, 143), (2, true, 3), (2, true, 4), (2, true, 19),
   (2, true, 22), (2, true, 23), (2, true, 32), (2, true, 48), (2, true, 53), (2, true, 54), (2, true, 55), (2,
   false, 76)],
  [(2, true, 79), (2, false, 96), (2, true, 97), (2, true, 98), (2, false, 101), (2, false, 102), (6, false,
   120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_112 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (6, false, 5), (4, false, 6), (1, false, 9), (2, false, 25), (2, false, 26), (2, false, 39),
   (2, false, 40), (2, false, 64), (2, false, 65), (2, false, 66), (2, false, 109), (2, false, 110), (2, false,
   121), (4, false, 122)],
  [(2, false, 126), (2, false, 128), (2, false, 136), (2, false, 140), (2, false, 141), (2, false, 142), (2,
   true, 3), (2, true, 4), (4, false, 18), (2, true, 19), (2, true, 22), (2, true, 23), (4, false, 31), (2, true,
   32), (2, false, 53)],
  [(2, true, 55), (2, true, 76), (2, false, 88), (2, true, 90), (2, false, 100), (4, false, 117), (2, false,
   120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_113 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (8, false, 5), (4, false, 6), (1, false, 7), (2, false, 25), (2, false, 26), (2, false, 27),
   (2, false, 30), (2, false, 39), (2, false, 50), (4, false, 64), (2, false, 66), (1, false, 68), (2, false,
   92), (4, false, 106)],
  [(4, false, 109), (8, false, 131), (4, false, 133), (4, false, 136), (2, false, 140), (2, false, 141), (2,
   false, 143), (2, true, 3), (2, true, 4), (4, false, 18), (2, true, 19), (2, true, 22), (2, true, 23), (4,
   false, 31), (2, true, 32)],
  [(2, false, 35), (2, false, 44), (2, true, 52), (2, false, 53), (2, true, 55), (2, true, 76), (4, false, 79),
   (6, false, 88), (2, false, 89), (2, true, 90), (2, true, 96), (2, true, 97), (2, true, 98), (6, false, 100),
   (2, true, 101)],
  [(2, true, 102), (8, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_114 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (12, false, 5), (3, false, 6), (1, false, 21), (3, false, 25), (9, false, 39), (3, false, 40),
   (6, false, 45), (6, false, 64), (3, false, 66), (3, false, 109), (3, false, 110), (3, false, 111), (3, false,
   119), (6, false, 123)],
  [(6, false, 128), (6, false, 140), (6, false, 141), (6, false, 142), (6, false, 143), (6, true, 3), (6, true,
   4), (9, false, 18), (6, true, 19), (3, true, 22), (6, true, 23), (10, false, 31), (5, true, 32), (6, true,
   47), (6, false, 52)],
  [(1, true, 54), (6, true, 55), (3, false, 76), (6, false, 79), (3, false, 100), (3, true, 101), (3, true,
   102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_115 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (12, false, 5), (3, false, 6), (1, false, 21), (3, false, 25), (6, false, 39), (3, false, 40),
   (9, false, 45), (3, false, 50), (3, false, 64), (3, false, 66), (3, false, 110), (3, false, 113), (3, false,
   119), (6, false, 128)],
  [(6, false, 140), (6, false, 141), (6, false, 142), (3, false, 143), (3, true, 3), (6, true, 4), (6, false,
   18), (6, true, 19), (3, true, 22), (6, true, 23), (7, false, 31), (5, true, 32), (3, false, 35), (6, true,
   48), (3, false, 52)],
  [(3, true, 54), (6, true, 55), (3, false, 76), (6, false, 79), (3, false, 100), (3, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_116 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 1), (30, false, 5), (6, false, 6), (1, false, 7), (4, false, 25), (2, false, 27), (14, false, 39),
   (12, false, 40), (8, false, 43), (2, false, 45), (2, false, 50), (4, false, 64), (8, false, 66), (3, false,
   68), (8, false, 92)],
  [(2, false, 94), (8, false, 109), (2, false, 110), (6, false, 111), (4, false, 113), (6, false, 118), (8,
   false, 119), (12, false, 122), (10, false, 123), (2, false, 126), (10, false, 128), (2, false, 134), (10,
   false, 140), (10, false, 141), (10, false, 143)],
  [(8, true, 3), (8, true, 4), (10, false, 18), (6, true, 19), (4, true, 22), (8, true, 23), (10, false, 31), (6,
   true, 32), (2, false, 35), (8, true, 47), (4, false, 52), (4, true, 54), (8, true, 55), (14, false, 76), (16,
   false, 79)],
  [(8, true, 97), (2, true, 98), (10, false, 100), (8, true, 101), (8, true, 102), (2, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_117 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (7, false, 5), (2, false, 6), (1, false, 25), (3, false, 39), (3, false, 40), (2, false, 45),
   (2, false, 64), (2, false, 66), (1, false, 68), (2, false, 92), (2, false, 109), (1, false, 110), (1, false,
   111), (1, false, 113)],
  [(1, false, 118), (2, false, 119), (3, false, 122), (2, false, 123), (1, false, 126), (3, false, 128), (1,
   false, 134), (3, false, 140), (3, false, 141), (1, false, 142), (3, false, 143), (2, true, 3), (2, true, 4),
   (3, false, 18), (2, true, 19)],
  [(1, true, 22), (2, true, 23), (3, false, 31), (2, true, 32), (2, true, 48), (2, false, 52), (1, true, 54), (2,
   true, 55), (2, false, 76), (3, false, 79), (2, true, 97), (1, true, 98), (2, false, 100), (2, true, 101), (2,
   true, 102)],
  [(1, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_118 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (8, false, 5), (2, false, 6), (1, false, 9), (2, false, 25), (2, false, 26), (2, false, 27),
   (2, false, 39), (2, false, 50), (2, false, 64), (2, false, 65), (2, false, 66), (2, false, 72), (4, false,
   109), (2, false, 118)],
  [(2, false, 119), (4, false, 121), (8, false, 122), (4, false, 124), (2, false, 128), (4, false, 131), (4,
   false, 136), (2, false, 140), (2, false, 141), (2, false, 142), (2, true, 3), (2, true, 4), (4, false, 18),
   (2, true, 19), (2, true, 22)],
  [(2, true, 23), (4, false, 31), (2, true, 32), (2, false, 35), (2, false, 44), (2, true, 52), (2, false, 53),
   (2, true, 55), (2, true, 76), (4, false, 79), (6, false, 88), (2, false, 89), (2, true, 90), (6, false, 100),
   (2, true, 101)],
  [(2, true, 102), (8, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_119 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 1), (26, false, 5), (10, false, 6), (1, false, 7), (4, false, 25), (10, false, 27), (4, false, 29),
   (10, false, 39), (10, false, 50), (14, false, 64), (8, false, 66), (4, false, 68), (8, false, 92), (8, false,
   109), (8, false, 118)],
  [(6, false, 119), (2, false, 121), (26, false, 122), (6, false, 126), (8, false, 127), (14, false, 128), (18,
   false, 136), (8, false, 140), (8, false, 141), (4, false, 143), (8, true, 3), (8, true, 4), (14, false, 18),
   (8, true, 19), (4, true, 22)],
  [(8, true, 23), (14, false, 31), (8, true, 32), (10, false, 35), (10, false, 44), (4, true, 52), (2, false,
   53), (2, true, 54), (8, true, 55), (8, true, 76), (18, false, 79), (18, false, 88), (10, false, 89), (8, true,
   90), (2, true, 96)],
  [(8, true, 97), (18, false, 100), (8, true, 101), (8, true, 102), (26, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_120 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (4, false, 5), (4, false, 6), (1, false, 7), (2, false, 25), (2, false, 26), (4, false, 39),
   (2, false, 40), (2, false, 45), (1, false, 66), (4, false, 110), (2, false, 111), (2, false, 114), (2, false,
   115), (2, false, 116)],
  [(4, false, 128), (2, false, 140), (2, false, 141), (4, false, 142), (2, true, 3), (2, true, 4), (2, false,
   18), (2, true, 19), (2, true, 22), (2, true, 23), (2, false, 31), (2, true, 32), (2, true, 47), (2, true, 54),
   (2, true, 55)],
  [(2, false, 76), (2, false, 79), (2, false, 101), (2, false, 102), (4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_121 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 1), (36, false, 5), (18, false, 6), (3, false, 9), (2, false, 21), (12, false, 25), (12, false,
   26), (18, false, 39), (12, false, 40), (18, false, 45), (6, false, 50), (6, false, 65), (9, false, 66), (6,
   false, 109), (12, false, 110)],
  [(6, false, 111), (6, false, 113), (12, false, 128), (6, false, 135), (12, false, 140), (12, false, 141), (12,
   false, 142), (12, true, 3), (12, true, 4), (12, false, 18), (12, true, 19), (12, true, 22), (12, true, 23),
   (14, false, 31), (10, true, 32)],
  [(6, false, 35), (12, true, 48), (2, true, 52), (6, false, 53), (12, true, 54), (12, true, 55), (16, false,
   76), (14, false, 79), (12, false, 100), (12, false, 102), (12, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_122 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (8, false, 5), (4, false, 6), (1, false, 9), (1, false, 16), (2, false, 25), (2, false, 26),
   (2, false, 27), (4, false, 39), (4, false, 40), (2, false, 43), (2, false, 66), (2, false, 92), (2, false,
   109), (4, false, 110)],
  [(2, false, 111), (2, false, 115), (4, false, 122), (6, false, 123), (6, false, 124), (4, false, 128), (2,
   false, 129), (2, false, 134), (2, false, 135), (2, true, 3), (2, true, 4), (4, false, 18), (2, true, 19), (2,
   true, 22), (2, true, 23)],
  [(4, false, 31), (2, true, 32), (2, true, 47), (2, false, 52), (2, true, 53), (2, true, 54), (2, true, 55), (8,
   false, 76), (4, false, 79), (4, false, 96), (2, true, 98), (4, false, 101), (4, false, 102), (6, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_123 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (8, false, 5), (4, false, 6), (1, false, 7), (2, false, 25), (2, false, 26), (2, false, 29),
   (4, false, 39), (4, false, 40), (2, false, 45), (2, false, 66), (1, false, 68), (2, false, 92), (2, false,
   109), (4, false, 110)],
  [(2, false, 111), (2, false, 115), (2, false, 123), (2, false, 124), (4, false, 128), (2, false, 129), (2,
   false, 132), (2, false, 134), (2, false, 135), (2, false, 140), (2, false, 141), (2, false, 143), (2, true,
   3), (2, true, 4), (2, false, 18)],
  [(2, true, 19), (2, true, 22), (2, true, 23), (2, false, 31), (2, true, 32), (2, true, 48), (2, false, 52), (2,
   true, 53), (2, true, 54), (2, true, 55), (4, false, 76), (4, false, 79), (2, false, 96), (2, true, 97), (2,
   true, 98)],
  [(2, false, 101), (2, false, 102), (4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_124 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (6, false, 5), (4, false, 6), (1, false, 9), (2, false, 25), (2, false, 26), (1, false, 27),
   (3, false, 30), (3, false, 39), (1, false, 40), (2, false, 50), (2, false, 62), (2, false, 65), (2, false,
   66), (1, false, 109)],
  [(4, false, 110), (1, false, 111), (4, false, 126), (4, false, 128), (3, false, 135), (2, false, 139), (4,
   false, 140), (4, false, 141), (4, false, 142), (2, true, 3), (2, true, 4), (3, false, 18), (2, true, 19), (2,
   true, 22), (2, true, 23)],
  [(3, false, 31), (2, true, 32), (2, false, 35), (2, false, 44), (2, true, 52), (2, false, 53), (2, true, 54),
   (2, true, 55), (3, false, 76), (2, true, 79), (2, false, 88), (2, false, 89), (2, false, 90), (3, false, 100),
   (4, false, 102)],
  [(4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_125 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (8, false, 5), (4, false, 6), (1, false, 9), (1, false, 16), (2, false, 25), (2, false, 26),
   (2, false, 27), (4, false, 39), (4, false, 40), (2, false, 66), (2, false, 92), (2, false, 109), (4, false,
   110), (2, false, 111)],
  [(2, false, 115), (6, false, 123), (2, false, 125), (6, false, 126), (2, false, 128), (2, false, 132), (4,
   false, 135), (2, false, 139), (2, false, 144), (2, true, 3), (2, true, 4), (4, false, 18), (2, true, 19), (2,
   true, 22), (2, true, 23)],
  [(4, false, 31), (2, true, 32), (2, false, 52), (2, true, 53), (2, true, 54), (2, true, 55), (8, false, 76),
   (2, true, 79), (2, true, 88), (2, true, 89), (4, false, 96), (2, true, 98), (4, false, 101), (4, false, 102),
   (6, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_126 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (12, false, 5), (3, false, 6), (1, false, 21), (3, false, 25), (9, false, 39), (3, false, 40),
   (3, false, 43), (6, false, 45), (3, false, 50), (3, false, 64), (3, false, 66), (3, false, 105), (3, false,
   110), (3, false, 111)],
  [(3, false, 115), (3, false, 119), (3, false, 126), (6, false, 128), (6, false, 140), (6, false, 141), (6,
   false, 142), (3, false, 143), (6, true, 3), (6, true, 4), (6, false, 18), (6, true, 19), (3, true, 22), (6,
   true, 23), (7, false, 31)],
  [(5, true, 32), (3, false, 35), (6, true, 47), (3, false, 52), (3, true, 54), (6, true, 55), (3, false, 76),
   (3, false, 79), (3, false, 100), (3, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_127 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (12, false, 5), (3, false, 6), (1, false, 21), (3, false, 25), (6, false, 39), (3, false, 40),
   (9, false, 45), (3, false, 50), (3, false, 64), (3, false, 66), (3, false, 110), (3, false, 113), (3, false,
   119), (3, false, 126)],
  [(6, false, 128), (6, false, 140), (6, false, 141), (6, false, 142), (3, false, 143), (3, true, 3), (6, true,
   4), (6, false, 18), (6, true, 19), (3, true, 22), (6, true, 23), (7, false, 31), (5, true, 32), (3, false,
   35), (6, true, 48)],
  [(3, false, 52), (3, true, 54), (6, true, 55), (3, false, 76), (3, false, 79), (3, false, 100), (3, true,
   101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_128 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 1), (2, false, 5), (2, false, 39), (1, false, 40), (1, false, 45), (1, false, 64), (1, false, 66),
   (1, false, 92), (1, false, 111), (1, false, 115), (1, false, 116), (1, false, 118), (1, false, 119), (2,
   false, 121), (1, false, 123)],
  [(1, false, 128), (1, false, 140), (1, false, 141), (1, false, 143), (1, true, 3), (1, true, 4), (2, false,
   18), (1, true, 19), (1, true, 23), (2, false, 31), (1, true, 32), (1, true, 47), (1, false, 52), (1, true,
   55), (2, false, 79)],
  [(1, true, 97), (1, true, 101), (1, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_129 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (18, false, 5), (6, false, 6), (2, false, 25), (2, false, 27), (12, false, 39), (12, false,
   40), (6, false, 45), (6, false, 66), (3, false, 68), (6, false, 92), (6, false, 110), (6, false, 111), (6,
   false, 115), (6, false, 119)],
  [(12, false, 123), (6, false, 126), (12, false, 128), (6, false, 129), (2, false, 135), (6, false, 140), (6,
   false, 141), (6, false, 143), (6, true, 3), (6, true, 4), (6, false, 18), (6, true, 19), (2, true, 22), (6,
   true, 23), (6, false, 31)],
  [(6, true, 32), (6, true, 48), (6, false, 52), (6, true, 53), (6, true, 54), (6, true, 55), (18, false, 76),
   (6, false, 79), (6, false, 96), (6, true, 97)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_130 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (10, false, 5), (4, false, 6), (1, false, 9), (1, false, 14), (2, false, 25), (2, false, 27),
   (5, false, 39), (5, false, 50), (2, false, 65), (3, false, 66), (1, false, 109), (1, false, 111), (1, false,
   118), (4, false, 119)],
  [(3, false, 126), (4, false, 128), (4, false, 140), (4, false, 141), (4, false, 142), (4, true, 3), (4, true,
   4), (5, false, 18), (4, true, 19), (2, true, 22), (4, true, 23), (5, false, 31), (4, true, 32), (5, false,
   35), (5, false, 44)],
  [(3, true, 52), (2, false, 53), (3, true, 54), (4, true, 55), (4, false, 76), (3, false, 79), (5, false, 88),
   (5, false, 89), (5, false, 90), (6, false, 100), (4, true, 101), (1, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_131 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (18, false, 5), (6, false, 6), (2, false, 25), (8, false, 27), (6, false, 30), (12, false, 39),
   (12, false, 50), (6, false, 66), (3, false, 68), (6, false, 92), (6, false, 111), (6, false, 115), (2, false,
   118), (6, false, 119)],
  [(6, false, 123), (6, false, 128), (6, false, 140), (6, false, 141), (2, false, 143), (6, true, 3), (6, true,
   4), (6, false, 18), (6, true, 19), (2, true, 22), (6, true, 23), (6, false, 31), (6, true, 32), (12, false,
   35), (12, false, 44)],
  [(6, true, 52), (6, true, 54), (6, true, 55), (12, false, 76), (12, false, 79), (6, false, 88), (12, false,
   89), (12, false, 90), (6, true, 97), (4, true, 98), (12, false, 100), (6, true, 101), (2, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_132 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (12, false, 5), (6, false, 6), (3, false, 14), (2, false, 25), (2, false, 27), (6, false, 29),
   (6, false, 39), (6, false, 40), (6, false, 43), (3, false, 66), (6, false, 78), (6, true, 3), (6, true, 4),
   (6, false, 18)],
  [(6, true, 19), (2, true, 22), (6, true, 23), (6, false, 31), (6, true, 32), (6, true, 47), (6, false, 52), (6,
   true, 53), (6, true, 54), (6, true, 55), (6, false, 76), (2, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_133 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (5, false, 5), (2, false, 6), (1, false, 14), (1, false, 25), (1, false, 29), (2, false, 39),
   (2, false, 40), (2, false, 45), (1, false, 66), (2, false, 78), (1, false, 109), (1, false, 113), (1, false,
   122), (1, false, 130)],
  [(1, false, 134), (1, false, 137), (1, false, 140), (1, false, 141), (1, false, 142), (2, true, 3), (2, true,
   4), (2, false, 18), (2, true, 19), (1, true, 22), (2, true, 23), (2, false, 31), (2, true, 32), (2, true, 48),
   (2, false, 52)],
  [(1, true, 53), (2, true, 54), (2, true, 55), (2, false, 76), (1, false, 100), (1, true, 101), (1, true, 102),
   (1, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_134 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (10, false, 5), (4, false, 6), (1, false, 9), (2, false, 25), (2, false, 29), (4, false, 39),
   (4, false, 40), (4, false, 43), (2, false, 64), (2, false, 66), (1, false, 68), (4, false, 78), (2, false,
   109), (2, false, 110)],
  [(2, false, 113), (2, false, 126), (2, false, 127), (2, false, 128), (2, false, 134), (4, false, 140), (2,
   false, 141), (4, false, 143), (4, true, 3), (4, true, 4), (4, false, 18), (4, true, 19), (2, true, 22), (4,
   true, 23), (4, false, 31)],
  [(4, true, 32), (4, true, 47), (2, false, 52), (2, true, 53), (4, true, 55), (2, false, 76), (2, true, 96), (4,
   true, 97), (2, true, 98), (2, false, 100), (2, true, 101), (2, true, 102), (2, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_135 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (10, false, 5), (4, false, 6), (1, false, 9), (2, false, 25), (4, false, 39), (4, false, 40),
   (4, false, 45), (2, false, 64), (2, false, 66), (1, false, 68), (4, false, 78), (2, false, 109), (2, false,
   113), (2, false, 123)],
  [(2, false, 134), (2, false, 140), (4, true, 3), (4, true, 4), (4, false, 18), (4, true, 19), (2, true, 22),
   (4, true, 23), (4, false, 31), (4, true, 32), (4, true, 48), (2, false, 52), (2, true, 53), (2, true, 54), (4,
   true, 55)],
  [(4, false, 76), (2, true, 96), (2, true, 97), (2, true, 98), (2, false, 100), (2, true, 101), (2, true, 102),
   (2, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_136 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (10, false, 5), (4, false, 6), (1, false, 9), (1, false, 14), (2, false, 25), (2, false, 27),
   (4, false, 30), (4, false, 39), (4, false, 50), (4, false, 61), (2, false, 66), (4, false, 78), (2, false,
   109), (2, false, 113)],
  [(6, false, 121), (8, false, 122), (8, false, 136), (4, false, 137), (4, false, 140), (2, false, 141), (2,
   false, 142), (4, true, 3), (4, true, 4), (4, false, 18), (4, true, 19), (2, true, 22), (4, true, 23), (4,
   false, 31), (4, true, 32)],
  [(4, false, 35), (4, false, 44), (2, true, 52), (2, true, 54), (4, true, 55), (4, true, 76), (4, false, 88),
   (2, false, 89), (4, true, 90), (6, false, 100), (4, true, 101), (8, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_137 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (12, false, 5), (6, false, 6), (3, false, 14), (2, false, 25), (2, false, 27), (6, false, 30),
   (4, false, 39), (4, false, 50), (4, false, 64), (3, false, 66), (6, false, 78), (4, false, 109), (10, false,
   121), (10, false, 131)],
  [(8, false, 136), (6, false, 140), (6, false, 141), (2, false, 143), (4, false, 144), (6, true, 3), (6, true,
   4), (8, false, 18), (6, true, 19), (2, true, 22), (4, true, 23), (8, false, 31), (6, true, 32), (4, false,
   35), (4, false, 44)],
  [(2, false, 52), (4, true, 54), (6, true, 55), (6, true, 76), (8, false, 88), (4, false, 89), (6, true, 90),
   (6, true, 96), (6, true, 97), (6, true, 98), (8, false, 100), (6, true, 101), (4, true, 102), (14, false,
   117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_138 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 1), (14, false, 5), (4, false, 6), (1, false, 9), (1, false, 14), (2, false, 25), (2, false, 27),
   (12, false, 39), (8, false, 40), (4, false, 43), (4, false, 45), (4, false, 66), (8, false, 78), (2, false,
   105), (2, false, 106)],
  [(6, false, 111), (8, false, 115), (2, false, 116), (8, false, 123), (4, false, 129), (2, false, 134), (2,
   false, 135), (8, true, 3), (8, true, 4), (8, false, 18), (8, true, 19), (2, true, 22), (6, true, 23), (8,
   false, 31), (8, true, 32)],
  [(8, true, 47), (6, false, 52), (8, true, 53), (8, true, 54), (8, true, 55), (14, false, 76)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_139 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (12, false, 5), (4, false, 6), (1, false, 9), (2, false, 25), (2, false, 27), (8, false, 39),
   (6, false, 40), (8, false, 45), (2, false, 50), (3, false, 66), (1, false, 68), (6, false, 78), (2, false,
   105), (4, false, 111)],
  [(4, false, 115), (4, false, 123), (2, false, 129), (6, true, 3), (6, true, 4), (4, false, 18), (6, true, 19),
   (2, true, 22), (4, true, 23), (4, false, 31), (6, true, 32), (2, false, 35), (6, true, 48), (2, false, 52),
   (6, true, 53)],
  [(4, true, 54), (6, true, 55), (10, false, 76), (2, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_140 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 1), (14, false, 5), (4, false, 6), (1, false, 9), (1, false, 14), (2, false, 25), (2, false, 27),
   (12, false, 39), (8, false, 40), (4, false, 43), (4, false, 45), (4, false, 66), (8, false, 78), (2, false,
   105), (2, false, 106)],
  [(6, false, 111), (8, false, 115), (2, false, 116), (8, false, 123), (4, false, 129), (2, false, 133), (2,
   false, 134), (2, false, 135), (8, true, 3), (8, true, 4), (8, false, 18), (8, true, 19), (2, true, 22), (6,
   true, 23), (8, false, 31)],
  [(8, true, 32), (8, true, 47), (6, false, 52), (8, true, 53), (6, true, 54), (8, true, 55), (14, false, 76)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_141 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (12, false, 5), (4, false, 6), (2, false, 25), (2, false, 27), (8, false, 39), (6, false, 40),
   (8, false, 45), (2, false, 50), (2, false, 64), (3, false, 66), (2, false, 68), (6, false, 78), (2, false,
   105), (4, false, 111)],
  [(4, false, 115), (4, false, 123), (2, false, 129), (6, true, 3), (6, true, 4), (4, false, 18), (6, true, 19),
   (2, true, 22), (4, true, 23), (4, false, 31), (6, true, 32), (2, false, 35), (6, true, 48), (4, false, 52),
   (6, true, 53)],
  [(6, true, 54), (6, true, 55), (8, false, 76), (2, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_142 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (12, false, 5), (6, false, 6), (1, false, 14), (2, false, 25), (8, false, 27), (6, false, 30),
   (8, false, 39), (8, false, 50), (3, false, 66), (2, false, 68), (6, false, 78), (4, false, 111), (4, false,
   115), (2, false, 122)],
  [(6, false, 123), (6, true, 3), (6, true, 4), (4, false, 18), (6, true, 19), (2, true, 22), (4, true, 23), (4,
   false, 31), (6, true, 32), (8, false, 35), (8, false, 44), (2, true, 52), (6, true, 53), (6, true, 54), (6,
   true, 55)],
  [(10, false, 76), (4, false, 88), (8, false, 89), (8, false, 90), (8, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_143 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (12, false, 5), (6, false, 6), (1, false, 9), (2, false, 25), (8, false, 39), (8, false, 50),
   (3, false, 66), (2, false, 68), (6, false, 78), (4, false, 110), (4, false, 111), (4, false, 115), (4, false,
   123), (4, false, 126)],
  [(4, false, 127), (8, false, 128), (4, false, 132), (6, false, 133), (6, false, 140), (4, false, 141), (2,
   false, 143), (6, true, 3), (6, true, 4), (4, false, 18), (6, true, 19), (2, true, 22), (4, true, 23), (4,
   false, 31), (6, true, 32)],
  [(8, false, 35), (8, false, 44), (2, false, 52), (4, true, 53), (6, true, 54), (6, true, 55), (10, false, 76),
   (2, true, 88), (2, false, 89), (2, false, 90), (2, true, 96), (6, true, 97), (2, true, 98), (2, false, 100),
   (2, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_144 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (6, false, 5), (4, false, 6), (1, false, 7), (2, false, 25), (6, false, 39), (2, false, 40),
   (4, false, 45), (6, false, 64), (2, false, 66), (4, false, 74), (4, false, 75), (2, false, 110), (2, false,
   121), (2, false, 122)],
  [(2, false, 123), (2, false, 126), (2, false, 128), (2, false, 140), (2, false, 141), (2, false, 142), (2,
   false, 143), (4, true, 3), (4, true, 4), (6, false, 18), (4, true, 19), (2, true, 22), (4, true, 23), (6,
   false, 31), (4, true, 32)],
  [(4, true, 47), (2, false, 52), (4, true, 55), (2, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_145 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (4, false, 5), (4, false, 6), (1, false, 7), (2, false, 25), (2, false, 26), (2, false, 28),
   (2, false, 39), (2, false, 40), (4, false, 45), (2, false, 64), (1, false, 66), (2, false, 74), (2, false,
   75), (4, false, 110)],
  [(2, false, 114), (2, false, 125), (6, false, 126), (4, false, 128), (2, false, 138), (4, false, 139), (2,
   false, 140), (2, false, 141), (4, false, 142), (2, true, 3), (2, true, 4), (2, false, 18), (2, true, 19), (2,
   true, 22), (2, true, 23)],
  [(2, false, 31), (2, true, 32), (2, true, 48), (2, true, 54), (2, true, 55), (2, true, 79), (2, false, 101),
   (4, false, 102), (6, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_146 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (4, false, 5), (3, false, 6), (1, false, 25), (1, false, 27), (2, false, 28), (1, false, 29),
   (4, false, 39), (2, false, 40), (2, false, 45), (1, false, 61), (3, false, 64), (2, false, 66), (1, false,
   73), (1, false, 74)],
  [(2, false, 92), (3, false, 110), (1, false, 111), (2, false, 115), (2, false, 116), (3, false, 121), (2,
   false, 122), (2, false, 123), (3, false, 125), (6, false, 126), (1, false, 128), (1, false, 130), (1, false,
   131), (2, false, 132), (1, false, 134)],
  [(2, true, 3), (2, true, 4), (4, false, 18), (2, true, 19), (1, true, 22), (2, true, 23), (4, false, 31), (2,
   true, 32), (2, true, 47), (3, false, 52), (2, true, 53), (2, true, 54), (2, true, 55), (2, true, 79), (3,
   false, 96)],
  [(2, true, 98), (2, true, 100), (3, false, 101), (3, false, 102), (6, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_147 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (10, false, 5), (4, false, 6), (1, false, 7), (2, false, 25), (5, false, 39), (5, false, 40),
   (8, false, 45), (6, false, 64), (4, false, 66), (4, false, 74), (4, false, 75), (4, false, 92), (1, false,
   109), (1, false, 110)],
  [(1, false, 111), (3, false, 121), (3, false, 123), (2, false, 140), (2, false, 141), (2, false, 143), (4,
   true, 3), (4, true, 4), (7, false, 18), (4, true, 19), (2, true, 22), (4, true, 23), (7, false, 31), (4, true,
   32), (4, true, 48)],
  [(2, false, 52), (1, false, 53), (1, false, 54), (4, true, 55), (6, false, 79), (1, true, 96), (2, true, 97),
   (2, true, 98), (1, false, 100), (1, true, 101), (1, true, 102), (1, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_148 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (12, false, 5), (12, false, 6), (4, false, 25), (2, false, 26), (2, false, 27), (6, false, 39),
   (2, false, 40), (4, false, 50), (6, false, 64), (3, false, 66), (3, false, 68), (2, false, 110), (2, false,
   128), (2, false, 140)],
  [(2, false, 141), (2, false, 142), (6, true, 3), (6, true, 4), (6, false, 18), (6, true, 19), (4, true, 22),
   (6, true, 23), (6, false, 31), (6, true, 32), (4, false, 35), (4, false, 44), (2, false, 52), (2, true, 54),
   (6, true, 55)],
  [(4, false, 88), (4, false, 89), (4, false, 90), (4, false, 100), (2, false, 102), (2, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_149 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (18, false, 5), (12, false, 6), (4, false, 25), (2, false, 26), (2, false, 27), (12, false,
   39), (8, false, 40), (4, false, 50), (6, false, 64), (6, false, 66), (3, false, 68), (6, false, 92), (2,
   false, 107), (4, false, 110)],
  [(4, false, 126), (6, false, 128), (4, false, 140), (4, false, 141), (2, false, 143), (6, true, 3), (6, true,
   4), (6, false, 18), (6, true, 19), (4, true, 22), (6, true, 23), (6, false, 31), (6, true, 32), (4, false,
   35), (4, false, 44)],
  [(2, false, 52), (2, true, 54), (6, true, 55), (4, false, 79), (4, false, 88), (4, false, 89), (4, false, 90),
   (6, true, 97), (4, true, 98), (4, false, 100), (2, false, 102), (2, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_150 : List (List (Nat × Bool × Nat)) := [
  [(22, false, 1), (28, false, 5), (8, false, 6), (1, false, 7), (1, false, 9), (4, false, 25), (24, false, 39),
   (4, false, 40), (2, false, 43), (20, false, 45), (4, false, 62), (38, false, 64), (2, false, 65), (12, false,
   66), (20, false, 74)],
  [(20, false, 75), (2, false, 109), (4, false, 110), (2, false, 111), (12, false, 118), (16, false, 119), (20,
   false, 121), (20, false, 122), (20, false, 123), (20, false, 128), (20, false, 140), (20, false, 141), (16,
   false, 142), (20, false, 143), (22, true, 3)],
  [(22, true, 4), (42, false, 18), (22, true, 19), (4, true, 22), (22, true, 23), (42, false, 31), (22, true,
   32), (22, true, 47), (18, false, 52), (2, false, 53), (2, false, 54), (22, true, 55), (20, false, 79), (2,
   false, 100), (16, true, 101)],
  [(16, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_151 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (8, false, 5), (4, false, 6), (2, false, 25), (4, false, 39), (2, false, 40), (12, false, 45),
   (2, false, 50), (2, false, 61), (10, false, 64), (3, false, 66), (6, false, 74), (6, false, 75), (2, false,
   108), (2, false, 110)],
  [(2, false, 113), (2, false, 119), (4, false, 140), (6, false, 141), (4, false, 142), (2, false, 143), (6,
   true, 3), (6, true, 4), (8, false, 18), (6, true, 19), (2, true, 22), (4, true, 23), (8, false, 31), (6, true,
   32), (2, false, 35)],
  [(6, true, 48), (4, false, 52), (2, true, 54), (6, true, 55), (2, false, 79), (2, false, 100), (2, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_152 : List (List (Nat × Bool × Nat)) := [
  [(18, false, 1), (42, false, 5), (6, false, 6), (2, false, 7), (8, false, 25), (30, false, 39), (12, false,
   40), (18, false, 45), (32, false, 64), (18, false, 66), (1, false, 68), (16, false, 74), (16, false, 75), (18,
   false, 92), (12, false, 109)],
  [(4, false, 110), (12, false, 111), (4, false, 112), (18, false, 118), (14, false, 119), (26, false, 121), (26,
   false, 122), (26, false, 123), (4, false, 127), (18, false, 128), (22, false, 140), (22, false, 141), (4,
   false, 142), (22, false, 143), (18, true, 3)],
  [(18, true, 4), (42, false, 18), (18, true, 19), (4, true, 22), (18, true, 23), (4, false, 24), (42, false,
   31), (18, true, 32), (18, true, 47), (16, false, 52), (8, false, 53), (8, false, 54), (18, true, 55), (40,
   false, 79), (8, true, 96)],
  [(18, true, 97), (4, true, 98), (12, false, 100), (18, true, 101), (18, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_153 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 1), (2, false, 5), (1, false, 39), (1, false, 40), (2, false, 45), (2, false, 64), (1, false, 66),
   (1, false, 74), (1, false, 75), (1, false, 92), (1, false, 118), (1, false, 119), (1, false, 121), (1, false,
   123), (1, false, 128)],
  [(1, false, 140), (1, false, 141), (1, false, 143), (1, true, 3), (1, true, 4), (2, false, 18), (1, true, 19),
   (1, true, 23), (2, false, 31), (1, true, 32), (1, true, 48), (1, false, 52), (1, true, 55), (2, false, 79),
   (1, true, 97)],
  [(1, true, 101), (1, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_154 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (12, false, 5), (6, false, 6), (2, false, 25), (2, false, 27), (6, false, 39), (6, false, 50),
   (6, false, 64), (3, false, 66), (3, false, 68), (2, false, 118), (6, false, 119), (4, false, 126), (6, false,
   128), (6, false, 140)],
  [(6, false, 141), (6, false, 142), (6, true, 3), (6, true, 4), (6, false, 18), (6, true, 19), (2, true, 22),
   (6, true, 23), (6, false, 31), (6, true, 32), (6, false, 35), (6, false, 44), (6, true, 54), (6, true, 55),
   (2, false, 79)],
  [(6, false, 88), (6, false, 89), (6, false, 90), (6, false, 100), (6, true, 101), (2, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_155 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (18, false, 5), (6, false, 6), (2, false, 25), (7, false, 29), (9, false, 39), (7, false, 40),
   (2, false, 50), (6, false, 64), (6, false, 66), (3, false, 68), (6, false, 92), (3, false, 109), (1, false,
   110), (3, false, 111)],
  [(5, false, 118), (6, false, 119), (7, false, 128), (6, false, 140), (6, false, 141), (6, false, 143), (6,
   true, 3), (6, true, 4), (9, false, 18), (6, true, 19), (2, true, 22), (6, true, 23), (9, false, 31), (6, true,
   32), (2, false, 35)],
  [(2, false, 44), (4, false, 52), (1, true, 53), (1, true, 54), (6, true, 55), (12, false, 79), (2, false, 88),
   (2, false, 89), (2, false, 90), (1, false, 96), (6, true, 97), (5, false, 100), (5, true, 101), (5, true,
   102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_156 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (7, false, 5), (2, false, 6), (1, false, 25), (5, false, 29), (7, false, 39), (1, false, 40),
   (6, false, 45), (1, false, 60), (1, false, 61), (11, false, 64), (3, false, 66), (6, false, 74), (5, false,
   75), (1, false, 110)],
  [(4, false, 119), (3, false, 125), (4, false, 126), (3, false, 128), (5, false, 140), (5, false, 141), (5,
   false, 142), (5, false, 143), (6, true, 3), (6, true, 4), (11, false, 18), (6, true, 19), (1, true, 22), (6,
   true, 23), (11, false, 31)],
  [(6, true, 32), (6, true, 47), (6, false, 52), (6, true, 55), (4, true, 101), (4, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_157 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (12, false, 5), (6, false, 6), (1, false, 14), (2, false, 25), (4, false, 29), (6, false, 39),
   (6, false, 40), (6, false, 45), (4, false, 64), (3, false, 66), (2, false, 68), (6, false, 78), (2, false,
   137), (2, false, 140)],
  [(2, false, 141), (2, false, 142), (2, false, 143), (2, false, 144), (6, true, 3), (6, true, 4), (6, false,
   18), (6, true, 19), (2, true, 22), (6, true, 23), (6, false, 31), (6, true, 32), (6, true, 48), (6, false,
   52), (4, true, 53)],
  [(4, true, 54), (6, true, 55), (2, true, 101), (2, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_158 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (7, false, 5), (2, false, 6), (1, false, 25), (4, false, 29), (2, false, 30), (6, false, 39),
   (6, false, 45), (12, false, 64), (3, false, 66), (6, false, 74), (6, false, 75), (5, false, 78), (1, false,
   106), (1, false, 109)],
  [(1, false, 113), (1, false, 114), (1, false, 123), (2, false, 125), (2, false, 126), (2, false, 127), (1,
   false, 134), (1, false, 139), (5, false, 140), (5, false, 141), (4, false, 143), (6, true, 3), (6, true, 4),
   (12, false, 18), (6, true, 19)],
  [(1, true, 22), (6, true, 23), (12, false, 31), (6, true, 32), (6, true, 47), (6, false, 52), (1, false, 53),
   (6, true, 55), (6, true, 96), (6, true, 97), (6, true, 98), (1, false, 100), (5, true, 101), (4, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_159 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (8, false, 5), (4, false, 6), (2, false, 25), (4, false, 39), (2, false, 40), (12, false, 45),
   (2, false, 50), (2, false, 61), (10, false, 64), (3, false, 66), (6, false, 74), (6, false, 75), (6, false,
   78), (2, false, 113)],
  [(4, false, 114), (2, false, 139), (2, false, 140), (2, false, 141), (6, true, 3), (6, true, 4), (8, false,
   18), (6, true, 19), (2, true, 22), (4, true, 23), (8, false, 31), (6, true, 32), (2, false, 35), (6, true,
   48), (4, false, 52)],
  [(2, true, 54), (6, true, 55), (6, true, 96), (6, true, 97), (6, true, 98), (2, false, 100), (2, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_160 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (12, false, 5), (6, false, 6), (2, false, 25), (6, false, 39), (6, false, 50), (6, false, 64),
   (3, false, 66), (3, false, 68), (6, false, 119), (6, false, 126), (6, false, 128), (6, false, 139), (6, false,
   140), (6, false, 141)],
  [(6, false, 142), (2, false, 143), (2, false, 144), (6, true, 3), (6, true, 4), (6, false, 18), (6, true, 19),
   (2, true, 22), (6, true, 23), (6, false, 31), (6, true, 32), (6, false, 35), (6, false, 44), (4, true, 54),
   (6, true, 55)],
  [(6, false, 88), (6, false, 89), (6, false, 90), (6, false, 100), (6, true, 101), (2, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_161 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (12, false, 5), (6, false, 6), (1, false, 14), (2, false, 25), (6, false, 30), (6, false, 39),
   (6, false, 50), (4, false, 64), (3, false, 66), (2, false, 68), (6, false, 78), (6, false, 140), (6, false,
   141), (2, false, 143)],
  [(2, false, 144), (6, true, 3), (6, true, 4), (6, false, 18), (6, true, 19), (2, true, 22), (6, true, 23), (6,
   false, 31), (6, true, 32), (6, false, 35), (6, false, 44), (4, true, 54), (6, true, 55), (6, false, 88), (6,
   false, 89)],
  [(6, false, 90), (6, true, 96), (6, true, 97), (6, true, 98), (6, false, 100), (6, true, 101), (2, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_162 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (6, false, 5), (4, false, 6), (1, false, 7), (1, false, 14), (2, false, 25), (4, false, 39),
   (2, false, 40), (2, false, 43), (2, false, 45), (2, false, 110), (6, false, 121), (6, false, 122), (2, false,
   123), (4, false, 125)],
  [(6, false, 126), (4, false, 130), (4, false, 131), (6, false, 136), (4, false, 138), (4, false, 139), (2,
   false, 140), (4, false, 144), (4, true, 3), (2, true, 4), (2, false, 18), (2, true, 22), (4, true, 23), (2,
   false, 33), (4, true, 47)],
  [(2, false, 52), (4, true, 55), (4, true, 76), (4, true, 79), (2, false, 102), (4, false, 117), (6, false,
   120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_163 : List (List (Nat × Bool × Nat)) := [
  [(3, false, 1), (6, false, 5), (3, false, 6), (1, false, 14), (2, false, 25), (1, false, 26), (5, false, 37),
   (3, false, 39), (2, false, 40), (4, false, 45), (1, false, 50), (1, false, 66), (2, false, 110), (1, false,
   113), (6, false, 121)],
  [(6, false, 122), (3, false, 125), (5, false, 126), (2, false, 128), (6, false, 130), (6, false, 131), (6,
   false, 136), (3, false, 138), (3, false, 139), (2, false, 140), (2, false, 141), (2, false, 142), (1, false,
   143), (4, false, 144), (3, true, 3)],
  [(1, true, 4), (2, false, 18), (1, true, 19), (2, true, 22), (3, true, 23), (1, true, 32), (2, false, 33), (3,
   true, 48), (2, false, 52), (1, true, 54), (3, true, 55), (3, true, 76), (3, true, 79), (1, false, 100), (1,
   false, 102)],
  [(6, false, 117), (5, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_164 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (6, false, 5), (4, false, 6), (2, false, 25), (2, false, 26), (2, false, 27), (2, false, 29),
   (6, false, 39), (4, false, 40), (2, false, 45), (2, false, 65), (2, false, 66), (1, false, 70), (2, false,
   92), (4, false, 110)],
  [(2, false, 125), (6, false, 126), (4, false, 128), (2, false, 138), (2, false, 143), (4, false, 144), (2,
   true, 3), (2, true, 4), (2, true, 18), (2, true, 22), (2, true, 23), (2, true, 33), (2, true, 47), (2, true,
   52), (2, true, 53)],
  [(2, false, 55), (2, true, 76), (2, true, 79), (4, false, 96), (4, false, 101), (2, false, 102), (6, false,
   120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_165 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (14, false, 5), (8, false, 6), (1, false, 7), (4, false, 25), (4, false, 26), (4, false, 27),
   (8, false, 29), (6, false, 39), (6, false, 40), (6, false, 45), (4, false, 61), (4, false, 65), (4, false,
   66), (2, false, 70)],
  [(4, false, 92), (4, false, 109), (8, false, 110), (4, false, 122), (4, false, 124), (2, false, 125), (10,
   false, 126), (8, false, 128), (4, false, 130), (4, false, 132), (4, false, 134), (6, false, 143), (10, false,
   144), (4, true, 3), (4, true, 4)],
  [(2, true, 18), (4, true, 22), (4, true, 23), (2, true, 33), (4, true, 48), (4, true, 53), (2, false, 54), (4,
   false, 55), (4, true, 76), (4, true, 79), (8, false, 96), (8, false, 101), (4, false, 117), (10, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_166 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (6, false, 5), (4, false, 6), (1, false, 9), (2, false, 25), (2, false, 26), (4, false, 28),
   (2, false, 30), (2, false, 39), (2, false, 40), (2, false, 65), (2, false, 66), (2, false, 109), (4, false,
   110), (2, false, 121)],
  [(4, false, 122), (2, false, 124), (4, false, 126), (4, false, 128), (2, false, 131), (2, false, 138), (2,
   false, 139), (4, false, 140), (4, false, 141), (4, false, 142), (2, true, 3), (2, true, 4), (2, false, 18),
   (2, true, 19), (2, true, 22)],
  [(2, true, 23), (2, true, 32), (2, false, 33), (2, true, 52), (2, false, 53), (2, true, 54), (2, true, 76), (2,
   true, 79), (2, false, 88), (2, false, 100), (4, false, 102), (4, false, 117), (4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_167 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (8, false, 5), (4, false, 6), (1, false, 7), (1, false, 14), (2, false, 25), (2, false, 26),
   (2, false, 28), (2, false, 29), (2, false, 39), (4, false, 40), (2, false, 43), (2, false, 66), (2, false,
   92), (2, false, 109)],
  [(4, false, 110), (2, false, 121), (4, false, 122), (2, false, 125), (6, false, 126), (4, false, 128), (2,
   false, 130), (4, false, 131), (2, false, 133), (2, false, 136), (2, false, 140), (2, false, 141), (2, false,
   143), (2, true, 3), (2, true, 4)],
  [(2, false, 18), (2, true, 19), (2, true, 22), (2, true, 23), (2, true, 32), (2, false, 33), (2, true, 44), (2,
   false, 52), (2, true, 53), (2, true, 54), (2, true, 55), (2, true, 76), (2, true, 79), (2, true, 89), (2,
   false, 96)],
  [(2, true, 97), (2, false, 101), (2, false, 102), (4, false, 117), (6, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_168 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (4, false, 5), (1, false, 6), (1, false, 25), (1, false, 28), (3, false, 39), (1, false, 40),
   (2, false, 45), (1, false, 66), (1, false, 109), (1, false, 110), (1, false, 111), (1, false, 119), (4, false,
   121), (4, false, 122)],
  [(2, false, 123), (2, false, 128), (2, false, 130), (2, false, 131), (2, false, 136), (1, false, 138), (2,
   false, 140), (2, false, 141), (2, false, 142), (2, true, 3), (2, true, 4), (1, false, 18), (2, true, 19), (1,
   true, 22), (2, true, 23)],
  [(2, true, 32), (1, false, 33), (2, true, 47), (2, true, 54), (2, true, 76), (1, false, 79), (1, false, 100),
   (1, true, 101), (2, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_169 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (4, false, 5), (1, false, 6), (1, false, 25), (1, false, 37), (2, false, 39), (1, false, 40),
   (3, false, 45), (1, false, 50), (1, false, 66), (1, false, 110), (1, false, 113), (1, false, 119), (1, false,
   126), (2, false, 128)],
  [(2, false, 140), (2, false, 141), (2, false, 142), (1, true, 3), (2, true, 4), (1, false, 18), (2, true, 19),
   (1, true, 22), (2, true, 23), (2, true, 32), (1, false, 33), (2, true, 48), (2, true, 54), (1, true, 55), (1,
   false, 76)],
  [(1, false, 100), (1, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_170 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (7, false, 5), (2, false, 6), (1, false, 14), (1, false, 25), (3, false, 39), (3, false, 40),
   (2, false, 43), (2, false, 66), (2, false, 92), (2, false, 109), (1, false, 110), (1, false, 111), (1, false,
   113), (1, false, 118)],
  [(2, false, 119), (6, false, 121), (7, false, 122), (2, false, 123), (3, false, 128), (2, false, 130), (4,
   false, 131), (4, false, 136), (3, false, 140), (3, false, 141), (1, false, 142), (2, false, 143), (1, false,
   144), (2, true, 3), (2, true, 4)],
  [(3, false, 18), (2, true, 19), (1, true, 22), (2, true, 23), (2, true, 32), (3, false, 33), (2, true, 47), (2,
   false, 52), (1, true, 54), (2, true, 55), (2, true, 76), (4, false, 79), (2, true, 97), (2, false, 100), (2,
   true, 101)],
  [(2, true, 102), (5, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_171 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (7, false, 5), (2, false, 6), (1, false, 25), (2, false, 29), (3, false, 39), (3, false, 40),
   (2, false, 45), (2, false, 66), (1, false, 70), (2, false, 92), (2, false, 109), (1, false, 110), (1, false,
   111), (1, false, 113)],
  [(1, false, 118), (2, false, 119), (2, false, 121), (3, false, 122), (1, false, 126), (3, false, 128), (2,
   false, 130), (2, false, 131), (1, false, 134), (2, false, 136), (3, false, 140), (3, false, 141), (1, false,
   142), (3, false, 143), (1, false, 144)],
  [(2, true, 3), (2, true, 4), (1, false, 18), (2, true, 19), (1, true, 22), (2, true, 23), (2, true, 32), (1,
   false, 33), (2, true, 48), (1, true, 54), (2, true, 76), (3, false, 79), (2, true, 97), (2, false, 100), (2,
   true, 101)],
  [(2, true, 102), (3, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_172 : List (List (Nat × Bool × Nat)) := [
  [(10, false, 1), (22, false, 5), (10, false, 6), (1, false, 9), (4, false, 14), (4, false, 25), (4, false, 26),
   (4, false, 27), (4, false, 37), (4, false, 39), (4, false, 50), (2, false, 65), (6, false, 66), (14, false,
   109), (10, false, 118)],
  [(10, false, 119), (20, false, 122), (10, false, 128), (6, false, 131), (6, false, 136), (10, false, 140), (10,
   false, 141), (10, false, 142), (6, false, 143), (10, true, 3), (10, true, 4), (4, false, 18), (10, true, 19),
   (4, true, 22), (4, true, 23)],
  [(10, true, 32), (4, false, 33), (4, false, 44), (10, true, 52), (2, false, 53), (2, true, 54), (4, false, 55),
   (10, true, 76), (12, false, 79), (18, false, 88), (4, false, 89), (18, false, 100), (10, true, 101), (10,
   true, 102), (20, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_173 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (18, false, 5), (6, false, 6), (3, false, 14), (2, false, 25), (4, false, 26), (6, false, 39),
   (6, false, 40), (6, false, 66), (6, false, 92), (12, false, 109), (6, false, 118), (6, false, 119), (12,
   false, 122), (12, false, 124)],
  [(6, false, 128), (2, false, 136), (6, false, 140), (6, false, 141), (6, false, 143), (6, true, 3), (6, true,
   4), (6, true, 19), (2, true, 22), (6, true, 32), (6, true, 52), (6, false, 55), (6, true, 76), (12, false,
   79), (12, false, 88)],
  [(6, true, 97), (12, false, 100), (6, true, 101), (6, true, 102), (12, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_174 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (6, false, 5), (4, false, 6), (2, false, 25), (1, false, 28), (5, false, 37), (6, false, 39),
   (2, false, 40), (4, false, 45), (2, false, 66), (1, false, 105), (1, false, 106), (2, false, 110), (2, false,
   111), (3, false, 115)],
  [(2, false, 116), (1, false, 123), (1, false, 124), (2, false, 128), (1, false, 134), (1, false, 135), (2,
   false, 140), (2, false, 141), (2, false, 142), (4, true, 3), (4, true, 4), (2, false, 18), (4, true, 19), (2,
   true, 22), (4, true, 23)],
  [(4, true, 32), (2, false, 33), (4, true, 47), (4, true, 54), (1, false, 76), (2, false, 102), (2, false,
   120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_175 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (12, false, 5), (8, false, 6), (2, false, 7), (1, false, 14), (4, false, 25), (2, false, 26),
   (2, false, 37), (6, false, 39), (4, false, 40), (8, false, 45), (2, false, 50), (1, false, 66), (4, false,
   110), (2, false, 113)],
  [(4, false, 128), (2, false, 135), (4, false, 140), (4, true, 3), (6, true, 4), (4, false, 18), (2, true, 19),
   (4, true, 22), (6, true, 23), (2, true, 32), (4, false, 33), (6, true, 48), (2, false, 52), (6, true, 54), (6,
   true, 55)],
  [(8, false, 76), (2, false, 100), (4, false, 102), (4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_176 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 1), (18, false, 5), (10, false, 6), (4, false, 25), (4, false, 27), (2, false, 37), (18, false,
   39), (10, false, 40), (8, false, 45), (2, false, 65), (8, false, 66), (1, false, 70), (2, false, 80), (8,
   false, 92), (2, false, 106)],
  [(10, false, 110), (8, false, 115), (6, false, 116), (6, false, 123), (10, false, 128), (6, false, 132), (6,
   false, 133), (8, false, 134), (6, false, 135), (2, false, 143), (2, false, 144), (8, true, 3), (8, true, 4),
   (2, true, 18), (6, true, 19)],
  [(4, true, 22), (8, true, 23), (6, true, 32), (2, true, 33), (8, true, 47), (2, true, 52), (8, true, 53), (6,
   true, 54), (8, false, 55), (10, false, 79), (10, false, 96), (6, true, 100), (10, false, 101), (8, false,
   102), (10, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_177 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (4, false, 5), (3, false, 6), (1, false, 25), (1, false, 27), (2, false, 29), (2, false, 39),
   (2, false, 40), (4, false, 45), (2, false, 66), (1, false, 73), (2, false, 92), (3, false, 110), (2, false,
   115), (2, false, 116)],
  [(2, false, 124), (3, false, 128), (2, false, 132), (2, false, 133), (2, false, 134), (2, false, 135), (1,
   false, 144), (2, true, 3), (2, true, 4), (2, true, 19), (1, true, 22), (2, true, 23), (2, true, 32), (2, true,
   48), (2, true, 53)],
  [(2, true, 54), (2, false, 55), (2, false, 79), (3, false, 96), (2, true, 100), (3, false, 101), (2, false,
   102), (3, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_178 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 1), (24, false, 5), (18, false, 6), (3, false, 9), (3, false, 16), (8, false, 25), (4, false, 26),
   (18, false, 37), (12, false, 39), (8, false, 40), (4, false, 50), (8, false, 63), (6, false, 66), (4, false,
   91), (8, false, 110)],
  [(4, false, 128), (8, false, 140), (8, false, 142), (4, false, 143), (6, true, 3), (12, true, 4), (12, false,
   18), (12, true, 19), (8, true, 22), (12, true, 23), (12, true, 32), (12, false, 33), (4, false, 44), (4, true,
   52), (6, false, 53)],
  [(2, false, 54), (6, true, 55), (6, false, 76), (14, false, 79), (4, false, 88), (4, false, 89), (4, false,
   100), (4, false, 102), (8, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_179 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (18, false, 5), (12, false, 6), (2, false, 9), (1, false, 14), (4, false, 25), (2, false, 26),
   (4, false, 28), (16, false, 37), (6, false, 39), (12, false, 40), (6, false, 43), (2, false, 61), (2, false,
   65), (6, false, 66)],
  [(6, false, 92), (12, false, 110), (6, false, 115), (2, false, 122), (8, false, 123), (8, false, 124), (4,
   false, 125), (16, false, 126), (12, false, 128), (2, false, 132), (4, false, 141), (6, true, 3), (6, true, 4),
   (6, false, 18), (4, true, 19)],
  [(4, true, 22), (6, true, 23), (4, true, 32), (6, false, 33), (6, true, 44), (8, false, 52), (6, true, 53), (6,
   true, 54), (6, true, 55), (12, false, 76), (6, true, 79), (6, true, 88), (6, true, 89), (8, false, 96), (4,
   true, 97)],
  [(6, true, 100), (8, false, 101), (12, false, 102), (16, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_180 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (4, false, 5), (1, false, 6), (1, false, 25), (1, false, 37), (3, false, 39), (1, false, 40),
   (1, false, 43), (2, false, 45), (1, false, 50), (1, false, 66), (1, false, 105), (1, false, 110), (1, false,
   111), (1, false, 115)],
  [(1, false, 119), (2, false, 128), (2, false, 140), (2, false, 141), (2, false, 142), (1, false, 143), (2,
   true, 3), (2, true, 4), (1, false, 18), (1, true, 19), (1, true, 22), (2, true, 23), (1, true, 32), (1, false,
   33), (2, true, 47)],
  [(1, true, 54), (1, true, 55), (1, false, 76), (2, false, 79), (1, false, 100), (1, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_181 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (8, false, 5), (2, false, 6), (1, false, 7), (2, false, 25), (2, false, 37), (4, false, 39),
   (2, false, 40), (6, false, 45), (2, false, 50), (1, false, 66), (2, false, 110), (2, false, 113), (2, false,
   119), (2, false, 126)],
  [(4, false, 128), (4, false, 140), (2, false, 141), (4, false, 142), (2, false, 143), (2, true, 3), (4, true,
   4), (2, false, 18), (2, true, 19), (2, true, 22), (4, true, 23), (2, true, 32), (2, false, 33), (4, true, 48),
   (4, true, 54)],
  [(4, true, 55), (4, false, 76), (2, false, 100), (2, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_182 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 1), (2, false, 5), (1, false, 37), (2, false, 39), (1, false, 40), (1, false, 45), (1, false, 66),
   (1, false, 92), (1, false, 111), (1, false, 115), (1, false, 116), (1, false, 118), (1, false, 119), (1,
   false, 123), (1, false, 128)],
  [(1, false, 140), (1, false, 141), (1, false, 143), (1, true, 3), (1, true, 4), (1, false, 18), (1, true, 19),
   (1, true, 23), (1, true, 32), (1, false, 33), (1, true, 47), (1, false, 76), (2, false, 79), (1, true, 97),
   (1, true, 101)],
  [(1, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_183 : List (List (Nat × Bool × Nat)) := [
  [(10, false, 1), (26, false, 5), (4, false, 6), (1, false, 9), (1, false, 14), (2, false, 25), (2, false, 37),
   (16, false, 39), (14, false, 40), (16, false, 45), (2, false, 50), (10, false, 66), (10, false, 92), (2,
   false, 105), (4, false, 110)],
  [(6, false, 111), (6, false, 115), (4, false, 116), (6, false, 118), (10, false, 119), (6, false, 123), (6,
   false, 124), (4, false, 126), (14, false, 128), (12, false, 140), (12, false, 141), (6, false, 143), (10,
   true, 3), (10, true, 4), (10, false, 18)],
  [(10, true, 19), (2, true, 22), (10, true, 23), (10, true, 32), (10, false, 33), (10, true, 48), (2, false,
   52), (2, true, 53), (6, true, 54), (6, true, 55), (10, false, 76), (16, false, 79), (2, false, 96), (10, true,
   97), (2, false, 100)],
  [(8, true, 101), (6, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_184 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 1), (20, false, 5), (4, false, 6), (1, false, 9), (4, false, 25), (20, false, 37), (10, false, 39),
   (4, false, 40), (6, false, 50), (2, false, 65), (5, false, 66), (1, false, 70), (2, false, 109), (4, false,
   110), (2, false, 111)],
  [(6, false, 113), (2, false, 118), (8, false, 119), (6, false, 126), (12, false, 128), (12, false, 140), (12,
   false, 141), (12, false, 142), (2, false, 143), (4, true, 3), (8, true, 4), (8, false, 18), (8, true, 19), (4,
   true, 22), (8, true, 23)],
  [(8, true, 32), (8, false, 33), (6, false, 44), (2, false, 53), (8, true, 54), (8, true, 55), (8, false, 76),
   (4, false, 79), (8, false, 100), (8, true, 101), (2, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_185 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (14, false, 5), (4, false, 6), (1, false, 9), (1, false, 14), (2, false, 25), (14, false, 37),
   (6, false, 39), (4, false, 40), (2, false, 50), (4, false, 66), (4, false, 92), (4, false, 109), (2, false,
   110), (2, false, 111)],
  [(2, false, 113), (2, false, 118), (4, false, 119), (4, false, 123), (6, false, 124), (6, false, 128), (2,
   false, 135), (6, false, 140), (6, false, 141), (4, false, 143), (4, true, 3), (4, true, 4), (6, false, 18),
   (4, true, 19), (2, true, 22)],
  [(4, true, 23), (4, true, 32), (6, false, 33), (2, false, 44), (2, false, 52), (4, true, 54), (4, true, 55),
   (10, false, 76), (8, false, 79), (2, true, 89), (4, true, 97), (4, false, 100), (4, true, 101), (2, true,
   102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_186 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (10, false, 5), (2, false, 6), (2, false, 25), (6, false, 29), (4, false, 39), (2, false, 40),
   (2, false, 43), (2, false, 45), (2, false, 66), (1, false, 70), (4, false, 78), (4, false, 109), (2, false,
   113), (6, false, 122)],
  [(4, false, 130), (4, false, 131), (2, false, 132), (2, false, 133), (2, false, 134), (2, false, 136), (2,
   false, 143), (4, false, 144), (4, true, 3), (4, true, 4), (4, true, 19), (2, true, 22), (4, true, 23), (4,
   true, 32), (4, true, 47)],
  [(4, true, 53), (2, true, 54), (2, false, 55), (4, true, 76), (2, false, 100), (4, true, 102), (6, false,
   117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_187 : List (List (Nat × Bool × Nat)) := [
  [(32, false, 1), (46, false, 5), (6, false, 6), (1, false, 9), (4, false, 25), (30, false, 29), (8, false, 39),
   (8, false, 40), (34, false, 45), (16, false, 66), (3, false, 70), (34, false, 78), (2, false, 95), (30, false,
   109), (4, false, 113)],
  [(8, false, 121), (38, false, 122), (30, false, 124), (32, false, 130), (34, false, 131), (26, false, 132),
   (24, false, 133), (30, false, 134), (8, false, 136), (4, false, 137), (4, false, 138), (4, false, 139), (2,
   false, 140), (2, false, 141), (4, false, 142)],
  [(24, false, 143), (30, false, 144), (10, true, 3), (32, true, 4), (32, true, 19), (4, true, 22), (8, true,
   23), (32, true, 32), (32, true, 48), (30, true, 53), (8, true, 54), (24, false, 55), (32, true, 76), (4,
   false, 100), (4, true, 101)],
  [(30, true, 102), (38, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_188 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (5, false, 5), (1, false, 25), (1, false, 27), (1, false, 28), (4, false, 29), (2, false, 39),
   (2, false, 45), (1, false, 66), (2, false, 78), (3, false, 109), (1, false, 113), (3, false, 122), (2, false,
   130), (2, false, 131)],
  [(2, false, 132), (2, false, 133), (3, false, 134), (1, false, 143), (2, false, 144), (2, true, 3), (2, true,
   4), (2, true, 19), (1, true, 22), (2, true, 23), (2, true, 32), (2, true, 47), (2, true, 53), (1, true, 54),
   (2, false, 55)],
  [(2, true, 76), (1, false, 100), (2, true, 102), (3, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_189 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (12, false, 5), (6, false, 6), (3, false, 14), (2, false, 25), (6, false, 29), (6, false, 39),
   (6, false, 40), (6, false, 45), (3, false, 66), (6, false, 78), (6, false, 121), (12, false, 122), (6, false,
   130), (12, false, 131)],
  [(12, false, 136), (2, false, 143), (2, false, 144), (6, true, 3), (6, true, 4), (6, false, 18), (6, true, 19),
   (2, true, 22), (6, true, 23), (6, true, 32), (6, false, 33), (6, true, 48), (6, false, 52), (6, true, 53), (6,
   true, 54)],
  [(6, true, 55), (6, true, 76), (2, true, 102), (12, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_190 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (12, false, 5), (6, false, 6), (3, false, 14), (2, false, 25), (4, false, 26), (2, false, 28),
   (3, false, 66), (12, false, 109), (6, false, 119), (12, false, 122), (12, false, 124), (6, false, 126), (6,
   false, 128), (6, false, 140)],
  [(6, false, 141), (6, false, 142), (6, false, 143), (6, true, 3), (6, true, 4), (6, true, 19), (2, true, 22),
   (6, true, 32), (6, true, 52), (6, false, 55), (6, true, 76), (12, false, 88), (12, false, 100), (6, true,
   101), (6, true, 102)],
  [(12, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_191 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (12, false, 5), (6, false, 6), (1, false, 9), (2, false, 14), (2, false, 25), (4, false, 26),
   (2, false, 28), (4, false, 30), (3, false, 66), (6, false, 78), (12, false, 109), (12, false, 122), (2, false,
   131), (2, false, 132)],
  [(6, false, 140), (4, false, 141), (2, false, 143), (6, true, 3), (6, true, 4), (6, true, 19), (2, true, 22),
   (6, true, 32), (6, true, 52), (2, true, 54), (6, false, 55), (6, true, 76), (10, false, 88), (2, true, 89),
   (6, true, 96)],
  [(6, true, 97), (10, false, 100), (6, true, 101), (6, true, 102), (12, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_192 : List (List (Nat × Bool × Nat)) := [
  [(10, false, 1), (14, false, 5), (2, false, 6), (1, false, 9), (2, false, 25), (2, false, 27), (10, false, 37),
   (14, false, 39), (4, false, 40), (10, false, 45), (5, false, 66), (10, false, 78), (2, false, 105), (2, false,
   106), (2, false, 111)],
  [(8, false, 115), (6, false, 116), (8, false, 123), (12, false, 124), (4, false, 132), (6, false, 133), (6,
   false, 134), (6, false, 135), (10, true, 3), (10, true, 4), (2, false, 18), (10, true, 19), (2, true, 22),
   (10, true, 23), (10, true, 32)],
  [(2, false, 33), (10, true, 47), (10, true, 53), (10, true, 54), (4, false, 55), (8, false, 76), (4, true,
   100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_193 : List (List (Nat × Bool × Nat)) := [
  [(26, false, 1), (36, false, 5), (6, false, 6), (1, false, 9), (2, false, 14), (4, false, 25), (4, false, 27),
   (4, false, 29), (4, false, 37), (28, false, 39), (24, false, 40), (48, false, 45), (4, false, 50), (13, false,
   66), (26, false, 78)],
  [(4, false, 105), (20, false, 111), (20, false, 115), (16, false, 116), (26, true, 3), (26, true, 4), (6,
   false, 18), (26, true, 19), (4, true, 22), (8, true, 23), (26, true, 32), (6, false, 33), (26, true, 48), (4,
   false, 52), (26, true, 53)],
  [(26, true, 54), (8, true, 55), (6, false, 76), (4, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_194 : List (List (Nat × Bool × Nat)) := [
  [(10, false, 1), (14, false, 5), (2, false, 6), (1, false, 9), (2, false, 25), (2, false, 27), (8, false, 29),
   (2, false, 37), (12, false, 39), (2, false, 40), (2, false, 43), (10, false, 45), (2, false, 50), (5, false,
   66), (10, false, 78)],
  [(2, false, 105), (2, false, 111), (8, false, 115), (6, false, 116), (6, false, 132), (6, false, 133), (6,
   false, 134), (4, false, 135), (10, true, 3), (10, true, 4), (2, false, 18), (10, true, 19), (2, true, 22),
   (10, true, 23), (10, true, 32)],
  [(2, false, 33), (10, true, 47), (10, true, 53), (8, true, 54), (4, false, 55), (2, false, 76), (4, true,
   100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_195 : List (List (Nat × Bool × Nat)) := [
  [(26, false, 1), (36, false, 5), (6, false, 6), (1, false, 9), (4, false, 25), (4, false, 27), (4, false, 29),
   (34, false, 37), (28, false, 39), (24, false, 40), (48, false, 45), (4, false, 50), (13, false, 66), (2,
   false, 70), (26, false, 78)],
  [(4, false, 105), (20, false, 111), (20, false, 115), (16, false, 116), (26, true, 3), (26, true, 4), (2,
   false, 18), (26, true, 19), (4, true, 22), (8, true, 23), (26, true, 32), (2, false, 33), (26, true, 48), (26,
   true, 53), (26, true, 54)],
  [(4, true, 55), (4, false, 76), (4, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_196 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 1), (11, false, 5), (2, false, 6), (1, false, 25), (1, false, 27), (8, false, 39), (8, false, 40),
   (4, false, 66), (1, false, 70), (8, false, 78), (1, false, 106), (5, false, 111), (1, false, 113), (6, false,
   115), (1, false, 122)],
  [(8, false, 123), (2, true, 3), (8, true, 4), (6, false, 18), (8, true, 19), (1, true, 22), (3, true, 23), (8,
   true, 32), (6, false, 33), (6, false, 52), (8, true, 53), (8, true, 54), (6, true, 55), (14, false, 76), (6,
   true, 88)],
  [(1, true, 89)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_197 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (12, false, 5), (6, false, 6), (3, false, 14), (2, false, 25), (4, false, 29), (12, false, 37),
   (6, false, 39), (6, false, 40), (3, false, 66), (6, false, 78), (4, false, 110), (4, false, 126), (4, false,
   127), (8, false, 128)],
  [(6, false, 140), (6, false, 141), (4, false, 143), (6, true, 3), (6, true, 4), (6, false, 18), (6, true, 19),
   (2, true, 22), (6, true, 23), (6, true, 32), (6, false, 33), (6, false, 52), (4, true, 53), (6, true, 54), (6,
   true, 55)],
  [(6, false, 76), (2, true, 96), (6, true, 97), (2, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_198 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (6, false, 5), (4, false, 6), (1, false, 7), (2, false, 25), (4, false, 39), (4, false, 45),
   (2, false, 66), (4, false, 74), (4, false, 75), (2, false, 110), (2, false, 122), (2, false, 123), (4, false,
   125), (6, false, 126)],
  [(2, false, 128), (6, false, 138), (4, false, 139), (2, false, 140), (2, false, 141), (2, false, 142), (2,
   false, 143), (6, false, 144), (4, true, 3), (4, true, 4), (4, true, 19), (2, true, 22), (4, true, 23), (4,
   true, 32), (4, true, 47)],
  [(4, true, 52), (2, false, 55), (4, true, 79), (6, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_199 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 1), (12, false, 5), (8, false, 6), (1, false, 7), (4, false, 25), (2, false, 26), (2, false, 37),
   (6, false, 39), (4, false, 40), (16, false, 45), (2, false, 50), (2, false, 61), (4, false, 66), (8, false,
   74), (8, false, 75)],
  [(4, false, 110), (2, false, 113), (6, false, 125), (10, false, 126), (4, false, 128), (8, false, 138), (8,
   false, 139), (4, false, 140), (4, false, 141), (4, false, 142), (2, false, 143), (8, false, 144), (8, true,
   3), (8, true, 4), (2, true, 18)],
  [(8, true, 19), (4, true, 22), (6, true, 23), (8, true, 32), (2, true, 33), (8, true, 48), (8, true, 52), (2,
   true, 54), (4, false, 55), (8, true, 79), (2, false, 100), (2, false, 102), (10, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_200 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (4, false, 5), (2, false, 6), (1, false, 25), (1, false, 27), (2, false, 29), (4, false, 39),
   (2, false, 40), (3, false, 45), (1, false, 61), (2, false, 66), (2, false, 74), (1, false, 75), (2, false,
   92), (2, false, 110)],
  [(1, false, 115), (1, false, 116), (2, false, 128), (1, false, 132), (1, false, 134), (1, false, 135), (1,
   false, 143), (1, false, 144), (2, true, 3), (2, true, 4), (1, true, 18), (2, true, 19), (1, true, 22), (2,
   true, 23), (2, true, 32)],
  [(1, true, 33), (2, true, 47), (2, true, 52), (2, true, 53), (1, true, 54), (3, false, 55), (3, false, 79), (2,
   false, 96), (1, true, 100), (2, false, 101), (1, false, 102), (2, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_201 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (4, false, 5), (2, false, 6), (1, false, 25), (1, false, 27), (2, false, 29), (2, false, 39),
   (2, false, 40), (5, false, 45), (1, false, 61), (2, false, 66), (2, false, 74), (1, false, 75), (2, false,
   92), (2, false, 110)],
  [(1, false, 115), (1, false, 116), (1, false, 124), (2, false, 128), (1, false, 132), (1, false, 134), (1,
   false, 135), (1, false, 143), (1, false, 144), (2, true, 3), (2, true, 4), (1, true, 18), (2, true, 19), (1,
   true, 22), (2, true, 23)],
  [(2, true, 32), (1, true, 33), (2, true, 48), (2, true, 52), (2, true, 53), (1, true, 54), (3, false, 55), (3,
   false, 79), (2, false, 96), (1, true, 100), (2, false, 101), (1, false, 102), (2, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_202 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (12, false, 5), (12, false, 6), (4, false, 25), (2, false, 26), (2, false, 37), (6, false, 39),
   (4, false, 40), (2, false, 50), (4, false, 62), (4, false, 63), (3, false, 66), (3, false, 70), (2, false,
   91), (4, false, 110)],
  [(4, false, 128), (4, false, 140), (2, false, 143), (6, true, 3), (6, true, 4), (6, true, 19), (4, true, 22),
   (6, true, 23), (6, true, 32), (2, false, 44), (4, true, 52), (2, true, 54), (6, false, 79), (2, false, 88),
   (2, false, 89)],
  [(2, false, 100), (2, false, 102), (4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_203 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (18, false, 5), (12, false, 6), (4, false, 25), (2, false, 26), (6, false, 29), (14, false,
   37), (8, false, 39), (8, false, 40), (4, false, 61), (6, false, 66), (3, false, 70), (6, false, 92), (4,
   false, 108), (4, false, 109)],
  [(8, false, 110), (4, false, 122), (4, false, 123), (8, false, 124), (4, false, 128), (2, false, 131), (4,
   false, 132), (2, false, 140), (6, false, 141), (6, false, 143), (6, true, 3), (6, true, 4), (6, true, 19), (4,
   true, 22), (6, true, 23)],
  [(6, true, 32), (6, true, 53), (2, true, 54), (4, false, 55), (8, false, 79), (2, true, 88), (6, true, 89), (6,
   false, 96), (2, true, 97), (2, true, 100), (6, false, 101), (2, false, 102), (8, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_204 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 1), (10, false, 5), (2, false, 6), (1, false, 7), (2, false, 25), (4, false, 29), (4, false, 37),
   (10, false, 39), (10, false, 45), (2, false, 50), (2, false, 61), (3, false, 66), (8, false, 74), (8, false,
   75), (2, false, 110)],
  [(2, false, 113), (4, false, 118), (6, false, 119), (8, false, 128), (8, false, 140), (8, false, 141), (8,
   false, 142), (6, false, 143), (8, true, 3), (8, true, 4), (2, true, 18), (6, true, 19), (2, true, 22), (8,
   true, 23), (6, true, 32)],
  [(2, true, 33), (8, true, 47), (8, true, 52), (6, false, 55), (6, false, 79), (2, false, 100), (6, true, 101),
   (4, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_205 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (8, false, 5), (4, false, 6), (2, false, 25), (4, false, 37), (4, false, 39), (2, false, 40),
   (12, false, 45), (2, false, 50), (2, false, 61), (3, false, 66), (6, false, 74), (6, false, 75), (2, false,
   110), (2, false, 113)],
  [(2, false, 119), (4, false, 128), (4, false, 140), (4, false, 141), (4, false, 142), (2, false, 143), (6,
   true, 3), (6, true, 4), (2, true, 18), (6, true, 19), (2, true, 22), (4, true, 23), (6, true, 32), (2, true,
   33), (6, true, 48)],
  [(6, true, 52), (2, true, 54), (4, false, 55), (2, false, 79), (2, false, 100), (2, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_206 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 1), (2, false, 5), (1, false, 37), (2, false, 39), (1, false, 40), (1, false, 45), (1, false, 66),
   (1, false, 74), (1, false, 75), (1, false, 92), (1, false, 118), (1, false, 119), (1, false, 123), (1, false,
   128), (1, false, 140)],
  [(1, false, 141), (1, false, 143), (1, true, 3), (1, true, 4), (1, true, 19), (1, true, 23), (1, true, 32), (1,
   true, 47), (1, true, 52), (1, false, 55), (2, false, 79), (1, true, 97), (1, true, 101), (1, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_207 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 1), (2, false, 5), (1, false, 37), (1, false, 39), (1, false, 40), (2, false, 45), (1, false, 66),
   (1, false, 74), (1, false, 75), (1, false, 92), (1, false, 118), (1, false, 119), (1, false, 122), (1, false,
   123), (1, false, 128)],
  [(1, false, 140), (1, false, 141), (1, false, 143), (1, true, 3), (1, true, 4), (1, true, 19), (1, true, 23),
   (1, true, 32), (1, true, 48), (1, true, 52), (1, false, 55), (2, false, 79), (1, true, 97), (1, true, 101),
   (1, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_208 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (12, false, 5), (6, false, 6), (2, false, 25), (10, false, 37), (6, false, 39), (6, false, 50),
   (2, false, 61), (3, false, 66), (3, false, 70), (4, false, 103), (2, false, 110), (2, false, 118), (6, false,
   119), (8, false, 128)],
  [(2, false, 131), (2, false, 132), (8, false, 140), (8, false, 141), (8, false, 142), (4, false, 143), (6,
   true, 3), (6, true, 4), (6, true, 19), (2, true, 22), (6, true, 23), (6, true, 32), (6, false, 44), (4, true,
   52), (4, true, 54)],
  [(6, false, 79), (4, false, 88), (4, false, 89), (4, false, 100), (6, true, 101), (2, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_209 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (18, false, 5), (6, false, 6), (2, false, 25), (12, false, 37), (12, false, 39), (12, false,
   40), (6, false, 66), (3, false, 70), (6, false, 92), (6, false, 110), (6, false, 119), (6, false, 121), (6,
   false, 122), (6, false, 123)],
  [(12, false, 128), (6, false, 140), (6, false, 141), (6, false, 143), (6, true, 3), (6, true, 4), (6, true,
   19), (2, true, 22), (6, true, 23), (6, true, 32), (6, true, 53), (6, true, 54), (12, false, 79), (6, false,
   96), (6, true, 97)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_210 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 1), (10, false, 5), (2, false, 6), (1, false, 7), (2, false, 25), (2, false, 27), (2, false, 37),
   (12, false, 39), (4, false, 40), (10, false, 45), (3, false, 66), (8, false, 74), (8, false, 75), (6, false,
   78), (2, false, 106)],
  [(2, false, 109), (2, false, 113), (4, false, 123), (8, true, 3), (8, true, 4), (6, true, 18), (6, true, 19),
   (2, true, 22), (4, true, 23), (6, true, 32), (6, true, 33), (8, true, 47), (8, true, 52), (6, true, 53), (4,
   true, 54)],
  [(8, false, 55), (2, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_211 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 1), (10, false, 5), (2, false, 6), (1, false, 7), (2, false, 25), (2, false, 27), (2, false, 29),
   (2, false, 37), (6, false, 39), (4, false, 40), (18, false, 45), (2, false, 50), (2, false, 61), (3, false,
   66), (8, false, 74)],
  [(8, false, 75), (6, false, 78), (2, false, 113), (8, true, 3), (8, true, 4), (6, true, 18), (6, true, 19), (2,
   true, 22), (4, true, 23), (6, true, 32), (6, true, 33), (8, true, 48), (8, true, 52), (6, true, 53), (4, true,
   54)],
  [(6, false, 55), (2, false, 100)]
]

end PNP.BEGY19RepairedNextFarkasCase2CertsA
