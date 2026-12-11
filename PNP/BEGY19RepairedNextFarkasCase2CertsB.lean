/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BEGY19RepairedNextFarkasCase2Defs

/-!
# Case-2b (`w* > 2m`) Precomputed Farkas Certificates (Part 2) (BEGY '19 §4)

Slice (`212..423`) of `636` precomputed Case-2b Farkas certificates.

Reference: Mark Braverman, Klim Efremenko, Ran Gelles, and Michael A. Yitayew, *Optimal Short-Circuit
Resilient Formulas* (*CCC 2019*, LIPIcs Vol. 137, pp. 10:1–10:22,
`https://doi.org/10.4230/LIPIcs.CCC.2019.10`; full version `arXiv:1807.05014v2`,
`https://doi.org/10.48550/arXiv.1807.05014`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BEGY19RepairedNextFarkasCase2CertsB

/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_212 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 1), (10, false, 5), (2, false, 6), (1, false, 7), (2, false, 25), (2, false, 27), (2, false, 37),
   (12, false, 39), (4, false, 40), (10, false, 45), (3, false, 66), (8, false, 74), (8, false, 75), (6, false,
   78), (2, false, 106)],
  [(2, false, 109), (2, false, 113), (4, false, 123), (2, false, 134), (8, true, 3), (8, true, 4), (6, true, 18),
   (6, true, 19), (2, true, 22), (4, true, 23), (6, true, 32), (6, true, 33), (8, true, 47), (8, true, 52), (6,
   true, 53)],
  [(4, true, 54), (8, false, 55), (2, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_213 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 1), (10, false, 5), (2, false, 6), (1, false, 7), (2, false, 25), (2, false, 27), (2, false, 37),
   (6, false, 39), (4, false, 40), (18, false, 45), (2, false, 50), (2, false, 61), (3, false, 66), (8, false,
   74), (8, false, 75)],
  [(6, false, 78), (2, false, 113), (2, false, 123), (8, true, 3), (8, true, 4), (6, true, 18), (6, true, 19),
   (2, true, 22), (4, true, 23), (6, true, 32), (6, true, 33), (8, true, 48), (8, true, 52), (6, true, 53), (4,
   true, 54)],
  [(6, false, 55), (2, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_214 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (12, false, 5), (6, false, 6), (2, false, 25), (2, false, 29), (10, false, 37), (6, false, 39),
   (6, false, 40), (3, false, 66), (3, false, 70), (6, false, 78), (2, false, 103), (2, false, 106), (2, false,
   109), (2, false, 123)],
  [(2, false, 124), (2, false, 135), (6, true, 3), (6, true, 4), (2, true, 18), (6, true, 19), (2, true, 22), (4,
   true, 23), (6, true, 32), (2, true, 33), (2, true, 52), (6, true, 53), (6, true, 54), (2, false, 55), (2,
   false, 88)],
  [(2, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_215 : List (List (Nat × Bool × Nat)) := [
  [(18, false, 1), (24, false, 5), (6, false, 6), (2, false, 25), (8, false, 37), (4, false, 39), (4, false, 40),
   (9, false, 66), (3, false, 70), (18, false, 78), (2, false, 80), (16, false, 106), (16, false, 109), (14,
   false, 123), (16, false, 124)],
  [(14, false, 131), (14, false, 132), (30, false, 133), (14, false, 135), (2, false, 140), (2, false, 141), (6,
   true, 3), (18, true, 4), (2, true, 18), (18, true, 19), (2, true, 22), (4, true, 23), (18, true, 32), (2,
   true, 33), (2, true, 52)],
  [(16, true, 53), (18, true, 54), (16, false, 55), (2, false, 88), (16, true, 89), (2, true, 96), (2, true, 97),
   (2, false, 100), (2, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_216 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 2), (18, false, 5), (12, false, 6), (2, false, 12), (2, false, 21), (6, false, 25), (6, false,
   29), (12, false, 39), (6, false, 40), (6, false, 43), (6, false, 45), (4, false, 62), (12, false, 64), (5,
   false, 67), (6, false, 110)],
  [(6, false, 128), (6, false, 140), (6, false, 141), (2, false, 142), (6, false, 143), (6, true, 3), (12, true,
   4), (18, false, 18), (10, true, 19), (6, true, 22), (12, true, 23), (20, false, 31), (8, true, 32), (12, true,
   47), (12, false, 52)],
  [(12, true, 55), (6, false, 79), (6, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_217 : List (List (Nat × Bool × Nat)) := [
  [(3, false, 2), (6, false, 5), (4, false, 6), (1, false, 11), (1, false, 12), (2, false, 25), (1, false, 26),
   (1, false, 30), (3, false, 39), (2, false, 40), (4, false, 45), (1, false, 50), (2, false, 62), (2, false,
   64), (1, false, 67)],
  [(3, false, 110), (1, false, 113), (3, false, 126), (3, false, 128), (2, false, 135), (1, false, 138), (3,
   false, 139), (3, false, 140), (3, false, 141), (1, false, 142), (2, true, 3), (3, true, 4), (4, false, 18),
   (2, true, 19), (2, true, 22)],
  [(3, true, 23), (4, false, 31), (2, true, 32), (1, false, 35), (3, true, 48), (2, false, 52), (3, true, 54),
   (3, true, 55), (3, false, 76), (3, true, 79), (1, false, 100), (3, false, 102), (3, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_218 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (18, false, 5), (12, false, 6), (4, false, 11), (4, false, 25), (2, false, 26), (4, false, 27),
   (6, false, 29), (12, false, 39), (12, false, 40), (6, false, 43), (6, false, 64), (6, false, 67), (1, false,
   69), (6, false, 92)],
  [(6, false, 110), (6, false, 128), (4, false, 143), (6, true, 3), (6, true, 4), (10, false, 18), (6, true, 19),
   (4, true, 22), (6, true, 23), (10, false, 31), (6, true, 32), (6, true, 47), (6, false, 52), (6, true, 53),
   (2, true, 54)],
  [(6, true, 55), (6, false, 79), (6, false, 96), (6, true, 98), (6, false, 101), (2, false, 102), (12, false,
   120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_219 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (18, false, 5), (12, false, 6), (4, false, 11), (4, false, 25), (2, false, 26), (10, false,
   27), (2, false, 29), (12, false, 39), (12, false, 40), (6, false, 45), (6, false, 64), (6, false, 65), (6,
   false, 67), (1, false, 69)],
  [(6, false, 92), (6, false, 107), (12, false, 110), (10, false, 122), (10, false, 123), (18, false, 128), (10,
   false, 143), (6, true, 3), (6, true, 4), (10, false, 18), (4, true, 22), (6, true, 23), (10, false, 31), (6,
   true, 48), (6, false, 52)],
  [(6, true, 53), (4, false, 54), (6, true, 55), (10, false, 76), (12, false, 79), (12, false, 96), (6, true,
   97), (6, true, 98), (12, false, 101), (2, false, 102), (12, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_220 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (12, false, 5), (12, false, 6), (4, false, 11), (4, false, 25), (2, false, 26), (2, false, 27),
   (6, false, 39), (2, false, 40), (4, false, 50), (6, false, 64), (3, false, 67), (1, false, 69), (2, false,
   110), (10, false, 121)],
  [(10, false, 122), (2, false, 126), (2, false, 128), (6, false, 131), (10, false, 136), (2, false, 140), (2,
   false, 141), (2, false, 142), (6, true, 3), (6, true, 4), (10, false, 18), (6, true, 19), (4, true, 22), (6,
   true, 23), (10, false, 31)],
  [(6, true, 32), (4, false, 35), (4, false, 44), (2, false, 52), (2, true, 54), (6, true, 55), (6, true, 76),
   (4, false, 88), (4, false, 89), (6, true, 90), (4, false, 100), (2, false, 102), (10, false, 117), (2, false,
   120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_221 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (18, false, 5), (12, false, 6), (4, false, 11), (4, false, 25), (2, false, 26), (12, false,
   27), (2, false, 29), (2, false, 30), (12, false, 39), (12, false, 50), (6, false, 61), (6, false, 64), (6,
   false, 67), (1, false, 69)],
  [(6, false, 92), (6, false, 107), (2, false, 110), (6, false, 121), (18, false, 122), (8, false, 128), (6,
   false, 136), (6, true, 3), (6, true, 4), (10, false, 18), (6, true, 19), (4, true, 22), (6, true, 23), (10,
   false, 31), (6, true, 32)],
  [(12, false, 35), (12, false, 44), (6, true, 52), (2, true, 53), (2, true, 54), (6, true, 55), (6, true, 76),
   (12, false, 79), (12, false, 88), (12, false, 89), (6, true, 90), (2, false, 96), (6, true, 97), (6, true,
   98), (12, false, 100)],
  [(2, false, 101), (2, false, 102), (18, false, 117), (2, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_222 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (12, false, 5), (3, false, 6), (1, false, 21), (3, false, 25), (9, false, 39), (3, false, 40),
   (6, false, 45), (6, false, 64), (3, false, 67), (3, false, 109), (3, false, 110), (3, false, 111), (3, false,
   119), (6, false, 123)],
  [(3, false, 126), (6, false, 128), (6, false, 140), (6, false, 141), (6, false, 142), (6, false, 143), (6,
   true, 3), (6, true, 4), (9, false, 18), (6, true, 19), (3, true, 22), (6, true, 23), (10, false, 31), (5,
   true, 32), (6, true, 47)],
  [(6, false, 52), (6, true, 55), (3, false, 76), (3, false, 79), (3, false, 100), (3, true, 101), (3, true,
   102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_223 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (12, false, 5), (3, false, 6), (1, false, 21), (3, false, 25), (6, false, 39), (3, false, 40),
   (9, false, 45), (3, false, 50), (3, false, 64), (3, false, 67), (3, false, 110), (3, false, 113), (3, false,
   119), (6, false, 128)],
  [(6, false, 140), (6, false, 141), (6, false, 142), (3, false, 143), (3, true, 3), (6, true, 4), (6, false,
   18), (6, true, 19), (3, true, 22), (6, true, 23), (7, false, 31), (5, true, 32), (3, false, 35), (6, true,
   48), (3, false, 52)],
  [(3, true, 54), (6, true, 55), (3, false, 76), (6, false, 79), (3, false, 100), (3, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_224 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 2), (28, false, 5), (4, false, 6), (1, false, 10), (2, false, 11), (4, false, 25), (2, false, 27),
   (2, false, 28), (12, false, 29), (14, false, 39), (10, false, 40), (4, false, 43), (4, false, 45), (8, false,
   64), (8, false, 67)],
  [(8, false, 92), (10, false, 109), (2, false, 110), (6, false, 111), (4, false, 113), (6, false, 118), (8,
   false, 119), (4, false, 122), (2, false, 126), (10, false, 128), (10, false, 140), (8, false, 141), (10,
   false, 143), (2, false, 144), (8, true, 3)],
  [(8, true, 4), (18, false, 18), (8, true, 19), (4, true, 22), (8, true, 23), (18, false, 31), (8, true, 32),
   (8, true, 47), (8, false, 52), (2, false, 54), (8, true, 55), (14, false, 79), (8, true, 97), (2, true, 98),
   (10, false, 100)],
  [(8, true, 101), (8, true, 102), (4, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_225 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 2), (28, false, 5), (8, false, 6), (1, false, 10), (2, false, 11), (4, false, 25), (8, false, 29),
   (12, false, 39), (12, false, 40), (8, false, 45), (6, false, 64), (8, false, 67), (2, false, 69), (8, false,
   92), (8, false, 109)],
  [(4, false, 110), (4, false, 111), (4, false, 113), (4, false, 118), (8, false, 119), (4, false, 122), (4,
   false, 124), (4, false, 126), (12, false, 128), (4, false, 134), (12, false, 140), (10, false, 141), (2,
   false, 142), (12, false, 143), (8, true, 3)],
  [(8, true, 4), (14, false, 18), (8, true, 19), (4, true, 22), (8, true, 23), (14, false, 31), (8, true, 32),
   (8, true, 48), (6, false, 52), (2, false, 54), (8, true, 55), (2, false, 76), (12, false, 79), (8, true, 97),
   (4, true, 98)],
  [(8, false, 100), (8, true, 101), (8, true, 102), (4, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_226 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (10, false, 5), (4, false, 6), (1, false, 10), (2, false, 25), (2, false, 26), (2, false, 27),
   (2, false, 39), (2, false, 50), (8, false, 64), (2, false, 65), (3, false, 67), (1, false, 69), (6, false,
   106), (6, false, 109)],
  [(4, false, 118), (4, false, 119), (4, false, 128), (6, false, 131), (4, false, 140), (4, false, 141), (4,
   false, 142), (4, false, 143), (4, true, 3), (4, true, 4), (8, false, 18), (4, true, 19), (2, true, 22), (2,
   true, 23), (8, false, 31)],
  [(4, true, 32), (2, false, 35), (2, false, 44), (2, false, 53), (4, true, 55), (4, true, 76), (6, false, 79),
   (8, false, 88), (2, false, 89), (2, false, 90), (8, false, 100), (4, true, 101), (4, true, 102), (6, false,
   117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_227 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (12, false, 5), (6, false, 6), (2, false, 11), (2, false, 25), (4, false, 27), (2, false, 29),
   (4, false, 39), (4, false, 50), (8, false, 64), (4, false, 67), (1, false, 69), (4, false, 92), (4, false,
   109), (4, false, 118)],
  [(2, false, 119), (4, false, 122), (4, false, 124), (2, false, 126), (4, false, 127), (6, false, 128), (4,
   false, 140), (4, false, 141), (4, false, 143), (4, true, 3), (4, true, 4), (10, false, 18), (4, true, 19), (2,
   true, 22), (4, true, 23)],
  [(10, false, 31), (4, true, 32), (4, false, 35), (4, false, 44), (2, false, 53), (2, false, 54), (4, true, 55),
   (4, true, 76), (8, false, 79), (8, false, 88), (4, false, 89), (4, false, 90), (2, true, 96), (4, true, 97),
   (8, false, 100)],
  [(4, true, 101), (4, true, 102), (4, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_228 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (6, false, 5), (4, false, 6), (2, false, 12), (2, false, 25), (2, false, 30), (6, false, 39),
   (2, false, 40), (4, false, 45), (4, false, 64), (1, false, 67), (1, false, 105), (1, false, 106), (4, false,
   110), (2, false, 111)],
  [(3, false, 115), (2, false, 116), (1, false, 124), (4, false, 128), (1, false, 133), (1, false, 134), (4,
   false, 135), (4, false, 140), (4, false, 141), (4, false, 142), (4, true, 3), (4, true, 4), (6, false, 18),
   (2, true, 19), (2, true, 22)],
  [(4, true, 23), (6, false, 31), (2, true, 32), (4, true, 47), (4, false, 52), (4, true, 54), (4, true, 55), (4,
   false, 76), (4, false, 102), (4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_229 : List (List (Nat × Bool × Nat)) := [
  [(9, false, 2), (18, false, 5), (12, false, 6), (3, false, 11), (1, false, 12), (1, false, 21), (6, false, 25),
   (3, false, 26), (9, false, 39), (6, false, 40), (12, false, 45), (3, false, 50), (6, false, 64), (4, false,
   67), (6, false, 110)],
  [(3, false, 113), (6, false, 128), (6, false, 140), (6, false, 141), (6, false, 142), (3, false, 143), (6,
   true, 3), (9, true, 4), (12, false, 18), (8, true, 19), (6, true, 22), (9, true, 23), (13, false, 31), (7,
   true, 32), (3, false, 35)],
  [(9, true, 48), (6, false, 52), (3, true, 54), (9, true, 55), (3, false, 76), (3, false, 79), (3, false, 100),
   (3, false, 102), (6, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_230 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (18, false, 5), (12, false, 6), (4, false, 11), (4, false, 25), (2, false, 26), (4, false, 27),
   (12, false, 39), (12, false, 40), (6, false, 43), (6, false, 61), (6, false, 65), (6, false, 67), (1, false,
   69), (6, false, 92)],
  [(12, false, 110), (6, false, 111), (6, false, 115), (12, false, 122), (18, false, 123), (12, false, 124), (12,
   false, 128), (12, false, 129), (6, false, 131), (6, false, 132), (6, false, 134), (10, false, 135), (6, true,
   3), (6, true, 4), (10, false, 18)],
  [(4, true, 22), (6, true, 23), (10, false, 31), (6, true, 47), (12, false, 52), (6, true, 53), (6, true, 54),
   (6, true, 55), (24, false, 76), (6, false, 79), (12, false, 96), (6, true, 98), (6, true, 100), (12, false,
   101), (12, false, 102)],
  [(18, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_231 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (18, false, 5), (12, false, 6), (2, false, 11), (2, false, 12), (4, false, 25), (2, false, 26),
   (4, false, 29), (12, false, 39), (12, false, 40), (6, false, 45), (6, false, 61), (2, false, 65), (5, false,
   67), (2, false, 69)],
  [(6, false, 92), (12, false, 110), (6, false, 111), (6, false, 115), (10, false, 123), (12, false, 128), (12,
   false, 129), (6, false, 132), (6, false, 134), (6, false, 135), (4, false, 140), (4, false, 141), (4, false,
   143), (6, true, 3), (6, true, 4)],
  [(8, false, 18), (2, true, 19), (4, true, 22), (6, true, 23), (8, false, 31), (2, true, 32), (6, true, 48),
   (12, false, 52), (6, true, 53), (6, true, 54), (6, true, 55), (16, false, 76), (6, false, 79), (8, false, 96),
   (4, true, 97)],
  [(6, true, 98), (6, true, 100), (8, false, 101), (8, false, 102), (14, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_232 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (12, false, 5), (12, false, 6), (4, false, 11), (1, false, 15), (4, false, 25), (2, false, 26),
   (2, false, 30), (6, false, 39), (4, false, 40), (2, false, 50), (4, false, 64), (3, false, 67), (6, false,
   110), (6, false, 126)],
  [(6, false, 128), (4, false, 135), (6, false, 138), (6, false, 139), (6, false, 140), (6, false, 141), (6,
   false, 142), (6, true, 3), (6, true, 4), (10, false, 18), (6, true, 19), (4, true, 22), (6, true, 23), (10,
   false, 31), (6, true, 32)],
  [(2, false, 35), (2, false, 44), (4, false, 52), (6, true, 54), (6, true, 55), (6, false, 76), (6, true, 79),
   (2, false, 88), (2, false, 89), (2, false, 90), (2, false, 100), (6, false, 102), (6, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_233 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (18, false, 5), (12, false, 6), (4, false, 11), (4, false, 25), (2, false, 26), (4, false, 27),
   (12, false, 29), (12, false, 39), (12, false, 40), (6, false, 65), (6, false, 67), (1, false, 69), (6, false,
   92), (12, false, 110)],
  [(6, false, 111), (6, false, 115), (6, false, 123), (12, false, 126), (12, false, 128), (6, false, 129), (6,
   false, 132), (6, false, 133), (10, false, 135), (6, true, 3), (6, true, 4), (10, false, 18), (4, true, 22),
   (6, true, 23), (10, false, 31)],
  [(12, false, 52), (6, true, 53), (6, true, 54), (6, true, 55), (16, false, 76), (6, true, 79), (6, true, 88),
   (6, true, 89), (6, true, 90), (12, false, 96), (6, true, 98), (6, true, 100), (12, false, 101), (12, false,
   102), (18, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_234 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (12, false, 5), (3, false, 6), (1, false, 21), (3, false, 25), (9, false, 39), (3, false, 40),
   (3, false, 43), (6, false, 45), (3, false, 50), (3, false, 64), (3, false, 67), (3, false, 105), (3, false,
   110), (3, false, 111)],
  [(3, false, 115), (3, false, 119), (3, false, 126), (6, false, 128), (6, false, 140), (6, false, 141), (6,
   false, 142), (2, false, 143), (6, true, 3), (6, true, 4), (6, false, 18), (6, true, 19), (3, true, 22), (6,
   true, 23), (7, false, 31)],
  [(5, true, 32), (3, false, 35), (6, true, 47), (3, false, 52), (4, true, 54), (6, true, 55), (3, false, 76),
   (3, false, 79), (3, false, 100), (3, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_235 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (12, false, 5), (3, false, 6), (1, false, 21), (3, false, 25), (6, false, 39), (3, false, 40),
   (9, false, 45), (3, false, 50), (3, false, 64), (3, false, 67), (3, false, 110), (3, false, 113), (3, false,
   119), (3, false, 126)],
  [(6, false, 128), (6, false, 140), (6, false, 141), (6, false, 142), (3, false, 143), (3, true, 3), (6, true,
   4), (6, false, 18), (6, true, 19), (3, true, 22), (6, true, 23), (7, false, 31), (5, true, 32), (3, false,
   35), (6, true, 48)],
  [(3, false, 52), (3, true, 54), (6, true, 55), (3, false, 76), (3, false, 79), (3, false, 100), (3, true,
   101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_236 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 2), (2, false, 5), (2, false, 39), (1, false, 40), (1, false, 45), (1, false, 64), (1, false, 67),
   (1, false, 92), (1, false, 111), (1, false, 115), (1, false, 116), (1, false, 118), (1, false, 119), (2,
   false, 121), (1, false, 123)],
  [(1, false, 128), (1, false, 140), (1, false, 141), (1, false, 143), (1, true, 3), (1, true, 4), (2, false,
   18), (1, true, 19), (1, true, 23), (2, false, 31), (1, true, 32), (1, true, 47), (1, false, 52), (1, true,
   55), (2, false, 79)],
  [(1, true, 97), (1, true, 101), (1, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_237 : List (List (Nat × Bool × Nat)) := [
  [(13, false, 2), (38, false, 5), (8, false, 6), (1, false, 10), (2, false, 11), (4, false, 25), (25, false,
   39), (21, false, 40), (18, false, 45), (4, false, 50), (13, false, 67), (2, false, 69), (13, false, 92), (4,
   false, 105), (8, false, 110)],
  [(12, false, 111), (12, false, 115), (1, false, 116), (5, false, 118), (13, false, 119), (5, false, 122), (12,
   false, 123), (21, false, 128), (7, false, 129), (17, false, 140), (17, false, 141), (4, false, 142), (13,
   false, 143), (13, true, 3), (13, true, 4)],
  [(16, false, 18), (13, true, 19), (4, true, 22), (13, true, 23), (16, false, 31), (13, true, 32), (4, false,
   35), (13, true, 48), (7, false, 52), (4, true, 53), (6, true, 54), (13, true, 55), (25, false, 76), (26,
   false, 79), (4, false, 96)],
  [(13, true, 97), (4, true, 98), (4, false, 100), (9, true, 101), (5, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_238 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (10, false, 5), (4, false, 6), (1, false, 10), (1, false, 15), (2, false, 25), (5, false, 39),
   (5, false, 50), (2, false, 65), (3, false, 67), (1, false, 109), (2, false, 110), (1, false, 111), (1, false,
   118), (4, false, 119)],
  [(3, false, 126), (6, false, 128), (2, false, 132), (2, false, 133), (6, false, 140), (6, false, 141), (6,
   false, 142), (3, false, 143), (4, true, 3), (4, true, 4), (5, false, 18), (4, true, 19), (2, true, 22), (4,
   true, 23), (5, false, 31)],
  [(4, true, 32), (5, false, 35), (5, false, 44), (1, true, 52), (2, false, 53), (1, true, 54), (4, true, 55),
   (2, false, 76), (3, false, 79), (3, false, 88), (3, false, 89), (3, false, 90), (4, false, 100), (4, true,
   101), (1, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_239 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (18, false, 5), (6, false, 6), (2, false, 25), (8, false, 27), (6, false, 30), (12, false, 39),
   (12, false, 50), (6, false, 67), (3, false, 69), (6, false, 92), (6, false, 111), (6, false, 115), (2, false,
   118), (6, false, 119)],
  [(6, false, 123), (6, false, 128), (6, false, 140), (6, false, 141), (2, false, 143), (6, true, 3), (6, true,
   4), (6, false, 18), (6, true, 19), (2, true, 22), (6, true, 23), (6, false, 31), (6, true, 32), (12, false,
   35), (12, false, 44)],
  [(6, true, 52), (4, true, 54), (6, true, 55), (12, false, 76), (12, false, 79), (6, false, 88), (12, false,
   89), (12, false, 90), (6, true, 97), (4, true, 98), (12, false, 100), (6, true, 101), (2, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_240 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 2), (16, false, 5), (4, false, 6), (1, false, 10), (2, false, 11), (4, false, 25), (8, false, 39),
   (4, false, 40), (8, false, 43), (4, false, 45), (4, false, 50), (2, false, 64), (2, false, 67), (4, false,
   77), (8, false, 78)],
  [(4, false, 93), (4, false, 113), (4, false, 137), (4, false, 140), (2, false, 141), (4, false, 142), (8, true,
   3), (8, true, 4), (6, false, 18), (8, true, 19), (4, true, 22), (8, true, 23), (6, false, 31), (8, true, 32),
   (4, false, 35)],
  [(8, true, 47), (2, false, 52), (4, true, 53), (8, true, 54), (8, true, 55), (4, false, 76), (4, false, 100),
   (4, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_241 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 2), (16, false, 5), (4, false, 6), (1, false, 10), (2, false, 11), (4, false, 25), (4, false, 27),
   (4, false, 29), (8, false, 39), (4, false, 40), (12, false, 45), (4, false, 50), (2, false, 64), (2, false,
   67), (4, false, 77)],
  [(8, false, 78), (4, false, 93), (4, false, 113), (8, true, 3), (8, true, 4), (6, false, 18), (8, true, 19),
   (4, true, 22), (8, true, 23), (6, false, 31), (8, true, 32), (4, false, 35), (8, true, 48), (2, false, 52),
   (8, true, 53)],
  [(8, true, 54), (8, true, 55), (4, false, 76), (4, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_242 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 2), (20, false, 5), (8, false, 6), (1, false, 10), (2, false, 11), (4, false, 25), (4, false, 29),
   (8, false, 39), (8, false, 40), (8, false, 43), (6, false, 64), (4, false, 67), (2, false, 69), (8, false,
   78), (4, false, 109)],
  [(4, false, 110), (4, false, 113), (4, false, 126), (4, false, 127), (8, false, 128), (4, false, 134), (8,
   false, 140), (8, false, 141), (8, false, 143), (4, false, 144), (8, true, 3), (8, true, 4), (10, false, 18),
   (8, true, 19), (4, true, 22)],
  [(8, true, 23), (10, false, 31), (8, true, 32), (8, true, 47), (6, false, 52), (4, true, 53), (2, true, 54),
   (8, true, 55), (2, false, 76), (4, true, 96), (8, true, 97), (4, true, 98), (4, false, 100), (4, true, 101),
   (4, true, 102)],
  [(4, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_243 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 2), (20, false, 5), (8, false, 6), (1, false, 10), (2, false, 11), (4, false, 25), (8, false, 39),
   (8, false, 40), (4, false, 43), (8, false, 45), (4, false, 50), (2, false, 64), (4, false, 67), (2, false,
   69), (8, false, 78)],
  [(4, false, 113), (4, false, 140), (4, false, 141), (8, true, 3), (8, true, 4), (6, false, 18), (8, true, 19),
   (4, true, 22), (8, true, 23), (6, false, 31), (8, true, 32), (4, false, 35), (8, true, 48), (2, false, 52),
   (4, true, 53)],
  [(6, true, 54), (8, true, 55), (6, false, 76), (4, true, 96), (4, true, 97), (4, true, 98), (4, false, 100),
   (4, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_244 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 2), (16, false, 5), (12, false, 6), (1, false, 10), (2, false, 11), (4, false, 15), (4, false,
   25), (4, false, 27), (4, false, 30), (8, false, 39), (8, false, 50), (12, false, 61), (2, false, 64), (2,
   false, 67), (8, false, 77)],
  [(12, false, 78), (8, false, 93), (20, false, 121), (20, false, 122), (20, false, 136), (4, false, 137), (4,
   false, 139), (4, false, 140), (4, false, 141), (4, false, 142), (12, true, 3), (12, true, 4), (10, false, 18),
   (12, true, 19), (4, true, 22)],
  [(8, true, 23), (10, false, 31), (12, true, 32), (8, false, 35), (8, false, 44), (2, false, 52), (8, true, 53),
   (10, true, 54), (12, true, 55), (12, true, 76), (8, false, 88), (8, false, 89), (12, true, 90), (8, false,
   100), (4, true, 101)],
  [(20, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_245 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (8, false, 5), (6, false, 6), (2, false, 11), (2, false, 25), (4, false, 39), (2, false, 40),
   (2, false, 50), (4, false, 64), (2, false, 67), (1, false, 69), (4, false, 78), (2, false, 114), (6, false,
   121), (6, false, 131)],
  [(6, false, 136), (2, false, 139), (2, false, 140), (2, false, 141), (4, true, 3), (4, true, 4), (6, false,
   18), (4, true, 19), (2, true, 22), (4, true, 23), (6, false, 31), (4, true, 32), (2, false, 35), (2, false,
   44), (2, false, 52)],
  [(2, true, 54), (4, true, 55), (4, true, 76), (2, false, 88), (2, false, 89), (4, true, 90), (4, true, 96), (4,
   true, 97), (4, true, 98), (2, false, 100), (2, true, 101), (6, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_246 : List (List (Nat × Bool × Nat)) := [
  [(23, false, 2), (28, false, 5), (8, false, 6), (1, false, 10), (2, false, 11), (4, false, 25), (4, false, 27),
   (31, false, 39), (16, false, 40), (8, false, 43), (15, false, 45), (13, false, 64), (8, false, 67), (2, false,
   69), (7, false, 77)],
  [(23, false, 78), (7, false, 93), (4, false, 105), (4, false, 106), (19, false, 111), (23, false, 115), (11,
   false, 116), (16, false, 123), (8, false, 129), (4, false, 135), (23, true, 3), (23, true, 4), (25, false,
   18), (23, true, 19), (4, true, 22)],
  [(12, true, 23), (25, false, 31), (23, true, 32), (23, true, 47), (21, false, 52), (23, true, 53), (23, true,
   54), (23, true, 55), (26, false, 76)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_247 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 2), (24, false, 5), (8, false, 6), (1, false, 10), (2, false, 11), (1, false, 15), (4, false, 25),
   (4, false, 27), (16, false, 39), (12, false, 40), (16, false, 45), (4, false, 50), (6, false, 67), (1, false,
   69), (12, false, 78)],
  [(4, false, 105), (8, false, 111), (8, false, 115), (8, false, 123), (4, false, 129), (12, true, 3), (12, true,
   4), (10, false, 18), (12, true, 19), (4, true, 22), (8, true, 23), (10, false, 31), (12, true, 32), (4, false,
   35), (12, true, 48)],
  [(6, false, 52), (12, true, 53), (10, true, 54), (12, true, 55), (18, false, 76), (4, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_248 : List (List (Nat × Bool × Nat)) := [
  [(16, false, 2), (28, false, 5), (8, false, 6), (1, false, 10), (2, false, 11), (2, false, 15), (4, false, 25),
   (4, false, 27), (24, false, 39), (16, false, 40), (10, false, 43), (8, false, 45), (2, false, 50), (8, false,
   67), (16, false, 78)],
  [(4, false, 105), (2, false, 106), (14, false, 111), (16, false, 115), (4, false, 116), (14, false, 123), (6,
   false, 124), (8, false, 129), (2, false, 133), (2, false, 135), (16, true, 3), (16, true, 4), (16, false, 18),
   (16, true, 19), (4, true, 22)],
  [(10, true, 23), (16, false, 31), (16, true, 32), (2, false, 35), (16, true, 47), (12, false, 52), (16, true,
   53), (16, true, 54), (16, true, 55), (26, false, 76), (2, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_249 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 2), (24, false, 5), (8, false, 6), (1, false, 10), (2, false, 11), (1, false, 15), (4, false, 25),
   (4, false, 27), (16, false, 39), (12, false, 40), (16, false, 45), (4, false, 50), (6, false, 67), (1, false,
   69), (12, false, 78)],
  [(4, false, 105), (8, false, 111), (8, false, 115), (12, false, 121), (8, false, 123), (4, false, 124), (4,
   false, 129), (12, true, 3), (12, true, 4), (10, false, 18), (12, true, 19), (4, true, 22), (8, true, 23), (10,
   false, 31), (12, true, 32)],
  [(4, false, 35), (12, true, 48), (6, false, 52), (12, true, 53), (10, true, 54), (12, true, 55), (8, false,
   76), (4, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_250 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 2), (24, false, 5), (12, false, 6), (1, false, 10), (2, false, 11), (1, false, 15), (4, false,
   25), (16, false, 27), (12, false, 30), (16, false, 39), (16, false, 50), (6, false, 67), (3, false, 69), (12,
   false, 78), (8, false, 111)],
  [(8, false, 115), (4, false, 122), (12, false, 123), (12, true, 3), (12, true, 4), (10, false, 18), (12, true,
   19), (4, true, 22), (8, true, 23), (10, false, 31), (12, true, 32), (16, false, 35), (16, false, 44), (6,
   true, 52), (12, true, 53)],
  [(12, true, 54), (12, true, 55), (22, false, 76), (8, false, 88), (16, false, 89), (16, false, 90), (16, false,
   100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_251 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 2), (24, false, 5), (12, false, 6), (1, false, 10), (2, false, 11), (1, false, 15), (4, false,
   25), (12, false, 27), (2, false, 30), (16, false, 39), (16, false, 50), (6, false, 67), (3, false, 69), (12,
   false, 78), (8, false, 110)],
  [(8, false, 111), (8, false, 115), (8, false, 123), (18, false, 126), (18, false, 127), (26, false, 128), (12,
   false, 140), (10, false, 141), (8, false, 143), (12, true, 3), (12, true, 4), (10, false, 18), (12, true, 19),
   (4, true, 22), (8, true, 23)],
  [(10, false, 31), (12, true, 32), (16, false, 35), (16, false, 44), (6, true, 52), (8, true, 53), (10, true,
   54), (12, true, 55), (18, false, 76), (8, false, 88), (16, false, 89), (16, false, 90), (4, true, 96), (12,
   true, 97), (4, true, 98)],
  [(16, false, 100), (4, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_252 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (2, false, 5), (3, false, 6), (1, false, 25), (2, false, 28), (1, false, 29), (1, false, 30),
   (2, false, 39), (2, false, 45), (4, false, 64), (1, false, 67), (2, false, 74), (1, false, 75), (3, false,
   110), (1, false, 114)],
  [(1, false, 115), (1, false, 116), (3, false, 126), (3, false, 128), (1, false, 134), (2, false, 140), (2,
   false, 141), (3, false, 142), (2, true, 3), (2, true, 4), (4, false, 18), (2, true, 19), (1, true, 22), (2,
   true, 23), (4, false, 31)],
  [(2, true, 32), (2, true, 47), (2, false, 52), (2, true, 54), (2, true, 55), (1, true, 100), (1, false, 101),
   (3, false, 102), (3, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_253 : List (List (Nat × Bool × Nat)) := [
  [(5, false, 2), (6, false, 5), (5, false, 6), (1, false, 12), (2, false, 25), (1, false, 26), (3, false, 39),
   (2, false, 40), (10, false, 45), (1, false, 50), (1, false, 61), (2, false, 62), (9, false, 64), (2, false,
   67), (5, false, 74)],
  [(5, false, 75), (2, false, 110), (1, false, 113), (2, false, 128), (2, false, 140), (2, false, 141), (1,
   false, 143), (5, true, 3), (5, true, 4), (7, false, 18), (4, true, 19), (2, true, 22), (3, true, 23), (7,
   false, 31), (4, true, 32)],
  [(1, false, 35), (5, true, 48), (4, false, 52), (1, true, 54), (5, true, 55), (1, false, 100), (1, false, 102),
   (2, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_254 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (4, false, 5), (3, false, 6), (1, false, 25), (4, false, 39), (2, false, 40), (2, false, 45),
   (1, false, 63), (3, false, 64), (2, false, 67), (2, false, 74), (1, false, 75), (2, false, 92), (1, false,
   110), (1, false, 111)],
  [(1, false, 114), (1, false, 115), (1, false, 116), (2, false, 121), (1, false, 122), (1, false, 123), (1,
   false, 140), (1, false, 143), (2, true, 3), (2, true, 4), (4, false, 18), (2, true, 19), (1, true, 22), (2,
   true, 23), (4, false, 31)],
  [(2, true, 32), (2, true, 47), (1, false, 52), (1, false, 53), (1, false, 54), (2, true, 55), (4, false, 79),
   (1, true, 96), (2, true, 97), (2, true, 98), (1, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_255 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (4, false, 5), (3, false, 6), (1, false, 25), (1, false, 29), (2, false, 39), (2, false, 40),
   (4, false, 45), (1, false, 61), (4, false, 64), (2, false, 67), (2, false, 74), (2, false, 92), (3, false,
   110), (1, false, 114)],
  [(1, false, 115), (2, false, 116), (1, false, 122), (2, false, 124), (3, false, 128), (1, false, 130), (1,
   false, 132), (2, false, 134), (1, false, 140), (1, false, 141), (2, false, 143), (2, true, 3), (2, true, 4),
   (4, false, 18), (2, true, 19)],
  [(1, true, 22), (2, true, 23), (4, false, 31), (2, true, 32), (2, true, 48), (3, false, 52), (1, true, 53), (2,
   true, 55), (3, false, 79), (1, false, 96), (2, true, 97), (2, true, 98), (2, true, 100), (2, false, 101), (1,
   false, 102)],
  [(3, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_256 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (12, false, 5), (12, false, 6), (4, false, 11), (4, false, 25), (2, false, 26), (6, false, 39),
   (4, false, 40), (2, false, 50), (4, false, 62), (6, false, 64), (3, false, 67), (1, false, 69), (4, false,
   110), (4, false, 128)],
  [(4, false, 140), (4, false, 141), (2, false, 143), (6, true, 3), (6, true, 4), (10, false, 18), (6, true, 19),
   (4, true, 22), (6, true, 23), (10, false, 31), (6, true, 32), (2, false, 35), (2, false, 44), (4, false, 52),
   (2, true, 54)],
  [(6, true, 55), (2, false, 88), (2, false, 89), (2, false, 90), (2, false, 100), (2, false, 102), (4, false,
   120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_257 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (18, false, 5), (12, false, 6), (4, false, 11), (4, false, 25), (2, false, 26), (4, false, 29),
   (6, false, 39), (12, false, 40), (6, false, 43), (6, false, 61), (6, false, 64), (2, false, 65), (6, false,
   67), (1, false, 69)],
  [(6, false, 92), (12, false, 110), (4, false, 121), (4, false, 122), (4, false, 123), (12, false, 128), (6,
   false, 131), (6, false, 132), (4, false, 140), (4, false, 141), (10, false, 143), (6, true, 3), (6, true, 4),
   (10, false, 18), (4, true, 19)],
  [(4, true, 22), (6, true, 23), (10, false, 31), (4, true, 32), (6, true, 44), (12, false, 52), (6, true, 53),
   (6, true, 55), (6, false, 79), (6, true, 88), (6, true, 89), (6, true, 90), (8, false, 96), (4, true, 97), (4,
   true, 98)],
  [(6, true, 100), (8, false, 101), (2, false, 102), (12, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_258 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (7, false, 5), (2, false, 6), (1, false, 25), (1, false, 27), (5, false, 29), (6, false, 39),
   (1, false, 43), (6, false, 45), (1, false, 50), (1, false, 62), (11, false, 64), (3, false, 67), (6, false,
   74), (6, false, 75)],
  [(1, false, 113), (4, false, 118), (4, false, 119), (4, false, 128), (4, false, 140), (4, false, 141), (3,
   false, 142), (4, false, 143), (6, true, 3), (6, true, 4), (11, false, 18), (6, true, 19), (1, true, 22), (6,
   true, 23), (11, false, 31)],
  [(6, true, 32), (1, false, 35), (6, true, 47), (4, false, 52), (6, true, 55), (5, false, 79), (1, false, 100),
   (4, true, 101), (4, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_259 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (8, false, 5), (4, false, 6), (2, false, 25), (4, false, 39), (2, false, 40), (12, false, 45),
   (2, false, 50), (2, false, 61), (4, false, 62), (10, false, 64), (3, false, 67), (6, false, 74), (6, false,
   75), (2, false, 110)],
  [(2, false, 113), (2, false, 119), (4, false, 128), (4, false, 140), (4, false, 141), (2, false, 143), (6,
   true, 3), (6, true, 4), (8, false, 18), (6, true, 19), (2, true, 22), (4, true, 23), (8, false, 31), (6, true,
   32), (2, false, 35)],
  [(6, true, 48), (4, false, 52), (2, true, 54), (6, true, 55), (2, false, 79), (2, false, 100), (2, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_260 : List (List (Nat × Bool × Nat)) := [
  [(7, false, 2), (14, false, 5), (3, false, 6), (1, false, 25), (1, false, 27), (1, false, 28), (11, false, 39),
   (4, false, 40), (7, false, 45), (13, false, 64), (7, false, 67), (7, false, 74), (6, false, 75), (7, false,
   92), (3, false, 109)],
  [(4, false, 111), (1, false, 115), (1, false, 116), (7, false, 118), (4, false, 119), (11, false, 121), (10,
   false, 122), (10, false, 123), (3, false, 127), (7, false, 128), (7, false, 140), (7, false, 141), (7, false,
   143), (7, true, 3), (7, true, 4)],
  [(17, false, 18), (7, true, 19), (1, true, 22), (7, true, 23), (17, false, 31), (7, true, 32), (7, true, 47),
   (6, false, 52), (3, false, 53), (3, false, 54), (7, true, 55), (15, false, 79), (3, true, 96), (7, true, 97),
   (3, false, 100)],
  [(7, true, 101), (7, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_261 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 2), (2, false, 5), (1, false, 39), (1, false, 40), (2, false, 45), (2, false, 64), (1, false, 67),
   (1, false, 74), (1, false, 75), (1, false, 92), (1, false, 118), (1, false, 119), (1, false, 121), (1, false,
   122), (1, false, 123)],
  [(1, false, 128), (1, false, 140), (1, false, 141), (1, false, 143), (1, true, 3), (1, true, 4), (2, false,
   18), (1, true, 19), (1, true, 23), (2, false, 31), (1, true, 32), (1, true, 48), (1, false, 52), (1, true,
   55), (2, false, 79)],
  [(1, true, 97), (1, true, 101), (1, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_262 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (12, false, 5), (6, false, 6), (2, false, 25), (2, false, 27), (6, false, 39), (6, false, 50),
   (6, false, 64), (3, false, 67), (3, false, 69), (2, false, 118), (6, false, 119), (6, false, 128), (6, false,
   140), (6, false, 141)],
  [(6, false, 142), (6, true, 3), (6, true, 4), (6, false, 18), (6, true, 19), (2, true, 22), (6, true, 23), (6,
   false, 31), (6, true, 32), (6, false, 35), (6, false, 44), (6, true, 54), (6, true, 55), (6, false, 79), (6,
   false, 88)],
  [(6, false, 89), (6, false, 90), (6, false, 100), (6, true, 101), (2, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_263 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (18, false, 5), (6, false, 6), (2, false, 25), (9, false, 27), (9, false, 39), (9, false, 50),
   (6, false, 64), (6, false, 67), (3, false, 69), (6, false, 92), (3, false, 109), (1, false, 110), (3, false,
   111), (5, false, 118)],
  [(6, false, 119), (7, false, 121), (7, false, 122), (7, false, 123), (7, false, 127), (14, false, 128), (6,
   false, 140), (6, false, 141), (4, false, 143), (6, true, 3), (6, true, 4), (9, false, 18), (6, true, 19), (2,
   true, 22), (6, true, 23)],
  [(9, false, 31), (6, true, 32), (9, false, 35), (9, false, 44), (3, true, 52), (1, true, 53), (3, true, 54),
   (6, true, 55), (19, false, 79), (9, false, 88), (9, false, 89), (9, false, 90), (1, false, 96), (6, true, 97),
   (12, false, 100)],
  [(5, true, 101), (5, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_264 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (3, false, 5), (2, false, 6), (1, false, 25), (1, false, 27), (4, false, 39), (1, false, 43),
   (4, false, 45), (1, false, 50), (7, false, 64), (1, false, 67), (4, false, 74), (4, false, 75), (2, false,
   77), (2, false, 78)],
  [(2, false, 93), (1, false, 106), (1, false, 113), (1, false, 123), (1, false, 131), (4, true, 3), (4, true,
   4), (5, false, 18), (4, true, 19), (1, true, 22), (2, true, 23), (5, false, 31), (4, true, 32), (1, false,
   35), (4, true, 47)],
  [(3, false, 52), (2, true, 53), (2, true, 54), (4, true, 55), (1, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_265 : List (List (Nat × Bool × Nat)) := [
  [(9, false, 2), (8, false, 5), (4, false, 6), (1, false, 10), (2, false, 25), (2, false, 27), (2, false, 29),
   (4, false, 39), (2, false, 40), (14, false, 45), (2, false, 50), (2, false, 61), (10, false, 64), (1, false,
   67), (1, false, 69)],
  [(5, false, 74), (5, false, 75), (7, false, 77), (9, false, 78), (7, false, 93), (2, false, 113), (9, true, 3),
   (9, true, 4), (7, false, 18), (9, true, 19), (2, true, 22), (4, true, 23), (7, false, 31), (9, true, 32), (2,
   false, 35)],
  [(9, true, 48), (5, false, 52), (9, true, 53), (7, true, 54), (9, true, 55), (2, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_266 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (6, false, 5), (6, false, 6), (2, false, 12), (2, false, 25), (4, false, 29), (6, false, 39),
   (6, false, 45), (12, false, 64), (2, false, 67), (6, false, 74), (6, false, 75), (3, false, 78), (1, false,
   110), (3, false, 114)],
  [(1, false, 126), (1, false, 127), (2, false, 139), (3, false, 140), (3, false, 141), (3, false, 143), (2,
   false, 144), (6, true, 3), (6, true, 4), (12, false, 18), (4, true, 19), (2, true, 22), (6, true, 23), (12,
   false, 31), (4, true, 32)],
  [(6, true, 47), (6, false, 52), (2, false, 53), (2, false, 54), (6, true, 55), (5, true, 96), (6, true, 97),
   (5, true, 98), (2, true, 101), (2, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_267 : List (List (Nat × Bool × Nat)) := [
  [(21, false, 2), (22, false, 5), (11, false, 6), (3, false, 12), (4, false, 25), (11, false, 39), (10, false,
   40), (42, false, 45), (1, false, 50), (1, false, 61), (41, false, 64), (9, false, 67), (21, false, 74), (21,
   false, 75), (18, false, 78)],
  [(9, false, 110), (1, false, 113), (8, false, 114), (6, false, 122), (6, false, 123), (9, false, 126), (9,
   false, 127), (13, false, 128), (13, false, 140), (13, false, 141), (12, false, 143), (21, true, 3), (21, true,
   4), (31, false, 18), (18, true, 19)],
  [(4, true, 22), (11, true, 23), (31, false, 31), (18, true, 32), (1, false, 35), (21, true, 48), (20, false,
   52), (6, true, 53), (7, true, 54), (21, true, 55), (12, true, 96), (21, true, 97), (12, true, 98), (1, false,
   100), (4, true, 101)],
  [(3, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_268 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (8, false, 5), (6, false, 6), (2, false, 25), (2, false, 27), (4, false, 39), (2, false, 40),
   (2, false, 50), (6, false, 64), (1, false, 67), (3, false, 69), (4, false, 77), (6, false, 78), (4, false,
   93), (2, false, 121)],
  [(2, false, 122), (2, false, 123), (6, true, 3), (6, true, 4), (4, false, 18), (6, true, 19), (2, true, 22),
   (4, true, 23), (4, false, 31), (6, true, 32), (2, false, 35), (2, false, 44), (4, false, 52), (6, true, 53),
   (6, true, 54)],
  [(6, true, 55), (2, false, 88), (2, false, 89), (2, false, 90), (2, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_269 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (8, false, 5), (6, false, 6), (2, false, 11), (2, false, 25), (2, false, 27), (4, false, 39),
   (4, false, 50), (4, false, 64), (2, false, 67), (1, false, 69), (4, false, 78), (2, false, 114), (2, false,
   126), (2, false, 127)],
  [(2, false, 128), (2, false, 140), (2, false, 141), (4, true, 3), (4, true, 4), (6, false, 18), (4, true, 19),
   (2, true, 22), (4, true, 23), (6, false, 31), (4, true, 32), (4, false, 35), (4, false, 44), (2, true, 54),
   (4, true, 55)],
  [(4, false, 88), (4, false, 89), (4, false, 90), (4, true, 96), (4, true, 97), (4, true, 98), (4, false, 100),
   (2, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_270 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 2), (16, false, 5), (10, false, 6), (1, false, 8), (2, false, 12), (6, false, 25), (10, false,
   28), (4, false, 30), (12, false, 39), (4, false, 40), (4, false, 43), (8, false, 45), (3, false, 70), (10,
   false, 110), (12, false, 121)],
  [(18, false, 122), (6, false, 123), (4, false, 125), (12, false, 126), (10, false, 128), (12, false, 130), (12,
   false, 131), (12, false, 136), (14, false, 138), (14, false, 139), (8, false, 140), (10, false, 141), (8,
   false, 142), (12, true, 3), (4, true, 4)],
  [(2, true, 18), (6, true, 22), (12, true, 23), (2, true, 33), (12, true, 47), (12, true, 54), (12, true, 76),
   (12, true, 79), (10, false, 102), (12, false, 117), (14, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_271 : List (List (Nat × Bool × Nat)) := [
  [(5, false, 2), (6, false, 5), (4, false, 6), (2, false, 25), (1, false, 26), (2, false, 30), (1, false, 37),
   (3, false, 39), (2, false, 40), (6, false, 45), (1, false, 50), (2, false, 70), (4, false, 110), (1, false,
   113), (6, false, 121)],
  [(6, false, 122), (1, false, 125), (5, false, 126), (4, false, 128), (5, false, 130), (6, false, 131), (6,
   false, 136), (5, false, 138), (5, false, 139), (4, false, 140), (4, false, 141), (4, false, 142), (3, false,
   143), (4, false, 144), (5, true, 3)],
  [(2, true, 18), (2, true, 22), (3, true, 23), (2, true, 33), (5, true, 48), (1, true, 54), (1, true, 55), (5,
   true, 76), (5, true, 79), (1, false, 100), (1, false, 102), (6, false, 117), (5, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_272 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (6, false, 5), (4, false, 6), (2, false, 25), (2, false, 26), (4, false, 29), (2, false, 39),
   (2, false, 45), (2, false, 67), (1, false, 70), (2, false, 92), (4, false, 109), (4, false, 110), (4, false,
   122), (4, false, 124)],
  [(2, false, 125), (6, false, 126), (4, false, 128), (4, false, 130), (4, false, 131), (4, false, 132), (4,
   false, 133), (4, false, 134), (2, false, 140), (2, false, 141), (6, false, 143), (8, false, 144), (2, true,
   3), (2, true, 4), (2, true, 18)],
  [(2, true, 19), (2, true, 22), (2, true, 23), (2, true, 32), (2, true, 33), (2, true, 47), (2, true, 52), (2,
   true, 53), (2, false, 54), (6, false, 55), (2, true, 76), (2, true, 79), (2, false, 96), (2, true, 97), (2,
   false, 101)],
  [(2, true, 102), (4, false, 117), (6, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_273 : List (List (Nat × Bool × Nat)) := [
  [(18, false, 2), (54, false, 5), (36, false, 6), (3, false, 8), (8, false, 12), (1, false, 17), (14, false,
   25), (20, false, 26), (32, false, 29), (8, false, 39), (8, false, 40), (24, false, 45), (10, false, 67), (9,
   false, 70), (18, false, 92)],
  [(2, false, 107), (38, false, 109), (36, false, 110), (38, false, 122), (38, false, 124), (8, false, 125), (38,
   false, 126), (38, false, 128), (38, false, 130), (38, false, 131), (38, false, 132), (38, false, 133), (38,
   false, 134), (10, false, 140), (16, false, 141)],
  [(54, false, 143), (60, false, 144), (18, true, 3), (18, true, 4), (16, true, 18), (2, true, 19), (14, true,
   22), (8, true, 23), (2, true, 32), (16, true, 33), (18, true, 48), (18, true, 53), (26, false, 54), (38,
   false, 55), (18, true, 76)],
  [(18, true, 79), (20, false, 96), (18, true, 97), (20, false, 101), (18, true, 102), (38, false, 117), (42,
   false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_274 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 2), (24, false, 5), (24, false, 6), (1, false, 8), (6, false, 12), (2, false, 17), (8, false, 25),
   (12, false, 26), (22, false, 28), (10, false, 30), (4, false, 39), (4, false, 40), (6, false, 70), (16, false,
   109), (18, false, 110)],
  [(16, false, 122), (16, false, 124), (18, false, 126), (18, false, 128), (4, false, 131), (2, false, 132), (4,
   false, 133), (18, false, 138), (18, false, 139), (18, false, 140), (16, false, 141), (18, false, 142), (12,
   true, 3), (12, true, 4), (8, true, 18)],
  [(8, true, 22), (4, true, 23), (8, true, 33), (12, true, 52), (4, false, 53), (12, true, 54), (14, false, 55),
   (12, true, 76), (12, true, 79), (12, false, 88), (4, true, 89), (12, false, 100), (18, false, 102), (16,
   false, 117), (18, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_275 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 2), (36, false, 5), (24, false, 6), (1, false, 8), (6, false, 12), (8, false, 25), (4, false, 26),
   (26, false, 29), (14, false, 39), (14, false, 40), (4, false, 65), (8, false, 67), (6, false, 70), (12, false,
   92), (10, false, 109)],
  [(24, false, 110), (4, false, 121), (14, false, 122), (24, false, 128), (26, false, 130), (26, false, 131),
   (20, false, 132), (22, false, 133), (8, false, 134), (8, false, 140), (6, false, 141), (30, false, 143), (12,
   true, 3), (12, true, 4), (8, true, 22)],
  [(12, true, 23), (12, false, 52), (12, true, 53), (12, false, 54), (8, false, 55), (12, true, 76), (12, false,
   79), (12, true, 88), (12, true, 89), (16, false, 96), (8, true, 97), (12, true, 100), (16, false, 101), (6,
   true, 102), (14, false, 117)],
  [(24, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_276 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (8, false, 5), (2, false, 6), (2, false, 25), (2, false, 28), (4, false, 39), (2, false, 40),
   (2, false, 43), (2, false, 45), (1, false, 67), (1, false, 70), (2, false, 105), (2, false, 109), (2, false,
   110), (2, false, 113)],
  [(2, false, 119), (4, false, 122), (4, false, 128), (4, false, 134), (4, false, 140), (4, false, 141), (4,
   false, 142), (4, true, 3), (2, true, 4), (2, true, 19), (2, true, 22), (4, true, 23), (2, true, 32), (4, true,
   47), (4, true, 54)],
  [(2, false, 79), (2, false, 100), (2, true, 101), (2, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_277 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (8, false, 5), (2, false, 6), (2, false, 25), (2, false, 37), (4, false, 39), (2, false, 40),
   (6, false, 45), (2, false, 50), (1, false, 67), (1, false, 70), (2, false, 110), (2, false, 113), (2, false,
   119), (4, false, 128)],
  [(4, false, 140), (4, false, 141), (4, false, 142), (4, true, 3), (2, true, 4), (2, true, 19), (2, true, 22),
   (4, true, 23), (2, true, 32), (4, true, 48), (4, true, 54), (2, true, 55), (2, false, 76), (2, false, 79), (2,
   false, 100)],
  [(2, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_278 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (14, false, 5), (2, false, 6), (2, false, 25), (2, false, 28), (4, false, 29), (8, false, 39),
   (6, false, 40), (2, false, 43), (2, false, 45), (4, false, 61), (4, false, 67), (1, false, 70), (4, false,
   92), (4, false, 109)],
  [(2, false, 110), (2, false, 111), (2, false, 113), (2, false, 118), (4, false, 119), (4, false, 121), (6,
   false, 122), (2, false, 124), (2, false, 126), (6, false, 128), (6, false, 130), (2, false, 134), (4, false,
   136), (6, false, 140), (6, false, 141)],
  [(2, false, 142), (2, false, 143), (4, true, 3), (4, true, 4), (2, false, 18), (4, true, 19), (2, true, 22),
   (4, true, 23), (4, true, 32), (2, false, 33), (4, true, 47), (2, true, 53), (4, true, 54), (4, true, 76), (6,
   false, 79)],
  [(4, true, 97), (4, false, 100), (4, true, 101), (2, true, 102), (6, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_279 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (7, false, 5), (2, false, 6), (1, false, 25), (2, false, 29), (3, false, 39), (3, false, 40),
   (2, false, 45), (2, false, 67), (1, false, 70), (2, false, 92), (2, false, 109), (1, false, 110), (1, false,
   111), (1, false, 113)],
  [(1, false, 118), (2, false, 119), (2, false, 121), (3, false, 122), (1, false, 126), (3, false, 128), (2,
   false, 130), (2, false, 131), (1, false, 134), (2, false, 136), (3, false, 140), (3, false, 141), (1, false,
   142), (2, false, 143), (1, false, 144)],
  [(2, true, 3), (2, true, 4), (1, false, 18), (2, true, 19), (1, true, 22), (2, true, 23), (2, true, 32), (1,
   false, 33), (2, true, 48), (1, true, 54), (2, true, 76), (3, false, 79), (2, true, 97), (2, false, 100), (2,
   true, 101)],
  [(2, true, 102), (3, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_280 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (12, false, 5), (6, false, 6), (2, false, 15), (2, false, 25), (2, false, 26), (2, false, 37),
   (2, false, 39), (2, false, 50), (3, false, 67), (1, false, 70), (8, false, 109), (6, false, 118), (6, false,
   119), (2, false, 121)],
  [(10, false, 122), (8, false, 124), (6, false, 128), (2, false, 131), (6, false, 140), (6, false, 141), (6,
   false, 142), (6, false, 143), (6, true, 3), (6, true, 4), (6, true, 19), (2, true, 22), (2, true, 23), (6,
   true, 32), (2, false, 44)],
  [(6, true, 52), (4, false, 55), (6, true, 76), (6, false, 79), (10, false, 88), (2, false, 89), (10, false,
   100), (6, true, 101), (6, true, 102), (10, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_281 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (18, false, 5), (6, false, 6), (1, false, 15), (2, false, 25), (2, false, 27), (4, false, 28),
   (6, false, 29), (4, false, 39), (4, false, 40), (6, false, 67), (2, false, 70), (6, false, 92), (10, false,
   109), (6, false, 118)],
  [(6, false, 119), (10, false, 122), (10, false, 124), (6, false, 128), (2, false, 131), (2, false, 132), (2,
   false, 133), (6, false, 140), (6, false, 141), (4, false, 143), (6, true, 3), (6, true, 4), (6, true, 19), (2,
   true, 22), (4, true, 23)],
  [(6, true, 32), (6, true, 52), (2, true, 54), (8, false, 55), (6, true, 76), (12, false, 79), (8, false, 88),
   (2, true, 89), (6, true, 97), (8, false, 100), (6, true, 101), (6, true, 102), (10, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_282 : List (List (Nat × Bool × Nat)) := [
  [(16, false, 2), (16, false, 5), (16, false, 6), (6, false, 12), (8, false, 25), (16, false, 39), (16, false,
   45), (1, false, 67), (4, false, 105), (4, false, 106), (16, false, 110), (8, false, 114), (12, false, 115),
   (8, false, 116), (12, false, 124)],
  [(16, false, 128), (8, false, 132), (8, false, 133), (12, false, 134), (12, false, 135), (8, false, 140), (8,
   false, 141), (8, false, 142), (4, false, 143), (4, false, 144), (16, true, 3), (8, true, 4), (2, true, 19),
   (8, true, 22), (16, true, 23)],
  [(2, true, 32), (16, true, 47), (4, true, 54), (8, false, 55), (2, false, 76), (8, true, 100), (8, false, 101),
   (12, false, 102), (16, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_283 : List (List (Nat × Bool × Nat)) := [
  [(5, false, 2), (6, false, 5), (4, false, 6), (2, false, 25), (1, false, 26), (1, false, 30), (6, false, 37),
   (3, false, 39), (2, false, 40), (6, false, 45), (1, false, 50), (2, false, 70), (3, false, 110), (1, false,
   113), (2, false, 125)],
  [(5, false, 126), (3, false, 128), (5, false, 138), (5, false, 139), (3, false, 140), (3, false, 141), (3,
   false, 142), (4, false, 144), (5, true, 3), (2, true, 18), (2, true, 22), (3, true, 23), (2, true, 33), (5,
   true, 48), (3, true, 54)],
  [(1, true, 55), (1, false, 76), (5, true, 79), (1, false, 100), (1, false, 102), (5, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_284 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (8, false, 5), (6, false, 6), (2, false, 12), (2, false, 25), (2, false, 27), (4, false, 39),
   (4, false, 45), (3, false, 67), (2, false, 73), (4, false, 92), (6, false, 110), (4, false, 115), (4, false,
   116), (4, false, 122)],
  [(4, false, 123), (8, false, 124), (6, false, 128), (4, false, 132), (4, false, 133), (4, false, 134), (4,
   false, 135), (2, false, 143), (2, false, 144), (4, true, 3), (4, true, 4), (2, true, 19), (2, true, 22), (4,
   true, 23), (2, true, 32)],
  [(4, true, 47), (4, true, 53), (2, true, 54), (4, false, 55), (4, false, 79), (6, false, 96), (4, true, 100),
   (6, false, 101), (4, false, 102), (6, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_285 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (8, false, 5), (6, false, 6), (2, false, 12), (2, false, 25), (2, false, 27), (4, false, 39),
   (4, false, 40), (8, false, 45), (3, false, 67), (2, false, 73), (4, false, 92), (6, false, 110), (4, false,
   115), (4, false, 116)],
  [(4, false, 122), (4, false, 123), (8, false, 124), (6, false, 128), (4, false, 132), (4, false, 133), (4,
   false, 134), (4, false, 135), (2, false, 143), (2, false, 144), (4, true, 3), (4, true, 4), (2, true, 19), (2,
   true, 22), (4, true, 23)],
  [(2, true, 32), (4, true, 48), (4, true, 53), (2, true, 54), (4, false, 55), (4, false, 79), (6, false, 96),
   (4, true, 100), (6, false, 101), (4, false, 102), (6, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_286 : List (List (Nat × Bool × Nat)) := [
  [(10, false, 2), (12, false, 5), (10, false, 6), (4, false, 25), (2, false, 26), (12, false, 37), (6, false,
   39), (4, false, 40), (2, false, 50), (5, false, 70), (4, false, 110), (2, false, 113), (4, false, 126), (4,
   false, 128), (4, false, 140)],
  [(4, false, 141), (4, false, 142), (2, false, 143), (10, true, 3), (4, true, 18), (4, true, 22), (6, true, 23),
   (4, true, 33), (2, false, 44), (2, true, 54), (2, true, 55), (2, false, 76), (2, false, 100), (2, false, 102),
   (4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_287 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 2), (36, false, 5), (24, false, 6), (6, false, 12), (8, false, 25), (4, false, 26), (8, false,
   27), (12, false, 39), (24, false, 40), (12, false, 43), (12, false, 61), (12, false, 65), (9, false, 67), (6,
   false, 70), (12, false, 92)],
  [(24, false, 110), (12, false, 115), (12, false, 122), (24, false, 123), (12, false, 124), (24, false, 126),
   (24, false, 128), (12, false, 132), (10, false, 135), (8, false, 143), (12, true, 3), (12, true, 4), (6,
   false, 19), (8, true, 22), (12, true, 23)],
  [(6, false, 32), (12, true, 44), (12, false, 52), (12, true, 53), (4, true, 54), (24, false, 76), (12, true,
   79), (12, true, 88), (12, true, 89), (24, false, 96), (12, true, 100), (24, false, 101), (16, false, 102),
   (24, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_288 : List (List (Nat × Bool × Nat)) := [
  [(15, false, 2), (16, false, 5), (4, false, 6), (1, false, 8), (2, false, 12), (4, false, 25), (4, false, 37),
   (19, false, 39), (4, false, 40), (15, false, 45), (2, false, 67), (4, false, 105), (4, false, 106), (4, false,
   110), (7, false, 111)],
  [(11, false, 115), (7, false, 116), (4, false, 119), (8, false, 128), (4, false, 134), (4, false, 135), (8,
   false, 140), (8, false, 141), (8, false, 142), (4, false, 143), (15, true, 3), (8, true, 4), (4, false, 18),
   (4, true, 19), (4, true, 22)],
  [(12, true, 23), (4, true, 32), (4, false, 33), (15, true, 47), (2, true, 54), (2, true, 55), (2, false, 76),
   (4, false, 79), (4, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_289 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (8, false, 5), (2, false, 6), (2, false, 25), (2, false, 37), (4, false, 39), (2, false, 40),
   (6, false, 45), (2, false, 50), (1, false, 67), (1, false, 70), (2, false, 110), (2, false, 113), (2, false,
   119), (4, false, 128)],
  [(4, false, 140), (4, false, 141), (4, false, 142), (2, false, 143), (4, true, 3), (2, true, 4), (2, true, 19),
   (2, true, 22), (4, true, 23), (2, true, 32), (4, true, 48), (4, true, 54), (2, true, 55), (2, false, 76), (2,
   false, 79)],
  [(2, false, 100), (2, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_290 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 2), (2, false, 5), (2, false, 39), (1, false, 40), (1, false, 45), (1, false, 67), (1, false, 92),
   (1, false, 111), (1, false, 115), (1, false, 116), (1, false, 118), (1, false, 119), (1, false, 123), (1,
   false, 128), (1, false, 140)],
  [(1, false, 141), (1, false, 143), (1, true, 3), (1, true, 4), (1, false, 18), (1, true, 19), (1, true, 23),
   (1, true, 32), (1, false, 33), (1, true, 47), (1, false, 76), (2, false, 79), (1, true, 97), (1, true, 101),
   (1, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_291 : List (List (Nat × Bool × Nat)) := [
  [(10, false, 2), (22, false, 5), (4, false, 6), (2, false, 12), (2, false, 25), (2, false, 29), (2, false, 37),
   (16, false, 39), (14, false, 40), (20, false, 45), (2, false, 50), (9, false, 67), (10, false, 92), (2, false,
   105), (4, false, 110)],
  [(10, false, 111), (10, false, 115), (8, false, 116), (2, false, 118), (6, false, 119), (10, false, 128), (8,
   false, 140), (8, false, 141), (6, false, 143), (10, true, 3), (10, true, 4), (6, false, 18), (8, true, 19),
   (2, true, 22), (6, true, 23)],
  [(8, true, 32), (6, false, 33), (10, true, 48), (2, true, 53), (4, true, 54), (2, true, 55), (2, false, 76),
   (16, false, 79), (2, false, 96), (8, true, 97), (2, false, 100), (4, true, 101), (2, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_292 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (10, false, 5), (4, false, 6), (2, false, 25), (10, false, 37), (5, false, 39), (2, false, 40),
   (3, false, 50), (2, false, 67), (2, false, 70), (1, false, 91), (1, false, 109), (2, false, 110), (1, false,
   111), (2, false, 113)],
  [(1, false, 118), (4, false, 119), (6, false, 128), (6, false, 140), (6, false, 141), (6, false, 142), (2,
   false, 143), (4, true, 3), (4, true, 4), (1, false, 18), (4, true, 19), (2, true, 22), (4, true, 23), (4,
   true, 32), (1, false, 33)],
  [(3, false, 44), (1, true, 52), (4, true, 54), (2, true, 55), (2, false, 76), (4, false, 79), (1, false, 88),
   (1, false, 89), (4, false, 100), (4, true, 101), (1, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_293 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (18, false, 5), (6, false, 6), (2, false, 25), (18, false, 37), (10, false, 39), (8, false,
   40), (2, false, 50), (6, false, 67), (3, false, 70), (2, false, 80), (6, false, 92), (2, false, 109), (2,
   false, 110), (2, false, 111)],
  [(4, false, 118), (6, false, 119), (2, false, 123), (4, false, 124), (2, false, 126), (8, false, 128), (8,
   false, 140), (8, false, 141), (2, false, 142), (6, false, 143), (6, true, 3), (6, true, 4), (2, false, 18),
   (6, true, 19), (2, true, 22)],
  [(6, true, 23), (6, true, 32), (2, false, 33), (2, false, 44), (2, true, 52), (2, true, 54), (4, false, 76),
   (10, false, 79), (2, false, 88), (6, true, 97), (4, false, 100), (6, true, 101), (4, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_294 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (3, false, 5), (1, false, 25), (2, false, 39), (2, false, 45), (2, false, 77), (2, false, 78),
   (2, false, 93), (1, false, 109), (1, false, 113), (2, false, 121), (4, false, 122), (2, false, 130), (2,
   false, 131), (1, false, 134)],
  [(2, false, 136), (1, false, 140), (1, false, 144), (2, true, 3), (2, true, 4), (2, true, 19), (1, true, 22),
   (2, true, 23), (2, true, 32), (2, true, 47), (2, true, 53), (2, true, 54), (2, true, 76), (1, false, 100), (1,
   true, 101)],
  [(1, true, 102), (3, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_295 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 2), (8, false, 5), (2, false, 6), (2, false, 25), (2, false, 27), (2, false, 29), (2, false, 37),
   (4, false, 39), (2, false, 40), (10, false, 45), (2, false, 50), (1, false, 67), (1, false, 70), (6, false,
   77), (8, false, 78)],
  [(6, false, 93), (2, false, 113), (10, false, 121), (10, false, 122), (10, false, 130), (10, false, 131), (10,
   false, 136), (4, true, 3), (8, true, 4), (8, true, 19), (2, true, 22), (4, true, 23), (8, true, 32), (8, true,
   48), (8, true, 53)],
  [(8, true, 54), (2, true, 55), (8, true, 76), (2, false, 100), (10, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_296 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (10, false, 5), (2, false, 6), (2, false, 25), (4, false, 39), (2, false, 40), (2, false, 43),
   (2, false, 45), (2, false, 67), (1, false, 70), (4, false, 78), (4, false, 109), (2, false, 113), (8, false,
   121), (12, false, 122)],
  [(6, false, 123), (4, false, 130), (4, false, 131), (2, false, 132), (2, false, 133), (4, false, 134), (4,
   false, 143), (4, false, 144), (4, true, 3), (4, true, 4), (4, true, 19), (2, true, 22), (4, true, 23), (4,
   true, 32), (4, true, 47)],
  [(4, true, 53), (2, false, 55), (4, true, 76), (2, false, 100), (4, true, 102), (6, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_297 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (10, false, 5), (2, false, 6), (2, false, 25), (2, false, 29), (4, false, 39), (4, false, 40),
   (6, false, 45), (2, false, 67), (1, false, 70), (4, false, 78), (2, false, 109), (2, false, 113), (4, false,
   121), (6, false, 122)],
  [(2, false, 124), (6, false, 130), (4, false, 131), (2, false, 134), (2, false, 136), (2, false, 140), (2,
   false, 143), (2, false, 144), (4, true, 3), (4, true, 4), (4, true, 19), (2, true, 22), (4, true, 23), (4,
   true, 32), (4, true, 48)],
  [(4, true, 53), (2, true, 54), (4, true, 76), (2, true, 96), (2, true, 97), (2, false, 100), (2, true, 101),
   (2, true, 102), (6, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_298 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (6, false, 5), (6, false, 6), (2, false, 25), (4, false, 26), (2, false, 27), (6, false, 37),
   (3, false, 70), (6, false, 77), (6, false, 78), (6, false, 93), (6, false, 109), (6, false, 122), (6, false,
   124), (2, false, 143)],
  [(2, false, 144), (6, true, 3), (6, true, 4), (6, true, 18), (6, true, 19), (2, true, 22), (6, true, 32), (6,
   true, 33), (6, true, 52), (6, true, 53), (4, true, 54), (6, false, 55), (6, true, 76), (6, false, 88), (6,
   false, 100)],
  [(2, true, 102), (6, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_299 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (12, false, 5), (6, false, 6), (2, false, 25), (4, false, 26), (4, false, 29), (2, false, 39),
   (2, false, 40), (4, false, 61), (3, false, 67), (3, false, 70), (6, false, 78), (10, false, 109), (10, false,
   122), (10, false, 124)],
  [(4, false, 130), (4, false, 131), (4, false, 132), (6, false, 143), (6, true, 3), (6, true, 4), (6, true, 18),
   (6, true, 19), (2, true, 22), (6, true, 32), (6, true, 33), (6, true, 52), (6, true, 53), (10, false, 55), (6,
   true, 76)],
  [(6, false, 88), (4, true, 89), (6, false, 100), (6, true, 102), (10, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_300 : List (List (Nat × Bool × Nat)) := [
  [(5, false, 2), (5, false, 5), (2, false, 6), (1, false, 25), (5, false, 37), (5, false, 39), (2, false, 40),
   (3, false, 43), (3, false, 45), (1, false, 50), (1, false, 67), (1, false, 70), (3, false, 77), (5, false,
   78), (3, false, 93)],
  [(1, false, 105), (3, false, 111), (3, false, 115), (2, false, 116), (1, false, 123), (1, false, 124), (5,
   true, 3), (5, true, 4), (5, true, 19), (1, true, 22), (2, true, 23), (5, true, 32), (5, true, 47), (5, true,
   53), (5, true, 54)],
  [(1, true, 55), (2, false, 76), (1, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_301 : List (List (Nat × Bool × Nat)) := [
  [(7, false, 2), (9, false, 5), (2, false, 6), (1, false, 25), (9, false, 37), (7, false, 39), (6, false, 40),
   (12, false, 45), (1, false, 50), (1, false, 65), (3, false, 67), (1, false, 70), (1, false, 77), (6, false,
   78), (1, false, 93)],
  [(1, false, 105), (1, false, 110), (5, false, 111), (5, false, 115), (4, false, 116), (1, false, 119), (1,
   false, 126), (2, false, 128), (2, false, 140), (2, false, 141), (2, false, 142), (7, true, 3), (7, true, 4),
   (6, true, 19), (1, true, 22)],
  [(2, true, 23), (6, true, 32), (7, true, 48), (5, true, 53), (7, true, 54), (1, true, 55), (1, false, 76), (1,
   false, 100), (1, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_302 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 2), (10, false, 5), (2, false, 6), (1, false, 8), (2, false, 25), (8, false, 37), (14, false, 39),
   (4, false, 40), (10, false, 45), (2, false, 50), (3, false, 67), (6, false, 78), (2, false, 105), (8, false,
   111), (8, false, 115)],
  [(6, false, 116), (2, false, 140), (2, false, 141), (8, true, 3), (8, true, 4), (2, false, 18), (6, true, 19),
   (2, true, 22), (4, true, 23), (6, true, 32), (2, false, 33), (8, true, 47), (4, true, 53), (4, true, 54), (2,
   true, 55)],
  [(2, false, 76), (2, true, 96), (2, true, 97), (2, false, 100), (2, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_303 : List (List (Nat × Bool × Nat)) := [
  [(84, false, 2), (114, false, 5), (22, false, 6), (1, false, 8), (2, false, 12), (12, false, 25), (108, false,
   37), (90, false, 39), (78, false, 40), (152, false, 45), (12, false, 50), (40, false, 67), (9, false, 70),
   (80, false, 78), (12, false, 105)],
  [(66, false, 111), (66, false, 115), (54, false, 116), (12, false, 140), (12, false, 141), (84, true, 3), (84,
   true, 4), (4, false, 18), (80, true, 19), (12, true, 22), (24, true, 23), (80, true, 32), (4, false, 33), (84,
   true, 48), (68, true, 53)],
  [(78, true, 54), (12, true, 55), (12, false, 76), (12, true, 96), (12, true, 97), (12, false, 100), (12, true,
   101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_304 : List (List (Nat × Bool × Nat)) := [
  [(10, false, 2), (8, false, 5), (6, false, 6), (2, false, 25), (8, false, 37), (4, false, 39), (2, false, 40),
   (2, false, 50), (1, false, 67), (3, false, 70), (8, false, 77), (10, false, 78), (2, false, 80), (8, false,
   93), (2, false, 124)],
  [(6, true, 3), (10, true, 4), (2, true, 18), (10, true, 19), (2, true, 22), (4, true, 23), (10, true, 32), (2,
   true, 33), (2, false, 44), (2, true, 52), (10, true, 53), (10, true, 54), (2, false, 76), (2, false, 88), (2,
   false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_305 : List (List (Nat × Bool × Nat)) := [
  [(18, false, 2), (24, false, 5), (6, false, 6), (2, false, 25), (2, false, 27), (8, false, 37), (4, false, 39),
   (4, false, 50), (9, false, 67), (3, false, 70), (18, false, 78), (2, false, 80), (16, false, 109), (16, false,
   123), (34, false, 124)],
  [(18, false, 132), (18, false, 133), (16, false, 135), (6, true, 3), (18, true, 4), (2, true, 18), (18, true,
   19), (2, true, 22), (4, true, 23), (18, true, 32), (2, true, 33), (4, false, 44), (2, true, 52), (18, true,
   53), (18, true, 54)],
  [(16, false, 55), (2, false, 76), (2, false, 88), (16, true, 89), (2, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_306 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 2), (8, false, 5), (10, false, 6), (2, false, 12), (4, false, 25), (8, false, 39), (10, false, 45),
   (3, false, 67), (8, false, 74), (6, false, 75), (6, false, 110), (2, false, 114), (2, false, 115), (2, false,
   116), (4, false, 123)],
  [(6, false, 124), (6, false, 125), (10, false, 126), (6, false, 128), (2, false, 132), (2, false, 133), (2,
   false, 134), (2, false, 135), (8, false, 138), (10, false, 139), (4, false, 140), (4, false, 141), (4, false,
   142), (4, false, 143), (10, false, 144)],
  [(8, true, 3), (8, true, 4), (2, true, 18), (6, true, 19), (4, true, 22), (8, true, 23), (6, true, 32), (2,
   true, 33), (8, true, 47), (8, true, 52), (10, false, 55), (8, true, 79), (2, true, 100), (2, false, 101), (2,
   false, 102)],
  [(12, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_307 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 2), (6, false, 5), (5, false, 6), (1, false, 12), (2, false, 25), (1, false, 26), (3, false, 37),
   (3, false, 39), (2, false, 40), (16, false, 45), (1, false, 50), (1, false, 61), (2, false, 67), (8, false,
   74), (8, false, 75)],
  [(2, false, 110), (1, false, 113), (6, false, 125), (8, false, 126), (2, false, 128), (8, false, 138), (8,
   false, 139), (2, false, 140), (2, false, 141), (2, false, 142), (1, false, 143), (7, false, 144), (8, true,
   3), (5, true, 4), (5, true, 18)],
  [(4, true, 19), (2, true, 22), (3, true, 23), (4, true, 32), (5, true, 33), (8, true, 48), (8, true, 52), (1,
   true, 54), (7, false, 55), (8, true, 79), (1, false, 100), (1, false, 102), (8, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_308 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (4, false, 5), (2, false, 6), (1, false, 25), (1, false, 27), (2, false, 39), (3, false, 45),
   (2, false, 67), (2, false, 74), (1, false, 75), (2, false, 92), (2, false, 110), (1, false, 115), (1, false,
   116), (2, false, 123)],
  [(3, false, 124), (2, false, 128), (1, false, 132), (1, false, 133), (1, false, 134), (1, false, 135), (1,
   false, 143), (1, false, 144), (2, true, 3), (2, true, 4), (1, true, 18), (2, true, 19), (1, true, 22), (2,
   true, 23), (2, true, 32)],
  [(1, true, 33), (2, true, 47), (2, true, 52), (2, true, 53), (1, true, 54), (3, false, 55), (3, false, 79), (2,
   false, 96), (1, true, 100), (2, false, 101), (1, false, 102), (2, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_309 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (4, false, 5), (2, false, 6), (1, false, 25), (1, false, 27), (2, false, 39), (2, false, 40),
   (5, false, 45), (2, false, 67), (2, false, 74), (1, false, 75), (2, false, 92), (2, false, 110), (1, false,
   115), (1, false, 116)],
  [(2, false, 123), (3, false, 124), (2, false, 128), (1, false, 132), (1, false, 133), (1, false, 134), (1,
   false, 135), (1, false, 143), (1, false, 144), (2, true, 3), (2, true, 4), (1, true, 18), (2, true, 19), (1,
   true, 22), (2, true, 23)],
  [(2, true, 32), (1, true, 33), (2, true, 48), (2, true, 52), (2, true, 53), (1, true, 54), (3, false, 55), (3,
   false, 79), (2, false, 96), (1, true, 100), (2, false, 101), (1, false, 102), (2, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_310 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (6, false, 5), (6, false, 6), (2, false, 25), (1, false, 26), (6, false, 37), (3, false, 39),
   (2, false, 40), (1, false, 50), (3, false, 70), (1, false, 91), (2, false, 110), (2, false, 128), (2, false,
   140), (2, false, 141)],
  [(2, false, 142), (1, false, 143), (6, true, 3), (3, true, 18), (2, true, 22), (3, true, 23), (3, true, 33),
   (1, false, 44), (1, true, 52), (1, true, 54), (1, false, 88), (1, false, 89), (1, false, 100), (1, false,
   102), (2, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_311 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 2), (36, false, 5), (24, false, 6), (6, false, 12), (8, false, 25), (4, false, 26), (12, false,
   29), (12, false, 37), (12, false, 39), (20, false, 40), (8, false, 43), (12, false, 61), (9, false, 67), (6,
   false, 70), (12, false, 92)],
  [(2, false, 107), (4, false, 109), (22, false, 110), (4, false, 122), (4, false, 123), (8, false, 124), (24,
   false, 128), (8, false, 130), (8, false, 131), (12, false, 132), (4, false, 135), (10, false, 140), (10,
   false, 141), (18, false, 143), (12, true, 3)],
  [(12, true, 4), (6, true, 19), (8, true, 22), (12, true, 23), (6, true, 32), (8, true, 44), (8, false, 52),
   (12, true, 53), (4, true, 54), (4, false, 55), (14, false, 79), (8, true, 88), (12, true, 89), (12, false,
   96), (12, true, 97)],
  [(8, true, 100), (12, false, 101), (4, false, 102), (20, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_312 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 2), (10, false, 5), (2, false, 6), (1, false, 8), (2, false, 25), (2, false, 29), (4, false, 37),
   (10, false, 39), (10, false, 45), (2, false, 50), (2, false, 61), (3, false, 67), (8, false, 74), (8, false,
   75), (2, false, 110)],
  [(2, false, 113), (4, false, 118), (6, false, 119), (2, false, 121), (2, false, 122), (2, false, 123), (8,
   false, 128), (8, false, 140), (8, false, 141), (8, false, 142), (6, false, 143), (8, true, 3), (8, true, 4),
   (2, true, 18), (6, true, 19)],
  [(2, true, 22), (8, true, 23), (6, true, 32), (2, true, 33), (8, true, 47), (8, true, 52), (6, false, 55), (6,
   false, 79), (2, false, 100), (6, true, 101), (4, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_313 : List (List (Nat × Bool × Nat)) := [
  [(9, false, 2), (8, false, 5), (4, false, 6), (2, false, 25), (4, false, 37), (4, false, 39), (2, false, 40),
   (18, false, 45), (2, false, 50), (2, false, 61), (3, false, 67), (9, false, 74), (9, false, 75), (2, false,
   110), (2, false, 113)],
  [(2, false, 119), (4, false, 128), (4, false, 140), (4, false, 141), (4, false, 142), (2, false, 143), (9,
   true, 3), (6, true, 4), (5, true, 18), (6, true, 19), (2, true, 22), (4, true, 23), (6, true, 32), (5, true,
   33), (9, true, 48)],
  [(9, true, 52), (2, true, 54), (7, false, 55), (2, false, 79), (2, false, 100), (2, true, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_314 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 2), (2, false, 5), (1, false, 29), (2, false, 37), (2, false, 39), (1, false, 40), (1, false, 45),
   (1, false, 67), (1, false, 74), (1, false, 75), (1, false, 92), (1, false, 118), (1, false, 119), (1, false,
   128), (1, false, 140)],
  [(1, false, 141), (1, false, 143), (1, true, 3), (1, true, 4), (1, true, 19), (1, true, 23), (1, true, 32), (1,
   true, 47), (1, true, 52), (1, false, 55), (2, false, 79), (1, true, 97), (1, true, 101), (1, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_315 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 2), (2, false, 5), (1, false, 37), (1, false, 39), (1, false, 40), (2, false, 45), (1, false, 67),
   (1, false, 74), (1, false, 75), (1, false, 92), (1, false, 118), (1, false, 119), (1, false, 121), (1, false,
   122), (1, false, 123)],
  [(1, false, 128), (1, false, 140), (1, false, 141), (1, false, 143), (1, true, 3), (1, true, 4), (1, true, 19),
   (1, true, 23), (1, true, 32), (1, true, 48), (1, true, 52), (1, false, 55), (2, false, 79), (1, true, 97), (1,
   true, 101)],
  [(1, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_316 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (12, false, 5), (6, false, 6), (2, false, 25), (4, false, 37), (6, false, 39), (2, false, 40),
   (4, false, 50), (3, false, 67), (3, false, 70), (4, false, 91), (2, false, 110), (2, false, 118), (6, false,
   119), (8, false, 128)],
  [(8, false, 140), (8, false, 141), (8, false, 142), (4, false, 143), (6, true, 3), (6, true, 4), (6, true, 19),
   (2, true, 22), (6, true, 23), (6, true, 32), (4, false, 44), (4, true, 52), (4, true, 54), (6, false, 79), (4,
   false, 88)],
  [(4, false, 89), (4, false, 100), (6, true, 101), (2, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_317 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (18, false, 5), (6, false, 6), (2, false, 25), (4, false, 29), (2, false, 37), (10, false, 39),
   (8, false, 40), (2, false, 50), (6, false, 67), (3, false, 70), (6, false, 92), (2, false, 103), (2, false,
   109), (2, false, 110)],
  [(2, false, 111), (4, false, 118), (6, false, 119), (8, false, 128), (8, false, 140), (8, false, 141), (2,
   false, 142), (6, false, 143), (6, true, 3), (6, true, 4), (2, false, 18), (6, true, 19), (2, true, 22), (6,
   true, 23), (6, true, 32)],
  [(2, false, 33), (2, false, 44), (2, true, 52), (2, true, 54), (12, false, 79), (2, false, 88), (2, false, 89),
   (6, true, 97), (4, false, 100), (6, true, 101), (4, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_318 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (6, false, 5), (2, false, 6), (1, false, 8), (2, false, 25), (2, false, 27), (6, false, 39),
   (8, false, 45), (1, false, 67), (6, false, 74), (6, false, 75), (2, false, 77), (4, false, 78), (2, false,
   93), (2, false, 106)],
  [(2, false, 109), (2, false, 113), (2, false, 122), (4, false, 123), (2, false, 124), (2, false, 134), (6,
   true, 3), (6, true, 4), (4, true, 18), (4, true, 19), (2, true, 22), (4, true, 23), (4, true, 32), (4, true,
   33), (6, true, 47)],
  [(6, true, 52), (4, true, 53), (2, true, 54), (6, false, 55), (2, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_319 : List (List (Nat × Bool × Nat)) := [
  [(7, false, 2), (8, false, 5), (2, false, 6), (1, false, 8), (2, false, 25), (2, false, 27), (2, false, 29),
   (2, false, 37), (4, false, 39), (2, false, 40), (16, false, 45), (2, false, 50), (2, false, 61), (2, false,
   67), (7, false, 74)],
  [(7, false, 75), (1, false, 77), (5, false, 78), (1, false, 93), (2, false, 113), (7, true, 3), (7, true, 4),
   (5, true, 18), (5, true, 19), (2, true, 22), (4, true, 23), (5, true, 32), (5, true, 33), (7, true, 48), (7,
   true, 52)],
  [(5, true, 53), (3, true, 54), (5, false, 55), (2, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_320 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 2), (10, false, 5), (2, false, 6), (1, false, 8), (2, false, 25), (2, false, 27), (2, false, 37),
   (12, false, 39), (4, false, 40), (10, false, 45), (3, false, 67), (8, false, 74), (8, false, 75), (6, false,
   78), (2, false, 106)],
  [(2, false, 109), (2, false, 113), (4, false, 123), (2, false, 134), (2, false, 135), (8, true, 3), (8, true,
   4), (6, true, 18), (6, true, 19), (2, true, 22), (4, true, 23), (6, true, 32), (6, true, 33), (8, true, 47),
   (8, true, 52)],
  [(6, true, 53), (4, true, 54), (8, false, 55), (2, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_321 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 2), (10, false, 5), (2, false, 6), (1, false, 8), (2, false, 25), (2, false, 27), (2, false, 37),
   (6, false, 39), (4, false, 40), (18, false, 45), (2, false, 50), (2, false, 61), (3, false, 67), (8, false,
   74), (8, false, 75)],
  [(6, false, 78), (2, false, 113), (2, false, 123), (2, false, 124), (8, true, 3), (8, true, 4), (6, true, 18),
   (6, true, 19), (2, true, 22), (4, true, 23), (6, true, 32), (6, true, 33), (8, true, 48), (8, true, 52), (6,
   true, 53)],
  [(4, true, 54), (6, false, 55), (2, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_322 : List (List (Nat × Bool × Nat)) := [
  [(10, false, 2), (8, false, 5), (6, false, 6), (2, false, 25), (2, false, 29), (8, false, 37), (4, false, 39),
   (2, false, 40), (2, false, 50), (1, false, 67), (3, false, 70), (8, false, 77), (10, false, 78), (8, false,
   93), (2, false, 103)],
  [(6, true, 3), (10, true, 4), (2, true, 18), (10, true, 19), (2, true, 22), (4, true, 23), (10, true, 32), (2,
   true, 33), (2, false, 44), (2, true, 52), (10, true, 53), (10, true, 54), (2, false, 88), (2, false, 89), (2,
   false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_323 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (12, false, 5), (6, false, 6), (2, false, 25), (2, false, 29), (4, false, 39), (4, false, 40),
   (3, false, 67), (3, false, 70), (6, false, 78), (2, false, 103), (2, false, 106), (4, false, 109), (4, false,
   123), (2, false, 132)],
  [(2, false, 133), (4, false, 135), (6, true, 3), (6, true, 4), (2, true, 18), (6, true, 19), (2, true, 22), (4,
   true, 23), (6, true, 32), (2, true, 33), (2, true, 52), (6, true, 53), (6, true, 54), (4, false, 55), (2,
   false, 88)],
  [(2, true, 89), (2, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_324 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (4, false, 6), (2, false, 11), (2, false, 26), (2, false, 41), (2, false, 42), (2, false, 43),
   (4, false, 64), (1, false, 67), (4, false, 109), (2, false, 113), (4, false, 124), (2, false, 131), (2, false,
   132), (2, false, 133)],
  [(4, false, 134), (2, false, 143), (2, true, 0), (2, true, 3), (2, true, 4), (4, false, 18), (2, true, 22), (2,
   true, 24), (4, false, 31), (2, true, 47), (4, false, 52), (2, false, 54), (2, true, 55), (2, false, 79), (2,
   false, 100)],
  [(2, true, 102), (4, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_325 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 5), (6, false, 6), (2, false, 11), (2, false, 26), (2, false, 29), (2, false, 41), (2, false, 42),
   (2, false, 46), (6, false, 64), (1, false, 67), (4, false, 109), (2, false, 110), (2, false, 114), (4, false,
   122), (4, false, 124)],
  [(2, false, 126), (2, false, 128), (4, false, 130), (4, false, 131), (4, false, 132), (4, false, 133), (4,
   false, 134), (4, false, 143), (2, true, 0), (2, true, 3), (2, true, 4), (6, false, 18), (2, true, 22), (2,
   true, 24), (6, false, 31)],
  [(2, true, 49), (6, false, 52), (4, false, 54), (2, true, 55), (2, true, 76), (4, false, 79), (2, false, 101),
   (2, true, 102), (4, false, 117), (2, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_326 : List (List (Nat × Bool × Nat)) := [
  [(54, false, 5), (36, false, 6), (12, false, 11), (12, false, 26), (10, false, 27), (2, false, 29), (16, false,
   41), (16, false, 51), (4, false, 61), (2, false, 63), (22, false, 64), (18, false, 67), (3, false, 69), (18,
   false, 92), (4, false, 109)],
  [(4, false, 110), (4, false, 122), (4, false, 124), (4, false, 131), (4, false, 132), (4, false, 134), (2,
   false, 140), (18, true, 0), (18, true, 3), (18, true, 4), (16, false, 18), (2, true, 19), (12, true, 22), (16,
   true, 24), (16, false, 31)],
  [(2, true, 32), (16, false, 35), (16, false, 44), (22, false, 52), (18, true, 53), (4, true, 54), (18, true,
   55), (20, false, 79), (18, false, 96), (14, false, 97), (14, false, 98), (18, false, 101), (4, false, 102),
   (4, false, 117), (4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_327 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (6, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 27), (4, false, 28),
   (2, false, 29), (2, false, 30), (4, false, 41), (4, false, 42), (2, false, 43), (4, false, 64), (1, false,
   67), (1, false, 69)],
  [(2, false, 72), (2, false, 84), (6, false, 109), (6, false, 122), (2, false, 131), (2, false, 133), (2, true,
   0), (2, true, 3), (2, true, 4), (4, false, 18), (2, true, 22), (2, true, 24), (4, false, 31), (2, true, 47),
   (2, false, 52)],
  [(2, true, 54), (2, true, 55), (2, true, 76), (2, false, 79), (4, false, 88), (2, true, 89), (2, true, 90), (4,
   false, 100), (6, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_328 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (4, false, 28), (2, false, 30),
   (4, false, 41), (6, false, 42), (2, false, 43), (6, false, 64), (2, false, 67), (1, false, 69), (2, false,
   73), (2, false, 84)],
  [(6, false, 109), (6, false, 122), (2, false, 131), (2, false, 132), (2, false, 137), (2, false, 140), (2,
   false, 141), (2, false, 142), (2, true, 0), (2, true, 3), (2, true, 4), (6, false, 18), (2, true, 22), (2,
   true, 24), (6, false, 31)],
  [(2, true, 49), (2, false, 52), (4, false, 53), (2, false, 54), (2, true, 55), (2, true, 76), (6, false, 79),
   (4, false, 88), (2, true, 89), (2, true, 90), (4, false, 100), (2, true, 101), (6, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_329 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (4, false, 41), (4, false, 51),
   (6, false, 64), (2, false, 67), (1, false, 69), (2, false, 73), (2, false, 84), (2, false, 92), (6, false,
   109), (6, false, 124)],
  [(2, false, 127), (2, false, 128), (2, false, 132), (2, false, 135), (6, false, 140), (6, false, 141), (2,
   true, 0), (2, true, 3), (2, true, 4), (6, false, 18), (2, true, 22), (2, true, 24), (6, false, 31), (4, false,
   35), (4, false, 44)],
  [(2, false, 52), (4, false, 53), (2, false, 54), (2, true, 55), (2, true, 76), (8, false, 79), (4, false, 88),
   (2, true, 89), (2, true, 90), (2, true, 96), (2, true, 97), (4, false, 100), (2, true, 101), (2, true, 102),
   (6, false, 117)],
  [(2, true, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_330 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 5), (8, false, 6), (1, false, 10), (2, false, 11), (4, false, 26), (12, false, 41), (4, false,
   42), (8, false, 46), (10, false, 64), (2, false, 69), (8, false, 109), (8, false, 112), (4, false, 113), (8,
   false, 118), (8, false, 119)],
  [(8, false, 124), (4, false, 132), (4, false, 133), (8, false, 134), (8, true, 0), (8, true, 3), (8, true, 4),
   (6, false, 18), (4, false, 19), (4, true, 22), (4, true, 24), (6, false, 31), (4, false, 32), (8, true, 47),
   (10, false, 52)],
  [(2, false, 54), (8, true, 55), (2, false, 79), (4, false, 100), (8, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_331 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (4, false, 6), (2, false, 11), (2, false, 26), (2, false, 28), (2, false, 41), (2, false, 42),
   (2, false, 46), (4, false, 64), (1, false, 67), (4, false, 109), (2, false, 113), (4, false, 124), (2, false,
   130), (2, false, 131)],
  [(2, false, 132), (2, false, 133), (4, false, 134), (2, true, 0), (2, true, 3), (2, true, 4), (4, false, 18),
   (2, true, 22), (2, true, 24), (4, false, 31), (2, true, 49), (4, false, 52), (2, true, 55), (2, true, 76), (2,
   false, 100)],
  [(4, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_332 : List (List (Nat × Bool × Nat)) := [
  [(18, false, 5), (12, false, 6), (4, false, 11), (4, false, 26), (4, false, 27), (2, false, 29), (6, false,
   41), (6, false, 51), (8, false, 64), (6, false, 67), (1, false, 69), (6, false, 92), (2, false, 109), (2,
   false, 124), (2, false, 131)],
  [(2, false, 132), (2, false, 133), (2, false, 134), (6, true, 0), (6, true, 3), (6, true, 4), (6, false, 18),
   (4, true, 22), (6, true, 24), (6, false, 31), (6, false, 35), (6, false, 44), (8, false, 52), (6, true, 53),
   (6, true, 55)],
  [(6, false, 79), (6, false, 96), (6, false, 97), (6, false, 98), (6, false, 101), (2, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_333 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 27), (6, false, 41),
   (6, false, 42), (2, false, 43), (4, false, 64), (1, false, 67), (1, false, 69), (2, false, 73), (2, false,
   84), (4, false, 109)],
  [(2, false, 112), (2, false, 118), (6, false, 122), (4, false, 124), (4, false, 127), (2, false, 128), (2,
   false, 137), (2, true, 0), (2, true, 3), (2, true, 4), (4, false, 18), (2, false, 19), (2, true, 22), (2,
   true, 24), (4, false, 31)],
  [(2, false, 32), (2, true, 47), (4, false, 53), (4, false, 54), (2, true, 55), (2, true, 76), (10, false, 79),
   (4, false, 88), (2, true, 90), (4, false, 100), (2, true, 102), (6, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_334 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 27), (2, false, 28),
   (4, false, 41), (6, false, 42), (2, false, 43), (6, false, 64), (2, false, 67), (1, false, 69), (2, false,
   73), (2, false, 84)],
  [(6, false, 109), (2, false, 118), (8, false, 122), (4, false, 127), (4, false, 128), (2, false, 137), (2,
   false, 140), (2, false, 141), (2, false, 142), (2, false, 143), (2, true, 0), (2, true, 3), (2, true, 4), (6,
   false, 18), (2, true, 22)],
  [(2, true, 24), (6, false, 31), (2, true, 49), (4, false, 53), (4, false, 54), (2, true, 55), (2, true, 76),
   (10, false, 79), (6, false, 88), (2, true, 90), (6, false, 100), (2, true, 101), (2, true, 102), (8, false,
   117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_335 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 41), (2, false, 51),
   (6, false, 64), (2, false, 67), (1, false, 69), (2, false, 73), (2, false, 84), (2, false, 92), (6, false,
   109), (2, false, 118)],
  [(6, false, 124), (2, false, 127), (2, false, 128), (2, false, 133), (2, false, 135), (4, false, 140), (4,
   false, 141), (2, true, 0), (2, true, 3), (2, true, 4), (6, false, 18), (2, true, 22), (2, true, 24), (6,
   false, 31), (2, false, 35)],
  [(2, false, 44), (2, false, 52), (4, false, 53), (2, false, 54), (2, true, 55), (2, true, 76), (8, false, 79),
   (4, false, 88), (2, true, 89), (2, true, 90), (2, true, 96), (2, true, 97), (4, false, 100), (2, true, 101),
   (2, true, 102)],
  [(6, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_336 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 41), (2, false, 42),
   (2, false, 43), (4, false, 64), (1, false, 67), (4, false, 108), (2, false, 109), (4, false, 110), (4, false,
   114), (2, false, 116)],
  [(2, false, 122), (4, false, 124), (2, false, 131), (2, false, 132), (4, false, 133), (4, false, 134), (2,
   false, 135), (4, false, 141), (2, false, 143), (2, true, 0), (2, true, 3), (2, true, 4), (4, false, 18), (2,
   true, 22), (2, true, 24)],
  [(4, false, 31), (2, true, 47), (4, false, 52), (2, false, 54), (2, true, 55), (2, false, 79), (2, true, 100),
   (4, false, 101), (2, false, 102), (4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_337 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 41), (2, false, 42),
   (2, false, 46), (2, false, 63), (4, false, 64), (1, false, 67), (2, false, 109), (4, false, 110), (4, false,
   114), (2, false, 116)],
  [(2, false, 122), (4, false, 124), (4, false, 125), (8, false, 126), (4, false, 128), (2, false, 131), (4,
   false, 132), (4, false, 133), (4, false, 134), (2, false, 135), (2, false, 138), (2, false, 143), (6, false,
   144), (2, true, 0), (2, true, 3)],
  [(2, true, 4), (4, false, 18), (2, true, 22), (2, true, 24), (4, false, 31), (2, true, 49), (4, false, 52), (2,
   false, 54), (2, true, 55), (2, true, 79), (2, true, 100), (4, false, 101), (2, false, 102), (8, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_338 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 27), (2, false, 41),
   (2, false, 51), (2, false, 64), (2, false, 67), (4, false, 73), (2, false, 92), (4, false, 110), (2, false,
   115), (2, false, 116)],
  [(2, false, 124), (4, false, 128), (2, false, 132), (2, false, 133), (2, false, 134), (2, false, 135), (2,
   true, 0), (2, true, 3), (2, true, 4), (2, false, 18), (2, true, 22), (2, true, 24), (2, false, 31), (2, false,
   35), (2, false, 44)],
  [(2, false, 52), (2, true, 53), (2, true, 55), (4, false, 79), (6, false, 96), (2, false, 97), (2, false, 98),
   (2, true, 100), (6, false, 101), (4, false, 102), (4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_339 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (4, false, 41), (2, false, 42),
   (2, false, 43), (2, false, 46), (2, false, 51), (1, false, 69), (2, false, 84), (2, false, 110), (2, false,
   112), (2, false, 114)],
  [(2, false, 132), (2, false, 133), (2, true, 0), (2, true, 3), (2, true, 4), (2, false, 19), (2, true, 22), (2,
   true, 24), (2, false, 32), (2, false, 35), (2, true, 47), (2, false, 52), (2, false, 54), (2, true, 55), (2,
   false, 76)],
  [(2, false, 79), (2, true, 88), (2, true, 89), (2, true, 90), (2, true, 100), (4, false, 101), (2, false,
   102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_340 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (4, false, 41), (2, false, 42),
   (4, false, 46), (2, false, 51), (1, false, 69), (2, false, 84), (2, false, 110), (2, false, 112), (2, false,
   114), (4, false, 125)],
  [(2, false, 126), (2, false, 132), (2, false, 133), (4, false, 138), (4, false, 139), (2, false, 144), (2,
   true, 0), (2, true, 3), (2, true, 4), (2, false, 19), (2, true, 22), (2, true, 24), (2, false, 32), (2, false,
   35), (2, true, 49)],
  [(2, false, 52), (2, true, 55), (2, false, 76), (2, true, 79), (2, true, 88), (2, true, 89), (2, true, 90), (2,
   true, 100), (4, false, 101), (2, false, 102), (4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_341 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 27), (2, false, 41),
   (2, false, 51), (2, false, 65), (2, false, 67), (1, false, 69), (2, false, 73), (2, false, 84), (2, false,
   92), (4, false, 110)],
  [(2, false, 115), (2, false, 123), (2, false, 124), (4, false, 125), (6, false, 126), (4, false, 128), (2,
   false, 132), (2, false, 133), (2, true, 0), (2, true, 3), (2, true, 4), (2, false, 19), (2, true, 22), (2,
   true, 24), (2, false, 32)],
  [(2, false, 35), (2, false, 44), (2, false, 52), (2, true, 53), (2, true, 55), (4, false, 76), (2, true, 79),
   (2, true, 88), (2, true, 89), (6, false, 96), (2, false, 97), (2, true, 98), (2, true, 100), (6, false, 101),
   (4, false, 102)],
  [(8, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_342 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (10, false, 41), (2, false, 42),
   (2, false, 43), (8, false, 46), (2, false, 51), (10, false, 64), (1, false, 69), (2, false, 107), (2, false,
   109), (6, false, 112)],
  [(2, false, 116), (6, false, 118), (4, false, 119), (2, false, 122), (4, false, 124), (2, false, 131), (2,
   false, 132), (4, false, 133), (4, false, 134), (2, false, 135), (8, true, 0), (4, true, 3), (8, true, 4), (8,
   false, 18), (2, false, 19)],
  [(2, true, 22), (4, true, 24), (8, false, 31), (2, false, 32), (2, false, 35), (8, true, 47), (10, false, 52),
   (2, false, 54), (8, true, 55), (2, false, 79), (2, true, 100), (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_343 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 5), (16, false, 6), (2, false, 10), (4, false, 13), (4, false, 26), (8, false, 41), (4, false, 42),
   (10, false, 46), (4, false, 51), (10, false, 64), (1, false, 67), (1, false, 69), (4, false, 109), (2, false,
   110), (2, false, 112)],
  [(4, false, 114), (4, false, 116), (4, false, 122), (8, false, 124), (4, false, 131), (4, false, 132), (8,
   false, 133), (8, false, 134), (4, false, 135), (6, true, 0), (6, true, 3), (6, true, 4), (8, false, 18), (2,
   false, 19), (4, true, 22)],
  [(6, true, 24), (8, false, 31), (2, false, 32), (4, false, 35), (6, true, 49), (10, false, 52), (4, false, 54),
   (6, true, 55), (4, false, 79), (4, true, 100), (6, false, 101), (2, false, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_344 : List (List (Nat × Bool × Nat)) := [
  [(10, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 27), (4, false, 41),
   (4, false, 51), (4, false, 64), (4, false, 67), (1, false, 69), (4, false, 92), (2, false, 116), (2, false,
   121), (2, false, 124)],
  [(2, false, 130), (2, false, 131), (2, false, 132), (2, false, 133), (2, false, 134), (4, true, 0), (4, true,
   3), (4, true, 4), (2, false, 18), (2, true, 22), (4, true, 24), (2, false, 31), (4, false, 35), (4, false,
   44), (4, false, 52)],
  [(4, true, 53), (4, true, 55), (2, true, 76), (6, false, 79), (4, false, 96), (4, false, 97), (4, false, 98),
   (2, true, 100), (4, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_345 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 27), (6, false, 41),
   (2, false, 42), (2, false, 43), (4, false, 46), (2, false, 51), (4, false, 64), (1, false, 69), (2, false,
   84), (2, false, 107)],
  [(2, false, 109), (2, false, 112), (2, false, 118), (2, false, 122), (2, false, 123), (4, false, 124), (2,
   false, 127), (2, false, 128), (2, false, 132), (2, false, 133), (2, false, 135), (4, true, 0), (2, true, 3),
   (4, true, 4), (4, false, 18)],
  [(2, false, 19), (2, true, 22), (4, true, 24), (4, false, 31), (2, false, 32), (2, false, 35), (4, true, 47),
   (4, false, 52), (2, false, 54), (4, true, 55), (2, false, 76), (4, false, 79), (2, true, 89), (2, false,
   101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_346 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 27), (4, false, 41),
   (2, false, 42), (4, false, 46), (2, false, 51), (1, false, 69), (2, false, 84), (2, false, 108), (2, false,
   110), (2, false, 112)],
  [(2, false, 114), (2, false, 127), (2, false, 141), (2, true, 0), (2, true, 3), (2, true, 4), (2, false, 19),
   (2, true, 22), (2, true, 24), (2, false, 32), (2, false, 35), (2, true, 49), (2, false, 54), (2, true, 55),
   (2, false, 76)],
  [(4, false, 79), (4, false, 101), (2, false, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_347 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 27), (4, false, 41),
   (4, false, 51), (2, false, 67), (1, false, 69), (2, false, 73), (2, false, 84), (2, false, 92), (2, false,
   110), (2, false, 112)],
  [(2, false, 122), (2, false, 123), (2, false, 124), (2, false, 132), (2, false, 133), (2, true, 0), (2, true,
   3), (2, true, 4), (2, false, 19), (2, true, 22), (2, true, 24), (2, false, 32), (4, false, 35), (4, false,
   44), (2, false, 52)],
  [(2, true, 53), (2, false, 54), (2, true, 55), (4, false, 76), (6, false, 79), (2, true, 88), (2, true, 89),
   (2, true, 90), (4, false, 96), (4, false, 97), (4, false, 98), (2, true, 100), (6, false, 101), (2, false,
   102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_348 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 5), (12, false, 6), (1, false, 10), (2, false, 11), (4, false, 26), (8, false, 29), (4, false,
   30), (16, false, 41), (4, false, 42), (12, false, 46), (8, false, 61), (22, false, 64), (4, false, 69), (12,
   false, 77), (12, false, 78)],
  [(12, false, 109), (2, false, 121), (12, false, 122), (12, false, 124), (14, false, 130), (14, false, 131),
   (12, false, 132), (2, false, 133), (12, false, 134), (12, false, 143), (12, false, 144), (12, true, 0), (12,
   true, 3), (12, true, 4), (14, false, 18)],
  [(4, true, 19), (4, true, 22), (8, true, 24), (14, false, 31), (4, true, 32), (12, true, 47), (22, false, 52),
   (12, true, 53), (12, true, 55), (12, true, 76), (12, true, 102), (14, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_349 : List (List (Nat × Bool × Nat)) := [
  [(24, false, 5), (24, false, 6), (1, false, 10), (6, false, 11), (8, false, 26), (16, false, 29), (12, false,
   41), (8, false, 42), (36, false, 46), (4, false, 51), (12, false, 61), (42, false, 64), (2, false, 67), (6,
   false, 69), (16, false, 77)],
  [(20, false, 78), (24, false, 109), (4, false, 114), (24, false, 122), (24, false, 124), (20, false, 130), (24,
   false, 131), (24, false, 132), (10, false, 133), (24, false, 134), (20, false, 143), (18, false, 144), (20,
   true, 0), (20, true, 3), (20, true, 4)],
  [(30, false, 18), (8, true, 19), (8, true, 22), (12, true, 24), (30, false, 31), (8, true, 32), (4, false, 35),
   (20, true, 49), (42, false, 52), (20, true, 53), (2, false, 54), (20, true, 55), (20, true, 76), (4, false,
   101), (20, true, 102)],
  [(24, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_350 : List (List (Nat × Bool × Nat)) := [
  [(32, false, 5), (18, false, 6), (1, false, 10), (4, false, 11), (6, false, 26), (13, false, 29), (9, false,
   41), (6, false, 42), (3, false, 51), (17, false, 61), (33, false, 64), (1, false, 65), (8, false, 67), (5,
   false, 69), (14, false, 78)],
  [(19, false, 109), (19, false, 122), (12, false, 124), (19, false, 131), (19, false, 132), (19, false, 134),
   (16, false, 143), (16, true, 0), (16, true, 3), (16, true, 4), (23, false, 18), (6, true, 19), (6, true, 22),
   (9, true, 24), (23, false, 31)],
  [(6, true, 32), (3, false, 35), (3, false, 44), (33, false, 52), (16, true, 53), (1, false, 54), (16, true,
   55), (3, false, 96), (3, false, 97), (3, false, 98), (3, false, 101), (16, true, 102), (19, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_351 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 15), (2, false, 26), (2, false, 27),
   (4, false, 30), (8, false, 41), (4, false, 42), (4, false, 46), (2, false, 61), (2, false, 77), (2, false,
   78), (2, false, 84)],
  [(2, false, 109), (6, false, 121), (8, false, 122), (6, false, 136), (2, false, 143), (2, false, 144), (4,
   true, 0), (4, true, 3), (4, true, 4), (2, false, 18), (2, true, 22), (4, true, 24), (2, false, 31), (4, true,
   47), (2, false, 52)],
  [(2, true, 53), (4, true, 55), (4, true, 76), (2, false, 88), (4, true, 90), (2, false, 100), (2, true, 102),
   (8, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_352 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (4, false, 27), (2, false, 29),
   (4, false, 30), (4, false, 41), (4, false, 42), (8, false, 46), (6, false, 64), (2, false, 69), (2, false,
   77), (2, false, 78)],
  [(2, false, 84), (4, false, 109), (4, false, 121), (8, false, 122), (4, false, 124), (2, false, 126), (2,
   false, 127), (2, false, 128), (2, false, 136), (2, false, 143), (2, false, 144), (4, true, 0), (4, true, 3),
   (4, true, 4), (4, false, 18)],
  [(2, true, 22), (4, true, 24), (4, false, 31), (4, true, 49), (2, false, 52), (2, true, 53), (4, true, 55), (4,
   true, 76), (4, false, 88), (4, true, 90), (4, false, 100), (4, true, 102), (8, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_353 : List (List (Nat × Bool × Nat)) := [
  [(40, false, 5), (24, false, 6), (1, false, 10), (6, false, 11), (8, false, 26), (12, false, 29), (20, false,
   30), (12, false, 41), (12, false, 42), (58, false, 64), (10, false, 67), (6, false, 69), (20, false, 78), (40,
   false, 109), (4, false, 114)],
  [(40, false, 122), (40, false, 124), (20, false, 132), (20, false, 133), (16, false, 135), (14, false, 140),
   (14, false, 141), (20, false, 143), (2, false, 144), (20, true, 0), (20, true, 3), (20, true, 4), (46, false,
   18), (8, true, 19), (8, true, 22)],
  [(12, true, 24), (46, false, 31), (8, true, 32), (38, false, 52), (2, false, 54), (20, true, 55), (20, true,
   76), (20, false, 88), (20, true, 89), (20, true, 90), (20, true, 96), (20, true, 97), (20, true, 98), (20,
   false, 100), (16, true, 101)],
  [(20, true, 102), (40, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_354 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 5), (12, false, 6), (1, false, 10), (2, false, 11), (4, false, 26), (8, false, 30), (12, false,
   41), (12, false, 46), (10, false, 64), (4, false, 69), (12, false, 77), (12, false, 78), (4, false, 129), (4,
   false, 132), (4, false, 133)],
  [(4, false, 134), (4, false, 135), (12, true, 0), (12, true, 3), (12, true, 4), (2, false, 18), (4, true, 22),
   (12, true, 24), (2, false, 31), (12, true, 47), (14, false, 52), (12, true, 53), (12, true, 54), (12, true,
   55), (4, false, 76)],
  [(4, true, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_355 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (4, false, 41), (2, false, 42),
   (16, false, 46), (2, false, 51), (2, false, 61), (11, false, 64), (1, false, 67), (1, false, 69), (5, false,
   77), (7, false, 78)],
  [(2, false, 109), (2, false, 114), (2, false, 116), (2, false, 122), (2, false, 124), (2, false, 130), (4,
   false, 132), (4, false, 134), (2, false, 135), (9, true, 0), (4, true, 3), (9, true, 4), (9, false, 18), (5,
   true, 19), (2, true, 22)],
  [(4, true, 24), (9, false, 31), (5, true, 32), (2, false, 35), (9, true, 49), (11, false, 52), (7, true, 53),
   (5, true, 54), (9, true, 55), (2, true, 76), (2, true, 100), (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_356 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (2, false, 64), (1, false, 67), (2, false, 78), (1, true, 0), (2, true, 4), (2, false, 18), (2,
   true, 19), (2, false, 31), (2, true, 32), (2, false, 52), (2, true, 53), (2, true, 54), (2, true, 55)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_357 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (6, false, 30), (8, false, 41),
   (8, false, 46), (2, false, 61), (6, false, 64), (2, false, 69), (6, false, 77), (6, false, 78), (2, false,
   84), (2, false, 115)],
  [(2, false, 123), (2, false, 124), (4, false, 132), (4, false, 135), (8, true, 0), (4, true, 3), (8, true, 4),
   (4, false, 18), (2, true, 22), (8, true, 24), (4, false, 31), (8, true, 47), (10, false, 52), (6, true, 53),
   (6, true, 54)],
  [(8, true, 55), (4, false, 76), (4, true, 88), (4, true, 89), (2, true, 90), (4, true, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_358 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (4, false, 41), (2, false, 42),
   (16, false, 46), (2, false, 51), (7, false, 64), (1, false, 67), (1, false, 69), (5, false, 77), (7, false,
   78), (2, false, 84)],
  [(2, false, 114), (2, false, 133), (9, true, 0), (2, true, 3), (9, true, 4), (7, false, 18), (5, true, 19), (2,
   true, 22), (4, true, 24), (7, false, 31), (5, true, 32), (2, false, 35), (9, true, 49), (9, false, 52), (7,
   true, 53)],
  [(5, true, 54), (9, true, 55), (2, false, 76), (2, true, 88), (2, true, 89), (2, true, 90), (2, true, 100), (2,
   false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_359 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (4, false, 64), (1, false, 67), (2, false, 78), (2, false, 109), (2, false, 122), (2, false,
   123), (4, false, 124), (2, false, 132), (2, false, 133), (2, false, 135), (1, true, 0), (2, true, 4), (4,
   false, 18), (2, true, 19)],
  [(4, false, 31), (2, true, 32), (4, false, 52), (2, true, 53), (2, true, 54), (2, true, 55), (2, true, 89)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_360 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 41), (2, false, 42),
   (2, false, 43), (2, false, 64), (1, false, 67), (2, false, 74), (2, false, 75), (4, false, 110), (4, false,
   114), (4, false, 126)],
  [(2, false, 129), (2, false, 130), (2, false, 131), (2, false, 134), (2, false, 143), (2, true, 0), (2, true,
   3), (2, true, 4), (2, false, 18), (2, true, 22), (2, true, 24), (2, false, 31), (2, true, 47), (2, false, 52),
   (2, false, 54)],
  [(2, true, 55), (2, false, 79), (2, true, 100), (4, false, 101), (2, false, 102), (4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_361 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 41), (2, false, 42),
   (2, false, 46), (4, false, 64), (1, false, 67), (2, false, 74), (4, false, 108), (2, false, 109), (4, false,
   110), (4, false, 114)],
  [(2, false, 116), (2, false, 122), (4, false, 124), (2, false, 130), (2, false, 131), (2, false, 132), (2,
   false, 133), (4, false, 134), (2, false, 135), (4, false, 141), (4, false, 142), (2, false, 143), (2, true,
   0), (2, true, 3), (2, true, 4)],
  [(4, false, 18), (2, true, 22), (2, true, 24), (4, false, 31), (2, true, 49), (4, false, 52), (2, false, 54),
   (2, true, 55), (2, false, 79), (2, true, 100), (4, false, 101), (2, false, 102), (4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_362 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (8, false, 6), (1, false, 8), (2, false, 13), (2, false, 26), (2, false, 27), (2, false, 41),
   (2, false, 51), (8, false, 64), (3, false, 67), (4, false, 74), (4, false, 75), (4, false, 85), (4, false,
   92), (4, false, 110)],
  [(4, false, 114), (2, false, 115), (2, false, 116), (2, false, 124), (4, false, 128), (2, false, 134), (2,
   false, 135), (4, true, 0), (4, true, 3), (4, true, 4), (4, false, 18), (2, true, 22), (2, true, 24), (4,
   false, 31), (2, false, 35)],
  [(2, false, 44), (4, false, 52), (2, true, 53), (4, true, 55), (6, false, 79), (2, false, 96), (2, true, 97),
   (4, true, 98), (2, true, 100), (6, false, 101), (4, false, 102), (6, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_363 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 41), (2, false, 42),
   (2, false, 43), (2, false, 64), (1, false, 67), (2, false, 74), (2, false, 75), (4, false, 110), (4, false,
   114), (4, false, 128)],
  [(2, false, 131), (4, false, 142), (2, false, 143), (2, true, 0), (2, true, 3), (2, true, 4), (2, false, 18),
   (2, true, 22), (2, true, 24), (2, false, 31), (2, true, 47), (2, false, 52), (2, false, 54), (2, true, 55),
   (2, false, 79)],
  [(2, true, 88), (2, true, 89), (2, true, 90), (2, true, 100), (4, false, 101), (2, false, 102), (4, false,
   120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_364 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 27), (2, false, 30),
   (2, false, 41), (2, false, 42), (2, false, 46), (2, false, 64), (1, false, 67), (2, false, 74), (2, false,
   75), (4, false, 110)],
  [(4, false, 114), (4, false, 128), (4, false, 142), (2, false, 143), (2, true, 0), (2, true, 3), (2, true, 4),
   (2, false, 18), (2, true, 22), (2, true, 24), (2, false, 31), (2, true, 49), (2, false, 54), (2, true, 55),
   (2, false, 79)],
  [(4, false, 101), (2, false, 102), (4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_365 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 27), (2, false, 41),
   (2, false, 51), (2, false, 64), (2, false, 67), (2, false, 75), (2, false, 92), (4, false, 110), (4, false,
   114), (2, false, 115)],
  [(2, false, 123), (4, false, 128), (2, false, 133), (2, false, 135), (2, true, 0), (2, true, 3), (2, true, 4),
   (2, false, 18), (2, true, 22), (2, true, 24), (2, false, 31), (2, false, 35), (2, false, 44), (2, false, 52),
   (2, true, 53)],
  [(2, true, 55), (4, false, 79), (2, true, 88), (2, true, 89), (2, false, 96), (2, true, 97), (2, true, 98), (2,
   true, 100), (6, false, 101), (4, false, 102), (4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_366 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 27), (8, false, 41),
   (2, false, 42), (4, false, 43), (6, false, 46), (2, false, 51), (14, false, 64), (1, false, 67), (8, false,
   74), (8, false, 75)],
  [(6, false, 85), (2, false, 107), (4, false, 112), (4, false, 118), (2, false, 119), (2, false, 128), (8, true,
   0), (8, true, 3), (8, true, 4), (8, false, 18), (2, true, 22), (4, true, 24), (8, false, 31), (2, false, 35),
   (8, true, 47)],
  [(6, false, 52), (2, false, 54), (8, true, 55), (4, false, 79), (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_367 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (8, false, 6), (1, false, 8), (2, false, 13), (2, false, 26), (2, false, 27), (4, false, 41),
   (2, false, 42), (8, false, 46), (2, false, 51), (12, false, 64), (1, false, 67), (6, false, 74), (8, false,
   75), (6, false, 85)],
  [(2, false, 114), (2, false, 128), (6, true, 0), (6, true, 3), (6, true, 4), (6, false, 18), (2, true, 22), (4,
   true, 24), (6, false, 31), (2, false, 35), (6, true, 49), (4, false, 52), (2, false, 54), (6, true, 55), (4,
   false, 79)],
  [(2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_368 : List (List (Nat × Bool × Nat)) := [
  [(16, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 27), (4, false, 41),
   (2, false, 42), (2, false, 51), (14, false, 64), (8, false, 67), (8, false, 74), (8, false, 75), (6, false,
   85), (8, false, 92)],
  [(2, false, 119), (8, true, 0), (8, true, 3), (8, true, 4), (8, false, 18), (4, true, 19), (2, true, 22), (4,
   true, 24), (8, false, 31), (4, true, 32), (2, false, 35), (2, false, 44), (6, false, 52), (4, true, 53), (2,
   true, 54)],
  [(8, true, 55), (12, false, 79), (4, false, 96), (2, false, 97), (2, false, 98), (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_369 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 27), (6, false, 41),
   (2, false, 42), (2, false, 43), (4, false, 46), (2, false, 51), (4, false, 64), (1, false, 69), (2, false,
   74), (2, false, 75)],
  [(2, false, 107), (2, false, 112), (2, false, 118), (4, false, 125), (2, false, 127), (2, false, 128), (4,
   true, 0), (4, true, 3), (4, true, 4), (2, false, 18), (2, false, 19), (2, true, 22), (4, true, 24), (2, false,
   31), (2, false, 32)],
  [(2, false, 35), (4, true, 47), (2, false, 52), (2, false, 54), (4, true, 55), (2, false, 79), (2, false,
   101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_370 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 5), (16, false, 6), (2, false, 10), (4, false, 13), (4, false, 26), (4, false, 27), (2, false, 30),
   (8, false, 41), (4, false, 42), (10, false, 46), (4, false, 51), (6, false, 64), (1, false, 67), (1, false,
   69), (4, false, 74)],
  [(4, false, 75), (2, false, 110), (2, false, 112), (4, false, 114), (2, false, 128), (6, true, 0), (6, true,
   3), (6, true, 4), (4, false, 18), (2, false, 19), (4, true, 22), (6, true, 24), (4, false, 31), (2, false,
   32), (4, false, 35)],
  [(6, true, 49), (2, false, 52), (4, false, 54), (6, true, 55), (6, false, 79), (6, false, 101), (2, false,
   102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_371 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (4, false, 41), (2, false, 42),
   (2, false, 51), (2, false, 61), (2, false, 64), (2, false, 67), (2, false, 74), (2, false, 75), (2, false,
   92), (2, false, 110)],
  [(2, false, 112), (4, false, 114), (2, true, 0), (2, true, 3), (2, true, 4), (2, false, 18), (2, false, 19),
   (2, true, 22), (2, true, 24), (2, false, 31), (2, false, 32), (2, false, 35), (2, false, 44), (2, false, 52),
   (2, false, 53)],
  [(4, false, 54), (2, true, 55), (8, false, 79), (2, true, 88), (2, true, 89), (2, true, 90), (2, true, 96), (2,
   true, 97), (2, true, 98), (2, true, 100), (4, false, 101), (2, false, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_372 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (6, false, 6), (2, false, 11), (2, false, 26), (2, false, 27), (2, false, 30), (6, false, 41),
   (4, false, 43), (6, false, 46), (2, false, 51), (12, false, 64), (1, false, 67), (1, false, 69), (4, false,
   74), (4, false, 75)],
  [(6, false, 77), (8, false, 78), (4, false, 85), (2, false, 114), (8, true, 0), (8, true, 3), (8, true, 4), (6,
   false, 18), (4, true, 19), (2, true, 22), (4, true, 24), (6, false, 31), (4, true, 32), (2, false, 35), (8,
   true, 47)],
  [(8, false, 52), (8, true, 53), (6, true, 54), (8, true, 55), (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_373 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (4, false, 27), (4, false, 41),
   (14, false, 46), (4, false, 51), (16, false, 64), (2, false, 67), (9, false, 74), (9, false, 75), (3, false,
   77), (7, false, 78)],
  [(7, false, 85), (4, false, 114), (2, false, 122), (2, false, 123), (2, false, 126), (2, false, 127), (9, true,
   0), (9, true, 3), (9, true, 4), (9, false, 18), (5, true, 19), (2, true, 22), (4, true, 24), (9, false, 31),
   (5, true, 32)],
  [(4, false, 35), (9, true, 49), (7, false, 52), (7, true, 53), (3, true, 54), (9, true, 55), (4, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_374 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (4, false, 64), (1, false, 67), (2, false, 74), (2, false, 75), (2, false, 78), (2, false, 85),
   (1, true, 0), (2, true, 3), (2, true, 4), (2, false, 18), (2, true, 19), (2, false, 31), (2, true, 32), (2,
   false, 52)],
  [(2, true, 53), (2, true, 54), (2, true, 55)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_375 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (6, false, 6), (2, false, 26), (6, false, 41), (6, false, 46), (2, false, 61), (6, false, 64),
   (3, false, 69), (6, false, 77), (6, false, 78), (4, false, 126), (4, false, 127), (4, false, 128), (2, false,
   131), (2, false, 132)],
  [(2, false, 143), (2, false, 144), (6, true, 0), (6, true, 3), (6, true, 4), (2, true, 22), (6, true, 24), (6,
   true, 47), (8, false, 52), (6, true, 53), (4, true, 54), (6, true, 55), (2, true, 88), (2, true, 89), (2,
   true, 90)],
  [(2, true, 100), (2, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_376 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (4, false, 41), (2, false, 42),
   (16, false, 46), (2, false, 51), (9, false, 64), (1, false, 67), (1, false, 69), (2, false, 74), (2, false,
   75), (5, false, 77)],
  [(7, false, 78), (2, false, 114), (2, false, 131), (9, true, 0), (4, true, 3), (9, true, 4), (7, false, 18),
   (5, true, 19), (2, true, 22), (4, true, 24), (7, false, 31), (5, true, 32), (2, false, 35), (9, true, 49), (9,
   false, 52)],
  [(7, true, 53), (5, true, 54), (9, true, 55), (2, true, 88), (2, true, 89), (2, true, 90), (2, true, 100), (2,
   false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_377 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 5), (6, false, 6), (1, false, 13), (2, false, 26), (2, false, 28), (2, false, 41), (2, false, 42),
   (2, false, 43), (2, false, 56), (2, false, 61), (1, false, 67), (1, false, 69), (2, false, 109), (2, false,
   110), (2, false, 114)],
  [(2, false, 122), (2, false, 124), (2, false, 130), (2, false, 132), (2, false, 134), (2, true, 0), (2, true,
   3), (2, true, 4), (2, true, 18), (2, true, 22), (2, true, 24), (2, true, 33), (2, true, 47), (1, true, 53),
   (1, true, 54)],
  [(2, true, 76), (1, false, 79), (2, false, 101), (2, false, 102), (2, false, 117), (2, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_378 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 5), (6, false, 6), (2, false, 26), (2, false, 28), (2, false, 41), (2, false, 42), (2, false, 46),
   (2, false, 56), (1, false, 67), (1, false, 69), (2, false, 109), (2, false, 110), (2, false, 114), (2, false,
   125), (4, false, 126)],
  [(2, false, 128), (2, false, 130), (2, false, 131), (2, false, 132), (2, false, 133), (2, false, 134), (4,
   false, 138), (2, false, 139), (2, false, 144), (2, true, 0), (2, true, 3), (2, true, 4), (2, true, 18), (2,
   true, 22), (2, true, 24)],
  [(2, true, 33), (2, true, 49), (2, true, 54), (2, true, 76), (2, true, 79), (2, false, 101), (2, false, 102),
   (2, false, 117), (4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_379 : List (List (Nat × Bool × Nat)) := [
  [(18, false, 5), (12, false, 6), (4, false, 26), (6, false, 38), (5, false, 41), (1, false, 42), (4, false,
   51), (1, false, 56), (1, false, 61), (6, false, 67), (3, false, 69), (6, false, 92), (1, false, 109), (2,
   false, 110), (2, false, 128)],
  [(1, false, 130), (1, false, 131), (1, false, 132), (1, false, 134), (6, true, 0), (6, true, 3), (6, true, 4),
   (6, true, 18), (1, true, 19), (4, true, 22), (5, true, 24), (6, true, 33), (1, true, 34), (4, false, 44), (6,
   true, 53)],
  [(6, true, 54), (1, true, 76), (12, false, 79), (6, false, 96), (4, false, 97), (6, false, 101), (2, false,
   102), (1, false, 117), (6, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_380 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (6, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 27), (2, false, 28),
   (2, false, 30), (4, false, 41), (4, false, 42), (2, false, 43), (1, false, 67), (1, false, 69), (2, false,
   72), (2, false, 84)],
  [(4, false, 109), (2, false, 121), (4, false, 124), (2, false, 130), (2, false, 131), (2, false, 136), (2,
   true, 0), (2, true, 3), (2, true, 4), (2, true, 22), (2, true, 24), (2, true, 47), (2, true, 52), (2, true,
   54), (2, true, 76)],
  [(2, false, 79), (4, false, 88), (4, false, 100), (6, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_381 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 27), (2, false, 28),
   (2, false, 30), (2, false, 41), (4, false, 42), (2, false, 43), (2, false, 67), (1, false, 69), (2, false,
   84), (2, false, 109)],
  [(2, false, 110), (2, false, 114), (2, false, 128), (2, true, 0), (2, true, 3), (2, true, 4), (2, true, 22),
   (2, true, 24), (2, true, 49), (2, true, 52), (2, true, 54), (4, false, 79), (2, false, 88), (2, false, 100),
   (2, false, 101)],
  [(2, false, 102), (2, false, 117), (2, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_382 : List (List (Nat × Bool × Nat)) := [
  [(18, false, 5), (16, false, 6), (2, false, 10), (4, false, 13), (2, false, 25), (6, false, 26), (6, false,
   41), (6, false, 42), (6, false, 67), (3, false, 69), (4, false, 84), (6, false, 92), (4, false, 109), (8,
   false, 110), (8, false, 128)],
  [(4, false, 131), (4, false, 132), (4, false, 133), (2, false, 140), (2, false, 141), (2, false, 143), (6,
   true, 0), (6, true, 3), (6, true, 4), (2, true, 18), (4, true, 19), (4, true, 22), (2, true, 24), (2, true,
   33), (4, true, 34)],
  [(6, true, 53), (6, true, 54), (10, false, 79), (4, true, 89), (6, false, 96), (2, true, 97), (6, false, 101),
   (2, false, 102), (4, false, 117), (8, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_383 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (4, false, 6), (1, false, 10), (2, false, 26), (6, false, 41), (2, false, 42), (4, false, 46),
   (4, false, 61), (1, false, 69), (4, false, 109), (4, false, 112), (2, false, 113), (4, false, 118), (4, false,
   119), (4, false, 121)],
  [(8, false, 122), (4, false, 124), (4, false, 130), (4, false, 134), (2, false, 136), (4, true, 0), (4, true,
   3), (4, true, 4), (2, true, 18), (2, false, 19), (2, true, 22), (2, true, 24), (2, true, 33), (2, false, 34),
   (4, true, 47)],
  [(2, false, 54), (4, true, 76), (2, false, 79), (2, false, 100), (2, true, 102), (8, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_384 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (4, false, 6), (1, false, 15), (2, false, 26), (2, false, 28), (2, false, 38), (2, false, 41),
   (2, false, 42), (2, false, 46), (1, false, 67), (4, false, 109), (2, false, 113), (4, false, 130), (2, false,
   131), (2, false, 132)],
  [(2, false, 133), (4, false, 134), (2, true, 0), (2, true, 3), (2, true, 4), (2, true, 22), (2, true, 24), (2,
   true, 49), (2, false, 52), (2, true, 76), (2, false, 79), (2, false, 100), (4, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_385 : List (List (Nat × Bool × Nat)) := [
  [(18, false, 5), (12, false, 6), (4, false, 26), (2, false, 38), (6, false, 41), (4, false, 42), (2, false,
   51), (4, false, 56), (6, false, 67), (3, false, 69), (6, false, 92), (2, false, 99), (4, false, 109), (2,
   false, 121), (2, false, 130)],
  [(6, false, 131), (4, false, 132), (4, false, 133), (4, false, 134), (2, false, 143), (6, true, 0), (6, true,
   3), (6, true, 4), (6, true, 18), (4, true, 22), (6, true, 24), (6, true, 33), (2, false, 44), (4, true, 52),
   (2, true, 53)],
  [(2, false, 54), (6, true, 76), (12, false, 79), (2, false, 96), (2, false, 97), (2, false, 101), (2, true,
   102), (6, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_386 : List (List (Nat × Bool × Nat)) := [
  [(10, false, 5), (4, false, 6), (1, false, 10), (1, false, 15), (2, false, 26), (2, false, 28), (2, false, 41),
   (2, false, 42), (4, false, 43), (4, false, 56), (3, false, 67), (8, false, 109), (4, false, 118), (4, false,
   119), (4, false, 128)],
  [(2, false, 130), (2, false, 133), (4, false, 140), (4, false, 141), (4, false, 142), (2, false, 143), (4,
   true, 0), (4, true, 3), (4, true, 4), (4, true, 19), (2, true, 22), (2, true, 24), (4, true, 34), (4, true,
   47), (4, true, 52)],
  [(2, true, 54), (4, true, 76), (6, false, 79), (6, false, 88), (2, true, 89), (6, false, 100), (4, true, 101),
   (4, true, 102), (8, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_387 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 15), (2, false, 26), (2, false, 27),
   (2, false, 28), (2, false, 41), (6, false, 42), (4, false, 43), (2, false, 56), (4, false, 67), (2, false,
   84), (8, false, 109)],
  [(4, false, 118), (2, false, 119), (4, false, 127), (6, false, 128), (2, false, 137), (4, false, 140), (4,
   false, 141), (4, false, 142), (2, false, 143), (4, true, 0), (4, true, 3), (4, true, 4), (2, false, 18), (2,
   true, 19), (2, true, 22)],
  [(2, true, 24), (2, false, 33), (2, true, 34), (4, true, 49), (4, true, 52), (2, false, 53), (2, true, 76),
   (12, false, 79), (8, false, 88), (8, false, 100), (4, true, 101), (4, true, 102), (8, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_388 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (6, false, 41), (6, false, 42),
   (4, false, 56), (4, false, 67), (2, false, 69), (2, false, 84), (4, false, 92), (6, false, 109), (2, false,
   118), (2, false, 119)],
  [(2, false, 128), (2, false, 133), (2, false, 140), (2, false, 141), (2, false, 143), (4, true, 0), (4, true,
   3), (4, true, 4), (2, true, 18), (2, true, 19), (2, true, 22), (2, true, 24), (2, true, 33), (2, true, 34),
   (4, true, 52)],
  [(4, true, 76), (8, false, 79), (4, false, 88), (2, true, 89), (2, true, 97), (4, false, 100), (2, true, 101),
   (4, true, 102), (6, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_389 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (8, false, 6), (1, false, 8), (2, false, 13), (2, false, 26), (2, false, 28), (6, false, 41),
   (2, false, 42), (4, false, 43), (4, false, 46), (2, false, 56), (1, false, 67), (2, false, 109), (2, false,
   116), (2, false, 122)],
  [(2, false, 124), (4, false, 127), (2, false, 130), (4, false, 132), (4, false, 133), (4, false, 134), (8,
   true, 0), (8, true, 4), (2, true, 22), (6, true, 24), (8, true, 47), (2, false, 79), (2, true, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_390 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (8, false, 6), (1, false, 8), (2, false, 13), (2, false, 26), (2, false, 38), (4, false, 41),
   (2, false, 42), (10, false, 46), (2, false, 51), (2, false, 56), (1, false, 67), (2, false, 109), (2, false,
   114), (2, false, 116)],
  [(2, false, 122), (4, false, 124), (2, false, 130), (2, false, 131), (4, false, 132), (4, false, 133), (4,
   false, 134), (8, true, 0), (6, true, 4), (2, true, 22), (4, true, 24), (8, true, 49), (2, false, 54), (2,
   true, 76), (2, false, 79)],
  [(2, true, 100), (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_391 : List (List (Nat × Bool × Nat)) := [
  [(10, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 27), (2, false, 38),
   (2, false, 41), (2, false, 51), (2, false, 65), (4, false, 67), (1, false, 69), (4, false, 92), (4, false,
   110), (2, false, 115)],
  [(2, false, 116), (2, false, 124), (8, false, 125), (12, false, 126), (4, false, 128), (2, false, 132), (2,
   false, 133), (2, false, 134), (2, false, 135), (4, true, 0), (4, true, 3), (4, true, 4), (2, true, 18), (2,
   true, 22), (2, true, 24)],
  [(2, true, 33), (2, false, 44), (4, true, 53), (2, true, 54), (4, true, 79), (6, false, 96), (2, false, 97),
   (2, true, 100), (6, false, 101), (4, false, 102), (12, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_392 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 41), (2, false, 42),
   (2, false, 43), (2, false, 57), (1, false, 67), (2, false, 84), (4, false, 110), (4, false, 114), (2, false,
   130), (2, false, 132)],
  [(2, false, 135), (4, false, 142), (2, true, 0), (2, true, 4), (2, false, 18), (2, true, 22), (2, true, 24),
   (2, false, 33), (2, true, 47), (2, false, 52), (2, true, 54), (4, false, 76), (2, false, 79), (2, true, 88),
   (2, true, 89)],
  [(2, true, 100), (4, false, 101), (4, false, 102), (4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_393 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 28), (4, false, 38),
   (2, false, 41), (2, false, 42), (2, false, 46), (1, false, 67), (1, false, 84), (1, false, 109), (4, false,
   110), (4, false, 114)],
  [(1, false, 116), (4, false, 128), (2, false, 131), (3, false, 132), (3, false, 133), (1, false, 135), (2,
   true, 0), (1, true, 3), (2, true, 4), (1, false, 18), (2, true, 22), (2, true, 24), (1, false, 33), (2, true,
   49), (1, false, 52)],
  [(2, true, 54), (1, false, 76), (6, false, 79), (1, true, 88), (2, true, 89), (2, true, 100), (4, false, 101),
   (4, false, 102), (4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_394 : List (List (Nat × Bool × Nat)) := [
  [(18, false, 5), (16, false, 6), (2, false, 10), (4, false, 13), (4, false, 26), (2, false, 28), (2, false,
   38), (4, false, 41), (4, false, 42), (2, false, 57), (2, false, 65), (6, false, 67), (3, false, 69), (4,
   false, 84), (6, false, 92)],
  [(2, false, 109), (8, false, 110), (2, false, 123), (8, false, 128), (4, false, 130), (4, false, 131), (2,
   false, 132), (6, false, 133), (6, true, 0), (6, true, 3), (6, true, 4), (2, true, 18), (4, true, 22), (4,
   true, 24), (2, true, 33)],
  [(4, false, 52), (6, true, 53), (6, true, 54), (4, false, 76), (12, false, 79), (4, true, 88), (6, true, 89),
   (8, false, 96), (4, true, 100), (8, false, 101), (6, false, 102), (8, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_395 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (10, false, 41), (2, false, 42),
   (8, false, 46), (2, false, 56), (2, false, 61), (1, false, 69), (2, false, 107), (2, false, 108), (2, false,
   109), (4, false, 112)],
  [(2, false, 116), (6, false, 118), (4, false, 119), (4, false, 124), (2, false, 127), (2, false, 128), (2,
   false, 130), (4, false, 132), (2, false, 134), (2, false, 135), (2, false, 141), (8, true, 0), (4, true, 3),
   (8, true, 4), (2, true, 18)],
  [(2, false, 19), (2, true, 22), (6, true, 24), (2, true, 33), (2, false, 34), (8, true, 47), (2, false, 76),
   (2, false, 79), (2, true, 100), (2, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_396 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (8, false, 6), (1, false, 8), (2, false, 13), (2, false, 26), (2, false, 38), (4, false, 41),
   (2, false, 42), (10, false, 46), (2, false, 51), (2, false, 56), (1, false, 67), (2, false, 109), (2, false,
   114), (2, false, 116)],
  [(4, false, 124), (2, false, 131), (4, false, 132), (4, false, 133), (4, false, 134), (2, false, 135), (8,
   true, 0), (6, true, 4), (2, true, 22), (4, true, 24), (8, true, 49), (2, false, 79), (2, true, 100), (2,
   false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_397 : List (List (Nat × Bool × Nat)) := [
  [(10, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (1, false, 15), (2, false, 26), (2, false, 38),
   (4, false, 41), (2, false, 42), (2, false, 51), (4, false, 67), (4, false, 92), (2, false, 99), (2, false,
   109), (2, false, 116)],
  [(2, false, 131), (4, false, 132), (4, false, 133), (4, false, 134), (2, false, 135), (4, true, 0), (4, true,
   3), (4, true, 4), (2, true, 22), (4, true, 24), (2, false, 44), (2, false, 52), (2, true, 53), (2, true, 54),
   (2, false, 76)],
  [(8, false, 79), (2, false, 96), (2, false, 97), (2, true, 100), (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_398 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (1, false, 27), (1, false, 30),
   (2, false, 38), (10, false, 41), (2, false, 42), (2, false, 43), (8, false, 46), (2, false, 51), (1, false,
   69), (1, false, 84)],
  [(2, false, 107), (1, false, 109), (6, false, 112), (1, false, 116), (6, false, 118), (4, false, 119), (1,
   false, 131), (2, false, 132), (8, true, 0), (3, true, 3), (8, true, 4), (1, true, 18), (2, false, 19), (2,
   true, 22), (4, true, 24)],
  [(1, true, 33), (2, false, 34), (8, true, 47), (2, false, 54), (2, false, 79), (2, true, 89), (1, true, 100),
   (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_399 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 27), (2, false, 38),
   (4, false, 41), (2, false, 42), (6, false, 46), (2, false, 51), (2, false, 57), (1, false, 67), (2, false,
   84), (2, false, 114)],
  [(2, false, 127), (4, true, 0), (4, true, 4), (2, false, 18), (2, true, 22), (4, true, 24), (2, false, 33), (4,
   true, 49), (2, false, 54), (2, false, 76), (4, false, 79), (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_400 : List (List (Nat × Bool × Nat)) := [
  [(10, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 27), (2, false, 38),
   (4, false, 41), (2, false, 42), (2, false, 51), (4, false, 67), (1, false, 69), (2, false, 84), (4, false,
   92), (2, false, 107)],
  [(2, false, 109), (2, false, 123), (4, false, 124), (2, false, 128), (2, false, 132), (2, false, 133), (2,
   false, 135), (4, true, 0), (2, true, 3), (4, true, 4), (2, true, 22), (4, true, 24), (2, false, 44), (2, true,
   53), (2, false, 76)],
  [(10, false, 79), (2, true, 89), (2, false, 96), (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_401 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (6, false, 6), (1, false, 15), (2, false, 26), (6, false, 41), (6, false, 46), (2, false, 61),
   (2, false, 69), (6, false, 77), (6, false, 78), (2, false, 109), (2, false, 124), (2, false, 126), (2, false,
   127), (2, false, 128)],
  [(2, false, 132), (2, false, 134), (6, true, 0), (6, true, 3), (6, true, 4), (4, true, 18), (2, true, 19), (2,
   true, 22), (4, true, 24), (4, true, 33), (2, true, 34), (6, true, 47), (2, false, 52), (6, true, 53), (6,
   true, 54)],
  [(2, true, 102), (2, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_402 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (4, false, 6), (1, false, 10), (2, false, 26), (2, false, 41), (2, false, 42), (8, false, 46),
   (1, false, 69), (4, false, 77), (4, false, 78), (4, false, 109), (2, false, 113), (4, false, 124), (4, false,
   130), (2, false, 133)],
  [(4, false, 134), (2, false, 143), (2, false, 144), (4, true, 0), (4, true, 3), (4, true, 4), (2, true, 18),
   (2, true, 19), (2, true, 22), (2, true, 24), (2, true, 33), (2, true, 34), (4, true, 49), (4, true, 53), (4,
   true, 54)],
  [(2, false, 100), (2, true, 102), (4, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_403 : List (List (Nat × Bool × Nat)) := [
  [(5, false, 5), (2, false, 6), (1, false, 26), (1, false, 41), (1, false, 42), (1, false, 56), (1, false, 67),
   (1, false, 69), (2, false, 78), (2, false, 109), (1, false, 113), (2, false, 124), (2, false, 130), (1, false,
   132), (1, false, 133)],
  [(2, false, 134), (1, false, 143), (2, true, 0), (2, true, 3), (2, true, 4), (2, true, 18), (1, true, 19), (1,
   true, 22), (1, true, 24), (2, true, 33), (1, true, 34), (2, true, 53), (2, true, 54), (1, false, 100), (1,
   true, 102)],
  [(2, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_404 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (6, false, 6), (1, false, 10), (1, false, 15), (2, false, 26), (6, false, 41), (6, false, 46),
   (1, false, 69), (6, false, 77), (6, false, 78), (4, false, 109), (2, false, 130), (2, false, 133), (2, false,
   143), (6, true, 0)],
  [(6, true, 3), (6, true, 4), (2, true, 18), (4, true, 19), (2, true, 22), (2, true, 24), (2, true, 33), (4,
   true, 34), (6, true, 47), (6, true, 53), (6, true, 54), (2, false, 88), (2, true, 89), (2, false, 100), (2,
   true, 102)],
  [(4, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_405 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (6, false, 6), (1, false, 10), (1, false, 15), (2, false, 26), (4, false, 41), (4, false, 42),
   (12, false, 46), (1, false, 69), (6, false, 77), (6, false, 78), (4, false, 109), (2, false, 131), (2, false,
   133), (2, false, 143)],
  [(6, true, 0), (6, true, 3), (6, true, 4), (2, true, 18), (4, true, 19), (2, true, 22), (2, true, 24), (2,
   true, 33), (4, true, 34), (6, true, 49), (6, true, 53), (6, true, 54), (2, false, 88), (2, true, 89), (2,
   false, 100)],
  [(2, true, 102), (4, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_406 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 5), (6, false, 6), (2, false, 26), (2, false, 30), (4, false, 41), (4, false, 42), (4, false, 56),
   (3, false, 67), (3, false, 69), (6, false, 78), (4, false, 109), (2, false, 143), (6, true, 0), (6, true, 3),
   (6, true, 4)],
  [(6, true, 18), (4, true, 19), (2, true, 22), (2, true, 24), (6, true, 33), (4, true, 34), (4, true, 52), (6,
   true, 53), (6, true, 54), (4, true, 76), (4, false, 88), (4, false, 100), (2, true, 102), (4, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_407 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (6, false, 6), (2, false, 26), (6, false, 30), (6, false, 41), (6, false, 46), (3, false, 69),
   (6, false, 77), (6, false, 78), (2, false, 143), (6, true, 0), (6, true, 3), (6, true, 4), (6, true, 18), (2,
   true, 22)],
  [(6, true, 24), (6, true, 33), (6, true, 47), (6, true, 53), (6, true, 54), (2, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_408 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 46), (1, false, 77), (1, false, 78), (1, true, 4), (1, true, 19), (1, true, 34), (1, true, 49), (1,
   true, 53), (1, true, 54)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_409 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (1, false, 67), (2, false, 78), (1, true, 0), (2, true, 4), (2, true, 19), (2, true, 34), (2,
   true, 53), (2, true, 54)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_410 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 38), (4, false, 41),
   (2, false, 42), (16, false, 46), (2, false, 51), (1, false, 57), (1, false, 69), (4, false, 77), (6, false,
   78), (2, false, 84)],
  [(1, false, 109), (2, false, 114), (1, false, 123), (2, false, 130), (3, false, 132), (3, false, 133), (1,
   false, 135), (8, true, 0), (2, true, 3), (8, true, 4), (4, true, 19), (2, true, 22), (4, true, 24), (4, true,
   34), (8, true, 49)],
  [(2, false, 52), (6, true, 53), (6, true, 54), (2, false, 76), (2, true, 88), (3, true, 89), (2, true, 100),
   (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_411 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (8, false, 6), (1, false, 8), (2, false, 13), (2, false, 26), (6, false, 41), (2, false, 42),
   (4, false, 43), (4, false, 46), (8, false, 56), (1, false, 67), (8, false, 74), (10, false, 75), (8, false,
   85), (12, false, 125)],
  [(12, false, 126), (4, false, 128), (2, false, 129), (2, false, 130), (2, false, 132), (2, false, 134), (2,
   false, 135), (8, false, 138), (8, false, 139), (8, false, 144), (8, true, 0), (8, true, 3), (8, true, 4), (8,
   true, 18), (2, true, 22)],
  [(6, true, 24), (8, true, 33), (8, true, 47), (8, true, 52), (8, true, 79), (2, true, 100), (8, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_412 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (8, false, 6), (1, false, 8), (2, false, 13), (2, false, 26), (2, false, 28), (2, false, 41),
   (2, false, 42), (4, false, 46), (4, false, 56), (1, false, 67), (4, false, 74), (6, false, 75), (4, false,
   85), (4, false, 110)],
  [(4, false, 114), (4, false, 128), (2, false, 129), (2, false, 130), (2, false, 131), (2, false, 132), (4,
   false, 142), (4, true, 0), (4, true, 3), (4, true, 4), (4, true, 18), (2, true, 22), (2, true, 24), (4, true,
   33), (4, true, 49)],
  [(4, true, 52), (2, false, 79), (2, true, 100), (4, false, 101), (4, false, 102), (4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_413 : List (List (Nat × Bool × Nat)) := [
  [(10, false, 5), (6, false, 6), (2, false, 26), (2, false, 27), (2, false, 38), (2, false, 41), (2, false, 51),
   (2, false, 56), (4, false, 67), (1, false, 69), (4, false, 74), (2, false, 75), (2, false, 85), (4, false,
   92), (2, false, 110)],
  [(2, false, 128), (4, true, 0), (4, true, 3), (4, true, 4), (4, true, 18), (2, true, 19), (2, true, 22), (2,
   true, 24), (4, true, 33), (2, true, 34), (2, false, 44), (4, true, 52), (4, true, 53), (2, true, 54), (8,
   false, 79)],
  [(4, false, 96), (2, false, 97), (4, false, 101), (2, false, 102), (4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_414 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 27), (2, false, 28),
   (2, false, 30), (2, false, 41), (2, false, 42), (2, false, 43), (1, false, 67), (2, false, 74), (2, false,
   75), (4, false, 110)],
  [(4, false, 114), (4, false, 125), (8, false, 126), (4, false, 128), (2, false, 138), (2, false, 139), (4,
   false, 142), (2, false, 144), (2, true, 0), (2, true, 3), (2, true, 4), (2, true, 22), (2, true, 24), (2,
   true, 47), (2, true, 52)],
  [(2, true, 79), (4, false, 101), (4, false, 102), (8, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_415 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 41), (2, false, 42),
   (2, false, 46), (1, false, 67), (2, false, 74), (2, false, 75), (4, false, 110), (4, false, 114), (4, false,
   128), (2, false, 130)],
  [(2, false, 131), (2, false, 132), (4, false, 142), (2, false, 143), (2, true, 0), (2, true, 3), (2, true, 4),
   (2, true, 22), (2, true, 24), (2, true, 49), (2, false, 54), (2, false, 79), (2, true, 88), (2, true, 89), (2,
   true, 100)],
  [(4, false, 101), (2, false, 102), (4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_416 : List (List (Nat × Bool × Nat)) := [
  [(10, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 27), (2, false, 28),
   (2, false, 41), (2, false, 42), (4, false, 67), (1, false, 69), (2, false, 74), (2, false, 75), (4, false,
   92), (2, false, 107)],
  [(4, false, 110), (6, false, 128), (4, true, 0), (4, true, 3), (4, true, 4), (2, true, 18), (2, true, 19), (2,
   true, 22), (2, true, 24), (2, true, 33), (2, true, 34), (2, true, 52), (4, true, 53), (4, true, 54), (8,
   false, 79)],
  [(4, false, 96), (2, true, 97), (4, false, 101), (4, false, 102), (4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_417 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 27), (2, false, 38),
   (8, false, 41), (2, false, 42), (4, false, 43), (6, false, 46), (2, false, 51), (6, false, 56), (1, false,
   67), (8, false, 74)],
  [(8, false, 75), (6, false, 85), (2, false, 107), (4, false, 112), (4, false, 118), (2, false, 119), (8, true,
   0), (8, true, 3), (8, true, 4), (6, true, 18), (2, true, 22), (4, true, 24), (6, true, 33), (8, true, 47), (8,
   true, 52)],
  [(2, false, 54), (4, false, 79), (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_418 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 27), (2, false, 38),
   (4, false, 41), (2, false, 42), (6, false, 46), (2, false, 51), (2, false, 56), (1, false, 67), (4, false,
   74), (4, false, 75)],
  [(2, false, 85), (2, false, 114), (2, false, 127), (4, true, 0), (4, true, 3), (4, true, 4), (2, true, 18), (2,
   true, 22), (4, true, 24), (2, true, 33), (4, true, 49), (4, true, 52), (2, false, 54), (4, false, 79), (2,
   false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_419 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 27), (2, false, 38),
   (4, false, 41), (2, false, 42), (2, false, 51), (4, false, 56), (6, false, 67), (6, false, 74), (6, false,
   75), (4, false, 85)],
  [(6, false, 92), (2, false, 107), (2, false, 128), (6, true, 0), (6, true, 3), (6, true, 4), (4, true, 18), (2,
   true, 19), (2, true, 22), (4, true, 24), (4, true, 33), (2, true, 34), (2, false, 44), (6, true, 52), (2,
   true, 53)],
  [(12, false, 79), (2, false, 96), (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_420 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 38), (6, false, 41),
   (2, false, 42), (2, false, 43), (4, false, 46), (2, false, 51), (1, false, 69), (2, false, 74), (2, false,
   75), (2, false, 107)],
  [(2, false, 112), (2, false, 118), (2, false, 130), (2, false, 131), (2, false, 132), (4, true, 0), (4, true,
   3), (4, true, 4), (2, true, 18), (2, false, 19), (2, true, 22), (4, true, 24), (2, true, 33), (2, false, 34),
   (4, true, 47)],
  [(2, false, 54), (2, false, 79), (2, true, 88), (2, true, 89), (2, true, 100), (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_421 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 5), (16, false, 6), (2, false, 10), (4, false, 13), (4, false, 26), (4, false, 27), (4, false, 30),
   (6, false, 38), (8, false, 41), (4, false, 42), (10, false, 46), (4, false, 51), (1, false, 67), (1, false,
   69), (4, false, 74)],
  [(4, false, 75), (2, false, 110), (2, false, 112), (4, false, 114), (6, true, 0), (6, true, 3), (6, true, 4),
   (2, true, 18), (2, false, 19), (4, true, 22), (6, true, 24), (2, true, 33), (2, false, 34), (6, true, 49), (4,
   true, 52)],
  [(4, false, 54), (6, false, 79), (6, false, 101), (2, false, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_422 : List (List (Nat × Bool × Nat)) := [
  [(10, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 27), (2, false, 38),
   (4, false, 41), (2, false, 42), (2, false, 51), (4, false, 67), (1, false, 69), (2, false, 74), (2, false,
   75), (4, false, 92)],
  [(2, false, 107), (2, false, 128), (4, true, 0), (4, true, 3), (4, true, 4), (2, true, 18), (2, true, 22), (4,
   true, 24), (2, true, 33), (2, false, 44), (2, true, 52), (2, true, 53), (10, false, 79), (2, false, 96), (2,
   false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_423 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 5), (6, false, 6), (2, false, 26), (2, false, 28), (4, false, 30), (9, false, 41), (9, false, 46),
   (3, false, 56), (2, false, 61), (3, false, 69), (3, false, 74), (3, false, 75), (9, false, 77), (9, false,
   78), (3, false, 85)],
  [(2, false, 129), (2, false, 130), (2, false, 132), (2, false, 134), (9, true, 0), (9, true, 3), (9, true, 4),
   (9, true, 18), (3, true, 19), (2, true, 22), (6, true, 24), (9, true, 33), (3, true, 34), (9, true, 47), (1,
   true, 52)],
  [(9, true, 53), (9, true, 54), (2, true, 100)]
]

end PNP.BEGY19RepairedNextFarkasCase2CertsB
