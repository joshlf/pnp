/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BEGY19RepairedNextFarkasCase2Defs

/-!
# Case-2b (`w* > 2m`) Precomputed Farkas Certificates (Part 3) (BEGY '19 §4)

Slice (`424..635`) of `636` precomputed Case-2b Farkas certificates.

Reference: Mark Braverman, Klim Efremenko, Ran Gelles, and Michael A. Yitayew, *Optimal Short-Circuit
Resilient Formulas* (*CCC 2019*, LIPIcs Vol. 137, pp. 10:1–10:22,
`https://doi.org/10.4230/LIPIcs.CCC.2019.10`; full version `arXiv:1807.05014v2`,
`https://doi.org/10.48550/arXiv.1807.05014`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BEGY19RepairedNextFarkasCase2CertsC

/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_424 : List (List (Nat × Bool × Nat)) := [
  [(10, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 38), (4, false, 41),
   (2, false, 42), (16, false, 46), (2, false, 51), (8, false, 56), (2, false, 61), (4, false, 67), (1, false,
   69), (10, false, 74)],
  [(10, false, 75), (10, false, 78), (8, false, 85), (2, false, 114), (2, false, 129), (2, false, 130), (2,
   false, 132), (2, false, 134), (12, true, 0), (12, true, 3), (12, true, 4), (10, true, 18), (8, true, 19), (2,
   true, 22), (4, true, 24)],
  [(10, true, 33), (8, true, 34), (12, true, 49), (8, true, 52), (10, true, 53), (8, true, 54), (2, true, 100),
   (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_425 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (2, false, 56), (1, false, 67), (2, false, 74), (2, false, 75), (2, false, 78), (2, false, 85),
   (1, true, 0), (2, true, 3), (2, true, 4), (2, true, 18), (2, true, 19), (2, true, 33), (2, true, 34), (2,
   true, 52)],
  [(2, true, 53), (2, true, 54)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_426 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 5), (8, false, 6), (1, false, 10), (2, false, 13), (2, false, 26), (2, false, 27), (2, false, 30),
   (2, false, 38), (4, false, 41), (2, false, 42), (16, false, 46), (2, false, 51), (1, false, 69), (2, false,
   74), (2, false, 75)],
  [(4, false, 77), (6, false, 78), (2, false, 114), (8, true, 0), (4, true, 3), (8, true, 4), (2, true, 18), (4,
   true, 19), (2, true, 22), (4, true, 24), (2, true, 33), (4, true, 34), (8, true, 49), (2, true, 52), (6, true,
   53)],
  [(4, true, 54), (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_427 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (6, false, 5), (4, false, 6), (2, false, 26), (2, false, 41), (2, false, 42), (2, false, 43),
   (4, false, 64), (1, false, 66), (1, false, 68), (4, false, 109), (2, false, 113), (4, false, 124), (4, false,
   125), (4, false, 126)],
  [(2, false, 132), (2, false, 133), (4, false, 134), (4, false, 138), (2, false, 139), (2, false, 143), (2,
   false, 144), (2, true, 3), (2, true, 4), (2, false, 18), (2, true, 22), (2, true, 24), (2, false, 31), (2,
   true, 47), (2, false, 52)],
  [(2, true, 55), (2, true, 76), (2, true, 79), (2, false, 100), (2, true, 102), (4, false, 117), (4, false,
   120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_428 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (4, false, 5), (6, false, 6), (2, false, 26), (2, false, 41), (2, false, 42), (2, false, 46),
   (4, false, 64), (1, false, 66), (1, false, 68), (2, false, 109), (2, false, 110), (2, false, 114), (2, false,
   124), (4, false, 125)],
  [(4, false, 126), (2, false, 128), (2, false, 131), (2, false, 132), (2, false, 133), (2, false, 134), (6,
   false, 138), (4, false, 139), (2, false, 142), (2, false, 144), (2, true, 3), (2, true, 4), (2, false, 18),
   (2, true, 22), (2, true, 24)],
  [(2, false, 31), (2, true, 49), (2, false, 52), (2, true, 55), (2, true, 76), (2, true, 79), (2, false, 101),
   (2, false, 117), (6, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_429 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (18, false, 5), (12, false, 6), (4, false, 26), (3, false, 27), (5, false, 28), (5, false, 29),
   (5, false, 41), (5, false, 51), (6, false, 61), (12, false, 64), (6, false, 66), (3, false, 68), (6, false,
   92), (6, false, 109)],
  [(2, false, 110), (6, false, 122), (2, false, 128), (6, false, 130), (6, false, 131), (6, false, 132), (6,
   false, 134), (1, false, 140), (1, false, 141), (6, true, 3), (6, true, 4), (6, false, 18), (1, true, 19), (4,
   true, 22), (5, true, 24)],
  [(6, false, 31), (1, true, 32), (5, false, 35), (5, false, 44), (12, false, 52), (6, true, 53), (6, true, 54),
   (6, true, 55), (6, true, 76), (6, false, 79), (6, false, 96), (4, false, 97), (6, true, 98), (6, false, 101),
   (2, false, 102)],
  [(6, false, 117), (12, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_430 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (6, false, 5), (4, false, 6), (1, false, 9), (2, false, 26), (2, false, 27), (2, false, 28),
   (4, false, 30), (2, false, 41), (2, false, 42), (2, false, 43), (2, false, 62), (6, false, 64), (2, false,
   66), (6, false, 109)],
  [(2, false, 121), (8, false, 122), (2, false, 137), (2, false, 140), (2, false, 141), (2, true, 3), (2, true,
   4), (6, false, 18), (2, true, 19), (2, true, 22), (2, true, 24), (6, false, 31), (2, true, 32), (2, true, 47),
   (2, false, 53)],
  [(2, true, 55), (2, true, 76), (2, false, 79), (6, false, 88), (2, true, 90), (6, false, 100), (2, true, 101),
   (2, true, 102), (8, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_431 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (14, false, 5), (12, false, 6), (1, false, 7), (4, false, 26), (4, false, 27), (4, false, 28),
   (4, false, 41), (8, false, 42), (4, false, 43), (14, false, 64), (4, false, 66), (3, false, 68), (2, false,
   73), (2, false, 86)],
  [(12, false, 109), (4, false, 121), (16, false, 122), (8, false, 127), (8, false, 128), (4, false, 131), (4,
   false, 137), (4, false, 140), (4, false, 141), (4, false, 142), (4, true, 3), (4, true, 4), (10, false, 18),
   (4, true, 22), (4, true, 24)],
  [(10, false, 31), (4, true, 49), (2, false, 52), (6, false, 53), (2, false, 54), (4, true, 55), (4, true, 76),
   (18, false, 79), (12, false, 88), (4, true, 90), (12, false, 100), (4, true, 101), (4, true, 102), (16, false,
   117), (4, true, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_432 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (8, false, 5), (4, false, 6), (1, false, 9), (1, false, 16), (2, false, 26), (6, false, 27),
   (4, false, 28), (6, false, 29), (2, false, 41), (2, false, 51), (8, false, 64), (2, false, 66), (2, false,
   92), (2, false, 108)],
  [(8, false, 109), (2, false, 124), (4, false, 127), (2, false, 128), (2, false, 132), (2, false, 141), (2,
   true, 3), (2, true, 4), (8, false, 18), (2, true, 22), (2, true, 24), (8, false, 31), (2, false, 35), (2,
   false, 44), (2, false, 52)],
  [(2, false, 54), (2, true, 55), (2, true, 76), (8, false, 79), (6, false, 88), (2, true, 89), (2, true, 90),
   (2, false, 96), (2, false, 97), (4, false, 98), (6, false, 100), (2, false, 101), (2, true, 102), (8, false,
   117), (2, true, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_433 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (3, false, 5), (2, false, 6), (1, false, 26), (1, false, 29), (3, false, 41), (1, false, 42),
   (2, false, 46), (4, false, 64), (1, false, 68), (3, false, 109), (2, false, 112), (1, false, 113), (2, false,
   118), (2, false, 119)],
  [(3, false, 124), (2, false, 130), (2, false, 131), (2, false, 132), (2, false, 133), (3, false, 134), (2,
   false, 143), (2, true, 3), (2, true, 4), (2, false, 18), (1, false, 19), (1, true, 22), (1, true, 24), (2,
   false, 31), (1, false, 32)],
  [(2, true, 47), (4, false, 52), (2, false, 54), (2, true, 55), (2, true, 76), (2, false, 79), (1, false, 100),
   (2, true, 102), (3, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_434 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (6, false, 5), (4, false, 6), (1, false, 7), (2, false, 26), (2, false, 28), (2, false, 41),
   (2, false, 42), (2, false, 46), (2, false, 64), (1, false, 68), (4, false, 109), (2, false, 113), (2, false,
   121), (6, false, 122)],
  [(2, false, 130), (4, false, 131), (2, false, 132), (4, false, 134), (2, false, 136), (2, true, 3), (2, true,
   4), (2, false, 19), (2, true, 22), (2, true, 24), (2, false, 32), (2, true, 49), (2, false, 52), (2, true,
   54), (2, true, 55)],
  [(2, true, 76), (2, false, 79), (2, false, 100), (6, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_435 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (18, false, 5), (12, false, 6), (4, false, 26), (4, false, 27), (4, false, 28), (6, false, 29),
   (6, false, 41), (6, false, 51), (6, false, 61), (12, false, 64), (6, false, 66), (3, false, 68), (6, false,
   92), (6, false, 109)],
  [(6, false, 122), (6, false, 130), (6, false, 131), (6, false, 132), (6, false, 134), (6, true, 3), (6, true,
   4), (6, false, 18), (4, true, 22), (6, true, 24), (6, false, 31), (6, false, 35), (6, false, 44), (12, false,
   52), (6, true, 53)],
  [(4, true, 54), (6, true, 55), (6, true, 76), (6, false, 79), (6, false, 96), (6, false, 97), (6, false, 98),
   (6, false, 101), (6, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_436 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (6, false, 5), (4, false, 6), (1, false, 9), (2, false, 26), (2, false, 27), (2, false, 28),
   (2, false, 41), (2, false, 42), (2, false, 43), (6, false, 64), (2, false, 66), (2, false, 73), (2, false,
   108), (6, false, 109)],
  [(2, false, 118), (2, false, 119), (8, false, 122), (2, false, 127), (2, false, 128), (2, false, 131), (2,
   false, 140), (4, false, 141), (2, false, 142), (2, true, 3), (2, true, 4), (6, false, 18), (2, true, 19), (2,
   true, 22), (2, true, 24)],
  [(6, false, 31), (2, true, 32), (2, true, 47), (2, false, 53), (2, true, 55), (2, true, 76), (6, false, 79),
   (6, false, 88), (2, true, 90), (6, false, 100), (2, true, 101), (2, true, 102), (8, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_437 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (14, false, 5), (12, false, 6), (1, false, 7), (4, false, 26), (4, false, 27), (4, false, 28),
   (4, false, 41), (8, false, 42), (4, false, 43), (14, false, 64), (4, false, 66), (3, false, 68), (2, false,
   73), (2, false, 86)],
  [(12, false, 109), (4, false, 118), (16, false, 122), (8, false, 127), (8, false, 128), (4, false, 131), (4,
   false, 137), (4, false, 140), (4, false, 141), (4, false, 142), (4, true, 3), (4, true, 4), (10, false, 18),
   (4, true, 22), (4, true, 24)],
  [(10, false, 31), (4, true, 49), (2, false, 52), (6, false, 53), (2, false, 54), (4, true, 55), (4, true, 76),
   (18, false, 79), (12, false, 88), (4, true, 90), (12, false, 100), (4, true, 101), (4, true, 102), (16, false,
   117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_438 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (8, false, 5), (4, false, 6), (1, false, 7), (2, false, 26), (2, false, 28), (2, false, 41),
   (2, false, 42), (6, false, 64), (2, false, 66), (1, false, 68), (2, false, 92), (6, false, 109), (2, false,
   118), (6, false, 124)],
  [(2, false, 127), (2, false, 128), (2, false, 140), (2, false, 141), (2, true, 3), (2, true, 4), (4, false,
   18), (2, true, 22), (2, true, 24), (4, false, 31), (2, false, 52), (2, false, 53), (2, true, 55), (2, true,
   76), (6, false, 79)],
  [(4, false, 88), (2, true, 89), (2, true, 90), (2, true, 96), (2, true, 97), (4, false, 100), (2, true, 101),
   (2, true, 102), (6, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_439 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (1, false, 5), (4, false, 6), (1, false, 26), (3, false, 41), (1, false, 42), (1, false, 43),
   (2, false, 46), (1, false, 51), (1, false, 61), (4, false, 64), (1, false, 68), (1, false, 87), (1, false,
   107), (1, false, 109)],
  [(1, false, 112), (1, false, 116), (1, false, 122), (2, false, 124), (1, false, 130), (2, false, 132), (1,
   false, 133), (2, false, 134), (1, false, 135), (2, true, 3), (2, true, 4), (2, false, 18), (1, false, 19), (1,
   true, 22), (2, true, 24)],
  [(2, false, 31), (1, false, 32), (1, false, 35), (2, true, 47), (4, false, 52), (1, false, 54), (2, true, 55),
   (1, true, 76), (1, false, 79), (1, true, 100), (1, false, 101), (1, true, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_440 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (2, false, 5), (8, false, 6), (2, false, 26), (2, false, 41), (2, false, 42), (2, false, 46),
   (6, false, 64), (1, false, 66), (1, false, 68), (2, false, 87), (2, false, 109), (4, false, 110), (4, false,
   114), (2, false, 116)],
  [(2, false, 122), (2, false, 124), (4, false, 128), (2, false, 130), (2, false, 131), (4, false, 132), (4,
   false, 133), (4, false, 134), (2, false, 135), (4, false, 142), (2, true, 3), (2, true, 4), (4, false, 18),
   (2, true, 22), (2, true, 24)],
  [(4, false, 31), (2, true, 49), (6, false, 52), (2, true, 55), (2, true, 76), (2, false, 79), (2, true, 100),
   (4, false, 101), (2, false, 102), (4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_441 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (10, false, 5), (8, false, 6), (1, false, 16), (2, false, 26), (2, false, 27), (2, false, 41),
   (2, false, 51), (2, false, 61), (6, false, 64), (3, false, 66), (2, false, 68), (2, false, 87), (4, false,
   92), (4, false, 110)],
  [(2, false, 115), (2, false, 116), (6, false, 125), (10, false, 126), (2, false, 128), (2, false, 132), (2,
   false, 134), (2, false, 135), (4, true, 3), (4, true, 4), (2, false, 18), (2, true, 22), (2, true, 24), (2,
   false, 31), (2, false, 35)],
  [(2, false, 44), (6, false, 52), (4, true, 53), (4, true, 54), (4, true, 55), (4, true, 79), (6, false, 96),
   (2, false, 97), (4, true, 98), (2, true, 100), (6, false, 101), (4, false, 102), (10, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_442 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 1), (1, false, 5), (4, false, 6), (1, false, 26), (1, false, 27), (2, false, 41), (1, false, 42),
   (1, false, 46), (2, false, 64), (1, false, 68), (1, false, 86), (1, false, 109), (2, false, 110), (1, false,
   112), (1, false, 114)],
  [(1, false, 122), (1, false, 123), (2, false, 124), (2, false, 127), (3, false, 128), (1, false, 132), (1,
   false, 133), (2, false, 135), (1, true, 3), (1, true, 4), (1, false, 18), (1, false, 19), (1, true, 22), (1,
   true, 24), (1, false, 31)],
  [(1, false, 32), (1, true, 47), (2, false, 52), (1, true, 55), (2, false, 79), (1, true, 89), (2, false, 101),
   (2, false, 102), (1, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_443 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (2, false, 5), (8, false, 6), (2, false, 26), (2, false, 41), (2, false, 42), (2, false, 46),
   (2, false, 61), (2, false, 64), (1, false, 66), (1, false, 68), (2, false, 86), (4, false, 110), (4, false,
   114), (4, false, 125)],
  [(8, false, 126), (2, false, 132), (2, false, 135), (2, false, 138), (4, false, 139), (2, true, 4), (2, false,
   18), (2, true, 22), (2, true, 24), (2, false, 31), (2, true, 49), (4, false, 52), (2, true, 54), (2, true,
   55), (2, false, 76)],
  [(2, true, 79), (2, true, 88), (2, true, 89), (2, true, 90), (2, true, 100), (4, false, 101), (4, false, 102),
   (8, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_444 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 1), (3, false, 5), (4, false, 6), (1, false, 26), (1, false, 27), (1, false, 41), (1, false, 51),
   (1, false, 64), (1, false, 65), (1, false, 66), (1, false, 68), (1, false, 73), (1, false, 86), (1, false,
   92), (2, false, 110)],
  [(1, false, 115), (1, false, 123), (2, false, 125), (4, false, 126), (2, false, 128), (1, false, 132), (1,
   false, 133), (1, false, 135), (1, true, 3), (1, true, 4), (1, false, 19), (1, true, 22), (1, true, 24), (1,
   false, 32), (1, false, 35)],
  [(1, false, 44), (2, false, 52), (1, true, 53), (1, true, 55), (1, false, 76), (1, true, 79), (1, true, 88),
   (1, true, 89), (3, false, 96), (1, false, 97), (1, true, 98), (1, true, 100), (3, false, 101), (2, false,
   102), (4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_445 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (1, false, 5), (4, false, 6), (1, false, 26), (5, false, 41), (1, false, 42), (1, false, 43),
   (4, false, 46), (1, false, 51), (6, false, 64), (1, false, 68), (1, false, 87), (1, false, 107), (1, false,
   109), (3, false, 112)],
  [(1, false, 116), (3, false, 118), (2, false, 119), (1, false, 122), (2, false, 124), (3, false, 125), (1,
   false, 130), (1, false, 131), (2, false, 132), (2, false, 133), (2, false, 134), (1, false, 135), (2, true,
   3), (4, true, 4), (4, false, 18)],
  [(1, false, 19), (1, true, 22), (2, true, 24), (4, false, 31), (1, false, 32), (1, false, 35), (4, true, 47),
   (6, false, 52), (1, false, 54), (4, true, 55), (1, true, 76), (1, false, 79), (1, true, 100), (1, false,
   101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_446 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (4, false, 5), (16, false, 6), (4, false, 26), (8, false, 41), (4, false, 42), (10, false, 46),
   (4, false, 51), (14, false, 64), (1, false, 66), (3, false, 68), (4, false, 87), (4, false, 109), (2, false,
   110), (2, false, 112)],
  [(4, false, 114), (4, false, 116), (4, false, 122), (8, false, 124), (8, false, 132), (8, false, 133), (8,
   false, 134), (4, false, 135), (6, true, 3), (6, true, 4), (8, false, 18), (2, false, 19), (4, true, 22), (6,
   true, 24), (8, false, 31)],
  [(2, false, 32), (4, false, 35), (6, true, 49), (14, false, 52), (4, false, 54), (6, true, 55), (4, false, 79),
   (4, true, 100), (6, false, 101), (2, false, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_447 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (5, false, 5), (4, false, 6), (1, false, 26), (1, false, 27), (2, false, 41), (2, false, 51),
   (3, false, 64), (2, false, 66), (1, false, 68), (1, false, 87), (2, false, 92), (1, false, 116), (1, false,
   122), (1, false, 130)],
  [(1, false, 131), (1, false, 132), (1, false, 133), (1, false, 134), (2, true, 3), (2, true, 4), (1, false,
   18), (1, true, 22), (2, true, 24), (1, false, 31), (2, false, 35), (2, false, 44), (3, false, 52), (2, true,
   53), (2, true, 55)],
  [(1, true, 76), (3, false, 79), (2, false, 96), (2, false, 97), (2, false, 98), (1, true, 100), (2, false,
   101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_448 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (1, false, 5), (4, false, 6), (1, false, 26), (1, false, 27), (5, false, 41), (1, false, 42),
   (4, false, 46), (4, false, 64), (1, false, 68), (1, false, 86), (1, false, 107), (1, false, 108), (2, false,
   112), (3, false, 118)],
  [(2, false, 119), (2, false, 127), (2, false, 128), (1, false, 141), (1, true, 3), (4, true, 4), (3, false,
   18), (1, false, 19), (1, true, 22), (3, true, 24), (3, false, 31), (1, false, 32), (4, true, 47), (4, false,
   52), (4, true, 55)],
  [(2, false, 79), (1, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_449 : List (List (Nat × Bool × Nat)) := [
  [(3, false, 1), (1, false, 5), (4, false, 6), (1, false, 26), (1, false, 27), (2, false, 41), (1, false, 42),
   (4, false, 46), (1, false, 51), (4, false, 64), (1, false, 66), (1, false, 86), (1, false, 109), (1, false,
   114), (1, false, 122)],
  [(1, false, 123), (2, false, 124), (1, false, 127), (1, false, 132), (1, false, 133), (1, false, 135), (1,
   false, 3), (3, true, 4), (5, false, 18), (1, true, 19), (1, true, 22), (2, true, 24), (5, false, 31), (1,
   true, 32), (1, false, 35)],
  [(3, true, 49), (4, false, 52), (1, false, 54), (3, true, 55), (2, false, 79), (1, true, 89), (1, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_450 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (12, false, 5), (8, false, 6), (2, false, 26), (2, false, 27), (4, false, 41), (2, false, 42),
   (2, false, 51), (8, false, 64), (4, false, 66), (3, false, 68), (2, false, 86), (4, false, 92), (4, false,
   109), (2, false, 119)],
  [(4, false, 122), (4, false, 123), (8, false, 124), (2, false, 128), (4, false, 132), (4, false, 133), (2,
   false, 135), (4, true, 3), (4, true, 4), (4, false, 18), (2, true, 22), (4, true, 24), (4, false, 31), (2,
   false, 35), (2, false, 44)],
  [(8, false, 52), (4, true, 53), (2, true, 54), (4, true, 55), (8, false, 79), (4, true, 89), (4, false, 96),
   (2, false, 97), (2, false, 98), (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_451 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (6, false, 5), (6, false, 6), (2, false, 26), (4, false, 29), (2, false, 30), (8, false, 41),
   (2, false, 42), (6, false, 46), (6, false, 61), (12, false, 64), (3, false, 68), (6, false, 77), (6, false,
   78), (6, false, 109)],
  [(6, false, 122), (6, false, 124), (6, false, 130), (6, false, 131), (6, false, 132), (6, false, 134), (6,
   false, 143), (4, false, 144), (6, true, 3), (6, true, 4), (6, false, 18), (2, true, 19), (2, true, 22), (4,
   true, 24), (6, false, 31)],
  [(2, true, 32), (6, true, 47), (12, false, 52), (6, true, 53), (2, true, 54), (6, true, 55), (6, true, 76), (6,
   true, 102), (6, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_452 : List (List (Nat × Bool × Nat)) := [
  [(10, false, 1), (12, false, 5), (12, false, 6), (4, false, 26), (8, false, 29), (6, false, 41), (4, false,
   42), (18, false, 46), (2, false, 51), (12, false, 61), (22, false, 64), (1, false, 66), (5, false, 68), (8,
   false, 77), (10, false, 78)],
  [(12, false, 109), (2, false, 114), (12, false, 122), (12, false, 124), (12, false, 130), (12, false, 131),
   (12, false, 132), (12, false, 134), (10, false, 143), (6, false, 144), (10, true, 3), (10, true, 4), (12,
   false, 18), (4, true, 19), (4, true, 22)],
  [(6, true, 24), (12, false, 31), (4, true, 32), (2, false, 35), (10, true, 49), (22, false, 52), (10, true,
   53), (2, true, 54), (10, true, 55), (10, true, 76), (2, false, 101), (10, true, 102), (12, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_453 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (12, false, 5), (6, false, 6), (2, false, 26), (5, false, 29), (3, false, 41), (2, false, 42),
   (1, false, 51), (7, false, 61), (13, false, 64), (1, false, 65), (3, false, 66), (3, false, 68), (6, false,
   78), (7, false, 109)],
  [(7, false, 122), (2, false, 124), (7, false, 130), (7, false, 131), (7, false, 132), (7, false, 134), (4,
   false, 143), (6, true, 3), (6, true, 4), (7, false, 18), (2, true, 19), (2, true, 22), (3, true, 24), (7,
   false, 31), (2, true, 32)],
  [(1, false, 35), (1, false, 44), (13, false, 52), (6, true, 53), (1, true, 54), (6, true, 55), (6, true, 76),
   (1, false, 96), (1, false, 97), (1, false, 98), (1, false, 101), (6, true, 102), (7, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_454 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (6, false, 5), (6, false, 6), (2, false, 26), (2, false, 27), (6, false, 41), (6, false, 46),
   (12, false, 64), (3, false, 68), (6, false, 109), (6, false, 118), (6, false, 119), (6, false, 121), (12,
   false, 122), (6, false, 126)],
  [(6, false, 127), (12, false, 128), (8, false, 136), (6, false, 140), (6, false, 141), (6, false, 142), (6,
   false, 143), (6, true, 3), (6, true, 4), (6, false, 18), (2, true, 22), (6, true, 24), (6, false, 31), (6,
   true, 47), (6, false, 52)],
  [(6, true, 55), (6, true, 76), (6, false, 88), (6, true, 90), (6, false, 100), (6, true, 101), (6, true, 102),
   (12, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_455 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 1), (18, false, 5), (12, false, 6), (4, false, 26), (4, false, 28), (6, false, 30), (6, false,
   41), (6, false, 42), (18, false, 46), (30, false, 64), (3, false, 66), (6, false, 68), (18, false, 109), (6,
   false, 118), (12, false, 119)],
  [(12, false, 121), (30, false, 122), (6, false, 126), (12, false, 128), (12, false, 140), (12, false, 141),
   (12, false, 142), (12, false, 143), (12, true, 3), (12, true, 4), (18, false, 18), (6, true, 19), (4, true,
   22), (6, true, 24), (18, false, 31)],
  [(6, true, 32), (12, true, 49), (12, false, 52), (12, true, 55), (12, true, 76), (18, false, 88), (12, true,
   90), (18, false, 100), (12, true, 101), (12, true, 102), (30, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_456 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (12, false, 5), (6, false, 6), (2, false, 26), (4, false, 28), (4, false, 29), (4, false, 30),
   (4, false, 41), (4, false, 42), (18, false, 64), (3, false, 66), (3, false, 68), (6, false, 78), (12, false,
   109), (2, false, 112)],
  [(12, false, 122), (2, false, 126), (2, false, 127), (6, false, 132), (6, false, 133), (4, false, 140), (4,
   false, 141), (6, false, 143), (6, true, 3), (6, true, 4), (12, false, 18), (2, true, 19), (2, true, 22), (2,
   true, 24), (12, false, 31)],
  [(2, true, 32), (12, false, 52), (6, true, 55), (6, true, 76), (6, false, 88), (6, true, 89), (6, true, 90),
   (6, true, 96), (4, true, 97), (6, true, 98), (6, false, 100), (4, true, 101), (6, true, 102), (12, false,
   117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_457 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (6, false, 5), (6, false, 6), (2, false, 26), (4, false, 30), (6, false, 41), (6, false, 46),
   (2, false, 61), (6, false, 64), (3, false, 68), (6, false, 77), (6, false, 78), (2, false, 129), (2, false,
   132), (2, false, 134)],
  [(6, true, 3), (6, true, 4), (2, true, 22), (6, true, 24), (6, true, 47), (8, false, 52), (6, true, 53), (6,
   true, 54), (6, true, 55), (2, false, 76), (2, true, 100), (2, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_458 : List (List (Nat × Bool × Nat)) := [
  [(7, false, 1), (7, false, 5), (4, false, 6), (1, false, 26), (2, false, 41), (1, false, 42), (8, false, 46),
   (1, false, 51), (2, false, 61), (9, false, 64), (3, false, 66), (1, false, 68), (6, false, 78), (1, false,
   87), (1, false, 109)],
  [(1, false, 114), (1, false, 116), (1, false, 122), (2, false, 124), (2, false, 132), (2, false, 134), (1,
   false, 135), (2, true, 3), (7, true, 4), (7, false, 18), (5, true, 19), (1, true, 22), (2, true, 24), (7,
   false, 31), (5, true, 32)],
  [(1, false, 35), (7, true, 49), (9, false, 52), (6, true, 53), (5, true, 54), (7, true, 55), (1, true, 100),
   (1, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_459 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 1), (2, false, 5), (2, false, 64), (1, false, 66), (2, false, 78), (2, true, 4), (2, false, 18),
   (2, true, 19), (2, false, 31), (2, true, 32), (2, false, 52), (2, true, 53), (2, true, 54), (2, true, 55)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_460 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (6, false, 5), (6, false, 6), (2, false, 26), (4, false, 30), (6, false, 41), (6, false, 46),
   (10, false, 64), (3, false, 68), (6, false, 77), (6, false, 78), (4, false, 106), (4, false, 109), (4, false,
   123), (2, false, 124)],
  [(6, false, 132), (10, false, 133), (6, false, 135), (6, true, 3), (6, true, 4), (4, false, 18), (2, true, 22),
   (6, true, 24), (4, false, 31), (6, true, 47), (12, false, 52), (6, true, 53), (6, true, 54), (6, true, 55),
   (2, false, 76)],
  [(2, true, 88), (6, true, 89), (2, true, 90), (2, true, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_461 : List (List (Nat × Bool × Nat)) := [
  [(7, false, 1), (7, false, 5), (4, false, 6), (1, false, 26), (1, false, 27), (2, false, 41), (1, false, 42),
   (8, false, 46), (1, false, 51), (14, false, 64), (3, false, 66), (1, false, 68), (6, false, 78), (1, false,
   86), (7, false, 109)],
  [(1, false, 114), (7, false, 123), (14, false, 124), (1, false, 126), (1, false, 127), (7, false, 132), (7,
   false, 133), (7, false, 135), (1, true, 3), (7, true, 4), (13, false, 18), (5, true, 19), (1, true, 22), (2,
   true, 24), (13, false, 31)],
  [(5, true, 32), (1, false, 35), (7, true, 49), (14, false, 52), (6, true, 53), (5, true, 54), (7, true, 55),
   (7, true, 89), (1, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_462 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 1), (2, false, 5), (4, false, 64), (1, false, 66), (2, false, 78), (2, false, 109), (2, false,
   122), (2, false, 123), (4, false, 124), (2, false, 132), (2, false, 133), (2, false, 135), (2, true, 4), (4,
   false, 18), (2, true, 19)],
  [(4, false, 31), (2, true, 32), (4, false, 52), (2, true, 53), (2, true, 54), (2, true, 55), (2, true, 89)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_463 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (2, false, 5), (8, false, 6), (2, false, 26), (2, false, 27), (2, false, 28), (6, false, 30),
   (6, false, 41), (2, false, 42), (2, false, 43), (4, false, 46), (12, false, 64), (1, false, 66), (1, false,
   68), (6, false, 74)],
  [(6, false, 75), (4, false, 85), (2, false, 87), (6, true, 3), (6, true, 4), (6, false, 18), (2, true, 22), (6,
   true, 24), (6, false, 31), (6, true, 47), (6, false, 52), (2, true, 54), (6, true, 55)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_464 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (1, false, 5), (4, false, 6), (1, false, 26), (1, false, 27), (1, false, 30), (1, false, 41),
   (1, false, 42), (2, false, 46), (5, false, 64), (1, false, 66), (2, false, 74), (3, false, 75), (2, false,
   85), (1, false, 87)],
  [(2, false, 110), (2, false, 114), (2, false, 128), (2, true, 3), (2, true, 4), (3, false, 18), (1, true, 19),
   (1, true, 22), (1, true, 24), (3, false, 31), (1, true, 32), (2, true, 49), (2, false, 52), (2, true, 55), (1,
   false, 79)],
  [(2, false, 101), (1, false, 102), (2, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_465 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (10, false, 5), (6, false, 6), (2, false, 26), (2, false, 27), (2, false, 41), (2, false, 51),
   (6, false, 64), (4, false, 66), (1, false, 68), (4, false, 74), (2, false, 75), (2, false, 85), (4, false,
   92), (2, false, 110)],
  [(8, false, 125), (10, false, 126), (2, false, 128), (2, false, 139), (2, false, 144), (4, true, 3), (4, true,
   4), (2, false, 18), (2, true, 19), (2, true, 22), (2, true, 24), (2, false, 31), (2, true, 32), (2, false,
   35), (2, false, 44)],
  [(2, false, 52), (4, true, 53), (2, true, 54), (4, true, 55), (4, true, 79), (4, false, 96), (2, false, 97),
   (4, true, 98), (4, false, 101), (2, false, 102), (10, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_466 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 1), (1, false, 5), (4, false, 6), (1, false, 26), (1, false, 28), (1, false, 30), (2, false, 41),
   (1, false, 42), (1, false, 46), (1, false, 61), (1, false, 64), (1, false, 68), (1, false, 86), (2, false,
   110), (1, false, 112)],
  [(1, false, 114), (1, false, 125), (2, false, 126), (1, false, 132), (1, false, 138), (1, false, 139), (1,
   true, 3), (1, true, 4), (1, false, 19), (1, true, 22), (1, true, 24), (1, false, 32), (1, true, 47), (2,
   false, 52), (1, true, 54)],
  [(1, true, 55), (1, true, 79), (1, true, 88), (1, true, 89), (1, true, 90), (1, true, 100), (2, false, 101),
   (2, false, 102), (2, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_467 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (2, false, 5), (8, false, 6), (2, false, 26), (2, false, 41), (2, false, 42), (2, false, 46),
   (2, false, 64), (1, false, 66), (1, false, 68), (2, false, 86), (4, false, 110), (4, false, 114), (4, false,
   126), (4, false, 128)],
  [(2, false, 131), (2, false, 132), (2, false, 133), (4, false, 142), (2, false, 143), (2, true, 4), (2, false,
   18), (2, true, 22), (2, true, 24), (2, false, 31), (2, true, 49), (4, false, 52), (2, false, 54), (2, true,
   55), (2, false, 79)],
  [(2, true, 88), (2, true, 89), (2, true, 90), (2, true, 100), (4, false, 101), (2, false, 102), (4, false,
   120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_468 : List (List (Nat × Bool × Nat)) := [
  [(3, false, 1), (9, false, 5), (7, false, 6), (2, false, 26), (2, false, 27), (3, false, 41), (1, false, 42),
   (2, false, 51), (3, false, 61), (6, false, 64), (3, false, 66), (2, false, 68), (1, false, 86), (3, false,
   92), (3, false, 109)],
  [(1, false, 110), (3, false, 123), (1, false, 127), (3, false, 132), (1, false, 135), (3, true, 3), (3, true,
   4), (3, false, 18), (2, true, 22), (3, true, 24), (3, false, 31), (2, false, 35), (2, false, 44), (6, false,
   52), (3, true, 53)],
  [(1, true, 54), (3, true, 55), (5, false, 79), (3, true, 89), (3, false, 96), (2, false, 97), (2, false, 98),
   (3, false, 101), (1, false, 102), (1, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_469 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 1), (2, false, 5), (8, false, 6), (2, false, 26), (2, false, 27), (8, false, 41), (2, false, 42),
   (4, false, 43), (6, false, 46), (2, false, 51), (16, false, 64), (1, false, 66), (1, false, 68), (8, false,
   74), (8, false, 75)],
  [(6, false, 85), (2, false, 87), (2, false, 107), (4, false, 112), (4, false, 118), (2, false, 119), (2, false,
   128), (8, true, 3), (8, true, 4), (8, false, 18), (2, true, 22), (4, true, 24), (8, false, 31), (2, false,
   35), (8, true, 47)],
  [(8, false, 52), (2, false, 54), (8, true, 55), (4, false, 79), (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_470 : List (List (Nat × Bool × Nat)) := [
  [(3, false, 1), (1, false, 5), (4, false, 6), (1, false, 26), (1, false, 27), (2, false, 41), (1, false, 42),
   (4, false, 46), (1, false, 51), (7, false, 64), (1, false, 66), (3, false, 74), (4, false, 75), (3, false,
   85), (1, false, 87)],
  [(1, false, 114), (1, false, 128), (3, true, 3), (3, true, 4), (4, false, 18), (1, true, 19), (1, true, 22),
   (2, true, 24), (4, false, 31), (1, true, 32), (1, false, 35), (3, true, 49), (3, false, 52), (1, false, 54),
   (3, true, 55)],
  [(2, false, 79), (1, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_471 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 1), (16, false, 5), (8, false, 6), (2, false, 26), (4, false, 27), (2, false, 29), (4, false, 41),
   (4, false, 51), (16, false, 64), (8, false, 66), (1, false, 68), (8, false, 74), (8, false, 75), (6, false,
   85), (2, false, 87)],
  [(8, false, 92), (2, false, 119), (2, false, 128), (8, true, 3), (8, true, 4), (8, false, 18), (4, true, 19),
   (2, true, 22), (4, true, 24), (8, false, 31), (4, true, 32), (4, false, 35), (4, false, 44), (8, false, 52),
   (6, true, 53)],
  [(2, true, 54), (8, true, 55), (12, false, 79), (6, false, 96), (4, false, 97), (4, false, 98), (4, false,
   101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_472 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 1), (2, false, 5), (8, false, 6), (1, false, 14), (2, false, 26), (2, false, 27), (2, false, 30),
   (10, false, 41), (2, false, 42), (2, false, 43), (8, false, 46), (2, false, 51), (8, false, 64), (1, false,
   68), (2, false, 86)],
  [(2, false, 107), (2, false, 109), (6, false, 112), (6, false, 118), (4, false, 119), (2, false, 122), (2,
   false, 123), (2, false, 124), (2, false, 132), (2, false, 133), (2, true, 3), (8, true, 4), (8, false, 18),
   (2, false, 19), (2, true, 22)],
  [(4, true, 24), (8, false, 31), (2, false, 32), (2, false, 35), (8, true, 47), (10, false, 52), (2, false, 54),
   (8, true, 55), (2, false, 79), (2, true, 89), (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_473 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (2, false, 5), (8, false, 6), (1, false, 14), (2, false, 26), (2, false, 27), (4, false, 41),
   (2, false, 42), (6, false, 46), (2, false, 51), (4, false, 64), (1, false, 66), (2, false, 86), (2, false,
   109), (2, false, 114)],
  [(2, false, 122), (2, false, 123), (4, false, 124), (2, false, 127), (2, false, 128), (2, false, 132), (2,
   false, 133), (2, false, 135), (4, true, 4), (6, false, 18), (2, true, 22), (4, true, 24), (6, false, 31), (2,
   false, 35), (4, true, 49)],
  [(6, false, 52), (2, false, 54), (4, true, 55), (4, false, 79), (2, true, 89), (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_474 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 1), (12, false, 5), (6, false, 6), (2, false, 26), (2, false, 27), (6, false, 30), (6, false, 41),
   (6, false, 43), (6, false, 46), (18, false, 64), (3, false, 66), (3, false, 68), (6, false, 74), (6, false,
   75), (6, false, 77)],
  [(12, false, 78), (6, false, 85), (12, true, 3), (12, true, 4), (6, false, 18), (6, true, 19), (2, true, 22),
   (6, true, 24), (6, false, 31), (6, true, 32), (12, true, 47), (12, false, 52), (12, true, 53), (12, true, 54),
   (12, true, 55)],
  [(2, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_475 : List (List (Nat × Bool × Nat)) := [
  [(7, false, 1), (7, false, 5), (4, false, 6), (1, false, 26), (1, false, 27), (2, false, 41), (1, false, 42),
   (8, false, 46), (1, false, 51), (13, false, 64), (3, false, 66), (1, false, 68), (6, false, 74), (6, false,
   75), (6, false, 78)],
  [(5, false, 85), (1, false, 87), (1, false, 114), (1, false, 126), (1, false, 127), (1, false, 128), (7, true,
   3), (7, true, 4), (6, false, 18), (5, true, 19), (1, true, 22), (2, true, 24), (6, false, 31), (5, true, 32),
   (1, false, 35)],
  [(7, true, 49), (7, false, 52), (6, true, 53), (5, true, 54), (7, true, 55), (1, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_476 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 1), (2, false, 5), (4, false, 64), (1, false, 66), (2, false, 74), (2, false, 75), (2, false, 78),
   (2, false, 85), (2, true, 3), (2, true, 4), (2, false, 18), (2, true, 19), (2, false, 31), (2, true, 32), (2,
   false, 52)],
  [(2, true, 53), (2, true, 54), (2, true, 55)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_477 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (6, false, 5), (6, false, 6), (2, false, 26), (4, false, 30), (6, false, 41), (6, false, 46),
   (6, false, 61), (10, false, 64), (3, false, 68), (6, false, 77), (6, false, 78), (4, false, 109), (4, false,
   122), (4, false, 123)],
  [(8, false, 124), (2, false, 131), (6, false, 132), (2, false, 135), (2, false, 143), (2, false, 144), (6,
   true, 3), (6, true, 4), (4, false, 18), (2, true, 22), (6, true, 24), (4, false, 31), (6, true, 47), (12,
   false, 52), (6, true, 53)],
  [(4, true, 54), (6, true, 55), (2, true, 88), (6, true, 89), (2, true, 90), (2, true, 100), (2, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_478 : List (List (Nat × Bool × Nat)) := [
  [(7, false, 1), (7, false, 5), (4, false, 6), (1, false, 26), (1, false, 27), (2, false, 41), (1, false, 42),
   (8, false, 46), (1, false, 51), (7, false, 61), (14, false, 64), (3, false, 66), (1, false, 68), (6, false,
   78), (1, false, 86)],
  [(7, false, 109), (1, false, 114), (7, false, 122), (7, false, 123), (14, false, 124), (1, false, 126), (1,
   false, 127), (7, false, 132), (6, false, 135), (1, true, 3), (7, true, 4), (13, false, 18), (5, true, 19), (1,
   true, 22), (2, true, 24)],
  [(13, false, 31), (5, true, 32), (1, false, 35), (7, true, 49), (14, false, 52), (6, true, 53), (5, true, 54),
   (7, true, 55), (7, true, 89), (1, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_479 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (4, false, 5), (6, false, 6), (2, false, 26), (2, false, 28), (2, false, 41), (2, false, 42),
   (2, false, 43), (2, false, 56), (1, false, 66), (1, false, 68), (2, false, 109), (2, false, 110), (2, false,
   114), (2, false, 126)],
  [(2, false, 132), (2, false, 134), (2, false, 142), (2, true, 3), (2, true, 4), (2, true, 18), (2, true, 22),
   (2, true, 24), (2, true, 33), (2, true, 47), (2, true, 52), (2, true, 54), (2, true, 76), (2, false, 79), (2,
   false, 101)],
  [(2, false, 102), (2, false, 117), (2, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_480 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (4, false, 5), (6, false, 6), (2, false, 26), (2, false, 28), (2, false, 41), (2, false, 42),
   (2, false, 46), (2, false, 56), (2, false, 61), (1, false, 66), (1, false, 68), (2, false, 109), (2, false,
   110), (2, false, 114)],
  [(2, false, 130), (2, false, 132), (2, false, 134), (2, true, 3), (2, true, 4), (2, true, 18), (2, true, 22),
   (2, true, 24), (2, true, 33), (2, true, 49), (2, true, 54), (2, true, 76), (2, false, 101), (2, false, 102),
   (2, false, 117)],
  [(2, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_481 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (18, false, 5), (12, false, 6), (4, false, 26), (3, false, 27), (4, false, 38), (5, false, 41),
   (1, false, 42), (4, false, 51), (1, false, 56), (1, false, 61), (6, false, 66), (3, false, 68), (6, false,
   92), (1, false, 109)],
  [(2, false, 110), (1, false, 132), (1, false, 134), (6, true, 3), (6, true, 4), (6, true, 18), (1, true, 19),
   (4, true, 22), (5, true, 24), (6, true, 33), (1, true, 34), (4, false, 44), (6, true, 53), (2, true, 54), (10,
   false, 79)],
  [(6, false, 96), (4, false, 97), (6, false, 101), (2, false, 102), (1, false, 117), (6, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_482 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (6, false, 5), (4, false, 6), (1, false, 9), (2, false, 26), (2, false, 27), (2, false, 41),
   (2, false, 42), (2, false, 43), (2, false, 64), (2, false, 66), (2, false, 108), (4, false, 109), (2, false,
   141), (2, true, 3)],
  [(2, true, 4), (2, false, 18), (2, true, 19), (2, true, 22), (2, true, 24), (2, false, 33), (2, true, 34), (2,
   true, 47), (2, true, 52), (2, true, 76), (4, false, 79), (4, false, 88), (4, false, 100), (4, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_483 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 1), (26, false, 5), (20, false, 6), (1, false, 7), (6, false, 26), (6, false, 27), (6, false, 28),
   (6, false, 30), (6, false, 41), (14, false, 42), (8, false, 43), (6, false, 56), (4, false, 64), (8, false,
   66), (6, false, 68)],
  [(4, false, 86), (12, false, 109), (8, true, 3), (8, true, 4), (4, true, 18), (2, true, 19), (6, true, 22), (6,
   true, 24), (4, true, 33), (2, true, 34), (8, true, 49), (8, true, 52), (6, true, 54), (8, true, 76), (14,
   false, 79)],
  [(12, false, 88), (12, false, 100), (12, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_484 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 1), (42, false, 5), (24, false, 6), (3, false, 7), (1, false, 9), (10, false, 26), (10, false,
   27), (8, false, 38), (10, false, 41), (2, false, 42), (8, false, 51), (12, false, 66), (5, false, 68), (12,
   false, 92), (8, false, 109)],
  [(4, false, 110), (6, false, 128), (12, true, 3), (12, true, 4), (10, true, 18), (2, true, 19), (10, true, 22),
   (10, true, 24), (10, true, 33), (2, true, 34), (8, false, 44), (8, true, 52), (12, true, 53), (12, true, 54),
   (28, false, 79)],
  [(8, false, 88), (12, false, 96), (8, false, 97), (8, false, 100), (12, false, 101), (4, false, 102), (8,
   false, 117), (12, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_485 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (3, false, 5), (2, false, 6), (1, false, 26), (3, false, 41), (1, false, 42), (2, false, 46),
   (1, false, 56), (2, false, 61), (1, false, 68), (2, false, 109), (2, false, 112), (1, false, 113), (2, false,
   118), (2, false, 119)],
  [(1, false, 121), (3, false, 122), (2, false, 124), (3, false, 130), (1, false, 132), (1, false, 133), (2,
   false, 134), (1, false, 143), (2, true, 3), (2, true, 4), (2, true, 18), (1, false, 19), (1, true, 22), (1,
   true, 24), (2, true, 33)],
  [(1, false, 34), (2, true, 47), (1, false, 54), (2, true, 76), (1, false, 79), (1, false, 100), (1, true, 102),
   (3, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_486 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (6, false, 5), (4, false, 6), (2, false, 26), (2, false, 41), (2, false, 42), (2, false, 46),
   (2, false, 56), (1, false, 66), (1, false, 68), (4, false, 109), (2, false, 113), (4, false, 124), (4, false,
   130), (2, false, 132)],
  [(2, false, 133), (4, false, 134), (2, false, 143), (2, true, 3), (2, true, 4), (2, true, 18), (2, true, 22),
   (2, true, 24), (2, true, 33), (2, true, 49), (2, true, 52), (2, false, 54), (2, true, 76), (2, false, 79), (2,
   false, 100)],
  [(2, true, 102), (4, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_487 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (18, false, 5), (12, false, 6), (4, false, 26), (6, false, 38), (6, false, 41), (4, false, 42),
   (2, false, 51), (4, false, 56), (6, false, 61), (6, false, 66), (3, false, 68), (6, false, 92), (2, false,
   99), (4, false, 109)],
  [(2, false, 121), (4, false, 124), (6, false, 130), (4, false, 132), (4, false, 133), (4, false, 134), (6,
   true, 3), (6, true, 4), (6, true, 18), (4, true, 22), (6, true, 24), (6, true, 33), (2, false, 44), (2, true,
   53), (6, true, 76)],
  [(12, false, 79), (2, false, 96), (2, false, 97), (2, false, 101), (2, true, 102), (6, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_488 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (10, false, 5), (4, false, 6), (1, false, 9), (2, false, 26), (2, false, 27), (2, false, 28),
   (2, false, 41), (2, false, 42), (4, false, 43), (2, false, 56), (4, false, 64), (3, false, 66), (1, false,
   68), (8, false, 109)],
  [(4, false, 118), (4, false, 119), (2, false, 127), (6, false, 128), (4, false, 140), (4, false, 141), (4,
   false, 142), (2, false, 143), (4, true, 3), (4, true, 4), (2, false, 18), (4, true, 19), (2, true, 22), (2,
   true, 24), (2, false, 33)],
  [(4, true, 34), (4, true, 47), (4, true, 52), (2, true, 54), (4, true, 76), (8, false, 79), (8, false, 88), (8,
   false, 100), (4, true, 101), (4, true, 102), (8, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_489 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (18, false, 5), (6, false, 6), (2, false, 25), (4, false, 26), (2, false, 27), (2, false, 28),
   (6, false, 42), (6, false, 43), (6, false, 56), (6, false, 64), (6, false, 66), (3, false, 68), (12, false,
   109), (6, false, 118)],
  [(6, false, 119), (12, false, 122), (12, false, 124), (6, false, 128), (6, false, 140), (6, false, 141), (6,
   false, 142), (6, false, 143), (6, true, 3), (6, true, 4), (6, true, 19), (2, true, 22), (6, true, 34), (6,
   true, 49), (6, true, 52)],
  [(2, true, 54), (6, true, 76), (12, false, 79), (12, false, 88), (12, false, 100), (6, true, 101), (6, true,
   102), (12, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_490 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (18, false, 5), (6, false, 6), (1, false, 9), (2, false, 26), (2, false, 38), (4, false, 41),
   (2, false, 42), (2, false, 51), (6, false, 56), (2, false, 64), (6, false, 66), (2, false, 68), (6, false,
   92), (10, false, 109)],
  [(6, false, 118), (6, false, 119), (6, false, 128), (2, false, 130), (6, false, 140), (8, false, 141), (6,
   false, 143), (6, true, 3), (6, true, 4), (2, true, 18), (4, true, 19), (2, true, 22), (2, true, 24), (2, true,
   33), (4, true, 34)],
  [(2, false, 44), (6, true, 52), (2, false, 54), (6, true, 76), (14, false, 79), (8, false, 88), (2, true, 89),
   (6, true, 97), (8, false, 100), (6, true, 101), (6, true, 102), (10, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_491 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 1), (2, false, 5), (8, false, 6), (2, false, 26), (2, false, 28), (4, false, 30), (6, false, 41),
   (2, false, 42), (4, false, 43), (4, false, 46), (4, false, 56), (1, false, 61), (2, false, 66), (2, false,
   87), (2, false, 109)],
  [(2, false, 116), (4, false, 124), (2, false, 130), (4, false, 132), (3, false, 133), (4, false, 134), (2,
   false, 135), (8, true, 4), (2, true, 19), (2, true, 22), (6, true, 24), (2, true, 34), (8, true, 47), (2,
   true, 54), (1, true, 76)],
  [(2, true, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_492 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (1, false, 5), (4, false, 6), (1, false, 26), (3, false, 38), (2, false, 41), (1, false, 42),
   (5, false, 46), (1, false, 51), (2, false, 56), (1, false, 61), (1, false, 66), (1, false, 87), (1, false,
   109), (1, false, 114)],
  [(1, false, 116), (2, false, 124), (1, false, 130), (2, false, 132), (1, false, 133), (2, false, 134), (1,
   false, 135), (3, true, 4), (1, true, 19), (1, true, 22), (2, true, 24), (1, true, 34), (4, true, 49), (3,
   false, 79), (1, true, 100)],
  [(1, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_493 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (18, false, 5), (12, false, 6), (4, false, 26), (4, false, 27), (4, false, 38), (4, false, 41),
   (4, false, 51), (2, false, 65), (6, false, 66), (3, false, 68), (6, false, 92), (4, false, 110), (2, false,
   128), (6, true, 3)],
  [(6, true, 4), (6, true, 18), (4, true, 22), (4, true, 24), (6, true, 33), (4, false, 44), (6, true, 53), (6,
   true, 54), (10, false, 79), (8, false, 96), (4, false, 97), (8, false, 101), (4, false, 102), (8, false,
   120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_494 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (1, false, 5), (4, false, 6), (1, false, 26), (1, false, 27), (1, false, 38), (3, false, 41),
   (1, false, 42), (1, false, 43), (2, false, 46), (1, false, 51), (1, false, 68), (1, false, 86), (1, false,
   107), (1, false, 112)],
  [(1, false, 127), (1, false, 128), (1, true, 3), (2, true, 4), (1, true, 18), (1, false, 19), (1, true, 22),
   (2, true, 24), (1, true, 33), (1, false, 34), (2, true, 47), (2, false, 79), (1, false, 101), (1, true, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_495 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (2, false, 5), (8, false, 6), (2, false, 26), (2, false, 28), (2, false, 41), (2, false, 42),
   (2, false, 46), (2, false, 61), (1, false, 66), (1, false, 68), (2, false, 86), (4, false, 110), (4, false,
   114), (4, false, 125)],
  [(8, false, 126), (2, false, 130), (2, false, 132), (8, false, 138), (4, false, 139), (4, false, 142), (2,
   true, 4), (2, true, 22), (2, true, 24), (2, true, 49), (2, false, 52), (2, true, 54), (2, true, 79), (2, true,
   88), (2, true, 89)],
  [(2, true, 100), (4, false, 101), (4, false, 102), (8, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_496 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (18, false, 5), (16, false, 6), (4, false, 26), (2, false, 28), (2, false, 38), (6, false, 41),
   (4, false, 42), (2, false, 51), (4, false, 61), (6, false, 66), (5, false, 68), (4, false, 86), (6, false,
   92), (4, false, 110)],
  [(4, false, 128), (4, false, 132), (6, true, 3), (6, true, 4), (6, true, 18), (4, true, 22), (6, true, 24), (6,
   true, 33), (2, false, 44), (4, false, 52), (6, true, 53), (6, true, 54), (4, false, 76), (12, false, 79), (4,
   true, 88)],
  [(4, true, 89), (6, false, 96), (2, false, 97), (4, true, 100), (6, false, 101), (4, false, 102), (6, false,
   120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_497 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (1, false, 5), (4, false, 6), (1, false, 26), (1, false, 38), (5, false, 41), (1, false, 42),
   (1, false, 43), (4, false, 46), (1, false, 51), (2, false, 56), (1, false, 61), (1, false, 68), (1, false,
   87), (1, false, 107)],
  [(1, false, 109), (3, false, 112), (1, false, 116), (3, false, 118), (2, false, 119), (2, false, 124), (1,
   false, 130), (2, false, 132), (1, false, 133), (2, false, 134), (1, false, 135), (2, true, 3), (4, true, 4),
   (2, true, 18), (1, false, 19)],
  [(1, true, 22), (2, true, 24), (2, true, 33), (1, false, 34), (4, true, 47), (1, false, 79), (1, true, 100),
   (1, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_498 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (1, false, 5), (4, false, 6), (1, false, 26), (1, false, 38), (2, false, 41), (1, false, 42),
   (5, false, 46), (1, false, 51), (2, false, 56), (1, false, 66), (1, false, 87), (1, false, 109), (1, false,
   114), (1, false, 116)],
  [(2, false, 124), (2, false, 132), (2, false, 133), (2, false, 134), (1, false, 135), (3, true, 4), (1, true,
   19), (1, true, 22), (2, true, 24), (1, true, 34), (4, true, 49), (1, false, 79), (1, true, 100), (1, false,
   101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_499 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (5, false, 5), (4, false, 6), (1, false, 26), (1, false, 38), (2, false, 41), (1, false, 42),
   (1, false, 51), (2, false, 56), (2, false, 61), (2, false, 66), (1, false, 68), (1, false, 87), (2, false,
   92), (1, false, 99)],
  [(1, false, 109), (1, false, 116), (2, false, 132), (2, false, 134), (1, false, 135), (2, true, 3), (2, true,
   4), (2, true, 18), (1, true, 22), (2, true, 24), (2, true, 33), (1, false, 44), (1, true, 53), (1, true, 54),
   (4, false, 79)],
  [(1, false, 96), (1, false, 97), (1, true, 100), (1, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_500 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (1, false, 5), (4, false, 6), (1, false, 26), (5, false, 41), (1, false, 42), (4, false, 46),
   (1, false, 61), (1, false, 68), (1, false, 86), (1, false, 107), (1, false, 108), (2, false, 112), (3, false,
   118), (2, false, 119)],
  [(1, false, 127), (1, false, 128), (1, false, 132), (1, false, 141), (1, true, 3), (4, true, 4), (1, true, 18),
   (1, false, 19), (1, true, 22), (3, true, 24), (1, true, 33), (1, false, 34), (4, true, 47), (1, false, 52),
   (1, false, 76)],
  [(1, false, 79), (1, true, 88), (1, true, 89), (1, true, 100), (1, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_501 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (2, false, 5), (8, false, 6), (2, false, 26), (2, false, 27), (4, false, 38), (4, false, 41),
   (2, false, 42), (6, false, 46), (2, false, 51), (1, false, 66), (1, false, 68), (2, false, 86), (2, false,
   114), (2, false, 128)],
  [(4, true, 4), (2, true, 22), (4, true, 24), (4, true, 49), (6, false, 79), (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_502 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (12, false, 5), (8, false, 6), (2, false, 26), (2, false, 27), (2, false, 36), (4, false, 41),
   (2, false, 42), (2, false, 51), (4, false, 66), (3, false, 68), (2, false, 86), (4, false, 92), (2, false,
   99), (2, false, 119)],
  [(2, false, 128), (4, true, 3), (4, true, 4), (4, true, 18), (2, true, 22), (4, true, 24), (4, true, 33), (2,
   false, 44), (4, true, 53), (4, true, 54), (8, false, 79), (4, false, 96), (2, false, 97), (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_503 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (10, false, 5), (6, false, 6), (1, false, 9), (2, false, 26), (4, false, 41), (2, false, 42),
   (4, false, 43), (2, false, 46), (2, false, 66), (2, false, 68), (2, false, 77), (6, false, 78), (2, false,
   109), (2, false, 126)],
  [(2, false, 127), (2, false, 128), (2, false, 132), (2, false, 133), (2, false, 134), (6, true, 3), (6, true,
   4), (4, true, 18), (2, true, 19), (2, true, 22), (4, true, 24), (4, true, 33), (2, true, 34), (6, true, 47),
   (6, true, 53)],
  [(6, true, 54), (2, true, 102), (2, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_504 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (6, false, 5), (4, false, 6), (1, false, 9), (2, false, 26), (2, false, 41), (2, false, 42),
   (8, false, 46), (1, false, 68), (4, false, 77), (4, false, 78), (4, false, 109), (2, false, 113), (2, false,
   132), (4, false, 134)],
  [(2, false, 143), (4, true, 3), (4, true, 4), (2, true, 18), (2, true, 19), (2, true, 22), (2, true, 24), (2,
   true, 33), (2, true, 34), (4, true, 49), (4, true, 53), (4, true, 54), (2, false, 100), (2, true, 102), (4,
   false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_505 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (10, false, 5), (4, false, 6), (1, false, 9), (2, false, 26), (2, false, 41), (2, false, 42),
   (2, false, 66), (1, false, 68), (4, false, 78), (4, false, 109), (2, false, 113), (2, false, 132), (4, false,
   134), (2, false, 144)],
  [(4, true, 3), (4, true, 4), (2, true, 18), (2, true, 19), (2, true, 22), (2, true, 24), (2, true, 33), (2,
   true, 34), (4, true, 53), (2, true, 54), (2, false, 100), (2, true, 102), (4, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_506 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (6, false, 5), (6, false, 6), (1, false, 9), (1, false, 14), (2, false, 26), (10, false, 41),
   (4, false, 42), (6, false, 46), (1, false, 68), (6, false, 77), (6, false, 78), (4, false, 109), (2, false,
   130), (2, false, 132)],
  [(2, false, 143), (6, true, 3), (6, true, 4), (2, true, 18), (4, true, 19), (2, true, 22), (2, true, 24), (2,
   true, 33), (4, true, 34), (6, true, 47), (6, true, 53), (6, true, 54), (2, false, 88), (2, true, 89), (2,
   false, 100)],
  [(2, true, 102), (4, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_507 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (12, false, 5), (6, false, 6), (1, false, 9), (1, false, 14), (2, false, 26), (4, false, 41),
   (4, false, 42), (6, false, 46), (3, false, 66), (1, false, 68), (6, false, 78), (4, false, 109), (2, false,
   143), (6, true, 3)],
  [(6, true, 4), (2, true, 18), (4, true, 19), (2, true, 22), (2, true, 24), (2, true, 33), (4, true, 34), (6,
   true, 49), (6, true, 53), (6, true, 54), (2, false, 88), (2, true, 89), (2, false, 100), (2, true, 102), (4,
   false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_508 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (12, false, 5), (6, false, 6), (2, false, 14), (2, false, 26), (2, false, 27), (2, false, 30),
   (4, false, 41), (4, false, 42), (3, false, 66), (1, false, 68), (6, false, 78), (4, false, 109), (2, false,
   143), (6, true, 3)],
  [(6, true, 4), (2, true, 18), (4, true, 19), (2, true, 22), (2, true, 24), (2, true, 33), (4, true, 34), (6,
   true, 53), (6, true, 54), (4, false, 88), (4, false, 100), (2, true, 102), (4, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_509 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (6, false, 5), (6, false, 6), (2, false, 26), (2, false, 28), (4, false, 30), (6, false, 41),
   (6, false, 46), (3, false, 68), (6, false, 77), (6, false, 78), (2, false, 129), (2, false, 132), (2, false,
   133), (2, false, 134)],
  [(6, true, 3), (6, true, 4), (6, true, 18), (2, true, 22), (6, true, 24), (6, true, 33), (6, true, 47), (2,
   false, 52), (6, true, 53), (6, true, 54), (2, false, 76), (2, true, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_510 : List (List (Nat × Bool × Nat)) := [
  [(7, false, 1), (7, false, 5), (4, false, 6), (1, false, 26), (1, false, 36), (2, false, 41), (1, false, 42),
   (8, false, 46), (1, false, 51), (2, false, 56), (2, false, 61), (3, false, 66), (1, false, 68), (6, false,
   78), (1, false, 87)],
  [(1, false, 109), (1, false, 114), (1, false, 116), (1, false, 130), (2, false, 132), (2, false, 134), (1,
   false, 135), (2, true, 3), (7, true, 4), (2, true, 18), (5, true, 19), (1, true, 22), (2, true, 24), (2, true,
   33), (5, true, 34)],
  [(7, true, 49), (6, true, 53), (6, true, 54), (1, true, 76), (1, true, 100), (1, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_511 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 1), (2, false, 5), (1, false, 66), (2, false, 78), (2, true, 4), (2, true, 19), (2, true, 34), (2,
   true, 53), (2, true, 54)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_512 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (6, false, 5), (6, false, 6), (2, false, 26), (4, false, 30), (6, false, 41), (6, false, 46),
   (2, false, 61), (3, false, 68), (6, false, 77), (6, false, 78), (2, false, 130), (2, false, 132), (2, false,
   135), (6, true, 3)],
  [(6, true, 4), (6, true, 18), (2, true, 22), (6, true, 24), (6, true, 33), (6, true, 47), (2, false, 52), (6,
   true, 53), (6, true, 54), (2, true, 88), (2, true, 89), (2, true, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_513 : List (List (Nat × Bool × Nat)) := [
  [(7, false, 1), (7, false, 5), (4, false, 6), (1, false, 26), (1, false, 36), (2, false, 41), (1, false, 42),
   (8, false, 46), (1, false, 51), (3, false, 66), (1, false, 68), (6, false, 78), (1, false, 86), (1, false,
   114), (1, false, 132)],
  [(1, false, 133), (1, true, 3), (7, true, 4), (1, true, 18), (5, true, 19), (1, true, 22), (2, true, 24), (1,
   true, 33), (5, true, 34), (7, true, 49), (1, false, 52), (6, true, 53), (5, true, 54), (1, false, 76), (1,
   true, 88)],
  [(1, true, 89), (1, true, 100), (1, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_514 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (2, false, 5), (8, false, 6), (2, false, 26), (2, false, 27), (6, false, 30), (6, false, 41),
   (2, false, 42), (2, false, 43), (4, false, 46), (6, false, 56), (1, false, 66), (1, false, 68), (6, false,
   74), (6, false, 75)],
  [(4, false, 85), (2, false, 87), (6, true, 3), (6, true, 4), (6, true, 18), (2, true, 22), (6, true, 24), (6,
   true, 33), (6, true, 47), (6, true, 52), (2, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_515 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 1), (2, false, 5), (8, false, 6), (2, false, 26), (2, false, 27), (2, false, 28), (2, false, 30),
   (2, false, 41), (2, false, 42), (2, false, 46), (2, false, 56), (1, false, 66), (1, false, 68), (2, false,
   74), (2, false, 75)],
  [(2, false, 87), (4, false, 110), (4, false, 114), (4, false, 126), (4, false, 128), (4, false, 142), (2, true,
   3), (2, true, 4), (2, true, 18), (2, true, 22), (2, true, 24), (2, true, 33), (2, true, 49), (2, true, 52),
   (2, true, 54)],
  [(2, false, 79), (4, false, 101), (4, false, 102), (4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_516 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (10, false, 5), (6, false, 6), (2, false, 26), (2, false, 27), (2, false, 38), (2, false, 41),
   (2, false, 51), (2, false, 56), (4, false, 66), (1, false, 68), (4, false, 74), (2, false, 75), (2, false,
   85), (4, false, 92)],
  [(2, false, 110), (10, false, 125), (12, false, 126), (2, false, 128), (10, false, 139), (2, false, 144), (4,
   true, 3), (4, true, 4), (4, true, 18), (2, true, 19), (2, true, 22), (2, true, 24), (4, true, 33), (2, true,
   34), (2, false, 44)],
  [(4, true, 52), (4, true, 53), (2, true, 54), (4, true, 79), (4, false, 96), (2, false, 97), (4, false, 101),
   (2, false, 102), (12, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_517 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 1), (1, false, 5), (4, false, 6), (1, false, 26), (1, false, 28), (1, false, 30), (1, false, 38),
   (2, false, 41), (1, false, 42), (1, false, 46), (1, false, 61), (1, false, 68), (1, false, 86), (2, false,
   110), (1, false, 112)],
  [(1, false, 114), (1, false, 128), (1, false, 130), (1, false, 131), (1, false, 132), (1, true, 3), (1, true,
   4), (1, true, 18), (1, false, 19), (1, true, 22), (1, true, 24), (1, true, 33), (1, false, 34), (1, true, 47),
   (1, false, 52)],
  [(1, true, 54), (1, false, 79), (1, true, 88), (1, true, 89), (1, true, 100), (2, false, 101), (2, false, 102),
   (1, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_518 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 1), (1, false, 5), (4, false, 6), (1, false, 26), (1, false, 27), (1, false, 30), (1, false, 38),
   (2, false, 41), (1, false, 42), (2, false, 46), (1, false, 51), (1, false, 68), (1, false, 86), (1, false,
   110), (1, false, 112)],
  [(1, false, 114), (1, true, 3), (1, true, 4), (1, true, 18), (1, false, 19), (1, true, 22), (1, true, 24), (1,
   true, 33), (1, false, 34), (1, true, 49), (1, false, 54), (1, false, 79), (2, false, 101), (1, false, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_519 : List (List (Nat × Bool × Nat)) := [
  [(3, false, 1), (9, false, 5), (7, false, 6), (2, false, 26), (1, false, 27), (2, false, 38), (3, false, 41),
   (1, false, 42), (2, false, 51), (1, false, 61), (3, false, 66), (2, false, 68), (1, false, 86), (3, false,
   92), (1, false, 110)],
  [(1, false, 128), (1, false, 130), (1, false, 131), (1, false, 132), (3, true, 3), (3, true, 4), (3, true, 18),
   (2, true, 22), (3, true, 24), (3, true, 33), (2, false, 44), (1, false, 52), (3, true, 53), (3, true, 54), (6,
   false, 79)],
  [(1, true, 88), (1, true, 89), (3, false, 96), (2, false, 97), (1, true, 100), (3, false, 101), (1, false,
   102), (3, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_520 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 1), (2, false, 5), (8, false, 6), (2, false, 26), (2, false, 27), (2, false, 38), (8, false, 41),
   (2, false, 42), (4, false, 43), (6, false, 46), (2, false, 51), (8, false, 56), (1, false, 66), (1, false,
   68), (8, false, 74)],
  [(8, false, 75), (6, false, 85), (2, false, 87), (2, false, 107), (4, false, 112), (4, false, 118), (2, false,
   119), (2, false, 127), (8, true, 3), (8, true, 4), (8, true, 18), (2, true, 22), (4, true, 24), (8, true, 33),
   (8, true, 47)],
  [(8, true, 52), (2, false, 54), (4, false, 79), (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_521 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (2, false, 5), (8, false, 6), (2, false, 26), (2, false, 27), (2, false, 38), (4, false, 41),
   (2, false, 42), (6, false, 46), (2, false, 51), (4, false, 56), (1, false, 66), (1, false, 68), (4, false,
   74), (4, false, 75)],
  [(2, false, 85), (2, false, 87), (2, false, 114), (4, true, 3), (4, true, 4), (4, true, 18), (2, true, 22), (4,
   true, 24), (4, true, 33), (4, true, 49), (4, true, 52), (2, false, 54), (4, false, 79), (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_522 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (12, false, 5), (8, false, 6), (2, false, 26), (2, false, 27), (4, false, 38), (4, false, 41),
   (2, false, 42), (2, false, 51), (6, false, 56), (6, false, 66), (1, false, 68), (6, false, 74), (6, false,
   75), (4, false, 85)],
  [(2, false, 87), (6, false, 92), (2, false, 107), (2, false, 128), (6, true, 3), (6, true, 4), (6, true, 18),
   (2, true, 19), (2, true, 22), (4, true, 24), (6, true, 33), (2, true, 34), (2, false, 44), (6, true, 52), (2,
   true, 53)],
  [(2, true, 54), (14, false, 79), (2, false, 96), (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_523 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (1, false, 5), (4, false, 6), (1, false, 26), (5, false, 41), (1, false, 42), (4, false, 46),
   (1, false, 61), (1, false, 68), (1, false, 86), (1, false, 107), (1, false, 108), (2, false, 112), (3, false,
   118), (2, false, 119)],
  [(1, false, 127), (1, false, 128), (1, false, 130), (1, false, 131), (1, false, 132), (1, false, 141), (1,
   false, 142), (1, true, 3), (4, true, 4), (1, true, 18), (1, false, 19), (1, true, 22), (3, true, 24), (1,
   true, 33), (1, false, 34)],
  [(4, true, 47), (1, false, 52), (1, false, 79), (1, true, 88), (1, true, 89), (1, true, 100), (1, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_524 : List (List (Nat × Bool × Nat)) := [
  [(3, false, 1), (1, false, 5), (4, false, 6), (1, false, 26), (1, false, 27), (3, false, 38), (2, false, 41),
   (1, false, 42), (4, false, 46), (1, false, 51), (1, false, 66), (1, false, 86), (1, false, 114), (1, false,
   128), (1, false, 3)],
  [(3, true, 4), (1, false, 18), (1, true, 19), (1, true, 22), (2, true, 24), (1, false, 33), (1, true, 34), (3,
   true, 49), (4, false, 79), (1, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_525 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 1), (12, false, 5), (8, false, 6), (2, false, 26), (2, false, 27), (2, false, 36), (4, false, 41),
   (2, false, 42), (2, false, 51), (4, false, 66), (3, false, 68), (2, false, 86), (4, false, 92), (2, false,
   99), (2, false, 119)],
  [(2, false, 128), (4, true, 3), (4, true, 4), (4, true, 18), (2, true, 22), (4, true, 24), (4, true, 33), (2,
   false, 44), (4, true, 53), (2, true, 54), (8, false, 79), (4, false, 96), (2, false, 97), (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_526 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 1), (12, false, 5), (6, false, 6), (1, false, 9), (2, false, 26), (2, false, 27), (2, false, 28),
   (4, false, 30), (6, false, 41), (6, false, 43), (6, false, 46), (4, false, 56), (3, false, 66), (2, false,
   68), (6, false, 74)],
  [(6, false, 75), (6, false, 77), (12, false, 78), (6, false, 85), (2, false, 126), (2, false, 127), (12, true,
   3), (12, true, 4), (10, true, 18), (6, true, 19), (2, true, 22), (6, true, 24), (10, true, 33), (6, true, 34),
   (12, true, 47)],
  [(6, true, 52), (12, true, 53), (12, true, 54)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_527 : List (List (Nat × Bool × Nat)) := [
  [(7, false, 1), (7, false, 5), (4, false, 6), (1, false, 26), (1, false, 27), (1, false, 36), (2, false, 41),
   (1, false, 42), (8, false, 46), (1, false, 51), (6, false, 56), (3, false, 66), (1, false, 68), (6, false,
   74), (6, false, 75)],
  [(6, false, 78), (5, false, 85), (1, false, 87), (1, false, 114), (1, false, 126), (1, false, 127), (7, true,
   3), (7, true, 4), (7, true, 18), (5, true, 19), (1, true, 22), (2, true, 24), (7, true, 33), (5, true, 34),
   (7, true, 49)],
  [(6, true, 52), (6, true, 53), (5, true, 54), (1, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_528 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 1), (2, false, 5), (2, false, 56), (1, false, 66), (2, false, 74), (2, false, 75), (2, false, 78),
   (2, false, 85), (2, true, 3), (2, true, 4), (2, true, 18), (2, true, 19), (2, true, 33), (2, true, 34), (2,
   true, 52)],
  [(2, true, 53), (2, true, 54)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_529 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 1), (6, false, 5), (6, false, 6), (2, false, 26), (2, false, 27), (6, false, 30), (6, false, 41),
   (6, false, 46), (3, false, 68), (6, false, 77), (6, false, 78), (6, true, 3), (6, true, 4), (6, true, 18), (2,
   true, 22)],
  [(6, true, 24), (6, true, 33), (6, true, 47), (6, true, 53), (6, true, 54), (2, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_530 : List (List (Nat × Bool × Nat)) := [
  [(7, false, 1), (7, false, 5), (4, false, 6), (1, false, 26), (1, false, 27), (1, false, 30), (1, false, 36),
   (2, false, 41), (1, false, 42), (8, false, 46), (1, false, 51), (3, false, 66), (1, false, 68), (6, false,
   78), (1, false, 86)],
  [(1, false, 114), (1, true, 3), (7, true, 4), (1, true, 18), (5, true, 19), (1, true, 22), (2, true, 24), (1,
   true, 33), (5, true, 34), (7, true, 49), (6, true, 53), (5, true, 54), (1, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_531 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (6, false, 5), (4, false, 6), (2, false, 11), (2, false, 26), (2, false, 41), (2, false, 42),
   (2, false, 43), (4, false, 64), (1, false, 67), (4, false, 109), (2, false, 113), (4, false, 124), (2, false,
   131), (2, false, 132)],
  [(2, false, 133), (4, false, 134), (2, false, 143), (2, true, 3), (2, true, 4), (4, false, 18), (2, true, 22),
   (2, true, 24), (4, false, 31), (2, true, 47), (4, false, 52), (2, false, 54), (2, true, 55), (2, false, 79),
   (2, false, 100)],
  [(2, true, 102), (4, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_532 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (4, false, 5), (6, false, 6), (2, false, 11), (2, false, 26), (2, false, 29), (2, false, 41),
   (2, false, 42), (2, false, 46), (6, false, 64), (1, false, 67), (4, false, 109), (2, false, 110), (2, false,
   114), (4, false, 122)],
  [(4, false, 124), (2, false, 126), (2, false, 128), (4, false, 130), (4, false, 131), (4, false, 132), (4,
   false, 133), (4, false, 134), (4, false, 143), (2, true, 3), (2, true, 4), (6, false, 18), (2, true, 22), (2,
   true, 24), (6, false, 31)],
  [(2, true, 49), (6, false, 52), (4, false, 54), (2, true, 55), (2, true, 76), (4, false, 79), (2, false, 101),
   (2, true, 102), (4, false, 117), (2, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_533 : List (List (Nat × Bool × Nat)) := [
  [(18, false, 2), (54, false, 5), (36, false, 6), (12, false, 11), (12, false, 26), (10, false, 27), (2, false,
   29), (16, false, 41), (16, false, 51), (4, false, 61), (2, false, 63), (22, false, 64), (18, false, 67), (3,
   false, 69), (18, false, 92)],
  [(4, false, 109), (4, false, 110), (4, false, 122), (4, false, 124), (4, false, 131), (4, false, 132), (4,
   false, 134), (2, false, 140), (18, true, 3), (18, true, 4), (16, false, 18), (2, true, 19), (12, true, 22),
   (16, true, 24), (16, false, 31)],
  [(2, true, 32), (16, false, 35), (16, false, 44), (22, false, 52), (18, true, 53), (4, true, 54), (18, true,
   55), (20, false, 79), (18, false, 96), (14, false, 97), (14, false, 98), (18, false, 101), (4, false, 102),
   (4, false, 117), (4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_534 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (12, false, 5), (12, false, 6), (4, false, 11), (4, false, 26), (4, false, 27), (10, false,
   28), (10, false, 30), (4, false, 41), (4, false, 42), (6, false, 43), (6, false, 62), (16, false, 64), (3,
   false, 67), (1, false, 69)],
  [(10, false, 109), (4, false, 110), (16, false, 122), (6, false, 124), (4, false, 128), (6, false, 131), (2,
   false, 137), (6, false, 140), (6, false, 141), (6, true, 3), (6, true, 4), (14, false, 18), (2, true, 19), (4,
   true, 22), (4, true, 24)],
  [(14, false, 31), (2, true, 32), (6, true, 47), (6, false, 52), (2, false, 53), (4, true, 54), (6, true, 55),
   (6, true, 76), (2, false, 79), (10, false, 88), (6, true, 90), (10, false, 100), (2, true, 101), (4, false,
   102), (16, false, 117)],
  [(4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_535 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (18, false, 5), (12, false, 6), (4, false, 11), (1, false, 25), (5, false, 26), (4, false, 27),
   (4, false, 28), (3, false, 30), (3, false, 41), (9, false, 42), (6, false, 43), (21, false, 64), (6, false,
   67), (1, false, 69)],
  [(15, false, 109), (21, false, 122), (15, false, 124), (6, false, 127), (6, false, 128), (6, false, 131), (6,
   false, 137), (6, false, 140), (6, false, 141), (6, false, 142), (6, false, 143), (6, true, 3), (6, true, 4),
   (19, false, 18), (3, true, 19)],
  [(4, true, 22), (3, true, 24), (19, false, 31), (3, true, 32), (6, true, 49), (6, false, 52), (6, false, 53),
   (6, false, 54), (6, true, 55), (6, true, 76), (12, false, 79), (15, false, 88), (6, true, 90), (15, false,
   100), (6, true, 101)],
  [(6, true, 102), (21, false, 117), (6, true, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_536 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (18, false, 5), (12, false, 6), (4, false, 11), (4, false, 26), (2, false, 29), (2, false, 30),
   (6, false, 41), (6, false, 51), (20, false, 64), (6, false, 67), (1, false, 69), (6, false, 92), (14, false,
   109), (14, false, 124)],
  [(6, false, 127), (6, false, 128), (6, false, 132), (6, false, 133), (6, false, 135), (12, false, 140), (12,
   false, 141), (6, false, 143), (6, true, 3), (6, true, 4), (18, false, 18), (4, true, 22), (6, true, 24), (18,
   false, 31), (6, false, 35)],
  [(6, false, 44), (12, false, 52), (6, false, 53), (6, false, 54), (6, true, 55), (6, true, 76), (12, false,
   79), (8, false, 88), (6, true, 89), (6, true, 90), (6, true, 96), (6, true, 97), (8, false, 100), (6, true,
   101), (6, true, 102)],
  [(14, false, 117), (6, true, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_537 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 2), (12, false, 5), (8, false, 6), (1, false, 10), (2, false, 11), (4, false, 26), (12, false, 41),
   (4, false, 42), (8, false, 46), (10, false, 64), (2, false, 69), (8, false, 109), (8, false, 112), (4, false,
   113), (8, false, 118)],
  [(8, false, 119), (8, false, 124), (4, false, 132), (4, false, 133), (8, false, 134), (4, false, 135), (8,
   true, 3), (8, true, 4), (6, false, 18), (4, false, 19), (4, true, 22), (4, true, 24), (6, false, 31), (4,
   false, 32), (8, true, 47)],
  [(10, false, 52), (2, false, 54), (8, true, 55), (2, false, 79), (4, false, 100), (8, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_538 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (6, false, 5), (4, false, 6), (2, false, 11), (2, false, 26), (2, false, 41), (2, false, 42),
   (2, false, 46), (2, false, 61), (4, false, 64), (1, false, 67), (4, false, 109), (2, false, 113), (4, false,
   124), (2, false, 131)],
  [(2, false, 132), (4, false, 134), (2, false, 135), (2, true, 3), (2, true, 4), (4, false, 18), (2, true, 22),
   (2, true, 24), (4, false, 31), (2, true, 49), (4, false, 52), (2, true, 55), (2, false, 100), (4, false,
   117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_539 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (18, false, 5), (12, false, 6), (4, false, 11), (4, false, 26), (4, false, 27), (4, false, 28),
   (6, false, 29), (6, false, 41), (6, false, 51), (12, false, 64), (6, false, 67), (1, false, 69), (6, false,
   92), (6, false, 109)],
  [(6, false, 124), (6, false, 130), (6, false, 131), (6, false, 132), (6, false, 133), (6, false, 134), (6,
   true, 3), (6, true, 4), (10, false, 18), (4, true, 22), (6, true, 24), (10, false, 31), (6, false, 35), (6,
   false, 44), (12, false, 52)],
  [(6, true, 53), (6, true, 55), (6, true, 76), (6, false, 79), (6, false, 96), (6, false, 97), (6, false, 98),
   (6, false, 101), (6, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_540 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (10, false, 5), (4, false, 6), (1, false, 10), (2, false, 26), (2, false, 28), (2, false, 41),
   (2, false, 42), (4, false, 43), (10, false, 64), (3, false, 67), (1, false, 69), (8, false, 109), (4, false,
   118), (4, false, 119)],
  [(10, false, 122), (8, false, 124), (4, false, 128), (4, false, 140), (4, false, 141), (4, false, 142), (2,
   false, 143), (4, true, 3), (4, true, 4), (8, false, 18), (4, true, 19), (2, true, 22), (2, true, 24), (8,
   false, 31), (4, true, 32)],
  [(4, true, 47), (4, false, 52), (2, true, 54), (4, true, 55), (4, true, 76), (6, false, 79), (6, false, 88),
   (2, true, 89), (4, true, 90), (6, false, 100), (4, true, 101), (4, true, 102), (10, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_541 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 2), (3, false, 5), (3, false, 6), (1, false, 11), (1, false, 26), (1, false, 27), (1, false, 28),
   (1, false, 41), (2, false, 42), (1, false, 43), (4, false, 64), (1, false, 67), (2, false, 73), (3, false,
   109), (1, false, 118)],
  [(1, false, 119), (4, false, 122), (2, false, 124), (1, false, 127), (2, false, 128), (1, false, 140), (1,
   false, 141), (1, false, 142), (1, false, 143), (1, true, 3), (1, true, 4), (4, false, 18), (1, true, 22), (1,
   true, 24), (4, false, 31)],
  [(1, true, 49), (1, false, 52), (2, false, 53), (2, false, 54), (1, true, 55), (1, true, 76), (4, false, 79),
   (3, false, 88), (1, true, 90), (3, false, 100), (1, true, 101), (1, true, 102), (4, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_542 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 2), (26, false, 5), (10, false, 6), (1, false, 10), (2, false, 11), (1, false, 17), (4, false, 26),
   (4, false, 29), (4, false, 41), (4, false, 51), (26, false, 64), (8, false, 67), (2, false, 69), (8, false,
   92), (20, false, 109)],
  [(8, false, 118), (6, false, 119), (20, false, 124), (2, false, 127), (8, false, 128), (6, false, 132), (8,
   false, 133), (8, false, 135), (12, false, 140), (12, false, 141), (6, false, 143), (8, true, 3), (8, true, 4),
   (22, false, 18), (4, true, 19)],
  [(4, true, 22), (4, true, 24), (22, false, 31), (4, true, 32), (4, false, 35), (4, false, 44), (14, false, 52),
   (4, false, 53), (2, false, 54), (8, true, 55), (8, true, 76), (18, false, 79), (12, false, 88), (8, true, 89),
   (8, true, 90)],
  [(2, true, 96), (8, true, 97), (12, false, 100), (8, true, 101), (8, true, 102), (20, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_543 : List (List (Nat × Bool × Nat)) := [
  [(42, false, 2), (8, false, 5), (44, false, 6), (4, false, 12), (12, false, 26), (4, false, 27), (36, false,
   41), (8, false, 42), (14, false, 43), (28, false, 46), (58, false, 64), (5, false, 67), (1, false, 69), (8,
   false, 87), (8, false, 109)],
  [(8, false, 116), (8, false, 122), (16, false, 124), (28, false, 127), (28, false, 128), (8, false, 131), (16,
   false, 132), (16, false, 133), (16, false, 134), (8, false, 135), (12, false, 143), (2, true, 3), (42, true,
   4), (56, false, 18), (2, true, 19)],
  [(12, true, 22), (36, true, 24), (56, false, 31), (2, true, 32), (42, true, 47), (58, false, 52), (12, false,
   54), (42, true, 55), (12, false, 79), (8, true, 100), (12, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_544 : List (List (Nat × Bool × Nat)) := [
  [(21, false, 2), (4, false, 5), (22, false, 6), (2, false, 12), (6, false, 26), (2, false, 27), (10, false,
   41), (4, false, 42), (27, false, 46), (6, false, 51), (29, false, 64), (3, false, 67), (4, false, 87), (4,
   false, 109), (2, false, 110)],
  [(8, false, 114), (4, false, 116), (4, false, 122), (8, false, 124), (8, false, 132), (8, false, 133), (8,
   false, 134), (4, false, 135), (14, true, 4), (29, false, 18), (2, true, 19), (6, true, 22), (10, true, 24),
   (29, false, 31), (2, true, 32)],
  [(6, false, 35), (21, true, 49), (29, false, 52), (6, false, 54), (21, true, 55), (6, false, 79), (4, true,
   100), (8, false, 101), (2, false, 102), (2, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_545 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (18, false, 5), (12, false, 6), (4, false, 11), (1, false, 17), (4, false, 26), (4, false, 27),
   (4, false, 41), (4, false, 51), (2, false, 63), (6, false, 64), (5, false, 67), (1, false, 69), (6, false,
   92), (4, false, 110)],
  [(8, false, 125), (14, false, 126), (4, false, 128), (10, false, 144), (6, true, 3), (6, true, 4), (4, false,
   18), (4, true, 22), (4, true, 24), (4, false, 31), (4, false, 35), (4, false, 44), (6, false, 52), (6, true,
   53), (2, true, 54)],
  [(6, true, 55), (6, true, 79), (8, false, 96), (4, false, 97), (6, true, 98), (8, false, 101), (4, false, 102),
   (14, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_546 : List (List (Nat × Bool × Nat)) := [
  [(21, false, 2), (4, false, 5), (22, false, 6), (1, false, 11), (1, false, 12), (6, false, 26), (12, false,
   30), (18, false, 41), (4, false, 42), (7, false, 43), (14, false, 46), (21, false, 64), (3, false, 67), (4,
   false, 86), (6, false, 132)],
  [(6, false, 133), (6, false, 143), (3, false, 3), (21, true, 4), (25, false, 18), (2, true, 19), (6, true, 22),
   (18, true, 24), (25, false, 31), (2, true, 32), (21, true, 47), (27, false, 52), (6, false, 54), (21, true,
   55), (6, false, 76)],
  [(6, false, 79), (6, true, 88), (6, true, 89), (6, true, 90), (6, true, 100), (6, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_547 : List (List (Nat × Bool × Nat)) := [
  [(21, false, 2), (4, false, 5), (22, false, 6), (2, false, 12), (6, false, 26), (6, false, 27), (10, false,
   41), (4, false, 42), (27, false, 46), (6, false, 51), (25, false, 64), (3, false, 67), (4, false, 86), (4,
   false, 109), (2, false, 110)],
  [(8, false, 114), (4, false, 122), (4, false, 123), (8, false, 124), (31, false, 125), (33, false, 126), (6,
   false, 128), (4, false, 132), (4, false, 133), (4, false, 135), (29, false, 138), (27, false, 139), (23,
   false, 144), (4, false, 3), (14, true, 4)],
  [(29, false, 18), (2, true, 19), (6, true, 22), (10, true, 24), (29, false, 31), (2, true, 32), (6, false, 35),
   (21, true, 49), (25, false, 52), (2, false, 54), (21, true, 55), (21, true, 79), (4, true, 89), (8, false,
   101), (2, false, 102)],
  [(29, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_548 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (18, false, 5), (16, false, 6), (4, false, 26), (4, false, 27), (4, false, 41), (4, false, 51),
   (8, false, 64), (6, false, 65), (6, false, 67), (5, false, 69), (4, false, 86), (6, false, 92), (2, false,
   106), (2, false, 109)],
  [(8, false, 110), (4, false, 115), (6, false, 123), (6, false, 124), (8, false, 125), (16, false, 126), (8,
   false, 128), (6, false, 132), (8, false, 133), (2, false, 135), (6, true, 3), (6, true, 4), (2, false, 18),
   (4, false, 19), (4, true, 22)],
  [(4, true, 24), (2, false, 31), (4, false, 32), (4, false, 35), (4, false, 44), (12, false, 52), (6, true, 53),
   (2, true, 54), (6, true, 55), (4, false, 76), (6, true, 79), (4, true, 88), (6, true, 89), (12, false, 96),
   (4, false, 97)],
  [(6, true, 98), (4, true, 100), (12, false, 101), (8, false, 102), (18, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_549 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (1, false, 5), (4, false, 6), (1, false, 15), (1, false, 26), (5, false, 41), (1, false, 42),
   (1, false, 43), (4, false, 46), (1, false, 51), (4, false, 64), (1, false, 87), (1, false, 107), (1, false,
   109), (3, false, 112)],
  [(1, false, 116), (3, false, 118), (2, false, 119), (1, false, 122), (2, false, 124), (1, false, 131), (2,
   false, 132), (2, false, 133), (2, false, 134), (1, false, 135), (2, true, 3), (4, true, 4), (4, false, 18),
   (1, false, 19), (1, true, 22)],
  [(2, true, 24), (4, false, 31), (1, false, 32), (1, false, 35), (4, true, 47), (6, false, 52), (1, false, 54),
   (4, true, 55), (1, false, 79), (1, true, 100), (1, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_550 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (1, false, 5), (4, false, 6), (1, false, 26), (2, false, 41), (1, false, 42), (5, false, 46),
   (1, false, 51), (6, false, 64), (1, false, 67), (1, false, 87), (1, false, 109), (1, false, 114), (1, false,
   116), (1, false, 122)],
  [(2, false, 124), (1, false, 130), (1, false, 131), (2, false, 132), (2, false, 133), (2, false, 134), (1,
   false, 135), (3, true, 4), (6, false, 18), (1, true, 19), (1, true, 22), (2, true, 24), (6, false, 31), (1,
   true, 32), (1, false, 35)],
  [(4, true, 49), (6, false, 52), (1, false, 54), (4, true, 55), (1, true, 76), (1, false, 79), (1, true, 100),
   (1, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_551 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (5, false, 5), (4, false, 6), (1, false, 26), (1, false, 27), (2, false, 41), (2, false, 51),
   (3, false, 64), (2, false, 67), (1, false, 69), (1, false, 87), (2, false, 92), (1, false, 116), (1, false,
   122), (1, false, 124)],
  [(1, false, 130), (1, false, 131), (1, false, 132), (1, false, 133), (1, false, 134), (2, true, 3), (2, true,
   4), (1, false, 18), (1, true, 22), (2, true, 24), (1, false, 31), (2, false, 35), (2, false, 44), (3, false,
   52), (2, true, 53)],
  [(2, true, 55), (1, true, 76), (3, false, 79), (2, false, 96), (2, false, 97), (2, false, 98), (1, true, 100),
   (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_552 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 2), (2, false, 5), (8, false, 6), (2, false, 26), (10, false, 41), (2, false, 42), (2, false, 43),
   (8, false, 46), (2, false, 51), (9, false, 64), (2, false, 69), (2, false, 86), (2, false, 107), (1, false,
   109), (6, false, 112)],
  [(6, false, 118), (4, false, 119), (1, false, 122), (1, false, 123), (3, false, 132), (3, false, 133), (1,
   false, 135), (2, true, 3), (8, true, 4), (7, false, 18), (2, false, 19), (2, true, 22), (4, true, 24), (7,
   false, 31), (2, false, 32)],
  [(2, false, 35), (8, true, 47), (11, false, 52), (8, true, 55), (2, false, 76), (2, false, 79), (2, true, 88),
   (3, true, 89), (2, true, 90), (2, true, 100), (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_553 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (1, false, 5), (4, false, 6), (1, false, 26), (1, false, 27), (2, false, 41), (1, false, 42),
   (5, false, 46), (1, false, 51), (5, false, 64), (1, false, 67), (1, false, 86), (1, false, 109), (1, false,
   114), (1, false, 122)],
  [(1, false, 123), (2, false, 124), (1, false, 132), (1, false, 133), (1, false, 135), (1, false, 3), (3, true,
   4), (6, false, 18), (1, true, 19), (1, true, 22), (2, true, 24), (6, false, 31), (1, true, 32), (1, false,
   35), (4, true, 49)],
  [(5, false, 52), (4, true, 55), (2, false, 79), (1, true, 89), (1, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_554 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 2), (2, false, 5), (1, false, 27), (2, false, 64), (1, false, 67), (1, false, 92), (1, false, 106),
   (1, false, 109), (1, false, 119), (1, false, 123), (1, false, 124), (1, false, 128), (1, false, 133), (1,
   false, 135), (1, true, 4)],
  [(2, false, 18), (1, true, 19), (2, false, 31), (1, true, 32), (1, false, 52), (1, true, 53), (1, true, 54),
   (1, true, 55), (2, false, 79), (1, false, 88), (1, false, 90), (1, false, 96), (1, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_555 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 2), (12, false, 5), (12, false, 6), (1, false, 10), (2, false, 11), (4, false, 26), (8, false,
   29), (4, false, 30), (16, false, 41), (4, false, 42), (12, false, 46), (8, false, 61), (22, false, 64), (4,
   false, 69), (12, false, 77)],
  [(12, false, 78), (12, false, 109), (2, false, 121), (12, false, 122), (12, false, 124), (14, false, 130), (14,
   false, 131), (12, false, 132), (2, false, 133), (12, false, 134), (12, false, 143), (12, false, 144), (12,
   true, 3), (12, true, 4), (14, false, 18)],
  [(4, true, 19), (4, true, 22), (8, true, 24), (14, false, 31), (4, true, 32), (12, true, 47), (22, false, 52),
   (12, true, 53), (12, true, 55), (12, true, 76), (12, true, 102), (14, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_556 : List (List (Nat × Bool × Nat)) := [
  [(20, false, 2), (24, false, 5), (24, false, 6), (1, false, 10), (6, false, 11), (8, false, 26), (16, false,
   29), (12, false, 41), (8, false, 42), (36, false, 46), (4, false, 51), (12, false, 61), (42, false, 64), (2,
   false, 67), (6, false, 69)],
  [(16, false, 77), (20, false, 78), (24, false, 109), (4, false, 114), (24, false, 122), (24, false, 124), (20,
   false, 130), (24, false, 131), (24, false, 132), (10, false, 133), (24, false, 134), (20, false, 143), (18,
   false, 144), (20, true, 3), (20, true, 4)],
  [(30, false, 18), (8, true, 19), (8, true, 22), (12, true, 24), (30, false, 31), (8, true, 32), (4, false, 35),
   (20, true, 49), (42, false, 52), (20, true, 53), (2, false, 54), (20, true, 55), (20, true, 76), (4, false,
   101), (20, true, 102)],
  [(24, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_557 : List (List (Nat × Bool × Nat)) := [
  [(16, false, 2), (32, false, 5), (18, false, 6), (1, false, 10), (4, false, 11), (6, false, 26), (13, false,
   29), (9, false, 41), (6, false, 42), (3, false, 51), (17, false, 61), (33, false, 64), (1, false, 65), (8,
   false, 67), (5, false, 69)],
  [(14, false, 78), (19, false, 109), (19, false, 122), (12, false, 124), (19, false, 131), (19, false, 132),
   (19, false, 134), (16, false, 143), (16, true, 3), (16, true, 4), (23, false, 18), (6, true, 19), (6, true,
   22), (9, true, 24), (23, false, 31)],
  [(6, true, 32), (3, false, 35), (3, false, 44), (33, false, 52), (16, true, 53), (1, false, 54), (16, true,
   55), (3, false, 96), (3, false, 97), (3, false, 98), (3, false, 101), (16, true, 102), (19, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_558 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 2), (12, false, 5), (12, false, 6), (1, false, 10), (2, false, 11), (4, false, 26), (4, false,
   27), (4, false, 28), (2, false, 30), (12, false, 41), (12, false, 46), (22, false, 64), (4, false, 69), (12,
   false, 109), (12, false, 118)],
  [(12, false, 119), (2, false, 121), (24, false, 122), (4, false, 124), (10, false, 126), (10, false, 127), (22,
   false, 128), (12, false, 140), (10, false, 141), (10, false, 142), (12, false, 143), (12, true, 3), (12, true,
   4), (14, false, 18), (4, true, 22)],
  [(12, true, 24), (14, false, 31), (12, true, 47), (10, false, 52), (12, true, 55), (12, true, 76), (12, false,
   88), (12, true, 90), (12, false, 100), (12, true, 101), (12, true, 102), (24, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_559 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 2), (12, false, 5), (12, false, 6), (1, false, 10), (2, false, 11), (4, false, 26), (8, false,
   27), (6, false, 28), (4, false, 29), (8, false, 41), (8, false, 42), (24, false, 46), (22, false, 64), (4,
   false, 69), (12, false, 77)],
  [(12, false, 78), (12, false, 109), (2, false, 121), (24, false, 122), (12, false, 124), (8, false, 126), (8,
   false, 127), (8, false, 128), (2, false, 136), (12, true, 3), (12, true, 4), (14, false, 18), (8, true, 19),
   (4, true, 22), (4, true, 24)],
  [(14, false, 31), (8, true, 32), (12, true, 49), (10, false, 52), (12, true, 53), (12, true, 54), (12, true,
   55), (12, true, 76), (12, false, 88), (12, true, 90), (12, false, 100), (2, true, 102), (24, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_560 : List (List (Nat × Bool × Nat)) := [
  [(20, false, 2), (40, false, 5), (24, false, 6), (1, false, 10), (6, false, 11), (8, false, 26), (12, false,
   29), (20, false, 30), (12, false, 41), (12, false, 42), (58, false, 64), (10, false, 67), (6, false, 69), (20,
   false, 78), (40, false, 109)],
  [(4, false, 114), (40, false, 122), (40, false, 124), (20, false, 132), (20, false, 133), (16, false, 135),
   (14, false, 140), (14, false, 141), (20, false, 143), (2, false, 144), (20, true, 3), (20, true, 4), (46,
   false, 18), (8, true, 19), (8, true, 22)],
  [(12, true, 24), (46, false, 31), (8, true, 32), (38, false, 52), (2, false, 54), (20, true, 55), (20, true,
   76), (20, false, 88), (20, true, 89), (20, true, 90), (20, true, 96), (20, true, 97), (20, true, 98), (20,
   false, 100), (16, true, 101)],
  [(20, true, 102), (40, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_561 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 2), (12, false, 5), (12, false, 6), (1, false, 10), (2, false, 11), (4, false, 26), (8, false,
   30), (12, false, 41), (12, false, 46), (10, false, 64), (4, false, 69), (12, false, 77), (12, false, 78), (4,
   false, 129), (4, false, 132)],
  [(2, false, 133), (4, false, 134), (4, false, 135), (12, true, 3), (12, true, 4), (2, false, 18), (4, true,
   22), (12, true, 24), (2, false, 31), (12, true, 47), (14, false, 52), (12, true, 53), (12, true, 54), (12,
   true, 55), (4, false, 76)],
  [(4, true, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_562 : List (List (Nat × Bool × Nat)) := [
  [(9, false, 2), (4, false, 5), (8, false, 6), (2, false, 26), (4, false, 41), (2, false, 42), (16, false, 46),
   (2, false, 51), (2, false, 61), (13, false, 64), (1, false, 67), (2, false, 69), (5, false, 77), (7, false,
   78), (2, false, 87)],
  [(2, false, 109), (2, false, 114), (2, false, 116), (2, false, 122), (4, false, 124), (2, false, 130), (4,
   false, 132), (2, false, 133), (4, false, 134), (2, false, 135), (4, true, 3), (9, true, 4), (9, false, 18),
   (5, true, 19), (2, true, 22)],
  [(4, true, 24), (9, false, 31), (5, true, 32), (2, false, 35), (9, true, 49), (13, false, 52), (7, true, 53),
   (5, true, 54), (9, true, 55), (2, true, 76), (2, true, 100), (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_563 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 2), (2, false, 5), (2, false, 64), (1, false, 67), (2, false, 78), (2, true, 4), (2, false, 18),
   (2, true, 19), (2, false, 31), (2, true, 32), (2, false, 52), (2, true, 53), (2, true, 54), (2, true, 55)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_564 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 2), (12, false, 5), (12, false, 6), (1, false, 10), (2, false, 11), (4, false, 26), (8, false,
   30), (12, false, 41), (12, false, 46), (18, false, 64), (4, false, 69), (12, false, 77), (12, false, 78), (8,
   false, 106), (8, false, 109)],
  [(8, false, 123), (8, false, 124), (12, false, 132), (20, false, 133), (12, false, 135), (12, true, 3), (12,
   true, 4), (10, false, 18), (4, true, 22), (12, true, 24), (10, false, 31), (12, true, 47), (22, false, 52),
   (12, true, 53), (12, true, 54)],
  [(12, true, 55), (4, false, 76), (4, true, 88), (12, true, 89), (4, true, 90), (4, true, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_565 : List (List (Nat × Bool × Nat)) := [
  [(9, false, 2), (4, false, 5), (8, false, 6), (2, false, 26), (2, false, 27), (4, false, 41), (2, false, 42),
   (16, false, 46), (2, false, 51), (13, false, 64), (1, false, 67), (2, false, 69), (5, false, 77), (7, false,
   78), (2, false, 86)],
  [(4, false, 109), (2, false, 114), (4, false, 123), (8, false, 124), (2, false, 126), (2, false, 127), (2,
   false, 128), (4, false, 132), (4, false, 133), (4, false, 135), (2, true, 3), (9, true, 4), (11, false, 18),
   (5, true, 19), (2, true, 22)],
  [(4, true, 24), (11, false, 31), (5, true, 32), (2, false, 35), (9, true, 49), (13, false, 52), (7, true, 53),
   (5, true, 54), (9, true, 55), (4, true, 89), (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_566 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 2), (2, false, 5), (4, false, 64), (1, false, 67), (2, false, 78), (2, false, 109), (2, false,
   122), (2, false, 123), (4, false, 124), (2, false, 132), (2, false, 133), (2, false, 135), (2, true, 4), (4,
   false, 18), (2, true, 19)],
  [(4, false, 31), (2, true, 32), (4, false, 52), (2, true, 53), (2, true, 54), (2, true, 55), (2, true, 89)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_567 : List (List (Nat × Bool × Nat)) := [
  [(21, false, 2), (4, false, 5), (22, false, 6), (2, false, 12), (6, false, 26), (6, false, 27), (4, false, 30),
   (17, false, 41), (4, false, 42), (8, false, 43), (13, false, 46), (46, false, 64), (3, false, 67), (21, false,
   74), (25, false, 75)],
  [(21, false, 85), (4, false, 87), (1, false, 110), (1, false, 114), (4, false, 143), (21, true, 3), (21, true,
   4), (25, false, 18), (2, true, 19), (6, true, 22), (17, true, 24), (25, false, 31), (2, true, 32), (21, true,
   47), (21, false, 52)],
  [(4, false, 54), (21, true, 55), (4, false, 79), (1, false, 101), (5, true, 102), (1, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_568 : List (List (Nat × Bool × Nat)) := [
  [(21, false, 2), (4, false, 5), (22, false, 6), (2, false, 12), (6, false, 26), (6, false, 27), (10, false,
   41), (4, false, 42), (27, false, 46), (6, false, 51), (46, false, 64), (3, false, 67), (21, false, 74), (25,
   false, 75), (21, false, 85)],
  [(4, false, 87), (2, false, 110), (8, false, 114), (2, false, 142), (21, true, 3), (14, true, 4), (25, false,
   18), (2, true, 19), (6, true, 22), (10, true, 24), (25, false, 31), (2, true, 32), (6, false, 35), (21, true,
   49), (21, false, 52)],
  [(6, false, 54), (21, true, 55), (8, false, 79), (8, false, 101), (2, false, 102), (2, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_569 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (12, false, 5), (6, false, 6), (2, false, 12), (2, false, 26), (2, false, 27), (2, false, 41),
   (2, false, 51), (12, false, 64), (5, false, 67), (6, false, 74), (6, false, 75), (6, false, 85), (6, false,
   92), (2, false, 110)],
  [(2, false, 128), (6, true, 3), (6, true, 4), (6, false, 18), (2, true, 19), (2, true, 22), (2, true, 24), (6,
   false, 31), (2, true, 32), (2, false, 35), (2, false, 44), (6, false, 52), (4, true, 53), (2, true, 54), (6,
   true, 55)],
  [(6, false, 79), (4, false, 96), (2, false, 97), (6, true, 98), (4, false, 101), (2, false, 102), (10, false,
   120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_570 : List (List (Nat × Bool × Nat)) := [
  [(21, false, 2), (4, false, 5), (22, false, 6), (1, false, 11), (1, false, 12), (6, false, 26), (6, false, 27),
   (6, false, 28), (4, false, 30), (18, false, 41), (4, false, 42), (7, false, 43), (14, false, 46), (25, false,
   64), (3, false, 67)],
  [(4, false, 86), (4, false, 109), (2, false, 122), (4, false, 123), (8, false, 124), (35, false, 125), (35,
   false, 126), (4, false, 132), (4, false, 133), (4, false, 135), (21, false, 138), (21, false, 139), (17,
   false, 144), (3, false, 3), (21, true, 4)],
  [(29, false, 18), (2, true, 19), (6, true, 22), (18, true, 24), (29, false, 31), (2, true, 32), (21, true, 47),
   (25, false, 52), (4, true, 54), (21, true, 55), (21, true, 79), (4, true, 89), (21, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_571 : List (List (Nat × Bool × Nat)) := [
  [(21, false, 2), (4, false, 5), (22, false, 6), (2, false, 12), (6, false, 26), (6, false, 27), (10, false,
   41), (4, false, 42), (27, false, 46), (6, false, 51), (21, false, 64), (3, false, 67), (4, false, 86), (2,
   false, 110), (8, false, 114)],
  [(4, false, 3), (14, true, 4), (25, false, 18), (2, true, 19), (6, true, 22), (10, true, 24), (25, false, 31),
   (2, true, 32), (6, false, 35), (21, true, 49), (21, false, 52), (6, false, 54), (21, true, 55), (8, false,
   79), (8, false, 101)],
  [(2, false, 102), (2, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_572 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (18, false, 5), (12, false, 6), (4, false, 11), (4, false, 26), (4, false, 27), (4, false, 41),
   (4, false, 51), (12, false, 64), (2, false, 65), (6, false, 67), (1, false, 69), (6, false, 92), (6, false,
   109), (4, false, 110)],
  [(6, false, 123), (12, false, 124), (10, false, 125), (14, false, 126), (4, false, 128), (6, false, 132), (6,
   false, 133), (6, false, 135), (2, false, 139), (2, false, 144), (6, true, 3), (6, true, 4), (10, false, 18),
   (4, true, 22), (4, true, 24)],
  [(10, false, 31), (4, false, 35), (4, false, 44), (12, false, 52), (6, true, 53), (2, true, 54), (6, true, 55),
   (6, true, 79), (6, true, 89), (8, false, 96), (4, false, 97), (6, true, 98), (8, false, 101), (4, false, 102),
   (14, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_573 : List (List (Nat × Bool × Nat)) := [
  [(7, false, 2), (8, false, 6), (2, false, 26), (2, false, 27), (9, false, 41), (2, false, 42), (2, false, 43),
   (7, false, 46), (2, false, 51), (14, false, 64), (1, false, 69), (7, false, 74), (7, false, 75), (5, false,
   85), (2, false, 87)],
  [(2, false, 107), (5, false, 112), (5, false, 118), (1, false, 119), (7, false, 125), (4, false, 127), (2,
   false, 128), (2, false, 137), (7, true, 3), (7, true, 4), (7, false, 18), (2, false, 19), (2, true, 22), (4,
   true, 24), (7, false, 31)],
  [(2, false, 32), (2, false, 35), (7, true, 47), (7, false, 52), (2, false, 53), (4, false, 54), (7, true, 55),
   (4, false, 79), (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_574 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (1, false, 5), (4, false, 6), (1, false, 26), (1, false, 27), (2, false, 41), (1, false, 42),
   (5, false, 46), (1, false, 51), (9, false, 64), (1, false, 67), (4, false, 74), (5, false, 75), (4, false,
   85), (1, false, 87)],
  [(1, false, 114), (1, false, 128), (4, true, 3), (3, true, 4), (5, false, 18), (1, true, 19), (1, true, 22),
   (2, true, 24), (5, false, 31), (1, true, 32), (1, false, 35), (4, true, 49), (4, false, 52), (1, false, 54),
   (4, true, 55)],
  [(2, false, 79), (1, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_575 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 2), (16, false, 5), (8, false, 6), (2, false, 26), (4, false, 27), (2, false, 29), (4, false, 41),
   (4, false, 51), (16, false, 64), (8, false, 67), (1, false, 69), (8, false, 74), (8, false, 75), (6, false,
   85), (2, false, 87)],
  [(8, false, 92), (2, false, 119), (8, true, 3), (8, true, 4), (8, false, 18), (4, true, 19), (2, true, 22), (4,
   true, 24), (8, false, 31), (4, true, 32), (4, false, 35), (4, false, 44), (8, false, 52), (6, true, 53), (2,
   true, 54)],
  [(8, true, 55), (12, false, 79), (6, false, 96), (4, false, 97), (4, false, 98), (4, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_576 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (1, false, 5), (4, false, 6), (1, false, 26), (1, false, 27), (1, false, 30), (5, false, 41),
   (1, false, 42), (1, false, 43), (4, false, 46), (1, false, 51), (4, false, 64), (1, false, 69), (1, false,
   86), (1, false, 107)],
  [(3, false, 112), (3, false, 118), (2, false, 119), (1, true, 3), (4, true, 4), (3, false, 18), (1, false, 19),
   (1, true, 22), (2, true, 24), (3, false, 31), (1, false, 32), (1, false, 35), (4, true, 47), (4, false, 52),
   (4, true, 55)],
  [(1, false, 79), (1, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_577 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (1, false, 5), (4, false, 6), (1, false, 26), (1, false, 27), (2, false, 41), (1, false, 42),
   (5, false, 46), (1, false, 51), (4, false, 64), (1, false, 67), (1, false, 86), (1, false, 114), (1, false,
   128), (1, false, 3)],
  [(3, true, 4), (5, false, 18), (1, true, 19), (1, true, 22), (2, true, 24), (5, false, 31), (1, true, 32), (1,
   false, 35), (4, true, 49), (4, false, 52), (1, false, 54), (4, true, 55), (2, false, 79), (1, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_578 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 2), (2, false, 5), (1, false, 27), (2, false, 64), (1, false, 67), (1, false, 92), (1, false, 106),
   (1, false, 109), (1, false, 119), (1, false, 123), (1, false, 124), (1, false, 128), (1, false, 135), (1,
   true, 4), (2, false, 18)],
  [(1, true, 19), (2, false, 31), (1, true, 32), (1, false, 52), (1, true, 53), (1, true, 54), (1, true, 55), (2,
   false, 79), (1, false, 88), (1, false, 90), (1, false, 96), (1, false, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_579 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 2), (6, false, 5), (6, false, 6), (2, false, 11), (2, false, 26), (2, false, 27), (2, false, 30),
   (6, false, 41), (4, false, 43), (6, false, 46), (2, false, 51), (12, false, 64), (1, false, 67), (1, false,
   69), (4, false, 74)],
  [(4, false, 75), (6, false, 77), (8, false, 78), (4, false, 85), (2, false, 114), (8, true, 3), (8, true, 4),
   (6, false, 18), (4, true, 19), (2, true, 22), (4, true, 24), (6, false, 31), (4, true, 32), (2, false, 35),
   (8, true, 47)],
  [(8, false, 52), (8, true, 53), (6, true, 54), (8, true, 55), (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_580 : List (List (Nat × Bool × Nat)) := [
  [(9, false, 2), (4, false, 5), (8, false, 6), (2, false, 26), (4, false, 27), (4, false, 41), (14, false, 46),
   (4, false, 51), (18, false, 64), (2, false, 67), (1, false, 69), (9, false, 74), (9, false, 75), (3, false,
   77), (7, false, 78)],
  [(7, false, 85), (2, false, 87), (4, false, 114), (2, false, 122), (2, false, 123), (2, false, 126), (2, false,
   127), (9, true, 3), (9, true, 4), (9, false, 18), (5, true, 19), (2, true, 22), (4, true, 24), (9, false, 31),
   (5, true, 32)],
  [(4, false, 35), (9, true, 49), (9, false, 52), (7, true, 53), (3, true, 54), (9, true, 55), (4, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_581 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 2), (2, false, 5), (4, false, 64), (1, false, 67), (2, false, 74), (2, false, 75), (2, false, 78),
   (2, false, 85), (2, true, 3), (2, true, 4), (2, false, 18), (2, true, 19), (2, false, 31), (2, true, 32), (2,
   false, 52)],
  [(2, true, 53), (2, true, 54), (2, true, 55)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_582 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (6, false, 5), (6, false, 6), (2, false, 26), (4, false, 30), (6, false, 41), (6, false, 46),
   (10, false, 64), (3, false, 69), (6, false, 77), (6, false, 78), (4, false, 109), (4, false, 122), (4, false,
   123), (2, false, 124)],
  [(2, false, 131), (6, false, 132), (6, false, 133), (2, false, 135), (2, false, 143), (2, false, 144), (6,
   true, 3), (6, true, 4), (4, false, 18), (2, true, 22), (6, true, 24), (4, false, 31), (6, true, 47), (12,
   false, 52), (6, true, 53)],
  [(4, true, 54), (6, true, 55), (2, true, 88), (6, true, 89), (2, true, 90), (2, true, 100), (2, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_583 : List (List (Nat × Bool × Nat)) := [
  [(9, false, 2), (4, false, 5), (8, false, 6), (2, false, 26), (2, false, 27), (4, false, 41), (2, false, 42),
   (16, false, 46), (2, false, 51), (9, false, 64), (1, false, 67), (2, false, 69), (5, false, 77), (7, false,
   78), (2, false, 86)],
  [(2, false, 114), (2, false, 126), (2, false, 127), (2, true, 3), (9, true, 4), (7, false, 18), (5, true, 19),
   (2, true, 22), (4, true, 24), (7, false, 31), (5, true, 32), (2, false, 35), (9, true, 49), (9, false, 52),
   (7, true, 53)],
  [(5, true, 54), (9, true, 55), (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_584 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 2), (2, false, 5), (4, false, 64), (1, false, 67), (2, false, 78), (2, false, 109), (2, false,
   123), (4, false, 124), (2, false, 132), (2, false, 133), (2, false, 135), (2, true, 4), (4, false, 18), (2,
   true, 19), (4, false, 31)],
  [(2, true, 32), (4, false, 52), (2, true, 53), (2, true, 54), (2, true, 55), (2, true, 89)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_585 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (4, false, 5), (6, false, 6), (2, false, 26), (2, false, 28), (2, false, 41), (2, false, 42),
   (2, false, 43), (2, false, 56), (2, false, 61), (1, false, 67), (1, false, 69), (2, false, 109), (2, false,
   110), (2, false, 114)],
  [(2, false, 130), (2, false, 132), (2, false, 134), (2, true, 3), (2, true, 4), (2, true, 18), (2, true, 22),
   (2, true, 24), (2, true, 33), (2, true, 47), (2, true, 54), (2, true, 76), (2, false, 101), (2, false, 102),
   (2, false, 117)],
  [(2, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_586 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (4, false, 5), (6, false, 6), (1, false, 8), (2, false, 26), (2, false, 28), (2, false, 41),
   (2, false, 42), (2, false, 46), (1, false, 69), (2, false, 109), (2, false, 110), (2, false, 114), (2, false,
   121), (4, false, 125)],
  [(6, false, 126), (2, false, 128), (4, false, 130), (4, false, 131), (2, false, 132), (2, false, 133), (2,
   false, 134), (2, false, 136), (6, false, 138), (4, false, 139), (2, true, 3), (2, true, 4), (2, true, 18), (2,
   false, 19), (2, true, 22)],
  [(2, true, 24), (2, true, 33), (2, false, 34), (2, true, 49), (2, true, 54), (2, true, 76), (2, true, 79), (2,
   false, 101), (2, false, 102), (4, false, 117), (6, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_587 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (18, false, 5), (12, false, 6), (4, false, 26), (6, false, 38), (5, false, 41), (1, false, 42),
   (4, false, 51), (1, false, 56), (1, false, 61), (6, false, 67), (3, false, 69), (6, false, 92), (1, false,
   109), (2, false, 110)],
  [(2, false, 128), (1, false, 130), (1, false, 131), (1, false, 132), (1, false, 134), (6, true, 3), (6, true,
   4), (6, true, 18), (1, true, 19), (4, true, 22), (5, true, 24), (6, true, 33), (1, true, 34), (4, false, 44),
   (6, true, 53)],
  [(6, true, 54), (1, true, 76), (12, false, 79), (6, false, 96), (4, false, 97), (6, false, 101), (2, false,
   102), (1, false, 117), (6, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_588 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (6, false, 5), (4, false, 6), (1, false, 10), (2, false, 26), (2, false, 28), (2, false, 41),
   (2, false, 42), (2, false, 43), (2, false, 56), (2, false, 67), (4, false, 109), (4, false, 124), (2, false,
   130), (2, false, 131)],
  [(2, false, 133), (2, true, 3), (2, true, 4), (2, true, 19), (2, true, 22), (2, true, 24), (2, true, 34), (2,
   true, 47), (2, true, 52), (2, true, 54), (2, true, 76), (2, false, 79), (2, false, 88), (2, true, 89), (2,
   false, 100)],
  [(4, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_589 : List (List (Nat × Bool × Nat)) := [
  [(3, false, 2), (9, false, 5), (7, false, 6), (2, false, 26), (2, false, 28), (2, false, 41), (5, false, 42),
   (3, false, 43), (4, false, 56), (3, false, 67), (2, false, 69), (1, false, 86), (4, false, 109), (2, false,
   130), (2, false, 131)],
  [(2, false, 132), (2, false, 133), (3, true, 3), (3, true, 4), (3, true, 18), (1, true, 19), (2, true, 22), (2,
   true, 24), (3, true, 33), (1, true, 34), (3, true, 49), (2, true, 52), (2, true, 54), (3, true, 76), (4,
   false, 79)],
  [(2, false, 88), (2, true, 89), (2, false, 100), (4, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_590 : List (List (Nat × Bool × Nat)) := [
  [(12, false, 2), (42, false, 5), (24, false, 6), (3, false, 8), (1, false, 10), (10, false, 26), (10, false,
   27), (8, false, 38), (10, false, 41), (2, false, 42), (8, false, 51), (12, false, 67), (5, false, 69), (12,
   false, 92), (2, false, 107)],
  [(8, false, 109), (4, false, 110), (6, false, 128), (12, true, 3), (12, true, 4), (10, true, 18), (2, true,
   19), (10, true, 22), (10, true, 24), (10, true, 33), (2, true, 34), (8, false, 44), (8, true, 52), (12, true,
   53), (12, true, 54)],
  [(28, false, 79), (8, false, 88), (12, false, 96), (6, false, 97), (8, false, 100), (12, false, 101), (4,
   false, 102), (8, false, 117), (10, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_591 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (6, false, 5), (4, false, 6), (1, false, 10), (2, false, 26), (2, false, 28), (6, false, 41),
   (2, false, 42), (4, false, 46), (4, false, 61), (1, false, 69), (4, false, 109), (4, false, 112), (2, false,
   113), (4, false, 118)],
  [(4, false, 119), (4, false, 121), (8, false, 122), (4, false, 124), (4, false, 130), (4, false, 134), (4,
   false, 136), (4, true, 3), (4, true, 4), (2, true, 18), (2, false, 19), (2, true, 22), (2, true, 24), (2,
   true, 33), (2, false, 34)],
  [(4, true, 47), (2, true, 54), (4, true, 76), (2, false, 79), (2, false, 100), (8, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_592 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (6, false, 5), (4, false, 6), (1, false, 15), (2, false, 26), (2, false, 41), (2, false, 42),
   (2, false, 46), (1, false, 67), (4, false, 109), (2, false, 113), (2, false, 121), (6, false, 130), (4, false,
   131), (2, false, 132)],
  [(2, false, 133), (4, false, 134), (2, false, 136), (2, true, 3), (2, true, 4), (2, true, 22), (2, true, 24),
   (2, true, 49), (2, false, 52), (2, true, 76), (2, false, 100), (2, true, 102), (6, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_593 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (18, false, 5), (12, false, 6), (4, false, 26), (6, false, 38), (6, false, 41), (4, false, 42),
   (2, false, 51), (4, false, 56), (6, false, 67), (3, false, 69), (6, false, 92), (2, false, 99), (4, false,
   109), (2, false, 121)],
  [(6, false, 130), (6, false, 131), (4, false, 132), (4, false, 133), (4, false, 134), (2, false, 143), (6,
   true, 3), (6, true, 4), (6, true, 18), (4, true, 22), (6, true, 24), (6, true, 33), (2, false, 44), (2, true,
   53), (2, false, 54)],
  [(6, true, 76), (12, false, 79), (2, false, 96), (2, false, 97), (2, false, 101), (2, true, 102), (6, false,
   117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_594 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (10, false, 5), (4, false, 6), (1, false, 10), (1, false, 15), (2, false, 26), (2, false, 28),
   (2, false, 41), (2, false, 42), (4, false, 43), (4, false, 56), (3, false, 67), (8, false, 109), (4, false,
   118), (4, false, 119)],
  [(4, false, 128), (2, false, 130), (2, false, 133), (4, false, 140), (4, false, 141), (4, false, 142), (2,
   false, 143), (4, true, 3), (4, true, 4), (4, true, 19), (2, true, 22), (2, true, 24), (4, true, 34), (4, true,
   47), (4, true, 52)],
  [(2, true, 54), (4, true, 76), (6, false, 79), (6, false, 88), (2, true, 89), (6, false, 100), (4, true, 101),
   (4, true, 102), (8, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_595 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (18, false, 5), (6, false, 6), (2, false, 25), (4, false, 26), (2, false, 27), (2, false, 28),
   (6, false, 42), (6, false, 43), (6, false, 56), (6, false, 64), (6, false, 67), (3, false, 69), (12, false,
   109), (6, false, 118)],
  [(6, false, 119), (6, false, 128), (6, false, 140), (6, false, 141), (6, false, 142), (4, false, 143), (6,
   true, 3), (6, true, 4), (6, true, 19), (2, true, 22), (6, true, 34), (6, true, 49), (6, true, 52), (2, true,
   54), (6, true, 76)],
  [(12, false, 79), (12, false, 88), (12, false, 100), (6, true, 101), (6, true, 102), (12, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_596 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (18, false, 5), (6, false, 6), (1, false, 10), (1, false, 15), (2, false, 26), (2, false, 38),
   (4, false, 41), (4, false, 42), (6, false, 56), (6, false, 67), (1, false, 69), (6, false, 92), (10, false,
   109), (6, false, 118)],
  [(6, false, 119), (6, false, 128), (2, false, 133), (6, false, 140), (4, false, 141), (4, false, 143), (6,
   true, 3), (6, true, 4), (2, true, 18), (4, true, 19), (2, true, 22), (2, true, 24), (2, true, 33), (4, true,
   34), (6, true, 52)],
  [(6, true, 76), (14, false, 79), (8, false, 88), (2, true, 89), (6, true, 97), (8, false, 100), (6, true, 101),
   (6, true, 102), (10, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_597 : List (List (Nat × Bool × Nat)) := [
  [(3, false, 2), (3, false, 6), (1, false, 26), (1, false, 28), (3, false, 41), (3, false, 46), (1, false, 130),
   (1, false, 132), (1, false, 134), (3, true, 4), (1, true, 22), (3, true, 24), (3, true, 47), (1, true, 54),
   (1, true, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_598 : List (List (Nat × Bool × Nat)) := [
  [(3, false, 2), (3, false, 6), (1, false, 26), (1, false, 38), (1, false, 41), (4, false, 46), (1, false, 51),
   (1, false, 110), (2, false, 114), (1, false, 142), (1, true, 4), (1, true, 22), (1, true, 24), (3, true, 49),
   (1, false, 79)],
  [(2, false, 101), (1, false, 102), (1, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_599 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (18, false, 5), (12, false, 6), (4, false, 26), (6, false, 38), (4, false, 41), (4, false, 51),
   (2, false, 65), (6, false, 67), (3, false, 69), (6, false, 92), (4, false, 110), (14, false, 125), (18, false,
   126), (4, false, 128)],
  [(2, false, 139), (6, true, 3), (6, true, 4), (6, true, 18), (4, true, 22), (4, true, 24), (6, true, 33), (4,
   false, 44), (6, true, 53), (6, true, 54), (6, true, 79), (8, false, 96), (4, false, 97), (8, false, 101), (4,
   false, 102)],
  [(18, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_600 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (1, false, 5), (4, false, 6), (1, false, 26), (3, false, 41), (1, false, 42), (2, false, 43),
   (2, false, 46), (1, false, 61), (1, false, 67), (1, false, 86), (2, false, 128), (1, false, 130), (1, false,
   132), (1, false, 135)],
  [(1, false, 3), (4, true, 4), (1, false, 18), (1, true, 19), (1, true, 22), (3, true, 24), (1, false, 33), (1,
   true, 34), (4, true, 47), (1, false, 52), (1, true, 54), (1, false, 76), (1, false, 79), (1, true, 88), (1,
   true, 89)],
  [(1, true, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_601 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (1, false, 5), (4, false, 6), (1, false, 26), (1, false, 28), (1, false, 41), (1, false, 42),
   (4, false, 46), (1, false, 67), (1, false, 86), (2, false, 110), (2, false, 114), (2, false, 128), (1, false,
   131), (1, false, 132)],
  [(1, false, 133), (1, false, 3), (2, true, 4), (1, false, 18), (1, true, 19), (1, true, 22), (1, true, 24), (1,
   false, 33), (1, true, 34), (4, true, 49), (1, false, 52), (1, true, 54), (1, false, 76), (1, false, 79), (1,
   true, 88)],
  [(1, true, 89), (1, true, 100), (2, false, 101), (2, false, 102), (2, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_602 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (18, false, 5), (12, false, 6), (4, false, 26), (4, false, 27), (6, false, 38), (4, false, 41),
   (4, false, 51), (2, false, 65), (6, false, 67), (3, false, 69), (6, false, 92), (4, false, 110), (4, false,
   128), (6, true, 3)],
  [(6, true, 4), (6, true, 18), (4, true, 22), (4, true, 24), (6, true, 33), (4, false, 44), (6, true, 53), (6,
   true, 54), (12, false, 79), (8, false, 96), (4, false, 97), (8, false, 101), (4, false, 102), (8, false,
   120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_603 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (1, false, 5), (4, false, 6), (1, false, 26), (1, false, 38), (5, false, 41), (1, false, 42),
   (1, false, 43), (4, false, 46), (1, false, 51), (2, false, 56), (1, false, 61), (1, false, 69), (1, false,
   87), (1, false, 107)],
  [(1, false, 109), (3, false, 112), (1, false, 116), (3, false, 118), (2, false, 119), (2, false, 124), (1,
   false, 130), (2, false, 132), (1, false, 133), (2, false, 134), (1, false, 135), (2, true, 3), (4, true, 4),
   (2, true, 18), (1, false, 19)],
  [(1, true, 22), (2, true, 24), (2, true, 33), (1, false, 34), (4, true, 47), (1, false, 79), (1, true, 100),
   (1, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_604 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (1, false, 5), (4, false, 6), (1, false, 26), (1, false, 38), (2, false, 41), (1, false, 42),
   (5, false, 46), (1, false, 51), (2, false, 56), (1, false, 69), (1, false, 87), (1, false, 109), (1, false,
   114), (1, false, 116)],
  [(1, false, 124), (1, false, 130), (1, false, 131), (2, false, 132), (2, false, 133), (2, false, 134), (2,
   true, 3), (1, true, 4), (2, true, 18), (1, false, 19), (1, true, 22), (2, true, 24), (2, true, 33), (1, false,
   34), (4, true, 49)],
  [(1, false, 54), (1, true, 76), (1, false, 79), (1, true, 100), (1, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_605 : List (List (Nat × Bool × Nat)) := [
  [(10, false, 2), (13, false, 5), (4, false, 6), (1, false, 26), (1, false, 27), (3, false, 38), (2, false, 41),
   (2, false, 51), (1, false, 56), (7, false, 67), (1, false, 87), (10, false, 92), (2, false, 99), (1, false,
   116), (1, false, 131)],
  [(1, false, 132), (1, false, 133), (1, false, 134), (4, true, 4), (2, true, 19), (1, true, 22), (2, true, 24),
   (2, true, 34), (2, false, 44), (2, true, 53), (1, true, 54), (14, false, 79), (2, false, 96), (2, false, 97),
   (1, true, 100)],
  [(2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_606 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (1, false, 5), (4, false, 6), (1, false, 26), (1, false, 27), (5, false, 41), (1, false, 42),
   (4, false, 46), (1, false, 69), (1, false, 86), (1, false, 107), (1, false, 108), (2, false, 112), (3, false,
   118), (2, false, 119)],
  [(2, false, 127), (2, false, 128), (1, false, 141), (1, false, 143), (1, true, 3), (4, true, 4), (1, true, 18),
   (1, false, 19), (1, true, 22), (3, true, 24), (1, true, 33), (1, false, 34), (4, true, 47), (1, false, 54),
   (2, false, 79)],
  [(1, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_607 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (1, false, 5), (4, false, 6), (1, false, 26), (1, false, 27), (2, false, 38), (2, false, 41),
   (1, false, 42), (5, false, 46), (1, false, 51), (1, false, 67), (1, false, 86), (1, false, 114), (1, false,
   3), (3, true, 4)],
  [(1, false, 18), (1, true, 19), (1, true, 22), (2, true, 24), (1, false, 33), (1, true, 34), (4, true, 49), (1,
   false, 54), (3, false, 79), (1, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_608 : List (List (Nat × Bool × Nat)) := [
  [(3, false, 2), (7, false, 5), (4, false, 6), (1, false, 26), (1, false, 27), (1, false, 38), (2, false, 41),
   (1, false, 42), (1, false, 51), (3, false, 67), (1, false, 69), (1, false, 86), (3, false, 92), (1, false,
   99), (1, false, 119)],
  [(1, false, 128), (1, true, 3), (3, true, 4), (1, true, 18), (1, true, 19), (1, true, 22), (2, true, 24), (1,
   true, 33), (1, true, 34), (1, false, 44), (2, true, 53), (2, true, 54), (6, false, 79), (2, false, 96), (1,
   false, 97)],
  [(1, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_609 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (6, false, 5), (6, false, 6), (1, false, 15), (2, false, 26), (6, false, 41), (6, false, 46),
   (2, false, 61), (2, false, 69), (6, false, 77), (6, false, 78), (2, false, 109), (2, false, 124), (2, false,
   126), (2, false, 127)],
  [(2, false, 128), (2, false, 132), (2, false, 134), (6, true, 3), (6, true, 4), (4, true, 18), (2, true, 19),
   (2, true, 22), (4, true, 24), (4, true, 33), (2, true, 34), (6, true, 47), (2, false, 52), (6, true, 53), (6,
   true, 54)],
  [(2, true, 102), (2, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_610 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (6, false, 5), (4, false, 6), (1, false, 10), (2, false, 26), (2, false, 41), (2, false, 42),
   (8, false, 46), (1, false, 69), (4, false, 77), (4, false, 78), (4, false, 109), (2, false, 113), (4, false,
   124), (4, false, 130)],
  [(2, false, 133), (4, false, 134), (2, false, 143), (2, false, 144), (4, true, 3), (4, true, 4), (2, true, 18),
   (2, true, 19), (2, true, 22), (2, true, 24), (2, true, 33), (2, true, 34), (4, true, 49), (4, true, 53), (4,
   true, 54)],
  [(2, false, 100), (2, true, 102), (4, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_611 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (5, false, 5), (2, false, 6), (1, false, 26), (1, false, 41), (1, false, 42), (1, false, 56),
   (1, false, 67), (1, false, 69), (2, false, 78), (2, false, 109), (1, false, 113), (2, false, 124), (2, false,
   130), (1, false, 132)],
  [(1, false, 133), (2, false, 134), (1, false, 143), (2, true, 3), (2, true, 4), (2, true, 18), (1, true, 19),
   (1, true, 22), (1, true, 24), (2, true, 33), (1, true, 34), (2, true, 53), (2, true, 54), (1, false, 100), (1,
   true, 102)],
  [(2, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_612 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (6, false, 5), (6, false, 6), (2, false, 15), (2, false, 26), (2, false, 30), (6, false, 41),
   (6, false, 46), (1, false, 69), (6, false, 77), (6, false, 78), (4, false, 109), (2, false, 143), (6, true,
   3), (6, true, 4)],
  [(2, true, 18), (4, true, 19), (2, true, 22), (2, true, 24), (2, true, 33), (4, true, 34), (6, true, 47), (6,
   true, 53), (6, true, 54), (4, false, 88), (4, false, 100), (2, true, 102), (4, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_613 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (6, false, 5), (6, false, 6), (1, false, 10), (2, false, 26), (4, false, 41), (4, false, 42),
   (12, false, 46), (2, false, 56), (2, false, 69), (6, false, 77), (6, false, 78), (4, false, 109), (2, false,
   131), (2, false, 133)],
  [(2, false, 143), (6, true, 3), (6, true, 4), (4, true, 18), (4, true, 19), (2, true, 22), (2, true, 24), (4,
   true, 33), (4, true, 34), (6, true, 49), (2, true, 52), (6, true, 53), (6, true, 54), (2, true, 76), (2,
   false, 88)],
  [(2, true, 89), (2, false, 100), (2, true, 102), (4, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_614 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (12, false, 5), (6, false, 6), (2, false, 26), (2, false, 27), (4, false, 41), (4, false, 42),
   (4, false, 56), (3, false, 67), (3, false, 69), (6, false, 78), (4, false, 109), (2, false, 126), (2, false,
   127), (2, false, 128)],
  [(2, false, 143), (6, true, 3), (6, true, 4), (6, true, 18), (4, true, 19), (2, true, 22), (2, true, 24), (6,
   true, 33), (4, true, 34), (4, true, 52), (6, true, 53), (6, true, 54), (4, true, 76), (4, false, 88), (4,
   false, 100)],
  [(2, true, 102), (4, false, 117)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_615 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (6, false, 5), (6, false, 6), (2, false, 26), (6, false, 30), (6, false, 41), (6, false, 46),
   (3, false, 69), (6, false, 77), (6, false, 78), (2, false, 143), (6, true, 3), (6, true, 4), (6, true, 18),
   (2, true, 22)],
  [(6, true, 24), (6, true, 33), (6, true, 47), (6, true, 53), (6, true, 54), (2, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_616 : List (List (Nat × Bool × Nat)) := [
  [(7, false, 2), (7, false, 5), (4, false, 6), (1, false, 15), (1, false, 26), (1, false, 36), (2, false, 41),
   (1, false, 42), (8, false, 46), (1, false, 51), (3, false, 67), (6, false, 78), (1, false, 87), (1, false,
   106), (1, false, 109)],
  [(1, false, 114), (1, false, 116), (2, false, 132), (3, false, 133), (2, false, 134), (1, false, 135), (2,
   true, 3), (7, true, 4), (5, true, 19), (1, true, 22), (2, true, 24), (5, true, 34), (7, true, 49), (2, false,
   52), (6, true, 53)],
  [(6, true, 54), (1, false, 76), (1, true, 100), (1, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_617 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 2), (2, false, 5), (1, false, 67), (2, false, 78), (2, true, 4), (2, true, 19), (2, true, 34), (2,
   true, 53), (2, true, 54)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_618 : List (List (Nat × Bool × Nat)) := [
  [(7, false, 2), (7, false, 5), (4, false, 6), (1, false, 26), (1, false, 27), (1, false, 36), (2, false, 41),
   (1, false, 42), (8, false, 46), (1, false, 51), (3, false, 67), (1, false, 69), (6, false, 78), (1, false,
   86), (1, false, 114)],
  [(1, false, 126), (1, false, 127), (1, true, 3), (7, true, 4), (1, true, 18), (5, true, 19), (1, true, 22), (2,
   true, 24), (1, true, 33), (5, true, 34), (7, true, 49), (6, true, 53), (6, true, 54), (1, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_619 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (1, false, 5), (4, false, 6), (1, false, 26), (1, false, 28), (3, false, 41), (1, false, 42),
   (2, false, 43), (2, false, 46), (5, false, 56), (1, false, 61), (1, false, 67), (4, false, 74), (5, false,
   75), (4, false, 85)],
  [(1, false, 87), (6, false, 125), (6, false, 126), (2, false, 128), (1, false, 129), (1, false, 130), (1,
   false, 132), (1, false, 134), (4, false, 138), (4, false, 139), (3, false, 144), (4, true, 3), (4, true, 4),
   (4, true, 18), (1, true, 19)],
  [(1, true, 22), (3, true, 24), (4, true, 33), (1, true, 34), (4, true, 47), (4, true, 52), (1, true, 54), (4,
   true, 79), (1, true, 100), (4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_620 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 2), (2, false, 5), (8, false, 6), (2, false, 26), (2, false, 27), (2, false, 38), (4, false, 41),
   (2, false, 42), (10, false, 46), (2, false, 51), (8, false, 56), (1, false, 67), (1, false, 69), (8, false,
   74), (8, false, 75)],
  [(6, false, 85), (2, false, 87), (2, false, 114), (8, true, 3), (4, true, 4), (8, true, 18), (2, true, 22), (4,
   true, 24), (8, true, 33), (8, true, 49), (8, true, 52), (2, false, 54), (4, false, 79), (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_621 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (10, false, 5), (6, false, 6), (2, false, 26), (2, false, 27), (2, false, 38), (2, false, 41),
   (2, false, 51), (2, false, 56), (4, false, 67), (1, false, 69), (4, false, 74), (2, false, 75), (2, false,
   85), (4, false, 92)],
  [(2, false, 110), (2, false, 128), (4, true, 3), (4, true, 4), (4, true, 18), (2, true, 19), (2, true, 22), (2,
   true, 24), (4, true, 33), (2, true, 34), (2, false, 44), (4, true, 52), (4, true, 53), (2, true, 54), (8,
   false, 79)],
  [(4, false, 96), (2, false, 97), (4, false, 101), (2, false, 102), (4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_622 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (1, false, 5), (4, false, 6), (1, false, 26), (1, false, 27), (1, false, 28), (1, false, 38),
   (3, false, 41), (1, false, 42), (2, false, 43), (2, false, 46), (1, false, 67), (1, false, 86), (7, false,
   125), (7, false, 126)],
  [(3, false, 128), (4, false, 138), (4, false, 139), (3, false, 144), (1, false, 3), (4, true, 4), (1, false,
   18), (1, true, 19), (1, true, 22), (3, true, 24), (1, false, 33), (1, true, 34), (4, true, 47), (1, true, 54),
   (4, true, 79)],
  [(4, false, 120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_623 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (1, false, 5), (4, false, 6), (1, false, 26), (1, false, 27), (1, false, 38), (2, false, 41),
   (1, false, 42), (5, false, 46), (1, false, 51), (1, false, 67), (1, false, 86), (1, false, 114), (1, false,
   3), (3, true, 4)],
  [(1, false, 18), (1, true, 19), (1, true, 22), (2, true, 24), (1, false, 33), (1, true, 34), (4, true, 49), (1,
   false, 54), (2, false, 79), (1, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_624 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (18, false, 5), (12, false, 6), (1, false, 17), (4, false, 26), (4, false, 38), (4, false, 41),
   (4, false, 51), (5, false, 67), (3, false, 69), (6, false, 92), (4, false, 110), (2, false, 128), (4, false,
   139), (6, true, 3)],
  [(6, true, 4), (6, true, 18), (4, true, 22), (4, true, 24), (6, true, 33), (4, false, 44), (6, true, 53), (6,
   true, 54), (10, false, 79), (8, false, 96), (4, false, 97), (8, false, 101), (4, false, 102), (8, false,
   120)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_625 : List (List (Nat × Bool × Nat)) := [
  [(7, false, 2), (1, false, 5), (7, false, 6), (2, false, 26), (2, false, 27), (1, false, 38), (8, false, 41),
   (1, false, 42), (7, false, 46), (6, false, 56), (1, false, 69), (7, false, 74), (6, false, 75), (5, false,
   85), (1, false, 87)],
  [(2, false, 107), (2, false, 108), (2, false, 112), (4, false, 118), (2, false, 119), (4, false, 127), (4,
   false, 128), (2, false, 141), (1, false, 143), (7, true, 3), (7, true, 4), (7, true, 18), (1, false, 19), (2,
   true, 22), (6, true, 24)],
  [(7, true, 33), (1, false, 34), (7, true, 47), (7, true, 52), (1, false, 54), (4, false, 79), (2, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_626 : List (List (Nat × Bool × Nat)) := [
  [(16, false, 2), (4, false, 5), (16, false, 6), (1, false, 15), (4, false, 26), (4, false, 27), (6, false, 38),
   (8, false, 41), (4, false, 42), (20, false, 46), (4, false, 51), (16, false, 56), (3, false, 67), (16, false,
   74), (18, false, 75)],
  [(14, false, 85), (4, false, 87), (4, false, 114), (4, false, 127), (16, true, 3), (10, true, 4), (14, true,
   18), (2, true, 19), (4, true, 22), (8, true, 24), (14, true, 33), (2, true, 34), (16, true, 49), (16, true,
   52), (4, false, 54)],
  [(10, false, 79), (4, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_627 : List (List (Nat × Bool × Nat)) := [
  [(8, false, 2), (16, false, 5), (8, false, 6), (2, false, 26), (2, false, 27), (4, false, 38), (4, false, 41),
   (2, false, 42), (2, false, 51), (8, false, 56), (8, false, 67), (1, false, 69), (8, false, 74), (8, false,
   75), (6, false, 85)],
  [(2, false, 87), (8, false, 92), (2, false, 99), (2, false, 119), (2, false, 128), (8, true, 3), (8, true, 4),
   (8, true, 18), (4, true, 19), (2, true, 22), (4, true, 24), (8, true, 33), (4, true, 34), (2, false, 44), (8,
   true, 52)],
  [(4, true, 53), (2, true, 54), (16, false, 79), (4, false, 96), (2, false, 97), (2, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_628 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (1, false, 5), (4, false, 6), (1, false, 26), (1, false, 27), (5, false, 41), (1, false, 42),
   (4, false, 46), (1, false, 69), (1, false, 86), (1, false, 107), (1, false, 108), (2, false, 112), (3, false,
   118), (2, false, 119)],
  [(2, false, 127), (2, false, 128), (1, true, 3), (4, true, 4), (1, true, 18), (1, false, 19), (1, true, 22),
   (3, true, 24), (1, true, 33), (1, false, 34), (4, true, 47), (2, false, 79), (1, true, 102)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_629 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (1, false, 5), (4, false, 6), (1, false, 26), (1, false, 27), (2, false, 38), (2, false, 41),
   (1, false, 42), (5, false, 46), (1, false, 51), (1, false, 67), (1, false, 86), (1, false, 114), (1, false,
   127), (1, false, 3)],
  [(3, true, 4), (1, false, 18), (1, true, 19), (1, true, 22), (2, true, 24), (1, false, 33), (1, true, 34), (4,
   true, 49), (1, false, 54), (3, false, 79), (1, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_630 : List (List (Nat × Bool × Nat)) := [
  [(2, false, 2), (5, false, 5), (4, false, 6), (1, false, 26), (1, false, 27), (1, false, 38), (2, false, 41),
   (1, false, 42), (1, false, 51), (2, false, 67), (1, false, 69), (1, false, 86), (2, false, 92), (1, false,
   107), (1, false, 126)],
  [(1, false, 128), (1, true, 3), (2, true, 4), (1, true, 18), (1, true, 22), (2, true, 24), (1, true, 33), (1,
   false, 44), (1, true, 53), (4, false, 79), (1, false, 96), (1, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_631 : List (List (Nat × Bool × Nat)) := [
  [(9, false, 2), (6, false, 5), (6, false, 6), (2, false, 26), (2, false, 28), (4, false, 30), (9, false, 41),
   (9, false, 46), (3, false, 56), (2, false, 61), (3, false, 69), (3, false, 74), (3, false, 75), (9, false,
   77), (9, false, 78)],
  [(3, false, 85), (2, false, 129), (2, false, 130), (2, false, 132), (2, false, 134), (9, true, 3), (9, true,
   4), (9, true, 18), (3, true, 19), (2, true, 22), (6, true, 24), (9, true, 33), (3, true, 34), (9, true, 47),
   (1, true, 52)],
  [(9, true, 53), (9, true, 54), (2, true, 100)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_632 : List (List (Nat × Bool × Nat)) := [
  [(7, false, 2), (7, false, 5), (4, false, 6), (1, false, 26), (1, false, 27), (1, false, 36), (2, false, 41),
   (1, false, 42), (8, false, 46), (1, false, 51), (6, false, 56), (1, false, 58), (1, false, 61), (3, false,
   67), (1, false, 69)],
  [(7, false, 74), (6, false, 75), (6, false, 78), (5, false, 85), (1, false, 87), (1, false, 114), (1, false,
   126), (1, false, 127), (7, true, 3), (7, true, 4), (7, true, 18), (5, true, 19), (1, true, 22), (2, true, 24),
   (7, true, 33)],
  [(5, true, 34), (7, true, 49), (6, true, 52), (6, true, 53), (5, true, 54), (1, false, 101)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_633 : List (List (Nat × Bool × Nat)) := [
  [(1, false, 2), (2, false, 5), (2, false, 56), (1, false, 67), (2, false, 74), (2, false, 75), (2, false, 78),
   (2, false, 85), (2, true, 3), (2, true, 4), (2, true, 18), (2, true, 19), (2, true, 33), (2, true, 34), (2,
   true, 52)],
  [(2, true, 53), (2, true, 54)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_634 : List (List (Nat × Bool × Nat)) := [
  [(6, false, 2), (6, false, 5), (6, false, 6), (2, false, 26), (6, false, 30), (6, false, 41), (6, false, 46),
   (3, false, 69), (6, false, 77), (6, false, 78), (6, true, 3), (6, true, 4), (6, true, 18), (2, true, 22), (6,
   true, 24)],
  [(6, true, 33), (6, true, 47), (6, true, 53), (6, true, 54)]
]
/-- Case-2b precomputed Farkas certificate. -/
def c2Cert_635 : List (List (Nat × Bool × Nat)) := [
  [(4, false, 2), (1, false, 5), (4, false, 6), (1, false, 26), (1, false, 38), (2, false, 41), (1, false, 42),
   (8, false, 46), (1, false, 51), (1, false, 61), (1, false, 69), (2, false, 77), (3, false, 78), (1, false,
   86), (1, false, 114)],
  [(1, false, 130), (1, false, 132), (1, true, 3), (4, true, 4), (1, true, 18), (2, true, 19), (1, true, 22), (2,
   true, 24), (1, true, 33), (2, true, 34), (4, true, 49), (1, false, 52), (3, true, 53), (3, true, 54), (1,
   true, 88)],
  [(1, true, 89), (1, true, 100), (1, false, 101)]
]

end PNP.BEGY19RepairedNextFarkasCase2CertsC
