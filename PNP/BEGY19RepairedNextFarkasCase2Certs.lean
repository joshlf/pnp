/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BEGY19RepairedNextFarkasCase2CertsA
import PNP.BEGY19RepairedNextFarkasCase2CertsB
import PNP.BEGY19RepairedNextFarkasCase2CertsC
import PNP.BEGY19RepairedNextFarkasCase2CertsChkA
import PNP.BEGY19RepairedNextFarkasCase2CertsChkB
import PNP.BEGY19RepairedNextFarkasCase2CertsChkC

/-!
# Case-2b (`w* > 2m`) Certificate Verification Checks (BEGY '19 §4)

Kernel-checked `rfl` verification lemmas `c2Chk_0..647` and monotonicity helper `c2_mono_sk`.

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

/-- Short alias for `boolContra` keeping Farkas reflection terms compact. -/
abbrev bC {P : Prop} {a b : Bool} (h : a = b) (hd : (a == b) = false := by rfl) : P :=
  boolContra h hd

/-- Short alias for `natContra` keeping Farkas reflection terms compact. -/
abbrev nC {P : Prop} {a b : Nat} (h : a = b) (hd : Nat.beq a b = false := by rfl) : P :=
  natContra h hd

/-- Transfer non-empty skip indicator from inner epochs to all epochs up to `n`. -/
theorem c2_mono_sk (u1 e11 e12 f11 f12 u2 e21 e22 f21 f22 : Nat)
    (hu : u1 ≤ u2) (he1 : e11 ≤ e21) (he2 : e12 ≤ e22)
    (hf1 : f11 ≤ f21) (hf2 : f12 ≤ f22)
    (hpos : 1 ≤ u1 + e11 + e12 + f11 + f12) :
    1 ≤ u2 + e21 + e22 + f21 + f22 := by omega

/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_486 :
    checkCert tblC2 (enC2 ⟨false, 0, true, true, true, true, true, true, true, 0⟩) c2Cert_409 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_487 :
    checkCert tblC2 (enC2 ⟨false, 0, true, true, true, true, true, true, false, 1⟩) c2Cert_407 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_488 :
    checkCert tblC2 (enC2 ⟨false, 0, true, true, true, true, true, true, false, 2⟩) c2Cert_426 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_489 :
    checkCert tblC2 (enC2 ⟨false, 0, true, true, true, true, true, false, true, 0⟩) c2Cert_425 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_490 :
    checkCert tblC2 (enC2 ⟨false, 0, true, true, true, true, true, false, false, 1⟩) c2Cert_423 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_491 :
    checkCert tblC2 (enC2 ⟨false, 0, true, true, true, true, true, false, false, 2⟩) c2Cert_424 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_492 :
    checkCert tblC2 (enC2 ⟨false, 0, true, true, false, true, true, true, true, 0⟩) c2Cert_422 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_493 :
    checkCert tblC2 (enC2 ⟨false, 0, true, true, false, true, true, true, false, 1⟩) c2Cert_420 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_494 :
    checkCert tblC2 (enC2 ⟨false, 0, true, true, false, true, true, true, false, 2⟩) c2Cert_421 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_495 :
    checkCert tblC2 (enC2 ⟨false, 0, true, true, false, true, true, false, true, 0⟩) c2Cert_419 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_496 :
    checkCert tblC2 (enC2 ⟨false, 0, true, true, false, true, true, false, false, 1⟩) c2Cert_417 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_497 :
    checkCert tblC2 (enC2 ⟨false, 0, true, true, false, true, true, false, false, 2⟩) c2Cert_418 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_498 :
    checkCert tblC2 (enC2 ⟨false, 0, true, true, false, true, false, true, true, 0⟩) c2Cert_416 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_499 :
    checkCert tblC2 (enC2 ⟨false, 0, true, true, false, true, false, true, false, 1⟩) c2Cert_414 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_500 :
    checkCert tblC2 (enC2 ⟨false, 0, true, true, false, true, false, true, false, 2⟩) c2Cert_415 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_501 :
    checkCert tblC2 (enC2 ⟨false, 0, true, true, false, true, false, false, true, 0⟩) c2Cert_413 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_502 :
    checkCert tblC2 (enC2 ⟨false, 0, true, true, false, true, false, false, false, 1⟩) c2Cert_411 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_503 :
    checkCert tblC2 (enC2 ⟨false, 0, true, true, false, true, false, false, false, 2⟩) c2Cert_412 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_504 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, true, true, true, true, true, 0⟩) c2Cert_409 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_505 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, true, true, true, true, false, 1⟩) c2Cert_407 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_506 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, true, true, true, true, false, 2⟩) c2Cert_410 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_507 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, true, true, true, false, true, 0⟩) c2Cert_409 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_508 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, true, true, true, false, false, 1⟩) c2Cert_407 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_509 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, true, true, true, false, false, 2⟩) c2Cert_408 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_510 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, true, false, true, true, true, 0⟩) c2Cert_406 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_511 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, true, false, true, true, false, 1⟩) c2Cert_404 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_512 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, true, false, true, true, false, 2⟩) c2Cert_405 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_513 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, true, false, true, false, true, 0⟩) c2Cert_403 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_514 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, true, false, true, false, false, 1⟩) c2Cert_401 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_515 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, true, false, true, false, false, 2⟩) c2Cert_402 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_516 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, false, true, true, true, true, 0⟩) c2Cert_400 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_517 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, false, true, true, true, false, 1⟩) c2Cert_398 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_518 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, false, true, true, true, false, 2⟩) c2Cert_399 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_519 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, false, true, true, false, true, 0⟩) c2Cert_397 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_520 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, false, true, true, false, false, 1⟩) c2Cert_395 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_521 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, false, true, true, false, false, 2⟩) c2Cert_396 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_522 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, false, true, false, true, true, 0⟩) c2Cert_394 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_523 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, false, true, false, true, false, 1⟩) c2Cert_392 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_524 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, false, true, false, true, false, 2⟩) c2Cert_393 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_525 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, false, true, false, false, true, 0⟩) c2Cert_391 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_526 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, false, true, false, false, false, 1⟩) c2Cert_389 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_527 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, false, true, false, false, false, 2⟩) c2Cert_390 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_528 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, false, false, true, true, true, 0⟩) c2Cert_388 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_529 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, false, false, true, true, false, 1⟩) c2Cert_386 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_530 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, false, false, true, true, false, 2⟩) c2Cert_387 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_531 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, false, false, true, false, true, 0⟩) c2Cert_385 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_532 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, false, false, true, false, false, 1⟩) c2Cert_383 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_533 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, false, false, true, false, false, 2⟩) c2Cert_384 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_534 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, false, false, false, true, true, 0⟩) c2Cert_382 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_535 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, false, false, false, true, false, 1⟩) c2Cert_380 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_536 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, false, false, false, true, false, 2⟩) c2Cert_381 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_537 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, false, false, false, false, true, 0⟩) c2Cert_379 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_538 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, false, false, false, false, false, 1⟩) c2Cert_377 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_539 :
    checkCert tblC2 (enC2 ⟨false, 0, true, false, false, false, false, false, false, 2⟩) c2Cert_378 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_540 :
    checkCert tblC2 (enC2 ⟨false, 1, true, true, true, true, true, true, true, 0⟩) c2Cert_511 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_541 :
    checkCert tblC2 (enC2 ⟨false, 1, true, true, true, true, true, true, false, 1⟩) c2Cert_529 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_542 :
    checkCert tblC2 (enC2 ⟨false, 1, true, true, true, true, true, true, false, 2⟩) c2Cert_530 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_543 :
    checkCert tblC2 (enC2 ⟨false, 1, true, true, true, true, true, false, true, 0⟩) c2Cert_528 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_544 :
    checkCert tblC2 (enC2 ⟨false, 1, true, true, true, true, true, false, false, 1⟩) c2Cert_526 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_545 :
    checkCert tblC2 (enC2 ⟨false, 1, true, true, true, true, true, false, false, 2⟩) c2Cert_527 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_546 :
    checkCert tblC2 (enC2 ⟨false, 1, true, true, false, true, true, true, true, 0⟩) c2Cert_525 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_547 :
    checkCert tblC2 (enC2 ⟨false, 1, true, true, false, true, true, true, false, 1⟩) c2Cert_523 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_548 :
    checkCert tblC2 (enC2 ⟨false, 1, true, true, false, true, true, true, false, 2⟩) c2Cert_524 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_549 :
    checkCert tblC2 (enC2 ⟨false, 1, true, true, false, true, true, false, true, 0⟩) c2Cert_522 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_550 :
    checkCert tblC2 (enC2 ⟨false, 1, true, true, false, true, true, false, false, 1⟩) c2Cert_520 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_551 :
    checkCert tblC2 (enC2 ⟨false, 1, true, true, false, true, true, false, false, 2⟩) c2Cert_521 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_552 :
    checkCert tblC2 (enC2 ⟨false, 1, true, true, false, true, false, true, true, 0⟩) c2Cert_519 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_553 :
    checkCert tblC2 (enC2 ⟨false, 1, true, true, false, true, false, true, false, 1⟩) c2Cert_517 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_554 :
    checkCert tblC2 (enC2 ⟨false, 1, true, true, false, true, false, true, false, 2⟩) c2Cert_518 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_555 :
    checkCert tblC2 (enC2 ⟨false, 1, true, true, false, true, false, false, true, 0⟩) c2Cert_516 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_556 :
    checkCert tblC2 (enC2 ⟨false, 1, true, true, false, true, false, false, false, 1⟩) c2Cert_514 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_557 :
    checkCert tblC2 (enC2 ⟨false, 1, true, true, false, true, false, false, false, 2⟩) c2Cert_515 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_558 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, true, true, true, true, true, 0⟩) c2Cert_511 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_559 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, true, true, true, true, false, 1⟩) c2Cert_512 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_560 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, true, true, true, true, false, 2⟩) c2Cert_513 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_561 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, true, true, true, false, true, 0⟩) c2Cert_511 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_562 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, true, true, true, false, false, 1⟩) c2Cert_509 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_563 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, true, true, true, false, false, 2⟩) c2Cert_510 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_564 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, true, false, true, true, true, 0⟩) c2Cert_508 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_565 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, true, false, true, true, false, 1⟩) c2Cert_506 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_566 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, true, false, true, true, false, 2⟩) c2Cert_507 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_567 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, true, false, true, false, true, 0⟩) c2Cert_505 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_568 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, true, false, true, false, false, 1⟩) c2Cert_503 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_569 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, true, false, true, false, false, 2⟩) c2Cert_504 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_570 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, false, true, true, true, true, 0⟩) c2Cert_502 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_571 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, false, true, true, true, false, 1⟩) c2Cert_500 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_572 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, false, true, true, true, false, 2⟩) c2Cert_501 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_573 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, false, true, true, false, true, 0⟩) c2Cert_499 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_574 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, false, true, true, false, false, 1⟩) c2Cert_497 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_575 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, false, true, true, false, false, 2⟩) c2Cert_498 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_576 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, false, true, false, true, true, 0⟩) c2Cert_496 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_577 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, false, true, false, true, false, 1⟩) c2Cert_494 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_578 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, false, true, false, true, false, 2⟩) c2Cert_495 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_579 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, false, true, false, false, true, 0⟩) c2Cert_493 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_580 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, false, true, false, false, false, 1⟩) c2Cert_491 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_581 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, false, true, false, false, false, 2⟩) c2Cert_492 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_582 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, false, false, true, true, true, 0⟩) c2Cert_490 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_583 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, false, false, true, true, false, 1⟩) c2Cert_488 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_584 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, false, false, true, true, false, 2⟩) c2Cert_489 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_585 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, false, false, true, false, true, 0⟩) c2Cert_487 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_586 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, false, false, true, false, false, 1⟩) c2Cert_485 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_587 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, false, false, true, false, false, 2⟩) c2Cert_486 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_588 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, false, false, false, true, true, 0⟩) c2Cert_484 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_589 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, false, false, false, true, false, 1⟩) c2Cert_482 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_590 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, false, false, false, true, false, 2⟩) c2Cert_483 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_591 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, false, false, false, false, true, 0⟩) c2Cert_481 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_592 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, false, false, false, false, false, 1⟩) c2Cert_479 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_593 :
    checkCert tblC2 (enC2 ⟨false, 1, true, false, false, false, false, false, false, 2⟩) c2Cert_480 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_594 :
    checkCert tblC2 (enC2 ⟨false, 2, true, true, true, true, true, true, true, 0⟩) c2Cert_617 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_595 :
    checkCert tblC2 (enC2 ⟨false, 2, true, true, true, true, true, true, false, 1⟩) c2Cert_634 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_596 :
    checkCert tblC2 (enC2 ⟨false, 2, true, true, true, true, true, true, false, 2⟩) c2Cert_635 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_597 :
    checkCert tblC2 (enC2 ⟨false, 2, true, true, true, true, true, false, true, 0⟩) c2Cert_633 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_598 :
    checkCert tblC2 (enC2 ⟨false, 2, true, true, true, true, true, false, false, 1⟩) c2Cert_631 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_599 :
    checkCert tblC2 (enC2 ⟨false, 2, true, true, true, true, true, false, false, 2⟩) c2Cert_632 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_600 :
    checkCert tblC2 (enC2 ⟨false, 2, true, true, false, true, true, true, true, 0⟩) c2Cert_630 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_601 :
    checkCert tblC2 (enC2 ⟨false, 2, true, true, false, true, true, true, false, 1⟩) c2Cert_628 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_602 :
    checkCert tblC2 (enC2 ⟨false, 2, true, true, false, true, true, true, false, 2⟩) c2Cert_629 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_603 :
    checkCert tblC2 (enC2 ⟨false, 2, true, true, false, true, true, false, true, 0⟩) c2Cert_627 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_604 :
    checkCert tblC2 (enC2 ⟨false, 2, true, true, false, true, true, false, false, 1⟩) c2Cert_625 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_605 :
    checkCert tblC2 (enC2 ⟨false, 2, true, true, false, true, true, false, false, 2⟩) c2Cert_626 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_606 :
    checkCert tblC2 (enC2 ⟨false, 2, true, true, false, true, false, true, true, 0⟩) c2Cert_624 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_607 :
    checkCert tblC2 (enC2 ⟨false, 2, true, true, false, true, false, true, false, 1⟩) c2Cert_622 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_608 :
    checkCert tblC2 (enC2 ⟨false, 2, true, true, false, true, false, true, false, 2⟩) c2Cert_623 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_609 :
    checkCert tblC2 (enC2 ⟨false, 2, true, true, false, true, false, false, true, 0⟩) c2Cert_621 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_610 :
    checkCert tblC2 (enC2 ⟨false, 2, true, true, false, true, false, false, false, 1⟩) c2Cert_619 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_611 :
    checkCert tblC2 (enC2 ⟨false, 2, true, true, false, true, false, false, false, 2⟩) c2Cert_620 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_612 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, true, true, true, true, true, 0⟩) c2Cert_617 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_613 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, true, true, true, true, false, 1⟩) c2Cert_615 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_614 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, true, true, true, true, false, 2⟩) c2Cert_618 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_615 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, true, true, true, false, true, 0⟩) c2Cert_617 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_616 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, true, true, true, false, false, 1⟩) c2Cert_615 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_617 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, true, true, true, false, false, 2⟩) c2Cert_616 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_618 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, true, false, true, true, true, 0⟩) c2Cert_614 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_619 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, true, false, true, true, false, 1⟩) c2Cert_612 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_620 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, true, false, true, true, false, 2⟩) c2Cert_613 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_621 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, true, false, true, false, true, 0⟩) c2Cert_611 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_622 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, true, false, true, false, false, 1⟩) c2Cert_609 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_623 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, true, false, true, false, false, 2⟩) c2Cert_610 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_624 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, false, true, true, true, true, 0⟩) c2Cert_608 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_625 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, false, true, true, true, false, 1⟩) c2Cert_606 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_626 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, false, true, true, true, false, 2⟩) c2Cert_607 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_627 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, false, true, true, false, true, 0⟩) c2Cert_605 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_628 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, false, true, true, false, false, 1⟩) c2Cert_603 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_629 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, false, true, true, false, false, 2⟩) c2Cert_604 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_630 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, false, true, false, true, true, 0⟩) c2Cert_602 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_631 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, false, true, false, true, false, 1⟩) c2Cert_600 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_632 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, false, true, false, true, false, 2⟩) c2Cert_601 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_633 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, false, true, false, false, true, 0⟩) c2Cert_599 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_634 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, false, true, false, false, false, 1⟩) c2Cert_597 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_635 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, false, true, false, false, false, 2⟩) c2Cert_598 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_636 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, false, false, true, true, true, 0⟩) c2Cert_596 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_637 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, false, false, true, true, false, 1⟩) c2Cert_594 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_638 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, false, false, true, true, false, 2⟩) c2Cert_595 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_639 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, false, false, true, false, true, 0⟩) c2Cert_593 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_640 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, false, false, true, false, false, 1⟩) c2Cert_591 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_641 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, false, false, true, false, false, 2⟩) c2Cert_592 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_642 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, false, false, false, true, true, 0⟩) c2Cert_590 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_643 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, false, false, false, true, false, 1⟩) c2Cert_588 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_644 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, false, false, false, true, false, 2⟩) c2Cert_589 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_645 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, false, false, false, false, true, 0⟩) c2Cert_587 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_646 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, false, false, false, false, false, 1⟩) c2Cert_585 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_647 :
    checkCert tblC2 (enC2 ⟨false, 2, true, false, false, false, false, false, false, 2⟩) c2Cert_586 = true := rfl

end PNP.BEGY19RepairedNextFarkasCase2Certs
