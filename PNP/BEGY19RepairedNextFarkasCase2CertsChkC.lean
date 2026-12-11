/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BEGY19RepairedNextFarkasCase2CertsA
import PNP.BEGY19RepairedNextFarkasCase2CertsB
import PNP.BEGY19RepairedNextFarkasCase2CertsC

/-!
# Case-2b Certificate Checks Part C (324..485) (BEGY '19 §4)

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
theorem c2Chk_324 :
    checkCert tblC2 (enC2 ⟨false, 0, false, true, true, true, true, true, true, 0⟩) c2Cert_359 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_325 :
    checkCert tblC2 (enC2 ⟨false, 0, false, true, true, true, true, true, false, 1⟩) c2Cert_375 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_326 :
    checkCert tblC2 (enC2 ⟨false, 0, false, true, true, true, true, true, false, 2⟩) c2Cert_376 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_327 :
    checkCert tblC2 (enC2 ⟨false, 0, false, true, true, true, true, false, true, 0⟩) c2Cert_374 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_328 :
    checkCert tblC2 (enC2 ⟨false, 0, false, true, true, true, true, false, false, 1⟩) c2Cert_372 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_329 :
    checkCert tblC2 (enC2 ⟨false, 0, false, true, true, true, true, false, false, 2⟩) c2Cert_373 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_330 :
    checkCert tblC2 (enC2 ⟨false, 0, false, true, false, true, true, true, true, 0⟩) c2Cert_371 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_331 :
    checkCert tblC2 (enC2 ⟨false, 0, false, true, false, true, true, true, false, 1⟩) c2Cert_369 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_332 :
    checkCert tblC2 (enC2 ⟨false, 0, false, true, false, true, true, true, false, 2⟩) c2Cert_370 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_333 :
    checkCert tblC2 (enC2 ⟨false, 0, false, true, false, true, true, false, true, 0⟩) c2Cert_368 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_334 :
    checkCert tblC2 (enC2 ⟨false, 0, false, true, false, true, true, false, false, 1⟩) c2Cert_366 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_335 :
    checkCert tblC2 (enC2 ⟨false, 0, false, true, false, true, true, false, false, 2⟩) c2Cert_367 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_336 :
    checkCert tblC2 (enC2 ⟨false, 0, false, true, false, true, false, true, true, 0⟩) c2Cert_365 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_337 :
    checkCert tblC2 (enC2 ⟨false, 0, false, true, false, true, false, true, false, 1⟩) c2Cert_363 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_338 :
    checkCert tblC2 (enC2 ⟨false, 0, false, true, false, true, false, true, false, 2⟩) c2Cert_364 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_339 :
    checkCert tblC2 (enC2 ⟨false, 0, false, true, false, true, false, false, true, 0⟩) c2Cert_362 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_340 :
    checkCert tblC2 (enC2 ⟨false, 0, false, true, false, true, false, false, false, 1⟩) c2Cert_360 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_341 :
    checkCert tblC2 (enC2 ⟨false, 0, false, true, false, true, false, false, false, 2⟩) c2Cert_361 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_342 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, true, true, true, true, true, 0⟩) c2Cert_359 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_343 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, true, true, true, true, false, 1⟩) c2Cert_357 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_344 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, true, true, true, true, false, 2⟩) c2Cert_358 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_345 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, true, true, true, false, true, 0⟩) c2Cert_356 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_346 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, true, true, true, false, false, 1⟩) c2Cert_354 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_347 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, true, true, true, false, false, 2⟩) c2Cert_355 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_348 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, true, false, true, true, true, 0⟩) c2Cert_353 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_349 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, true, false, true, true, false, 1⟩) c2Cert_351 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_350 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, true, false, true, true, false, 2⟩) c2Cert_352 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_351 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, true, false, true, false, true, 0⟩) c2Cert_350 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_352 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, true, false, true, false, false, 1⟩) c2Cert_348 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_353 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, true, false, true, false, false, 2⟩) c2Cert_349 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_354 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, false, true, true, true, true, 0⟩) c2Cert_347 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_355 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, false, true, true, true, false, 1⟩) c2Cert_345 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_356 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, false, true, true, true, false, 2⟩) c2Cert_346 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_357 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, false, true, true, false, true, 0⟩) c2Cert_344 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_358 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, false, true, true, false, false, 1⟩) c2Cert_342 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_359 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, false, true, true, false, false, 2⟩) c2Cert_343 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_360 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, false, true, false, true, true, 0⟩) c2Cert_341 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_361 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, false, true, false, true, false, 1⟩) c2Cert_339 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_362 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, false, true, false, true, false, 2⟩) c2Cert_340 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_363 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, false, true, false, false, true, 0⟩) c2Cert_338 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_364 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, false, true, false, false, false, 1⟩) c2Cert_336 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_365 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, false, true, false, false, false, 2⟩) c2Cert_337 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_366 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, false, false, true, true, true, 0⟩) c2Cert_335 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_367 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, false, false, true, true, false, 1⟩) c2Cert_333 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_368 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, false, false, true, true, false, 2⟩) c2Cert_334 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_369 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, false, false, true, false, true, 0⟩) c2Cert_332 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_370 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, false, false, true, false, false, 1⟩) c2Cert_330 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_371 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, false, false, true, false, false, 2⟩) c2Cert_331 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_372 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, false, false, false, true, true, 0⟩) c2Cert_329 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_373 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, false, false, false, true, false, 1⟩) c2Cert_327 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_374 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, false, false, false, true, false, 2⟩) c2Cert_328 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_375 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, false, false, false, false, true, 0⟩) c2Cert_326 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_376 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, false, false, false, false, false, 1⟩) c2Cert_324 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_377 :
    checkCert tblC2 (enC2 ⟨false, 0, false, false, false, false, false, false, false, 2⟩) c2Cert_325 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_378 :
    checkCert tblC2 (enC2 ⟨false, 1, false, true, true, true, true, true, true, 0⟩) c2Cert_462 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_379 :
    checkCert tblC2 (enC2 ⟨false, 1, false, true, true, true, true, true, false, 1⟩) c2Cert_477 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_380 :
    checkCert tblC2 (enC2 ⟨false, 1, false, true, true, true, true, true, false, 2⟩) c2Cert_478 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_381 :
    checkCert tblC2 (enC2 ⟨false, 1, false, true, true, true, true, false, true, 0⟩) c2Cert_476 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_382 :
    checkCert tblC2 (enC2 ⟨false, 1, false, true, true, true, true, false, false, 1⟩) c2Cert_474 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_383 :
    checkCert tblC2 (enC2 ⟨false, 1, false, true, true, true, true, false, false, 2⟩) c2Cert_475 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_384 :
    checkCert tblC2 (enC2 ⟨false, 1, false, true, false, true, true, true, true, 0⟩) c2Cert_450 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_385 :
    checkCert tblC2 (enC2 ⟨false, 1, false, true, false, true, true, true, false, 1⟩) c2Cert_472 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_386 :
    checkCert tblC2 (enC2 ⟨false, 1, false, true, false, true, true, true, false, 2⟩) c2Cert_473 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_387 :
    checkCert tblC2 (enC2 ⟨false, 1, false, true, false, true, true, false, true, 0⟩) c2Cert_471 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_388 :
    checkCert tblC2 (enC2 ⟨false, 1, false, true, false, true, true, false, false, 1⟩) c2Cert_469 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_389 :
    checkCert tblC2 (enC2 ⟨false, 1, false, true, false, true, true, false, false, 2⟩) c2Cert_470 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_390 :
    checkCert tblC2 (enC2 ⟨false, 1, false, true, false, true, false, true, true, 0⟩) c2Cert_468 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_391 :
    checkCert tblC2 (enC2 ⟨false, 1, false, true, false, true, false, true, false, 1⟩) c2Cert_466 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_392 :
    checkCert tblC2 (enC2 ⟨false, 1, false, true, false, true, false, true, false, 2⟩) c2Cert_467 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_393 :
    checkCert tblC2 (enC2 ⟨false, 1, false, true, false, true, false, false, true, 0⟩) c2Cert_465 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_394 :
    checkCert tblC2 (enC2 ⟨false, 1, false, true, false, true, false, false, false, 1⟩) c2Cert_463 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_395 :
    checkCert tblC2 (enC2 ⟨false, 1, false, true, false, true, false, false, false, 2⟩) c2Cert_464 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_396 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, true, true, true, true, true, 0⟩) c2Cert_462 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_397 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, true, true, true, true, false, 1⟩) c2Cert_460 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_398 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, true, true, true, true, false, 2⟩) c2Cert_461 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_399 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, true, true, true, false, true, 0⟩) c2Cert_459 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_400 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, true, true, true, false, false, 1⟩) c2Cert_457 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_401 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, true, true, true, false, false, 2⟩) c2Cert_458 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_402 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, true, false, true, true, true, 0⟩) c2Cert_456 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_403 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, true, false, true, true, false, 1⟩) c2Cert_454 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_404 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, true, false, true, true, false, 2⟩) c2Cert_455 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_405 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, true, false, true, false, true, 0⟩) c2Cert_453 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_406 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, true, false, true, false, false, 1⟩) c2Cert_451 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_407 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, true, false, true, false, false, 2⟩) c2Cert_452 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_408 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, false, true, true, true, true, 0⟩) c2Cert_450 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_409 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, false, true, true, true, false, 1⟩) c2Cert_448 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_410 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, false, true, true, true, false, 2⟩) c2Cert_449 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_411 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, false, true, true, false, true, 0⟩) c2Cert_447 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_412 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, false, true, true, false, false, 1⟩) c2Cert_445 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_413 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, false, true, true, false, false, 2⟩) c2Cert_446 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_414 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, false, true, false, true, true, 0⟩) c2Cert_444 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_415 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, false, true, false, true, false, 1⟩) c2Cert_442 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_416 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, false, true, false, true, false, 2⟩) c2Cert_443 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_417 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, false, true, false, false, true, 0⟩) c2Cert_441 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_418 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, false, true, false, false, false, 1⟩) c2Cert_439 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_419 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, false, true, false, false, false, 2⟩) c2Cert_440 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_420 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, false, false, true, true, true, 0⟩) c2Cert_438 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_421 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, false, false, true, true, false, 1⟩) c2Cert_436 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_422 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, false, false, true, true, false, 2⟩) c2Cert_437 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_423 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, false, false, true, false, true, 0⟩) c2Cert_435 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_424 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, false, false, true, false, false, 1⟩) c2Cert_433 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_425 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, false, false, true, false, false, 2⟩) c2Cert_434 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_426 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, false, false, false, true, true, 0⟩) c2Cert_432 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_427 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, false, false, false, true, false, 1⟩) c2Cert_430 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_428 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, false, false, false, true, false, 2⟩) c2Cert_431 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_429 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, false, false, false, false, true, 0⟩) c2Cert_429 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_430 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, false, false, false, false, false, 1⟩) c2Cert_427 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_431 :
    checkCert tblC2 (enC2 ⟨false, 1, false, false, false, false, false, false, false, 2⟩) c2Cert_428 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_432 :
    checkCert tblC2 (enC2 ⟨false, 2, false, true, true, true, true, true, true, 0⟩) c2Cert_584 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_433 :
    checkCert tblC2 (enC2 ⟨false, 2, false, true, true, true, true, true, false, 1⟩) c2Cert_582 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_434 :
    checkCert tblC2 (enC2 ⟨false, 2, false, true, true, true, true, true, false, 2⟩) c2Cert_583 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_435 :
    checkCert tblC2 (enC2 ⟨false, 2, false, true, true, true, true, false, true, 0⟩) c2Cert_581 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_436 :
    checkCert tblC2 (enC2 ⟨false, 2, false, true, true, true, true, false, false, 1⟩) c2Cert_579 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_437 :
    checkCert tblC2 (enC2 ⟨false, 2, false, true, true, true, true, false, false, 2⟩) c2Cert_580 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_438 :
    checkCert tblC2 (enC2 ⟨false, 2, false, true, false, true, true, true, true, 0⟩) c2Cert_578 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_439 :
    checkCert tblC2 (enC2 ⟨false, 2, false, true, false, true, true, true, false, 1⟩) c2Cert_576 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_440 :
    checkCert tblC2 (enC2 ⟨false, 2, false, true, false, true, true, true, false, 2⟩) c2Cert_577 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_441 :
    checkCert tblC2 (enC2 ⟨false, 2, false, true, false, true, true, false, true, 0⟩) c2Cert_575 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_442 :
    checkCert tblC2 (enC2 ⟨false, 2, false, true, false, true, true, false, false, 1⟩) c2Cert_573 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_443 :
    checkCert tblC2 (enC2 ⟨false, 2, false, true, false, true, true, false, false, 2⟩) c2Cert_574 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_444 :
    checkCert tblC2 (enC2 ⟨false, 2, false, true, false, true, false, true, true, 0⟩) c2Cert_572 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_445 :
    checkCert tblC2 (enC2 ⟨false, 2, false, true, false, true, false, true, false, 1⟩) c2Cert_570 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_446 :
    checkCert tblC2 (enC2 ⟨false, 2, false, true, false, true, false, true, false, 2⟩) c2Cert_571 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_447 :
    checkCert tblC2 (enC2 ⟨false, 2, false, true, false, true, false, false, true, 0⟩) c2Cert_569 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_448 :
    checkCert tblC2 (enC2 ⟨false, 2, false, true, false, true, false, false, false, 1⟩) c2Cert_567 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_449 :
    checkCert tblC2 (enC2 ⟨false, 2, false, true, false, true, false, false, false, 2⟩) c2Cert_568 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_450 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, true, true, true, true, true, 0⟩) c2Cert_566 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_451 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, true, true, true, true, false, 1⟩) c2Cert_564 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_452 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, true, true, true, true, false, 2⟩) c2Cert_565 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_453 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, true, true, true, false, true, 0⟩) c2Cert_563 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_454 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, true, true, true, false, false, 1⟩) c2Cert_561 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_455 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, true, true, true, false, false, 2⟩) c2Cert_562 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_456 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, true, false, true, true, true, 0⟩) c2Cert_560 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_457 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, true, false, true, true, false, 1⟩) c2Cert_558 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_458 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, true, false, true, true, false, 2⟩) c2Cert_559 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_459 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, true, false, true, false, true, 0⟩) c2Cert_557 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_460 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, true, false, true, false, false, 1⟩) c2Cert_555 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_461 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, true, false, true, false, false, 2⟩) c2Cert_556 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_462 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, false, true, true, true, true, 0⟩) c2Cert_554 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_463 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, false, true, true, true, false, 1⟩) c2Cert_552 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_464 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, false, true, true, true, false, 2⟩) c2Cert_553 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_465 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, false, true, true, false, true, 0⟩) c2Cert_551 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_466 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, false, true, true, false, false, 1⟩) c2Cert_549 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_467 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, false, true, true, false, false, 2⟩) c2Cert_550 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_468 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, false, true, false, true, true, 0⟩) c2Cert_548 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_469 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, false, true, false, true, false, 1⟩) c2Cert_546 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_470 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, false, true, false, true, false, 2⟩) c2Cert_547 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_471 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, false, true, false, false, true, 0⟩) c2Cert_545 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_472 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, false, true, false, false, false, 1⟩) c2Cert_543 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_473 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, false, true, false, false, false, 2⟩) c2Cert_544 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_474 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, false, false, true, true, true, 0⟩) c2Cert_542 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_475 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, false, false, true, true, false, 1⟩) c2Cert_540 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_476 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, false, false, true, true, false, 2⟩) c2Cert_541 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_477 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, false, false, true, false, true, 0⟩) c2Cert_539 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_478 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, false, false, true, false, false, 1⟩) c2Cert_537 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_479 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, false, false, true, false, false, 2⟩) c2Cert_538 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_480 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, false, false, false, true, true, 0⟩) c2Cert_536 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_481 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, false, false, false, true, false, 1⟩) c2Cert_534 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_482 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, false, false, false, true, false, 2⟩) c2Cert_535 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_483 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, false, false, false, false, true, 0⟩) c2Cert_533 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_484 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, false, false, false, false, false, 1⟩) c2Cert_531 = true := rfl
/-- Case-2b precomputed Farkas check lemma. -/
theorem c2Chk_485 :
    checkCert tblC2 (enC2 ⟨false, 2, false, false, false, false, false, false, false, 2⟩) c2Cert_532 = true := rfl

end PNP.BEGY19RepairedNextFarkasCase2Certs
