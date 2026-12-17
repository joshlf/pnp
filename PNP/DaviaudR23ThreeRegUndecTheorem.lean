/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DaviaudR23MinskyEncodingCore
import PNP.Minsky61TwoCounterUniversalCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Three-Register Copyless CRA Simulation and Universality Undecidability (Daviaud & Ryzhikov 2023)

This module formalizes Section 4.3 (`Lemma 10`, `Theorem 8`) and the dual-semiring undecidability
result (`Theorem 3`) of Laure Daviaud and Andrew Ryzhikov, *"Universality and Forall-Exactness of
Cost Register Automata with Few Registers"*, *MFCS 2023*, LIPIcs Vol. 272, Article 40, pp. 40:1–40:15
(`doi:10.4230/LIPIcs.MFCS.2023.40`).

## Main Components

1. **Repaired Lemma 10 and Unified Theorem 8 (`lemma10_repaired_z_invariant`, `theorem8`):**
   - Proves the repaired register-`z` invariant `z = α^{-c(t_{i+1}) · n_{i+1}} ⊗ C_i` after
     processing `w_i` and reading separator `t_{i+1}` (using `simCRANonTriv`/`simCRA` from
     `PNP.DaviaudR23MinskyEncodingCore`).
   - Proves `Theorem 8`: for every word `w`, `A(w) ≼ 1`, and `A(w) = 1 ↔ IsRunWord M w`; hence
     `(∀ w, A(w) ≺ 1) ↔ ¬ M.HasHaltingRun`.
2. **Concrete `Primcodable` 3-Register CRAs and Full Undecidability (`Theorem 3`):**
   - Defines concrete `Primcodable` 3-register CRAs over integer min-plus `(ℤ ∪ {+∞}, min, +, ≤)`
     and non-negative rational plus-times `(ℚ_{≥0}, +, ×, ≥)` (pairs `(num, den)` representing
     `num / (den + 1) ∈ ℚ_{≥0}`).
   - Proves primitive-recursive compilation from `PNP.Minsky61.Minsky2CM` and deduces
     unconditional undecidability (`¬ REPred` and `¬ ComputablePred`) for both 3-register CRA
     universality problems directly from `PNP.Minsky61.twoCounterHalting_undecidable`.
-/

set_option autoImplicit false

namespace PNP.DaviaudR23

open PNP.RS59FiniteAutomataCore
open PNP.Minsky61

/-! ## Section 1: Repaired Lemma 10 and Unified Theorem 8 -/

/-- Recursive `C_i` sequence from Lemma 10 (p. 40:12):
`C_0 = 1`, `C_i = φ(α^{c(t_i) n_i - d(t_i) n_{i+1}}, α^{-c(t_i) n_i + d(t_i) n_{i+1}} ⊗ C_{i-1})`. -/
def ciRec {K : Type} (F : OrderedPeakSemifield K) (cPrev : K) :
    DROp → ℕ → List (DROp × ℕ) → ℕ → K
  | tPrev, nPrev, [], nLast =>
      let e : ℤ := (opC tPrev : ℤ) * nPrev - (opD tPrev : ℤ) * nLast
      F.phi (F.zpow F.alpha e) (F.mul (F.zpow F.alpha (-e)) cPrev)
  | tPrev, nPrev, (tCurr, nCurr) :: rest, nLast =>
      let e : ℤ := (opC tPrev : ℤ) * nPrev - (opD tPrev : ℤ) * nCurr
      let cCurr := F.phi (F.zpow F.alpha e) (F.mul (F.zpow F.alpha (-e)) cPrev)
      ciRec F cCurr tCurr nCurr rest nLast

/-- Single `C_i` step preserves `≼ 1` and equals `1` iff `cPrev = 1` and `c(t) n = d(t) n'`. -/
theorem ciStep_spec {K : Type} (F : OrderedPeakSemifield K) (cPrev : K) (hc : F.le cPrev F.one)
    (t : DROp) (n n' : ℕ) :
    let e : ℤ := (opC t : ℤ) * n - (opD t : ℤ) * n'
    let val := F.phi (F.zpow F.alpha e) (F.mul (F.zpow F.alpha (-e)) cPrev)
    F.le val F.one ∧ (val = F.one ↔ cPrev = F.one ∧ opC t * n = opD t * n') := by
  intro e val
  have hprod : F.mul (F.zpow F.alpha e) (F.mul (F.zpow F.alpha (-e)) cPrev) = cPrev := by
    rw [← F.mul_assoc, ← F.zpow_add F.alpha_ne_zero, add_neg_cancel, F.zpow_zero, F.one_mul]
  have hleProd : F.le (F.mul (F.zpow F.alpha e) (F.mul (F.zpow F.alpha (-e)) cPrev)) F.one := by
    rw [hprod]; exact hc
  refine ⟨F.phi_le_one hleProd, ?_⟩
  rw [F.phi_eq_one_iff hleProd]
  constructor
  · rintro ⟨hd, he⟩
    have he0 : e = 0 := F.alpha_inf_order e hd
    have hmul : opC t * n = opD t * n' := by
      have : ((opC t * n : ℕ) : ℤ) = ((opD t * n' : ℕ) : ℤ) := by
        push_cast; linarith
      exact Int.ofNat.inj this
    have hc1 : cPrev = F.one := by
      rw [he0, neg_zero, F.zpow_zero, F.one_mul] at he; exact he
    exact ⟨hc1, hmul⟩
  · rintro ⟨rfl, hmul⟩
    have he0 : e = 0 := by
      have : ((opC t * n : ℕ) : ℤ) = ((opD t * n' : ℕ) : ℤ) := congrArg Nat.cast hmul
      push_cast at this; linarith
    simp [he0, F.one_mul]

/-- Inductive characterization of `ciRec`: `C_{p-1} ≼ 1`, and `C_{p-1} = 1` iff `cPrev = 1` and
every step satisfies `ArithConsistent`. -/
theorem ciRec_spec {K : Type} (F : OrderedPeakSemifield K) (cPrev : K) (hc : F.le cPrev F.one)
    (tPrev : DROp) (nPrev : ℕ) (rest : List (DROp × ℕ)) (nLast : ℕ) :
    F.le (ciRec F cPrev tPrev nPrev rest nLast) F.one ∧
    (ciRec F cPrev tPrev nPrev rest nLast = F.one ↔
      cPrev = F.one ∧ ArithConsistent ((tPrev, nPrev) :: rest) nLast) := by
  induction rest generalizing cPrev tPrev nPrev with
  | nil =>
    exact ciStep_spec F cPrev hc tPrev nPrev nLast
  | cons p rest' ih =>
    rcases p with ⟨tCurr, nCurr⟩
    obtain ⟨hcCurr, hStepIff⟩ := ciStep_spec F cPrev hc tPrev nPrev nCurr
    set cCurr := F.phi (F.zpow F.alpha ((opC tPrev : ℤ) * nPrev - (opD tPrev : ℤ) * nCurr))
      (F.mul (F.zpow F.alpha (-((opC tPrev : ℤ) * nPrev - (opD tPrev : ℤ) * nCurr))) cPrev)
    obtain ⟨hle, hiff⟩ := ih cCurr hcCurr tCurr nCurr
    refine ⟨hle, ?_⟩
    change ciRec F cCurr tCurr nCurr rest' nLast = F.one ↔ _
    rw [hiff, hStepIff]
    simp [ArithConsistent, and_assoc]

/-- Iterated `a`-block execution inside `midReadA` for `simCRANonTriv`. -/
theorem simCRANonTriv_runFrom_midA {K Q : Type} [DecidableEq Q] (F : OrderedPeakSemifield K)
    (M : DRMinskyMachine Q) (par : Bool) (tPrev tCurr : DROp) (qNext : Q)
    (r : Fin 6) (act oth z : K) (n : ℕ) :
    (simCRANonTriv F M).runFrom (.midReadA par tPrev tCurr qNext r) (parVec3 par act oth z)
      (List.replicate n .a) =
      (.midReadA par tPrev tCurr qNext ⟨(r.val + n) % 6, Nat.mod_lt _ (by decide)⟩,
       parVec3 par (F.mul (F.zpow F.alpha ((opC tCurr : ℤ) * n)) act)
         (F.mul (F.zpow F.alpha ((-(opD tPrev : ℤ) - (opC tCurr : ℤ)) * n)) oth)
         (F.mul (F.zpow F.alpha ((-(opC tCurr : ℤ) + (opD tPrev : ℤ)) * n)) z)) := by
  induction n generalizing r act oth z with
  | zero =>
    simp only [List.replicate_zero, CopylessLinearCRA.runFrom_nil, Nat.add_zero,
               Nat.cast_zero, mul_zero, F.zpow_zero, F.one_mul]
    congr 2; exact Fin.ext (Nat.mod_eq_of_lt r.isLt).symm
  | succ n ih =>
    rw [List.replicate_succ, CopylessLinearCRA.runFrom_cons]
    have hstep : (simCRANonTriv F M).runStep (.midReadA par tPrev tCurr qNext r)
        (parVec3 par act oth z) .a =
        (.midReadA par tPrev tCurr qNext (incMod6 r),
         parVec3 par (F.mul (F.zpow F.alpha (opC tCurr : ℤ)) act)
           (F.mul (F.zpow F.alpha (-(opD tPrev : ℤ) - (opC tCurr : ℤ))) oth)
           (F.mul (F.zpow F.alpha (-(opC tCurr : ℤ) + (opD tPrev : ℤ))) z)) :=
      Prod.ext rfl (eval_sfParDiag3 F par _ _ _ act oth z)
    rw [hstep, ih]
    have hrem : (⟨((incMod6 r).val + n) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) =
        ⟨(r.val + (n + 1)) % 6, Nat.mod_lt _ (by decide)⟩ :=
      Fin.ext (by change ((r.val + 1) % 6 + n) % 6 = (r.val + (n + 1)) % 6; omega)
    have hm : ∀ (e : ℤ) (v : K), F.mul (F.zpow F.alpha (e * (n : ℤ))) (F.mul (F.zpow F.alpha e) v) =
        F.mul (F.zpow F.alpha (e * ((n + 1 : ℕ) : ℤ))) v := fun e v => by
      rw [← F.mul_assoc, ← F.zpow_add F.alpha_ne_zero]; congr 2; push_cast; ring
    rw [hrem, hm, hm, hm]

/-- Iterated `a`-block execution inside `lastReadA` for `simCRANonTriv`. -/
theorem simCRANonTriv_runFrom_lastA {K Q : Type} [DecidableEq Q] (F : OrderedPeakSemifield K)
    (M : DRMinskyMachine Q) (par : Bool) (tPrev : DROp) (act oth z : K) (n : ℕ) :
    (simCRANonTriv F M).runFrom (.lastReadA par tPrev) (parVec3 par act oth z)
      (List.replicate n .a) =
      (.lastReadA par tPrev,
       parVec3 par (F.mul (F.zpow F.alpha (-(opD tPrev : ℤ) * n)) act) oth
         (F.mul (F.zpow F.alpha ((opD tPrev : ℤ) * n)) z)) := by
  induction n generalizing act oth z with
  | zero => simp [CopylessLinearCRA.runFrom_nil, F.one_mul]
  | succ n ih =>
    rw [List.replicate_succ, CopylessLinearCRA.runFrom_cons]
    have hstep : (simCRANonTriv F M).runStep (.lastReadA par tPrev) (parVec3 par act oth z) .a =
        (.lastReadA par tPrev,
         parVec3 par (F.mul (F.zpow F.alpha (-(opD tPrev : ℤ))) act)
           (F.mul (F.zpow F.alpha 0) oth) (F.mul (F.zpow F.alpha (opD tPrev : ℤ)) z)) :=
      Prod.ext rfl (eval_sfParDiag3 F par _ 0 _ act oth z)
    rw [hstep, F.zpow_zero, F.one_mul, ih]
    refine Prod.ext rfl ?_
    have hm : ∀ (e : ℤ) (v : K), F.mul (F.zpow F.alpha (e * (n : ℤ))) (F.mul (F.zpow F.alpha e) v) =
        F.mul (F.zpow F.alpha (e * ((n + 1 : ℕ) : ℤ))) v := fun e v => by
      rw [← F.mul_assoc, ← F.zpow_add F.alpha_ne_zero]; congr 2; push_cast; ring
    rw [hm, hm]

/-- **Repaired Lemma 10 Single-Block Merge Invariant (Section 4.3):**
Starting in `midWaitA (!par) tPrev tCurr qNext` with active `1`, other `α^{c(tPrev) nPrev}`,
and `z = α^{-c(tPrev) nPrev} ⊗ cPrev`, reading `a^{nCurr}` (`nCurr ≥ 1`, satisfying `opTestOk`)
and the next separator (`tNext` or `♯`) yields active `α^{c(tCurr) nCurr}`, other `1`, and
`z = α^{-c(tCurr) nCurr} ⊗ C_curr` (using `c(tCurr)` rather than `d(tCurr)`). -/
theorem lemma10_repaired_z_invariant {K Q : Type} [DecidableEq Q] (F : OrderedPeakSemifield K)
    (M : DRMinskyMachine Q) (par : Bool) (tPrev tCurr : DROp) (nPrev nCurr : ℕ)
    (qNext : Q) (cPrev : K) (sym : DRSym) (hnCurr : 0 < nCurr) (hsym : sym ≠ .a) :
    let σStart := parVec3 (!par) F.one (F.zpow F.alpha ((opC tPrev : ℤ) * nPrev))
      (F.mul (F.zpow F.alpha (-((opC tPrev : ℤ) * nPrev))) cPrev)
    let e : ℤ := (opC tPrev : ℤ) * nPrev - (opD tPrev : ℤ) * nCurr
    let cCurr := F.phi (F.zpow F.alpha e) (F.mul (F.zpow F.alpha (-e)) cPrev)
    ((simCRANonTriv F M).runFrom (.midWaitA (!par) tPrev tCurr qNext) σStart
      (List.replicate nCurr .a ++ [sym])).2 =
      parVec3 (!par) (F.zpow F.alpha ((opC tCurr : ℤ) * nCurr)) F.one
        (F.mul (F.zpow F.alpha (-((opC tCurr : ℤ) * nCurr))) cCurr) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnCurr)
  intro σStart e cCurr
  have hpref : (simCRANonTriv F M).runFrom (.midWaitA (!par) tPrev tCurr qNext) σStart
      (List.replicate (m + 1) .a) =
      (.midReadA (!par) tPrev tCurr qNext ⟨(1 + m) % 6, Nat.mod_lt _ (by decide)⟩,
       parVec3 (!par)
         (F.zpow F.alpha ((opC tCurr : ℤ) * ((m + 1 : ℕ) : ℤ)))
         (F.mul (F.zpow F.alpha (-((opC tCurr : ℤ) * ((m + 1 : ℕ) : ℤ)))) (F.zpow F.alpha e))
         (F.mul (F.zpow F.alpha (-((opC tCurr : ℤ) * ((m + 1 : ℕ) : ℤ))))
           (F.mul (F.zpow F.alpha (-e)) cPrev))) := by
    rw [List.replicate_succ, CopylessLinearCRA.runFrom_cons]
    have hs1 : (simCRANonTriv F M).runStep (.midWaitA (!par) tPrev tCurr qNext) σStart .a =
        (.midReadA (!par) tPrev tCurr qNext ⟨1, by decide⟩,
         parVec3 (!par)
           (F.mul (F.zpow F.alpha (opC tCurr : ℤ)) F.one)
           (F.mul (F.zpow F.alpha (-(opD tPrev : ℤ) - (opC tCurr : ℤ)))
             (F.zpow F.alpha ((opC tPrev : ℤ) * nPrev)))
           (F.mul (F.zpow F.alpha (-(opC tCurr : ℤ) + (opD tPrev : ℤ)))
             (F.mul (F.zpow F.alpha (-((opC tPrev : ℤ) * nPrev))) cPrev))) :=
      Prod.ext rfl (eval_sfParDiag3 F (!par) _ _ _ _ _ _)
    rw [hs1, simCRANonTriv_runFrom_midA]
    have hact : F.mul (F.zpow F.alpha ((opC tCurr : ℤ) * m))
        (F.mul (F.zpow F.alpha (opC tCurr : ℤ)) F.one) =
        F.zpow F.alpha ((opC tCurr : ℤ) * ((m + 1 : ℕ) : ℤ)) := by
      rw [F.mul_one, ← F.zpow_add F.alpha_ne_zero]
      apply congrArg (F.zpow F.alpha); push_cast; ring
    have hoth : F.mul (F.zpow F.alpha ((-(opD tPrev : ℤ) - (opC tCurr : ℤ)) * m))
        (F.mul (F.zpow F.alpha (-(opD tPrev : ℤ) - (opC tCurr : ℤ)))
          (F.zpow F.alpha ((opC tPrev : ℤ) * nPrev))) =
        F.mul (F.zpow F.alpha (-((opC tCurr : ℤ) * ((m + 1 : ℕ) : ℤ))))
          (F.zpow F.alpha e) := by
      rw [← F.mul_assoc, ← F.zpow_add F.alpha_ne_zero, ← F.zpow_add F.alpha_ne_zero,
          ← F.zpow_add F.alpha_ne_zero]
      congr 1; dsimp only [e]; push_cast; ring
    have hz : F.mul (F.zpow F.alpha ((-(opC tCurr : ℤ) + (opD tPrev : ℤ)) * m))
        (F.mul (F.zpow F.alpha (-(opC tCurr : ℤ) + (opD tPrev : ℤ)))
          (F.mul (F.zpow F.alpha (-((opC tPrev : ℤ) * nPrev))) cPrev)) =
        F.mul (F.zpow F.alpha (-((opC tCurr : ℤ) * ((m + 1 : ℕ) : ℤ))))
          (F.mul (F.zpow F.alpha (-e)) cPrev) := by
      rw [← F.mul_assoc, ← F.mul_assoc, ← F.mul_assoc, ← F.zpow_add F.alpha_ne_zero,
          ← F.zpow_add F.alpha_ne_zero, ← F.zpow_add F.alpha_ne_zero]
      congr 2; dsimp only [e]; push_cast; ring
    rw [hact, hoth, hz]
  rw [CopylessLinearCRA.runFrom_append, hpref, CopylessLinearCRA.runFrom_cons,
      CopylessLinearCRA.runFrom_nil]
  cases sym with
  | a => exact absurd rfl hsym
  | op tNext =>
    change (fun i : Fin 3 => evalRegUpdate F.toCRASemiring
      ((if !par then sfMergeYZ F else sfMergeXZ F) i) _) = _
    rw [eval_sfParMerge, ← F.phi_mul_left]
  | hash =>
    change (fun i : Fin 3 => evalRegUpdate F.toCRASemiring
      ((if !par then sfMergeYZ F else sfMergeXZ F) i) _) = _
    rw [eval_sfParMerge, ← F.phi_mul_left]

/-- Exact evaluation of `simCRANonTriv F M` on any valid pre-run word: equals `ciRec`. -/
theorem simCRANonTriv_eval_preRun {K Q : Type} [DecidableEq Q] (F : OrderedPeakSemifield K)
    (M : DRMinskyMachine Q) {t₁ : DROp} {rest : List (DROp × ℕ)} {nLast : ℕ}
    (hpre : IsPreRunBlocks M ((t₁, 1) :: rest) nLast) :
    (simCRANonTriv F M).eval (encodeBlocks ((t₁, 1) :: rest) nLast) =
      ciRec F F.one t₁ 1 rest nLast := by
  obtain ⟨t₁', rest', heq, hlast, hpos, hpath, htest⟩ := hpre
  injection heq with ht1 hrestEq; injection ht1 with ht1'; subst ht1'; subst hrestEq
  obtain ⟨q₂, ht₁, hpathRest⟩ := hpath
  have hfinal : ∀ (par : Bool) (tPrev : DROp) (nPrev : ℕ) (cPrev : K),
      let σ := parVec3 par (F.zpow F.alpha ((opC tPrev : ℤ) * nPrev)) F.one
        (F.mul (F.zpow F.alpha (-((opC tPrev : ℤ) * nPrev))) cPrev)
      let res := (simCRANonTriv F M).runFrom (.lastWaitA par tPrev) σ (List.replicate nLast .a)
      evalOutput F.toCRASemiring ((simCRANonTriv F M).outFn res.1) res.2 =
        ciRec F cPrev tPrev nPrev [] nLast := by
    intro par tPrev nPrev cPrev
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlast)
    dsimp only
    rw [List.replicate_succ, CopylessLinearCRA.runFrom_cons]
    have hs1 : (simCRANonTriv F M).runStep (.lastWaitA par tPrev)
        (parVec3 par (F.zpow F.alpha ((opC tPrev : ℤ) * nPrev)) F.one
          (F.mul (F.zpow F.alpha (-((opC tPrev : ℤ) * nPrev))) cPrev)) .a =
        (.lastReadA par tPrev,
         parVec3 par
           (F.mul (F.zpow F.alpha (-(opD tPrev : ℤ))) (F.zpow F.alpha ((opC tPrev : ℤ) * nPrev)))
           (F.mul (F.zpow F.alpha 0) F.one)
           (F.mul (F.zpow F.alpha (opD tPrev : ℤ))
             (F.mul (F.zpow F.alpha (-((opC tPrev : ℤ) * nPrev))) cPrev))) :=
      Prod.ext rfl (eval_sfParDiag3 F par _ 0 _ _ _ _)
    rw [hs1, simCRANonTriv_runFrom_lastA]
    dsimp only [simCRANonTriv, simOutFn]
    rw [evalOutput_sfParOut]
    have ha : F.mul (F.zpow F.alpha (-(opD tPrev : ℤ) * k))
        (F.mul (F.zpow F.alpha (-(opD tPrev : ℤ))) (F.zpow F.alpha ((opC tPrev : ℤ) * nPrev))) =
        F.zpow F.alpha ((opC tPrev : ℤ) * nPrev - (opD tPrev : ℤ) * ((k + 1 : ℕ) : ℤ)) := by
      rw [← F.mul_assoc, ← F.zpow_add F.alpha_ne_zero, ← F.zpow_add F.alpha_ne_zero]
      congr 1; push_cast; ring
    have hz : F.mul (F.zpow F.alpha ((opD tPrev : ℤ) * k))
        (F.mul (F.zpow F.alpha (opD tPrev : ℤ))
          (F.mul (F.zpow F.alpha (-((opC tPrev : ℤ) * nPrev))) cPrev)) =
        F.mul (F.zpow F.alpha (-((opC tPrev : ℤ) * nPrev - (opD tPrev : ℤ) * ((k + 1 : ℕ) : ℤ))))
          cPrev := by
      rw [← F.mul_assoc, ← F.mul_assoc, ← F.zpow_add F.alpha_ne_zero,
          ← F.zpow_add F.alpha_ne_zero]
      congr 2; push_cast; ring
    rw [ha, hz]; rfl
  have hmidStep : ∀ (par : Bool) (tPrev tCurr : DROp) (qNext : Q) (nCurr : ℕ) (sym : DRSym)
      (σ : Fin 3 → K), 0 < nCurr →
      ((simCRANonTriv F M).runFrom (.midWaitA (!par) tPrev tCurr qNext) σ
        (List.replicate nCurr .a ++ [sym])).1 =
        preRunStep M (.midReadA (!par) tPrev tCurr qNext ⟨nCurr % 6, Nat.mod_lt _ (by decide)⟩) sym := by
    intro par tPrev tCurr qNext nCurr sym σ hnCurr
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnCurr)
    rw [(simCRANonTriv F M).runFrom_fst_eq_rs59DFA preRunAccept]
    change (preRunDFA M).evalFrom (.midWaitA (!par) tPrev tCurr qNext)
      (List.replicate nCurr .a ++ [sym]) = _
    rw [hm, List.replicate_succ, List.cons_append, RS59DFA.evalFrom_cons]
    change (preRunDFA M).evalFrom (.midReadA (!par) tPrev tCurr qNext ⟨1, by decide⟩)
      (List.replicate m .a ++ [sym]) = _
    rw [RS59DFA.evalFrom_append, preRunDFA_evalFrom_midA, RS59DFA.evalFrom_cons,
        RS59DFA.evalFrom_nil, Nat.add_comm 1 m, ← Nat.succ_eq_add_one, ← hm]; rfl
  have hloop : ∀ (par : Bool) (tPrev tCurr : DROp) (nPrev nCurr : ℕ) (qNext : Q) (cPrev : K)
      (bs : List (DROp × ℕ)),
      0 < nCurr → (∀ p ∈ bs, 0 < p.2) → HasControlPath M qNext (bs.map Prod.fst) M.halt →
      opTestOk tCurr nCurr → (∀ p ∈ bs, opTestOk p.1 p.2) →
      let σ := parVec3 (!par) F.one (F.zpow F.alpha ((opC tPrev : ℤ) * nPrev))
        (F.mul (F.zpow F.alpha (-((opC tPrev : ℤ) * nPrev))) cPrev)
      let w := List.replicate nCurr .a ++
        bs.flatMap (fun p => DRSym.op p.1 :: List.replicate p.2 .a) ++
        (DRSym.hash :: List.replicate nLast .a)
      let res := (simCRANonTriv F M).runFrom (.midWaitA (!par) tPrev tCurr qNext) σ w
      evalOutput F.toCRASemiring ((simCRANonTriv F M).outFn res.1) res.2 =
        ciRec F cPrev tPrev nPrev ((tCurr, nCurr) :: bs) nLast := by
    intro par tPrev tCurr nPrev nCurr qNext cPrev bs
    induction bs generalizing par tPrev tCurr nPrev nCurr qNext cPrev with
    | nil =>
      intro hnCurr _ hpathNext htestCurr _
      have hqHalt : qNext = M.halt := hpathNext
      have hok : testRemOk tCurr ⟨nCurr % 6, Nat.mod_lt _ (by decide)⟩ = true :=
        (testRemOk_iff tCurr nCurr).mpr htestCurr
      dsimp only
      have hw : List.replicate nCurr DRSym.a ++
          [].flatMap (fun p : DROp × ℕ => DRSym.op p.1 :: List.replicate p.2 .a) ++
          (DRSym.hash :: List.replicate nLast .a) =
          (List.replicate nCurr .a ++ [.hash]) ++ List.replicate nLast .a := by simp [List.append_assoc]
      rw [hw, CopylessLinearCRA.runFrom_append, hmidStep par tPrev tCurr qNext nCurr .hash _ hnCurr,
          lemma10_repaired_z_invariant F M par tPrev tCurr nPrev nCurr qNext cPrev .hash hnCurr (by decide)]
      simp only [preRunStep, hok, hqHalt, Bool.true_and, decide_true, ↓reduceIte]
      exact hfinal (!par) tCurr nCurr _
    | cons p₂ bs'' ih =>
      rcases p₂ with ⟨t₂, n₂⟩
      intro hnCurr hposB hpathNext htestCurr htestB
      obtain ⟨qNext', ht₂, hpath''⟩ := hpathNext
      have hok : testRemOk tCurr ⟨nCurr % 6, Nat.mod_lt _ (by decide)⟩ = true :=
        (testRemOk_iff tCurr nCurr).mpr htestCurr
      dsimp only
      have hw : List.replicate nCurr DRSym.a ++
          ((t₂, n₂) :: bs'').flatMap (fun p => DRSym.op p.1 :: List.replicate p.2 .a) ++
          (DRSym.hash :: List.replicate nLast .a) =
          (List.replicate nCurr .a ++ [.op t₂]) ++
            (List.replicate n₂ .a ++
              bs''.flatMap (fun p => DRSym.op p.1 :: List.replicate p.2 .a) ++
              (DRSym.hash :: List.replicate nLast .a)) := by simp [List.append_assoc]
      have hswap : ∀ (b : Bool) (u v w : K), parVec3 (!b) u v w = parVec3 (!(!b)) v u w :=
        fun b u v w => by cases b <;> rfl
      rw [hw, CopylessLinearCRA.runFrom_append, hmidStep par tPrev tCurr qNext nCurr (.op t₂) _ hnCurr,
          lemma10_repaired_z_invariant F M par tPrev tCurr nPrev nCurr qNext cPrev (.op t₂) hnCurr
            (fun h => by cases h),
          hswap par]
      simp only [preRunStep, hok, ht₂, ↓reduceIte]
      exact ih (!par) tCurr t₂ nCurr n₂ qNext' _ (hposB _ List.mem_cons_self)
        (fun x hx => hposB x (List.mem_cons_of_mem _ hx)) hpath''
        (htestB _ List.mem_cons_self) (fun x hx => htestB x (List.mem_cons_of_mem _ hx))
  unfold CopylessLinearCRA.eval CopylessLinearCRA.run encodeBlocks
  simp only [List.flatMap_cons, List.replicate_one, List.cons_append, List.nil_append]
  have hinitVec : (simCRANonTriv F M).initRegs = sfVec3 F.one F.one F.one := by
    funext i; fin_cases i <;> rfl
  have hstart : (simCRANonTriv F M).start = .init := rfl
  set σ1 : Fin 3 → K := parVec3 true (F.zpow F.alpha ((opC t₁ : ℤ) * (1 : ℕ))) F.one
    (F.mul (F.zpow F.alpha (-((opC t₁ : ℤ) * (1 : ℕ)))) F.one)
  have hs1 : (simCRANonTriv F M).runStep .init (sfVec3 F.one F.one F.one) (.op t₁) =
      (.firstWaitA t₁ q₂, sfVec3 F.one F.one F.one) :=
    Prod.ext (by simp [CopylessLinearCRA.runStep, simCRANonTriv, preRunStep, ht₁])
      (by change (fun i : Fin 3 => evalRegUpdate F.toCRASemiring (sfDiag3 F 0 0 0 i) _) = _
          rw [eval_sfDiag3, F.zpow_zero, F.one_mul])
  have hs2 : (simCRANonTriv F M).runStep (.firstWaitA t₁ q₂) (sfVec3 F.one F.one F.one) .a =
      (.firstDone t₁ q₂, σ1) :=
    Prod.ext rfl (by
      change (fun i : Fin 3 => evalRegUpdate F.toCRASemiring
        (sfDiag3 F (opC t₁ : ℤ) 0 (-(opC t₁ : ℤ)) i) _) = σ1
      rw [eval_sfDiag3, F.zpow_zero, F.mul_one, F.mul_one, F.mul_one]
      simp [σ1, parVec3, F.mul_one])
  rw [hstart, hinitVec, CopylessLinearCRA.runFrom_cons, hs1, CopylessLinearCRA.runFrom_cons, hs2]
  have hid : ∀ (s : PreRunState Q) (sym : DRSym) (v : Fin 3 → K),
      simTransUpd F s sym = sfDiag3 F 0 0 0 →
      (fun i : Fin 3 => evalRegUpdate F.toCRASemiring (simTransUpd F s sym i) v) = v := by
    intro s sym v h; rw [h]; funext i; fin_cases i <;>
      (simp only [sfDiag3]; rw [evalRegUpdate_scale, F.zpow_zero, F.one_mul])
  cases rest with
  | nil =>
    have hq2 : q₂ = M.halt := hpathRest
    simp only [List.flatMap_nil, List.nil_append, CopylessLinearCRA.runFrom_cons]
    have hs3 : (simCRANonTriv F M).runStep (.firstDone t₁ q₂) σ1 .hash = (.lastWaitA true t₁, σ1) :=
      Prod.ext (by simp [CopylessLinearCRA.runStep, simCRANonTriv, preRunStep, hq2])
        (hid (.firstDone t₁ q₂) .hash σ1 rfl)
    rw [hs3]; exact hfinal true t₁ 1 F.one
  | cons p₂ rest' =>
    rcases p₂ with ⟨t₂, n₂⟩
    obtain ⟨q₃, ht₂, hpath3⟩ := hpathRest
    simp only [List.flatMap_cons, List.cons_append, CopylessLinearCRA.runFrom_cons]
    have hs3 : (simCRANonTriv F M).runStep (.firstDone t₁ q₂) σ1 (.op t₂) =
        (.midWaitA false t₁ t₂ q₃,
         parVec3 (!true) F.one (F.zpow F.alpha ((opC t₁ : ℤ) * (1 : ℕ)))
           (F.mul (F.zpow F.alpha (-((opC t₁ : ℤ) * (1 : ℕ)))) F.one)) :=
      Prod.ext (by simp [CopylessLinearCRA.runStep, simCRANonTriv, preRunStep, ht₂])
        (by exact (hid (.firstDone t₁ q₂) (.op t₂) σ1 rfl).trans rfl)
    rw [hs3]
    simpa [List.append_assoc] using hloop true t₁ t₂ 1 n₂ q₃ F.one rest'
      (hpos _ List.mem_cons_self) (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) hpath3
      (htest _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (fun x hx => htest x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))

/-- **Lemma 10 (Repaired, Daviaud & Ryzhikov 2023, pp. 40:12–13):**
For any pre-run word `w` of a non-trivial Minsky machine `M` (`M.init ≠ M.halt`),
`A(w) ≼ 1`, and `A(w) = 1 ↔ IsRunWord M w` (otherwise `A(w) ≺ 1`). -/
theorem lemma10_preRun {K Q : Type} [DecidableEq Q] (F : OrderedPeakSemifield K)
    (M : DRMinskyMachine Q) (hne : M.init ≠ M.halt) {w : List DRSym} (hpre : IsPreRunWord M w) :
    F.le ((simCRANonTriv F M).eval w) F.one ∧
    ((simCRANonTriv F M).eval w = F.one ↔ IsRunWord M w) := by
  obtain ⟨blocks, nLast, rfl, hbl⟩ := hpre
  obtain ⟨t₁, rest, rfl, hlast, hpos, hpath, htest⟩ := hbl
  have hbl' : IsPreRunBlocks M ((t₁, 1) :: rest) nLast :=
    ⟨t₁, rest, rfl, hlast, hpos, hpath, htest⟩
  rw [simCRANonTriv_eval_preRun F M hbl']
  obtain ⟨hle, hiff⟩ := ciRec_spec F F.one (F.le_refl F.one) t₁ 1 rest nLast
  refine ⟨hle, ?_⟩
  rw [hiff, isRunWord_iff_preRun_and_arith M hne]
  constructor
  · rintro ⟨_, harith⟩
    exact ⟨(t₁, 1) :: rest, nLast, rfl, hbl', harith⟩
  · rintro ⟨blocks', nLast', heq, _, harith'⟩
    obtain ⟨rfl, rfl⟩ := encodeBlocks_injective heq
    exact ⟨rfl, harith'⟩

/-- **Theorem 8 (Unified, Daviaud & Ryzhikov 2023, p. 40:11):**
For ANY `OrderedPeakSemifield K` and ANY `DRMinskyMachine Q` (including `M.init = M.halt`),
the 3-register copyless CRA `simCRA F M` satisfies:
1. `(simCRA F M).eval w ≼ 1` for every word `w`,
2. `(simCRA F M).eval w = 1 ↔ IsRunWord M w` for every word `w`,
3. `(∀ w, (simCRA F M).eval w ≺ 1) ↔ ¬ M.HasHaltingRun`. -/
theorem theorem8_orderedPeakSemifield {K Q : Type} [DecidableEq Q] (F : OrderedPeakSemifield K)
    (M : DRMinskyMachine Q) :
    (∀ w, F.le ((simCRA F M).eval w) F.one) ∧
    (∀ w, (simCRA F M).eval w = F.one ↔ IsRunWord M w) ∧
    ((∀ w, F.lt ((simCRA F M).eval w) F.one) ↔ ¬ M.HasHaltingRun) := by
  have hmain : (∀ w, F.le ((simCRA F M).eval w) F.one) ∧
      (∀ w, (simCRA F M).eval w = F.one ↔ IsRunWord M w) := by
    by_cases hih : M.init = M.halt
    · have hsim : ∀ w, (simCRA F M).eval w = if w = [] then F.one else F.rejectVal := by
        intro w; cases w with
        | nil => simp [simCRA, hih, CopylessLinearCRA.eval, CopylessLinearCRA.run, evalOutput]
        | cons s w' =>
          have hdead : ∀ (u : List DRSym) (σ : Fin 3 → K), ((simCRA F M).runFrom .dead σ u).1 = .dead := by
            intro u; induction u with
            | nil => intro _; rfl
            | cons sym u ih =>
              intro σ; rw [CopylessLinearCRA.runFrom_cons]
              have hst : (simCRA F M).step .dead sym = .dead := by simp [simCRA, hih]
              change ((simCRA F M).runFrom ((simCRA F M).step .dead sym) _ u).1 = .dead
              rw [hst]; exact ih _
          unfold CopylessLinearCRA.eval CopylessLinearCRA.run
          rw [CopylessLinearCRA.runFrom_cons]
          set step1 := (simCRA F M).runStep (simCRA F M).start (simCRA F M).initRegs s
          have hend : ((simCRA F M).runFrom step1.1 step1.2 w').1 = .dead := by
            rw [show step1.1 = .dead by simp [step1, simCRA, hih, CopylessLinearCRA.runStep]]
            exact hdead w' _
          simp only [List.cons_ne_nil, ↓reduceIte]
          change evalOutput F.toCRASemiring ((simCRA F M).outFn
            ((simCRA F M).runFrom step1.1 step1.2 w').1) _ = F.rejectVal
          rw [hend]; simp [simCRA, hih, evalOutput]
      refine ⟨fun w => by rw [hsim w]; split; exact F.le_refl F.one; exact F.rejectVal_le_one, fun w => ?_⟩
      rw [hsim w]; cases w with
      | nil =>
        simp only [↓reduceIte, true_iff]
        exact ⟨[], (0, 0), by rw [hih]; exact DRMinskyMachine.DRRunFrom.nil M.halt (0, 0), rfl⟩
      | cons s w' =>
        simp only [List.cons_ne_nil, ↓reduceIte]
        refine ⟨fun h => absurd h F.rejectVal_ne_one, ?_⟩
        rintro ⟨steps, vEnd, hrun, heq⟩
        cases steps with
        | nil => simp [encodeRunWord] at heq
        | cons st rest => cases hrun with | cons ht _ _ => rw [hih, M.trans_halt_none] at ht; cases ht
    · have hsim : simCRA F M = simCRANonTriv F M := by simp [simCRA, hih]
      rw [hsim]
      have hcomb : ∀ w, F.le ((simCRANonTriv F M).eval w) F.one ∧
          ((simCRANonTriv F M).eval w = F.one ↔ IsRunWord M w) := by
        intro w; by_cases hpre : IsPreRunWord M w
        · exact lemma10_preRun F M hih hpre
        · have hnotAcc : ¬ (preRunDFA M).accepts w := fun hacc => hpre ((preRunDFA_accepts_iff M w).mp hacc)
          have hstateEq : ((simCRANonTriv F M).run w).1 = (preRunDFA M).eval w :=
            (simCRANonTriv F M).runFrom_fst_eq_rs59DFA preRunAccept .init _ w
          have hout : (simCRANonTriv F M).eval w = F.rejectVal := by
            unfold CopylessLinearCRA.eval; dsimp only; rw [hstateEq]
            unfold RS59DFA.accepts at hnotAcc
            cases hq : (preRunDFA M).eval w <;> rw [hq] at hnotAcc
            all_goals first | rfl | (exfalso; exact hnotAcc rfl)
          rw [hout]
          refine ⟨F.rejectVal_le_one, ⟨fun h => absurd h F.rejectVal_ne_one, fun hrun => ?_⟩⟩
          obtain ⟨blocks, nLast, hw, hbl, _⟩ := (isRunWord_iff_preRun_and_arith M hih w).mp hrun
          exact absurd ⟨blocks, nLast, hw, hbl⟩ hpre
      exact ⟨fun w => (hcomb w).1, fun w => (hcomb w).2⟩
  refine ⟨hmain.1, hmain.2,
    ⟨fun hall ⟨steps, vEnd, hrun⟩ => (hall _).2 ((hmain.2 _).mpr ⟨steps, vEnd, hrun, rfl⟩),
     fun hno w => ⟨hmain.1 w, fun heq => by
       obtain ⟨steps, vEnd, hrun, _⟩ := (hmain.2 w).mp heq; exact hno ⟨steps, vEnd, hrun⟩⟩⟩⟩

/-! ## Section 3: Concrete `Primcodable` 3-Register CRAs and Full Undecidability (Theorem 3) -/

/-- `Primcodable` instance for `MinPlusInt` via `MinPlusInt ≃ Option ℤ`. -/
def minPlusIntEquiv : MinPlusInt ≃ Option ℤ where
  toFun | .finite z => some z | .top => none
  invFun | some z => .finite z | none => .top
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- `Primcodable` instance for `MinPlusInt`. -/
instance instPrimcodableMinPlusInt : Primcodable MinPlusInt :=
  Primcodable.ofEquiv (Option ℤ) minPlusIntEquiv

/-- Concrete single-register update over weight type `W` (3 registers):
either `none` = reset `val`, or `some (c0, c1, c2)` = linear combination. -/
abbrev ConcreteUpd1 (W : Type) := W ⊕ (W × W × W)

/-- Concrete 3-register update triple. -/
abbrev ConcreteUpd3 (W : Type) := ConcreteUpd1 W × ConcreteUpd1 W × ConcreteUpd1 W

/-- Concrete output function over weight type `W` (3 registers). -/
abbrev ConcreteOut3 (W : Type) := W ⊕ (W × W × W)

/-- Concrete transition-table entry for one state over the 8-letter alphabet `DRSym`:
`(outFn, trans_list)` where `trans_list` has 8 `(nextState, upd3)` entries indexed by `symIdx`. -/
abbrev ConcreteState3 (W : Type) := ConcreteOut3 W × List (ℕ × ConcreteUpd3 W)

/-- Concrete finite-state 3-register CRA over `DRSym` with weight representation `W`. -/
structure ConcreteCRA3 (W : Type) : Type where
  -- Initial 3-register valuation `(x₀, y₀, z₀)`.
  initRegs : W × W × W
  -- Finite list of state entries (state `0` is initial).
  states : List (ConcreteState3 W)

/-- Equivalence `ConcreteCRA3 W ≃ (W × W × W) × List (ConcreteState3 W)`. -/
def concreteCRA3Equiv (W : Type) :
    ConcreteCRA3 W ≃ (W × W × W) × List (ConcreteState3 W) where
  toFun A := (A.initRegs, A.states)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Primcodable` instance for `ConcreteCRA3 W` whenever `[Primcodable W]`. -/
instance instPrimcodableConcreteCRA3 {W : Type} [Primcodable W] :
    Primcodable (ConcreteCRA3 W) :=
  Primcodable.ofEquiv _ (concreteCRA3Equiv W)

/-- Canonical index `0..5` of a `DROp`. -/
def opIdx : DROp → ℕ
  | .inc1 => 0 | .inc2 => 1 | .dec1 => 2 | .dec2 => 3 | .test1 => 4 | .test2 => 5

/-- Canonical index `0..7` of a `DRSym`. -/
def symIdx : DRSym → ℕ
  | .op t => opIdx t
  | .a => 6
  | .hash => 7

/-- Fixed 6-element list of all `DROp`s in `opIdx` order. -/
def allDROps : List DROp := [.inc1, .inc2, .dec1, .dec2, .test1, .test2]

/-- Fixed 8-element list of all `DRSym`s in `symIdx` order. -/
def allDRSyms : List DRSym :=
  [.op .inc1, .op .inc2, .op .dec1, .op .dec2, .op .test1, .op .test2, .a, .hash]

/-- Fixed 6-element list of all `Fin 6` remainders. -/
def allFin6 : List (Fin 6) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]

/-- Lookup of `allDRSyms[symIdx s]? = some s`. -/
theorem allDRSyms_getElem_symIdx (s : DRSym) : allDRSyms[symIdx s]? = some s := by
  cases s with | op t => cases t <;> rfl | a => rfl | hash => rfl

/-- Decode a `ConcreteUpd1 W` into `RegUpdate K 3` via weight interpretation `dec : W → K`. -/
def decodeUpd1 {W K : Type} (dec : W → K) : ConcreteUpd1 W → RegUpdate K 3
  | .inl v => .reset (dec v)
  | .inr (c0, c1, c2) => .linear (fun | ⟨0, _⟩ => dec c0 | ⟨1, _⟩ => dec c1 | ⟨2, _⟩ => dec c2)

/-- Decode a `ConcreteUpd3 W` into `Fin 3 → RegUpdate K 3`. -/
def decodeUpd3 {W K : Type} (dec : W → K) (u : ConcreteUpd3 W) : Fin 3 → RegUpdate K 3
  | ⟨0, _⟩ => decodeUpd1 dec u.1 | ⟨1, _⟩ => decodeUpd1 dec u.2.1 | ⟨2, _⟩ => decodeUpd1 dec u.2.2

/-- Decode a `ConcreteOut3 W` into `OutputFn K 3`. -/
def decodeOut3 {W K : Type} (dec : W → K) : ConcreteOut3 W → OutputFn K 3
  | .inl v => .const (dec v)
  | .inr (c0, c1, c2) => .linear (fun | ⟨0, _⟩ => dec c0 | ⟨1, _⟩ => dec c1 | ⟨2, _⟩ => dec c2)

/-- Encode a `RegUpdate K 3` into `ConcreteUpd1 W` via `enc : K → W`. -/
def encodeUpd1 {W K : Type} (enc : K → W) : RegUpdate K 3 → ConcreteUpd1 W
  | .reset v => .inl (enc v)
  | .linear c => .inr (enc (c 0), enc (c 1), enc (c 2))

/-- Encode `Fin 3 → RegUpdate K 3` into `ConcreteUpd3 W`. -/
def encodeUpd3 {W K : Type} (enc : K → W) (u : Fin 3 → RegUpdate K 3) : ConcreteUpd3 W :=
  (encodeUpd1 enc (u 0), encodeUpd1 enc (u 1), encodeUpd1 enc (u 2))

/-- Encode `OutputFn K 3` into `ConcreteOut3 W`. -/
def encodeOut3 {W K : Type} (enc : K → W) : OutputFn K 3 → ConcreteOut3 W
  | .const v => .inl (enc v)
  | .linear c => .inr (enc (c 0), enc (c 1), enc (c 2))

/-- Round-trip property for `decodeUpd3 ∘ encodeUpd3`. -/
theorem decodeUpd3_encodeUpd3 {W K : Type} {enc : K → W} {dec : W → K}
    (hinv : ∀ x, dec (enc x) = x) (u : Fin 3 → RegUpdate K 3) :
    decodeUpd3 dec (encodeUpd3 enc u) = u := by
  have h1 : ∀ r : RegUpdate K 3, decodeUpd1 dec (encodeUpd1 enc r) = r := fun r => by
    cases r with
    | reset v => simp [encodeUpd1, decodeUpd1, hinv]
    | linear c => simp only [encodeUpd1, decodeUpd1]; congr 1; funext j; fin_cases j <;> simp [hinv]
  funext i; fin_cases i <;> exact h1 _

/-- Round-trip property for `decodeOut3 ∘ encodeOut3`. -/
theorem decodeOut3_encodeOut3 {W K : Type} {enc : K → W} {dec : W → K}
    (hinv : ∀ x, dec (enc x) = x) (o : OutputFn K 3) :
    decodeOut3 dec (encodeOut3 enc o) = o := by
  cases o with
  | const v => simp [encodeOut3, decodeOut3, hinv]
  | linear c => simp only [encodeOut3, decodeOut3]; congr 1; funext j; fin_cases j <;> simp [hinv]

/-- Strict copylessness predicate on every transition entry of a `ConcreteCRA3 W`. -/
def ConcreteCRA3.IsCopylessAll {W K : Type} (S : CRASemiring K) (dec : W → K)
    (A : ConcreteCRA3 W) : Prop :=
  ∀ st ∈ A.states, ∀ tr ∈ st.2, IsCopyless S (decodeUpd3 dec tr.2)

/-- Deterministic execution of a `ConcreteCRA3 W` over semiring `S` via weight decoder `dec`. -/
def ConcreteCRA3.runFrom {W K : Type} (S : CRASemiring K) (dec : W → K)
    (A : ConcreteCRA3 W) : ℕ → (Fin 3 → K) → List DRSym → ℕ × (Fin 3 → K)
  | s, σ, [] => (s, σ)
  | s, σ, sym :: w =>
    match A.states[s]? with
    | none => (s, σ)
    | some st =>
      match st.2[symIdx sym]? with
      | none => (s, σ)
      | some (s', u) => A.runFrom S dec s' (fun i => evalRegUpdate S (decodeUpd3 dec u i) σ) w

/-- Quantitative output of a `ConcreteCRA3 W` on word `w` (default `S.zero` on missing state). -/
def ConcreteCRA3.eval {W K : Type} (S : CRASemiring K) (dec : W → K)
    (A : ConcreteCRA3 W) (w : List DRSym) : K :=
  let res := A.runFrom S dec 0 (sfVec3 (dec A.initRegs.1) (dec A.initRegs.2.1) (dec A.initRegs.2.2)) w
  match A.states[res.1]? with
  | none => S.zero
  | some st => evalOutput S (decodeOut3 dec st.1) res.2

/-- Nonnegative rational decoding `(num, den) ↦ num / (den + 1) ∈ ℚ_{≥0}`. -/
def nnRatOfPair (p : ℕ × ℕ) : NNRat :=
  ⟨(p.1 : ℚ) / ((p.2 : ℚ) + 1), by positivity⟩

/-- Nonnegative rational encoding `q ↦ (q.val.num.toNat, q.val.den - 1)`. -/
def nnRatToPair (q : NNRat) : ℕ × ℕ :=
  (q.val.num.toNat, q.val.den - 1)

/-- Round-trip `nnRatOfPair (nnRatToPair q) = q` for every `q : NNRat`. -/
theorem nnRatOfPair_toPair (q : NNRat) : nnRatOfPair (nnRatToPair q) = q := by
  apply NNRat.ext
  unfold nnRatOfPair nnRatToPair
  have hdenPos : 0 < q.val.den := q.val.den_pos
  have hnumNonneg : 0 ≤ q.val.num := Rat.num_nonneg.mpr q.nonneg
  have hcastNum : ((q.val.num.toNat : ℕ) : ℚ) = (q.val.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hnumNonneg
  have hcastDen : (((q.val.den - 1 : ℕ) : ℚ) + 1) = (q.val.den : ℚ) := by
    have : (q.val.den - 1) + 1 = q.val.den := Nat.sub_add_cancel hdenPos
    exact_mod_cast this
  change ((q.val.num.toNat : ℕ) : ℚ) / (((q.val.den - 1 : ℕ) : ℚ) + 1) = q.val
  rw [hcastNum, hcastDen]
  exact Rat.num_div_den q.val

/-- **Universality Problem for 3-Register Min-Plus CRAs (Section 2.2, p. 40:4):**
`A` is strictly copyless and `A(w) < 0` for all words `w`. -/
def MinPlus3CRAUniversal : Set (ConcreteCRA3 MinPlusInt) :=
  { A | A.IsCopylessAll MinPlusInt.minPlusSemiring id ∧
        ∀ w, MinPlusInt.minPlusSemifield.lt (A.eval MinPlusInt.minPlusSemiring id w) (.finite 0) }

/-- **Universality Problem for 3-Register Plus-Times CRAs (Section 2.2, p. 40:4):**
`A` is strictly copyless over `ℚ_{≥0}` and `A(w) > 1` for all words `w`. -/
def PlusTimes3CRAUniversal : Set (ConcreteCRA3 (ℕ × ℕ)) :=
  { A | A.IsCopylessAll NNRat.plusTimesSemiring nnRatOfPair ∧
        ∀ w, 1 < (A.eval NNRat.plusTimesSemiring nnRatOfPair w).val }

/-- Canonical flat index of `PreRunState (Fin numQ)` into `0 .. 26 + 516 * numQ - 1`. -/
def encodePreRunState {numQ : ℕ} : PreRunState (Fin numQ) → ℕ
  | .init => 0
  | .dead => 1
  | .lastWaitA par t => 2 + (if par then 6 else 0) + opIdx t
  | .lastReadA par t => 14 + (if par then 6 else 0) + opIdx t
  | .firstWaitA t q => 26 + 516 * q.val + opIdx t
  | .firstDone t q => 26 + 516 * q.val + 6 + opIdx t
  | .midWaitA par tp tc q =>
      26 + 516 * q.val + 12 + (if par then 36 else 0) + 6 * opIdx tp + opIdx tc
  | .midReadA par tp tc q rem =>
      26 + 516 * q.val + 84 +
        ((if par then 36 else 0) + 6 * opIdx tp + opIdx tc) * 6 + rem.val

/-- Tags for the 516 states inside slice `q` (`firstWaitA`, `firstDone`, `midWaitA`, `midReadA`). -/
inductive SliceTag : Type where
  -- `firstWaitA t q`.
  | firstWaitA (t : DROp)
  -- `firstDone t q`.
  | firstDone (t : DROp)
  -- `midWaitA par tp tc q`.
  | midWaitA (par : Bool) (tp tc : DROp)
  -- `midReadA par tp tc q rem`.
  | midReadA (par : Bool) (tp tc : DROp) (rem : Fin 6)
  deriving DecidableEq

/-- Reconstruct a `PreRunState (Fin numQ)` from `(tag, q)`. -/
def SliceTag.toState {numQ : ℕ} (q : Fin numQ) : SliceTag → PreRunState (Fin numQ)
  | .firstWaitA t => .firstWaitA t q
  | .firstDone t => .firstDone t q
  | .midWaitA par tp tc => .midWaitA par tp tc q
  | .midReadA par tp tc rem => .midReadA par tp tc q rem

/-- Fixed 516-element list of all `SliceTag`s in exact `encodePreRunState` offset order. -/
def allSliceTags : List SliceTag :=
  allDROps.map .firstWaitA ++
  allDROps.map .firstDone ++
  ([false, true].flatMap fun par =>
    allDROps.flatMap fun tp => allDROps.map fun tc => .midWaitA par tp tc) ++
  ([false, true].flatMap fun par =>
    allDROps.flatMap fun tp =>
      allDROps.flatMap fun tc => allFin6.map fun rem => .midReadA par tp tc rem)

/-- Fixed 26-element list of `q`-independent states (`init`, `dead`, `lastWaitA`, `lastReadA`). -/
def basePreRunStates (numQ : ℕ) : List (PreRunState (Fin numQ)) :=
  [.init, .dead] ++
  ([false, true].flatMap fun par => allDROps.map fun t => .lastWaitA par t) ++
  ([false, true].flatMap fun par => allDROps.map fun t => .lastReadA par t)

/-- Full ordered enumeration of `PreRunState (Fin numQ)`. -/
def allPreRunStates (numQ : ℕ) : List (PreRunState (Fin numQ)) :=
  basePreRunStates numQ ++
    (List.finRange numQ).flatMap (fun q => allSliceTags.map (SliceTag.toState q))

/-- Uniform block lookup in `xs.flatMap f` when every fiber has constant length `c`. -/
theorem list_flatMap_getElem_uniform {α β : Type} (c : ℕ) (xs : List β) (f : β → List α)
    (hf : ∀ x ∈ xs, (f x).length = c) (i k : ℕ) (hi : i < xs.length) (hk : k < c) :
    (xs.flatMap f)[c * i + k]? = (f xs[i])[k]? := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    have hfx : (f x).length = c := hf x List.mem_cons_self
    cases i with
    | zero =>
      simp only [mul_zero, zero_add, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by omega)]
    | succ i =>
      simp only [List.flatMap_cons, List.getElem_cons_succ, Nat.mul_succ]
      rw [List.getElem?_append_right (by omega), hfx,
          show c * i + c + k - c = c * i + k by omega]
      exact ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) i (Nat.lt_of_succ_lt_succ hi)

/-- `allSliceTags` has length `516` and places every tag at its exact offset. -/
theorem allSliceTags_spec :
    allSliceTags.length = 516 ∧
    (∀ t : DROp, allSliceTags[opIdx t]? = some (.firstWaitA t)) ∧
    (∀ t : DROp, allSliceTags[6 + opIdx t]? = some (.firstDone t)) ∧
    (∀ (par : Bool) (tp tc : DROp),
      allSliceTags[12 + (if par then 36 else 0) + 6 * opIdx tp + opIdx tc]? =
        some (.midWaitA par tp tc)) ∧
    (∀ (par : Bool) (tp tc : DROp) (rem : Fin 6),
      allSliceTags[84 + ((if par then 36 else 0) + 6 * opIdx tp + opIdx tc) * 6 + rem.val]? =
        some (.midReadA par tp tc rem)) := by
  set L1 := allDROps.map SliceTag.firstWaitA
  set L2 := allDROps.map SliceTag.firstDone
  set L3 := [false, true].flatMap fun par =>
    allDROps.flatMap fun tp => allDROps.map fun tc => SliceTag.midWaitA par tp tc
  set L4 := [false, true].flatMap fun par =>
    allDROps.flatMap fun tp =>
      allDROps.flatMap fun tc => allFin6.map fun rem => SliceTag.midReadA par tp tc rem
  have hfin6 : allFin6.length = 6 := rfl
  have h1len : L1.length = 6 := rfl
  have h2len : L2.length = 6 := rfl
  have h3len : L3.length = 72 := by simp [L3, allDROps]
  have h4len : L4.length = 432 := by
    simp only [L4, allDROps, List.flatMap_cons, List.flatMap_nil, List.append_nil,
               List.length_append, List.length_map, hfin6]
  have hL : allSliceTags = ((L1 ++ L2) ++ L3) ++ L4 := rfl
  have hopLt : ∀ t : DROp, opIdx t < 6 := fun t => by cases t <;> decide
  have hopElem : ∀ t : DROp, allDROps[opIdx t]'(hopLt t) = t := fun t => by cases t <;> rfl
  have hboolIdx : ∀ (b : Bool), (if b then 1 else 0) < ([false, true] : List Bool).length :=
    fun b => by cases b <;> decide
  have hboolElem : ∀ (b : Bool), ([false, true] : List Bool)[if b then 1 else 0]'(hboolIdx b) = b :=
    fun b => by cases b <;> rfl
  refine ⟨by rw [hL]; simp [h1len, h2len, h3len, h4len], ?_, ?_, ?_, ?_⟩
  · intro t
    rw [hL, List.getElem?_append_left (by simp [h1len, h2len, h3len]; have := hopLt t; omega),
        List.getElem?_append_left (by simp [h1len, h2len]; have := hopLt t; omega),
        List.getElem?_append_left (by rw [h1len]; exact hopLt t)]
    cases t <;> rfl
  · intro t
    rw [hL, List.getElem?_append_left (by simp [h1len, h2len, h3len]; have := hopLt t; omega),
        List.getElem?_append_left (by simp [h1len, h2len]; have := hopLt t; omega),
        List.getElem?_append_right (by rw [h1len]; omega), h1len,
        show 6 + opIdx t - 6 = opIdx t by omega]
    cases t <;> rfl
  · intro par tp tc
    have htp := hopLt tp; have htc := hopLt tc
    set idx := (if par then 36 else 0) + 6 * opIdx tp + opIdx tc
    have hidx : idx < 72 := by cases par <;> simp [idx] <;> omega
    rw [hL, show 12 + (if par then 36 else 0) + 6 * opIdx tp + opIdx tc = 12 + idx by omega,
        List.getElem?_append_left (by simp [h1len, h2len, h3len]; omega),
        List.getElem?_append_right (by simp [h1len, h2len]),
        show (L1 ++ L2).length = 12 by simp [h1len, h2len], show 12 + idx - 12 = idx by omega,
        (show idx = 36 * (if par then 1 else 0) + (6 * opIdx tp + opIdx tc) by
          cases par <;> simp [idx, Nat.add_assoc])]
    rw [list_flatMap_getElem_uniform 36 [false, true] _ (fun _ _ => by simp [allDROps]) _ _ (hboolIdx par) (by omega),
        hboolElem par, list_flatMap_getElem_uniform 6 allDROps _ (fun _ _ => rfl) _ _ htp htc, hopElem tp]
    cases tc <;> rfl
  · intro par tp tc rem
    have htp := hopLt tp; have htc := hopLt tc; have hrm := rem.isLt
    set idx := ((if par then 36 else 0) + 6 * opIdx tp + opIdx tc) * 6 + rem.val
    have hidx : idx < 432 := by cases par <;> simp [idx] <;> omega
    rw [hL, show 84 + ((if par then 36 else 0) + 6 * opIdx tp + opIdx tc) * 6 + rem.val = 84 + idx by omega,
        List.getElem?_append_right (by simp [h1len, h2len, h3len]),
        show ((L1 ++ L2) ++ L3).length = 84 by simp [h1len, h2len, h3len], show 84 + idx - 84 = idx by omega,
        show idx = 216 * (if par then 1 else 0) + (36 * opIdx tp + (6 * opIdx tc + rem.val)) by
          cases par <;> simp [idx] <;> omega]
    have h36 : ∀ (b : Bool) (t : DROp),
        (allDROps.flatMap fun tc' => allFin6.map fun r => SliceTag.midReadA b t tc' r).length = 36 :=
      fun _ _ => by simp only [allDROps, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                               List.length_append, List.length_map, hfin6]
    have h216 : ∀ b : Bool, (allDROps.flatMap fun tp' =>
        allDROps.flatMap fun tc' => allFin6.map fun r => SliceTag.midReadA b tp' tc' r).length = 216 :=
      fun b => by simp only [allDROps, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                             List.length_append, List.length_map, hfin6]
    rw [list_flatMap_getElem_uniform 216 [false, true] _ (fun b _ => h216 b) _ _ (hboolIdx par) (by omega),
        hboolElem par, list_flatMap_getElem_uniform 36 allDROps _ (fun t _ => h36 par t) _ _ htp (by omega),
        hopElem tp, list_flatMap_getElem_uniform 6 allDROps _ (fun _ _ => rfl) _ _ htc hrm, hopElem tc]
    fin_cases rem <;> rfl

/-- Lookup lemma: `(allPreRunStates numQ)[encodePreRunState s]? = some s`. -/
theorem allPreRunStates_getElem_encode {numQ : ℕ} (s : PreRunState (Fin numQ)) :
    (allPreRunStates numQ)[encodePreRunState s]? = some s := by
  have hbaseLen : (basePreRunStates numQ).length = 26 := by simp [basePreRunStates, allDROps]
  have hslice : ∀ (q : Fin numQ) (off : ℕ), off < 516 →
      (allPreRunStates numQ)[26 + 516 * q.val + off]? =
        (allSliceTags[off]?).map (SliceTag.toState q) := by
    intro q off hoff
    unfold allPreRunStates
    rw [List.getElem?_append_right (by rw [hbaseLen]; omega), hbaseLen,
        show 26 + 516 * q.val + off - 26 = 516 * q.val + off by omega,
        list_flatMap_getElem_uniform 516 (List.finRange numQ) _
          (fun _ _ => by rw [List.length_map]; exact allSliceTags_spec.1) q.val off (by simp) hoff,
        List.getElem_finRange, List.getElem?_map]; rfl
  cases s with
  | init => rfl
  | dead => rfl
  | lastWaitA par t =>
    rw [allPreRunStates, encodePreRunState,
        List.getElem?_append_left (by rw [hbaseLen]; cases par <;> cases t <;> decide)]
    cases par <;> cases t <;> rfl
  | lastReadA par t =>
    rw [allPreRunStates, encodePreRunState,
        List.getElem?_append_left (by rw [hbaseLen]; cases par <;> cases t <;> decide)]
    cases par <;> cases t <;> rfl
  | firstWaitA t q =>
    rw [encodePreRunState, hslice q (opIdx t) (by cases t <;> decide), allSliceTags_spec.2.1 t]; rfl
  | firstDone t q =>
    rw [show encodePreRunState (.firstDone t q) = 26 + 516 * q.val + (6 + opIdx t) by
          simp [encodePreRunState]; omega,
        hslice q (6 + opIdx t) (by cases t <;> decide), allSliceTags_spec.2.2.1 t]; rfl
  | midWaitA par tp tc q =>
    set off := 12 + (if par then 36 else 0) + 6 * opIdx tp + opIdx tc
    rw [show encodePreRunState (.midWaitA par tp tc q) = 26 + 516 * q.val + off by
          simp [encodePreRunState, off]; omega,
        hslice q off (by cases par <;> cases tp <;> cases tc <;> decide),
        allSliceTags_spec.2.2.2.1 par tp tc]; rfl
  | midReadA par tp tc q rem =>
    set off := 84 + ((if par then 36 else 0) + 6 * opIdx tp + opIdx tc) * 6 + rem.val
    rw [show encodePreRunState (.midReadA par tp tc q rem) = 26 + 516 * q.val + off by
          simp [encodePreRunState, off]; omega,
        hslice q off (by cases par <;> cases tp <;> cases tc <;> fin_cases rem <;> decide),
        allSliceTags_spec.2.2.2.2 par tp tc rem]; rfl

/-- Compile any `Minsky2CM` into a concrete `ConcreteCRA3 W` simulating
`simCRANonTriv F (normalizeMinsky2CM M)`. -/
def compileCRA3 {W K : Type} (F : OrderedPeakSemifield K) (enc : K → W)
    (M : Minsky2CM) : ConcreteCRA3 W :=
  let N := normalizeMinsky2CM M
  let mkEntry (s : PreRunState (Fin (M.prog.length + 2))) : ConcreteState3 W :=
    (encodeOut3 enc (simOutFn F s),
     allDRSyms.map fun sym =>
       (encodePreRunState (preRunStep N s sym), encodeUpd3 enc (simTransUpd F s sym)))
  { initRegs := (enc F.one, enc F.one, enc F.one)
    states := (allPreRunStates (M.prog.length + 2)).map mkEntry }

/-- Exact semantic equivalence and copylessness of `compileCRA3 F enc M`. -/
theorem compileCRA3_spec {W K : Type} (F : OrderedPeakSemifield K) (enc : K → W) (dec : W → K)
    (hinv : ∀ x, dec (enc x) = x) (M : Minsky2CM) :
    (compileCRA3 F enc M).IsCopylessAll F.toCRASemiring dec ∧
    (∀ w, (compileCRA3 F enc M).eval F.toCRASemiring dec w =
      (simCRANonTriv F (normalizeMinsky2CM M)).eval w) := by
  have hcop : (compileCRA3 F enc M).IsCopylessAll F.toCRASemiring dec := by
    intro st hst tr htr
    simp only [compileCRA3, List.mem_map] at hst
    obtain ⟨s, _, rfl⟩ := hst
    simp only [List.mem_map] at htr
    obtain ⟨sym, _, rfl⟩ := htr
    rw [decodeUpd3_encodeUpd3 hinv]
    exact isCopyless_simTransUpd F s sym
  have hrun : ∀ (s : PreRunState (Fin (M.prog.length + 2))) (σ : Fin 3 → K) (w : List DRSym),
      (compileCRA3 F enc M).runFrom F.toCRASemiring dec (encodePreRunState s) σ w =
        (encodePreRunState ((simCRANonTriv F (normalizeMinsky2CM M)).runFrom s σ w).1,
         ((simCRANonTriv F (normalizeMinsky2CM M)).runFrom s σ w).2) := by
    intro s σ w
    induction w generalizing s σ with
    | nil => rfl
    | cons sym w ih =>
      unfold ConcreteCRA3.runFrom
      have hst : (compileCRA3 F enc M).states[encodePreRunState s]? =
          some (encodeOut3 enc (simOutFn F s),
            allDRSyms.map fun sym' =>
              (encodePreRunState (preRunStep (normalizeMinsky2CM M) s sym'),
               encodeUpd3 enc (simTransUpd F s sym'))) := by
        unfold compileCRA3
        rw [List.getElem?_map, allPreRunStates_getElem_encode]
        rfl
      rw [hst]
      simp only [List.getElem?_map, allDRSyms_getElem_symIdx, Option.map_some]
      have hupd : (fun i => evalRegUpdate F.toCRASemiring
          (decodeUpd3 dec (encodeUpd3 enc (simTransUpd F s sym)) i) σ) =
          ((simCRANonTriv F (normalizeMinsky2CM M)).runStep s σ sym).2 := by
        rw [decodeUpd3_encodeUpd3 hinv]; rfl
      rw [hupd]
      exact ih (preRunStep (normalizeMinsky2CM M) s sym) _
  refine ⟨hcop, fun w => ?_⟩
  unfold ConcreteCRA3.eval CopylessLinearCRA.eval CopylessLinearCRA.run
  dsimp only
  have hinitσ : sfVec3 (dec (enc F.one)) (dec (enc F.one)) (dec (enc F.one)) =
      (simCRANonTriv F (normalizeMinsky2CM M)).initRegs := by
    funext i; fin_cases i <;> simp [sfVec3, simCRANonTriv, hinv]
  have hinit0 : (compileCRA3 F enc M).initRegs = (enc F.one, enc F.one, enc F.one) := rfl
  rw [hinit0, hinitσ,
      show (0 : ℕ) = encodePreRunState (.init : PreRunState (Fin (M.prog.length + 2))) from rfl,
      hrun .init _ w]
  unfold compileCRA3
  rw [List.getElem?_map, allPreRunStates_getElem_encode]
  simp only [Option.map_some, decodeOut3_encodeOut3 hinv]
  rfl

/-- Helper: mapping a fixed constant list `L` through a pointwise `Primrec` function is `Primrec`. -/
private theorem primrec_map_const {α β γ : Type} [Primcodable α] [Primcodable γ]
    (L : List β) {f : α → β → γ} (hf : ∀ b ∈ L, Primrec (fun a => f a b)) :
    Primrec (fun a => L.map (f a)) := by
  induction L with
  | nil => exact Primrec.const []
  | cons b rest ih =>
    exact Primrec.list_cons.comp (hf b List.mem_cons_self)
      (ih fun x hx => hf x (List.mem_cons_of_mem _ hx))

/-- `normTargetVal M pc := (normTarget M pc).val` is primitive recursive in `(M, pc)`. -/
private theorem primrec_normTargetVal :
    Primrec (fun p : Minsky2CM × ℕ => (normTarget p.1 p.2).val) := by
  have hprog : Primrec (fun M : Minsky2CM => M.prog) :=
    Primrec.of_equiv (α := List (MinskyInstr 2)) (e := minsky2CMEquiv)
  have hlen : Primrec (fun p : Minsky2CM × ℕ => p.1.prog.length) :=
    Primrec.list_length.comp (hprog.comp Primrec.fst)
  have hget : Primrec (fun p : Minsky2CM × ℕ => p.1.prog[p.2]?) :=
    Primrec.list_getElem?.comp (hprog.comp Primrec.fst) Primrec.snd
  have heq : Primrec (fun ins : MinskyInstr 2 => minskyInstr2Equiv ins) :=
    Primrec.of_equiv (α := Option ((Bool × ℕ) ⊕ (Bool × ℕ × ℕ))) (e := minskyInstr2Equiv)
  have hmap : Primrec (fun p : Minsky2CM × ℕ =>
      (p.1.prog[p.2]?.bind (fun ins => minskyInstr2Equiv ins)).isSome) :=
    Primrec.option_isSome.comp (Primrec.option_bind hget (heq.comp Primrec.snd))
  have hcond : PrimrecPred (fun p : Minsky2CM × ℕ =>
      (p.1.prog[p.2]?.bind (fun ins => minskyInstr2Equiv ins)).isSome = true ∧
        p.2 < p.1.prog.length) :=
    (Primrec.eq.comp hmap (Primrec.const true)).and (Primrec.nat_lt.comp Primrec.snd hlen)
  refine (Primrec.ite hcond Primrec.snd hlen).of_eq fun ⟨M, pc⟩ => ?_
  unfold normTarget
  cases h : M.prog[pc]? with
  | none => simp
  | some ins =>
    cases ins with
    | halt => simp [minskyInstr2Equiv]
    | inc r next => fin_cases r <;> (by_cases hlt : pc < M.prog.length <;> simp [hlt, minskyInstr2Equiv])
    | decJump r nz ns => fin_cases r <;> (by_cases hlt : pc < M.prog.length <;> simp [hlt, minskyInstr2Equiv])

/-- Transition target index `((normalizeMinsky2CM M).trans q t).map Fin.val` is primitive
recursive in `(M, q)` for every fixed `t : DROp`. -/
private theorem primrec_normTransVal (t : DROp) :
    Primrec (fun p : Minsky2CM × ℕ =>
      if h : p.2 < p.1.prog.length + 2 then
        ((normalizeMinsky2CM p.1).trans ⟨p.2, h⟩ t).map Fin.val
      else none) := by
  have hprog : Primrec (fun M : Minsky2CM => M.prog) :=
    Primrec.of_equiv (α := List (MinskyInstr 2)) (e := minsky2CMEquiv)
  have hlen : Primrec (fun p : Minsky2CM × ℕ => p.1.prog.length) :=
    Primrec.list_length.comp (hprog.comp Primrec.fst)
  have hnt0 : Primrec (fun p : Minsky2CM × ℕ => (normTarget p.1 0).val) :=
    primrec_normTargetVal.comp (Primrec.fst.pair (Primrec.const 0))
  have hget : Primrec (fun p : Minsky2CM × ℕ => p.1.prog[p.2]?) :=
    Primrec.list_getElem?.comp (hprog.comp Primrec.fst) Primrec.snd
  have heqIns : Primrec (fun ins : MinskyInstr 2 => minskyInstr2Equiv ins) :=
    Primrec.of_equiv (α := Option ((Bool × ℕ) ⊕ (Bool × ℕ × ℕ))) (e := minskyInstr2Equiv)
  have hraw : Primrec (fun p : Minsky2CM × ℕ =>
      p.1.prog[p.2]?.bind (fun ins => minskyInstr2Equiv ins)) :=
    Primrec.option_bind hget (heqIns.comp Primrec.snd)
  have hoptMatch : ∀ {α : Type} [Primcodable α] (cond : Prop) [Decidable cond]
      {g : α → ℕ}, Primrec g → Primrec (fun x : α => if cond then some (g x) else none) := by
    intro α _ cond _ g hg
    by_cases h : cond
    · simp only [h, ↓reduceIte]; exact Primrec.option_some.comp hg
    · simp only [h, ↓reduceIte]; exact Primrec.const none
  have h1 : Primrec (fun px : (Minsky2CM × ℕ) × (Bool × ℕ) =>
      if px.2.1 = true then (if t = DROp.inc2 then some (normTarget px.1.1 px.2.2).val else none)
      else (if t = DROp.inc1 then some (normTarget px.1.1 px.2.2).val else none)) :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
      (hoptMatch _ (primrec_normTargetVal.comp ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp Primrec.snd))))
      (hoptMatch _ (primrec_normTargetVal.comp ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp Primrec.snd))))
  have h2 : Primrec (fun px : (Minsky2CM × ℕ) × (Bool × ℕ × ℕ) =>
      if px.2.1 = true then
        (if t = DROp.test2 then some (normTarget px.1.1 px.2.2.1).val
         else if t = DROp.dec2 then some (normTarget px.1.1 px.2.2.2).val else none)
      else
        (if t = DROp.test1 then some (normTarget px.1.1 px.2.2.1).val
         else if t = DROp.dec1 then some (normTarget px.1.1 px.2.2.2).val else none)) := by
    have h2b : ∀ (tZ tS : DROp), Primrec (fun px : (Minsky2CM × ℕ) × (Bool × ℕ × ℕ) =>
        if t = tZ then some (normTarget px.1.1 px.2.2.1).val
        else if t = tS then some (normTarget px.1.1 px.2.2.2).val else none) := by
      intro tZ tS
      by_cases ht : t = tZ
      · simp only [ht, ↓reduceIte]
        exact Primrec.option_some.comp (primrec_normTargetVal.comp
          ((Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      · simp only [ht, ↓reduceIte]
        exact hoptMatch _ (primrec_normTargetVal.comp
          ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
      (h2b .test2 .dec2) (h2b .test1 .dec1)
  have hbodySome : Primrec₂ (fun (p : Minsky2CM × ℕ) (x : (Bool × ℕ) ⊕ (Bool × ℕ × ℕ)) =>
      match x with
      | .inl (b, next) =>
          if b = true then (if t = DROp.inc2 then some (normTarget p.1 next).val else none)
          else (if t = DROp.inc1 then some (normTarget p.1 next).val else none)
      | .inr (b, nz, ns) =>
          if b = true then
            (if t = DROp.test2 then some (normTarget p.1 nz).val
             else if t = DROp.dec2 then some (normTarget p.1 ns).val else none)
          else
            (if t = DROp.test1 then some (normTarget p.1 nz).val
             else if t = DROp.dec1 then some (normTarget p.1 ns).val else none)) := by
    refine (Primrec.sumCasesOn Primrec.snd
      (h1.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂
      (h2.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂).of_eq fun ⟨p, x⟩ => ?_
    rcases x with ⟨b, next⟩ | ⟨b, nz, ns⟩ <;> rfl
  have hbody := Primrec.option_casesOn hraw (hoptMatch (t = DROp.inc1) hlen) hbodySome
  have hfull := Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.succ.comp hlen))
    (hoptMatch (t = .test1 ∨ t = .dec1) hnt0)
    (Primrec.ite (Primrec.eq.comp Primrec.snd hlen) (Primrec.const none)
      (Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.succ.comp (Primrec.succ.comp hlen)))
        hbody (Primrec.const none)))
  refine hfull.of_eq fun ⟨M, q⟩ => ?_
  dsimp only
  by_cases h1 : q = M.prog.length + 1
  · subst h1; have hlt : M.prog.length + 1 < M.prog.length + 2 := by omega
    simp only [↓reduceIte, hlt, ↓reduceDIte]; unfold DRMinskyMachine.trans normalizeMinsky2CM
    cases t <;> simp
  · by_cases h2 : q = M.prog.length
    · subst h2; have hlt : M.prog.length < M.prog.length + 2 := by omega
      simp only [h1, ↓reduceIte, hlt, ↓reduceDIte]; unfold DRMinskyMachine.trans normalizeMinsky2CM; simp
    · by_cases hlt : q < M.prog.length + 2
      · simp only [h1, h2, hlt, ↓reduceIte, ↓reduceDIte]
        unfold DRMinskyMachine.trans normalizeMinsky2CM; simp only [h1, h2, ↓reduceIte]
        cases hget : M.prog[q]? with
        | none => cases t <;> simp
        | some ins =>
          cases ins with
          | halt => cases t <;> simp [minskyInstr2Equiv]
          | inc r next => fin_cases r <;> cases t <;> simp [minskyInstr2Equiv]
          | decJump r nz ns => fin_cases r <;> cases t <;> simp [minskyInstr2Equiv]
      · simp [h1, h2, hlt]

/-- `compileCRA3 F enc` is primitive recursive for every `[Primcodable W]`. -/
theorem primrec_compileCRA3 {W K : Type} [Primcodable W] (F : OrderedPeakSemifield K)
    (enc : K → W) : Primrec (compileCRA3 F enc) := by
  have hprog : Primrec (fun M : Minsky2CM => M.prog) :=
    Primrec.of_equiv (α := List (MinskyInstr 2)) (e := minsky2CMEquiv)
  have hlen : Primrec (fun M : Minsky2CM => M.prog.length) := Primrec.list_length.comp hprog
  have hnt0 : Primrec (fun M : Minsky2CM => (normTarget M 0).val) :=
    primrec_normTargetVal.comp (Primrec.id.pair (Primrec.const 0))
  have hltP : PrimrecPred (fun p : Minsky2CM × ℕ => p.2 < p.1.prog.length + 2) :=
    Primrec.nat_lt.comp Primrec.snd (Primrec.succ.comp (Primrec.succ.comp (hlen.comp Primrec.fst)))
  have hisHalt : PrimrecPred (fun p : Minsky2CM × ℕ => p.2 = p.1.prog.length) :=
    Primrec.eq.comp Primrec.snd (hlen.comp Primrec.fst)
  have hselfShift : ∀ off : ℕ, Primrec (fun p : Minsky2CM × ℕ =>
      if p.2 < p.1.prog.length + 2 then 26 + 516 * p.2 + off else 1) := fun off =>
    Primrec.ite hltP (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 26)
      (Primrec.nat_mul.comp (Primrec.const 516) Primrec.snd)) (Primrec.const off)) (Primrec.const 1)
  have hmkOpt : ∀ (off : ℕ) {f : Minsky2CM × ℕ → Option ℕ}, Primrec f →
      Primrec (fun p : Minsky2CM × ℕ => match f p with | some q' => 26 + 516 * q' + off | none => 1) := by
    intro off f hf
    refine (Primrec.option_casesOn hf (Primrec.const 1)
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 26)
        (Primrec.nat_mul.comp (Primrec.const 516) Primrec.snd)) (Primrec.const off)).to₂).of_eq
      fun p => by cases f p <;> rfl
  have hinitEntry : Primrec (fun M : Minsky2CM =>
      (encodeOut3 enc (simOutFn F (.init : PreRunState (Fin 1))),
       allDRSyms.map fun sym =>
         (encodePreRunState (preRunStep (normalizeMinsky2CM M) .init sym),
          encodeUpd3 enc (simTransUpd F (.init : PreRunState (Fin 1)) sym)))) := by
    refine Primrec.pair (Primrec.const _) (primrec_map_const allDRSyms fun sym _ =>
      Primrec.pair ?_ (Primrec.const _))
    cases sym with
    | a | hash => exact Primrec.const 1
    | op t₁ =>
      have htd : ∀ (t : DROp), (t = .test1 ∨ t = .dec1) →
          Primrec (fun M : Minsky2CM => encodePreRunState (preRunStep (normalizeMinsky2CM M) .init (.op t))) := by
        intro t ht
        refine (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 26)
          (Primrec.nat_mul.comp (Primrec.const 516) hnt0)) (Primrec.const (opIdx t))).of_eq fun M => ?_
        rcases ht with rfl | rfl <;> simp [preRunStep, DRMinskyMachine.trans, normalizeMinsky2CM, encodePreRunState]
      cases t₁ with
      | test1 => exact htd .test1 (Or.inl rfl)
      | dec1 => exact htd .dec1 (Or.inr rfl)
      | inc1 | inc2 | dec2 | test2 =>
        exact (Primrec.const 1).of_eq fun M => by
          simp [preRunStep, DRMinskyMachine.trans, normalizeMinsky2CM, encodePreRunState]
  let hbaseTail : List (ConcreteState3 W) :=
    ([PreRunState.dead] ++
      ([false, true].flatMap fun par => allDROps.map fun t => PreRunState.lastWaitA par t) ++
      ([false, true].flatMap fun par => allDROps.map fun t => PreRunState.lastReadA par t)).map
      fun (s : PreRunState (Fin 1)) =>
        (encodeOut3 enc (simOutFn F s),
         allDRSyms.map fun sym =>
           (match s, sym with
            | .lastWaitA par tp, DRSym.a | .lastReadA par tp, DRSym.a =>
                14 + (if par then 6 else 0) + opIdx tp
            | _, _ => 1,
            encodeUpd3 enc (simTransUpd F s sym)))
  let tagRow (p : Minsky2CM × ℕ) (tag : SliceTag) : ConcreteState3 W :=
    (encodeOut3 enc (simOutFn F (tag.toState (⟨0, Nat.zero_lt_one⟩ : Fin 1))),
     allDRSyms.map fun sym =>
       (if h : p.2 < p.1.prog.length + 2 then
          encodePreRunState (preRunStep (normalizeMinsky2CM p.1) (tag.toState ⟨p.2, h⟩) sym)
        else 1,
        encodeUpd3 enc (simTransUpd F (tag.toState (⟨0, Nat.zero_lt_one⟩ : Fin 1)) sym)))
  have htagEntry : ∀ tag : SliceTag, Primrec (fun p : Minsky2CM × ℕ => tagRow p tag) := by
    intro tag
    refine Primrec.pair (Primrec.const _) (primrec_map_const allDRSyms fun sym _ =>
      Primrec.pair ?_ (Primrec.const _))
    cases tag with
    | firstWaitA t₁ =>
      cases sym with
      | a =>
        refine (hselfShift (6 + opIdx t₁)).of_eq fun ⟨M, q⟩ => ?_
        by_cases h : q < M.prog.length + 2 <;>
          simp [h, SliceTag.toState, preRunStep, encodePreRunState]; omega
      | op _ | hash =>
        exact (Primrec.const 1).of_eq fun ⟨M, q⟩ => by
          by_cases h : q < M.prog.length + 2 <;> simp [h, SliceTag.toState, preRunStep, encodePreRunState]
    | firstDone t₁ =>
      cases sym with
      | a =>
        exact (Primrec.const 1).of_eq fun ⟨M, q⟩ => by
          by_cases h : q < M.prog.length + 2 <;> simp [h, SliceTag.toState, preRunStep, encodePreRunState]
      | hash =>
        refine (Primrec.ite (hltP.and hisHalt) (Primrec.const (2 + 6 + opIdx t₁)) (Primrec.const 1)).of_eq
          fun ⟨M, q⟩ => ?_
        dsimp only
        by_cases h : q < M.prog.length + 2
        · by_cases hq : q = M.prog.length
          · subst hq; have hfin : (⟨M.prog.length, h⟩ : Fin (M.prog.length + 2)) = (normalizeMinsky2CM M).halt := rfl
            simp only [h, and_self, ↓reduceIte, ↓reduceDIte, SliceTag.toState, preRunStep, hfin, encodePreRunState]
          · have hfin : (⟨q, h⟩ : Fin (M.prog.length + 2)) ≠ (normalizeMinsky2CM M).halt :=
              fun heq => hq (congrArg Fin.val heq)
            simp only [h, hq, and_false, ↓reduceIte, ↓reduceDIte, SliceTag.toState, preRunStep, hfin, encodePreRunState]
        · simp [h]
      | op t₂ =>
        refine (hmkOpt (12 + 6 * opIdx t₁ + opIdx t₂) (primrec_normTransVal t₂)).of_eq fun ⟨M, q⟩ => ?_
        dsimp only
        by_cases h : q < M.prog.length + 2
        · simp only [h, ↓reduceDIte, SliceTag.toState, preRunStep]
          cases ht : (normalizeMinsky2CM M).trans ⟨q, h⟩ t₂ with
          | none => rfl
          | some q' => simp only [Option.map_some, encodePreRunState, Bool.false_eq_true, ↓reduceIte]; ring
        · simp [h]
    | midWaitA par tp tc =>
      cases sym with
      | a =>
        refine (hselfShift (84 + ((if par then 36 else 0) + 6 * opIdx tp + opIdx tc) * 6 + 1)).of_eq fun ⟨M, q⟩ => ?_
        by_cases h : q < M.prog.length + 2 <;>
          simp [h, SliceTag.toState, preRunStep, encodePreRunState]; omega
      | op _ | hash =>
        exact (Primrec.const 1).of_eq fun ⟨M, q⟩ => by
          by_cases h : q < M.prog.length + 2 <;> simp [h, SliceTag.toState, preRunStep, encodePreRunState]
    | midReadA par tp tc rem =>
      cases sym with
      | a =>
        refine (hselfShift (84 + ((if par then 36 else 0) + 6 * opIdx tp + opIdx tc) * 6 + (incMod6 rem).val)).of_eq
          fun ⟨M, q⟩ => ?_
        by_cases h : q < M.prog.length + 2 <;>
          simp [h, SliceTag.toState, preRunStep, encodePreRunState]; omega
      | hash =>
        if hok : testRemOk tc rem = true then
          refine (Primrec.ite (hltP.and hisHalt) (Primrec.const (2 + (if par then 6 else 0) + opIdx tc))
            (Primrec.const 1)).of_eq fun ⟨M, q⟩ => ?_
          dsimp only
          by_cases h : q < M.prog.length + 2
          · by_cases hq : q = M.prog.length
            · subst hq; have hfin : (⟨M.prog.length, h⟩ : Fin (M.prog.length + 2)) = (normalizeMinsky2CM M).halt := rfl
              simp only [h, hok, and_self, ↓reduceIte, ↓reduceDIte, SliceTag.toState, preRunStep,
                         decide_eq_true hfin, Bool.true_and, encodePreRunState]
            · have hfin : (⟨q, h⟩ : Fin (M.prog.length + 2)) ≠ (normalizeMinsky2CM M).halt :=
                fun heq => hq (congrArg Fin.val heq)
              simp only [h, hq, hok, and_false, ↓reduceIte, ↓reduceDIte, SliceTag.toState, preRunStep,
                         hfin, decide_false, Bool.and_false, Bool.false_eq_true, encodePreRunState]
          · simp [h]
        else
          exact (Primrec.const 1).of_eq fun ⟨M, q⟩ => by
            by_cases h : q < M.prog.length + 2 <;> simp [h, hok, SliceTag.toState, preRunStep, encodePreRunState]
      | op tNext =>
        if hok : testRemOk tc rem = true then
          set off := 12 + (if !par then 36 else 0) + 6 * opIdx tc + opIdx tNext
          refine (hmkOpt off (primrec_normTransVal tNext)).of_eq fun ⟨M, q⟩ => ?_
          dsimp only
          by_cases h : q < M.prog.length + 2
          · simp only [h, ↓reduceDIte, SliceTag.toState, preRunStep, hok, ↓reduceIte]
            cases ht : (normalizeMinsky2CM M).trans ⟨q, h⟩ tNext with
            | none => rfl
            | some q' =>
              simp only [Option.map_some, encodePreRunState, off]
              cases par <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> ring
          · simp [h]
        else
          exact (Primrec.const 1).of_eq fun ⟨M, q⟩ => by
            by_cases h : q < M.prog.length + 2 <;> simp [h, hok, SliceTag.toState, preRunStep, encodePreRunState]
  have hslice : Primrec (fun p : Minsky2CM × ℕ => allSliceTags.map (tagRow p)) :=
    primrec_map_const allSliceTags fun tag _ => htagEntry tag
  have hslicesRec : Primrec (fun p : Minsky2CM × ℕ =>
      (List.range p.2).flatMap fun q => allSliceTags.map (tagRow (p.1, q))) := by
    have hstep : Primrec₂ (fun (M : Minsky2CM) (ka : ℕ × List (ConcreteState3 W)) =>
        ka.2 ++ allSliceTags.map (tagRow (M, ka.1))) :=
      (Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
        (hslice.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))).to₂
    refine Primrec.of_eq (Primrec.nat_rec (Primrec.const ([] : List (ConcreteState3 W))) hstep) ?_
    rintro ⟨M, n⟩
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← ih]
  have hmk : Primrec (fun p : (W × W × W) × List (ConcreteState3 W) => (⟨p.1, p.2⟩ : ConcreteCRA3 W)) :=
    Primrec.of_equiv_symm (α := (W × W × W) × List (ConcreteState3 W)) (e := concreteCRA3Equiv W)
  have hall := hmk.comp ((Primrec.const (enc F.one, enc F.one, enc F.one)).pair
    (Primrec.list_append.comp (Primrec.list_cons.comp hinitEntry (Primrec.const hbaseTail))
      (hslicesRec.comp (Primrec.id.pair (Primrec.succ.comp (Primrec.succ.comp hlen))))))
  refine hall.of_eq fun M => ?_
  apply congrArg (ConcreteCRA3.mk _)
  unfold allPreRunStates basePreRunStates
  rw [List.map_append]
  refine congrArg₂ List.append ?_ ?_
  · simp only [hbaseTail, List.map_append, List.map_cons, List.cons_append,
               List.nil_append, List.map_flatMap, List.map_map]
    refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.append ?_ ?_))
    · exact congrArg₂ Prod.mk rfl (List.map_congr_left fun sym _ => congrArg₂ Prod.mk rfl (by cases sym <;> rfl))
    · simp [simOutFn, simTransUpd, preRunStep, encodePreRunState, allDRSyms]
    · refine List.flatMap_congr fun par _ => List.map_congr_left fun t _ => ?_
      simp only [Function.comp_apply, simOutFn]
      refine congrArg₂ Prod.mk rfl (List.map_congr_left fun sym _ => ?_)
      cases sym <;> simp [preRunStep, encodePreRunState, simTransUpd]
    · refine List.flatMap_congr fun par _ => List.map_congr_left fun t _ => ?_
      simp only [Function.comp_apply, simOutFn]
      refine congrArg₂ Prod.mk rfl (List.map_congr_left fun sym _ => ?_)
      cases sym <;> simp [preRunStep, encodePreRunState, simTransUpd]
  · have hfin : ∀ (n : ℕ) (f : Fin n → List (ConcreteState3 W)),
        (List.finRange n).flatMap f =
          (List.range n).flatMap (fun q => if h : q < n then f ⟨q, h⟩ else []) := by
      intro n; induction n with
      | zero => intro f; rfl
      | succ n ih =>
        intro f
        rw [List.finRange_succ_last, List.range_succ, List.flatMap_append, List.flatMap_append,
            List.flatMap_singleton, List.flatMap_singleton, List.flatMap_map, ih]
        simp only [Nat.lt_succ_self, ↓reduceDIte, Fin.last]
        exact congrArg₂ List.append (List.flatMap_congr fun q hq => by
          have hlt := List.mem_range.mp hq; simp [hlt, Nat.lt_succ_of_lt hlt]) rfl
    rw [List.map_flatMap, hfin]
    refine List.flatMap_congr fun q hq => ?_
    have hlt : q < M.prog.length + 2 := List.mem_range.mp hq
    simp only [id_eq, hlt, ↓reduceDIte, List.map_map, tagRow]
    refine List.map_congr_left fun tag _ =>
      congrArg₂ Prod.mk (by cases tag <;> rfl)
        (List.map_congr_left fun sym _ => congrArg₂ Prod.mk rfl (by cases tag <;> cases sym <;> rfl))

/-- Concrete compiler `Minsky2CM → ConcreteCRA3 MinPlusInt`. -/
def compileMinPlus3CRA (M : Minsky2CM) : ConcreteCRA3 MinPlusInt :=
  compileCRA3 MinPlusInt.minPlusSemifield id M

/-- Concrete compiler `Minsky2CM → ConcreteCRA3 (ℕ × ℕ)` (over `ℚ_{≥0}`). -/
def compilePlusTimes3CRA (M : Minsky2CM) : ConcreteCRA3 (ℕ × ℕ) :=
  compileCRA3 NNRat.plusTimesSemifield nnRatToPair M

/-- Unified many-one reduction from `TwoCounterHaltingᶜ` to concrete `F`-universality. -/
theorem compileCRA3_universal_iff {W K : Type} (F : OrderedPeakSemifield K)
    (enc : K → W) (dec : W → K) (hinv : ∀ k, dec (enc k) = k) (M : Minsky2CM) :
    ((compileCRA3 F enc M).IsCopylessAll F.toCRASemiring dec ∧
      ∀ w, F.lt ((compileCRA3 F enc M).eval F.toCRASemiring dec w) F.one) ↔
      M ∉ TwoCounterHalting := by
  have hspec := compileCRA3_spec F enc dec hinv M
  have hthm8 := theorem8_orderedPeakSemifield F (normalizeMinsky2CM M)
  have hsim : simCRA F (normalizeMinsky2CM M) = simCRANonTriv F (normalizeMinsky2CM M) := by
    simp [simCRA, normalizeMinsky2CM_init_ne_halt M]
  rw [hsim] at hthm8
  constructor
  · rintro ⟨_, hall⟩ hhalt
    exact hthm8.2.2.mp (fun w => by simpa [hspec.2 w] using hall w)
      ((normalizeMinsky2CM_halts_iff M).mp hhalt)
  · intro hno
    exact ⟨hspec.1, fun w => by
      rw [hspec.2 w]
      exact hthm8.2.2.mpr (fun hrun => hno ((normalizeMinsky2CM_halts_iff M).mpr hrun)) w⟩

/-- Exact many-one reduction from `TwoCounterHaltingᶜ` to `MinPlus3CRAUniversal`. -/
theorem compileMinPlus3CRA_iff (M : Minsky2CM) :
    compileMinPlus3CRA M ∈ MinPlus3CRAUniversal ↔ M ∉ TwoCounterHalting :=
  compileCRA3_universal_iff MinPlusInt.minPlusSemifield id id (fun _ => rfl) M

/-- Exact many-one reduction from `TwoCounterHaltingᶜ` to `PlusTimes3CRAUniversal`. -/
theorem compilePlusTimes3CRA_iff (M : Minsky2CM) :
    compilePlusTimes3CRA M ∈ PlusTimes3CRAUniversal ↔ M ∉ TwoCounterHalting := by
  have h := compileCRA3_universal_iff NNRat.plusTimesSemifield nnRatToPair nnRatOfPair
    nnRatOfPair_toPair M
  refine (Iff.trans ?_ h)
  exact and_congr Iff.rfl (forall_congr' fun w => (NNRat.plusTimes_lt_one_iff _).symm)

/-- Generic undecidability deduction from a primitive-recursive reduction of `TwoCounterHaltingᶜ`. -/
theorem undecidable_of_primrec_compl_reduction {α : Type} [Primcodable α]
    (S : Set α) (f : Minsky2CM → α) (hf : Primrec f)
    (hred : ∀ M, f M ∈ S ↔ M ∉ TwoCounterHalting) :
    ¬ REPred S ∧ ¬ ComputablePred S := by
  have hnotRE : ¬ REPred S := fun hre =>
    twoCounterHalting_undecidable.2.1 (REPred.of_eq (hre.comp hf.to_comp) hred)
  exact ⟨hnotRE, fun hc => hnotRE hc.to_re⟩

/-- **Theorem 3 (Min-Plus Case, Daviaud & Ryzhikov 2023, p. 40:5):**
The universality problem for 3-register copyless linear min-plus CRAs with resets is neither
recursively enumerable nor decidable (`¬ REPred` and `¬ ComputablePred`). -/
theorem theorem3_minPlus_undecidable :
    ¬ REPred MinPlus3CRAUniversal ∧ ¬ ComputablePred MinPlus3CRAUniversal :=
  undecidable_of_primrec_compl_reduction MinPlus3CRAUniversal compileMinPlus3CRA
    (primrec_compileCRA3 MinPlusInt.minPlusSemifield id) compileMinPlus3CRA_iff

/-- **Theorem 3 (Plus-Times Case, Purely Rational `ℚ_{≥0}`, Daviaud & Ryzhikov 2023, p. 40:5):**
The universality problem for 3-register copyless linear plus-times CRAs with resets over `ℚ_{≥0}`
is neither recursively enumerable nor decidable (`¬ REPred` and `¬ ComputablePred`). -/
theorem theorem3_plusTimes_undecidable :
    ¬ REPred PlusTimes3CRAUniversal ∧ ¬ ComputablePred PlusTimes3CRAUniversal :=
  undecidable_of_primrec_compl_reduction PlusTimes3CRAUniversal compilePlusTimes3CRA
    (primrec_compileCRA3 NNRat.plusTimesSemifield nnRatToPair) compilePlusTimes3CRA_iff

end PNP.DaviaudR23
