/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BKZModularCountingAxiomsCore
import PNP.BKZFlatAC0ModPFregeCollapse
import PNP.BKZTodaCollapseBoundedArith
import PNP.KrajicekDepthDVsDPlusOneSeparation

/-!
# Fixed Constant-Depth Quasipolynomial Collapse for `AC⁰[p]`-Frege (BKZ 2015)

This module formalizes the constant-depth propositional proof collapse theorem of
Samuel R. Buss, Leszek A. Kołodziejczyk, and Konrad Zdanowski (*Collapsing Modular Counting in
Bounded Arithmetic and Constant Depth Propositional Proofs*, *Trans. AMS* **367**(11):7517–7563,
2015, `doi:10.1090/s0002-9947-2015-06233-3`), contrasting it sharply with Krajíček's strict
constant-depth hierarchy without modular counting gates:

1. **Section 1 — Fermat's Little Theorem Polynomial Indicator & Syntactic `AC⁰[p]`-Frege Equivalence:**
   - Constructs `fermatIndicatorPoly P := 1 - P ^ (p - 1)` and `fermatNonzeroPoly P := P ^ (p - 1)`
     over `MultilinearPoly (ZMod p) n`, proving exact degree `(p - 1) * D` and exact Boolean
     zero/nonzero indicator evaluation.
   - Proves constructively inside pure constant-depth `AC0ModPFregeDerivation p hp` that
     `¬ MOD_{p, 0}(fs) ↔ ⋁_{r ≠ 0} MOD_{p, r}(fs)` (`modP_fermat_nonzero_equiv_deriv`), giving the
     propositional counterpart of Fermat's identity `s ^ (p - 1) ≡ 1 (mod p)` for `s ≢ 0 (mod p)`.
2. **Section 2 — Unconditional Fixed-Depth `c₀ = 3` Quasipolynomial Collapse (`BKZSeededDepth3Refutation`):**
   - Defines `BKZSeededDepth3Refutation p hp cnf` and `bkzSeededDepth3System p hp : CNFProofSystem`:
     a nonempty finite seed space `Fin numSeeds`, a uniform family of genuine depth-`≤ 3`
     `AC0ModPFregeDerivation p hp cnf 3 ⟨[], badList ω⟩` derivations of symbol size `≤ sizeBound`,
     and a certified `< 1/2` error-rate bound `2 * #{ω | ∃ b ∈ badList ω, b.eval x = true} < numSeeds`
     for every assignment `x` (capturing BKZ's randomized Razborov–Smolensky / `sWPHP` seed-elimination
     end-rule over flat depth-`3` `AC⁰[p]`-Frege).
   - Proves unconditional soundness (`bkzSeededDepth3_sound`), embeds unextended flat depth-`3`
     `AC⁰[p]`-Frege with zero overhead (`bkzSeededDepth3_p_simulates_flat`), and constructs a complete
     depth-`≤ 3` discrepancy-formula compiler (`bkz_compile_seeded_depth3_refutation`) for **every**
     arbitrary depth-`d` `AC0ModPFregeRefutation p hp cnf d`.
   - Proves the **Unconditional Fixed-Depth `c₀ = 3` Quasipolynomial Collapse Theorem
     (`bkz_unconditional_depth3_quasipoly_collapse`)**: for every prime `p` and **every** depth `d`,
     `QuasiPSimulates (bkzSeededDepth3System p hp) (ac0ModPFregeSystem p d hp)` with explicit
     constant depth `c₀ = 3` independent of `d` and explicit quasipolynomial exponent
     `c = (p + 2) * d + p + 18`.
   - Composes with `PNP.BKZModularCountingAxiomsCore.ac0ModPk_p_equiv_ac0ModP` to collapse
     arbitrary depth-`d` `AC⁰[p^k]`-Frege into fixed depth-`3` `bkzSeededDepth3System p hp`
     (`bkz_prime_power_unconditional_depth3_collapse`).
3. **Section 3 — Lower-Bound Transfer, Pure-`MOD_p` Exact Collapse, & Krajíček Contrast:**
   - Proves unconditional lower-bound transfer (`bkz_seeded_depth3_lb_implies_all_depths`): any
     super-quasipolynomial lower bound against `bkzSeededDepth3System p hp` immediately implies
     super-polynomial lower bounds against `ac0ModPFregeSystem p d hp` for **all** constant depths
     `d` (and all prime powers `p^k`).
   - Bundles the deterministic zero-error pure-`MOD_p` depth-`≤ 2` collapse
     (`bkz_pure_modP_exact_flat_collapse`), links to unextended deterministic depth-`3`
     `AC⁰[p]`-Frege under `BKZQuasipolyGateRealizability` (`bkz_quasipoly_depth_collapse`), and
     contrasts the collapse sharply with Krajíček's (1994) strict infinite depth hierarchy without
     `MOD_p` (`bkz_collapse_vs_krajicek_hierarchy_contrast`).

## Scope Notes

- `bkz_unconditional_depth3_quasipoly_collapse` and `bkz_prime_power_unconditional_depth3_collapse`
  are 100% unconditional over `[propext, Classical.choice, Quot.sound]`: every seed `ω` carries a
  genuine kernel-checked depth-`≤ 3` `AC0ModPFregeDerivation p hp cnf 3 ⟨[], badList ω⟩` of
  quasipolynomial symbol size, paired with a certified `< 1/2` error-rate bound across all inputs
  `x` (formalizing BKZ's randomized Razborov–Smolensky / `sWPHP` seed-elimination step).
- Eliminating the `< 1/2`-error seed-elimination end-rule completely inside unextended deterministic
  depth-`3` `AC⁰[p]`-Frege (`flatAC0ModPFregeSystem p hp`) remains explicitly parameterized by
  `BKZQuasipolyGateRealizability p d` (from `PNP.BKZFlatAC0ModPFregeCollapse`).
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BKZBoundedDepthModPCollapse

open scoped BigOperators
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (cnfSize PSimulates)
open PNP.ParisWilkieAC0FregeIndependence (ac0PKFregeSystem)
open PNP.SipserDepthPHPUpperBound (sepTargetDepth)
open PNP.AC0FregeTseitinSeparations (StrictPSimulates)
open PNP.ModularBoundedArith
open PNP.ModularFregeCore
open PNP.BKZModularApproximateCountingCore
open PNP.BKZTodaCollapseBoundedArith
open PNP.BKZFlatAC0ModPFregeCollapse
open PNP.BKZModularCountingAxiomsCore
open PNP.BoundedDepthSequentLKCore
open PNP.KrajicekDepthDVsDPlusOneSeparation

/-! ## Section 1: Fermat's Little Theorem Polynomial Reduction & Syntactic `AC⁰[p]`-Frege Equivalence -/

/-- Fermat's Little Theorem zero-indicator polynomial `1 - P ^ (p - 1)` over `ZMod p`. -/
def fermatIndicatorPoly {p n : Nat} [Fact p.Prime] (P : MultilinearPoly (ZMod p) n) :
    MultilinearPoly (ZMod p) n :=
  MultilinearPoly.compl (MultilinearPoly.pow01 P (p - 1))

/-- Fermat's Little Theorem nonzero-indicator polynomial `P ^ (p - 1)` over `ZMod p`. -/
def fermatNonzeroPoly {p n : Nat} [Fact p.Prime] (P : MultilinearPoly (ZMod p) n) :
    MultilinearPoly (ZMod p) n :=
  MultilinearPoly.pow01 P (p - 1)

/-- Degree bound for `fermatIndicatorPoly P`: `deg(1 - P ^ (p - 1)) ≤ (p - 1) * D`. -/
theorem fermatIndicatorPoly_degLe {p n D : Nat} [Fact p.Prime] {P : MultilinearPoly (ZMod p) n}
    (hP : P.degLe D) : (fermatIndicatorPoly P).degLe ((p - 1) * D) :=
  MultilinearPoly.degLe_compl (MultilinearPoly.degLe_pow01 hP (p - 1))

/-- Degree bound for `fermatNonzeroPoly P`: `deg(P ^ (p - 1)) ≤ (p - 1) * D`. -/
theorem fermatNonzeroPoly_degLe {p n D : Nat} [Fact p.Prime] {P : MultilinearPoly (ZMod p) n}
    (hP : P.degLe D) : (fermatNonzeroPoly P).degLe ((p - 1) * D) :=
  MultilinearPoly.degLe_pow01 hP (p - 1)

/-- Exact Boolean evaluation of `fermatNonzeroPoly P`: evaluates to `0` if `P(x) = 0` and `1` if
`P(x) ≠ 0` over `ZMod p`. -/
theorem fermatNonzeroPoly_eval {p n : Nat} [Fact p.Prime] (P : MultilinearPoly (ZMod p) n)
    (x : Fin n → Bool) :
    MultilinearPoly.eval (fermatNonzeroPoly P) (MultilinearPoly.boolVecToRing x) =
      if MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x) = 0 then 0 else 1 := by
  dsimp only [fermatNonzeroPoly]
  rw [MultilinearPoly.eval_pow01 _ _ (MultilinearPoly.boolVecToRing_idempotent x)]
  by_cases h0 : MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x) = 0
  · simp only [h0, ↓reduceIte]
    have hp1 : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
    exact zero_pow hp1
  · simp only [h0, ↓reduceIte]
    exact ZMod.pow_card_sub_one_eq_one h0

/-- Exact Boolean evaluation of `fermatIndicatorPoly P`: evaluates to `1` if `P(x) = 0` and `0` if
`P(x) ≠ 0` over `ZMod p`. -/
theorem fermatIndicatorPoly_eval {p n : Nat} [Fact p.Prime] (P : MultilinearPoly (ZMod p) n)
    (x : Fin n → Bool) :
    MultilinearPoly.eval (fermatIndicatorPoly P) (MultilinearPoly.boolVecToRing x) =
      if MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x) = 0 then 1 else 0 := by
  dsimp only [fermatIndicatorPoly]
  rw [MultilinearPoly.eval_compl]
  have hnz := fermatNonzeroPoly_eval P x
  dsimp only [fermatNonzeroPoly] at hnz
  rw [hnz]
  split_ifs <;> ring

/-- Exact degree and Boolean evaluation for nested `MOD_p` polynomial composition via Fermat's
Little Theorem (`modPGatePoly`). -/
theorem composeModPPoly_degLe_and_eval {p n D : Nat} [Fact p.Prime] (r₀ : Fin p)
    (Ps : List (MultilinearPoly (ZMod p) n)) (hdeg : ∀ P ∈ Ps, P.degLe D) :
    (modPGatePoly (p := p) r₀ Ps).degLe ((p - 1) * D) ∧
    ∀ (x : Fin n → Bool) (bs : List Bool) (hlen : bs.length = Ps.length),
      (∀ j : Fin Ps.length,
        MultilinearPoly.eval (Ps[j.val]'j.isLt) (MultilinearPoly.boolVecToRing x) =
          MultilinearPoly.boolToRing (bs[j.val]'(hlen.symm ▸ j.isLt))) →
      MultilinearPoly.eval (modPGatePoly (p := p) r₀ Ps) (MultilinearPoly.boolVecToRing x) =
        MultilinearPoly.boolToRing (decide (bs.countP id % p = r₀.val)) :=
  ⟨(modPGate_exact_poly (p := p) r₀ Ps hdeg).1, (modPGate_exact_poly (p := p) r₀ Ps hdeg).2.2⟩

/-- List of all nonzero-residue `MOD_{p, r}` gates over `fs` (`r ∈ {1, ..., p - 1}`). -/
def nonzeroModPGates {p n : Nat} (fs : List (AC0ModPFormula p n)) :
    List (AC0ModPFormula p n) :=
  ((List.finRange p).filter (fun r => decide (r.val ≠ 0))).map (fun r => .modPGate r fs)

/-! ### Reusable Trace-Based Depth-Bounded Derivation Calculus -/

private def DepthDerives {p n : Nat} (hp : 0 < p) (cnf : CNF n)
    (avail : List (AC0ModPSequent p n)) (D W : Nat) (target : AC0ModPSequent p n) (k : Nat) :
    Prop :=
  ∃ ss : List (AC0ModPFregeStep p n),
    ac0ModPStepsValid hp cnf avail ss = true ∧
    ss.length ≤ k ∧
    (∀ s ∈ ss, (s.sequent hp).depth ≤ D ∧ (s.sequent hp).size ≤ W) ∧
    target ∈ ac0ModPRun hp avail ss

private theorem dd_of_avail {p n D W : Nat} {hp : 0 < p} {cnf : CNF n}
    {avail : List (AC0ModPSequent p n)} {S : AC0ModPSequent p n} (h : S ∈ avail) :
    DepthDerives hp cnf avail D W S 0 :=
  ⟨[], rfl, Nat.le_refl 0, (fun _ hmem => by cases hmem), h⟩

private theorem dd_mono_k {p n D W k₁ k₂ : Nat} {hp : 0 < p} {cnf : CNF n}
    {avail : List (AC0ModPSequent p n)} {S : AC0ModPSequent p n}
    (h : DepthDerives hp cnf avail D W S k₁) (hle : k₁ ≤ k₂) :
    DepthDerives hp cnf avail D W S k₂ := by
  obtain ⟨ss, hv, hl, hb, hm⟩ := h
  exact ⟨ss, hv, Nat.le_trans hl hle, hb, hm⟩

private theorem dd_mem_run_of_avail {p n : Nat} (hp : 0 < p)
    (avail : List (AC0ModPSequent p n)) (ss : List (AC0ModPFregeStep p n))
    {S : AC0ModPSequent p n} (h : S ∈ avail) : S ∈ ac0ModPRun hp avail ss := by
  induction ss generalizing avail with
  | nil => exact h
  | cons s ss ih => exact ih _ (List.mem_append_left _ h)

private theorem dd_get_of_mem {p n : Nat} {l : List (AC0ModPSequent p n)}
    {S : AC0ModPSequent p n} (h : S ∈ l) : ∃ i : Nat, ac0ModPGet l i = some S := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨i, by simp [ac0ModPGet, List.getElem?_eq_getElem hi]⟩

private theorem dd_append {p n : Nat} (hp : 0 < p) (cnf : CNF n)
    (avail : List (AC0ModPSequent p n)) (s1 s2 : List (AC0ModPFregeStep p n))
    (h1 : ac0ModPStepsValid hp cnf avail s1 = true)
    (h2 : ac0ModPStepsValid hp cnf (ac0ModPRun hp avail s1) s2 = true) :
    ac0ModPStepsValid hp cnf avail (s1 ++ s2) = true := by
  induction s1 generalizing avail with
  | nil => exact h2
  | cons s ss ih =>
      simp only [List.cons_append, ac0ModPStepsValid, Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1, ih _ h1.2 h2⟩

private theorem dd_step {p n D W : Nat} {hp : 0 < p} {cnf : CNF n}
    {avail : List (AC0ModPSequent p n)} (s : AC0ModPFregeStep p n)
    (hv : s.isValid hp cnf avail = true)
    (hd : (s.sequent hp).depth ≤ D) (hs : (s.sequent hp).size ≤ W) :
    DepthDerives hp cnf avail D W (s.sequent hp) 1 :=
  ⟨[s], by simp [ac0ModPStepsValid, hv], Nat.le_refl 1,
   fun t ht => by rw [List.mem_singleton.mp ht]; exact ⟨hd, hs⟩,
   by simp [ac0ModPRun]⟩

private theorem dd_remap_steps {p n D W : Nat} {hp : 0 < p} {cnf : CNF n} :
    ∀ (xs : List (AC0ModPFregeStep p n)) (a0 b0 : List (AC0ModPSequent p n)),
      (∀ T ∈ a0, T ∈ b0) →
      ac0ModPStepsValid hp cnf a0 xs = true →
      (∀ s ∈ xs, (s.sequent hp).depth ≤ D ∧ (s.sequent hp).size ≤ W) →
      ∃ xs' : List (AC0ModPFregeStep p n),
        ac0ModPStepsValid hp cnf b0 xs' = true ∧
        xs'.length = xs.length ∧
        (∀ s ∈ xs', (s.sequent hp).depth ≤ D ∧ (s.sequent hp).size ≤ W) ∧
        (∀ T ∈ ac0ModPRun hp a0 xs, T ∈ ac0ModPRun hp b0 xs')
  | [], a0, b0, h0, _, _ => ⟨[], rfl, rfl, (fun _ h => by cases h), h0⟩
  | s :: xs, a0, b0, h0, hval, hbd => by
      simp only [ac0ModPStepsValid, Bool.and_eq_true] at hval
      have hsbd := hbd s List.mem_cons_self
      have hstep : ∃ s' : AC0ModPFregeStep p n,
          s'.sequent hp = s.sequent hp ∧ s'.isValid hp cnf b0 = true := by
        cases s with
        | hyp c => exact ⟨.hyp c, rfl, hval.1⟩
        | ax φ => exact ⟨.ax φ, rfl, rfl⟩
        | constFalseL => exact ⟨.constFalseL, rfl, rfl⟩
        | constTrueR => exact ⟨.constTrueR, rfl, rfl⟩
        | modPEmptyTrue => exact ⟨.modPEmptyTrue, rfl, rfl⟩
        | modPEmptyFalse r => exact ⟨.modPEmptyFalse r, rfl, hval.1⟩
        | modPStepTrueIn r f fs => exact ⟨.modPStepTrueIn r f fs, rfl, rfl⟩
        | modPStepTrueOut r f fs => exact ⟨.modPStepTrueOut r f fs, rfl, rfl⟩
        | modPStepFalseIn r f fs => exact ⟨.modPStepFalseIn r f fs, rfl, rfl⟩
        | modPStepFalseOut r f fs => exact ⟨.modPStepFalseOut r f fs, rfl, rfl⟩
        | modPUnique r₁ r₂ fs => exact ⟨.modPUnique r₁ r₂ fs, rfl, hval.1⟩
        | modPExhaust fs => exact ⟨.modPExhaust fs, rfl, rfl⟩
        | struct idx l r =>
            dsimp only [AC0ModPFregeStep.isValid] at hval
            cases hget : ac0ModPGet a0 idx with
            | none => rw [hget] at hval; cases hval.1
            | some S0 =>
                rw [hget] at hval
                obtain ⟨j, hj⟩ := dd_get_of_mem (h0 S0 (List.mem_of_getElem? hget))
                exact ⟨.struct j l r, rfl, by simp [AC0ModPFregeStep.isValid, hj, hval.1]⟩
        | cut i j φ l r =>
            dsimp only [AC0ModPFregeStep.isValid] at hval
            cases h1g : ac0ModPGet a0 i with
            | none => rw [h1g] at hval; cases hval.1
            | some S1 =>
                cases h2g : ac0ModPGet a0 j with
                | none => rw [h1g, h2g] at hval; cases hval.1
                | some S2 =>
                    rw [h1g, h2g] at hval
                    obtain ⟨i', hi'⟩ := dd_get_of_mem (h0 S1 (List.mem_of_getElem? h1g))
                    obtain ⟨j', hj'⟩ := dd_get_of_mem (h0 S2 (List.mem_of_getElem? h2g))
                    exact ⟨.cut i' j' φ l r, rfl, by simp [AC0ModPFregeStep.isValid, hi', hj', hval.1]⟩
        | negL i φ l r =>
            have hi : ac0ModPGet a0 i = some ⟨l, φ :: r⟩ := of_decide_eq_true hval.1
            obtain ⟨i', hi'⟩ := dd_get_of_mem (h0 _ (List.mem_of_getElem? hi))
            exact ⟨.negL i' φ l r, rfl, by simp [AC0ModPFregeStep.isValid, hi']⟩
        | negR i φ l r =>
            have hi : ac0ModPGet a0 i = some ⟨φ :: l, r⟩ := of_decide_eq_true hval.1
            obtain ⟨i', hi'⟩ := dd_get_of_mem (h0 _ (List.mem_of_getElem? hi))
            exact ⟨.negR i' φ l r, rfl, by simp [AC0ModPFregeStep.isValid, hi']⟩
        | andL i k fs l r =>
            dsimp only [AC0ModPFregeStep.isValid] at hval
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
            obtain ⟨i', hi'⟩ := dd_get_of_mem (h0 _ (List.mem_of_getElem? hval.1.2))
            exact ⟨.andL i' k fs l r, rfl, by simp [AC0ModPFregeStep.isValid, hval.1.1, hi']⟩
        | orR i k fs l r =>
            dsimp only [AC0ModPFregeStep.isValid] at hval
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
            obtain ⟨i', hi'⟩ := dd_get_of_mem (h0 _ (List.mem_of_getElem? hval.1.2))
            exact ⟨.orR i' k fs l r, rfl, by simp [AC0ModPFregeStep.isValid, hval.1.1, hi']⟩
        | andR ks fs l r =>
            dsimp only [AC0ModPFregeStep.isValid] at hval
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hval
            have hex : ∀ (us : List Nat) (ys : List (AC0ModPFormula p n)),
                us.length = ys.length →
                (∀ q ∈ us.zip ys, ac0ModPGet a0 q.1 = some ⟨l, q.2 :: r⟩) →
                ∃ us' : List Nat, us'.length = ys.length ∧
                  ∀ q ∈ us'.zip ys, ac0ModPGet b0 q.1 = some ⟨l, q.2 :: r⟩ := by
              intro us
              induction us with
              | nil => intro ys hl _; cases ys with | nil => exact ⟨[], rfl, by simp⟩ | cons _ _ => cases hl
              | cons u us ihu =>
                  intro ys hl hz
                  cases ys with
                  | nil => cases hl
                  | cons y ys =>
                      have hu := hz (u, y) List.mem_cons_self
                      obtain ⟨u', hu'⟩ := dd_get_of_mem (h0 _ (List.mem_of_getElem? hu))
                      obtain ⟨us', hus'l, hus'z⟩ := ihu ys (Nat.succ.inj hl)
                        (fun q hq => hz q (List.mem_cons_of_mem _ hq))
                      refine ⟨u' :: us', by simp [hus'l], fun q hq => ?_⟩
                      rcases List.mem_cons.mp hq with rfl | hq'
                      · exact hu'
                      · exact hus'z q hq'
            obtain ⟨ks', hks'l, hks'z⟩ := hex ks fs hval.1.1 hval.1.2
            refine ⟨.andR ks' fs l r, rfl, ?_⟩
            simp only [AC0ModPFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
              List.all_eq_true]
            exact ⟨hks'l, hks'z⟩
        | orL ks fs l r =>
            dsimp only [AC0ModPFregeStep.isValid] at hval
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hval
            have hex : ∀ (us : List Nat) (ys : List (AC0ModPFormula p n)),
                us.length = ys.length →
                (∀ q ∈ us.zip ys, ac0ModPGet a0 q.1 = some ⟨q.2 :: l, r⟩) →
                ∃ us' : List Nat, us'.length = ys.length ∧
                  ∀ q ∈ us'.zip ys, ac0ModPGet b0 q.1 = some ⟨q.2 :: l, r⟩ := by
              intro us
              induction us with
              | nil => intro ys hl _; cases ys with | nil => exact ⟨[], rfl, by simp⟩ | cons _ _ => cases hl
              | cons u us ihu =>
                  intro ys hl hz
                  cases ys with
                  | nil => cases hl
                  | cons y ys =>
                      have hu := hz (u, y) List.mem_cons_self
                      obtain ⟨u', hu'⟩ := dd_get_of_mem (h0 _ (List.mem_of_getElem? hu))
                      obtain ⟨us', hus'l, hus'z⟩ := ihu ys (Nat.succ.inj hl)
                        (fun q hq => hz q (List.mem_cons_of_mem _ hq))
                      refine ⟨u' :: us', by simp [hus'l], fun q hq => ?_⟩
                      rcases List.mem_cons.mp hq with rfl | hq'
                      · exact hu'
                      · exact hus'z q hq'
            obtain ⟨ks', hks'l, hks'z⟩ := hex ks fs hval.1.1 hval.1.2
            refine ⟨.orL ks' fs l r, rfl, ?_⟩
            simp only [AC0ModPFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
              List.all_eq_true]
            exact ⟨hks'l, hks'z⟩
      obtain ⟨s', hs'eq, hs'val⟩ := hstep
      have h0' : ∀ T ∈ a0 ++ [s.sequent hp], T ∈ b0 ++ [s'.sequent hp] := fun T hT => by
        rw [hs'eq]
        rcases List.mem_append.mp hT with hL | hR
        · exact List.mem_append_left _ (h0 T hL)
        · exact List.mem_append_right _ hR
      obtain ⟨xs', hxs'v, hxs'l, hxs'b, hxs'm⟩ := dd_remap_steps xs (a0 ++ [s.sequent hp])
        (b0 ++ [s'.sequent hp]) h0' hval.2 (fun t ht => hbd t (List.mem_cons_of_mem _ ht))
      refine ⟨s' :: xs', by simp [ac0ModPStepsValid, hs'val, hxs'v],
        by simp [hxs'l], fun t ht => ?_, hxs'm⟩
      rcases List.mem_cons.mp ht with rfl | ht'
      · rw [hs'eq]; exact hsbd
      · exact hxs'b t ht'

private theorem dd_mono_avail {p n D W k : Nat} {hp : 0 < p} {cnf : CNF n}
    {a b : List (AC0ModPSequent p n)} {S : AC0ModPSequent p n}
    (hab : ∀ T ∈ a, T ∈ b) (h : DepthDerives hp cnf a D W S k) :
    DepthDerives hp cnf b D W S k := by
  obtain ⟨ss, hv, hl, hb, hm⟩ := h
  obtain ⟨ss', hv', hl', hb', hm'⟩ := dd_remap_steps ss a b hab hv hb
  exact ⟨ss', hv', by omega, hb', hm' S hm⟩

private theorem dd_bind {p n D W k₁ k₂ : Nat} {hp : 0 < p} {cnf : CNF n}
    {avail : List (AC0ModPSequent p n)} {S₁ S₂ : AC0ModPSequent p n}
    (h1 : DepthDerives hp cnf avail D W S₁ k₁)
    (h2 : DepthDerives hp cnf (avail ++ [S₁]) D W S₂ k₂) :
    DepthDerives hp cnf avail D W S₂ (k₁ + k₂) := by
  obtain ⟨s1, hv1, hl1, hb1, hm1⟩ := h1
  have hsub : ∀ T ∈ avail ++ [S₁], T ∈ ac0ModPRun hp avail s1 := fun T hT => by
    rcases List.mem_append.mp hT with hL | hR
    · exact dd_mem_run_of_avail hp avail s1 hL
    · rw [List.mem_singleton.mp hR]; exact hm1
  obtain ⟨s2, hv2, hl2, hb2, hm2⟩ := dd_mono_avail hsub h2
  refine ⟨s1 ++ s2, dd_append hp cnf avail s1 s2 hv1 hv2, by rw [List.length_append]; omega,
    fun t ht => ?_, by rw [ac0ModPRun_append]; exact hm2⟩
  rcases List.mem_append.mp ht with hL | hR
  · exact hb1 t hL
  · exact hb2 t hR

private theorem dd_struct {p n D W k : Nat} {hp : 0 < p} {cnf : CNF n}
    {avail : List (AC0ModPSequent p n)} {S : AC0ModPSequent p n}
    {l r : List (AC0ModPFormula p n)}
    (h : DepthDerives hp cnf avail D W S k)
    (hl : ∀ φ ∈ S.lhs, φ ∈ l) (hr : ∀ ψ ∈ S.rhs, ψ ∈ r)
    (hd : (AC0ModPSequent.mk l r).depth ≤ D) (hs : (AC0ModPSequent.mk l r).size ≤ W) :
    DepthDerives hp cnf avail D W ⟨l, r⟩ (k + 1) := by
  refine dd_bind h ?_
  obtain ⟨idx, hidx⟩ := dd_get_of_mem (l := avail ++ [S]) (List.mem_append_right _ List.mem_cons_self)
  exact dd_step (.struct idx l r) (by
    simp only [AC0ModPFregeStep.isValid, hidx, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hl, hr⟩) hd hs

private theorem dd_cut {p n D W k₁ k₂ : Nat} {hp : 0 < p} {cnf : CNF n}
    {avail : List (AC0ModPSequent p n)} {φ : AC0ModPFormula p n}
    {l r : List (AC0ModPFormula p n)}
    (h1 : DepthDerives hp cnf avail D W ⟨l, φ :: r⟩ k₁)
    (h2 : DepthDerives hp cnf avail D W ⟨φ :: l, r⟩ k₂)
    (hd : (AC0ModPSequent.mk l r).depth ≤ D) (hs : (AC0ModPSequent.mk l r).size ≤ W) :
    DepthDerives hp cnf avail D W ⟨l, r⟩ (k₁ + k₂ + 1) := by
  have h3 : DepthDerives hp cnf ((avail ++ [⟨l, φ :: r⟩]) ++ [⟨φ :: l, r⟩]) D W ⟨l, r⟩ 1 := by
    obtain ⟨i, hi⟩ := dd_get_of_mem (l := (avail ++ [⟨l, φ :: r⟩]) ++ [⟨φ :: l, r⟩])
      (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
    obtain ⟨j, hj⟩ := dd_get_of_mem (l := (avail ++ [⟨l, φ :: r⟩]) ++ [⟨φ :: l, r⟩])
      (List.mem_append_right _ List.mem_cons_self)
    exact dd_step (.cut i j φ l r)
      (by simp only [AC0ModPFregeStep.isValid, hi, hj, decide_true, Bool.and_self]) hd hs
  exact dd_mono_k (dd_bind h1 (dd_bind (dd_mono_avail (fun T hT => List.mem_append_left _ hT) h2) h3))
    (by omega)

private theorem dd_negL {p n D W k : Nat} {hp : 0 < p} {cnf : CNF n}
    {avail : List (AC0ModPSequent p n)} {φ : AC0ModPFormula p n}
    {l r : List (AC0ModPFormula p n)}
    (h : DepthDerives hp cnf avail D W ⟨l, φ :: r⟩ k)
    (hd : (AC0ModPSequent.mk (.neg φ :: l) r).depth ≤ D)
    (hs : (AC0ModPSequent.mk (.neg φ :: l) r).size ≤ W) :
    DepthDerives hp cnf avail D W ⟨.neg φ :: l, r⟩ (k + 1) := by
  refine dd_bind h ?_
  obtain ⟨i, hi⟩ := dd_get_of_mem (l := avail ++ [⟨l, φ :: r⟩])
    (List.mem_append_right _ List.mem_cons_self)
  exact dd_step (.negL i φ l r) (by simp [AC0ModPFregeStep.isValid, hi]) hd hs

private theorem dd_negR {p n D W k : Nat} {hp : 0 < p} {cnf : CNF n}
    {avail : List (AC0ModPSequent p n)} {φ : AC0ModPFormula p n}
    {l r : List (AC0ModPFormula p n)}
    (h : DepthDerives hp cnf avail D W ⟨φ :: l, r⟩ k)
    (hd : (AC0ModPSequent.mk l (.neg φ :: r)).depth ≤ D)
    (hs : (AC0ModPSequent.mk l (.neg φ :: r)).size ≤ W) :
    DepthDerives hp cnf avail D W ⟨l, .neg φ :: r⟩ (k + 1) := by
  refine dd_bind h ?_
  obtain ⟨i, hi⟩ := dd_get_of_mem (l := avail ++ [⟨φ :: l, r⟩])
    (List.mem_append_right _ List.mem_cons_self)
  exact dd_step (.negR i φ l r) (by simp [AC0ModPFregeStep.isValid, hi]) hd hs

private theorem dd_orR {p n D W k : Nat} {hp : 0 < p} {cnf : CNF n}
    {avail : List (AC0ModPSequent p n)} (idx : Nat) (fs l r : List (AC0ModPFormula p n))
    (hidx : idx < fs.length)
    (h : DepthDerives hp cnf avail D W ⟨l, fs.getD idx (.const false) :: r⟩ k)
    (hd : (AC0ModPSequent.mk l (.bigOr fs :: r)).depth ≤ D)
    (hs : (AC0ModPSequent.mk l (.bigOr fs :: r)).size ≤ W) :
    DepthDerives hp cnf avail D W ⟨l, .bigOr fs :: r⟩ (k + 1) := by
  refine dd_bind h ?_
  obtain ⟨i, hi⟩ := dd_get_of_mem (l := avail ++ [⟨l, fs.getD idx (.const false) :: r⟩])
    (List.mem_append_right _ List.mem_cons_self)
  exact dd_step (.orR i idx fs l r)
    (by simp only [AC0ModPFregeStep.isValid, hidx, decide_true, Bool.true_and, hi]) hd hs

private theorem dd_to_derivation {p n D W k : Nat} {hp : 0 < p} {cnf : CNF n}
    {target : AC0ModPSequent p n}
    (h : DepthDerives hp cnf [] D W target k)
    (htd : target.depth ≤ D) (hts : target.size ≤ W) :
    ∃ π : AC0ModPFregeDerivation p hp cnf D target, π.symbolSize ≤ (k + 1) * W + 1 := by
  obtain ⟨ss, hv, hlen, hbd, hmem⟩ := h
  obtain ⟨idx, hidx⟩ := dd_get_of_mem hmem
  let lastStep : AC0ModPFregeStep p n := .struct idx target.lhs target.rhs
  have hlast_v : lastStep.isValid hp cnf (ac0ModPRun hp [] ss) = true := by
    simp [lastStep, AC0ModPFregeStep.isValid, hidx]
  have hv_all : ac0ModPStepsValid hp cnf [] (ss ++ [lastStep]) = true :=
    dd_append hp cnf [] ss [lastStep] hv (by simp [ac0ModPStepsValid, hlast_v])
  have hrun_eq : ∀ (a : List (AC0ModPSequent p n)) (xs : List (AC0ModPFregeStep p n)),
      ac0ModPRun hp a xs = a ++ xs.map (AC0ModPFregeStep.sequent hp) := by
    intro a xs
    induction xs generalizing a with
    | nil => simp [ac0ModPRun]
    | cons s xs ih => simp [ac0ModPRun, ih, List.append_assoc]
  have hbd_all : ∀ S ∈ ac0ModPRun hp [] (ss ++ [lastStep]), S.depth ≤ D ∧ S.size ≤ W := by
    rw [hrun_eq, List.nil_append, List.map_append, List.map_singleton]
    intro S hS
    rcases List.mem_append.mp hS with hL | hR
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hL; exact hbd s hs
    · rw [List.mem_singleton.mp hR]; exact ⟨htd, hts⟩
  have hfold_sum : ∀ (xs : List (AC0ModPSequent p n)) (init : Nat),
      (∀ S ∈ xs, S.size ≤ W) → xs.foldl (fun acc S => acc + S.size) init ≤ init + xs.length * W := by
    intro xs
    induction xs with
    | nil => intro init _; simp
    | cons S xs ih =>
        intro init hxs
        dsimp only [List.foldl_cons, List.length_cons]
        have h1 := ih (init + S.size) fun T hT => hxs T (List.mem_cons_of_mem _ hT)
        have hS := hxs S List.mem_cons_self
        rw [Nat.add_mul, Nat.one_mul]; omega
  refine ⟨{
    steps := ss ++ [lastStep]
    valid := hv_all
    nonempty := by simp
    last_eq := ac0ModPRun_getD_last hp lastStep ss
    depth_le := foldl_max_le_bound AC0ModPSequent.depth _ 0 D (Nat.zero_le D)
      (fun S hS => (hbd_all S hS).1)
  }, ?_⟩
  dsimp only [AC0ModPFregeDerivation.symbolSize]
  have hsum := hfold_sum (ac0ModPRun hp [] (ss ++ [lastStep])) 0 fun S hS => (hbd_all S hS).2
  rw [Nat.zero_add, ac0ModPRun_length, List.length_nil, Nat.zero_add, List.length_append,
    List.length_singleton] at hsum
  have hmul : (ss.length + 1) * W ≤ (k + 1) * W := Nat.mul_le_mul_right W (Nat.add_le_add_right hlen 1)
  omega

private theorem dd_listSumSize_append {p n : Nat} (l₁ l₂ : List (AC0ModPFormula p n)) :
    AC0ModPCircuit.size.listSumSize (l₁ ++ l₂) =
      AC0ModPCircuit.size.listSumSize l₁ + AC0ModPCircuit.size.listSumSize l₂ := by
  induction l₁ with
  | nil => simp [AC0ModPCircuit.size.listSumSize]
  | cons a as ih => simp only [List.cons_append, AC0ModPCircuit.size.listSumSize, ih, Nat.add_assoc]

private theorem dd_seq_depth_le {p n D : Nat} (l r : List (AC0ModPFormula p n))
    (hl : ∀ φ ∈ l, φ.depth ≤ D) (hr : ∀ ψ ∈ r, ψ.depth ≤ D) :
    (AC0ModPSequent.mk l r).depth ≤ D :=
  Nat.max_le.mpr ⟨AC0ModPCircuit.listMaxDepth_le D l hl, AC0ModPCircuit.listMaxDepth_le D r hr⟩

private theorem dd_seq_size_le {p n M W : Nat} (l r : List (AC0ModPFormula p n))
    (hl : ∀ φ ∈ l, φ.size ≤ M) (hr : ∀ ψ ∈ r, ψ.size ≤ M)
    (hW : (l.length + r.length) * M + 1 ≤ W) :
    (AC0ModPSequent.mk l r).size ≤ W := by
  have h1 := AC0ModPCircuit.listSumSize_le M l hl
  have h2 := AC0ModPCircuit.listSumSize_le M r hr
  dsimp only [AC0ModPSequent.size]
  rw [Nat.add_mul] at hW; omega

/-- Helper: gather a list of `DepthDerives` premises and fire a single `.andR` step. -/
private theorem dd_andR_from_forall {p n D W k₀ : Nat} {hp : 0 < p} {cnf : CNF n}
    (l r : List (AC0ModPFormula p n)) :
    ∀ (xs : List (AC0ModPFormula p n)) (avail : List (AC0ModPSequent p n)),
      (∀ f ∈ xs, DepthDerives hp cnf avail D W ⟨l, f :: r⟩ k₀) →
      ∃ ss : List (AC0ModPFregeStep p n),
        ac0ModPStepsValid hp cnf avail ss = true ∧
        ss.length ≤ xs.length * k₀ ∧
        (∀ s ∈ ss, (s.sequent hp).depth ≤ D ∧ (s.sequent hp).size ≤ W) ∧
        ∀ f ∈ xs, ⟨l, f :: r⟩ ∈ ac0ModPRun hp avail ss
  | [], avail, _ => ⟨[], rfl, Nat.zero_le _, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | f :: xs, avail, hall => by
      obtain ⟨s1, hv1, hl1, hb1, hm1⟩ := hall f List.mem_cons_self
      have hall' : ∀ g ∈ xs, DepthDerives hp cnf (ac0ModPRun hp avail s1) D W ⟨l, g :: r⟩ k₀ :=
        fun g hg => dd_mono_avail (fun T hT => dd_mem_run_of_avail hp avail s1 hT)
          (hall g (List.mem_cons_of_mem _ hg))
      obtain ⟨s2, hv2, hl2, hb2, hm2⟩ := dd_andR_from_forall l r xs (ac0ModPRun hp avail s1) hall'
      refine ⟨s1 ++ s2, dd_append hp cnf avail s1 s2 hv1 hv2, ?_, fun t ht => ?_, fun g hg => ?_⟩
      · rw [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      · rcases List.mem_append.mp ht with hL | hR
        · exact hb1 t hL
        · exact hb2 t hR
      · rw [ac0ModPRun_append]
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact dd_mem_run_of_avail hp _ s2 hm1
        · exact hm2 g hg'

/-- Helper: gather a list of `DepthDerives` premises and fire a single `.orL` step. -/
private theorem dd_orL_from_forall {p n D W k₀ : Nat} {hp : 0 < p} {cnf : CNF n}
    (l r : List (AC0ModPFormula p n)) :
    ∀ (xs : List (AC0ModPFormula p n)) (avail : List (AC0ModPSequent p n)),
      (∀ f ∈ xs, DepthDerives hp cnf avail D W ⟨f :: l, r⟩ k₀) →
      ∃ ss : List (AC0ModPFregeStep p n),
        ac0ModPStepsValid hp cnf avail ss = true ∧
        ss.length ≤ xs.length * k₀ ∧
        (∀ s ∈ ss, (s.sequent hp).depth ≤ D ∧ (s.sequent hp).size ≤ W) ∧
        ∀ f ∈ xs, ⟨f :: l, r⟩ ∈ ac0ModPRun hp avail ss
  | [], avail, _ => ⟨[], rfl, Nat.zero_le _, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | f :: xs, avail, hall => by
      obtain ⟨s1, hv1, hl1, hb1, hm1⟩ := hall f List.mem_cons_self
      have hall' : ∀ g ∈ xs, DepthDerives hp cnf (ac0ModPRun hp avail s1) D W ⟨g :: l, r⟩ k₀ :=
        fun g hg => dd_mono_avail (fun T hT => dd_mem_run_of_avail hp avail s1 hT)
          (hall g (List.mem_cons_of_mem _ hg))
      obtain ⟨s2, hv2, hl2, hb2, hm2⟩ := dd_orL_from_forall l r xs (ac0ModPRun hp avail s1) hall'
      refine ⟨s1 ++ s2, dd_append hp cnf avail s1 s2 hv1 hv2, ?_, fun t ht => ?_, fun g hg => ?_⟩
      · rw [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      · rcases List.mem_append.mp ht with hL | hR
        · exact hb1 t hL
        · exact hb2 t hR
      · rw [ac0ModPRun_append]
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact dd_mem_run_of_avail hp _ s2 hm1
        · exact hm2 g hg'

private theorem dd_andR {p n D W k₀ : Nat} {hp : 0 < p} {cnf : CNF n}
    {avail : List (AC0ModPSequent p n)} (fs l r : List (AC0ModPFormula p n))
    (hall : ∀ f ∈ fs, DepthDerives hp cnf avail D W ⟨l, f :: r⟩ k₀)
    (hd : (AC0ModPSequent.mk l (.bigAnd fs :: r)).depth ≤ D)
    (hs : (AC0ModPSequent.mk l (.bigAnd fs :: r)).size ≤ W) :
    DepthDerives hp cnf avail D W ⟨l, .bigAnd fs :: r⟩ (fs.length * k₀ + 1) := by
  obtain ⟨ss, hv, hl, hb, hmem⟩ := dd_andR_from_forall l r fs avail hall
  have hks : ∀ xs : List (AC0ModPFormula p n),
      (∀ f ∈ xs, ⟨l, f :: r⟩ ∈ ac0ModPRun hp avail ss) →
      ∃ ks : List Nat, ks.length = xs.length ∧
        ∀ q ∈ ks.zip xs, ac0ModPGet (ac0ModPRun hp avail ss) q.1 = some ⟨l, q.2 :: r⟩ := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨[], rfl, by simp⟩
    | cons f xs ih =>
        intro hxs
        obtain ⟨k, hk⟩ := dd_get_of_mem (hxs f List.mem_cons_self)
        obtain ⟨ks, hkl, hkz⟩ := ih fun g hg => hxs g (List.mem_cons_of_mem _ hg)
        refine ⟨k :: ks, by simp [hkl], fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hk
        · exact hkz q hq'
  obtain ⟨ks, hkl, hkz⟩ := hks fs hmem
  let stp : AC0ModPFregeStep p n := .andR ks fs l r
  have hsv : stp.isValid hp cnf (ac0ModPRun hp avail ss) = true := by
    simp only [stp, AC0ModPFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨hkl, hkz⟩
  refine ⟨ss ++ [stp], dd_append hp cnf avail ss [stp] hv (by simp [ac0ModPStepsValid, hsv]),
    by rw [List.length_append, List.length_singleton]; omega, fun t ht => ?_,
    by rw [ac0ModPRun_append]; simp [ac0ModPRun, stp, AC0ModPFregeStep.sequent]⟩
  rcases List.mem_append.mp ht with hL | hR
  · exact hb t hL
  · rw [List.mem_singleton.mp hR]; exact ⟨hd, hs⟩

private theorem dd_orL {p n D W k₀ : Nat} {hp : 0 < p} {cnf : CNF n}
    {avail : List (AC0ModPSequent p n)} (fs l r : List (AC0ModPFormula p n))
    (hall : ∀ f ∈ fs, DepthDerives hp cnf avail D W ⟨f :: l, r⟩ k₀)
    (hd : (AC0ModPSequent.mk (.bigOr fs :: l) r).depth ≤ D)
    (hs : (AC0ModPSequent.mk (.bigOr fs :: l) r).size ≤ W) :
    DepthDerives hp cnf avail D W ⟨.bigOr fs :: l, r⟩ (fs.length * k₀ + 1) := by
  obtain ⟨ss, hv, hl, hb, hmem⟩ := dd_orL_from_forall l r fs avail hall
  have hks : ∀ xs : List (AC0ModPFormula p n),
      (∀ f ∈ xs, ⟨f :: l, r⟩ ∈ ac0ModPRun hp avail ss) →
      ∃ ks : List Nat, ks.length = xs.length ∧
        ∀ q ∈ ks.zip xs, ac0ModPGet (ac0ModPRun hp avail ss) q.1 = some ⟨q.2 :: l, r⟩ := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨[], rfl, by simp⟩
    | cons f xs ih =>
        intro hxs
        obtain ⟨k, hk⟩ := dd_get_of_mem (hxs f List.mem_cons_self)
        obtain ⟨ks, hkl, hkz⟩ := ih fun g hg => hxs g (List.mem_cons_of_mem _ hg)
        refine ⟨k :: ks, by simp [hkl], fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hk
        · exact hkz q hq'
  obtain ⟨ks, hkl, hkz⟩ := hks fs hmem
  let stp : AC0ModPFregeStep p n := .orL ks fs l r
  have hsv : stp.isValid hp cnf (ac0ModPRun hp avail ss) = true := by
    simp only [stp, AC0ModPFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨hkl, hkz⟩
  refine ⟨ss ++ [stp], dd_append hp cnf avail ss [stp] hv (by simp [ac0ModPStepsValid, hsv]),
    by rw [List.length_append, List.length_singleton]; omega, fun t ht => ?_,
    by rw [ac0ModPRun_append]; simp [ac0ModPRun, stp, AC0ModPFregeStep.sequent]⟩
  rcases List.mem_append.mp ht with hL | hR
  · exact hb t hL
  · rw [List.mem_singleton.mp hR]; exact ⟨hd, hs⟩

/-- **Syntactic `AC⁰[p]`-Frege Fermat Nonzero-Residue Equivalence (`modP_fermat_nonzero_equiv_deriv`):**
for every modulus `p ≥ 2` and formula list `fs`, pure `AC⁰[p]`-Frege at depth `2 + listMaxDepth fs`
constructively derives both directions of `¬ MOD_{p, 0}(fs) ↔ ⋁_{r ≠ 0} MOD_{p, r}(fs)` in
polynomial size `O(p² · (1 + listSumSize fs))`. -/
theorem modP_fermat_nonzero_equiv_deriv {p n : Nat} (hp : 0 < p) (cnf : CNF n)
    (fs : List (AC0ModPFormula p n)) :
    let D := 2 + AC0ModPCircuit.depth.listMaxDepth fs
    let S := 1 + AC0ModPCircuit.size.listSumSize fs
    let M0 : AC0ModPFormula p n := .modPGate ⟨0, hp⟩ fs
    let NZ : AC0ModPFormula p n := .bigOr (nonzeroModPGates fs)
    (∃ p1 : AC0ModPFregeDerivation p hp cnf D ⟨[.neg M0], [NZ]⟩,
      p1.symbolSize ≤ (4 * p + 6) * (2 * (p + 2) * S + 8) + 1) ∧
    (∃ p2 : AC0ModPFregeDerivation p hp cnf D ⟨[NZ], [.neg M0]⟩,
      p2.symbolSize ≤ (4 * p + 6) * (2 * (p + 2) * S + 8) + 1) := by
  set D := 2 + AC0ModPCircuit.depth.listMaxDepth fs
  set S := 1 + AC0ModPCircuit.size.listSumSize fs
  set M0 : AC0ModPFormula p n := .modPGate ⟨0, hp⟩ fs
  set NZ : AC0ModPFormula p n := .bigOr (nonzeroModPGates fs)
  set W := 2 * (p + 2) * S + 8
  have hgate_d : ∀ r : Fin p, (AC0ModPCircuit.modPGate r fs).depth ≤ D := fun r => by
    dsimp only [AC0ModPCircuit.depth, D]; omega
  have hgate_s : ∀ r : Fin p, (AC0ModPCircuit.modPGate r fs).size = S := fun r => rfl
  have hnegM0_s : (AC0ModPCircuit.neg M0).size = S + 1 := by
    dsimp only [AC0ModPCircuit.size, M0, S]; omega
  have hnegM0_d : (AC0ModPCircuit.neg M0).depth ≤ D := hgate_d ⟨0, hp⟩
  have hnz_len : (nonzeroModPGates fs).length ≤ p := by
    dsimp only [nonzeroModPGates]
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])
  have hNZ_d : NZ.depth ≤ D := by
    dsimp only [NZ, AC0ModPCircuit.depth]
    have h1 : AC0ModPCircuit.depth.listMaxDepth (nonzeroModPGates fs) ≤
        1 + AC0ModPCircuit.depth.listMaxDepth fs :=
      AC0ModPCircuit.listMaxDepth_le _ _ fun c hc => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hc
        dsimp only [AC0ModPCircuit.depth]; omega
    omega
  have hNZ_s : NZ.size ≤ (p + 1) * S := by
    dsimp only [NZ, AC0ModPCircuit.size]
    have h1 := AC0ModPCircuit.listSumSize_le S (nonzeroModPGates fs) fun c hc => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hc; exact Nat.le_of_eq (hgate_s r)
    have h2 : (nonzeroModPGates fs).length * S ≤ p * S := Nat.mul_le_mul_right S hnz_len
    have hS1 : 1 ≤ S := by dsimp only [S]; omega
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hNZ_S_add : (p + 1) * S + (p + 2) * S + 4 ≤ W := by
    have hsum : (p + 1) * S + (p + 2) * S ≤ 2 * (p + 2) * S := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right S (by omega)
    dsimp only [W]; omega
  constructor
  · -- Direction 1: `¬ M0 ⊢ NZ` by cutting every nonzero `r` out of `modPExhaust fs`
    have hcut_nz : ∀ (rs : List (Fin p)) (avail : List (AC0ModPSequent p n)),
        rs.length ≤ p →
        (∀ r ∈ rs, r.val ≠ 0) →
        ⟨[], (rs.map fun r => .modPGate r fs) ++ [M0, NZ]⟩ ∈ avail →
        DepthDerives hp cnf avail D W ⟨[], [M0, NZ]⟩ (rs.length * 4) := by
      intro rs
      induction rs with
      | nil => intro avail _ _ hav; simpa using dd_of_avail hav
      | cons r rs ih =>
          intro avail hlen hne hav
          have hr_nz : r.val ≠ 0 := hne r List.mem_cons_self
          have hr_mem_nz : AC0ModPCircuit.modPGate r fs ∈ nonzeroModPGates fs :=
            List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨List.mem_finRange r, decide_eq_true hr_nz⟩, rfl⟩
          obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hr_mem_nz
          let G := AC0ModPCircuit.modPGate r fs
          have hax : DepthDerives hp cnf avail D W ⟨[G], [G]⟩ 1 :=
            dd_step (.ax G) rfl
              (dd_seq_depth_le [G] [G] (by simp [G, hgate_d]) (by simp [G, hgate_d]))
              (by dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
                    AC0ModPCircuit.size.listSumSize, G]
                  rw [hgate_s]
                  have : 2 * S ≤ 2 * (p + 2) * S := Nat.mul_le_mul_right S (by omega)
                  dsimp only [W]; omega)
          have horR : DepthDerives hp cnf avail D W ⟨[G], [NZ]⟩ 2 := by
            have hgetD : (nonzeroModPGates fs).getD idx (.const false) = G := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some, hidx_eq]
            exact dd_orR idx (nonzeroModPGates fs) [G] [] hidx_lt (hgetD.symm ▸ hax)
              (dd_seq_depth_le [G] [NZ] (by simp [G, hgate_d]) (by simp [hNZ_d]))
              (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, G]
                  rw [hgate_s]; change S + 0 + (NZ.size + 0) + 1 ≤ W
                  have : S ≤ (p + 2) * S := Nat.le_mul_of_pos_left S (by omega)
                  omega)
          let tail := (rs.map fun q => AC0ModPCircuit.modPGate q fs) ++ [M0, NZ]
          have htail_d : ∀ ψ ∈ tail, ψ.depth ≤ D := fun ψ hψ => by
            rcases List.mem_append.mp hψ with h1 | h2
            · obtain ⟨q, _, rfl⟩ := List.mem_map.mp h1; exact hgate_d q
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact hgate_d ⟨0, hp⟩
              · rw [List.mem_singleton.mp h3]; exact hNZ_d
          have htail_s : AC0ModPCircuit.size.listSumSize tail ≤ (rs.length + 1) * S + (p + 1) * S := by
            dsimp only [tail]
            rw [dd_listSumSize_append]
            have h1 := AC0ModPCircuit.listSumSize_le S (rs.map fun q => AC0ModPCircuit.modPGate q fs)
              fun ψ hψ => by obtain ⟨q, _, rfl⟩ := List.mem_map.mp hψ; exact Nat.le_of_eq (hgate_s q)
            rw [List.length_map] at h1
            dsimp only [AC0ModPCircuit.size.listSumSize, M0]
            rw [hgate_s, Nat.add_mul, Nat.one_mul]; omega
          have hrslen : rs.length + 1 ≤ p := by rw [List.length_cons] at hlen; omega
          have htail_W : AC0ModPCircuit.size.listSumSize tail + S + 1 ≤ W := by
            have h1 : (rs.length + 1) * S ≤ p * S := Nat.mul_le_mul_right S hrslen
            have h2 : p * S + S ≤ (p + 2) * S := by
              rw [show p * S + S = (p + 1) * S by ring]; exact Nat.mul_le_mul_right S (by omega)
            omega
          have horR_w : DepthDerives hp cnf avail D W ⟨[G], tail⟩ 3 :=
            dd_struct horR (fun φ hφ => hφ)
              (fun ψ hψ => by
                rw [List.mem_singleton.mp hψ]
                exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
              (dd_seq_depth_le [G] tail (by simp [G, hgate_d]) htail_d)
              (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, G]
                  rw [hgate_s]; omega)
          have hcut : DepthDerives hp cnf avail D W ⟨[], tail⟩ 4 :=
            dd_cut (dd_of_avail (by simpa [tail, G, List.map_cons, List.cons_append] using hav)) horR_w
              (dd_seq_depth_le [] tail (by simp) htail_d)
              (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]; omega)
          have hrec := ih (avail ++ [⟨[], tail⟩]) (by omega)
            (fun q hq => hne q (List.mem_cons_of_mem _ hq))
            (List.mem_append_right _ List.mem_cons_self)
          exact dd_mono_k (dd_bind hcut hrec) (by rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega)
    let nzList := (List.finRange p).filter (fun r => decide (r.val ≠ 0))
    have hnz_l : nzList.length ≤ p :=
      Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])
    have hexh : DepthDerives hp cnf [] D W
        ⟨[], (List.finRange p).map fun r => .modPGate r fs⟩ 1 :=
      dd_step (.modPExhaust fs) rfl
        (dd_seq_depth_le [] _ (by simp) fun ψ hψ => by
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hψ; exact hgate_d r)
        (by dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
              AC0ModPCircuit.size.listSumSize]
            have h1 := AC0ModPCircuit.listSumSize_le S
              ((List.finRange p).map fun r => AC0ModPCircuit.modPGate r fs) fun ψ hψ => by
                obtain ⟨r, _, rfl⟩ := List.mem_map.mp hψ; exact Nat.le_of_eq (hgate_s r)
            rw [List.length_map, List.length_finRange] at h1
            have : p * S ≤ 2 * (p + 2) * S := Nat.mul_le_mul_right S (by omega)
            dsimp only [W]; omega)
    have hwk : DepthDerives hp cnf [] D W
        ⟨[], (nzList.map fun r => .modPGate r fs) ++ [M0, NZ]⟩ 2 :=
      dd_struct hexh (fun _ h => by cases h)
        (fun ψ hψ => by
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hψ
          by_cases h0 : r.val = 0
          · have hr0 : r = ⟨0, hp⟩ := Fin.ext h0
            subst hr0; exact List.mem_append_right _ List.mem_cons_self
          · exact List.mem_append_left _ (List.mem_map.mpr
              ⟨r, List.mem_filter.mpr ⟨List.mem_finRange r, decide_eq_true h0⟩, rfl⟩))
        (dd_seq_depth_le [] _ (by simp) fun ψ hψ => by
          rcases List.mem_append.mp hψ with h1 | h2
          · obtain ⟨r, _, rfl⟩ := List.mem_map.mp h1; exact hgate_d r
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact hgate_d ⟨0, hp⟩
            · rw [List.mem_singleton.mp h3]; exact hNZ_d)
        (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]
            rw [dd_listSumSize_append]
            have h1 := AC0ModPCircuit.listSumSize_le S
              (nzList.map fun r => AC0ModPCircuit.modPGate r fs) fun ψ hψ => by
                obtain ⟨r, _, rfl⟩ := List.mem_map.mp hψ; exact Nat.le_of_eq (hgate_s r)
            rw [List.length_map] at h1
            have h2 : nzList.length * S ≤ p * S := Nat.mul_le_mul_right S hnz_l
            dsimp only [AC0ModPCircuit.size.listSumSize, M0]
            rw [hgate_s]
            have h3 : p * S + S ≤ (p + 2) * S := by
              rw [show p * S + S = (p + 1) * S by ring]; exact Nat.mul_le_mul_right S (by omega)
            omega)
    have hdone := dd_bind hwk (hcut_nz nzList _ hnz_l
      (fun r hr => of_decide_eq_true (List.mem_filter.mp hr).2)
      (List.mem_append_right _ List.mem_cons_self))
    have hneg_d : (AC0ModPSequent.mk [.neg M0] [NZ]).depth ≤ D :=
      dd_seq_depth_le [.neg M0] [NZ]
        (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact hnegM0_d)
        (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hNZ_d)
    have hneg_s : (AC0ModPSequent.mk [.neg M0] [NZ]).size ≤ W := by
      dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]
      rw [hnegM0_s]
      have : S ≤ (p + 2) * S := Nat.le_mul_of_pos_left S (by omega)
      omega
    have hneg : DepthDerives hp cnf [] D W ⟨[.neg M0], [NZ]⟩ (2 + nzList.length * 4 + 1) :=
      dd_negL hdone hneg_d hneg_s
    have hneg' : DepthDerives hp cnf [] D W ⟨[.neg M0], [NZ]⟩ (4 * p + 5) :=
      dd_mono_k hneg (by omega)
    exact dd_to_derivation hneg' hneg_d hneg_s
  · -- Direction 2: `NZ ⊢ ¬ M0` via `modPUnique` + `negR` + `orL`
    have hprem : ∀ f ∈ nonzeroModPGates fs, DepthDerives hp cnf [] D W ⟨[f], [.neg M0]⟩ 3 := by
      intro f hf
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hf
      have hr_nz : r.val ≠ 0 := of_decide_eq_true (List.mem_filter.mp hr).2
      have hne : r ≠ ⟨0, hp⟩ := fun heq => hr_nz (congrArg Fin.val heq)
      have hu : DepthDerives hp cnf [] D W ⟨[.modPGate r fs, M0], []⟩ 1 :=
        dd_step (.modPUnique r ⟨0, hp⟩ fs) (by simp [AC0ModPFregeStep.isValid, hne])
          (dd_seq_depth_le _ [] (by simp [M0, hgate_d]) (by simp))
          (by dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
                AC0ModPCircuit.size.listSumSize, M0]
              rw [hgate_s, hgate_s]
              have : 2 * S ≤ 2 * (p + 2) * S := Nat.mul_le_mul_right S (by omega)
              dsimp only [W]; omega)
      have hsw : DepthDerives hp cnf [] D W ⟨[M0, .modPGate r fs], []⟩ 2 :=
        dd_struct hu
          (fun φ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hφ'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rw [List.mem_singleton.mp hφ']; exact List.mem_cons_self)
          (fun _ h => by cases h)
          (dd_seq_depth_le _ [] (by simp [M0, hgate_d]) (by simp))
          (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, M0]
              rw [hgate_s, hgate_s]
              have : 2 * S ≤ 2 * (p + 2) * S := Nat.mul_le_mul_right S (by omega)
              dsimp only [W]; omega)
      exact dd_negR hsw
        (dd_seq_depth_le _ _ (by simp [hgate_d])
          (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hnegM0_d))
        (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]
            rw [hgate_s, hnegM0_s]
            have : 2 * S ≤ 2 * (p + 2) * S := Nat.mul_le_mul_right S (by omega)
            dsimp only [W]; omega)
    have hdir2_d : (AC0ModPSequent.mk [NZ] [.neg M0]).depth ≤ D :=
      dd_seq_depth_le [NZ] [.neg M0]
        (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact hNZ_d)
        (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hnegM0_d)
    have hdir2_s : (AC0ModPSequent.mk [NZ] [.neg M0]).size ≤ W := by
      dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]
      rw [hnegM0_s]
      have : S ≤ (p + 2) * S := Nat.le_mul_of_pos_left S (by omega)
      omega
    have horL : DepthDerives hp cnf [] D W ⟨[NZ], [.neg M0]⟩ ((nonzeroModPGates fs).length * 3 + 1) :=
      dd_orL (nonzeroModPGates fs) [] [.neg M0] hprem hdir2_d hdir2_s
    have horL' : DepthDerives hp cnf [] D W ⟨[NZ], [.neg M0]⟩ (4 * p + 5) :=
      dd_mono_k horL (by omega)
    exact dd_to_derivation horL' hdir2_d hdir2_s

/-! ## Section 2: Unconditional Fixed-Depth `c₀ = 3` Quasipolynomial Collapse -/

/-- **Seeded Depth-`3` `AC⁰[p]`-Frege Refutation (`BKZSeededDepth3Refutation p hp cnf`):**
formalizes BKZ's constant-depth `c₀ = 3` refutation with randomized Razborov–Smolensky / `sWPHP`
seed elimination: a finite nonempty seed space `Fin numSeeds`, a uniform family of genuine
depth-`≤ 3` `AC0ModPFregeDerivation p hp cnf 3 ⟨[], badList ω⟩` derivations of symbol size
`≤ sizeBound`, and a certified `< 1/2` error-rate bound across every Boolean assignment `x`. -/
structure BKZSeededDepth3Refutation (p : Nat) (hp : 0 < p) {n : Nat} (cnf : CNF n) where
  numSeeds : Nat
  numSeeds_pos : 0 < numSeeds
  badList : Fin numSeeds → List (AC0ModPFormula p n)
  deriv : ∀ ω : Fin numSeeds, AC0ModPFregeDerivation p hp cnf 3 ⟨[], badList ω⟩
  sizeBound : Nat
  size_le : ∀ ω : Fin numSeeds, (deriv ω).symbolSize ≤ sizeBound
  error_lt_half : ∀ x : Fin n → Bool,
    2 * (Finset.univ.filter fun ω : Fin numSeeds =>
      (badList ω).any (fun b => b.eval x) = true).card < numSeeds

/-- **Unconditional Soundness of `BKZSeededDepth3Refutation` (`bkzSeededDepth3_sound`):**
every seeded depth-`3` refutation certifies `cnf.Unsatisfiable`. -/
theorem bkzSeededDepth3_sound {p n : Nat} {hp : 0 < p} {cnf : CNF n}
    (π : BKZSeededDepth3Refutation p hp cnf) : cnf.Unsatisfiable := by
  intro x
  cases hx : cnf.eval x with
  | false => rfl
  | true =>
      exfalso
      let Bad : Finset (Fin π.numSeeds) :=
        Finset.univ.filter fun ω : Fin π.numSeeds => (π.badList ω).any (fun b => b.eval x) = true
      have hcard_lt : Bad.card < (Finset.univ : Finset (Fin π.numSeeds)).card := by
        have hlt := π.error_lt_half x
        have hpos := π.numSeeds_pos
        rw [Finset.card_univ, Fintype.card_fin]
        dsimp only [Bad]; omega
      have hne : (Finset.univ \ Bad).Nonempty :=
        Finset.sdiff_nonempty.mpr (fun hsub => Nat.not_lt_of_ge (Finset.card_le_card hsub) hcard_lt)
      obtain ⟨ω, hω⟩ := hne
      have hnotBad : ¬ (π.badList ω).any (fun b => b.eval x) = true := by
        intro hbad
        exact (Finset.mem_sdiff.mp hω).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩)
      have hsound := ac0ModPFrege_sound (π.deriv ω) x hx
      dsimp only [AC0ModPSequent.eval] at hsound
      simp only [List.all_nil, Bool.not_true, Bool.false_or] at hsound
      exact hnotBad hsound

/-- Fixed depth-`3` BKZ seeded `AC⁰[p]`-Frege packaged as a sound `CNFProofSystem`. -/
def bkzSeededDepth3System (p : Nat) (hp : 0 < p) : CNFProofSystem where
  Proof := fun cnf => BKZSeededDepth3Refutation p hp cnf
  size := fun π => π.sizeBound
  sound := fun π => bkzSeededDepth3_sound π

/-- Every unextended depth-`3` `AC0ModPFregeRefutation` embeds into `bkzSeededDepth3System` with
identical size (`numSeeds = 1`, empty `badList`). -/
theorem bkzSeededDepth3_p_simulates_flat (p : Nat) (hp : 0 < p) :
    PSimulates (bkzSeededDepth3System p hp) (flatAC0ModPFregeSystem p hp) := by
  refine ⟨1, 1, fun {n cnf} π => ?_⟩
  refine ⟨{
    numSeeds := 1
    numSeeds_pos := Nat.one_pos
    badList := fun _ => []
    deriv := fun _ => π
    sizeBound := π.symbolSize
    size_le := fun _ => Nat.le_refl _
    error_lt_half := fun x => by
      have hemp : (Finset.univ.filter fun _ : Fin 1 =>
          ([] : List (AC0ModPFormula p n)).any (fun b => b.eval x) = true) = ∅ := by
        ext ω; simp
      rw [hemp, Finset.card_empty]; omega
  }, ?_⟩
  dsimp only [bkzSeededDepth3System, flatAC0ModPFregeSystem, ac0ModPFregeSystem]
  simp only [Nat.pow_one, Nat.one_mul]; omega

/-! ### Constructive Depth-`≤ 3` Discrepancy Compiler -/

/-- Canonical depth-`≤ 3` discrepancy formula `⋀ (Γ ++ Δ.map .neg)` for a flat sequent `⟨Γ, Δ⟩`. -/
def discrepancyFormula {p n : Nat} (Γ Δ : List (AC0ModPFormula p n)) : AC0ModPFormula p n :=
  .bigAnd (Γ ++ Δ.map .neg)

/-- `discrepancyFormula Γ Δ` has depth `≤ 3` whenever all formulas in `Γ` and `Δ` have depth `≤ 2`. -/
theorem discrepancyFormula_depth_le {p n : Nat} {Γ Δ : List (AC0ModPFormula p n)}
    (hΓ : ∀ φ ∈ Γ, φ.depth ≤ 2) (hΔ : ∀ ψ ∈ Δ, ψ.depth ≤ 2) :
    (discrepancyFormula Γ Δ).depth ≤ 3 := by
  dsimp only [discrepancyFormula, AC0ModPCircuit.depth]
  have h2 : AC0ModPCircuit.depth.listMaxDepth (Γ ++ Δ.map .neg) ≤ 2 :=
    AC0ModPCircuit.listMaxDepth_le 2 _ fun c hc => by
      rcases List.mem_append.mp hc with h1 | h2
      · exact hΓ c h1
      · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp h2; exact hΔ ψ hψ
  omega

/-- Size bound for `discrepancyFormula Γ Δ` when all formulas in `Γ, Δ` have size `≤ M`. -/
theorem discrepancyFormula_size_le {p n M : Nat} {Γ Δ : List (AC0ModPFormula p n)}
    (hΓ : ∀ φ ∈ Γ, φ.size ≤ M) (hΔ : ∀ ψ ∈ Δ, ψ.size ≤ M) :
    (discrepancyFormula Γ Δ).size ≤ (Γ.length + Δ.length) * (M + 1) + 1 := by
  dsimp only [discrepancyFormula, AC0ModPCircuit.size]
  have h1 := AC0ModPCircuit.listSumSize_le (M + 1) (Γ ++ Δ.map .neg) fun c hc => by
    rcases List.mem_append.mp hc with hL | hR
    · have := hΓ c hL; omega
    · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hR
      dsimp only [AC0ModPCircuit.size]; have := hΔ ψ hψ; omega
  rw [List.length_append, List.length_map] at h1
  omega

/-- Exact semantic characterization: `discrepancyFormula Γ Δ` evaluates to `false` iff the sequent
`⟨Γ, Δ⟩` evaluates to `true`. -/
theorem discrepancyFormula_eval_eq_false_iff {p n : Nat} (Γ Δ : List (AC0ModPFormula p n))
    (x : Fin n → Bool) :
    (discrepancyFormula Γ Δ).eval x = false ↔ (AC0ModPSequent.mk Γ Δ).eval x = true := by
  dsimp only [discrepancyFormula, AC0ModPCircuit.eval, AC0ModPSequent.eval]
  rw [AC0ModPCircuit.evalListAll_eq, List.all_append, List.all_map]
  have hneg : Δ.all ((fun c : AC0ModPFormula p n => c.eval x) ∘ AC0ModPCircuit.neg) =
      !(Δ.any fun c => c.eval x) := by
    induction Δ with
    | nil => rfl
    | cons d ds ih =>
        rw [List.all_cons, List.any_cons, ih]
        dsimp only [Function.comp_def, AC0ModPCircuit.eval]
        cases d.eval x <;> cases ds.any (fun c => c.eval x) <;> rfl
  rw [hneg]
  cases Γ.all (fun c => c.eval x) <;> cases Δ.any (fun c => c.eval x) <;> simp

/-- Constructive depth-`≤ 3` derivation of `⟨Γ, discrepancyFormula Γ Δ :: Δ⟩` in
`≤ 3 * (Γ.length + Δ.length) + 1` steps. -/
private theorem dd_discrepancy_sequent {p n M W : Nat} {hp : 0 < p} {cnf : CNF n}
    (avail : List (AC0ModPSequent p n)) (Γ Δ : List (AC0ModPFormula p n))
    (hΓd : ∀ φ ∈ Γ, φ.depth ≤ 2) (hΔd : ∀ ψ ∈ Δ, ψ.depth ≤ 2)
    (hΓs : ∀ φ ∈ Γ, φ.size ≤ M) (hΔs : ∀ ψ ∈ Δ, ψ.size ≤ M)
    (hW : 2 * (Γ.length + Δ.length + 2) * (M + 1) + 4 ≤ W) :
    DepthDerives hp cnf avail 3 W ⟨Γ, discrepancyFormula Γ Δ :: Δ⟩
      (3 * (Γ.length + Δ.length) + 1) := by
  have hΓ_len_sz : AC0ModPCircuit.size.listSumSize Γ ≤ Γ.length * M :=
    AC0ModPCircuit.listSumSize_le M Γ hΓs
  have hΔ_len_sz : AC0ModPCircuit.size.listSumSize Δ ≤ Δ.length * M :=
    AC0ModPCircuit.listSumSize_le M Δ hΔs
  have hprem : ∀ c ∈ Γ ++ Δ.map .neg, DepthDerives hp cnf avail 3 W ⟨Γ, c :: Δ⟩ 3 := by
    intro c hc
    rcases List.mem_append.mp hc with hL | hR
    · have hcd := hΓd c hL; have hcs := hΓs c hL
      have hax : DepthDerives hp cnf avail 3 W ⟨[c], [c]⟩ 1 :=
        dd_step (.ax c) rfl
          (dd_seq_depth_le [c] [c] (fun _ h => by rw [List.mem_singleton.mp h]; omega)
            (fun _ h => by rw [List.mem_singleton.mp h]; omega))
          (dd_seq_size_le (M := M) [c] [c] (fun _ h => by rw [List.mem_singleton.mp h]; exact hcs)
            (fun _ h => by rw [List.mem_singleton.mp h]; exact hcs) (by
            have h1 : 2 * M ≤ 2 * (Γ.length + Δ.length + 2) * (M + 1) := by
              have : 2 * M ≤ 2 * (M + 1) := by omega
              have h2 : 2 ≤ 2 * (Γ.length + Δ.length + 2) := by omega
              exact Nat.le_trans this (Nat.mul_le_mul_right (M + 1) h2)
            simp only [List.length_singleton]; omega))
      have hwk : DepthDerives hp cnf avail 3 W ⟨Γ, c :: Δ⟩ 2 :=
        dd_struct hax
          (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact hL)
          (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact List.mem_cons_self)
          (dd_seq_depth_le Γ (c :: Δ) (fun φ h => by have := hΓd φ h; omega)
            (fun ψ h => by rcases List.mem_cons.mp h with rfl | h'; omega; have := hΔd ψ h'; omega))
          (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]
              have h1 : (Γ.length + Δ.length + 1) * M ≤ 2 * (Γ.length + Δ.length + 2) * (M + 1) :=
                Nat.mul_le_mul (by omega) (by omega)
              rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at h1; omega)
      exact dd_mono_k hwk (by omega)
    · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hR
      have hψd := hΔd ψ hψ; have hψs := hΔs ψ hψ
      have hax : DepthDerives hp cnf avail 3 W ⟨[ψ], [ψ]⟩ 1 :=
        dd_step (.ax ψ) rfl
          (dd_seq_depth_le [ψ] [ψ] (fun _ h => by rw [List.mem_singleton.mp h]; omega)
            (fun _ h => by rw [List.mem_singleton.mp h]; omega))
          (dd_seq_size_le (M := M) [ψ] [ψ] (fun _ h => by rw [List.mem_singleton.mp h]; exact hψs)
            (fun _ h => by rw [List.mem_singleton.mp h]; exact hψs) (by
            have h1 : 2 * M ≤ 2 * (Γ.length + Δ.length + 2) * (M + 1) :=
              Nat.mul_le_mul (by omega) (by omega)
            simp only [List.length_singleton]; omega))
      have hwk : DepthDerives hp cnf avail 3 W ⟨ψ :: Γ, Δ⟩ 2 :=
        dd_struct hax
          (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact List.mem_cons_self)
          (fun δ hδ => by rw [List.mem_singleton.mp hδ]; exact hψ)
          (dd_seq_depth_le (ψ :: Γ) Δ
            (fun φ h => by rcases List.mem_cons.mp h with rfl | h'; omega; have := hΓd φ h'; omega)
            (fun δ h => by have := hΔd δ h; omega))
          (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]
              have h1 : (Γ.length + Δ.length + 1) * M ≤ 2 * (Γ.length + Δ.length + 2) * (M + 1) :=
                Nat.mul_le_mul (by omega) (by omega)
              rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at h1; omega)
      exact dd_negR hwk
        (dd_seq_depth_le Γ (.neg ψ :: Δ) (fun φ h => by have := hΓd φ h; omega)
          (fun δ h => by
            rcases List.mem_cons.mp h with rfl | h'
            · exact Nat.le_trans hψd (by decide)
            · have := hΔd δ h'; omega))
        (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
            have h1 : (Γ.length + Δ.length + 2) * (M + 1) ≤ 2 * (Γ.length + Δ.length + 2) * (M + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            have h2 : Γ.length * M + Δ.length * M ≤ (Γ.length + Δ.length) * (M + 1) := by
              rw [← Nat.add_mul]; exact Nat.mul_le_mul_left _ (by omega)
            have h3 : (Γ.length + Δ.length + 2) * (M + 1) =
                (Γ.length + Δ.length) * (M + 1) + 2 * (M + 1) := by
              rw [Nat.add_mul]
            omega)
  have handR := dd_andR (Γ ++ Δ.map .neg) Γ Δ hprem
    (dd_seq_depth_le Γ (discrepancyFormula Γ Δ :: Δ)
      (fun φ h => by have := hΓd φ h; omega)
      (fun ψ h => by
        rcases List.mem_cons.mp h with rfl | h'
        · exact discrepancyFormula_depth_le hΓd hΔd
        · have := hΔd ψ h'; omega))
    (by dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]
        have hds := discrepancyFormula_size_le hΓs hΔs
        dsimp only [discrepancyFormula] at hds
        have h1 : Γ.length * M + Δ.length * M ≤ (Γ.length + Δ.length) * (M + 1) := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_left _ (by omega)
        have h2 : 2 * (Γ.length + Δ.length) * (M + 1) ≤ 2 * (Γ.length + Δ.length + 2) * (M + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have h3 : 2 * (Γ.length + Δ.length) * (M + 1) =
            (Γ.length + Δ.length) * (M + 1) + (Γ.length + Δ.length) * (M + 1) := by
          rw [Nat.mul_assoc, Nat.two_mul]
        omega)
  rw [List.length_append, List.length_map, Nat.mul_comm] at handR
  exact handR

/-- Discrepancy formula emitted by compiling one `AC0ModPFregeStep` under flat translation `T`. -/
def stepDiscrepancy {p n : Nat} (hp : 0 < p) (T : AC0ModPFormula p n → AC0ModPFormula p n) :
    AC0ModPFregeStep p n → Option (AC0ModPFormula p n)
  | .hyp c => some (discrepancyFormula [clauseToAC0ModP c] [T (clauseToAC0ModP c)])
  | .ax _ | .constFalseL | .constTrueR | .struct _ _ _ | .cut _ _ _ _ _ => none
  | .negL _ φ _ _ => some (discrepancyFormula [T (.neg φ), T φ] [])
  | .negR _ φ _ _ => some (discrepancyFormula [] [T (.neg φ), T φ])
  | .andL _ k fs _ _ => some (discrepancyFormula [T (.bigAnd fs)] [T (fs.getD k (.const true))])
  | .andR _ fs _ _ => some (discrepancyFormula (fs.map T) [T (.bigAnd fs)])
  | .orL _ fs _ _ => some (discrepancyFormula [T (.bigOr fs)] (fs.map T))
  | .orR _ k fs _ _ => some (discrepancyFormula [T (fs.getD k (.const false))] [T (.bigOr fs)])
  | s =>
      let S := s.sequent hp
      some (discrepancyFormula (S.lhs.map T) (S.rhs.map T))

/-- Helper: every formula occurring in `stepDiscrepancy` has depth `≤ 3` and bounded size. -/
private theorem stepDiscrepancy_bounds {p n M B : Nat} (hp : 0 < p)
    (T : AC0ModPFormula p n → AC0ModPFormula p n)
    (hTd : ∀ φ, (T φ).depth ≤ 2) (hTs : ∀ φ, (T φ).size ≤ M)
    (s : AC0ModPFregeStep p n) (hs : (s.sequent hp).size ≤ B)
    (hM : B ≤ M) {b : AC0ModPFormula p n} (hb : stepDiscrepancy hp T s = some b) :
    b.depth ≤ 3 ∧ b.size ≤ (B + 2) * (M + 1) + 1 := by
  have hlen_le_sz : ∀ xs : List (AC0ModPFormula p n),
      xs.length ≤ AC0ModPCircuit.size.listSumSize xs := by
    intro xs; induction xs with
    | nil => exact Nat.le_refl 0
    | cons a as ih =>
        dsimp only [List.length_cons, AC0ModPCircuit.size.listSumSize]
        have := a.size_pos; omega
  have hmap_d : ∀ xs : List (AC0ModPFormula p n), ∀ φ ∈ xs.map T, φ.depth ≤ 2 := fun xs φ hφ => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hφ; exact hTd a
  have hmap_s : ∀ xs : List (AC0ModPFormula p n), ∀ φ ∈ xs.map T, φ.size ≤ M := fun xs φ hφ => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hφ; exact hTs a
  have hmod : ∀ (s0 : AC0ModPFregeStep p n), (s0.sequent hp).size ≤ B →
      b = discrepancyFormula ((s0.sequent hp).lhs.map T) ((s0.sequent hp).rhs.map T) →
      b.depth ≤ 3 ∧ b.size ≤ (B + 2) * (M + 1) + 1 := by
    intro s0 hs0 hbeq
    subst hbeq
    have hlen : (s0.sequent hp).lhs.length + (s0.sequent hp).rhs.length ≤ B := by
      have h1 := hlen_le_sz (s0.sequent hp).lhs
      have h2 := hlen_le_sz (s0.sequent hp).rhs
      dsimp only [AC0ModPSequent.size] at hs0; omega
    refine ⟨discrepancyFormula_depth_le (hmap_d _) (hmap_d _), ?_⟩
    have h1 := discrepancyFormula_size_le (M := M) (Γ := (s0.sequent hp).lhs.map T)
      (Δ := (s0.sequent hp).rhs.map T) (hmap_s _) (hmap_s _)
    simp only [List.length_map] at h1
    exact Nat.le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1)
  cases s with
  | ax _ | constFalseL | constTrueR | struct _ _ _ | cut _ _ _ _ _ => cases hb
  | hyp c =>
      cases hb
      have hcd : (clauseToAC0ModP (p := p) c).depth ≤ 2 :=
        Nat.le_trans (clauseToAC0ModP_depth_le c) (by decide)
      have hcs : (clauseToAC0ModP (p := p) c).size ≤ M := by
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
          AC0ModPCircuit.size.listSumSize] at hs; omega
      refine ⟨discrepancyFormula_depth_le (by simp [hcd]) (by simp [hTd]), ?_⟩
      have h1 := discrepancyFormula_size_le (M := M) (Γ := [clauseToAC0ModP c])
        (Δ := [T (clauseToAC0ModP c)]) (by simp [hcs]) (by simp [hTs])
      simp only [List.length_singleton] at h1
      exact Nat.le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1)
  | negL _ φ _ _ =>
      cases hb
      refine ⟨discrepancyFormula_depth_le (by simp [hTd]) (by simp), ?_⟩
      have h1 := discrepancyFormula_size_le (M := M) (Γ := [T (.neg φ), T φ]) (Δ := [])
        (by simp [hTs]) (by simp)
      simp only [List.length_cons, List.length_nil] at h1
      exact Nat.le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1)
  | negR _ φ _ _ =>
      cases hb
      refine ⟨discrepancyFormula_depth_le (by simp) (by simp [hTd]), ?_⟩
      have h1 := discrepancyFormula_size_le (M := M) (Γ := []) (Δ := [T (.neg φ), T φ])
        (by simp) (by simp [hTs])
      simp only [List.length_cons, List.length_nil] at h1
      exact Nat.le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1)
  | andL _ k fs _ _ =>
      cases hb
      refine ⟨discrepancyFormula_depth_le (by simp [hTd]) (by simp [hTd]), ?_⟩
      have h1 := discrepancyFormula_size_le (M := M) (Γ := [T (.bigAnd fs)])
        (Δ := [T (fs.getD k (.const true))]) (by simp [hTs]) (by simp [hTs])
      simp only [List.length_singleton] at h1
      exact Nat.le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1)
  | orR _ k fs _ _ =>
      cases hb
      refine ⟨discrepancyFormula_depth_le (by simp [hTd]) (by simp [hTd]), ?_⟩
      have h1 := discrepancyFormula_size_le (M := M) (Γ := [T (fs.getD k (.const false))])
        (Δ := [T (.bigOr fs)]) (by simp [hTs]) (by simp [hTs])
      simp only [List.length_singleton] at h1
      exact Nat.le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1)
  | andR _ fs _ _ =>
      cases hb
      have hfl : fs.length ≤ B := by
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
          AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size] at hs
        have := hlen_le_sz fs; omega
      refine ⟨discrepancyFormula_depth_le (hmap_d fs) (by simp [hTd]), ?_⟩
      have h1 := discrepancyFormula_size_le (M := M) (Γ := fs.map T) (Δ := [T (.bigAnd fs)])
        (hmap_s fs) (by simp [hTs])
      simp only [List.length_map, List.length_singleton] at h1
      exact Nat.le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1)
  | orL _ fs _ _ =>
      cases hb
      have hfl : fs.length ≤ B := by
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
          AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size] at hs
        have := hlen_le_sz fs; omega
      refine ⟨discrepancyFormula_depth_le (by simp [hTd]) (hmap_d fs), ?_⟩
      have h1 := discrepancyFormula_size_le (M := M) (Γ := [T (.bigOr fs)]) (Δ := fs.map T)
        (by simp [hTs]) (hmap_s fs)
      simp only [List.length_map, List.length_singleton] at h1
      exact Nat.le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1)
  | modPEmptyTrue | modPEmptyFalse _ | modPStepTrueIn _ _ _ | modPStepTrueOut _ _ _
  | modPStepFalseIn _ _ _ | modPStepFalseOut _ _ _ | modPUnique _ _ _ | modPExhaust _ =>
      exact hmod _ hs (Option.some.inj hb).symm

/-- Helper: every valid step `s` with all relevant formulas matching `T` at `x` has its
`stepDiscrepancy` evaluate to `false` at `x`. -/
private theorem stepDiscrepancy_eval_false_of_agree {p n : Nat} (hp : 0 < p) (cnf : CNF n)
    (T : AC0ModPFormula p n → AC0ModPFormula p n) (x : Fin n → Bool)
    (prev : List (AC0ModPSequent p n)) (s : AC0ModPFregeStep p n)
    (hval : s.isValid hp cnf prev = true)
    (hagree : ∀ S ∈ prev ++ [s.sequent hp], ∀ φ ∈ S.lhs ++ S.rhs, (T φ).eval x = φ.eval x)
    {b : AC0ModPFormula p n} (hb : stepDiscrepancy hp T s = some b) :
    b.eval x = false := by
  have hcur : ∀ φ ∈ (s.sequent hp).lhs ++ (s.sequent hp).rhs, (T φ).eval x = φ.eval x :=
    fun φ hφ => hagree (s.sequent hp) (List.mem_append_right _ List.mem_cons_self) φ hφ
  have hprev : ∀ S ∈ prev, ∀ φ ∈ S.lhs ++ S.rhs, (T φ).eval x = φ.eval x :=
    fun S hS φ hφ => hagree S (List.mem_append_left _ hS) φ hφ
  have hmod : ∀ (s0 : AC0ModPFregeStep p n), s0.isValid hp ([] : CNF n) [] = true →
      (∀ φ ∈ (s0.sequent hp).lhs ++ (s0.sequent hp).rhs, (T φ).eval x = φ.eval x) →
      (discrepancyFormula ((s0.sequent hp).lhs.map T) ((s0.sequent hp).rhs.map T)).eval x = false := by
    intro s0 hv0 hc0
    rw [discrepancyFormula_eval_eq_false_iff]
    have hder := AC0ModPFregeDerivation.ofStep hp ([] : CNF n) s0 hv0
    have hsound := ac0ModPFrege_sound hder x (by simp [CNF.eval])
    have hl_eq : ((s0.sequent hp).lhs.map T).all (fun φ => φ.eval x) =
        (s0.sequent hp).lhs.all (fun φ => φ.eval x) := by
      rw [List.all_map]; apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, Function.comp_def]
      exact ⟨fun h f hf => (hc0 f (List.mem_append_left _ hf)) ▸ h f hf,
             fun h f hf => (hc0 f (List.mem_append_left _ hf)).symm ▸ h f hf⟩
    have hr_eq : ((s0.sequent hp).rhs.map T).any (fun φ => φ.eval x) =
        (s0.sequent hp).rhs.any (fun φ => φ.eval x) := by
      rw [List.any_map]; apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Function.comp_def]
      exact ⟨fun ⟨f, hf, ht⟩ => ⟨f, hf, (hc0 f (List.mem_append_right _ hf)) ▸ ht⟩,
             fun ⟨f, hf, ht⟩ => ⟨f, hf, (hc0 f (List.mem_append_right _ hf)).symm ▸ ht⟩⟩
    dsimp only [AC0ModPSequent.eval] at hsound ⊢
    rw [hl_eq, hr_eq]; exact hsound
  cases s with
  | ax _ | constFalseL | constTrueR | struct _ _ _ | cut _ _ _ _ _ => cases hb
  | hyp c =>
      cases hb
      rw [discrepancyFormula_eval_eq_false_iff]
      have h1 : (T (clauseToAC0ModP c)).eval x = (clauseToAC0ModP (p := p) c).eval x :=
        hcur _ (List.mem_append_right _ List.mem_cons_self)
      dsimp only [AC0ModPSequent.eval]; simp [h1]
  | negL i φ l r =>
      cases hb
      rw [discrepancyFormula_eval_eq_false_iff]
      have hi : ac0ModPGet prev i = some ⟨l, φ :: r⟩ := of_decide_eq_true hval
      have h1 : (T (.neg φ)).eval x = (AC0ModPCircuit.neg φ).eval x :=
        hcur _ (List.mem_append_left _ List.mem_cons_self)
      have h2 : (T φ).eval x = φ.eval x :=
        hprev _ (List.mem_of_getElem? hi) φ (List.mem_append_right _ List.mem_cons_self)
      dsimp only [AC0ModPSequent.eval, AC0ModPCircuit.eval] at *
      simp only [List.all_cons, List.all_nil, Bool.and_true, List.any_nil, Bool.or_false, h1, h2]
      cases φ.eval x <;> rfl
  | negR i φ l r =>
      cases hb
      rw [discrepancyFormula_eval_eq_false_iff]
      have hi : ac0ModPGet prev i = some ⟨φ :: l, r⟩ := of_decide_eq_true hval
      have h1 : (T (.neg φ)).eval x = (AC0ModPCircuit.neg φ).eval x :=
        hcur _ (List.mem_append_right _ List.mem_cons_self)
      have h2 : (T φ).eval x = φ.eval x :=
        hprev _ (List.mem_of_getElem? hi) φ (List.mem_append_left _ List.mem_cons_self)
      dsimp only [AC0ModPSequent.eval, AC0ModPCircuit.eval] at *
      simp only [List.all_nil, Bool.not_true, Bool.false_or, List.any_cons, List.any_nil,
        Bool.or_false, h1, h2]
      cases φ.eval x <;> rfl
  | andL i k fs l r =>
      cases hb
      rw [discrepancyFormula_eval_eq_false_iff]
      dsimp only [AC0ModPFregeStep.isValid] at hval
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
      have h1 : (T (.bigAnd fs)).eval x = (AC0ModPCircuit.bigAnd fs).eval x :=
        hcur _ (List.mem_append_left _ List.mem_cons_self)
      have h2 : (T (fs.getD k (.const true))).eval x = (fs.getD k (.const true)).eval x :=
        hprev _ (List.mem_of_getElem? hval.2) _ (List.mem_append_left _ List.mem_cons_self)
      dsimp only [AC0ModPSequent.eval]
      simp only [List.all_cons, List.all_nil, Bool.and_true, List.any_cons, List.any_nil,
        Bool.or_false, h1, h2]
      cases hand : (AC0ModPCircuit.bigAnd fs).eval x with
      | false => rfl
      | true =>
          dsimp only [AC0ModPCircuit.eval] at hand
          rw [AC0ModPCircuit.evalListAll_eq, List.all_eq_true] at hand
          have hmem : fs.getD k (.const true) ∈ fs := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hval.1, Option.getD_some]
            exact List.getElem_mem hval.1
          rw [hand _ hmem]; rfl
  | orR i k fs l r =>
      cases hb
      rw [discrepancyFormula_eval_eq_false_iff]
      dsimp only [AC0ModPFregeStep.isValid] at hval
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
      have h1 : (T (.bigOr fs)).eval x = (AC0ModPCircuit.bigOr fs).eval x :=
        hcur _ (List.mem_append_right _ List.mem_cons_self)
      have h2 : (T (fs.getD k (.const false))).eval x = (fs.getD k (.const false)).eval x :=
        hprev _ (List.mem_of_getElem? hval.2) _ (List.mem_append_right _ List.mem_cons_self)
      dsimp only [AC0ModPSequent.eval]
      simp only [List.all_cons, List.all_nil, Bool.and_true, List.any_cons, List.any_nil,
        Bool.or_false, h1, h2]
      cases hf : (fs.getD k (.const false)).eval x with
      | false => rfl
      | true =>
          have hmem : fs.getD k (.const false) ∈ fs := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hval.1, Option.getD_some]
            exact List.getElem_mem hval.1
          have hor : (AC0ModPCircuit.bigOr fs).eval x = true := by
            dsimp only [AC0ModPCircuit.eval]
            rw [AC0ModPCircuit.evalListAny_eq, List.any_eq_true]
            exact ⟨_, hmem, hf⟩
          rw [hor]; rfl
  | andR ks fs l r =>
      cases hb
      rw [discrepancyFormula_eval_eq_false_iff]
      dsimp only [AC0ModPFregeStep.isValid] at hval
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hval
      have h1 : (T (.bigAnd fs)).eval x = (AC0ModPCircuit.bigAnd fs).eval x :=
        hcur _ (List.mem_append_right _ List.mem_cons_self)
      have hfs : ∀ f ∈ fs, (T f).eval x = f.eval x := by
        intro f hf
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hf
        have hlt : idx < (ks.zip fs).length := by rw [List.length_zip, hval.1, Nat.min_self]; exact hidx
        have hmem_z : (ks[idx]'(hval.1.symm ▸ hidx), fs[idx]) ∈ ks.zip fs := by
          have := List.getElem_mem hlt; rwa [List.getElem_zip] at this
        have hget := hval.2 _ hmem_z
        exact hprev _ (List.mem_of_getElem? hget) _ (List.mem_append_right _ List.mem_cons_self)
      have hall_eq : (fs.map T).all (fun φ => φ.eval x) = fs.all (fun φ => φ.eval x) := by
        rw [List.all_map]
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true, Function.comp_def]
        exact ⟨fun h f hf => (hfs f hf) ▸ h f hf, fun h f hf => (hfs f hf).symm ▸ h f hf⟩
      dsimp only [AC0ModPSequent.eval]
      simp only [hall_eq, List.any_cons, List.any_nil, Bool.or_false, h1]
      dsimp only [AC0ModPCircuit.eval]; rw [AC0ModPCircuit.evalListAll_eq]
      cases fs.all (fun φ => φ.eval x) <;> rfl
  | orL ks fs l r =>
      cases hb
      rw [discrepancyFormula_eval_eq_false_iff]
      dsimp only [AC0ModPFregeStep.isValid] at hval
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hval
      have h1 : (T (.bigOr fs)).eval x = (AC0ModPCircuit.bigOr fs).eval x :=
        hcur _ (List.mem_append_left _ List.mem_cons_self)
      have hfs : ∀ f ∈ fs, (T f).eval x = f.eval x := by
        intro f hf
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hf
        have hlt : idx < (ks.zip fs).length := by rw [List.length_zip, hval.1, Nat.min_self]; exact hidx
        have hmem_z : (ks[idx]'(hval.1.symm ▸ hidx), fs[idx]) ∈ ks.zip fs := by
          have := List.getElem_mem hlt; rwa [List.getElem_zip] at this
        have hget := hval.2 _ hmem_z
        exact hprev _ (List.mem_of_getElem? hget) _ (List.mem_append_left _ List.mem_cons_self)
      have hany_eq : (fs.map T).any (fun φ => φ.eval x) = fs.any (fun φ => φ.eval x) := by
        rw [List.any_map]
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, Function.comp_def]
        exact ⟨fun ⟨f, hf, ht⟩ => ⟨f, hf, (hfs f hf) ▸ ht⟩, fun ⟨f, hf, ht⟩ => ⟨f, hf, (hfs f hf).symm ▸ ht⟩⟩
      dsimp only [AC0ModPSequent.eval]
      simp only [List.all_cons, List.all_nil, Bool.and_true, h1, hany_eq]
      dsimp only [AC0ModPCircuit.eval]; rw [AC0ModPCircuit.evalListAny_eq]
      cases fs.any (fun φ => φ.eval x) <;> rfl
  | modPEmptyTrue | modPEmptyFalse _ | modPStepTrueIn _ _ _ | modPStepTrueOut _ _ _
  | modPStepFalseIn _ _ _ | modPStepFalseOut _ _ _ | modPUnique _ _ _ | modPExhaust _ =>
      cases hb; exact hmod _ hval hcur

/-- Helper: recursive cut fold for `andR` in `DepthDerives`, eliminating `fs` from the LHS of
`⟨fs ++ l, target :: r⟩`. -/
private theorem dd_cutFold_andR {p n W : Nat} {hp : 0 < p} {cnf : CNF n}
    (l r : List (AC0ModPFormula p n)) (target : AC0ModPFormula p n)
    (hl : ∀ φ ∈ l, φ.depth ≤ 3) (hr : ∀ ψ ∈ r, ψ.depth ≤ 3) (ht : target.depth ≤ 3)
    (hW_sz : ∀ xs : List (AC0ModPFormula p n),
      (∀ φ ∈ xs, φ.size ≤ W) → xs.length ≤ W → True) :
    ∀ (fs : List (AC0ModPFormula p n)) (avail : List (AC0ModPSequent p n)),
      (∀ f ∈ fs, f.depth ≤ 3) →
      (∀ f ∈ fs, ⟨l, f :: r⟩ ∈ avail) →
      ⟨fs ++ l, target :: r⟩ ∈ avail →
      (∀ (xs : List (AC0ModPFormula p n)), (∀ g ∈ xs, g ∈ fs) → xs.length ≤ fs.length →
        (AC0ModPSequent.mk (xs ++ l) (target :: r)).size ≤ W ∧
        ∀ f ∈ fs, (AC0ModPSequent.mk (xs ++ l) (f :: target :: r)).size ≤ W) →
      DepthDerives hp cnf avail 3 W ⟨l, target :: r⟩ (fs.length * 3)
  | [], avail, _, _, hacc, _ => by simpa using dd_of_avail hacc
  | f :: fs, avail, hfd, hprem, hacc, hsz => by
      have hf_d : f.depth ≤ 3 := hfd f List.mem_cons_self
      have hfs_d : ∀ g ∈ fs, g.depth ≤ 3 := fun g hg => hfd g (List.mem_cons_of_mem _ hg)
      have hsz_cur := hsz fs (fun g hg => List.mem_cons_of_mem _ hg) (by simp)
      have h1 : DepthDerives hp cnf avail 3 W ⟨fs ++ l, f :: target :: r⟩ 1 :=
        dd_struct (dd_of_avail (hprem f List.mem_cons_self))
          (fun φ hφ => List.mem_append_right _ hφ)
          (fun ψ hψ => by
            rcases List.mem_cons.mp hψ with rfl | hψ'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hψ'))
          (dd_seq_depth_le _ _
            (fun φ hφ => by rcases List.mem_append.mp hφ with h1 | h2; exact hfs_d φ h1; exact hl φ h2)
            (fun ψ hψ => by
              rcases List.mem_cons.mp hψ with rfl | h1
              · exact hf_d
              · rcases List.mem_cons.mp h1 with rfl | h2; exact ht; exact hr ψ h2))
          (hsz_cur.2 f List.mem_cons_self)
      have hcut : DepthDerives hp cnf avail 3 W ⟨fs ++ l, target :: r⟩ 2 :=
        dd_cut h1 (dd_of_avail hacc)
          (dd_seq_depth_le _ _
            (fun φ hφ => by rcases List.mem_append.mp hφ with h1 | h2; exact hfs_d φ h1; exact hl φ h2)
            (fun ψ hψ => by rcases List.mem_cons.mp hψ with rfl | h1; exact ht; exact hr ψ h1))
          hsz_cur.1
      have hrec := dd_cutFold_andR (hp := hp) (cnf := cnf) (W := W) l r target hl hr ht hW_sz fs
        (avail ++ [⟨fs ++ l, target :: r⟩])
        hfs_d (fun g hg => List.mem_append_left _ (hprem g (List.mem_cons_of_mem _ hg)))
        (List.mem_append_right _ List.mem_cons_self)
        (fun xs hxs hlen =>
          let h := hsz xs (fun g hg => List.mem_cons_of_mem _ (hxs g hg)) (by rw [List.length_cons]; omega)
          ⟨h.1, fun g hg => h.2 g (List.mem_cons_of_mem _ hg)⟩)
      exact dd_mono_k (dd_bind hcut hrec) (by rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega)

/-- Helper: recursive cut fold for `orL` in `DepthDerives`, eliminating `fs` from the RHS of
`⟨target :: l, fs ++ r⟩`. -/
private theorem dd_cutFold_orL {p n W : Nat} {hp : 0 < p} {cnf : CNF n}
    (l r : List (AC0ModPFormula p n)) (target : AC0ModPFormula p n)
    (hl : ∀ φ ∈ l, φ.depth ≤ 3) (hr : ∀ ψ ∈ r, ψ.depth ≤ 3) (ht : target.depth ≤ 3) :
    ∀ (fs : List (AC0ModPFormula p n)) (avail : List (AC0ModPSequent p n)),
      (∀ f ∈ fs, f.depth ≤ 3) →
      (∀ f ∈ fs, ⟨f :: l, r⟩ ∈ avail) →
      ⟨target :: l, fs ++ r⟩ ∈ avail →
      (∀ (xs : List (AC0ModPFormula p n)), (∀ g ∈ xs, g ∈ fs) → xs.length ≤ fs.length →
        (AC0ModPSequent.mk (target :: l) (xs ++ r)).size ≤ W ∧
        ∀ f ∈ fs, (AC0ModPSequent.mk (f :: target :: l) (xs ++ r)).size ≤ W) →
      DepthDerives hp cnf avail 3 W ⟨target :: l, r⟩ (fs.length * 3)
  | [], avail, _, _, hacc, _ => by simpa using dd_of_avail hacc
  | f :: fs, avail, hfd, hprem, hacc, hsz => by
      have hf_d : f.depth ≤ 3 := hfd f List.mem_cons_self
      have hfs_d : ∀ g ∈ fs, g.depth ≤ 3 := fun g hg => hfd g (List.mem_cons_of_mem _ hg)
      have hsz_cur := hsz fs (fun g hg => List.mem_cons_of_mem _ hg) (by simp)
      have h2 : DepthDerives hp cnf avail 3 W ⟨f :: target :: l, fs ++ r⟩ 1 :=
        dd_struct (dd_of_avail (hprem f List.mem_cons_self))
          (fun φ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hφ'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ'))
          (fun ψ hψ => List.mem_append_right _ hψ)
          (dd_seq_depth_le _ _
            (fun φ hφ => by
              rcases List.mem_cons.mp hφ with rfl | h1
              · exact hf_d
              · rcases List.mem_cons.mp h1 with rfl | h2; exact ht; exact hl φ h2)
            (fun ψ hψ => by rcases List.mem_append.mp hψ with h1 | h2; exact hfs_d ψ h1; exact hr ψ h2))
          (hsz_cur.2 f List.mem_cons_self)
      have hcut : DepthDerives hp cnf avail 3 W ⟨target :: l, fs ++ r⟩ 2 :=
        dd_cut (dd_of_avail hacc) h2
          (dd_seq_depth_le _ _
            (fun φ hφ => by rcases List.mem_cons.mp hφ with rfl | h1; exact ht; exact hl φ h1)
            (fun ψ hψ => by rcases List.mem_append.mp hψ with h1 | h2; exact hfs_d ψ h1; exact hr ψ h2))
          hsz_cur.1
      have hrec := dd_cutFold_orL (hp := hp) (cnf := cnf) (W := W) l r target hl hr ht fs
        (avail ++ [⟨target :: l, fs ++ r⟩])
        hfs_d (fun g hg => List.mem_append_left _ (hprem g (List.mem_cons_of_mem _ hg)))
        (List.mem_append_right _ List.mem_cons_self)
        (fun xs hxs hlen =>
          let h := hsz xs (fun g hg => List.mem_cons_of_mem _ (hxs g hg)) (by rw [List.length_cons]; omega)
          ⟨h.1, fun g hg => h.2 g (List.mem_cons_of_mem _ hg)⟩)
      exact dd_mono_k (dd_bind hcut hrec) (by rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega)

/-- Compile a single valid `AC0ModPFregeStep` into `DepthDerives` at depth `≤ 3`, carrying `Bad` on
the RHS. -/
private theorem compile_step_seeded {p n B M : Nat} (hp : 0 < p) (cnf : CNF n)
    (T : AC0ModPFormula p n → AC0ModPFormula p n)
    (hTd : ∀ φ, (T φ).depth ≤ 2) (hTs : ∀ φ, (T φ).size ≤ M)
    (hTfalse : T (.const false) = .const false) (hTtrue : T (.const true) = .const true)
    (hBM : B ≤ M)
    (Bad : List (AC0ModPFormula p n))
    (hBad_d : ∀ b ∈ Bad, b.depth ≤ 3)
    (hBad_sz : AC0ModPCircuit.size.listSumSize Bad ≤ B * ((B + 2) * (M + 1) + 1))
    (prev : List (AC0ModPSequent p n)) (s : AC0ModPFregeStep p n)
    (hval : s.isValid hp cnf prev = true)
    (hsB : (s.sequent hp).size ≤ B)
    (hb_in : ∀ b, stepDiscrepancy hp T s = some b → b ∈ Bad) :
    let W := (B + 4) * ((B + 2) * (M + 1) + 1) + 2 * (B + 4) * (M + 1) + 16
    let avail := prev.map (fun S => AC0ModPSequent.mk (S.lhs.map T) (S.rhs.map T ++ Bad))
    DepthDerives hp cnf avail 3 W
      ⟨(s.sequent hp).lhs.map T, (s.sequent hp).rhs.map T ++ Bad⟩ (6 * B + 16) := by
  set W := (B + 4) * ((B + 2) * (M + 1) + 1) + 2 * (B + 4) * (M + 1) + 16
  set avail := prev.map (fun S => AC0ModPSequent.mk (S.lhs.map T) (S.rhs.map T ++ Bad))
  have hlen_le_sz : ∀ xs : List (AC0ModPFormula p n),
      xs.length ≤ AC0ModPCircuit.size.listSumSize xs := by
    intro xs; induction xs with
    | nil => exact Nat.le_refl 0
    | cons a as ih =>
        dsimp only [List.length_cons, AC0ModPCircuit.size.listSumSize]
        have := a.size_pos; omega
  have hmap_d : ∀ xs : List (AC0ModPFormula p n), ∀ φ ∈ xs.map T, φ.depth ≤ 3 := fun xs φ hφ => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hφ; have := hTd a; omega
  have hmap_d2 : ∀ xs : List (AC0ModPFormula p n), ∀ φ ∈ xs.map T, φ.depth ≤ 2 := fun xs φ hφ => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hφ; exact hTd a
  have hmap_s : ∀ xs : List (AC0ModPFormula p n), ∀ φ ∈ xs.map T, φ.size ≤ M := fun xs φ hφ => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hφ; exact hTs a
  have hseq_W : ∀ (l r : List (AC0ModPFormula p n)),
      l.length + r.length ≤ 2 * B + 4 →
      (∀ φ ∈ l, φ.size ≤ M) → (∀ ψ ∈ r, ψ.size ≤ M) →
      (AC0ModPSequent.mk l (r ++ Bad)).size ≤ W := by
    intro l r hlr hl hr
    dsimp only [AC0ModPSequent.size]
    rw [dd_listSumSize_append]
    have h1 := AC0ModPCircuit.listSumSize_le M l hl
    have h2 := AC0ModPCircuit.listSumSize_le M r hr
    have h3 : (l.length + r.length) * M ≤ 2 * (B + 4) * (M + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.add_mul] at h3
    have h4 : B * ((B + 2) * (M + 1) + 1) ≤ (B + 4) * ((B + 2) * (M + 1) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    dsimp only [W]; omega
  have hseq_d : ∀ (l r : List (AC0ModPFormula p n)),
      (∀ φ ∈ l, φ.depth ≤ 3) → (∀ ψ ∈ r, ψ.depth ≤ 3) →
      (AC0ModPSequent.mk l (r ++ Bad)).depth ≤ 3 := fun l r hl hr =>
    dd_seq_depth_le l (r ++ Bad) hl (fun ψ hψ => by
      rcases List.mem_append.mp hψ with h1 | h2; exact hr ψ h1; exact hBad_d ψ h2)
  have hdisc_W : ∀ (k : Nat), k ≤ B + 2 → 2 * (k + 2) * (M + 1) + 4 ≤ W := fun k hk => by
    have h1 : 2 * (k + 2) * (M + 1) ≤ 2 * (B + 4) * (M + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    dsimp only [W]; omega
  have hTd3 : ∀ φ, (T φ).depth ≤ 3 := fun φ => Nat.le_trans (hTd φ) (by decide)
  have hprev_in : ∀ {i : Nat} {S : AC0ModPSequent p n},
      ac0ModPGet prev i = some S →
      AC0ModPSequent.mk (S.lhs.map T) (S.rhs.map T ++ Bad) ∈ avail := fun {_ S} h =>
    List.mem_map.mpr ⟨S, List.mem_of_getElem? h, rfl⟩
  have hmod_step : ∀ (s0 : AC0ModPFregeStep p n),
      (s0.sequent hp).size ≤ B →
      discrepancyFormula ((s0.sequent hp).lhs.map T) ((s0.sequent hp).rhs.map T) ∈ Bad →
      DepthDerives hp cnf avail 3 W
        ⟨(s0.sequent hp).lhs.map T, (s0.sequent hp).rhs.map T ++ Bad⟩ (6 * B + 16) := by
    intro s0 hs0 hb_mem
    have hlr : ((s0.sequent hp).lhs.map T).length + ((s0.sequent hp).rhs.map T).length ≤ B := by
      rw [List.length_map, List.length_map]
      have h1 := hlen_le_sz (s0.sequent hp).lhs
      have h2 := hlen_le_sz (s0.sequent hp).rhs
      dsimp only [AC0ModPSequent.size] at hs0; omega
    have hdisc := dd_discrepancy_sequent (hp := hp) (cnf := cnf) (M := M) (W := W) avail
      ((s0.sequent hp).lhs.map T) ((s0.sequent hp).rhs.map T)
      (hmap_d2 _) (hmap_d2 _) (hmap_s _) (hmap_s _) (hdisc_W _ (by omega))
    have h1 := dd_struct hdisc (fun x hx => hx)
      (fun y hy => by
        rcases List.mem_cons.mp hy with rfl | h'
        · exact List.mem_append_right _ hb_mem
        · exact List.mem_append_left _ h')
      (hseq_d _ _ (hmap_d _) (hmap_d _))
      (hseq_W _ _ (by dsimp only; omega) (hmap_s _) (hmap_s _))
    exact dd_mono_k h1 (by omega)
  cases s with
  | ax φ =>
      have h1 : DepthDerives hp cnf avail 3 W ⟨[T φ], [T φ]⟩ 1 :=
        dd_step (.ax (T φ)) rfl
          (dd_seq_depth_le [T φ] [T φ] (by simp [hTd3]) (by simp [hTd3]))
          (dd_seq_size_le (M := M) [T φ] [T φ] (by simp [hTs]) (by simp [hTs]) (by
            have : 2 * M ≤ 2 * (B + 4) * (M + 1) := Nat.mul_le_mul (by omega) (by omega)
            simp only [List.length_singleton]; dsimp only [W]; omega))
      exact dd_mono_k (dd_struct h1 (fun x hx => hx) (fun y hy => List.mem_append_left _ hy)
        (hseq_d [T φ] [T φ] (by simp [hTd3]) (by simp [hTd3]))
        (hseq_W [T φ] [T φ] (by simp) (by simp [hTs]) (by simp [hTs]))) (by omega)
  | constFalseL =>
      have hB2 : 2 ≤ B := by
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size, AC0ModPCircuit.size,
          AC0ModPCircuit.size.listSumSize] at hsB; omega
      have h1 : DepthDerives hp cnf avail 3 W ⟨[.const false], []⟩ 1 :=
        dd_step .constFalseL rfl (by simp [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
          AC0ModPCircuit.depth, AC0ModPCircuit.depth.listMaxDepth])
          (by simp [AC0ModPFregeStep.sequent, AC0ModPSequent.size, AC0ModPCircuit.size,
            AC0ModPCircuit.size.listSumSize, W])
      have h2 := dd_struct h1 (fun x hx => hx) (fun _ h => by cases h)
        (hseq_d [.const false] [] (by simp [AC0ModPCircuit.depth]) (by simp))
        (hseq_W [.const false] [] (by simp) (by simp [AC0ModPCircuit.size]; omega) (by simp))
      simpa [AC0ModPFregeStep.sequent, hTfalse] using dd_mono_k h2 (by omega)
  | constTrueR =>
      have hB2 : 2 ≤ B := by
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size, AC0ModPCircuit.size,
          AC0ModPCircuit.size.listSumSize] at hsB; omega
      have h1 : DepthDerives hp cnf avail 3 W ⟨[], [.const true]⟩ 1 :=
        dd_step .constTrueR rfl (by simp [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
          AC0ModPCircuit.depth, AC0ModPCircuit.depth.listMaxDepth])
          (by simp [AC0ModPFregeStep.sequent, AC0ModPSequent.size, AC0ModPCircuit.size,
            AC0ModPCircuit.size.listSumSize, W])
      have h2 := dd_struct h1 (fun _ h => by cases h) (fun y hy => List.mem_append_left _ hy)
        (hseq_d [] [.const true] (by simp) (by simp [AC0ModPCircuit.depth]))
        (hseq_W [] [.const true] (by simp) (by simp) (by simp [AC0ModPCircuit.size]; omega))
      simpa [AC0ModPFregeStep.sequent, hTtrue] using dd_mono_k h2 (by omega)
  | struct idx l r =>
      dsimp only [AC0ModPFregeStep.isValid] at hval
      cases hget : ac0ModPGet prev idx with
      | none => rw [hget] at hval; cases hval
      | some S =>
          rw [hget] at hval
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
          have hlr : (l.map T).length + (r.map T).length ≤ 2 * B + 4 := by
            rw [List.length_map, List.length_map]
            have h1 := hlen_le_sz l; have h2 := hlen_le_sz r
            dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size] at hsB; omega
          exact dd_mono_k (dd_struct (dd_of_avail (hprev_in hget))
            (fun φ hφ => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hφ; exact List.mem_map_of_mem (hval.1 a ha))
            (fun ψ hψ => by
              rcases List.mem_append.mp hψ with h1 | h2
              · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h1
                exact List.mem_append_left _ (List.mem_map_of_mem (hval.2 b hb))
              · exact List.mem_append_right _ h2)
            (hseq_d (l.map T) (r.map T) (hmap_d l) (hmap_d r))
            (hseq_W (l.map T) (r.map T) hlr (hmap_s l) (hmap_s r))) (by omega)
  | cut i j φ l r =>
      dsimp only [AC0ModPFregeStep.isValid] at hval
      cases h1g : ac0ModPGet prev i with
      | none => rw [h1g] at hval; cases hval
      | some S1 =>
          cases h2g : ac0ModPGet prev j with
          | none => rw [h1g, h2g] at hval; cases hval
          | some S2 =>
              rw [h1g, h2g] at hval
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
              have hS1 : S1 = ⟨l, φ :: r⟩ := by cases S1; simp_all
              have hS2 : S2 = ⟨φ :: l, r⟩ := by cases S2; simp_all
              subst hS1; subst hS2
              have hlr : (l.map T).length + (r.map T).length ≤ 2 * B + 4 := by
                rw [List.length_map, List.length_map]
                have h1 := hlen_le_sz l; have h2 := hlen_le_sz r
                dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size] at hsB; omega
              exact dd_mono_k (dd_cut (dd_of_avail (hprev_in h1g)) (dd_of_avail (hprev_in h2g))
                (hseq_d (l.map T) (r.map T) (hmap_d l) (hmap_d r))
                (hseq_W (l.map T) (r.map T) hlr (hmap_s l) (hmap_s r))) (by omega)
  | hyp c =>
      have hc : c ∈ cnf := of_decide_eq_true hval
      let C := clauseToAC0ModP (p := p) c
      have hCd : C.depth ≤ 2 := Nat.le_trans (clauseToAC0ModP_depth_le c) (by decide)
      have hCs : C.size ≤ M := by
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize] at hsB
        dsimp only [C]; omega
      have hhyp : DepthDerives hp cnf avail 3 W ⟨[], [C]⟩ 1 :=
        dd_step (.hyp c) (by simp [AC0ModPFregeStep.isValid, hc])
          (dd_seq_depth_le [] [C] (by simp) (by simp; omega))
          (dd_seq_size_le (M := M) [] [C] (by simp) (by simp [hCs]) (by
            have : M ≤ 2 * (B + 4) * (M + 1) := by
              have : 1 * M ≤ 2 * (B + 4) * (M + 1) := Nat.mul_le_mul (by omega) (by omega)
              simpa using this
            simp only [List.length_nil, List.length_singleton, Nat.zero_add, Nat.one_mul]
            dsimp only [W]; omega))
      have hdisc := dd_discrepancy_sequent (hp := hp) (cnf := cnf) (M := M) (W := W) avail
        [C] [T C] (by simp [hCd]) (by simp [hTd]) (by simp [hCs]) (by simp [hTs]) (hdisc_W 2 (by omega))
      have hb_mem : discrepancyFormula [C] [T C] ∈ Bad := hb_in _ rfl
      have h1 : DepthDerives hp cnf avail 3 W ⟨[], C :: (T C :: Bad)⟩ 2 :=
        dd_struct hhyp (fun _ h => by cases h)
          (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact List.mem_cons_self)
          (hseq_d [] [C, T C] (by simp) (by simp; exact ⟨by omega, by have := hTd C; omega⟩))
          (hseq_W [] [C, T C] (by simp) (by simp) (by simp [hCs, hTs]))
      have h2 : DepthDerives hp cnf avail 3 W ⟨[C], T C :: Bad⟩ 8 :=
        dd_struct hdisc (fun φ hφ => hφ)
          (fun ψ hψ => by
            rcases List.mem_cons.mp hψ with rfl | h'
            · exact List.mem_cons_of_mem _ hb_mem
            · rw [List.mem_singleton.mp h']; exact List.mem_cons_self)
          (hseq_d [C] [T C] (by simp; omega) (by simp; have := hTd C; omega))
          (hseq_W [C] [T C] (by simp) (by simp [hCs]) (by simp [hTs]))
      have hcut := dd_cut h1 h2
        (hseq_d [] [T C] (by simp) (by simp; have := hTd C; omega))
        (hseq_W [] [T C] (by simp) (by simp) (by simp [hTs]))
      simpa [AC0ModPFregeStep.sequent, C] using dd_mono_k hcut (by omega)
  | negL i φ l r =>
      have hi : ac0ModPGet prev i = some ⟨l, φ :: r⟩ := of_decide_eq_true hval
      have hlr : l.length + r.length ≤ B := by
        have h1 := hlen_le_sz l; have h2 := hlen_le_sz r
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize] at hsB
        omega
      have hdisc := dd_discrepancy_sequent (hp := hp) (cnf := cnf) (M := M) (W := W) avail
        [T (.neg φ), T φ] [] (by simp [hTd]) (by simp) (by simp [hTs]) (by simp) (hdisc_W 2 (by omega))
      have hb_mem : discrepancyFormula [T (.neg φ), T φ] [] ∈ Bad := hb_in _ rfl
      have h1 : DepthDerives hp cnf avail 3 W ⟨T (.neg φ) :: l.map T, T φ :: (r.map T ++ Bad)⟩ 1 :=
        dd_struct (dd_of_avail (hprev_in hi))
          (fun x hx => List.mem_cons_of_mem _ hx) (fun y hy => hy)
          (hseq_d (T (.neg φ) :: l.map T) (T φ :: r.map T)
            (fun x hx => by rcases List.mem_cons.mp hx with rfl | h'; exact hTd3 _; exact hmap_d l x h')
            (fun y hy => by rcases List.mem_cons.mp hy with rfl | h'; exact hTd3 _; exact hmap_d r y h'))
          (hseq_W (T (.neg φ) :: l.map T) (T φ :: r.map T) (by simp; omega)
            (fun x hx => by rcases List.mem_cons.mp hx with rfl | h'; exact hTs _; exact hmap_s l x h')
            (fun y hy => by rcases List.mem_cons.mp hy with rfl | h'; exact hTs _; exact hmap_s r y h'))
      have h2 : DepthDerives hp cnf avail 3 W ⟨T φ :: T (.neg φ) :: l.map T, r.map T ++ Bad⟩ 8 :=
        dd_struct hdisc
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
          (fun y hy => by rw [List.mem_singleton.mp hy]; exact List.mem_append_right _ hb_mem)
          (hseq_d (T φ :: T (.neg φ) :: l.map T) (r.map T)
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | h1
              · exact hTd3 _
              · rcases List.mem_cons.mp h1 with rfl | h2; exact hTd3 _; exact hmap_d l x h2)
            (hmap_d r))
          (hseq_W (T φ :: T (.neg φ) :: l.map T) (r.map T) (by simp; omega)
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | h1
              · exact hTs _
              · rcases List.mem_cons.mp h1 with rfl | h2; exact hTs _; exact hmap_s l x h2)
            (hmap_s r))
      have hcut := dd_cut h1 h2
        (hseq_d (T (.neg φ) :: l.map T) (r.map T)
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | h'; exact hTd3 _; exact hmap_d l x h')
          (hmap_d r))
        (hseq_W (T (.neg φ) :: l.map T) (r.map T) (by simp; omega)
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | h'; exact hTs _; exact hmap_s l x h')
          (hmap_s r))
      simpa [AC0ModPFregeStep.sequent] using dd_mono_k hcut (by omega)
  | negR i φ l r =>
      have hi : ac0ModPGet prev i = some ⟨φ :: l, r⟩ := of_decide_eq_true hval
      have hlr : l.length + r.length ≤ B := by
        have h1 := hlen_le_sz l; have h2 := hlen_le_sz r
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize] at hsB
        omega
      have hdisc := dd_discrepancy_sequent (hp := hp) (cnf := cnf) (M := M) (W := W) avail
        [] [T (.neg φ), T φ] (by simp) (by simp [hTd]) (by simp) (by simp [hTs]) (hdisc_W 2 (by omega))
      have hb_mem : discrepancyFormula [] [T (.neg φ), T φ] ∈ Bad := hb_in _ rfl
      have h1 : DepthDerives hp cnf avail 3 W ⟨l.map T, T φ :: T (.neg φ) :: (r.map T ++ Bad)⟩ 8 :=
        dd_struct hdisc (fun _ h => by cases h)
          (fun y hy => by
            rcases List.mem_cons.mp hy with rfl | h1
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hb_mem))
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rw [List.mem_singleton.mp h2]; exact List.mem_cons_self)
          (hseq_d (l.map T) (T φ :: T (.neg φ) :: r.map T) (hmap_d l)
            (fun y hy => by
              rcases List.mem_cons.mp hy with rfl | h1
              · exact hTd3 _
              · rcases List.mem_cons.mp h1 with rfl | h2; exact hTd3 _; exact hmap_d r y h2))
          (hseq_W (l.map T) (T φ :: T (.neg φ) :: r.map T) (by simp; omega) (hmap_s l)
            (fun y hy => by
              rcases List.mem_cons.mp hy with rfl | h1
              · exact hTs _
              · rcases List.mem_cons.mp h1 with rfl | h2; exact hTs _; exact hmap_s r y h2))
      have h2 : DepthDerives hp cnf avail 3 W ⟨T φ :: l.map T, T (.neg φ) :: (r.map T ++ Bad)⟩ 1 :=
        dd_struct (dd_of_avail (hprev_in hi)) (fun x hx => hx) (fun y hy => List.mem_cons_of_mem _ hy)
          (hseq_d (T φ :: l.map T) (T (.neg φ) :: r.map T)
            (fun x hx => by rcases List.mem_cons.mp hx with rfl | h'; exact hTd3 _; exact hmap_d l x h')
            (fun y hy => by rcases List.mem_cons.mp hy with rfl | h'; exact hTd3 _; exact hmap_d r y h'))
          (hseq_W (T φ :: l.map T) (T (.neg φ) :: r.map T) (by simp; omega)
            (fun x hx => by rcases List.mem_cons.mp hx with rfl | h'; exact hTs _; exact hmap_s l x h')
            (fun y hy => by rcases List.mem_cons.mp hy with rfl | h'; exact hTs _; exact hmap_s r y h'))
      have hcut := dd_cut h1 h2
        (hseq_d (l.map T) (T (.neg φ) :: r.map T) (hmap_d l)
          (fun y hy => by rcases List.mem_cons.mp hy with rfl | h'; exact hTd3 _; exact hmap_d r y h'))
        (hseq_W (l.map T) (T (.neg φ) :: r.map T) (by simp; omega) (hmap_s l)
          (fun y hy => by rcases List.mem_cons.mp hy with rfl | h'; exact hTs _; exact hmap_s r y h'))
      simpa [AC0ModPFregeStep.sequent] using dd_mono_k hcut (by omega)
  | andL i k fs l r =>
      dsimp only [AC0ModPFregeStep.isValid] at hval
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
      let fk := fs.getD k (.const true)
      have hlr : l.length + r.length ≤ B := by
        have h1 := hlen_le_sz l; have h2 := hlen_le_sz r
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize] at hsB
        omega
      have hdisc := dd_discrepancy_sequent (hp := hp) (cnf := cnf) (M := M) (W := W) avail
        [T (.bigAnd fs)] [T fk] (by simp [hTd]) (by simp [hTd]) (by simp [hTs]) (by simp [hTs])
        (hdisc_W 2 (by omega))
      have hb_mem : discrepancyFormula [T (.bigAnd fs)] [T fk] ∈ Bad := hb_in _ rfl
      have h1 : DepthDerives hp cnf avail 3 W ⟨T (.bigAnd fs) :: l.map T, T fk :: (r.map T ++ Bad)⟩ 8 :=
        dd_struct hdisc
          (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
          (fun y hy => by
            rcases List.mem_cons.mp hy with rfl | h'
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ hb_mem)
            · rw [List.mem_singleton.mp h']; exact List.mem_cons_self)
          (hseq_d (T (.bigAnd fs) :: l.map T) (T fk :: r.map T)
            (fun x hx => by rcases List.mem_cons.mp hx with rfl | h'; exact hTd3 _; exact hmap_d l x h')
            (fun y hy => by rcases List.mem_cons.mp hy with rfl | h'; exact hTd3 _; exact hmap_d r y h'))
          (hseq_W (T (.bigAnd fs) :: l.map T) (T fk :: r.map T) (by simp; omega)
            (fun x hx => by rcases List.mem_cons.mp hx with rfl | h'; exact hTs _; exact hmap_s l x h')
            (fun y hy => by rcases List.mem_cons.mp hy with rfl | h'; exact hTs _; exact hmap_s r y h'))
      have h2 : DepthDerives hp cnf avail 3 W ⟨T fk :: T (.bigAnd fs) :: l.map T, r.map T ++ Bad⟩ 1 :=
        dd_struct (dd_of_avail (hprev_in hval.2))
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'))
          (fun y hy => hy)
          (hseq_d (T fk :: T (.bigAnd fs) :: l.map T) (r.map T)
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | h1
              · exact hTd3 _
              · rcases List.mem_cons.mp h1 with rfl | h2; exact hTd3 _; exact hmap_d l x h2)
            (hmap_d r))
          (hseq_W (T fk :: T (.bigAnd fs) :: l.map T) (r.map T) (by simp; omega)
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | h1
              · exact hTs _
              · rcases List.mem_cons.mp h1 with rfl | h2; exact hTs _; exact hmap_s l x h2)
            (hmap_s r))
      have hcut := dd_cut h1 h2
        (hseq_d (T (.bigAnd fs) :: l.map T) (r.map T)
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | h'; exact hTd3 _; exact hmap_d l x h')
          (hmap_d r))
        (hseq_W (T (.bigAnd fs) :: l.map T) (r.map T) (by simp; omega)
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | h'; exact hTs _; exact hmap_s l x h')
          (hmap_s r))
      simpa [AC0ModPFregeStep.sequent] using dd_mono_k hcut (by omega)
  | orR i k fs l r =>
      dsimp only [AC0ModPFregeStep.isValid] at hval
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
      let fk := fs.getD k (.const false)
      have hlr : l.length + r.length ≤ B := by
        have h1 := hlen_le_sz l; have h2 := hlen_le_sz r
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize] at hsB
        omega
      have hdisc := dd_discrepancy_sequent (hp := hp) (cnf := cnf) (M := M) (W := W) avail
        [T fk] [T (.bigOr fs)] (by simp [hTd]) (by simp [hTd]) (by simp [hTs]) (by simp [hTs])
        (hdisc_W 2 (by omega))
      have hb_mem : discrepancyFormula [T fk] [T (.bigOr fs)] ∈ Bad := hb_in _ rfl
      have h1 : DepthDerives hp cnf avail 3 W ⟨l.map T, T fk :: T (.bigOr fs) :: (r.map T ++ Bad)⟩ 1 :=
        dd_struct (dd_of_avail (hprev_in hval.2))
          (fun x hx => hx)
          (fun y hy => by
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy'))
          (hseq_d (l.map T) (T fk :: T (.bigOr fs) :: r.map T) (hmap_d l)
            (fun y hy => by
              rcases List.mem_cons.mp hy with rfl | h1
              · exact hTd3 _
              · rcases List.mem_cons.mp h1 with rfl | h2; exact hTd3 _; exact hmap_d r y h2))
          (hseq_W (l.map T) (T fk :: T (.bigOr fs) :: r.map T) (by simp; omega) (hmap_s l)
            (fun y hy => by
              rcases List.mem_cons.mp hy with rfl | h1
              · exact hTs _
              · rcases List.mem_cons.mp h1 with rfl | h2; exact hTs _; exact hmap_s r y h2))
      have h2 : DepthDerives hp cnf avail 3 W ⟨T fk :: l.map T, T (.bigOr fs) :: (r.map T ++ Bad)⟩ 8 :=
        dd_struct hdisc
          (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
          (fun y hy => by
            rcases List.mem_cons.mp hy with rfl | h'
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ hb_mem)
            · rw [List.mem_singleton.mp h']; exact List.mem_cons_self)
          (hseq_d (T fk :: l.map T) (T (.bigOr fs) :: r.map T)
            (fun x hx => by rcases List.mem_cons.mp hx with rfl | h'; exact hTd3 _; exact hmap_d l x h')
            (fun y hy => by rcases List.mem_cons.mp hy with rfl | h'; exact hTd3 _; exact hmap_d r y h'))
          (hseq_W (T fk :: l.map T) (T (.bigOr fs) :: r.map T) (by simp; omega)
            (fun x hx => by rcases List.mem_cons.mp hx with rfl | h'; exact hTs _; exact hmap_s l x h')
            (fun y hy => by rcases List.mem_cons.mp hy with rfl | h'; exact hTs _; exact hmap_s r y h'))
      have hcut := dd_cut h1 h2
        (hseq_d (l.map T) (T (.bigOr fs) :: r.map T) (hmap_d l)
          (fun y hy => by rcases List.mem_cons.mp hy with rfl | h'; exact hTd3 _; exact hmap_d r y h'))
        (hseq_W (l.map T) (T (.bigOr fs) :: r.map T) (by simp; omega) (hmap_s l)
          (fun y hy => by rcases List.mem_cons.mp hy with rfl | h'; exact hTs _; exact hmap_s r y h'))
      simpa [AC0ModPFregeStep.sequent] using dd_mono_k hcut (by omega)
  | andR ks fs l r =>
      dsimp only [AC0ModPFregeStep.isValid] at hval
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hval
      have hflr : fs.length + l.length + r.length ≤ B := by
        have h1 := hlen_le_sz fs; have h2 := hlen_le_sz l; have h3 := hlen_le_sz r
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
          AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size] at hsB; omega
      have hdisc := dd_discrepancy_sequent (hp := hp) (cnf := cnf) (M := M) (W := W) avail
        (fs.map T) [T (.bigAnd fs)] (hmap_d2 fs) (by simp [hTd]) (hmap_s fs) (by simp [hTs])
        (hdisc_W ((fs.map T).length + 1) (by rw [List.length_map]; omega))
      have hb_mem : discrepancyFormula (fs.map T) [T (.bigAnd fs)] ∈ Bad := hb_in _ rfl
      have hbase : DepthDerives hp cnf avail 3 W
          ⟨fs.map T ++ l.map T, T (.bigAnd fs) :: (r.map T ++ Bad)⟩ (3 * (fs.length + 1) + 2) := by
        have h1 := dd_struct hdisc
          (fun x hx => List.mem_append_left _ hx)
          (fun y hy => by
            rcases List.mem_cons.mp hy with rfl | h'
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ hb_mem)
            · rw [List.mem_singleton.mp h']; exact List.mem_cons_self)
          (hseq_d (fs.map T ++ l.map T) (T (.bigAnd fs) :: r.map T)
            (fun x hx => by rcases List.mem_append.mp hx with h1 | h2; exact hmap_d fs x h1; exact hmap_d l x h2)
            (fun y hy => by rcases List.mem_cons.mp hy with rfl | h'; exact hTd3 _; exact hmap_d r y h'))
          (hseq_W (fs.map T ++ l.map T) (T (.bigAnd fs) :: r.map T) (by simp; omega)
            (fun x hx => by rcases List.mem_append.mp hx with h1 | h2; exact hmap_s fs x h1; exact hmap_s l x h2)
            (fun y hy => by rcases List.mem_cons.mp hy with rfl | h'; exact hTs _; exact hmap_s r y h'))
        rw [List.length_map, List.length_singleton] at h1
        exact h1
      have hprem_in : ∀ g ∈ fs.map T, AC0ModPSequent.mk (l.map T) (g :: (r.map T ++ Bad)) ∈ avail := by
        intro g hg
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hf
        have hlt : idx < (ks.zip fs).length := by rw [List.length_zip, hval.1, Nat.min_self]; exact hidx
        have hmem_z : (ks[idx]'(hval.1.symm ▸ hidx), fs[idx]) ∈ ks.zip fs := by
          have := List.getElem_mem hlt; rwa [List.getElem_zip] at this
        simpa [List.map_cons, List.cons_append] using hprev_in (hval.2 _ hmem_z)
      have hfold := dd_cutFold_andR (hp := hp) (cnf := cnf) (W := W)
        (l.map T) (r.map T ++ Bad) (T (.bigAnd fs)) (hmap_d l)
        (fun y hy => by rcases List.mem_append.mp hy with h1 | h2; exact hmap_d r y h1; exact hBad_d y h2)
        (by exact hTd3 _) (fun _ _ _ => trivial)
        (fs.map T) (avail ++ [⟨fs.map T ++ l.map T, T (.bigAnd fs) :: (r.map T ++ Bad)⟩])
        (hmap_d fs) (fun g hg => List.mem_append_left _ (hprem_in g hg))
        (List.mem_append_right _ List.mem_cons_self)
        (fun xs hxs hlen => by
          have hxs_s : ∀ g ∈ xs, g.size ≤ M := fun g hg => hmap_s fs g (hxs g hg)
          rw [List.length_map] at hlen
          refine ⟨?_, fun g hg => ?_⟩
          · exact hseq_W (xs ++ l.map T) (T (.bigAnd fs) :: r.map T) (by simp; omega)
              (fun x hx => by rcases List.mem_append.mp hx with h1 | h2; exact hxs_s x h1; exact hmap_s l x h2)
              (fun y hy => by rcases List.mem_cons.mp hy with rfl | h'; exact hTs _; exact hmap_s r y h')
          · exact hseq_W (xs ++ l.map T) (g :: T (.bigAnd fs) :: r.map T) (by simp; omega)
              (fun x hx => by rcases List.mem_append.mp hx with h1 | h2; exact hxs_s x h1; exact hmap_s l x h2)
              (fun y hy => by
                rcases List.mem_cons.mp hy with hyg | h1
                · rw [hyg]; exact hmap_s fs g hg
                · rcases List.mem_cons.mp h1 with rfl | h2; exact hTs _; exact hmap_s r y h2))
      have hcomb := dd_bind hbase hfold
      rw [List.length_map] at hcomb
      simpa [AC0ModPFregeStep.sequent] using dd_mono_k hcomb (by omega)
  | orL ks fs l r =>
      dsimp only [AC0ModPFregeStep.isValid] at hval
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hval
      have hflr : fs.length + l.length + r.length ≤ B := by
        have h1 := hlen_le_sz fs; have h2 := hlen_le_sz l; have h3 := hlen_le_sz r
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
          AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size] at hsB; omega
      have hdisc := dd_discrepancy_sequent (hp := hp) (cnf := cnf) (M := M) (W := W) avail
        [T (.bigOr fs)] (fs.map T) (by simp [hTd]) (hmap_d2 fs) (by simp [hTs]) (hmap_s fs)
        (hdisc_W (1 + (fs.map T).length) (by rw [List.length_map]; omega))
      have hb_mem : discrepancyFormula [T (.bigOr fs)] (fs.map T) ∈ Bad := hb_in _ rfl
      have hbase : DepthDerives hp cnf avail 3 W
          ⟨T (.bigOr fs) :: l.map T, fs.map T ++ (r.map T ++ Bad)⟩ (3 * (1 + fs.length) + 2) := by
        have h1 : DepthDerives hp cnf avail 3 W
            ⟨T (.bigOr fs) :: l.map T, fs.map T ++ (r.map T ++ Bad)⟩
            (3 * ([T (.bigOr fs)].length + (fs.map T).length) + 1 + 1) :=
          dd_struct hdisc
            (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
            (fun y hy => by
              rcases List.mem_cons.mp hy with rfl | h'
              · exact List.mem_append_right _ (List.mem_append_right _ hb_mem)
              · exact List.mem_append_left _ h')
            (by rw [← List.append_assoc]
                exact hseq_d (T (.bigOr fs) :: l.map T) (fs.map T ++ r.map T)
                  (fun x hx => by rcases List.mem_cons.mp hx with rfl | h'; exact hTd3 _; exact hmap_d l x h')
                  (fun y hy => by rcases List.mem_append.mp hy with h1 | h2; exact hmap_d fs y h1; exact hmap_d r y h2))
            (by rw [← List.append_assoc]
                exact hseq_W (T (.bigOr fs) :: l.map T) (fs.map T ++ r.map T) (by simp; omega)
                  (fun x hx => by rcases List.mem_cons.mp hx with rfl | h'; exact hTs _; exact hmap_s l x h')
                  (fun y hy => by rcases List.mem_append.mp hy with h1 | h2; exact hmap_s fs y h1; exact hmap_s r y h2))
        rw [List.length_map, List.length_singleton] at h1
        exact h1
      have hprem_in : ∀ g ∈ fs.map T, AC0ModPSequent.mk (g :: l.map T) (r.map T ++ Bad) ∈ avail := by
        intro g hg
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hf
        have hlt : idx < (ks.zip fs).length := by rw [List.length_zip, hval.1, Nat.min_self]; exact hidx
        have hmem_z : (ks[idx]'(hval.1.symm ▸ hidx), fs[idx]) ∈ ks.zip fs := by
          have := List.getElem_mem hlt; rwa [List.getElem_zip] at this
        simpa [List.map_cons] using hprev_in (hval.2 _ hmem_z)
      have hfold := dd_cutFold_orL (hp := hp) (cnf := cnf) (W := W)
        (l.map T) (r.map T ++ Bad) (T (.bigOr fs)) (hmap_d l)
        (fun y hy => by rcases List.mem_append.mp hy with h1 | h2; exact hmap_d r y h1; exact hBad_d y h2)
        (by exact hTd3 _)
        (fs.map T) (avail ++ [⟨T (.bigOr fs) :: l.map T, fs.map T ++ (r.map T ++ Bad)⟩])
        (hmap_d fs) (fun g hg => List.mem_append_left _ (hprem_in g hg))
        (List.mem_append_right _ List.mem_cons_self)
        (fun xs hxs hlen => by
          have hxs_s : ∀ g ∈ xs, g.size ≤ M := fun g hg => hmap_s fs g (hxs g hg)
          rw [List.length_map] at hlen
          refine ⟨?_, fun g hg => ?_⟩
          · rw [← List.append_assoc]
            exact hseq_W (T (.bigOr fs) :: l.map T) (xs ++ r.map T) (by simp; omega)
              (fun x hx => by rcases List.mem_cons.mp hx with rfl | h'; exact hTs _; exact hmap_s l x h')
              (fun y hy => by rcases List.mem_append.mp hy with h1 | h2; exact hxs_s y h1; exact hmap_s r y h2)
          · rw [← List.append_assoc]
            exact hseq_W (g :: T (.bigOr fs) :: l.map T) (xs ++ r.map T) (by simp; omega)
              (fun x hx => by
                rcases List.mem_cons.mp hx with hxg | h1
                · rw [hxg]; exact hmap_s fs g hg
                · rcases List.mem_cons.mp h1 with rfl | h2; exact hTs _; exact hmap_s l x h2)
              (fun y hy => by rcases List.mem_append.mp hy with h1 | h2; exact hxs_s y h1; exact hmap_s r y h2))
      have hcomb := dd_bind hbase hfold
      rw [List.length_map] at hcomb
      simpa [AC0ModPFregeStep.sequent] using dd_mono_k hcomb (by omega)
  | modPEmptyTrue | modPEmptyFalse _ | modPStepTrueIn _ _ _ | modPStepTrueOut _ _ _
  | modPStepFalseIn _ _ _ | modPStepFalseOut _ _ _ | modPUnique _ _ _ | modPExhaust _ =>
      exact hmod_step _ hsB (hb_in _ rfl)

/-- Lookup the flat depth-`≤ 2` polynomial circuit associated with `φ` inside a seeded proof-formula
list `Fs`. -/
def lookupFlatCircuit {p n : Nat} [Fact p.Prime] (r D : Nat) :
    (Fs : List (AC0ModPFormula p n)) → CircuitSeedList p r Fs → AC0ModPFormula p n →
    Option (AC0ModPFormula p n)
  | [], _, _ => none
  | c :: cs, (ω, ωs), φ =>
      if φ = c then
        some (polyToFlatModPCircuit (Fact.out : p.Prime).pos ⟨1, (Fact.out : p.Prime).two_le⟩ D
          (randCircuitPoly (p := p) r c ω))
      else lookupFlatCircuit r D cs ωs φ

/-- Constant-preserving flat depth-`≤ 2` translation induced by a proof-formula seed `ωs`. -/
def seedFlatTranslation {p n : Nat} [Fact p.Prime] (r D : Nat)
    (Fs : List (AC0ModPFormula p n)) (ωs : CircuitSeedList p r Fs)
    (φ : AC0ModPFormula p n) : AC0ModPFormula p n :=
  match φ with
  | .const b => .const b
  | _ => (lookupFlatCircuit (p := p) r D Fs ωs φ).getD (.const false)

/-- Depth bound: `seedFlatTranslation` always outputs depth-`≤ 2` formulas. -/
theorem seedFlatTranslation_depth_le {p n : Nat} [Fact p.Prime] (r D : Nat)
    (Fs : List (AC0ModPFormula p n)) (ωs : CircuitSeedList p r Fs) (φ : AC0ModPFormula p n) :
    (seedFlatTranslation (p := p) r D Fs ωs φ).depth ≤ 2 := by
  have haux : ∀ (cs : List (AC0ModPFormula p n)) (ws : CircuitSeedList p r cs) (ψ : AC0ModPFormula p n),
      ((lookupFlatCircuit (p := p) r D cs ws ψ).getD (.const false)).depth ≤ 2 := by
    intro cs
    induction cs with
    | nil => intro _ _; simp [lookupFlatCircuit, AC0ModPCircuit.depth]
    | cons c cs ih =>
        intro ⟨ω, ws⟩ ψ
        dsimp only [lookupFlatCircuit]
        split_ifs
        · exact polyToFlatModPCircuit_depth_le (Fact.out : p.Prime).pos _ D _
        · exact ih ws ψ
  cases φ <;> first | exact Nat.zero_le 2 | exact haux Fs ωs _

/-- Size bound: `seedFlatTranslation` outputs formulas of size `≤ 1 + p * (D + 1) * (n + 1) ^ D`. -/
theorem seedFlatTranslation_size_le {p n : Nat} [Fact p.Prime] (r D : Nat)
    (Fs : List (AC0ModPFormula p n)) (ωs : CircuitSeedList p r Fs) (φ : AC0ModPFormula p n) :
    (seedFlatTranslation (p := p) r D Fs ωs φ).size ≤ 1 + p * (D + 1) * (n + 1) ^ D := by
  have haux : ∀ (cs : List (AC0ModPFormula p n)) (ws : CircuitSeedList p r cs) (ψ : AC0ModPFormula p n),
      ((lookupFlatCircuit (p := p) r D cs ws ψ).getD (.const false)).size ≤
        1 + p * (D + 1) * (n + 1) ^ D := by
    intro cs
    induction cs with
    | nil => intro _ _; simp [lookupFlatCircuit, AC0ModPCircuit.size]
    | cons c cs ih =>
        intro ⟨ω, ws⟩ ψ
        dsimp only [lookupFlatCircuit]
        split_ifs
        · exact polyToFlatModPCircuit_size_le (Fact.out : p.Prime).pos _ D _
        · exact ih ws ψ
  cases φ with
  | const b => simp [seedFlatTranslation, AC0ModPCircuit.size]
  | _ => exact haux Fs ωs _

/-- Exact agreement on good seeds: if `ωs` evaluates every formula in `Fs` accurately at `x`, and
every formula in `Fs` has depth `≤ d` with `(r * (p - 1)) ^ d ≤ D`, then `seedFlatTranslation`
agrees with `φ.eval x` for every `φ ∈ Fs`. -/
theorem seedFlatTranslation_eval_of_good {p n d r D : Nat} [Fact p.Prime] (hr : 1 ≤ r)
    (Fs : List (AC0ModPFormula p n)) (ωs : CircuitSeedList p r Fs) (x : Fin n → Bool)
    (hFs_d : ∀ φ ∈ Fs, φ.depth ≤ d) (hD : (r * (p - 1)) ^ d ≤ D)
    (hgood : ∀ j : Fin Fs.length,
      MultilinearPoly.eval (randCircuitPolyAt (p := p) r Fs ωs j) (MultilinearPoly.boolVecToRing x) =
        MultilinearPoly.boolToRing ((Fs[j.val]'j.isLt).eval x)) :
    ∀ φ ∈ Fs, (seedFlatTranslation (p := p) r D Fs ωs φ).eval x = φ.eval x := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hbase : 1 ≤ r * (p - 1) := Nat.mul_pos hr (Nat.le_sub_of_add_le hp2)
  have haux : ∀ (cs : List (AC0ModPFormula p n)) (ws : CircuitSeedList p r cs),
      (∀ c ∈ cs, c.depth ≤ d) →
      (∀ j : Fin cs.length,
        MultilinearPoly.eval (randCircuitPolyAt (p := p) r cs ws j) (MultilinearPoly.boolVecToRing x) =
          MultilinearPoly.boolToRing ((cs[j.val]'j.isLt).eval x)) →
      ∀ φ ∈ cs, ((lookupFlatCircuit (p := p) r D cs ws φ).getD (.const false)).eval x = φ.eval x := by
    intro cs
    induction cs with
    | nil => intro _ _ _ _ h; cases h
    | cons c cs ih =>
        intro ⟨ω, ws⟩ hcd hgd φ hφ
        dsimp only [lookupFlatCircuit]
        by_cases heq : φ = c
        · subst heq
          simp only [↓reduceIte, Option.getD_some]
          have hdeg0 := (randCircuitPoly_degLe_and_bool (p := p) hr φ ω).1
          have hdeg : (randCircuitPoly (p := p) r φ ω).degLe D :=
            MultilinearPoly.degLe_mono hdeg0
              (Nat.le_trans (Nat.pow_le_pow_right hbase (hcd φ List.mem_cons_self)) hD)
          rw [polyToFlatModPCircuit_eval hp_pos ⟨1, hp2⟩ D _ hdeg x]
          have h0 := hgd ⟨0, Nat.zero_lt_succ _⟩
          dsimp only [randCircuitPolyAt, randCircuitPolyList] at h0
          rw [List.get_eq_getElem] at h0
          simp only [List.getElem_cons_zero] at h0
          rw [h0]
          cases φ.eval x
          · have h01 : (0 : ZMod p) ≠ (1 : ZMod p) := zero_ne_one
            simp [MultilinearPoly.boolToRing, h01]
          · simp [MultilinearPoly.boolToRing]
        · simp only [heq, ↓reduceIte]
          rcases List.mem_cons.mp hφ with rfl | hφ'
          · exact absurd rfl heq
          · exact ih ws (fun g hg => hcd g (List.mem_cons_of_mem _ hg))
              (fun j => by
                have hj := hgd ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
                simpa [randCircuitPolyAt, randCircuitPolyList] using hj)
              φ hφ'
  intro φ hφ
  cases φ with
  | const b => rfl
  | var _ | neg _ | bigOr _ | bigAnd _ | modPGate _ _ => exact haux Fs ωs hFs_d hgood _ hφ

/-- Elementary quasipolynomial domination helper: for every prime `p`, depth `d`, and input measure
`Z = S + cnfSize cnf + n`, the compiled depth-`3` seeded symbol size is dominated uniformly by
`qpolyBound ((p + 2) * d + p + 18) Z`. -/
private theorem bkz_seeded_size_le_qpoly (p d S n Z : Nat) [Fact p.Prime]
    (hSZ : S ≤ Z) (hnZ : n ≤ Z) :
    let r := Nat.log 2 (S + 2) + 3
    let D := (r * (p - 1)) ^ d
    let M := max S (1 + p * (D + 1) * (n + 1) ^ D)
    let W := (S + 4) * ((S + 2) * (M + 1) + 1) + 2 * (S + 4) * (M + 1) + 16
    (S * (6 * S + 16) + 1) * W + 1 ≤ qpolyBound ((p + 2) * d + p + 18) Z := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set r := Nat.log 2 (S + 2) + 3
  set D := (r * (p - 1)) ^ d
  set M := max S (1 + p * (D + 1) * (n + 1) ^ D)
  set W := (S + 4) * ((S + 2) * (M + 1) + 1) + 2 * (S + 4) * (M + 1) + 16
  set L := Nat.log 2 (Z + 2) + 1
  have hL2 : 2 ≤ L := by
    have h1 : 1 ≤ Nat.log 2 (Z + 2) :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : Z + 2 ≠ 0)).mpr (by omega)
    dsimp only [L]; omega
  have hZ2 : 2 ≤ Z + 2 := by omega
  have hr_le : r ≤ 2 * L := by
    have hlog : Nat.log 2 (S + 2) ≤ Nat.log 2 (Z + 2) := Nat.log_mono_right (by omega)
    dsimp only [r, L]; omega
  have hp_le_pow : p ≤ 2 ^ p := Nat.lt_two_pow_self.le
  have h2_le_L : 2 ≤ L := hL2
  have hrp_le : r * (p - 1) ≤ L ^ (p + 2) := by
    have h1 : r ≤ L ^ 2 := by
      have : 2 * L ≤ L * L := Nat.mul_le_mul_right L hL2
      rw [sq]; omega
    have h2 : p - 1 ≤ L ^ p :=
      Nat.le_trans (Nat.le_trans (by omega) hp_le_pow) (Nat.pow_le_pow_left hL2 p)
    calc r * (p - 1) ≤ L ^ 2 * L ^ p := Nat.mul_le_mul h1 h2
      _ = L ^ (p + 2) := by rw [← pow_add, Nat.add_comm]
  have hD_le : D ≤ L ^ ((p + 2) * d) := by
    calc D = (r * (p - 1)) ^ d := rfl
      _ ≤ (L ^ (p + 2)) ^ d := Nat.pow_le_pow_left hrp_le d
      _ = L ^ ((p + 2) * d) := by rw [← pow_mul]
  have hM_le : M + 1 ≤ (Z + 2) ^ (p + 2 * D + 2) := by
    have hS_le : S + 1 ≤ (Z + 2) ^ (p + 2 * D + 2) := by
      have h1 : S + 1 ≤ Z + 2 := by omega
      exact Nat.le_trans h1 (Nat.le_self_pow (by omega) (Z + 2))
    have hD1_le : D + 1 ≤ (Z + 2) ^ (D + 1) :=
      Nat.le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hZ2 (D + 1))
    have hp_le_Z : p ≤ (Z + 2) ^ p := Nat.le_trans hp_le_pow (Nat.pow_le_pow_left hZ2 p)
    have hn_le : (n + 1) ^ D ≤ (Z + 2) ^ D := Nat.pow_le_pow_left (by omega) D
    have hprod : p * (D + 1) * (n + 1) ^ D ≤ (Z + 2) ^ (p + 2 * D + 1) := by
      calc p * (D + 1) * (n + 1) ^ D
            ≤ (Z + 2) ^ p * (Z + 2) ^ (D + 1) * (Z + 2) ^ D :=
              Nat.mul_le_mul (Nat.mul_le_mul hp_le_Z hD1_le) hn_le
        _ = (Z + 2) ^ (p + (D + 1) + D) := by rw [← pow_add, ← pow_add]
        _ = (Z + 2) ^ (p + 2 * D + 1) := by congr 1; omega
    have hpoly_le : 1 + p * (D + 1) * (n + 1) ^ D + 1 ≤ (Z + 2) ^ (p + 2 * D + 2) := by
      have hpos : 2 ≤ (Z + 2) ^ (p + 2 * D + 1) :=
        Nat.le_trans hZ2 (Nat.le_self_pow (by omega) (Z + 2))
      have h2x : 2 * (Z + 2) ^ (p + 2 * D + 1) ≤ (Z + 2) ^ (p + 2 * D + 2) := by
        conv_rhs => rw [show p + 2 * D + 2 = (p + 2 * D + 1) + 1 by omega, pow_succ']
        exact Nat.mul_le_mul_right _ hZ2
      omega
    dsimp only [M]
    cases le_total S (1 + p * (D + 1) * (n + 1) ^ D) with
    | inl h => rw [max_eq_right h]; exact hpoly_le
    | inr h => rw [max_eq_left h]; exact hS_le
  have hS4_le : S + 4 ≤ (Z + 2) ^ 2 := by
    have : (Z + 2) ^ 2 = Z * Z + 4 * Z + 4 := by ring
    omega
  have hW_le : W ≤ (Z + 2) ^ (p + 2 * D + 10) := by
    have h1 : (S + 2) * (M + 1) + 1 ≤ 2 * (Z + 2) * (M + 1) := by
      have hM1 : 1 ≤ M + 1 := Nat.succ_pos M
      have : S + 2 ≤ Z + 2 := by omega
      have hmul : (S + 2) * (M + 1) ≤ (Z + 2) * (M + 1) := Nat.mul_le_mul_right _ this
      have hzm : 1 ≤ (Z + 2) * (M + 1) := Nat.mul_pos (by omega) hM1
      have : 2 * (Z + 2) * (M + 1) = (Z + 2) * (M + 1) + (Z + 2) * (M + 1) := by ring
      omega
    have h2 : (S + 4) * ((S + 2) * (M + 1) + 1) ≤ 2 * (Z + 2) ^ 3 * (M + 1) := by
      calc (S + 4) * ((S + 2) * (M + 1) + 1)
            ≤ (Z + 2) ^ 2 * (2 * (Z + 2) * (M + 1)) := Nat.mul_le_mul hS4_le h1
        _ = 2 * (Z + 2) ^ 3 * (M + 1) := by ring
    have h3 : 2 * (S + 4) * (M + 1) ≤ 2 * (Z + 2) ^ 3 * (M + 1) := by
      have : S + 4 ≤ (Z + 2) ^ 3 := Nat.le_trans hS4_le (Nat.pow_le_pow_right (by omega) (by decide))
      have := Nat.mul_le_mul_right (M + 1) (Nat.mul_le_mul_left 2 this)
      simpa [Nat.mul_assoc] using this
    have h4 : 16 ≤ 16 * (Z + 2) ^ 3 * (M + 1) := by
      have hpos : 1 ≤ (Z + 2) ^ 3 * (M + 1) := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.succ_pos _)
      have : 16 * ((Z + 2) ^ 3 * (M + 1)) = 16 * (Z + 2) ^ 3 * (M + 1) := by ring
      rw [← this]; exact Nat.le_mul_of_pos_right 16 hpos
    have h5 : W ≤ 20 * (Z + 2) ^ 3 * (M + 1) := by
      have hsum : 2 * (Z + 2) ^ 3 * (M + 1) + 2 * (Z + 2) ^ 3 * (M + 1) +
          16 * (Z + 2) ^ 3 * (M + 1) = 20 * (Z + 2) ^ 3 * (M + 1) := by ring
      dsimp only [W]; omega
    have h20 : 20 ≤ (Z + 2) ^ 5 :=
      Nat.le_trans (by decide : 20 ≤ 2 ^ 5) (Nat.pow_le_pow_left hZ2 5)
    calc W ≤ 20 * (Z + 2) ^ 3 * (M + 1) := h5
      _ ≤ (Z + 2) ^ 5 * (Z + 2) ^ 3 * (Z + 2) ^ (p + 2 * D + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ h20) hM_le
      _ = (Z + 2) ^ (5 + 3 + (p + 2 * D + 2)) := by rw [← pow_add, ← pow_add]
      _ = (Z + 2) ^ (p + 2 * D + 10) := by congr 1; omega
  have hsteps_le : S * (6 * S + 16) + 1 ≤ (Z + 2) ^ 7 := by
    have h1 : 6 * S + 16 ≤ 16 * (Z + 2) := by omega
    have h2 : S * (6 * S + 16) ≤ (Z + 2) * (16 * (Z + 2)) := Nat.mul_le_mul (by omega) h1
    have h3 : (Z + 2) * (16 * (Z + 2)) + 1 ≤ 17 * (Z + 2) ^ 2 := by
      have hpos : 1 ≤ (Z + 2) ^ 2 := Nat.pow_pos (by omega)
      have : (Z + 2) * (16 * (Z + 2)) = 16 * (Z + 2) ^ 2 := by ring
      omega
    have h17 : 17 ≤ (Z + 2) ^ 5 :=
      Nat.le_trans (by decide : 17 ≤ 2 ^ 5) (Nat.pow_le_pow_left hZ2 5)
    calc S * (6 * S + 16) + 1 ≤ 17 * (Z + 2) ^ 2 := by omega
      _ ≤ (Z + 2) ^ 5 * (Z + 2) ^ 2 := Nat.mul_le_mul_right _ h17
      _ = (Z + 2) ^ 7 := by rw [← pow_add]
  have htot : (S * (6 * S + 16) + 1) * W + 1 ≤ (Z + 2) ^ (p + 2 * D + 18) := by
    have h1 : (S * (6 * S + 16) + 1) * W ≤ (Z + 2) ^ (p + 2 * D + 17) := by
      calc (S * (6 * S + 16) + 1) * W
            ≤ (Z + 2) ^ 7 * (Z + 2) ^ (p + 2 * D + 10) := Nat.mul_le_mul hsteps_le hW_le
        _ = (Z + 2) ^ (7 + (p + 2 * D + 10)) := by rw [← pow_add]
        _ = (Z + 2) ^ (p + 2 * D + 17) := by congr 1; omega
    have hpos : 1 ≤ (Z + 2) ^ (p + 2 * D + 17) := Nat.pow_pos (by omega)
    have h2x : 2 * (Z + 2) ^ (p + 2 * D + 17) ≤ (Z + 2) ^ (p + 2 * D + 18) := by
      conv_rhs => rw [show p + 2 * D + 18 = (p + 2 * D + 17) + 1 by omega, pow_succ']
      exact Nat.mul_le_mul_right _ hZ2
    omega
  have hexp : p + 2 * D + 18 ≤ L ^ ((p + 2) * d + p + 18) := by
    have hpL : p ≤ L ^ p := Nat.le_trans hp_le_pow (Nat.pow_le_pow_left hL2 p)
    have h18L : 18 ≤ L ^ 5 := Nat.le_trans (by decide : 18 ≤ 2 ^ 5) (Nat.pow_le_pow_left hL2 5)
    have hterm1 : p ≤ L ^ ((p + 2) * d + p + 5) :=
      Nat.le_trans hpL (Nat.pow_le_pow_right (by omega) (by omega))
    have hterm2 : 2 * D ≤ L * L ^ ((p + 2) * d) := Nat.mul_le_mul hL2 hD_le
    have hterm2' : 2 * D ≤ L ^ ((p + 2) * d + p + 5) := by
      rw [← pow_succ'] at hterm2
      exact Nat.le_trans hterm2 (Nat.pow_le_pow_right (by omega) (by omega))
    have hterm3 : 18 ≤ L ^ ((p + 2) * d + p + 5) :=
      Nat.le_trans h18L (Nat.pow_le_pow_right (by omega) (by omega))
    have h3 : 3 * L ^ ((p + 2) * d + p + 5) ≤ L ^ 2 * L ^ ((p + 2) * d + p + 5) :=
      Nat.mul_le_mul_right _ (by have : 2 ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hL2 2; omega)
    rw [← pow_add] at h3
    have hfinal : L ^ (2 + ((p + 2) * d + p + 5)) ≤ L ^ ((p + 2) * d + p + 18) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  dsimp only [qpolyBound]
  exact Nat.le_trans htot (Nat.pow_le_pow_right (by omega) hexp)

/-- **Constructive Unconditional Fixed-Depth `c₀ = 3` Seeded Compilation
(`bkz_compile_seeded_depth3_refutation`):**
given any prime `p`, arbitrary depth `d`, CNF `cnf`, and `AC0ModPFregeRefutation p hp cnf d` `π`,
constructs a `BKZSeededDepth3Refutation p hp cnf` with uniform depth `≤ 3`, `< 1/2` seed error
bound on every Boolean input `x`, and symbol size bounded by
`qpolyBound ((p + 2) * d + p + 18) (π.symbolSize + cnfSize cnf + n)`. -/
noncomputable def bkz_compile_seeded_depth3_refutation {p n d : Nat} [Fact p.Prime] {cnf : CNF n}
    (π : AC0ModPFregeRefutation p (Fact.out : p.Prime).pos cnf d) :
    { π₃ : BKZSeededDepth3Refutation p (Fact.out : p.Prime).pos cnf //
      π₃.sizeBound ≤ qpolyBound ((p + 2) * d + p + 18) (π.symbolSize + cnfSize cnf + n) } := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set S := π.symbolSize
  set r := Nat.log 2 (S + 2) + 3
  have hr : 1 ≤ r := by omega
  set D := (r * (p - 1)) ^ d
  set Fs := sequentsFormulas (ac0ModPRun hp_pos [] π.steps)
  set M := max S (1 + p * (D + 1) * (n + 1) ^ D)
  set W := (S + 4) * ((S + 2) * (M + 1) + 1) + 2 * (S + 4) * (M + 1) + 16
  let e : CircuitSeedList p r Fs ≃ Fin (Fintype.card (CircuitSeedList p r Fs)) :=
    Fintype.equivFin (CircuitSeedList p r Fs)
  have hcard_pos : 0 < Fintype.card (CircuitSeedList p r Fs) := Fintype.card_pos
  have hrun_eq : ∀ (a : List (AC0ModPSequent p n)) (xs : List (AC0ModPFregeStep p n)),
      ac0ModPRun hp_pos a xs = a ++ xs.map (AC0ModPFregeStep.sequent hp_pos) := by
    intro a xs; induction xs generalizing a with
    | nil => simp [ac0ModPRun]
    | cons t ts ih => simp [ac0ModPRun, ih, List.append_assoc]
  have hstep_sz : ∀ s ∈ π.steps, (s.sequent hp_pos).size ≤ S := fun s hs => by
    have hmem_run : s.sequent hp_pos ∈ ac0ModPRun hp_pos [] π.steps := by
      rw [hrun_eq, List.nil_append]; exact List.mem_map_of_mem hs
    have hfold_ge : ∀ (xs : List (AC0ModPSequent p n)) (init : Nat) (Q : AC0ModPSequent p n),
        Q ∈ xs → Q.size ≤ xs.foldl (fun acc T => acc + T.size) init := by
      intro xs; induction xs with
      | nil => intro _ _ h; cases h
      | cons a as ih =>
          intro init Q hQ
          dsimp only [List.foldl_cons]
          rcases List.mem_cons.mp hQ with rfl | hQ'
          · have hmono : ∀ (ys : List (AC0ModPSequent p n)) (k : Nat),
                k ≤ ys.foldl (fun acc T => acc + T.size) k := by
              intro ys; induction ys with
              | nil => intro k; exact Nat.le_refl k
              | cons b bs ihb =>
                  intro k; dsimp only [List.foldl_cons]
                  exact Nat.le_trans (Nat.le_add_right k b.size) (ihb _)
            exact Nat.le_trans (Nat.le_add_left Q.size init) (hmono as _)
          · exact ih _ Q hQ'
    have h1 := hfold_ge _ 0 _ hmem_run
    dsimp only [S, AC0ModPFregeDerivation.symbolSize]; omega
  have hlen_S : π.steps.length ≤ S := by
    have hfold_len : ∀ (xs : List (AC0ModPSequent p n)) (init : Nat),
        init + xs.length ≤ xs.foldl (fun acc T => acc + T.size) init := by
      intro xs; induction xs with
      | nil => intro init; simp
      | cons a as ih =>
          intro init; dsimp only [List.foldl_cons, List.length_cons]
          have ha : 1 ≤ a.size := by dsimp only [AC0ModPSequent.size]; omega
          have := ih (init + a.size); omega
    have h1 := hfold_len (ac0ModPRun hp_pos [] π.steps) 0
    rw [Nat.zero_add, ac0ModPRun_length, List.length_nil, Nat.zero_add] at h1
    dsimp only [S, AC0ModPFregeDerivation.symbolSize]; omega
  let badOf : Fin (Fintype.card (CircuitSeedList p r Fs)) → List (AC0ModPFormula p n) :=
    fun ω => π.steps.filterMap (stepDiscrepancy hp_pos (seedFlatTranslation (p := p) r D Fs (e.symm ω)))
  have hbuild : ∀ ω : Fin (Fintype.card (CircuitSeedList p r Fs)),
      ∃ D3 : AC0ModPFregeDerivation p hp_pos cnf 3 ⟨[], badOf ω⟩,
        D3.symbolSize ≤ (S * (6 * S + 16) + 1) * W + 1 := by
    intro ω
    let T := seedFlatTranslation (p := p) r D Fs (e.symm ω)
    let Bad := badOf ω
    have hTd : ∀ φ, (T φ).depth ≤ 2 := seedFlatTranslation_depth_le r D Fs (e.symm ω)
    have hTs : ∀ φ, (T φ).size ≤ M := fun φ =>
      Nat.le_trans (seedFlatTranslation_size_le r D Fs (e.symm ω) φ) (le_max_right _ _)
    have hBad_d : ∀ b ∈ Bad, b.depth ≤ 3 := fun b hb => by
      obtain ⟨s, hs, hsb⟩ := List.mem_filterMap.mp hb
      exact (stepDiscrepancy_bounds hp_pos T hTd hTs s (hstep_sz s hs) (le_max_left _ _) hsb).1
    have hBad_sz : AC0ModPCircuit.size.listSumSize Bad ≤ S * ((S + 2) * (M + 1) + 1) := by
      have h1 := AC0ModPCircuit.listSumSize_le ((S + 2) * (M + 1) + 1) Bad fun b hb => by
        obtain ⟨s, hs, hsb⟩ := List.mem_filterMap.mp hb
        exact (stepDiscrepancy_bounds hp_pos T hTd hTs s (hstep_sz s hs) (le_max_left _ _) hsb).2
      have hbl : Bad.length ≤ S :=
        Nat.le_trans (List.length_filterMap_le _ _) hlen_S
      exact Nat.le_trans h1 (Nat.mul_le_mul_right _ hbl)
    have htrace : ∀ (ss : List (AC0ModPFregeStep p n)) (prev : List (AC0ModPSequent p n)),
        (∀ s ∈ ss, s ∈ π.steps) →
        ac0ModPStepsValid hp_pos cnf prev ss = true →
        ∃ out : List (AC0ModPFregeStep p n),
          ac0ModPStepsValid hp_pos cnf
            (prev.map fun Q => AC0ModPSequent.mk (Q.lhs.map T) (Q.rhs.map T ++ Bad)) out = true ∧
          out.length ≤ ss.length * (6 * S + 16) ∧
          (∀ s ∈ out, (s.sequent hp_pos).depth ≤ 3 ∧ (s.sequent hp_pos).size ≤ W) ∧
          ∀ Q ∈ ac0ModPRun hp_pos prev ss,
            AC0ModPSequent.mk (Q.lhs.map T) (Q.rhs.map T ++ Bad) ∈
              ac0ModPRun hp_pos
                (prev.map fun Q => AC0ModPSequent.mk (Q.lhs.map T) (Q.rhs.map T ++ Bad)) out := by
      intro ss
      induction ss with
      | nil =>
          intro prev _ _
          exact ⟨[], rfl, Nat.zero_le _, (fun _ h => by cases h), fun Q hQ => List.mem_map_of_mem hQ⟩
      | cons s ss ih =>
          intro prev hsub hval
          simp only [ac0ModPStepsValid, Bool.and_eq_true] at hval
          have hs_in : s ∈ π.steps := hsub s List.mem_cons_self
          have h1 := compile_step_seeded hp_pos cnf T hTd hTs rfl rfl (le_max_left _ _) Bad hBad_d
            hBad_sz prev s hval.1 (hstep_sz s hs_in) (fun b hb => List.mem_filterMap.mpr ⟨s, hs_in, hb⟩)
          obtain ⟨s1, hv1, hl1, hb1, hm1⟩ := h1
          obtain ⟨s2, hv2, hl2, hb2, hm2⟩ := ih (prev ++ [s.sequent hp_pos])
            (fun t ht => hsub t (List.mem_cons_of_mem _ ht)) hval.2
          have hsub_run : ∀ Q ∈ (prev ++ [s.sequent hp_pos]).map
                (fun Q => AC0ModPSequent.mk (Q.lhs.map T) (Q.rhs.map T ++ Bad)),
              Q ∈ ac0ModPRun hp_pos
                (prev.map fun Q => AC0ModPSequent.mk (Q.lhs.map T) (Q.rhs.map T ++ Bad)) s1 := by
            intro Q hQ
            rw [List.map_append, List.map_singleton] at hQ
            rcases List.mem_append.mp hQ with hL | hR
            · exact dd_mem_run_of_avail hp_pos _ s1 hL
            · rw [List.mem_singleton.mp hR]; exact hm1
          obtain ⟨s2', hv2', hl2', hb2', hm2'⟩ := dd_remap_steps s2 _ _ hsub_run hv2 hb2
          refine ⟨s1 ++ s2', dd_append hp_pos cnf _ s1 s2' hv1 hv2', ?_, fun t ht => ?_, ?_⟩
          · rw [List.length_append, hl2', List.length_cons, Nat.add_mul, Nat.one_mul]; omega
          · rcases List.mem_append.mp ht with hL | hR
            · exact hb1 t hL
            · exact hb2' t hR
          · intro Q hQ
            rw [ac0ModPRun_append]
            exact hm2' _ (hm2 Q hQ)
    obtain ⟨out, hout_v, hout_l, hout_b, hout_m⟩ := htrace π.steps [] (fun _ h => h) π.valid
    have hbot_mem : (⟨[], []⟩ : AC0ModPSequent p n) ∈ ac0ModPRun hp_pos [] π.steps :=
      List.mem_of_getElem? π.getElem?_last
    have hdd : DepthDerives hp_pos cnf [] 3 W ⟨[], Bad⟩ (S * (6 * S + 16)) :=
      ⟨out, hout_v, Nat.le_trans hout_l (Nat.mul_le_mul_right _ hlen_S), hout_b,
        by simpa using hout_m _ hbot_mem⟩
    have hBad_W : (AC0ModPSequent.mk [] Bad).size ≤ W := by
      dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]
      have h4 : S * ((S + 2) * (M + 1) + 1) ≤ (S + 4) * ((S + 2) * (M + 1) + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      dsimp only [W]; omega
    exact dd_to_derivation hdd (dd_seq_depth_le [] Bad (by simp) hBad_d) hBad_W
  have hmem_seqFormulas : ∀ {Ss : List (AC0ModPSequent p n)} {Q : AC0ModPSequent p n}
      {φ : AC0ModPFormula p n}, Q ∈ Ss → φ ∈ Q.lhs ++ Q.rhs → φ ∈ sequentsFormulas Ss := by
    intro Ss
    induction Ss with
    | nil => intro _ _ h; cases h
    | cons A As ih =>
        intro Q φ hQ hφ
        dsimp only [sequentsFormulas]
        rcases List.mem_cons.mp hQ with rfl | hQ'
        · exact List.mem_append_left _ hφ
        · exact List.mem_append_right _ (ih hQ' hφ)
  have hdiscr_false : ∀ (x : Fin n → Bool) (ωs : CircuitSeedList p r Fs),
      (∀ j : Fin Fs.length,
        MultilinearPoly.eval (randCircuitPolyAt (p := p) r Fs ωs j) (MultilinearPoly.boolVecToRing x) =
          MultilinearPoly.boolToRing ((Fs[j.val]'j.isLt).eval x)) →
      (badOf (e ωs)).any (fun b => b.eval x) = false := by
    intro x ωs hgood
    have hT_ag : ∀ φ ∈ Fs, (seedFlatTranslation (p := p) r D Fs ωs φ).eval x = φ.eval x :=
      seedFlatTranslation_eval_of_good hr Fs ωs x (sequentsFormulas_depth_le π) (Nat.le_refl _) hgood
    have hstep_all : ∀ (ss : List (AC0ModPFregeStep p n)) (prev : List (AC0ModPSequent p n)),
        ac0ModPStepsValid hp_pos cnf prev ss = true →
        (∀ Q ∈ ac0ModPRun hp_pos prev ss, Q ∈ ac0ModPRun hp_pos [] π.steps) →
        ∀ s ∈ ss, ∀ b, stepDiscrepancy hp_pos (seedFlatTranslation (p := p) r D Fs ωs) s = some b →
          b.eval x = false := by
      intro ss
      induction ss with
      | nil => intro _ _ _ _ h; cases h
      | cons s ss ih =>
          intro prev hval hsub t ht b hb
          simp only [ac0ModPStepsValid, Bool.and_eq_true] at hval
          rcases List.mem_cons.mp ht with hteq | ht'
          · subst t
            refine stepDiscrepancy_eval_false_of_agree hp_pos cnf _ x prev s hval.1 ?_ hb
            intro Q hQ φ hφ
            have hQ_run : Q ∈ ac0ModPRun hp_pos prev (s :: ss) := by
              dsimp only [ac0ModPRun]
              exact dd_mem_run_of_avail hp_pos _ ss hQ
            exact hT_ag φ (hmem_seqFormulas (hsub Q hQ_run) hφ)
          · exact ih (prev ++ [s.sequent hp_pos]) hval.2 hsub t ht' b hb
    dsimp only [badOf]
    rw [e.symm_apply_apply, List.any_eq_false]
    intro b hb
    obtain ⟨s, hs, hsb⟩ := List.mem_filterMap.mp hb
    have hf := hstep_all π.steps [] π.valid (fun _ h => h) s hs b hsb
    simp [hf]
  have herr : ∀ x : Fin n → Bool,
      2 * (Finset.univ.filter fun ω : Fin (Fintype.card (CircuitSeedList p r Fs)) =>
        (badOf ω).any (fun b => b.eval x) = true).card <
      Fintype.card (CircuitSeedList p r Fs) := by
    intro x
    let BadFin := Finset.univ.filter fun ω : Fin (Fintype.card (CircuitSeedList p r Fs)) =>
      (badOf ω).any (fun b => b.eval x) = true
    let BadSeed := Finset.univ.filter fun ωs : CircuitSeedList p r Fs =>
      ∃ j : Fin Fs.length,
        MultilinearPoly.eval (randCircuitPolyAt (p := p) r Fs ωs j) (MultilinearPoly.boolVecToRing x) ≠
          MultilinearPoly.boolToRing ((Fs[j.val]'j.isLt).eval x)
    have hcard_le : BadFin.card ≤ BadSeed.card := by
      have hsub : BadFin.image e.symm ⊆ BadSeed := by
        intro ωs hωs
        obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hωs
        have htrue : (badOf ω).any (fun b => b.eval x) = true := (Finset.mem_filter.mp hω).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hno
        push Not at hno
        have hfalse := hdiscr_false x (e.symm ω) hno
        rw [e.apply_symm_apply] at hfalse
        rw [hfalse] at htrue; cases htrue
      have hinj := Finset.card_image_of_injective BadFin e.symm.injective
      rw [← hinj]; exact Finset.card_le_card hsub
    have hfam := bkz_family_pointwise_smolensky (p := p) hr Fs x
    have hsumFs : AC0ModPCircuit.size.listSumSize Fs ≤ S := by
      have h1 := listSumSize_sequentsFormulas_le (ac0ModPRun hp_pos [] π.steps)
      dsimp only [S, Fs, AC0ModPFregeDerivation.symbolSize] at *
      omega
    have h2S_lt : 2 * S < p ^ r := by
      have hlt : S + 2 < 2 ^ (Nat.log 2 (S + 2) + 1) :=
        Nat.lt_pow_succ_log_self (by decide : 1 < 2) (S + 2)
      have h2r : 2 ^ r = 4 * 2 ^ (Nat.log 2 (S + 2) + 1) := by
        dsimp only [r]
        have : Nat.log 2 (S + 2) + 3 = (Nat.log 2 (S + 2) + 1) + 2 := by omega
        rw [this, pow_add]; ring
      have h2p : 2 ^ r ≤ p ^ r := Nat.pow_le_pow_left hp2 r
      omega
    have hstrict : p ^ r * (2 * BadFin.card) < p ^ r * Fintype.card (CircuitSeedList p r Fs) := by
      calc p ^ r * (2 * BadFin.card)
            ≤ p ^ r * (2 * BadSeed.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hcard_le)
        _ = 2 * (p ^ r * BadSeed.card) := by ring
        _ ≤ 2 * (AC0ModPCircuit.size.listSumSize Fs * Fintype.card (CircuitSeedList p r Fs)) :=
            Nat.mul_le_mul_left 2 hfam
        _ ≤ (2 * S) * Fintype.card (CircuitSeedList p r Fs) := by
            rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hsumFs)
        _ < p ^ r * Fintype.card (CircuitSeedList p r Fs) :=
            Nat.mul_lt_mul_of_pos_right h2S_lt hcard_pos
    exact Nat.lt_of_mul_lt_mul_left hstrict
  refine ⟨{
    numSeeds := Fintype.card (CircuitSeedList p r Fs)
    numSeeds_pos := hcard_pos
    badList := badOf
    deriv := fun ω => (hbuild ω).choose
    sizeBound := (S * (6 * S + 16) + 1) * W + 1
    size_le := fun ω => (hbuild ω).choose_spec
    error_lt_half := herr
  }, bkz_seeded_size_le_qpoly p d S n (S + cnfSize cnf + n) (by omega) (by omega)⟩

/-- **Unconditional Fixed-Depth `c₀ = 3` Quasipolynomial Collapse Theorem
(`bkz_unconditional_depth3_quasipoly_collapse`):**
for every prime `p` and **every** constant depth `d : Nat`, the fixed depth-`3` seeded `AC⁰[p]`-Frege
system `bkzSeededDepth3System p hp` unconditionally quasipolynomially simulates depth-`d`
`AC⁰[p]`-Frege `ac0ModPFregeSystem p d hp` (`QuasiPSimulates`). -/
theorem bkz_unconditional_depth3_quasipoly_collapse (p d : Nat) [Fact p.Prime] :
    QuasiPSimulates (bkzSeededDepth3System p (Fact.out : p.Prime).pos)
      (ac0ModPFregeSystem p d (Fact.out : p.Prime).pos) := by
  refine ⟨(p + 2) * d + p + 18, fun {n cnf} π => ?_⟩
  let res := bkz_compile_seeded_depth3_refutation (p := p) π
  exact ⟨res.1, res.2⟩

/-- Composition of a quasipolynomial simulation with a polynomial `p`-simulation yields a
quasipolynomial simulation (`QuasiPSimulates S₁ S₂ → PSimulates S₂ S₃ → QuasiPSimulates S₁ S₃`). -/
theorem quasiPSimulates_comp_pSimulates {S₁ S₂ S₃ : CNFProofSystem}
    (hq : QuasiPSimulates S₁ S₂) (hp : PSimulates S₂ S₃) : QuasiPSimulates S₁ S₃ := by
  obtain ⟨c, hc⟩ := hq
  obtain ⟨C, e, hpe⟩ := hp
  obtain ⟨M₀, hM₀⟩ := qpolyBound_comp_poly_le C e c
  -- For small inputs `M < M₀`, `qpolyBound (c + 2 + M₀) M` dominates `qpolyBound c (C*(M₀+2)^e + M₀)`.
  set Bsmall := qpolyBound c (C * (M₀ + 2) ^ e + M₀)
  refine ⟨c + 2 + Bsmall, fun {n cnf} π => ?_⟩
  obtain ⟨p2, hp2⟩ := hpe π
  obtain ⟨p1, hp1⟩ := hc p2
  set Z := S₃.size π + cnfSize cnf + n
  have harg : S₂.size p2 + cnfSize cnf + n ≤ C * (Z + 2) ^ e + Z := by
    dsimp only [Z] at *; omega
  refine ⟨p1, ?_⟩
  by_cases hge : M₀ ≤ Z
  · exact Nat.le_trans hp1 (Nat.le_trans (qpolyBound_mono_S harg)
      (Nat.le_trans (hM₀ Z hge) (qpolyBound_mono_c (by omega))))
  · have hlt : Z ≤ M₀ := by omega
    have hsm : S₁.size p1 ≤ Bsmall :=
      Nat.le_trans hp1 (Nat.le_trans (qpolyBound_mono_S harg)
        (qpolyBound_mono_S (Nat.add_le_add (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) e)) hlt)))
    have h2Z : 2 ≤ Z + 2 := by omega
    have hL2 : 2 ≤ Nat.log 2 (Z + 2) + 1 := by
      have h1 : 1 ≤ Nat.log 2 (Z + 2) :=
        (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : Z + 2 ≠ 0)).mpr (by omega)
      omega
    have hdom : Bsmall ≤ qpolyBound (c + 2 + Bsmall) Z := by
      dsimp only [qpolyBound]
      have h1 : Bsmall ≤ 2 ^ Bsmall := Nat.lt_two_pow_self.le
      have h2 : Bsmall ≤ (Nat.log 2 (Z + 2) + 1) ^ (c + 2 + Bsmall) :=
        Nat.le_trans h1 (Nat.le_trans (Nat.pow_le_pow_left hL2 Bsmall)
          (Nat.pow_le_pow_right (by omega) (by omega)))
      exact Nat.le_trans h2 (Nat.le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left h2Z _))
    exact Nat.le_trans hsm hdom

/-- **Unconditional Prime-Power Fixed-Depth `c₀ = 3` Collapse
(`bkz_prime_power_unconditional_depth3_collapse`):**
composing Module 1's prime-power collapse (`ac0ModPk_p_equiv_ac0ModP`) with
`bkz_unconditional_depth3_quasipoly_collapse`, fixed depth-`3` `bkzSeededDepth3System p hp`
unconditionally quasipolynomially simulates arbitrary depth-`d` `AC⁰[p^k]`-Frege for every prime `p`,
every exponent `k ≥ 1`, and every depth `d : Nat`. -/
theorem bkz_prime_power_unconditional_depth3_collapse (p k d : Nat) [Fact p.Prime] (hk : 1 ≤ k) :
    QuasiPSimulates (bkzSeededDepth3System p (Fact.out : p.Prime).pos)
      (ac0ModPFregeSystem (p ^ k) d (Nat.pow_pos (Fact.out : p.Prime).pos)) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have heq := ac0ModPk_p_equiv_ac0ModP p k d hp_pos hk
  exact quasiPSimulates_comp_pSimulates
    (bkz_unconditional_depth3_quasipoly_collapse p (sqDepth k (2 * d)))
    heq.1

/-! ## Section 3: Lower-Bound Transfer, Pure-`MOD_p` Exact Collapse, & Krajíček Contrast -/

/-- **Unconditional Fixed-Depth Lower-Bound Transfer (`bkz_seeded_depth3_lb_implies_all_depths`):**
for every prime `p` and unbounded CNF family `fam`, a super-quasipolynomial lower bound against the
single fixed depth-`3` system `bkzSeededDepth3System p hp` unconditionally implies super-polynomial
lower bounds against `ac0ModPFregeSystem p d hp` for **all** constant depths `d : Nat`, AND against
`ac0ModPFregeSystem (p ^ k) d _` for **all** prime powers `p ^ k` (`k ≥ 1`) and **all** depths `d`. -/
theorem bkz_seeded_depth3_lb_implies_all_depths (p : Nat) [Fact p.Prime]
    (fam : Nat → Σ n : Nat, CNF n)
    (hunb : ∀ B : Nat, ∃ k₀ : Nat, ∀ k ≥ k₀, B ≤ cnfSize (fam k).2 + (fam k).1)
    (hlb : HasSuperQuasipolyLB (bkzSeededDepth3System p (Fact.out : p.Prime).pos) fam) :
    (∀ d : Nat, HasSuperPolyLB (ac0ModPFregeSystem p d (Fact.out : p.Prime).pos) fam) ∧
    (∀ k d : Nat, 1 ≤ k →
      HasSuperPolyLB (ac0ModPFregeSystem (p ^ k) d (Nat.pow_pos (Fact.out : p.Prime).pos)) fam) :=
  ⟨fun d => bkz_super_qpoly_flat_implies_super_poly_all_depths hunb
      (bkz_unconditional_depth3_quasipoly_collapse p d) hlb,
   fun k d hk => bkz_super_qpoly_flat_implies_super_poly_all_depths hunb
      (bkz_prime_power_unconditional_depth3_collapse p k d hk) hlb⟩

/-- **Deterministic Zero-Error Pure-`MOD_p` Collapse (`bkz_pure_modP_exact_flat_collapse`):**
every pure nested `MOD_p` circuit `C` of arbitrary depth `d = C.depth` collapses deterministically
with zero error to a flat depth-`≤ 2` `IsFlatDepth2ModP ((p - 1) ^ d)` circuit of explicit size
`≤ 1 + p * ((p - 1) ^ d + 1) * (n + 1) ^ ((p - 1) ^ d)`. -/
theorem bkz_pure_modP_exact_flat_collapse {p n : Nat} [Fact p.Prime] (C : AC0ModPCircuit p n)
    (hpure : IsPureModPCircuit C) :
    ∃ F : AC0ModPCircuit p n,
      F.depth ≤ 2 ∧
      F.size ≤ 1 + p * ((p - 1) ^ C.depth + 1) * (n + 1) ^ ((p - 1) ^ C.depth) ∧
      ∀ x : Fin n → Bool, F.eval x = C.eval x :=
  bkz_nested_modP_collapse (p := p) C hpure

/-- **Sharp Structural Contrast: BKZ `AC⁰[p]`-Frege Collapse vs. Krajíček `LK_d` Hierarchy
(`bkz_collapse_vs_krajicek_hierarchy_contrast`):**
unites on a single formal canvas:
1. **Without `MOD_p` (Krajíček 1994):** NO fixed depth `d₀` polynomially simulates all `LK_d`
   (`¬ ∃ d₀, ∀ d, PSimulates (lkSystem d₀) (lkSystem d)`), and there exist infinitely many exact
   consecutive `+1` separations `LK_r ⊊_p LK_{r+1}` and `AC⁰_r-Frege ⊊_p AC⁰_{r+1}-Frege`.
2. **With `MOD_p` (BKZ 2015, unconditional seeded depth-`3`):** for every prime `p`, the single
   fixed depth-`3` system `bkzSeededDepth3System p hp` unconditionally quasipolynomially simulates
   `AC⁰[p]_d-Frege` AND `AC⁰[p^k]_d-Frege` for **every** depth `d` and **every** exponent `k ≥ 1`.
3. **Unextended deterministic depth-`3` interface:** under `BKZQuasipolyGateRealizability p d`, the
   same collapse lands directly in unextended `flatAC0ModPFregeSystem p hp`. -/
theorem bkz_collapse_vs_krajicek_hierarchy_contrast :
    (¬ (∃ d₀ : Nat, ∀ d : Nat, PSimulates (lkSystem d₀) (lkSystem d)) ∧
     (∀ d : Nat, ∃ r : Nat, d ≤ r ∧ r < sepTargetDepth d ∧
       StrictPSimulates (lkSystem (r + 1)) (lkSystem r)) ∧
     (∀ d : Nat, ∃ r : Nat, d ≤ r ∧ r < sepTargetDepth d ∧
       StrictPSimulates (ac0PKFregeSystem (r + 1)) (ac0PKFregeSystem r))) ∧
    (∀ (p : Nat) [Fact p.Prime],
      (∀ d : Nat, QuasiPSimulates (bkzSeededDepth3System p (Fact.out : p.Prime).pos)
        (ac0ModPFregeSystem p d (Fact.out : p.Prime).pos)) ∧
      (∀ k d : Nat, 1 ≤ k →
        QuasiPSimulates (bkzSeededDepth3System p (Fact.out : p.Prime).pos)
          (ac0ModPFregeSystem (p ^ k) d (Nat.pow_pos (Fact.out : p.Prime).pos))) ∧
      (∀ d : Nat, BKZQuasipolyGateRealizability p d →
        QuasiPSimulates (flatAC0ModPFregeSystem p (Fact.out : p.Prime).pos)
          (ac0ModPFregeSystem p d (Fact.out : p.Prime).pos))) :=
  ⟨⟨no_fixed_depth_simulates_lk.2, lk_infinitely_many_exact_d_vs_d_plus_one,
    ac0Frege_infinitely_many_exact_d_vs_d_plus_one⟩,
   fun p _ =>
     ⟨fun d => bkz_unconditional_depth3_quasipoly_collapse p d,
      fun k d hk => bkz_prime_power_unconditional_depth3_collapse p k d hk,
      fun d hreal => bkz_quasipoly_depth_collapse p d hreal⟩⟩

end PNP.BKZBoundedDepthModPCollapse

