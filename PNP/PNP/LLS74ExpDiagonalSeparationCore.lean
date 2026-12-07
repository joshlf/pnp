/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.LLS74PolyReducibilityLatticeCore

/-!
# Ladner–Lynch–Selman (1974): Unconditional Diagonal Separations in `E`

This module formalizes the unconditional constructive diagonalization theorem of
Ladner, Lynch, and Selman (STOC 1974, pp. 110–121; *Theor. Comput. Sci.* 1(2):103–123, 1975):
every proper inclusion and pairwise incomparability in the 8-reducibility polynomial-time
lattice (`m, 1-tt, ctt, dtt, k-tt, btt, pos, tt, T`) is witnessed unconditionally by languages
in `E = DTIME(2^{O(n)})`.

## Architecture

1. **Universal simulation and exponential-padding lifting (`Section 1`)**:
   - `polyFn_simProg`: step-charged universal simulation `simProg` is a `PolyFn` combinator.
   - `inE_of_polyFn_padExp`: evaluating any `PolyFn` on `(x, 0^{2^{k|x|+k}})` yields a language
     in `InE`, enabling all diagonalized languages to be constructed purely with `PolyFn` combinators.
2. **Poly-time word-list, length-comparison, and stage-table combinators (`Section 2`)**:
   - `wordLeLen`, `cappedPow2`, `wordListContains`, `evalTable`, and `stageLenFrom` (tower-spaced
     stage lengths `n₀ = base ≥ 8`, `n_{e+1} = 2^{n_e}`).
   - `diagLang` and the unified `inE_diagLang` membership theorem: any tower-spaced stage
     construction whose per-stage addition is `PolyFn` in `(e, x_e, 2^{n_e}, tbl)` and has
     polynomially bounded encoded size defines a language in `InE` with exact stage isolation.
3. **Unconditional constructive separations in `E` (`Sections 3–7`)**:
   - `sep_1tt_not_pos_in_E` (and `sep_m_strict_1tt_in_E`): `Aᶜ ≤_{1-tt}^p A` while `Aᶜ ≰_{pos}^p A`,
     simultaneously separating `m ⊊ 1-tt`, `1-tt ⊈ ctt/dtt/pos`, and `pos ⊊ tt`.
   - `sep_ctt_dtt_incomparable_in_E`: `A₁ ≤_{ctt}^p B₁` with `A₁ ≰_{dtt}^p B₁`, `A₁ ≰_m^p B₁`,
     and dual `(A₁ᶜ, B₁ᶜ)` separating `dtt` from `ctt` and `m`.
   - `sep_ktt_strict_succ_in_E`: for every `k ≥ 1`, `(k+1)`-XOR over distinct probes separates
     `k-tt ⊊ (k+1)-tt` in `E`.
   - `sep_btt_strict_tt_in_E`: linear-arity disjunction over `|x| + 1` probes gives
     `RedDTT A B ∧ ¬ RedBTT A B` (and dual `RedCTT Aᶜ Bᶜ ∧ ¬ RedBTT Aᶜ Bᶜ`), separating
     `btt ⊊ tt` as well as `ctt, dtt, pos ⊈ btt`.
   - `sep_tt_strict_T_in_E`: adaptive `|x|`-step pointer-chasing + constructive binary halving
     leaf avoidance proves `RedT B A ∧ ¬ RedTT B A` in `E`.
-/

namespace PNP.LLS74ExpDiagonalSeparationCore

open PNP.LLS74PolyReducibilityLatticeCore

/-! ## Section 1: Universal Simulation Combinator & Exponential-Padding `InE` Lifting -/

/-- Step-charged universal simulation combinator for `PolyFn`. -/
theorem polyFn_simProg {codeF argF budF : Word → Word}
    (hc : PolyFn codeF) (ha : PolyFn argF) (hb : PolyFn budF) :
    PolyFn (fun x =>
      match evalLLS (fun _ => false) (decodeProg (codeF x)) [argF x] (budF x).length with
      | some (out, _, _) => pairWord [true] out
      | none => []) := by
  rcases hc with ⟨pc, cc, hofc, hclc, hevc⟩
  rcases ha with ⟨pa, ca, hofa, hcla, heva⟩
  rcases hb with ⟨pb, cb, hofb, hclb, hevb⟩
  obtain ⟨caL, hcaL⟩ := polyFn_length_bound ⟨pa, ca, hofa, hcla, heva⟩
  obtain ⟨cbL, hcbL⟩ := polyFn_length_bound ⟨pb, cb, hofb, hclb, hevb⟩
  obtain ⟨c1, hc1⟩ := polyBound_add_le cc ca; obtain ⟨c2, hc2⟩ := polyBound_add_le c1 cb
  obtain ⟨c3, hc3⟩ := polyBound_add_le c2 caL; obtain ⟨c4, hc4⟩ := polyBound_add_le c3 cbL
  obtain ⟨cTot, hcTot⟩ := polyBound_add_le c4 12
  refine ⟨.simProg pc pa pb, cTot, by simp [oracleFree, hofc, hofa, hofb],
    by simp [closedAt, hclc, hcla, hclb], fun x => ?_⟩
  obtain ⟨sc, hsc⟩ := hevc x; obtain ⟨sa, hsa⟩ := heva x; obtain ⟨sb, hsb⟩ := hevb x
  have hs1 := evalLLS_steps_le hsc; have hs2 := evalLLS_steps_le hsa; have hs3 := evalLLS_steps_le hsb
  have haL := hcaL x; have hbL := hcbL x
  have htot : polyBound cc x.length + polyBound ca x.length + polyBound cb x.length +
      polyBound cbL x.length + polyBound caL x.length + 12 ≤ polyBound cTot x.length := by
    have := hc1 x.length; have := hc2 x.length; have := hc3 x.length; have := hc4 x.length
    have := hcTot x.length
    have : 12 ≤ polyBound 12 x.length := by simp [polyBound]
    omega
  exact ⟨_, evalLLS_simProg hsc hsa hsb (f := polyBound cTot x.length)
    (by omega) (by omega) (by omega) (by omega)⟩

/-- Helper: running `evalLoop` with `.appendE (.var 0) (.var 0)` doubles a `false`-word `|bs|` times. -/
private theorem evalLoop_double (env : List Word) (bs : List Bool) (m fuel : Nat)
    (hf : 4 * (m * 2 ^ bs.length) - 4 * m + 6 * bs.length ≤ fuel) :
    ∃ s, s ≤ 4 * (m * 2 ^ bs.length) - 4 * m + 6 * bs.length ∧
      evalLoop (fun _ => false) (.appendE (.var 0) (.var 0)) env bs (List.replicate m false) fuel =
        some (List.replicate (m * 2 ^ bs.length) false, s, []) := by
  induction bs generalizing m fuel with
  | nil => exact ⟨0, Nat.zero_le _, by simp [evalLoop]⟩
  | cons b bs ih =>
      have hpow : 1 ≤ 2 ^ bs.length := Nat.one_le_pow _ _ (by omega)
      have hm1 : m ≤ m * 2 ^ bs.length := Nat.le_mul_of_pos_right m (by omega)
      have hpow_succ : 2 ^ (bs.length + 1) = 2 * 2 ^ bs.length := by rw [Nat.pow_succ]; omega
      cases fuel with
      | zero => simp only [List.length_cons, hpow_succ] at hf; omega
      | succ f =>
          have hstep := evalLLS_binary (op := .appendW)
            (evalLLS_var0 (A := fun _ => false) (v := List.replicate m false) (env := [b] :: env)
              (f := 1) (le_refl 1))
            (evalLLS_var0 (A := fun _ => false) (v := List.replicate m false) (env := [b] :: env)
              (f := 1) (le_refl 1))
            (f := 2 * m + 4) (by omega) (by omega) (by simp [binOpCost]; omega)
          have hrep : List.replicate m false ++ List.replicate m false = List.replicate (2 * m) false := by
            rw [← List.replicate_add]; congr 1; omega
          have h8 : 4 * (2 * m * 2 ^ bs.length) = 8 * (m * 2 ^ bs.length) := by ring
          have h4 : 4 * (m * (2 * 2 ^ bs.length)) = 8 * (m * 2 ^ bs.length) := by ring
          have hstep' : evalLLS (fun _ => false) (.appendE (.var 0) (.var 0))
              (List.replicate m false :: [b] :: env) f =
              some (List.replicate (2 * m) false, 2 * m + 4, []) := by
            have h1 := evalLLS_fuel_mono (f₂ := f) (by
              simp only [List.length_cons, hpow_succ] at hf; omega) hstep
            have hcost : 1 + 1 + binOpCost .appendW (List.replicate m false) (List.replicate m false) + 2 =
                2 * m + 4 := by simp [binOpCost]; omega
            simpa [evalBinOp, hrep, hcost] using h1
          have hrem : 4 * (2 * m * 2 ^ bs.length) - 4 * (2 * m) + 6 * bs.length ≤ f - (2 * m + 4) := by
            simp only [List.length_cons, hpow_succ] at hf; omega
          obtain ⟨s₂, hs₂, hev₂⟩ := ih (2 * m) (f - (2 * m + 4)) hrem
          have hmul : 2 * m * 2 ^ bs.length = m * 2 ^ (bs.length + 1) := by
            rw [hpow_succ]; ring
          refine ⟨(2 * m + 4) + s₂ + 1, ?_, ?_⟩
          · simp only [List.length_cons, hpow_succ]; omega
          · rw [evalLoop, hstep']; dsimp only; rw [hev₂, hmul]; rfl

/-- Program that repeats `loopBits (.var 0) acc (.appendE (.var 0) (.var 0))` `k` times. -/
private def repeatDoubleProg : Nat → LLSProg → LLSProg
  | 0, accP => accP
  | k + 1, accP => .loopBits (.var 0) (repeatDoubleProg k accP) (.appendE (.var 0) (.var 0))

private theorem repeatDoubleProg_oracleFree (k : Nat) (accP : LLSProg)
    (h : oracleFree accP = true) : oracleFree (repeatDoubleProg k accP) = true := by
  induction k with
  | zero => exact h
  | succ k ih => simp [repeatDoubleProg, oracleFree, ih]

private theorem repeatDoubleProg_closedAt (k : Nat) (accP : LLSProg)
    (h : closedAt 1 accP = true) : closedAt 1 (repeatDoubleProg k accP) = true := by
  induction k with
  | zero => exact h
  | succ k ih => simp [repeatDoubleProg, closedAt, ih]

private theorem evalLLS_repeatDoubleProg (k : Nat) (x : Word) (m fuel : Nat)
    (accP : LLSProg) (sa : Nat)
    (hacc : evalLLS (fun _ => false) accP [x] sa = some (List.replicate m false, sa, []))
    (hf : sa + 4 * (m * 2 ^ (k * x.length)) + 8 * k * x.length + 3 * k ≤ fuel) :
    ∃ s, s ≤ sa + 4 * (m * 2 ^ (k * x.length)) + 8 * k * x.length + 3 * k ∧
      evalLLS (fun _ => false) (repeatDoubleProg k accP) [x] fuel =
        some (List.replicate (m * 2 ^ (k * x.length)) false, s, []) := by
  induction k generalizing fuel with
  | zero =>
      exact ⟨sa, by omega, by simpa [repeatDoubleProg] using evalLLS_fuel_mono (by omega) hacc⟩
  | succ k ih =>
      have hkpow : (k + 1) * x.length = k * x.length + x.length := by ring
      have hpow_mul : 2 ^ ((k + 1) * x.length) = 2 ^ (k * x.length) * 2 ^ x.length := by
        rw [hkpow, Nat.pow_add]
      have hpow1 : 1 ≤ 2 ^ (k * x.length) := Nat.one_le_pow _ _ (by omega)
      have hpow2 : 1 ≤ 2 ^ x.length := Nat.one_le_pow _ _ (by omega)
      cases fuel with
      | zero => omega
      | succ f =>
          let B₁ := sa + 4 * (m * 2 ^ (k * x.length)) + 8 * k * x.length + 3 * k
          have hmul_le : m * 2 ^ (k * x.length) ≤ m * 2 ^ ((k + 1) * x.length) := by
            rw [hpow_mul, ← Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (by omega)
          have hmul_eq : m * 2 ^ (k * x.length) * 2 ^ x.length = m * 2 ^ ((k + 1) * x.length) := by
            rw [hpow_mul, Nat.mul_assoc]
          have hB1 : B₁ ≤ f - 1 := by
            have hk_eq : 8 * (k + 1) * x.length = 8 * k * x.length + 8 * x.length := by ring
            have h3_eq : 3 * (k + 1) = 3 * k + 3 := by ring
            dsimp only [B₁]; omega
          obtain ⟨s₁, hs₁, hev₁⟩ := ih (f - 1) hB1
          have hloop_b : 4 * (m * 2 ^ (k * x.length) * 2 ^ x.length) -
              4 * (m * 2 ^ (k * x.length)) + 6 * x.length ≤ f - 1 - s₁ := by
            have hk_eq : 8 * (k + 1) * x.length = 8 * k * x.length + 8 * x.length := by ring
            have h3_eq : 3 * (k + 1) = 3 * k + 3 := by ring
            rw [hmul_eq]; omega
          obtain ⟨s₂, hs₂, hev₂⟩ := evalLoop_double [x] x (m * 2 ^ (k * x.length)) (f - 1 - s₁) hloop_b
          have hv0 := evalLLS_var0 (A := fun _ => false) (v := x) (env := []) (f := f) (by omega)
          refine ⟨1 + s₁ + s₂ + 1, ?_, ?_⟩
          · have hk_eq : 8 * (k + 1) * x.length = 8 * k * x.length + 8 * x.length := by ring
            have h3_eq : 3 * (k + 1) = 3 * k + 3 := by ring
            rw [hmul_eq] at hs₂; omega
          · rw [repeatDoubleProg, evalLLS, hv0]; dsimp only; rw [hev₁]; dsimp only
            rw [hev₂, hmul_eq]; rfl

/-- Exponential padding word `pairWord x (0^{2^{k|x|+k}})`. -/
def padExpWord (k : Nat) (x : Word) : Word :=
  pairWord x (List.replicate (2 ^ (k * x.length + k)) false)

/-- Evaluating any `PolyFn` on exponentially padded inputs `padExpWord k x` defines a language
in `InE = DTIME(2^{O(n)})`. This single lifting lemma allows every diagonalization in `E` to be
constructed cleanly from `PolyFn` combinators. -/
theorem inE_of_polyFn_padExp (k : Nat) {f : Word → Word} (hf : PolyFn f) :
    InE (fun x => wordToBool (f (padExpWord k x))) := by
  rcases hf with ⟨pf, cf, hoff, hclf, hevf⟩
  let basePad : LLSProg := .const (List.replicate (2 ^ k) false)
  let padProg : LLSProg := repeatDoubleProg k basePad
  let fullProg : LLSProg := .letE (.pairE (.var 0) padProg) pf
  let cExp : Nat := (k + 4) * (cf + 1) + 2 ^ k + cf + 16
  refine ⟨fullProg, cExp,
    by simp [fullProg, padProg, oracleFree, hoff, repeatDoubleProg_oracleFree k basePad rfl],
    by simp [fullProg, padProg, closedAt, closedAt_mono (by omega : 1 ≤ 2) pf hclf,
      repeatDoubleProg_closedAt k basePad rfl], fun x => ?_⟩
  have hbase : evalLLS (fun _ => false) basePad [x] (2 ^ k + 1) =
      some (List.replicate (2 ^ k) false, 2 ^ k + 1, []) := by
    simpa [basePad] using evalLLS_const (A := fun _ => false) (w := List.replicate (2 ^ k) false)
      (env := [x]) (f := 2 ^ k + 1) (by simp)
  have hpow_eq : 2 ^ k * 2 ^ (k * x.length) = 2 ^ (k * x.length + k) := by
    rw [Nat.pow_add, Nat.mul_comm]
  let Bpad := (2 ^ k + 1) + 4 * (2 ^ k * 2 ^ (k * x.length)) + 8 * k * x.length + 3 * k
  obtain ⟨sp, hsp, hevp⟩ := evalLLS_repeatDoubleProg k x (2 ^ k) Bpad basePad (2 ^ k + 1) hbase (le_refl _)
  rw [hpow_eq] at hevp
  let arg := padExpWord k x
  have hargLen : arg.length = 2 * x.length + 2 ^ (k * x.length + k) + 1 := by
    simp [arg, padExpWord, pairWord_length]
  have harg_le : arg.length ≤ 2 ^ ((k + 3) * x.length + (k + 3)) := by
    have h1 : 2 * x.length + 1 ≤ 2 ^ (x.length + 2) := by
      have : x.length + 1 ≤ 2 ^ x.length := by
        induction x.length with
        | zero => simp
        | succ n ih => rw [Nat.pow_succ]; omega
      have h4 : 2 ^ (x.length + 2) = 4 * 2 ^ x.length := by
        rw [Nat.pow_succ, Nat.pow_succ]; omega
      omega
    have h2 : 2 ^ (x.length + 2) ≤ 2 ^ ((k + 2) * x.length + (k + 2)) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith)
    have h3 : 2 ^ (k * x.length + k) ≤ 2 ^ ((k + 2) * x.length + (k + 2)) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith)
    have h4 : 2 ^ ((k + 2) * x.length + (k + 2)) + 2 ^ ((k + 2) * x.length + (k + 2)) ≤
        2 ^ ((k + 3) * x.length + (k + 3)) := by
      have : 2 * 2 ^ ((k + 2) * x.length + (k + 2)) = 2 ^ ((k + 2) * x.length + (k + 2) + 1) := by
        rw [Nat.pow_succ]; omega
      have : 2 ^ ((k + 2) * x.length + (k + 2) + 1) ≤ 2 ^ ((k + 3) * x.length + (k + 3)) :=
        Nat.pow_le_pow_right (by omega) (by nlinarith)
      omega
    omega
  have hpf_le : polyBound cf arg.length ≤ 2 ^ ((k + 3) * cf * x.length + (k + 3) * cf + cf + 1) := by
    have hp1 : arg.length ^ cf ≤ (2 ^ ((k + 3) * x.length + (k + 3))) ^ cf :=
      Nat.pow_le_pow_left harg_le cf
    rw [← Nat.pow_mul] at hp1
    have hp2 : ((k + 3) * x.length + (k + 3)) * cf = (k + 3) * cf * x.length + (k + 3) * cf := by ring
    rw [hp2] at hp1
    have hcf_pow : cf ≤ 2 ^ cf := Nat.lt_two_pow_self.le
    have h1 : 2 ^ ((k + 3) * cf * x.length + (k + 3) * cf) ≤
        2 ^ ((k + 3) * cf * x.length + (k + 3) * cf + cf) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ cf ≤ 2 ^ ((k + 3) * cf * x.length + (k + 3) * cf + cf) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 2 ^ ((k + 3) * cf * x.length + (k + 3) * cf + cf + 1) =
        2 * 2 ^ ((k + 3) * cf * x.length + (k + 3) * cf + cf) := by rw [Nat.pow_succ]; omega
    unfold polyBound; omega
  have hpair := evalLLS_binary (op := .pairW)
    (evalLLS_var0 (A := fun _ => false) (v := x) (env := []) (f := 1) (le_refl 1)) hevp
    (f := 1 + Bpad + 2 * x.length + 2 ^ (k * x.length + k) + 4) (by omega) (by omega)
    (by simp [binOpCost]; omega)
  obtain ⟨sf, hsf⟩ := hevf arg
  have hsf_env : evalLLS (fun _ => false) pf [arg, x] (polyBound cf arg.length) = some (f arg, sf, []) := by
    simpa using (evalLLS_closedAt (A := fun _ => false) (env := [arg]) (extra := [x])
      (fuel := polyBound cf arg.length) hclf).trans hsf
  have hsf_le := evalLLS_steps_le hsf_env
  have hBpad_le : Bpad + 2 * x.length + 2 ^ (k * x.length + k) + 20 ≤
      2 ^ ((k + 3) * x.length + (k + 3) + 2 ^ k + 6) := by
    have hx : x.length ≤ 2 ^ x.length := Nat.lt_two_pow_self.le
    have hk1 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
    have hkx : k * x.length ≤ 2 ^ (k + x.length) := by
      have := Nat.mul_le_mul hk1 hx; rw [← Nat.pow_add] at this; exact this
    have hpow_big : 2 ^ (k + x.length) ≤ 2 ^ ((k + 3) * x.length + (k + 3) + 2 ^ k) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith)
    have hpow_k : 2 ^ k ≤ 2 ^ ((k + 3) * x.length + (k + 3) + 2 ^ k) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith)
    have hpow_kx : 2 ^ (k * x.length + k) ≤ 2 ^ ((k + 3) * x.length + (k + 3) + 2 ^ k) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith)
    have hpow_x : 2 ^ x.length ≤ 2 ^ ((k + 3) * x.length + (k + 3) + 2 ^ k) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith)
    have h64 : 2 ^ ((k + 3) * x.length + (k + 3) + 2 ^ k + 6) =
        64 * 2 ^ ((k + 3) * x.length + (k + 3) + 2 ^ k) := by
      rw [Nat.pow_add]; norm_num; ring
    have h1le : 1 ≤ 2 ^ ((k + 3) * x.length + (k + 3) + 2 ^ k) := Nat.one_le_pow _ _ (by omega)
    have hB : Bpad = 2 ^ k + 1 + 4 * 2 ^ (k * x.length + k) + 8 * k * x.length + 3 * k := by
      simp only [Bpad, hpow_eq]
    rw [hB, h64]; nlinarith
  have htot : (1 + Bpad + 2 * x.length + 2 ^ (k * x.length + k) + 4) +
      polyBound cf arg.length + 10 ≤ expBound cExp x.length := by
    have hmul1 : k + 4 ≤ (k + 4) * (cf + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have hmul2 : (k + 3) * cf ≤ (k + 4) * (cf + 1) := Nat.mul_le_mul (by omega) (by omega)
    have hM_le_cExp : (k + 4) * (cf + 1) ≤ cExp := by
      dsimp only [cExp]
      exact Nat.le_trans (Nat.le_add_right _ (2 ^ k))
        (Nat.le_trans (Nat.le_add_right _ cf) (Nat.le_add_right _ 16))
    have hA : (k + 3) * x.length + (k + 3) + 2 ^ k + 6 ≤ cExp * x.length + cExp - 1 := by
      have h1 : k + 3 ≤ cExp := Nat.le_trans (by omega) (Nat.le_trans hmul1 hM_le_cExp)
      have h2 : (k + 3) * x.length ≤ cExp * x.length := Nat.mul_le_mul_right _ h1
      have h3 : (k + 3) + 2 ^ k + 7 ≤ cExp := by
        dsimp only [cExp]
        have h3a : (k + 3) + 2 ^ k ≤ (k + 4) * (cf + 1) + 2 ^ k :=
          Nat.add_le_add_right (Nat.le_trans (by omega) hmul1) (2 ^ k)
        have h3b : (k + 4) * (cf + 1) + 2 ^ k ≤ (k + 4) * (cf + 1) + 2 ^ k + cf :=
          Nat.le_add_right _ cf
        exact Nat.add_le_add (Nat.le_trans h3a h3b) (by omega)
      omega
    have hB : (k + 3) * cf * x.length + (k + 3) * cf + cf + 1 ≤ cExp * x.length + cExp - 1 := by
      have h1 : (k + 3) * cf ≤ cExp := Nat.le_trans hmul2 hM_le_cExp
      have h2 : (k + 3) * cf * x.length ≤ cExp * x.length := Nat.mul_le_mul_right _ h1
      have h3 : (k + 3) * cf + cf + 2 ≤ cExp := by
        dsimp only [cExp]
        have h3a : (k + 3) * cf ≤ (k + 4) * (cf + 1) + 2 ^ k :=
          Nat.le_trans hmul2 (Nat.le_add_right _ (2 ^ k))
        exact Nat.add_le_add (Nat.add_le_add h3a (le_refl cf)) (by omega)
      omega
    have hpos : 1 ≤ cExp * x.length + cExp := by
      have : 1 ≤ cExp := Nat.le_trans (by omega : 1 ≤ k + 4) (Nat.le_trans hmul1 hM_le_cExp)
      omega
    have h1 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hA
    have h2 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hB
    have hdbl : 2 ^ (cExp * x.length + cExp - 1) + 2 ^ (cExp * x.length + cExp - 1) =
        expBound cExp x.length := by
      unfold expBound
      have : cExp * x.length + cExp = (cExp * x.length + cExp - 1) + 1 := by omega
      conv_rhs => rw [this, Nat.pow_succ]
      omega
    omega
  have hlet := evalLLS_letE (by simpa [evalBinOp, arg, padExpWord] using hpair) hsf_env
    (f := expBound cExp x.length) (by omega) (by simp [binOpCost]; omega)
  exact ⟨f arg, _, hlet, rfl⟩

/-! ## Section 2: `PolyFn` Word-Length, Capped Doubling, List Lookup & Stage Engine -/

/-- Drop `u.length` bits from `v`: computable via a bit fold over `u`. -/
theorem polyFn_dropLen {uF vF : Word → Word} (hu : PolyFn uF) (hv : PolyFn vF) :
    PolyFn (fun x => (vF x).drop (uF x).length) := by
  obtain ⟨cv, hcv⟩ := polyFn_length_bound hv
  have hstep : PolyFn (fun p => (fstWord p).tail) := polyFn_unary .tailW (polyFn_fst polyFn_id)
  have hdrop : ∀ (bs v : Word), bs.foldl (fun a _ => a.tail) v = v.drop bs.length := by
    intro bs; induction bs with
    | nil => intro v; simp
    | cons _ bs ih => intro v; cases v <;> simp [List.foldl_cons, ih]
  have hfold := polyFn_bitFold hu hv hstep ⟨cv, fun x k _ => by
    rw [hdrop]; exact le_trans (by simp [List.length_drop]) (hcv x)⟩
  convert hfold using 1; funext x; exact (hdrop (uF x) (vF x)).symm

/-- Test `u.length ≤ v.length` in `PolyFn`. -/
theorem polyFn_wordLeLen {uF vF : Word → Word} (hu : PolyFn uF) (hv : PolyFn vF) :
    PolyFn (fun x => [decide ((uF x).length ≤ (vF x).length)]) := by
  have h := polyFn_boolNot (polyFn_unary .isNil (polyFn_dropLen hu (polyFn_consBit false hv)))
  convert h using 1; funext x
  simp only [evalUnaryOp, wordToBool_singleton]
  have hiff : ((false :: vF x).drop (uF x).length).isEmpty = decide ((vF x).length + 1 ≤ (uF x).length) := by
    cases he : ((false :: vF x).drop (uF x).length).isEmpty
    · simp only [List.isEmpty_eq_false_iff_exists_mem] at he
      have hne : (false :: vF x).drop (uF x).length ≠ [] := by intro h; rw [h] at he; obtain ⟨_, hm⟩ := he; cases hm
      have hlt : (uF x).length < (false :: vF x).length := by
        by_contra hge; exact hne (List.drop_eq_nil_of_le (by omega))
      simp only [List.length_cons] at hlt; simp [show ¬ ((vF x).length + 1 ≤ (uF x).length) by omega]
    · simp only [List.isEmpty_iff, List.drop_eq_nil_iff, List.length_cons] at he
      simp [he]
  rw [hiff]
  by_cases hle : (uF x).length ≤ (vF x).length
  · simp [hle, show ¬ ((vF x).length + 1 ≤ (uF x).length) by omega]
  · simp [hle, show (vF x).length + 1 ≤ (uF x).length by omega]

/-- Test `u.length = v.length` in `PolyFn`. -/
theorem polyFn_wordEqLen {uF vF : Word → Word} (hu : PolyFn uF) (hv : PolyFn vF) :
    PolyFn (fun x => [decide ((uF x).length = (vF x).length)]) := by
  have h := polyFn_boolAnd (polyFn_wordLeLen hu hv) (polyFn_wordLeLen hv hu)
  convert h using 1; funext x
  simp only [wordToBool_singleton]
  by_cases h1 : (uF x).length = (vF x).length
  · simp [h1]
  · by_cases h2 : (uF x).length ≤ (vF x).length
    · simp [h1, h2, show ¬ ((vF x).length ≤ (uF x).length) by omega]
    · simp [h1, h2]

/-- Capped doubling: computes `2^{w.length}` `false`-bits when `2^{w.length} ≤ pad.length`,
staying bounded by `max 1 pad.length` on every input. -/
def cappedPow2 (w pad : Word) : Word :=
  w.foldl (fun a _ => if (a ++ a).length ≤ pad.length then a ++ a else pad) [false]

/-- Length of `cappedPow2 w pad` is at most `max 1 pad.length`. -/
theorem cappedPow2_length_le (w pad : Word) : (cappedPow2 w pad).length ≤ max 1 pad.length := by
  unfold cappedPow2
  suffices ∀ (bs a : Word), a.length ≤ max 1 pad.length →
      (bs.foldl (fun acc _ => if (acc ++ acc).length ≤ pad.length then acc ++ acc else pad) a).length ≤
        max 1 pad.length from this w [false] (by simp)
  intro bs; induction bs with
  | nil => intro a ha; exact ha
  | cons _ bs ih =>
      intro a ha; simp only [List.foldl_cons]
      apply ih; split_ifs with h <;> omega

/-- When `2 ^ w.length ≤ pad.length`, `cappedPow2 w pad` equals `List.replicate (2 ^ w.length) false`. -/
theorem cappedPow2_eq_replicate (w pad : Word) (h : 2 ^ w.length ≤ pad.length) :
    cappedPow2 w pad = List.replicate (2 ^ w.length) false := by
  unfold cappedPow2
  suffices ∀ (bs : Word) (m : Nat), m * 2 ^ bs.length ≤ pad.length →
      bs.foldl (fun acc _ => if (acc ++ acc).length ≤ pad.length then acc ++ acc else pad)
        (List.replicate m false) = List.replicate (m * 2 ^ bs.length) false by
    simpa using this w 1 (by simpa using h)
  intro bs; induction bs with
  | nil => intro m _; simp
  | cons _ bs ih =>
      intro m hm
      simp only [List.length_cons, Nat.pow_succ] at hm ⊢
      have hpow : 1 ≤ 2 ^ bs.length := Nat.one_le_pow _ _ (by omega)
      have h2m : 2 * m ≤ pad.length := by nlinarith
      have hrep : List.replicate m false ++ List.replicate m false = List.replicate (2 * m) false := by
        rw [← List.replicate_add]; congr 1; omega
      have hcond : (List.replicate m false ++ List.replicate m false).length ≤ pad.length := by
        simp; omega
      rw [List.foldl_cons]
      have hite : (if (List.replicate m false ++ List.replicate m false).length ≤ pad.length
          then List.replicate m false ++ List.replicate m false else pad) = List.replicate (2 * m) false := by
        split_ifs
        exact hrep
      rw [hite]
      have hmul : 2 * m * 2 ^ bs.length = m * (2 ^ bs.length * 2) := by ring
      have hle2 : 2 * m * 2 ^ bs.length ≤ pad.length := by rw [hmul]; exact hm
      rw [ih (2 * m) hle2, hmul]

/-- `cappedPow2` is `PolyFn`. -/
theorem polyFn_cappedPow2 {wF padF : Word → Word} (hw : PolyFn wF) (hpad : PolyFn padF) :
    PolyFn (fun x => cappedPow2 (wF x) (padF x)) := by
  obtain ⟨cp, hcp⟩ := polyFn_length_bound hpad
  obtain ⟨c1, hc1⟩ := polyBound_add_le cp 1
  let stepFn : Word → Bool → Word → Word := fun a _ x =>
    if (a ++ a).length ≤ (padF x).length then a ++ a else padF x
  have hstep : PolyFn (fun p => stepFn (fstWord p) (wordToBool (fstWord (sndWord p))) (sndWord (sndWord p))) := by
    have ha := polyFn_fst polyFn_id
    have hpd := polyFn_comp hpad (polyFn_snd (polyFn_snd polyFn_id))
    have hdbl := polyFn_append ha ha
    have h := polyFn_ite (polyFn_wordLeLen hdbl hpd) hdbl hpd
    convert h using 1; funext p; simp [stepFn]
  have hfold := polyFn_bitFold hw (polyFn_const [false]) hstep
    ⟨c1, fun x k _ => by
      have hle : (cappedPow2 ((wF x).take k) (padF x)).length ≤ polyBound c1 x.length := by
        have h1 := cappedPow2_length_le ((wF x).take k) (padF x)
        have := hcp x; have := hc1 x.length; have : 1 ≤ polyBound 1 x.length := by simp [polyBound]
        omega
      simpa [cappedPow2, stepFn] using hle⟩
  convert hfold using 1; funext x; simp [cappedPow2, stepFn]

/-- Membership test `w ∈ decodeWordList tbl` in `PolyFn`. -/
theorem polyFn_wordListContains {tblF wF : Word → Word} (htbl : PolyFn tblF) (hw : PolyFn wF) :
    PolyFn (fun x => [(decodeWordList (tblF x)).contains (wF x)]) := by
  have hstep : PolyFn (fun p =>
      [wordToBool (fstWord p) || (wF (sndWord (sndWord p)) == fstWord (sndWord p))]) := by
    have h := polyFn_boolOr (polyFn_fst polyFn_id)
      (polyFn_eqWord (polyFn_comp hw (polyFn_snd (polyFn_snd polyFn_id)))
        (polyFn_fst (polyFn_snd polyFn_id)))
    convert h using 1; funext p; simp
  have hfold_eq : ∀ (ws : List Word) (target : Word) (a : Bool),
      ws.foldl (fun acc w => [wordToBool acc || (target == w)]) [a] =
        [a || ws.contains target] := by
    intro ws; induction ws with
    | nil => intro _ a; simp
    | cons u us ih =>
        intro target a
        simp only [List.foldl_cons, wordToBool_singleton, ih, List.contains_cons, Bool.or_assoc]
  have hfold := polyFn_wordListFold htbl (polyFn_const [false]) hstep ⟨1, fun x k _ => by
    rw [hfold_eq]; simp [polyBound]⟩
  convert hfold using 1; funext x; simpa using (hfold_eq (decodeWordList (tblF x)) (wF x) false).symm

/-- Evaluate an encoded positive table `tbl` on every query word in `decodeWordList qx`, returning
the bit vector `(decodeWordList qx).map (fun q => (decodeWordList tbl).contains q)`. -/
theorem polyFn_evalTable {tblF qxF : Word → Word} (htbl : PolyFn tblF) (hqx : PolyFn qxF) :
    PolyFn (fun x => (decodeWordList (qxF x)).map (fun q => (decodeWordList (tblF x)).contains q)) := by
  obtain ⟨cq, hcq⟩ := polyFn_length_bound hqx
  have hmem : PolyFn (fun p =>
      [(decodeWordList (tblF (sndWord (sndWord p)))).contains (fstWord (sndWord p))]) :=
    polyFn_wordListContains (polyFn_comp htbl (polyFn_snd (polyFn_snd polyFn_id)))
      (polyFn_fst (polyFn_snd polyFn_id))
  have hstep : PolyFn (fun p =>
      (decodeWordList (tblF (sndWord (sndWord p)))).contains (fstWord (sndWord p)) :: fstWord p) := by
    have h := polyFn_ite hmem (polyFn_consBit true (polyFn_fst polyFn_id))
      (polyFn_consBit false (polyFn_fst polyFn_id))
    convert h using 1; funext p
    cases (decodeWordList (tblF (sndWord (sndWord p)))).contains (fstWord (sndWord p)) <;> simp
  have hfold_eq : ∀ (qs : List Word) (t : Word) (acc : Word),
      qs.foldl (fun a q => (decodeWordList t).contains q :: a) acc =
        (qs.map (fun q => (decodeWordList t).contains q)).reverse ++ acc := by
    intro qs; induction qs with
    | nil => intro _ _; simp
    | cons q qs ih =>
        intro t acc; simp only [List.foldl_cons, List.map_cons, List.reverse_cons,
          List.append_assoc, List.singleton_append]; exact ih t _
  have hfold := polyFn_wordListFold hqx (polyFn_const []) hstep ⟨cq, fun x k _ => by
    rw [hfold_eq]; simp only [List.append_nil, List.length_reverse, List.length_map, List.length_take]
    exact le_trans (Nat.min_le_right _ _) (le_trans (decodeWordList_length_le _) (hcq x))⟩
  have hrev := polyFn_rev hfold
  convert hrev using 1; funext x; rw [hfold_eq]; simp

/-- Helper: unpack the result of `simProg` (returning `sndWord` if `fstWord = [true]`, else `[]`). -/
def simOut (code arg bud : Word) : Word :=
  match evalLLS (fun _ => false) (decodeProg code) [arg] bud.length with
  | some (out, _, _) => out
  | none => []

/-- `simOut` is `PolyFn`. -/
theorem polyFn_simOut {cF aF bF : Word → Word} (hc : PolyFn cF) (ha : PolyFn aF) (hb : PolyFn bF) :
    PolyFn (fun x => simOut (cF x) (aF x) (bF x)) := by
  have h := polyFn_snd (polyFn_simProg hc ha hb)
  convert h using 1; funext x; unfold simOut
  cases evalLLS (fun _ => false) (decodeProg (cF x)) [aF x] (bF x).length with
  | none => simp [sndWord, unpairWord, parseUnary]
  | some r => rcases r with ⟨out, _, _⟩; simp

/-- Tower-spaced stage lengths starting at `base`: `n₀ = base`, `n_{e+1} = 2 ^ n_e`. -/
def stageLenFrom (base : Nat) : Nat → Nat
  | 0 => base
  | e + 1 => 2 ^ stageLenFrom base e

/-- `stageLenFrom base e` is at least `base`. -/
theorem base_le_stageLenFrom (base e : Nat) : base ≤ stageLenFrom base e := by
  induction e with
  | zero => exact le_refl _
  | succ e ih =>
      simp only [stageLenFrom]
      exact le_trans ih Nat.lt_two_pow_self.le

/-- `stageLenFrom base` is strictly increasing. -/
theorem stageLenFrom_strictMono {base : Nat} :
    ∀ {e₁ e₂ : Nat}, e₁ < e₂ → stageLenFrom base e₁ < stageLenFrom base e₂ := by
  intro e₁ e₂ hlt
  induction hlt with
  | refl => simp only [stageLenFrom]; exact Nat.lt_two_pow_self
  | step _ ih => exact lt_trans ih Nat.lt_two_pow_self

/-- `e + 2 ≤ stageLenFrom base e` whenever `base ≥ 8`. -/
theorem stageIdx_add_two_le (base e : Nat) (hb : 8 ≤ base) : e + 2 ≤ stageLenFrom base e := by
  induction e with
  | zero => simp [stageLenFrom]; omega
  | succ e ih =>
      simp only [stageLenFrom]
      have h1 : stageLenFrom base e < 2 ^ stageLenFrom base e := Nat.lt_two_pow_self
      omega

/-- Arithmetic inequality: `m * e + 1 ≤ 2 ^ m` whenever `8 ≤ m` and `e ≤ m`. -/
private theorem mul_add_one_le_two_pow {m e : Nat} (hm : 8 ≤ m) (he : e ≤ m) :
    m * e + 1 ≤ 2 ^ m := by
  suffices hsq : m * m + 1 ≤ 2 ^ m by nlinarith
  clear he e
  induction m with
  | zero => omega
  | succ n ih =>
      by_cases h8 : 8 ≤ n
      · have := ih h8
        have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
        nlinarith
      · have hn : n = 7 := by omega
        subst hn; decide

/-- Key tower domination: for `base ≥ 8` and `c ≤ e`, `polyBound c (stageLenFrom base e) < 2 ^ stageLenFrom base e`. -/
theorem polyBound_lt_two_pow_stageLenFrom {base : Nat} (hb : 8 ≤ base) (e c : Nat) (hc : c ≤ e) :
    polyBound c (stageLenFrom base e) < 2 ^ stageLenFrom base e := by
  unfold polyBound
  cases e with
  | zero =>
      have hc0 : c = 0 := by omega
      subst hc0; simp only [stageLenFrom, Nat.pow_zero, Nat.add_zero]
      have : 2 ^ 8 ≤ 2 ^ base := Nat.pow_le_pow_right (by omega) hb
      omega
  | succ e =>
      let m := stageLenFrom base e
      have hm : 8 ≤ m := le_trans hb (base_le_stageLenFrom base e)
      have he_le : e + 1 ≤ m := by have := stageIdx_add_two_le base e hb; omega
      have hme : m * (e + 1) + 1 ≤ 2 ^ m := mul_add_one_le_two_pow hm he_le
      have h1 : (2 ^ m) ^ c ≤ 2 ^ (m * (e + 1)) := by
        calc (2 ^ m) ^ c = 2 ^ (m * c) := (Nat.pow_mul 2 m c).symm
          _ ≤ 2 ^ (m * (e + 1)) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left m hc)
      have h2 : c < 2 ^ (m * (e + 1)) := by
        have : e + 1 ≤ m * (e + 1) := Nat.le_mul_of_pos_left _ (by omega)
        exact lt_of_le_of_lt (le_trans hc this) Nat.lt_two_pow_self
      have h3 : 2 ^ (m * (e + 1)) + 2 ^ (m * (e + 1)) = 2 ^ (m * (e + 1) + 1) := by
        rw [Nat.pow_succ]; omega
      have h4 : 2 ^ (m * (e + 1) + 1) ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right (by omega) hme
      simp only [stageLenFrom]; dsimp only [m] at h1 h2 h3 h4; omega

/-- Also `3 * n + 10 < 2 ^ n` for all `n ≥ 8`. -/
theorem linear_lt_two_pow {n : Nat} (hn : 8 ≤ n) : 3 * n + 10 < 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
      by_cases h8 : 8 ≤ k
      · have := ih h8; rw [Nat.pow_succ]; omega
      · have hk : k = 7 := by omega
        subst hk; decide

/-- Unique stage index `e` such that `stageLenFrom base e ≤ n < stageLenFrom base (e + 1)`, or
`none` if `n < base`. -/
def stageIdxOfAux (base n : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, e =>
      if n < stageLenFrom base e then none
      else if n < stageLenFrom base (e + 1) then some e
      else stageIdxOfAux base n fuel (e + 1)

/-- Canonical stage index finder for length `n`. -/
def stageIdxOf (base n : Nat) : Option Nat := stageIdxOfAux base n (n + 1) 0

private theorem stageIdxOfAux_spec (base n : Nat) :
    ∀ (fuel e : Nat), n < stageLenFrom base (e + fuel) →
      (stageIdxOfAux base n fuel e = none → n < stageLenFrom base e) ∧
      (∀ k, stageIdxOfAux base n fuel e = some k →
        stageLenFrom base k ≤ n ∧ n < stageLenFrom base (k + 1)) := by
  intro fuel; induction fuel with
  | zero =>
      intro e hlt; simp only [Nat.add_zero] at hlt
      exact ⟨fun _ => hlt, fun _ h => by simp [stageIdxOfAux] at h⟩
  | succ fuel ih =>
      intro e hlt
      have hlt' : n < stageLenFrom base ((e + 1) + fuel) := by
        simpa [Nat.add_assoc, Nat.add_comm 1 fuel] using hlt
      unfold stageIdxOfAux
      split_ifs with h1 h2
      · exact ⟨fun _ => h1, fun _ h => by cases h⟩
      · exact ⟨fun h => (by cases h), fun k hk => by cases hk; exact ⟨by omega, h2⟩⟩
      · obtain ⟨hnone, hsome⟩ := ih (e + 1) hlt'
        exact ⟨fun h => absurd (hnone h) h2, hsome⟩

/-- Uniqueness of stage index: `stageIdxOf base n = some e` iff
`stageLenFrom base e ≤ n < stageLenFrom base (e + 1)`. -/
theorem stageIdxOf_eq_some_iff {base n e : Nat} (hb : 8 ≤ base) :
    stageIdxOf base n = some e ↔ stageLenFrom base e ≤ n ∧ n < stageLenFrom base (e + 1) := by
  have hlt : n < stageLenFrom base (0 + (n + 1)) := by
    rw [Nat.zero_add]; have := stageIdx_add_two_le base (n + 1) hb; omega
  obtain ⟨hnone, hsome⟩ := stageIdxOfAux_spec base n (n + 1) 0 hlt
  constructor
  · exact hsome e
  · rintro ⟨hlo, hhi⟩
    cases hs : stageIdxOf base n with
    | none =>
        have hlt0 := hnone hs
        have h0e : stageLenFrom base 0 ≤ stageLenFrom base e := by
          cases e with
          | zero => exact le_refl _
          | succ _ => exact le_of_lt (stageLenFrom_strictMono (Nat.zero_lt_succ _))
        omega
    | some k =>
        obtain ⟨hklo, hkhi⟩ := hsome k hs
        by_contra hne
        have hne' : k ≠ e := fun h => hne (by rw [h])
        have hlt_or : k < e ∨ e < k := Nat.lt_or_gt_of_ne hne'
        rcases hlt_or with hke | hek
        · have : stageLenFrom base (k + 1) ≤ stageLenFrom base e := by
            by_cases heq : k + 1 = e
            · rw [heq]
            · exact le_of_lt (stageLenFrom_strictMono (by omega))
          omega
        · have : stageLenFrom base (e + 1) ≤ stageLenFrom base k := by
            by_cases heq : e + 1 = k
            · rw [heq]
            · exact le_of_lt (stageLenFrom_strictMono (by omega))
          omega

/-- `stageIdxOf base n = none` iff `n < base`. -/
theorem stageIdxOf_eq_none_iff {base n : Nat} (hb : 8 ≤ base) :
    stageIdxOf base n = none ↔ n < base := by
  have hlt : n < stageLenFrom base (0 + (n + 1)) := by
    rw [Nat.zero_add]; have := stageIdx_add_two_le base (n + 1) hb; omega
  obtain ⟨hnone, hsome⟩ := stageIdxOfAux_spec base n (n + 1) 0 hlt
  constructor
  · intro h; simpa [stageLenFrom] using hnone h
  · intro hltb
    cases hs : stageIdxOf base n with
    | none => rfl
    | some k =>
        obtain ⟨hklo, _⟩ := hsome k hs
        have := base_le_stageLenFrom base k; omega

/-- Accumulated positive table `stageTable step e` after completing stages `0, ..., e - 1`, where
`step e x_e bud_e tbl` returns the encoded list of new positive words added at stage `e`. -/
def stageTable (base : Nat) (step : Word → Word) : Nat → Word
  | 0 => []
  | e + 1 =>
      let tbl := stageTable base step e
      let xe := List.replicate (stageLenFrom base e) false
      let bud := List.replicate (2 ^ stageLenFrom base e) false
      let added := step (pairWord (natToWord e) (pairWord xe (pairWord bud tbl)))
      encodeWordList (decodeWordList added ++ decodeWordList tbl)

/-- Diagonal language generated by a tower-spaced stage construction `(base, step)`. -/
def diagLang (base : Nat) (step : Word → Word) (x : Word) : Bool :=
  match stageIdxOf base x.length with
  | none => false
  | some e => (decodeWordList (stageTable base step (e + 1))).contains x

/-- Stage isolation: if `step` at every stage `i` only adds words `w` in the stage band
`[stageLenFrom base i, stageLenFrom base (i + 1))`, then for any `w` with `w.length < stageLenFrom base e`,
`diagLang base step w` equals `(decodeWordList (stageTable base step e)).contains w`. -/
theorem diagLang_eq_stageTable_of_lt {base : Nat} (hb : 8 ≤ base) {step : Word → Word}
    (hband : ∀ i tbl w,
      w ∈ decodeWordList (step (pairWord (natToWord i)
        (pairWord (List.replicate (stageLenFrom base i) false)
          (pairWord (List.replicate (2 ^ stageLenFrom base i) false) tbl)))) →
      stageLenFrom base i ≤ w.length ∧ w.length < stageLenFrom base (i + 1))
    {e : Nat} {w : Word} (hw : w.length < stageLenFrom base e) :
    diagLang base step w = (decodeWordList (stageTable base step e)).contains w := by
  have hmem_band : ∀ k q, q ∈ decodeWordList (stageTable base step k) → q.length < stageLenFrom base k := by
    intro k; induction k with
    | zero => intro q hq; simp [stageTable] at hq
    | succ k ih =>
        intro q hq
        simp only [stageTable, decodeWordList_encodeWordList, List.mem_append] at hq
        rcases hq with hnew | hold
        · exact (hband k _ q hnew).2
        · exact lt_trans (ih q hold) (stageLenFrom_strictMono (Nat.lt_succ_self k))
  have hmono : ∀ {a b : Nat} {q : Word}, a ≤ b → q.length < stageLenFrom base a →
      (decodeWordList (stageTable base step b)).contains q =
        (decodeWordList (stageTable base step a)).contains q := by
    intro a b q hab hqa
    induction hab with
    | refl => rfl
    | @step m hm ih =>
        rw [← ih]
        simp only [stageTable, decodeWordList_encodeWordList, List.contains_eq_mem, List.mem_append]
        have hnot : q ∉ decodeWordList (step (pairWord (natToWord m)
            (pairWord (List.replicate (stageLenFrom base m) false)
              (pairWord (List.replicate (2 ^ stageLenFrom base m) false)
                (stageTable base step m))))) := by
          intro hqmem
          have hlo := (hband m _ q hqmem).1
          have ham : stageLenFrom base a ≤ stageLenFrom base m := by
            by_cases h : a = m
            · rw [h]
            · exact le_of_lt (stageLenFrom_strictMono (Nat.lt_of_le_of_ne hm h))
          omega
        simp [hnot]
  unfold diagLang
  cases hs : stageIdxOf base w.length with
  | none =>
      have hltb := (stageIdxOf_eq_none_iff hb).mp hs
      cases hc : (decodeWordList (stageTable base step e)).contains w with
      | false => rfl
      | true =>
          have hmem : w ∈ decodeWordList (stageTable base step e) := List.mem_of_elem_eq_true hc
          have hge : ∀ k q, q ∈ decodeWordList (stageTable base step k) → base ≤ q.length := by
            intro k; induction k with
            | zero => intro q hq; simp [stageTable] at hq
            | succ k ih =>
                intro q hq
                simp only [stageTable, decodeWordList_encodeWordList, List.mem_append] at hq
                rcases hq with hnew | hold
                · exact le_trans (base_le_stageLenFrom base k) (hband k _ q hnew).1
                · exact ih q hold
          have := hge e w hmem; omega
  | some k =>
      obtain ⟨hklo, hkhi⟩ := (stageIdxOf_eq_some_iff hb).mp hs
      have hke : k + 1 ≤ e := by
        by_contra hgt
        have hek : e ≤ k := by omega
        have : stageLenFrom base e ≤ stageLenFrom base k := by
          by_cases h : e = k
          · rw [h]
          · exact le_of_lt (stageLenFrom_strictMono (by omega))
        omega
      exact (hmono hke hkhi).symm

/-- At stage `e`, for any `w` in the stage band `[stageLenFrom base e, stageLenFrom base (e + 1))`,
`diagLang base step w` is determined solely by the newly added words of stage `e`. -/
theorem diagLang_eq_stageAdded {base : Nat} (hb : 8 ≤ base) {step : Word → Word}
    (hband : ∀ i tbl w,
      w ∈ decodeWordList (step (pairWord (natToWord i)
        (pairWord (List.replicate (stageLenFrom base i) false)
          (pairWord (List.replicate (2 ^ stageLenFrom base i) false) tbl)))) →
      stageLenFrom base i ≤ w.length ∧ w.length < stageLenFrom base (i + 1))
    {e : Nat} {w : Word} (hlo : stageLenFrom base e ≤ w.length)
    (hhi : w.length < stageLenFrom base (e + 1)) :
    diagLang base step w =
      (decodeWordList (step (pairWord (natToWord e)
        (pairWord (List.replicate (stageLenFrom base e) false)
          (pairWord (List.replicate (2 ^ stageLenFrom base e) false)
            (stageTable base step e)))))).contains w := by
  have hs : stageIdxOf base w.length = some e := (stageIdxOf_eq_some_iff hb).mpr ⟨hlo, hhi⟩
  unfold diagLang; rw [hs]
  simp only [stageTable, decodeWordList_encodeWordList, List.contains_eq_mem, List.mem_append]
  have hnot : w ∉ decodeWordList (stageTable base step e) := by
    intro hmem
    have hlt : ∀ k q, q ∈ decodeWordList (stageTable base step k) → q.length < stageLenFrom base k := by
      intro k; induction k with
      | zero => intro q hq; simp [stageTable] at hq
      | succ k ih =>
          intro q hq
          simp only [stageTable, decodeWordList_encodeWordList, List.mem_append] at hq
          rcases hq with hnew | hold
          · exact (hband k _ q hnew).2
          · exact lt_trans (ih q hold) (stageLenFrom_strictMono (Nat.lt_succ_self k))
    have := hlt e w hmem; omega
  simp [hnot]

/-- Unified `PolyFn` evaluator for `diagLang` on sufficiently padded inputs `pairWord x pad`,
yielding `InE` in one stroke for every tower-spaced diagonal construction. -/
theorem polyFn_diagLang_padded {base : Nat} (hb : 8 ≤ base) {step : Word → Word}
    (hstep : PolyFn step)
    (hsz : ∃ ca, ∀ i tbl,
      (encodeWordList (decodeWordList (step (pairWord (natToWord i)
        (pairWord (List.replicate (stageLenFrom base i) false)
          (pairWord (List.replicate (2 ^ stageLenFrom base i) false) tbl)))))).length ≤
        polyBound ca (stageLenFrom base i)) :
    ∃ (ca : Nat) (fn : Word → Word), PolyFn fn ∧
      ∀ x pad : Word, 2 ^ x.length ≤ pad.length →
        (x.length + 1) * polyBound ca x.length ≤ pad.length →
        wordToBool (fn (pairWord x pad)) = diagLang base step x := by
  rcases hsz with ⟨ca, hca⟩
  let stInit : Word := pairWord [] (pairWord (List.replicate base false) [])
  let stStep : Word → Bool → Word → Word := fun st _ xp =>
    let x := fstWord xp
    let pad := sndWord xp
    let eW := fstWord st
    let xcur := fstWord (sndWord st)
    let tbl := sndWord (sndWord st)
    if xcur.length ≤ x.length then
      let bud := cappedPow2 xcur pad
      let added := step (pairWord eW (pairWord xcur (pairWord bud tbl)))
      let newTbl := encodeWordList (decodeWordList added ++ decodeWordList tbl)
      if newTbl.length ≤ pad.length then pairWord (succWord eW) (pairWord bud newTbl) else st
    else st
  have hstStep : PolyFn (fun p =>
      stStep (fstWord p) (wordToBool (fstWord (sndWord p))) (sndWord (sndWord p))) := by
    have hst := polyFn_fst polyFn_id
    have hxp := polyFn_snd (polyFn_snd polyFn_id)
    have hx := polyFn_fst hxp
    have hpad := polyFn_snd hxp
    have heW := polyFn_fst hst
    have hxcur := polyFn_fst (polyFn_snd hst)
    have htbl := polyFn_snd (polyFn_snd hst)
    have hbud := polyFn_cappedPow2 hxcur hpad
    have hadded := polyFn_comp hstep (polyFn_pair heW (polyFn_pair hxcur (polyFn_pair hbud htbl)))
    have htbl' := polyFn_wordListAppend hadded htbl
    have hinner := polyFn_ite (polyFn_wordLeLen htbl' hpad)
      (polyFn_pair (polyFn_unary .succW heW) (polyFn_pair hbud htbl')) hst
    have hite := polyFn_ite (polyFn_wordLeLen hxcur hx) hinner hst
    convert hite using 1; funext p; simp [stStep, evalUnaryOp]
  -- Uniform state-component length invariant valid for ALL `xp : Word` (even unpadded!).
  have hinv : ∀ (xp : Word) (bs : Word),
      let st := bs.foldl (fun s b => stStep s b xp) stInit
      (fstWord st).length ≤ bs.length ∧
      (fstWord (sndWord st)).length ≤ max base (max 1 (sndWord xp).length) ∧
      (sndWord (sndWord st)).length ≤ (sndWord xp).length := by
    intro xp bs
    suffices ∀ (k : Nat) (st : Word),
        (fstWord st).length ≤ k →
        (fstWord (sndWord st)).length ≤ max base (max 1 (sndWord xp).length) →
        (sndWord (sndWord st)).length ≤ (sndWord xp).length →
        let st' := bs.foldl (fun s b => stStep s b xp) st
        (fstWord st').length ≤ k + bs.length ∧
        (fstWord (sndWord st')).length ≤ max base (max 1 (sndWord xp).length) ∧
        (sndWord (sndWord st')).length ≤ (sndWord xp).length by
      simpa using this 0 stInit (by simp [stInit]) (by simp [stInit]) (by simp [stInit])
    induction bs with
    | nil => intro k st h1 h2 h3; exact ⟨by simpa using h1, h2, h3⟩
    | cons b bs ih =>
        intro k st h1 h2 h3
        simp only [List.foldl_cons, List.length_cons]
        have hstep_inv :
            (fstWord (stStep st b xp)).length ≤ k + 1 ∧
            (fstWord (sndWord (stStep st b xp))).length ≤ max base (max 1 (sndWord xp).length) ∧
            (sndWord (sndWord (stStep st b xp))).length ≤ (sndWord xp).length := by
          simp only [stStep]
          split_ifs with hc1 hc2
          · simp only [fstWord_pairWord, sndWord_pairWord]
            exact ⟨le_trans (succWord_length_le _) (by omega),
              le_trans (cappedPow2_length_le _ _) (le_max_right _ _), hc2⟩
          · exact ⟨by omega, h2, h3⟩
          · exact ⟨by omega, h2, h3⟩
        have hres := ih (k + 1) (stStep st b xp) hstep_inv.1 hstep_inv.2.1 hstep_inv.2.2
        exact ⟨by omega, hres.2.1, hres.2.2⟩
  have htbl_len : ∀ (e : Nat) (x : Word), (∀ i < e, stageLenFrom base i ≤ x.length) →
      (stageTable base step e).length ≤ e * polyBound ca x.length := by
    intro e; induction e with
    | zero => intro _ _; simp [stageTable]
    | succ e ih =>
        intro x hx
        simp only [stageTable]
        have hlen_app : ∀ a b : List Word,
            (encodeWordList (a ++ b)).length = (encodeWordList a).length + (encodeWordList b).length := by
          intro a; induction a with
          | nil => intro _; simp
          | cons u as ih' => intro b; simp [ih']; omega
        rw [hlen_app]
        have h1 : (encodeWordList (decodeWordList (step _))).length ≤ polyBound ca (stageLenFrom base e) :=
          hca e (stageTable base step e)
        have h2 : polyBound ca (stageLenFrom base e) ≤ polyBound ca x.length :=
          polyBound_mono_n (hx e (Nat.lt_succ_self e))
        have h3 : (encodeWordList (decodeWordList (stageTable base step e))).length ≤
            (stageTable base step e).length := by
          cases e with
          | zero => simp [stageTable]
          | succ m => simp [stageTable]
        have h4 := ih x (fun i hi => hx i (Nat.lt_succ_of_lt hi))
        nlinarith
  have hstep_sim : ∀ (x pad : Word), 2 ^ x.length ≤ pad.length →
      (x.length + 1) * polyBound ca x.length ≤ pad.length →
      ∀ (k : Nat),
        (List.replicate k false).foldl (fun st b => stStep st b (pairWord x pad)) stInit =
          let m := match stageIdxOf base x.length with
            | none => 0
            | some e => min k (e + 1)
          pairWord (natToWord m)
            (pairWord (List.replicate (stageLenFrom base m) false) (stageTable base step m)) := by
    intro x pad hpad hpadTbl k
    induction k with
    | zero =>
        simp only [List.replicate_zero, List.foldl_nil, stInit]
        cases stageIdxOf base x.length <;> simp [natToWord, stageLenFrom, stageTable]
    | succ k ih =>
        rw [List.replicate_succ', List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
        cases hs : stageIdxOf base x.length with
        | none =>
            have hltb := (stageIdxOf_eq_none_iff hb).mp hs
            simp only [stStep, fstWord_pairWord, sndWord_pairWord, List.length_replicate,
              stageLenFrom, show ¬ (base ≤ x.length) by omega, ↓reduceIte]
        | some e =>
            obtain ⟨helo, hehi⟩ := (stageIdxOf_eq_some_iff hb).mp hs
            by_cases hke : k < e + 1
            · have hmin1 : min k (e + 1) = k := Nat.min_eq_left (le_of_lt hke)
              have hmin2 : min (k + 1) (e + 1) = k + 1 := Nat.min_eq_left hke
              have hkle : stageLenFrom base k ≤ x.length := by
                by_cases heq : k = e
                · rw [heq]; exact helo
                · exact le_trans (le_of_lt (stageLenFrom_strictMono (by omega))) helo
              have hpow_le : 2 ^ stageLenFrom base k ≤ pad.length :=
                le_trans (Nat.pow_le_pow_right (by omega) hkle) hpad
              have hcap : cappedPow2 (List.replicate (stageLenFrom base k) false) pad =
                  List.replicate (2 ^ stageLenFrom base k) false := by
                simpa using cappedPow2_eq_replicate (List.replicate (stageLenFrom base k) false) pad
                  (by simpa using hpow_le)
              have htbl_le : (stageTable base step (k + 1)).length ≤ pad.length := by
                have h1 := htbl_len (k + 1) x (fun i hi => by
                  by_cases hie : i = e
                  · rw [hie]; exact helo
                  · exact le_trans (le_of_lt (stageLenFrom_strictMono (by omega))) helo)
                have hk_le_x : k + 1 ≤ x.length + 1 := by
                  have := stageIdx_add_two_le base e hb; omega
                exact le_trans h1 (le_trans (Nat.mul_le_mul_right _ hk_le_x) hpadTbl)
              simp only [hmin1, hmin2, stStep, fstWord_pairWord, sndWord_pairWord,
                List.length_replicate, hkle, ↓reduceIte, hcap, ← natToWord_succ, stageLenFrom]
              have htbl_le' : (encodeWordList
                  (decodeWordList (step (pairWord (natToWord k)
                    (pairWord (List.replicate (stageLenFrom base k) false)
                      (pairWord (List.replicate (2 ^ stageLenFrom base k) false)
                        (stageTable base step k))))) ++
                   decodeWordList (stageTable base step k))).length ≤ pad.length := htbl_le
              simp only [htbl_le', ↓reduceIte, stageTable]
            · have hmin1 : min k (e + 1) = e + 1 := Nat.min_eq_right (by omega)
              have hmin2 : min (k + 1) (e + 1) = e + 1 := Nat.min_eq_right (by omega)
              simp only [hmin1, hmin2, stStep, fstWord_pairWord, sndWord_pairWord,
                List.length_replicate, show ¬ (stageLenFrom base (e + 1) ≤ x.length) by omega, ↓reduceIte]
  have hign : ∀ (bs : Word) (st xp : Word),
      bs.foldl (fun s b => stStep s b xp) st =
        (List.replicate bs.length false).foldl (fun s b => stStep s b xp) st := by
    intro bs; induction bs with
    | nil => intros; rfl
    | cons _ bs ih => intro st xp; simp only [List.length_cons, List.replicate_succ, List.foldl_cons]; exact ih _ xp
  have hfold := polyFn_bitFold (polyFn_fst polyFn_id) (polyFn_const stInit) hstStep
    ⟨2 * base + 20, fun xp k hk => by
      have hst_shape : ∀ (bs : Word),
          let st := bs.foldl (fun s b => stStep s b xp) stInit
          st.length = 2 * (fstWord st).length +
            (2 * (fstWord (sndWord st)).length + (sndWord (sndWord st)).length + 1) + 1 := by
        intro bs
        suffices ∀ (st : Word),
            (∃ a b c, st = pairWord a (pairWord b c)) →
            ∃ a b c, bs.foldl (fun s b => stStep s b xp) st = pairWord a (pairWord b c) by
          obtain ⟨a, b, c, heq⟩ := this stInit ⟨[], List.replicate base false, [], rfl⟩
          simp [heq, pairWord_length]
        induction bs with
        | nil => intro st h; exact h
        | cons b bs ih =>
            intro st h; apply ih
            simp only [stStep]; split_ifs
            · exact ⟨_, _, _, rfl⟩
            · exact h
            · exact h
      have hsh := hst_shape ((fstWord xp).take k)
      obtain ⟨h1, h2, h3⟩ := hinv xp ((fstWord xp).take k)
      have htk : ((fstWord xp).take k).length ≤ xp.length :=
        le_trans (by simp [List.length_take]) (fstWord_length_le xp)
      have hsd : (sndWord xp).length ≤ xp.length := sndWord_length_le xp
      have hpb : 5 * xp.length + 2 * base + 10 ≤ polyBound (2 * base + 20) xp.length := by
        unfold polyBound
        by_cases hx0 : xp.length = 0
        · simp [hx0]
        · have hx1 : 1 ≤ xp.length := by omega
          have hpow : xp.length * 6 ≤ xp.length ^ (2 * base + 20) + 6 := by
            by_cases hx2 : xp.length = 1
            · simp [hx2]
            · have : xp.length ^ 2 ≤ xp.length ^ (2 * base + 20) :=
                Nat.pow_le_pow_right (by omega) (by omega)
              have : 2 ≤ xp.length := by omega
              have h3 : xp.length ^ 3 ≤ xp.length ^ (2 * base + 20) :=
                Nat.pow_le_pow_right (by omega) (by omega)
              have : xp.length ^ 3 = xp.length * xp.length * xp.length := by ring
              nlinarith
          omega
      omega⟩
  have hfin := polyFn_wordListContains (polyFn_snd (polyFn_snd hfold)) (polyFn_fst polyFn_id)
  refine ⟨ca, _, hfin, fun x pad hpad hpadTbl => ?_⟩
  simp only [wordToBool_singleton, fstWord_pairWord]
  rw [hign, hstep_sim x pad hpad hpadTbl x.length]
  simp only [sndWord_pairWord, diagLang]
  cases hs : stageIdxOf base x.length with
  | none => simp [stageTable]
  | some e =>
      obtain ⟨helo, _⟩ := (stageIdxOf_eq_some_iff hb).mp hs
      have he_le : e + 1 ≤ x.length := by have := stageIdx_add_two_le base e hb; omega
      simp [Nat.min_eq_right he_le]

/-- Exponential-bound helper: `(n + 1) * polyBound ca n ≤ 2 ^ ((ca + 4) * n + (ca + 4))`. -/
theorem mul_polyBound_le_expBound (ca n : Nat) :
    (n + 1) * polyBound ca n ≤ 2 ^ ((ca + 4) * n + (ca + 4)) := by
  have h1 : n + 1 ≤ 2 ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ k ih => rw [Nat.pow_succ]; omega
  have h2 : polyBound ca n ≤ 2 ^ ((ca + 2) * n + (ca + 2)) := polyBound_le_expBound ca n
  have h3 := Nat.mul_le_mul h1 h2
  rw [← Nat.pow_add] at h3
  exact le_trans h3 (Nat.pow_le_pow_right (by omega) (by nlinarith))

/-- Every tower-spaced diagonal construction with a `PolyFn` stage transition and polynomially
bounded per-stage table size defines a language in `InE = DTIME(2^{O(n)})`. -/
theorem inE_diagLang {base : Nat} (hb : 8 ≤ base) {step : Word → Word}
    (hstep : PolyFn step)
    (hsz : ∃ ca, ∀ i tbl,
      (encodeWordList (decodeWordList (step (pairWord (natToWord i)
        (pairWord (List.replicate (stageLenFrom base i) false)
          (pairWord (List.replicate (2 ^ stageLenFrom base i) false) tbl)))))).length ≤
        polyBound ca (stageLenFrom base i)) :
    InE (diagLang base step) := by
  obtain ⟨ca, fn, hfn, hspec⟩ := polyFn_diagLang_padded hb hstep hsz
  have hE := inE_of_polyFn_padExp (ca + 4) hfn
  have heq : (fun x => wordToBool (fn (padExpWord (ca + 4) x))) = diagLang base step := by
    funext x
    apply hspec x (List.replicate (2 ^ ((ca + 4) * x.length + (ca + 4))) false)
    · rw [List.length_replicate]; exact Nat.pow_le_pow_right (by omega) (by nlinarith)
    · rw [List.length_replicate]; exact mul_polyBound_le_expBound ca x.length
  simpa [heq] using hE

/-! ## Section 3: Shared Diagonalization Helpers (`simOut`, Stage Selection, Probes & Pigeonhole) -/

/-- Whenever `bud.length` meets the polynomial time bound of `pQ` on `arg`, `simOut` reproduces
`Q arg` exactly. -/
theorem simOut_of_polyFn {pQ : LLSProg} {cQ : Nat} {Q : Word → Word}
    (hevQ : ∀ x, ∃ s, evalLLS (fun _ => false) pQ [x] (polyBound cQ x.length) = some (Q x, s, []))
    (arg bud : Word) (hbud : polyBound cQ arg.length ≤ bud.length) :
    simOut (encodeProg pQ) arg bud = Q arg := by
  obtain ⟨s, hs⟩ := hevQ arg
  have h1 := evalLLS_fuel_mono hbud hs
  simp [simOut, h1]

/-- Unified Gödel stage selector: given any two polynomial-time functions `Q, E` and any threshold
`k₀`, there is a stage index `e ≥ k₀` whose code unpacks to `(encodeProg pQ, encodeProg pE)` and
whose stage length `n = stageLenFrom base e` satisfies `polyBound cQ n < 2 ^ n`,
`(Q (0^n)).length < 2 ^ n`, and `polyBound cE (pairWord (0^n) ans).length < 2 ^ n` for every
answer vector `ans` of length at most `(Q (0^n)).length`. -/
theorem exists_stage_code_pair {base : Nat} (hb : 8 ≤ base) {Q E : Word → Word}
    (hQ : PolyFn Q) (hE : PolyFn E) (k₀ : Nat) :
    ∃ (e : Nat) (pQ pE : LLSProg) (cQ cE : Nat),
      k₀ ≤ e ∧
      fstWord (natToWord e) = pairWord (encodeProg pQ) (encodeProg pE) ∧
      (∀ x, ∃ s, evalLLS (fun _ => false) pQ [x] (polyBound cQ x.length) = some (Q x, s, [])) ∧
      (∀ x, ∃ s, evalLLS (fun _ => false) pE [x] (polyBound cE x.length) = some (E x, s, [])) ∧
      let n := stageLenFrom base e
      let xe := List.replicate n false
      polyBound cQ n < 2 ^ n ∧
      (Q xe).length < 2 ^ n ∧
      ∀ ans : Word, ans.length ≤ (Q xe).length → polyBound cE (pairWord xe ans).length < 2 ^ n := by
  rcases hQ with ⟨pQ, cQ, hofQ, hclQ, hevQ⟩
  rcases hE with ⟨pE, cE, hofE, hclE, hevE⟩
  obtain ⟨cQL, hcQL⟩ := polyFn_length_bound ⟨pQ, cQ, hofQ, hclQ, hevQ⟩
  obtain ⟨cP1, hcP1⟩ := polyBound_add_le 1 1; obtain ⟨cP2, hcP2⟩ := polyBound_add_le cP1 cQL
  obtain ⟨cP3, hcP3⟩ := polyBound_add_le cP2 1
  obtain ⟨cER, hcER⟩ := polyBound_comp_le cE cP3
  obtain ⟨c1, hc1⟩ := polyBound_add_le cQ cQL; obtain ⟨cTot, hcTot⟩ := polyBound_add_le c1 cER
  let c := max cTot k₀
  let e := wordToNat (pairWord (pairWord (encodeProg pQ) (encodeProg pE)) (unary c))
  have he_code : natToWord e = pairWord (pairWord (encodeProg pQ) (encodeProg pE)) (unary c) :=
    natToWord_wordToNat _
  have hc_le_e : c ≤ e := by
    have h1 : (unary c).length ≤ (natToWord e).length := by
      rw [he_code, pairWord_length]; omega
    have h2 := natToWord_length_le e
    simp only [unary_length] at h1; omega
  have hcTot_le : cTot ≤ e := le_trans (le_max_left _ _) hc_le_e
  have hk0_le : k₀ ≤ e := le_trans (le_max_right _ _) hc_le_e
  refine ⟨e, pQ, pE, cQ, cE, hk0_le, by rw [he_code, fstWord_pairWord], hevQ, hevE, ?_⟩
  dsimp only
  let n := stageLenFrom base e
  let xe := List.replicate n false
  have hlt : polyBound cTot n < 2 ^ n := polyBound_lt_two_pow_stageLenFrom hb e cTot hcTot_le
  have hQ_bd : polyBound cQ n ≤ polyBound cTot n := by have := hc1 n; have := hcTot n; omega
  have hQL_bd : polyBound cQL n ≤ polyBound cTot n := by have := hc1 n; have := hcTot n; omega
  have hER_bd : polyBound cER n ≤ polyBound cTot n := by have := hcTot n; omega
  have hQxe : (Q xe).length ≤ polyBound cQL n := by simpa [xe] using hcQL xe
  refine ⟨lt_of_le_of_lt hQ_bd hlt, lt_of_le_of_lt (le_trans hQxe hQL_bd) hlt, fun ans hans => ?_⟩
  have hans_bd : ans.length ≤ polyBound cQL n := le_trans hans hQxe
  have hpair_le : (pairWord xe ans).length ≤ polyBound cP3 n := by
    simp only [pairWord_length, xe, List.length_replicate]
    have := hcP1 n; have := hcP2 n; have := hcP3 n
    have : n ≤ polyBound 1 n := by simp [polyBound]
    have : 1 ≤ polyBound 1 n := by simp [polyBound]
    omega
  exact lt_of_le_of_lt (le_trans (le_trans (polyBound_mono_n hpair_le) (hcER n)) hER_bd) hlt

/-- Distinct probe word `probe x i := pairWord x (0^i)`. -/
def probe (x : Word) (i : Nat) : Word := pairWord x (List.replicate i false)

/-- Exact length of `probe x i`. -/
@[simp] theorem probe_length (x : Word) (i : Nat) : (probe x i).length = 2 * x.length + i + 1 := by
  simp [probe, pairWord_length]

/-- `probe` is injective in both arguments. -/
theorem probe_inj {x₁ x₂ : Word} {i₁ i₂ : Nat} (h : probe x₁ i₁ = probe x₂ i₂) :
    x₁ = x₂ ∧ i₁ = i₂ := by
  obtain ⟨hx, hi⟩ := pairWord_inj h
  exact ⟨hx, by have := congrArg List.length hi; simpa using this⟩

/-- Exponential-padding domination for linear-length probes `|q| ≤ d * |x| + off`. -/
theorem expPad_dominates_linear (ca d off n : Nat) :
    let K := (d + off + 2) * (ca + 4)
    2 ^ (d * n + off) ≤ 2 ^ (K * n + K) ∧
    (d * n + off + 1) * polyBound ca (d * n + off) ≤ 2 ^ (K * n + K) := by
  dsimp only
  let K := (d + off + 2) * (ca + 4)
  have hlin : (ca + 4) * (d * n + off) + (ca + 4) ≤ K * n + K := by
    have h1 : (ca + 4) * (d * n + off) + (ca + 4) =
        d * (ca + 4) * n + (off + 1) * (ca + 4) := by ring
    have h2 : K * n + K = (d + off + 2) * (ca + 4) * n + (d + off + 2) * (ca + 4) := rfl
    have h3 : d * (ca + 4) ≤ (d + off + 2) * (ca + 4) := Nat.mul_le_mul_right _ (by omega)
    have h4 : d * (ca + 4) * n ≤ (d + off + 2) * (ca + 4) * n := Nat.mul_le_mul_right _ h3
    have h5 : (off + 1) * (ca + 4) ≤ (d + off + 2) * (ca + 4) := Nat.mul_le_mul_right _ (by omega)
    omega
  constructor
  · exact Nat.pow_le_pow_right (by omega)
      (le_trans (le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < ca + 4)) (Nat.le_add_right _ _)) hlin)
  · exact le_trans (mul_polyBound_le_expBound ca (d * n + off))
      (Nat.pow_le_pow_right (by omega) hlin)

/-- Linear-scan missing probe finder: scans `i = 0, ..., boundW.length - 1` and returns the first
`probe x i` not in `decodeWordList qx` (or `[]` if all appear). -/
def findMissingProbe (x boundW qx : Word) : Word :=
  sndWord (boundW.foldl (fun st _ =>
    let idx := fstWord st; let found := sndWord st
    let cand := pairWord x idx
    if found.isEmpty && !(decodeWordList qx).contains cand then
      pairWord (false :: idx) cand
    else pairWord (false :: idx) found) (pairWord [] []))

/-- `findMissingProbe` is `PolyFn`. -/
theorem polyFn_findMissingProbe {xF bF qF : Word → Word}
    (hx : PolyFn xF) (hb : PolyFn bF) (hq : PolyFn qF) :
    PolyFn (fun u => findMissingProbe (xF u) (bF u) (qF u)) := by
  obtain ⟨cx, hcx⟩ := polyFn_length_bound hx
  obtain ⟨cb, hcb⟩ := polyFn_length_bound hb
  obtain ⟨c1, hc1⟩ := polyBound_add_le cx cx; obtain ⟨c2, hc2⟩ := polyBound_add_le c1 cb
  obtain ⟨c3, hc3⟩ := polyBound_add_le c2 cb; obtain ⟨c4, hc4⟩ := polyBound_add_le c3 cb
  obtain ⟨c5, hc5⟩ := polyBound_add_le c4 10
  let stepP : Word → Bool → Word → Word := fun st _ u =>
    let idx := fstWord st; let found := sndWord st
    let cand := pairWord (xF u) idx
    if found.isEmpty && !(decodeWordList (qF u)).contains cand then
      pairWord (false :: idx) cand
    else pairWord (false :: idx) found
  have hstepP : PolyFn (fun p => stepP (fstWord p) (wordToBool (fstWord (sndWord p))) (sndWord (sndWord p))) := by
    have hst := polyFn_fst polyFn_id
    have hu := polyFn_snd (polyFn_snd polyFn_id)
    have hidx := polyFn_fst hst; have hfound := polyFn_snd hst
    have hcand := polyFn_pair (polyFn_comp hx hu) hidx
    have hcond := polyFn_boolAnd (polyFn_unary .isNil hfound)
      (polyFn_boolNot (polyFn_wordListContains (polyFn_comp hq hu) hcand))
    have h := polyFn_ite hcond (polyFn_pair (polyFn_consBit false hidx) hcand)
      (polyFn_pair (polyFn_consBit false hidx) hfound)
    convert h using 1; funext p; simp [stepP, evalUnaryOp]
  have hinv : ∀ (u : Word) (bs : Word),
      let st := bs.foldl (fun s b => stepP s b u) (pairWord [] [])
      (∃ idx found, st = pairWord idx found ∧ idx.length = bs.length ∧
        found.length ≤ 2 * (xF u).length + bs.length + 1) := by
    intro u bs
    suffices ∀ (k : Nat) (idx found : Word), idx.length = k →
        found.length ≤ 2 * (xF u).length + k + 1 →
        ∃ idx' found', bs.foldl (fun s b => stepP s b u) (pairWord idx found) = pairWord idx' found' ∧
          idx'.length = k + bs.length ∧ found'.length ≤ 2 * (xF u).length + (k + bs.length) + 1 by
      simpa using this 0 [] [] rfl (by simp)
    induction bs with
    | nil => intro k idx found h1 h2; exact ⟨idx, found, rfl, by simpa using h1, by simpa using h2⟩
    | cons _ bs ih =>
        intro k idx found h1 h2
        simp only [List.foldl_cons, stepP, fstWord_pairWord, sndWord_pairWord]
        split_ifs
        · obtain ⟨i', f', heq, hi', hf'⟩ := ih (k + 1) (false :: idx) (pairWord (xF u) idx)
            (by simp [h1]) (by rw [pairWord_length, h1]; omega)
          exact ⟨i', f', heq, by simp; omega, by simp; omega⟩
        · obtain ⟨i', f', heq, hi', hf'⟩ := ih (k + 1) (false :: idx) found
            (by simp [h1]) (by omega)
          exact ⟨i', f', heq, by simp; omega, by simp only [List.length_cons]; omega⟩
  have hfold := polyFn_bitFold hb (polyFn_const (pairWord [] [])) hstepP ⟨c5, fun u k _ => by
    obtain ⟨idx, found, heq, hi, hf⟩ := hinv u ((bF u).take k)
    rw [heq, pairWord_length]
    have htk : ((bF u).take k).length ≤ polyBound cb u.length := by
      simp only [List.length_take]; exact le_trans (Nat.min_le_right _ _) (hcb u)
    have := hcx u; have := hc1 u.length; have := hc2 u.length; have := hc3 u.length
    have := hc4 u.length; have := hc5 u.length
    have : 10 ≤ polyBound 10 u.length := by simp [polyBound]
    omega⟩
  exact polyFn_snd hfold

/-- Specification of `findMissingProbe`: either empty (only if every `probe x i` for `i < |boundW|`
lies in `decodeWordList qx`), or equal to some `probe x j` (`j < |boundW|`) absent from `decodeWordList qx`. -/
theorem findMissingProbe_spec (x boundW qx : Word) :
    (findMissingProbe x boundW qx = [] →
      ∀ j < boundW.length, probe x j ∈ decodeWordList qx) ∧
    (findMissingProbe x boundW qx ≠ [] →
      ∃ j < boundW.length, findMissingProbe x boundW qx = probe x j ∧
        probe x j ∉ decodeWordList qx) := by
  let stepF : Word → Bool → Word := fun st _ =>
    let idx := fstWord st; let found := sndWord st; let cand := pairWord x idx
    if found.isEmpty && !(decodeWordList qx).contains cand then pairWord (false :: idx) cand
    else pairWord (false :: idx) found
  suffices hgen : ∀ (bs : Word) (k : Nat) (found : Word),
      (found = [] ∨ ∃ j < k, found = probe x j ∧ probe x j ∉ decodeWordList qx) →
      let st := bs.foldl stepF (pairWord (List.replicate k false) found)
      fstWord st = List.replicate (k + bs.length) false ∧
      (sndWord st = [] → found = [] ∧ ∀ j, k ≤ j → j < k + bs.length → probe x j ∈ decodeWordList qx) ∧
      (sndWord st ≠ [] → ∃ j < k + bs.length, sndWord st = probe x j ∧ probe x j ∉ decodeWordList qx) by
    have h0 := hgen boundW 0 [] (Or.inl rfl)
    refine ⟨fun hnil j hj => (h0.2.1 hnil).2 j (Nat.zero_le _) (by simpa using hj),
            fun hne => by
              obtain ⟨j, hj, hfeq, hnm⟩ := h0.2.2 hne
              exact ⟨j, by simpa using hj, hfeq, hnm⟩⟩
  intro bs; induction bs with
  | nil =>
      intro k found hf
      simp only [List.foldl_nil, fstWord_pairWord, sndWord_pairWord, List.length_nil, Nat.add_zero]
      refine ⟨by simp, fun h => ⟨h, fun j h1 h2 => by omega⟩, fun hne => ?_⟩
      rcases hf with rfl | h
      · exact absurd rfl hne
      · exact h
  | cons _ bs ih =>
      intro k found hf
      simp only [List.foldl_cons, stepF, fstWord_pairWord, sndWord_pairWord, List.length_cons]
      have hrep : false :: List.replicate k false = List.replicate (k + 1) false := rfl
      rw [hrep]
      split_ifs with hcond
      · simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hcond
        have hnotmem : probe x k ∉ decodeWordList qx := by
          intro hmem
          have he : (decodeWordList qx).contains (probe x k) = true := List.elem_eq_true_of_mem hmem
          have h2 : (decodeWordList qx).contains (probe x k) = false := hcond.2
          rw [he] at h2; cases h2
        have ih1 := ih (k + 1) (probe x k) (Or.inr ⟨k, Nat.lt_succ_self k, rfl, hnotmem⟩)
        have hadd : k + 1 + bs.length = k + (bs.length + 1) := by omega
        rw [hadd] at ih1
        refine ⟨ih1.1, fun hnil => absurd (ih1.2.1 hnil).1 (pairWord_ne_nil _ _), ih1.2.2⟩
      · have ih1 := ih (k + 1) found (by
          rcases hf with rfl | ⟨j, hj, hfeq, hnm⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨j, by omega, hfeq, hnm⟩)
        have hadd : k + 1 + bs.length = k + (bs.length + 1) := by omega
        rw [hadd] at ih1
        refine ⟨ih1.1, fun hnil => ?_, ih1.2.2⟩
        obtain ⟨hf0, hall⟩ := ih1.2.1 hnil
        refine ⟨hf0, fun j hlo hhi => ?_⟩
        by_cases hjk : j = k
        · subst hjk
          simp only [hf0, List.isEmpty_nil, Bool.true_and, Bool.not_eq_true',
            Bool.not_eq_false] at hcond
          exact List.mem_of_elem_eq_true hcond
        · exact hall j (by omega) hhi

/-- Pigeonhole corollary: whenever `(decodeWordList qx).length < boundW.length`,
`findMissingProbe x boundW qx` succeeds and returns some `probe x j ∉ decodeWordList qx`. -/
theorem findMissingProbe_of_lt {x boundW qx : Word}
    (hlt : (decodeWordList qx).length < boundW.length) :
    ∃ j < boundW.length, findMissingProbe x boundW qx = probe x j ∧
      probe x j ∉ decodeWordList qx := by
  obtain ⟨hempty, hnonempty⟩ := findMissingProbe_spec x boundW qx
  apply hnonempty
  intro hnil
  have hall := hempty hnil
  have hnodup : ∀ m : Nat, ((List.range m).map (probe x)).Nodup := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨ih, by simp, fun a ha b hb => ?_⟩
        rw [List.mem_map] at ha; obtain ⟨i, hi, rfl⟩ := ha
        rw [List.mem_singleton] at hb; subst hb
        intro heq; have := (probe_inj heq).2; have := List.mem_range.mp hi; omega
  have hnodup' := hnodup boundW.length
  have hsub : ∀ w ∈ (List.range boundW.length).map (probe x), w ∈ decodeWordList qx := by
    intro w hw; rw [List.mem_map] at hw
    obtain ⟨j, hj, rfl⟩ := hw; exact hall j (List.mem_range.mp hj)
  have hle : ((List.range boundW.length).map (probe x)).length ≤ (decodeWordList qx).length := by
    clear hall hnil hempty hnonempty hlt hnodup
    generalize hxs : (List.range boundW.length).map (probe x) = xs at hnodup' hsub
    clear hxs
    induction xs generalizing qx with
    | nil => simp
    | cons a as ih =>
        rw [List.nodup_cons] at hnodup'
        have ha : a ∈ decodeWordList qx := hsub a (List.mem_cons_self ..)
        have hlen_er : ((decodeWordList qx).erase a).length + 1 = (decodeWordList qx).length := by
          have := List.length_erase_of_mem ha
          have hpos : 0 < (decodeWordList qx).length := List.length_pos_of_mem ha
          omega
        have hsub' : ∀ w ∈ as, w ∈ (decodeWordList qx).erase a := by
          intro w hw
          have hne : w ≠ a := fun h => hnodup'.1 (h ▸ hw)
          exact (List.mem_erase_of_ne hne).mpr (hsub w (List.mem_cons_of_mem a hw))
        have hih := ih hnodup'.2 (qx := encodeWordList ((decodeWordList qx).erase a))
          (by simpa using hsub')
        simp only [decodeWordList_encodeWordList] at hih
        simp; omega
  simp only [List.length_map, List.length_range] at hle; omega

/-! ## Section 4: Separation 1 — `1-tt ⊈ pos` (Hence `m ⊊ 1-tt`, `1-tt ⊈ ctt, dtt, pos`, `pos ⊊ tt`) -/

/-- Stage transition for Separation 1: runs candidate `(Q_e, E_e)` on `x_e` against `tbl`,
setting `A(x_e) := E_e(x_e, (Q_e x_e).map A_below)`. Monotonicity of `E_e` prevents `Aᶜ ≤_{pos}^p A`. -/
def stepSep1 (arg : Word) : Word :=
  let eW := fstWord arg
  let xe := fstWord (sndWord arg)
  let bud := fstWord (sndWord (sndWord arg))
  let tbl := sndWord (sndWord (sndWord arg))
  let pQ := fstWord (fstWord eW)
  let pE := sndWord (fstWord eW)
  let qx := simOut pQ xe bud
  let ans := (decodeWordList qx).map (fun q => (decodeWordList tbl).contains q)
  let out := simOut pE (pairWord xe ans) bud
  if wordToBool out then encodeWordList [xe] else []

/-- `stepSep1` is `PolyFn`. -/
theorem polyFn_stepSep1 : PolyFn stepSep1 := by
  have heW := polyFn_fst polyFn_id
  have hxe := polyFn_fst (polyFn_snd polyFn_id)
  have hbud := polyFn_fst (polyFn_snd (polyFn_snd polyFn_id))
  have htbl := polyFn_snd (polyFn_snd (polyFn_snd polyFn_id))
  have hpQ := polyFn_fst (polyFn_fst heW)
  have hpE := polyFn_snd (polyFn_fst heW)
  have hqx := polyFn_simOut hpQ hxe hbud
  have hans := polyFn_evalTable htbl hqx
  have hout := polyFn_simOut hpE (polyFn_pair hxe hans) hbud
  have h := polyFn_ite hout (polyFn_pair hxe (polyFn_const [])) (polyFn_const [])
  convert h using 1; funext arg; simp [stepSep1, encodeWordList]

/-- Diagonal language `A` in `E` witnessing `Aᶜ ≤_{1-tt}^p A` and `Aᶜ ≰_{pos}^p A`. -/
def sep1Lang : Lang := diagLang 8 stepSep1

/-- Flagship Separation 1a: `sep1Lang` and `complLang sep1Lang` lie in `InE`, with
`Red1TT (complLang sep1Lang) sep1Lang` and `¬ RedPosTT (complLang sep1Lang) sep1Lang`. -/
theorem sep_1tt_not_pos_in_E :
    ∃ A : Lang, InE A ∧ InE (complLang A) ∧ Red1TT (complLang A) A ∧ ¬ RedPosTT (complLang A) A := by
  have hband : ∀ i tbl w,
      w ∈ decodeWordList (stepSep1 (pairWord (natToWord i)
        (pairWord (List.replicate (stageLenFrom 8 i) false)
          (pairWord (List.replicate (2 ^ stageLenFrom 8 i) false) tbl)))) →
      stageLenFrom 8 i ≤ w.length ∧ w.length < stageLenFrom 8 (i + 1) := by
    intro i tbl w hw
    simp only [stepSep1, fstWord_pairWord, sndWord_pairWord] at hw
    split_ifs at hw
    · simp only [decodeWordList_encodeWordList, List.mem_singleton] at hw
      subst hw; simp only [List.length_replicate, stageLenFrom]
      exact ⟨le_refl _, Nat.lt_two_pow_self⟩
    · simp at hw
  have hA_inE : InE sep1Lang := by
    refine inE_diagLang (le_refl 8) polyFn_stepSep1 ⟨2, fun i tbl => ?_⟩
    simp only [stepSep1, fstWord_pairWord, sndWord_pairWord]
    split_ifs
    · rw [decodeWordList_encodeWordList]
      simp only [encodeWordList_cons, encodeWordList_nil, pairWord_length, List.length_replicate,
        List.length_nil, polyBound]
      have h8 : 8 ≤ stageLenFrom 8 i := base_le_stageLenFrom 8 i
      have hsq : stageLenFrom 8 i ^ 2 = stageLenFrom 8 i * stageLenFrom 8 i := by ring
      nlinarith
    · simp [polyBound]
  refine ⟨sep1Lang, hA_inE, inE_compl hA_inE, red1TT_compl_self sep1Lang, ?_⟩
  rintro ⟨Q, E, hQ, hE, hmono, hred⟩
  obtain ⟨e, pQ, pE, cQ, cE, _, hcode, hevQ, hevE, hQbd, hQlen, hEbd⟩ :=
    exists_stage_code_pair (base := 8) (le_refl 8) hQ hE 0
  let n := stageLenFrom 8 e
  let xe := List.replicate n false
  let bud := List.replicate (2 ^ n) false
  let tbl := stageTable 8 stepSep1 e
  have hsimQ : simOut (encodeProg pQ) xe bud = Q xe :=
    simOut_of_polyFn hevQ xe bud (by simpa [xe, bud] using le_of_lt hQbd)
  let ans0 := (decodeWordList (Q xe)).map (fun q => (decodeWordList tbl).contains q)
  have hsimE : simOut (encodeProg pE) (pairWord xe ans0) bud = E (pairWord xe ans0) :=
    simOut_of_polyFn hevE (pairWord xe ans0) bud (by
      have hans_le : ans0.length ≤ (Q xe).length := by simp [ans0, decodeWordList_length_le]
      have hbd := le_of_lt (hEbd ans0 hans_le)
      simpa only [bud, List.length_replicate] using hbd)
  have hq_lt : ∀ q ∈ decodeWordList (Q xe), q.length < stageLenFrom 8 (e + 1) := fun q hq =>
    lt_trans (decodeWordList_mem_length_lt hq) hQlen
  have hstep_eq : stepSep1 (pairWord (natToWord e) (pairWord xe (pairWord bud tbl))) =
      if wordToBool (E (pairWord xe ans0)) then encodeWordList [xe] else [] := by
    simp only [stepSep1, fstWord_pairWord, sndWord_pairWord, hcode, hsimQ]
    change (if wordToBool (simOut (encodeProg pE) (pairWord xe ans0) bud) then _ else _) = _
    rw [hsimE]
  have hAxe : sep1Lang xe = wordToBool (E (pairWord xe ans0)) := by
    have h1 := diagLang_eq_stageAdded (base := 8) (le_refl 8) hband (e := e) (w := xe)
      (by simp [xe, n]) (by simp [xe, n, stageLenFrom]; exact Nat.lt_two_pow_self)
    change sep1Lang xe = _ at h1
    rw [h1, hstep_eq]
    cases wordToBool (E (pairWord xe ans0)) with
    | false => simp
    | true => simp only [↓reduceIte]; rw [decodeWordList_encodeWordList]; simp
  have hred_xe := hred xe
  simp only [complLang, hAxe] at hred_xe
  cases hout : wordToBool (E (pairWord xe ans0)) with
  | false =>
      -- When `out = false`, `stepSep1` adds `[]`, so `sep1Lang` equals `tbl.contains` on all queries!
      have hmap_eq : (decodeWordList (Q xe)).map sep1Lang = ans0 := by
        apply List.map_congr_left; intro q hq
        by_cases hlt : q.length < stageLenFrom 8 e
        · exact diagLang_eq_stageTable_of_lt (le_refl 8) hband hlt
        · have h1 := diagLang_eq_stageAdded (base := 8) (le_refl 8) hband (e := e) (w := q)
            (by omega) (hq_lt q hq)
          change sep1Lang q = _ at h1
          rw [h1, hstep_eq, hout]; simp only [Bool.false_eq_true, ↓reduceIte, decodeWordList_nil]
          have hnot_tbl : (decodeWordList tbl).contains q = false := by
            cases hc : (decodeWordList tbl).contains q with
            | false => rfl
            | true =>
                have hlt_t : ∀ k w, w ∈ decodeWordList (stageTable 8 stepSep1 k) → w.length < stageLenFrom 8 k := by
                  intro k; induction k with
                  | zero => intro w hw; simp [stageTable] at hw
                  | succ k ih =>
                      intro w hw
                      simp only [stageTable, decodeWordList_encodeWordList, List.mem_append] at hw
                      rcases hw with hnew | hold
                      · exact (hband k _ w hnew).2
                      · exact lt_trans (ih w hold) (stageLenFrom_strictMono (Nat.lt_succ_self k))
                have := hlt_t e q (List.mem_of_elem_eq_true hc); omega
          exact hnot_tbl.symm
      rw [hmap_eq, hout] at hred_xe; cases hred_xe
  | true =>
      -- When `out = true`, `tbl.contains q = true → sep1Lang q = true` on all queries, so monotonicity forces `true`!
      have hle : BitwiseLe ans0 ((decodeWordList (Q xe)).map sep1Lang) := by
        apply bitwiseLe_map; intro q hq htrue
        have hlt_t : ∀ k w, w ∈ decodeWordList (stageTable 8 stepSep1 k) → w.length < stageLenFrom 8 k := by
          intro k; induction k with
          | zero => intro w hw; simp [stageTable] at hw
          | succ k ih =>
              intro w hw
              simp only [stageTable, decodeWordList_encodeWordList, List.mem_append] at hw
              rcases hw with hnew | hold
              · exact (hband k _ w hnew).2
              · exact lt_trans (ih w hold) (stageLenFrom_strictMono (Nat.lt_succ_self k))
        have hqlt : q.length < stageLenFrom 8 e := hlt_t e q (List.mem_of_elem_eq_true htrue)
        have h1 := diagLang_eq_stageTable_of_lt (le_refl 8) hband hqlt
        change sep1Lang q = _ at h1; rw [h1]; exact htrue
      have hEtrue := hmono xe ans0 _ hle hout
      rw [hEtrue, hout] at hred_xe; cases hred_xe

/-- Flagship Separation 1b: `≤_m^p ⊊ ≤_{1-tt}^p` unconditionally in `E`. -/
theorem sep_m_strict_1tt_in_E :
    ∃ A B : Lang, InE A ∧ InE B ∧ Red1TT A B ∧ ¬ RedM A B := by
  obtain ⟨A, hA, hAc, h1tt, hnpos⟩ := sep_1tt_not_pos_in_E
  exact ⟨complLang A, A, hAc, hA, h1tt, fun hm => hnpos (redCTT_to_redPosTT (redM_to_redCTT hm))⟩

/-! ## Section 5: Separation 2 — `ctt` and `dtt` Are Incomparable in `E` (and Strictly Above `m`) -/

/-- Stage transition for Separation 2: places positive bits only on `{x_e ++ [false], x_e ++ [true]}`
to defeat the `e`-th `RedDTT` query generator on `A(x) = B(x ++ [false]) && B(x ++ [true])`. -/
def stepSep2 (arg : Word) : Word :=
  let eW := fstWord arg
  let xe := fstWord (sndWord arg)
  let bud := fstWord (sndWord (sndWord arg))
  let tbl := sndWord (sndWord (sndWord arg))
  let pQ := fstWord (fstWord eW)
  let qx := simOut pQ xe bud
  let w0 := xe ++ [false]
  let w1 := xe ++ [true]
  if (decodeWordList qx).contains w0 then encodeWordList [w0]
  else if (decodeWordList qx).contains w1 then encodeWordList [w1]
  else
    let ans := (decodeWordList qx).map (fun q => (decodeWordList tbl).contains q)
    if ans.any id then [] else encodeWordList [w0, w1]

/-- `stepSep2` is `PolyFn`. -/
theorem polyFn_stepSep2 : PolyFn stepSep2 := by
  have heW := polyFn_fst polyFn_id
  have hxe := polyFn_fst (polyFn_snd polyFn_id)
  have hbud := polyFn_fst (polyFn_snd (polyFn_snd polyFn_id))
  have htbl := polyFn_snd (polyFn_snd (polyFn_snd polyFn_id))
  have hpQ := polyFn_fst (polyFn_fst heW)
  have hqx := polyFn_simOut hpQ hxe hbud
  have hw0 := polyFn_append hxe (polyFn_const [false])
  have hw1 := polyFn_append hxe (polyFn_const [true])
  have hans := polyFn_evalTable htbl hqx
  have hany := polyFn_comp polyFn_bitsAny hans
  have hpair01 := polyFn_pair hw0 (polyFn_pair hw1 (polyFn_const []))
  have hbr3 := polyFn_ite hany (polyFn_const []) hpair01
  have hbr2 := polyFn_ite (polyFn_wordListContains hqx hw1) (polyFn_pair hw1 (polyFn_const [])) hbr3
  have hbr1 := polyFn_ite (polyFn_wordListContains hqx hw0) (polyFn_pair hw0 (polyFn_const [])) hbr2
  convert hbr1 using 1; funext arg; simp [stepSep2, encodeWordList]

/-- Base language `B` in `E` for Separation 2. -/
def sep2Base : Lang := diagLang 8 stepSep2

/-- Conjunctive target `A(x) = B(x ++ [false]) && B(x ++ [true])`. -/
def sep2Conj : Lang := fun x => sep2Base (x ++ [false]) && sep2Base (x ++ [true])

/-- Flagship Separation 2: `≤_{ctt}^p` and `≤_{dtt}^p` are incomparable in `E` and strictly above `≤_m^p`. -/
theorem sep_ctt_dtt_incomparable_in_E :
    ∃ A₁ B₁ A₂ B₂ : Lang,
      InE A₁ ∧ InE B₁ ∧ InE A₂ ∧ InE B₂ ∧
      RedCTT A₁ B₁ ∧ ¬ RedDTT A₁ B₁ ∧ ¬ RedM A₁ B₁ ∧
      RedDTT A₂ B₂ ∧ ¬ RedCTT A₂ B₂ ∧ ¬ RedM A₂ B₂ := by
  have hband : ∀ i tbl w,
      w ∈ decodeWordList (stepSep2 (pairWord (natToWord i)
        (pairWord (List.replicate (stageLenFrom 8 i) false)
          (pairWord (List.replicate (2 ^ stageLenFrom 8 i) false) tbl)))) →
      stageLenFrom 8 i ≤ w.length ∧ w.length < stageLenFrom 8 (i + 1) := by
    intro i tbl w hw
    have h8 : 8 ≤ stageLenFrom 8 i := base_le_stageLenFrom 8 i
    have hlt := linear_lt_two_pow h8
    simp only [stepSep2, fstWord_pairWord, sndWord_pairWord] at hw
    split_ifs at hw
    · simp only [decodeWordList_encodeWordList, List.mem_singleton] at hw
      subst hw; simp only [List.length_append, List.length_replicate, List.length_singleton, stageLenFrom]; omega
    · simp only [decodeWordList_encodeWordList, List.mem_singleton] at hw
      subst hw; simp only [List.length_append, List.length_replicate, List.length_singleton, stageLenFrom]; omega
    · simp at hw
    · simp only [decodeWordList_encodeWordList, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;>
        (simp only [List.length_append, List.length_replicate, List.length_singleton, stageLenFrom]; omega)
  have hsz : ∃ ca, ∀ i tbl,
      (encodeWordList (decodeWordList (stepSep2 (pairWord (natToWord i)
        (pairWord (List.replicate (stageLenFrom 8 i) false)
          (pairWord (List.replicate (2 ^ stageLenFrom 8 i) false) tbl)))))).length ≤
        polyBound ca (stageLenFrom 8 i) := by
    refine ⟨3, fun i tbl => ?_⟩
    have h8 : 8 ≤ stageLenFrom 8 i := base_le_stageLenFrom 8 i
    have hsq : stageLenFrom 8 i * stageLenFrom 8 i ≥ 64 := by nlinarith
    have hcb : stageLenFrom 8 i ^ 3 = stageLenFrom 8 i * stageLenFrom 8 i * stageLenFrom 8 i := by ring
    simp only [stepSep2, fstWord_pairWord, sndWord_pairWord]
    split_ifs
    · rw [decodeWordList_encodeWordList]
      simp only [encodeWordList_cons, encodeWordList_nil, pairWord_length, List.length_append,
        List.length_replicate, List.length_singleton, List.length_nil, polyBound]; nlinarith
    · rw [decodeWordList_encodeWordList]
      simp only [encodeWordList_cons, encodeWordList_nil, pairWord_length, List.length_append,
        List.length_replicate, List.length_singleton, List.length_nil, polyBound]; nlinarith
    · simp [polyBound]
    · rw [decodeWordList_encodeWordList]
      simp only [encodeWordList_cons, encodeWordList_nil, pairWord_length, List.length_append,
        List.length_replicate, List.length_singleton, List.length_nil, polyBound]; nlinarith
  have hB_inE : InE sep2Base := inE_diagLang (le_refl 8) polyFn_stepSep2 hsz
  have hA_inE : InE sep2Conj := by
    obtain ⟨ca, fn, hfn, hspec⟩ := polyFn_diagLang_padded (le_refl 8) polyFn_stepSep2 hsz
    let K := (1 + 1 + 2) * (ca + 4)
    let comb : Word → Word := fun p =>
      [wordToBool (fn (pairWord (fstWord p ++ [false]) (sndWord p))) &&
       wordToBool (fn (pairWord (fstWord p ++ [true]) (sndWord p)))]
    have hcomb : PolyFn comb :=
      polyFn_boolAnd
        (polyFn_comp hfn (polyFn_pair (polyFn_append (polyFn_fst polyFn_id) (polyFn_const [false]))
          (polyFn_snd polyFn_id)))
        (polyFn_comp hfn (polyFn_pair (polyFn_append (polyFn_fst polyFn_id) (polyFn_const [true]))
          (polyFn_snd polyFn_id)))
    have hE := inE_of_polyFn_padExp K hcomb
    have heq : (fun x => wordToBool (comb (padExpWord K x))) = sep2Conj := by
      funext x
      obtain ⟨hd1, hd2⟩ := expPad_dominates_linear ca 1 1 x.length
      simp only [comb, padExpWord, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton, sep2Conj]
      have hl0 : (x ++ [false]).length = 1 * x.length + 1 := by simp
      have hl1 : (x ++ [true]).length = 1 * x.length + 1 := by simp
      have h0 := hspec (x ++ [false]) (List.replicate (2 ^ (K * x.length + K)) false)
        (by rw [List.length_replicate, hl0]; exact hd1)
        (by rw [List.length_replicate, hl0]; exact hd2)
      have h1 := hspec (x ++ [true]) (List.replicate (2 ^ (K * x.length + K)) false)
        (by rw [List.length_replicate, hl1]; exact hd1)
        (by rw [List.length_replicate, hl1]; exact hd2)
      rw [h0, h1]; rfl
    rw [heq] at hE; exact hE
  have hctt : RedCTT sep2Conj sep2Base := by
    have hQ : PolyFn (fun x => encodeWordList [x ++ [false], x ++ [true]]) := by
      have h := polyFn_pair (polyFn_append polyFn_id (polyFn_const [false]))
        (polyFn_pair (polyFn_append polyFn_id (polyFn_const [true])) (polyFn_const []))
      simpa [encodeWordList] using h
    exact ⟨fun x => encodeWordList [x ++ [false], x ++ [true]], hQ,
      fun x => by rw [decodeWordList_encodeWordList]; simp [sep2Conj]⟩
  have hndtt : ¬ RedDTT sep2Conj sep2Base := by
    rintro ⟨Q, hQ, hred⟩
    obtain ⟨e, pQ, _, cQ, _, _, hcode, hevQ, _, hQbd, hQlen, _⟩ :=
      exists_stage_code_pair (base := 8) (le_refl 8) hQ polyFn_id 0
    let n := stageLenFrom 8 e
    let xe := List.replicate n false
    let bud := List.replicate (2 ^ n) false
    let tbl := stageTable 8 stepSep2 e
    let w0 := xe ++ [false]
    let w1 := xe ++ [true]
    have h8 : 8 ≤ n := base_le_stageLenFrom 8 e
    have hlt2 := linear_lt_two_pow h8
    have hsimQ : simOut (encodeProg pQ) xe bud = Q xe :=
      simOut_of_polyFn hevQ xe bud (by simpa [xe, bud] using le_of_lt hQbd)
    have hBw : ∀ w : Word, stageLenFrom 8 e ≤ w.length → w.length < stageLenFrom 8 (e + 1) →
        sep2Base w = (decodeWordList (stepSep2 (pairWord (natToWord e) (pairWord xe (pairWord bud tbl))))).contains w :=
      fun w hlo hhi => diagLang_eq_stageAdded (le_refl 8) hband hlo hhi
    have hw0_lo : stageLenFrom 8 e ≤ w0.length := by simp [w0, xe, n]
    have hw0_hi : w0.length < stageLenFrom 8 (e + 1) := by
      dsimp only [n] at hlt2; simp [w0, xe, n, stageLenFrom]; omega
    have hw1_lo : stageLenFrom 8 e ≤ w1.length := by simp [w1, xe, n]
    have hw1_hi : w1.length < stageLenFrom 8 (e + 1) := by
      dsimp only [n] at hlt2; simp [w1, xe, n, stageLenFrom]; omega
    have hstep_eq : stepSep2 (pairWord (natToWord e) (pairWord xe (pairWord bud tbl))) =
        if (decodeWordList (Q xe)).contains w0 then encodeWordList [w0]
        else if (decodeWordList (Q xe)).contains w1 then encodeWordList [w1]
        else if ((decodeWordList (Q xe)).map (fun q => (decodeWordList tbl).contains q)).any id
          then [] else encodeWordList [w0, w1] := by
      simp only [stepSep2, fstWord_pairWord, sndWord_pairWord, hcode, hsimQ, w0, w1]
    have hne01 : w0 ≠ w1 := by intro h; have := List.append_cancel_left h; cases this
    have hred_xe := hred xe
    simp only [sep2Conj] at hred_xe
    by_cases hc0 : (decodeWordList (Q xe)).contains w0 = true
    · have hB0 : sep2Base w0 = true := by
        rw [hBw w0 hw0_lo hw0_hi, hstep_eq]; simp only [hc0, ↓reduceIte]
        rw [decodeWordList_encodeWordList]; simp
      have hB1 : sep2Base w1 = false := by
        rw [hBw w1 hw1_lo hw1_hi, hstep_eq]; simp only [hc0, ↓reduceIte]
        rw [decodeWordList_encodeWordList]; simp [hne01.symm]
      have hany : (decodeWordList (Q xe)).any sep2Base = true :=
        List.any_eq_true.mpr ⟨w0, List.mem_of_elem_eq_true hc0, hB0⟩
      rw [hB0, hB1, hany] at hred_xe; cases hred_xe
    · by_cases hc1 : (decodeWordList (Q xe)).contains w1 = true
      · have hB0 : sep2Base w0 = false := by
          rw [hBw w0 hw0_lo hw0_hi, hstep_eq]
          simp only [Bool.eq_false_iff.mpr hc0, hc1, Bool.false_eq_true, ↓reduceIte]
          rw [decodeWordList_encodeWordList]; simp [hne01]
        have hB1 : sep2Base w1 = true := by
          rw [hBw w1 hw1_lo hw1_hi, hstep_eq]
          simp only [Bool.eq_false_iff.mpr hc0, hc1, Bool.false_eq_true, ↓reduceIte]
          rw [decodeWordList_encodeWordList]; simp
        have hany : (decodeWordList (Q xe)).any sep2Base = true :=
          List.any_eq_true.mpr ⟨w1, List.mem_of_elem_eq_true hc1, hB1⟩
        rw [hB0, hB1, hany] at hred_xe; cases hred_xe
      · -- Neither `w0` nor `w1` is queried, so every query `q ∈ decodeWordList (Q xe)` agrees with `tbl`!
        have hq_agree : ∀ q ∈ decodeWordList (Q xe), sep2Base q = (decodeWordList tbl).contains q := by
          intro q hq
          have hq_lt : q.length < stageLenFrom 8 (e + 1) := lt_trans (decodeWordList_mem_length_lt hq) hQlen
          by_cases hlt : q.length < stageLenFrom 8 e
          · exact diagLang_eq_stageTable_of_lt (le_refl 8) hband hlt
          · have hnot0 : q ≠ w0 := fun h => hc0 (by subst h; exact List.elem_eq_true_of_mem hq)
            have hnot1 : q ≠ w1 := fun h => hc1 (by subst h; exact List.elem_eq_true_of_mem hq)
            have hBq : sep2Base q = false := by
              rw [hBw q (by omega) hq_lt, hstep_eq]
              simp only [Bool.eq_false_iff.mpr hc0, Bool.eq_false_iff.mpr hc1, Bool.false_eq_true, ↓reduceIte]
              split_ifs
              · simp
              · rw [decodeWordList_encodeWordList]; simp [hnot0, hnot1]
            have hnot_t : (decodeWordList tbl).contains q = false := by
              cases ht : (decodeWordList tbl).contains q with
              | false => rfl
              | true =>
                  have hlt_t : ∀ k w, w ∈ decodeWordList (stageTable 8 stepSep2 k) → w.length < stageLenFrom 8 k := by
                    intro k; induction k with
                    | zero => intro w hw; simp [stageTable] at hw
                    | succ k ih =>
                        intro w hw
                        simp only [stageTable, decodeWordList_encodeWordList, List.mem_append] at hw
                        rcases hw with hnew | hold
                        · exact (hband k _ w hnew).2
                        · exact lt_trans (ih w hold) (stageLenFrom_strictMono (Nat.lt_succ_self k))
                  have := hlt_t e q (List.mem_of_elem_eq_true ht); omega
            rw [hBq, hnot_t]
        have hany_eq : (decodeWordList (Q xe)).any sep2Base =
            ((decodeWordList (Q xe)).map (fun q => (decodeWordList tbl).contains q)).any id := by
          rw [List.any_map]
          have hany_congr : ∀ (l : List Word) (f g : Word → Bool),
              (∀ w ∈ l, f w = g w) → l.any f = l.any g := by
            intro l; induction l with
            | nil => intros; rfl
            | cons a as ih =>
                intro f g h; simp only [List.any_cons, h a (List.mem_cons_self ..)]
                congr 1; exact ih f g (fun b hb => h b (List.mem_cons_of_mem a hb))
          exact hany_congr _ _ _ (fun q hq => hq_agree q hq)
        rw [hany_eq] at hred_xe
        cases ha : ((decodeWordList (Q xe)).map (fun q => (decodeWordList tbl).contains q)).any id with
        | true =>
            have hB0 : sep2Base w0 = false := by
              rw [hBw w0 hw0_lo hw0_hi, hstep_eq]
              simp only [Bool.eq_false_iff.mpr hc0, Bool.eq_false_iff.mpr hc1, ha, Bool.false_eq_true, ↓reduceIte]
              simp
            rw [hB0, ha] at hred_xe; cases hred_xe
        | false =>
            have hB0 : sep2Base w0 = true := by
              rw [hBw w0 hw0_lo hw0_hi, hstep_eq]
              simp only [Bool.eq_false_iff.mpr hc0, Bool.eq_false_iff.mpr hc1, ha, Bool.false_eq_true, ↓reduceIte]
              rw [decodeWordList_encodeWordList]; simp
            have hB1 : sep2Base w1 = true := by
              rw [hBw w1 hw1_lo hw1_hi, hstep_eq]
              simp only [Bool.eq_false_iff.mpr hc0, Bool.eq_false_iff.mpr hc1, ha, Bool.false_eq_true, ↓reduceIte]
              rw [decodeWordList_encodeWordList]; simp
            rw [hB0, hB1, ha] at hred_xe; cases hred_xe
  have hnm1 : ¬ RedM sep2Conj sep2Base := fun hm => hndtt (redM_to_redDTT hm)
  have hdtt2 : RedDTT (complLang sep2Conj) (complLang sep2Base) := redCTT_iff_redDTT_compl.mp hctt
  have hnctt2 : ¬ RedCTT (complLang sep2Conj) (complLang sep2Base) :=
    fun h => hndtt (by simpa using redCTT_iff_redDTT_compl.mp h)
  have hnm2 : ¬ RedM (complLang sep2Conj) (complLang sep2Base) := fun hm => hnctt2 (redM_to_redCTT hm)
  exact ⟨sep2Conj, sep2Base, complLang sep2Conj, complLang sep2Base,
    hA_inE, hB_inE, inE_compl hA_inE, inE_compl hB_inE, hctt, hndtt, hnm1, hdtt2, hnctt2, hnm2⟩

/-! ## Section 6: Separation 3 — Strict Infinite `k-tt ⊊ (k+1)-tt` Hierarchy in `E` -/

/-- `PolyFn` computing `bitsXor` (XOR parity of a bit vector). -/
theorem polyFn_bitsXor : PolyFn (fun v => [v.foldl xor false]) := by
  have hstep : PolyFn (fun p => [xor (wordToBool (fstWord p)) (wordToBool (fstWord (sndWord p)))]) :=
    polyFn_boolXor (polyFn_fst polyFn_id) (polyFn_fst (polyFn_snd polyFn_id))
  have hfold_eq : ∀ (bs : Word) (a : Bool),
      bs.foldl (fun acc b => [xor (wordToBool acc) b]) [a] = [bs.foldl xor a] := by
    intro bs; induction bs with
    | nil => intro _; rfl
    | cons b bs ih => intro a; simp only [List.foldl_cons, wordToBool_singleton]; exact ih (xor a b)
  have hfold := polyFn_bitFold polyFn_id (polyFn_const [false]) hstep ⟨1, fun x k _ => by
    rw [hfold_eq]; simp [polyBound]⟩
  convert hfold using 1; funext v; exact (hfold_eq v false).symm

/-- `PolyFn` generating the list `[probe x 0, probe x 1, ..., probe x (m - 1)]` for `m = boundW.length`. -/
theorem polyFn_probeList {xF bF : Word → Word} (hx : PolyFn xF) (hb : PolyFn bF) :
    PolyFn (fun u => encodeWordList ((List.range (bF u).length).map (probe (xF u)))) := by
  obtain ⟨cx, hcx⟩ := polyFn_length_bound hx
  obtain ⟨cb, hcb⟩ := polyFn_length_bound hb
  obtain ⟨c1, hc1⟩ := polyBound_add_le cx cx; obtain ⟨c2, hc2⟩ := polyBound_add_le c1 c1
  obtain ⟨c3, hc3⟩ := polyBound_add_le c2 cb; obtain ⟨c4, hc4⟩ := polyBound_add_le c3 cb
  obtain ⟨c5, hc5⟩ := polyBound_add_le c4 6
  obtain ⟨c6, hc6⟩ := polyBound_mul_le cb c5
  obtain ⟨c7, hc7⟩ := polyBound_add_le cb cb; obtain ⟨c8, hc8⟩ := polyBound_add_le c7 c6
  obtain ⟨c9, hc9⟩ := polyBound_add_le c8 4
  let stepL : Word → Bool → Word → Word := fun st _ u =>
    let idx := fstWord st; let acc := sndWord st
    pairWord (false :: idx) (pairWord (pairWord (xF u) idx) acc)
  have hstepL : PolyFn (fun p => stepL (fstWord p) (wordToBool (fstWord (sndWord p))) (sndWord (sndWord p))) := by
    have hst := polyFn_fst polyFn_id; have hu := polyFn_snd (polyFn_snd polyFn_id)
    have hidx := polyFn_fst hst; have hacc := polyFn_snd hst
    have h := polyFn_pair (polyFn_consBit false hidx)
      (polyFn_pair (polyFn_pair (polyFn_comp hx hu) hidx) hacc)
    convert h using 1
  have hsim : ∀ (u : Word) (bs : Word) (k : Nat) (acc : List Word),
      bs.foldl (fun s b => stepL s b u) (pairWord (List.replicate k false) (encodeWordList acc)) =
        pairWord (List.replicate (k + bs.length) false)
          (encodeWordList (((List.range bs.length).map (fun i => probe (xF u) (k + i))).reverse ++ acc)) := by
    intro u bs; induction bs with
    | nil => intro k acc; simp
    | cons _ bs ih =>
        intro k acc
        simp only [List.foldl_cons, stepL, fstWord_pairWord, sndWord_pairWord, List.length_cons]
        have hrep : false :: List.replicate k false = List.replicate (k + 1) false := rfl
        have hacc : pairWord (pairWord (xF u) (List.replicate k false)) (encodeWordList acc) =
            encodeWordList (probe (xF u) k :: acc) := rfl
        rw [hrep, hacc, ih (k + 1) (probe (xF u) k :: acc)]
        have h1 : k + 1 + bs.length = k + (bs.length + 1) := by omega
        rw [h1]; congr 2
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons,
          List.append_assoc, List.singleton_append]
        simp only [Nat.add_zero]; congr 2; apply List.map_congr_left
        intro i _; simp only [Function.comp_apply]; congr 1; omega
  have hlen_range : ∀ (x : Word) (m : Nat),
      (encodeWordList ((List.range m).map (probe x))).length ≤ m * (4 * x.length + 2 * m + 4) := by
    intro x m; induction m with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ, List.map_append, List.map_singleton]
        have happ : ∀ a b : List Word,
            (encodeWordList (a ++ b)).length = (encodeWordList a).length + (encodeWordList b).length := by
          intro a; induction a with
          | nil => intro _; simp
          | cons w ws ih' => intro b; simp [ih']; omega
        rw [happ]; simp only [encodeWordList_cons, encodeWordList_nil, pairWord_length, probe_length,
          List.length_nil]
        nlinarith
  have hlen_rev : ∀ ws : List Word, (encodeWordList ws.reverse).length = (encodeWordList ws).length := by
    intro ws; induction ws with
    | nil => rfl
    | cons w ws ih =>
        have happ : ∀ a b : List Word,
            (encodeWordList (a ++ b)).length = (encodeWordList a).length + (encodeWordList b).length := by
          intro a; induction a with
          | nil => intro _; simp
          | cons u us ih' => intro b; simp [ih']; omega
        simp [List.reverse_cons, happ, ih]; omega
  have hfold := polyFn_bitFold hb (polyFn_const (pairWord [] [])) hstepL ⟨c9, fun u k _ => by
    have hs := hsim u ((bF u).take k) 0 []
    simp only [encodeWordList_nil, List.replicate_zero, Nat.zero_add, List.append_nil] at hs
    rw [hs, pairWord_length, List.length_replicate, hlen_rev]
    have htk : ((bF u).take k).length ≤ polyBound cb u.length := by
      simp only [List.length_take]; exact le_trans (Nat.min_le_right _ _) (hcb u)
    have h1 := hlen_range (xF u) ((bF u).take k).length
    have h2 : 4 * (xF u).length + 2 * ((bF u).take k).length + 4 ≤ polyBound c5 u.length := by
      have := hcx u; have := hc1 u.length; have := hc2 u.length; have := hc3 u.length
      have := hc4 u.length; have := hc5 u.length; have : 6 ≤ polyBound 6 u.length := by simp [polyBound]
      omega
    have h3 : ((bF u).take k).length * (4 * (xF u).length + 2 * ((bF u).take k).length + 4) ≤
        polyBound c6 u.length := le_trans (Nat.mul_le_mul htk h2) (hc6 u.length)
    have := hc7 u.length; have := hc8 u.length; have := hc9 u.length
    have : 4 ≤ polyBound 4 u.length := by simp [polyBound]
    have h4 : (encodeWordList ((List.range ((bF u).take k).length).map (fun i => probe (xF u) i))).length ≤
        polyBound c6 u.length := le_trans h1 h3
    omega⟩
  have hrev := polyFn_wordListReverse (polyFn_snd hfold)
  convert hrev using 1; funext u
  have hs := hsim u (bF u) 0 []
  simp only [encodeWordList_nil, List.replicate_zero, Nat.zero_add, List.append_nil] at hs
  rw [hs, sndWord_pairWord, decodeWordList_encodeWordList, List.reverse_reverse]

/-- Stage transition for Separation 3 (`k-tt ⊊ (k+1)-tt`): finds a probe `probe x_e j` (`j ≤ k`)
unqueried by `Q_e(x_e)` and sets its membership to flip `E_e(x_e, (Q_e x_e).map B_below)`. -/
def stepSep3 (k : Nat) (arg : Word) : Word :=
  let eW := fstWord arg
  let xe := fstWord (sndWord arg)
  let bud := fstWord (sndWord (sndWord arg))
  let tbl := sndWord (sndWord (sndWord arg))
  let pQ := fstWord (fstWord eW)
  let pE := sndWord (fstWord eW)
  let qx := simOut pQ xe bud
  let ans := (decodeWordList qx).map (fun q => (decodeWordList tbl).contains q)
  let out := simOut pE (pairWord xe ans) bud
  let miss := findMissingProbe xe (List.replicate (k + 1) false) qx
  if wordToBool out || miss.isEmpty then [] else encodeWordList [miss]

/-- `stepSep3 k` is `PolyFn`. -/
theorem polyFn_stepSep3 (k : Nat) : PolyFn (stepSep3 k) := by
  have heW := polyFn_fst polyFn_id
  have hxe := polyFn_fst (polyFn_snd polyFn_id)
  have hbud := polyFn_fst (polyFn_snd (polyFn_snd polyFn_id))
  have htbl := polyFn_snd (polyFn_snd (polyFn_snd polyFn_id))
  have hpQ := polyFn_fst (polyFn_fst heW); have hpE := polyFn_snd (polyFn_fst heW)
  have hqx := polyFn_simOut hpQ hxe hbud
  have hans := polyFn_evalTable htbl hqx
  have hout := polyFn_simOut hpE (polyFn_pair hxe hans) hbud
  have hmiss := polyFn_findMissingProbe hxe (polyFn_const (List.replicate (k + 1) false)) hqx
  have hcond := polyFn_boolOr hout (polyFn_unary .isNil hmiss)
  have h := polyFn_ite hcond (polyFn_const []) (polyFn_pair hmiss (polyFn_const []))
  convert h using 1; funext arg; simp [stepSep3, encodeWordList, evalUnaryOp]

/-- Base language `B_k` in `E` for Separation 3. -/
def sep3Base (k : Nat) : Lang := diagLang (k + 8) (stepSep3 k)

/-- `(k+1)`-XOR language `A_k(x) = XOR_{i=0}^k B_k(probe x i)`. -/
def sep3Xor (k : Nat) : Lang :=
  fun x => ((List.range (k + 1)).map (fun i => sep3Base k (probe x i))).foldl xor false

/-- Concrete witness properties for Separation 3 (`sep3Xor k`, `sep3Base k`), including a padded
`PolyFn` evaluator for `sep3Base k` usable by downstream sharpness theorems. -/
theorem sep3_witness_in_E (k : Nat) (hk : 1 ≤ k) :
    InE (sep3Xor k) ∧ InE (sep3Base k) ∧
    RedKTT (k + 1) (sep3Xor k) (sep3Base k) ∧ ¬ RedKTT k (sep3Xor k) (sep3Base k) ∧
    ∃ ca fn, PolyFn fn ∧
      ∀ x pad : Word, 2 ^ x.length ≤ pad.length →
        (x.length + 1) * polyBound ca x.length ≤ pad.length →
        wordToBool (fn (pairWord x pad)) = sep3Base k x := by
  have hb8 : 8 ≤ k + 8 := by omega
  have hband : ∀ i tbl w,
      w ∈ decodeWordList (stepSep3 k (pairWord (natToWord i)
        (pairWord (List.replicate (stageLenFrom (k + 8) i) false)
          (pairWord (List.replicate (2 ^ stageLenFrom (k + 8) i) false) tbl)))) →
      stageLenFrom (k + 8) i ≤ w.length ∧ w.length < stageLenFrom (k + 8) (i + 1) := by
    intro i tbl w hw
    have hni : k + 8 ≤ stageLenFrom (k + 8) i := base_le_stageLenFrom (k + 8) i
    have hlt := linear_lt_two_pow (by omega : 8 ≤ stageLenFrom (k + 8) i)
    simp only [stepSep3, fstWord_pairWord, sndWord_pairWord] at hw
    split_ifs at hw with hc
    · simp at hw
    · simp only [Bool.or_eq_true, List.isEmpty_iff, not_or] at hc
      obtain ⟨j, hj, hjeq, _⟩ := (findMissingProbe_spec _ _ _).2 hc.2
      simp only [List.length_replicate] at hj
      simp only [decodeWordList_encodeWordList, List.mem_singleton] at hw
      rw [hw, hjeq, probe_length, List.length_replicate, stageLenFrom]; omega
  have hsz : ∃ ca, ∀ i tbl,
      (encodeWordList (decodeWordList (stepSep3 k (pairWord (natToWord i)
        (pairWord (List.replicate (stageLenFrom (k + 8) i) false)
          (pairWord (List.replicate (2 ^ stageLenFrom (k + 8) i) false) tbl)))))).length ≤
        polyBound ca (stageLenFrom (k + 8) i) := by
    refine ⟨3, fun i tbl => ?_⟩
    have hni : k + 8 ≤ stageLenFrom (k + 8) i := base_le_stageLenFrom (k + 8) i
    have hsq : stageLenFrom (k + 8) i * stageLenFrom (k + 8) i ≥ 64 := by nlinarith
    have hcb : stageLenFrom (k + 8) i ^ 3 =
        stageLenFrom (k + 8) i * stageLenFrom (k + 8) i * stageLenFrom (k + 8) i := by ring
    simp only [stepSep3, fstWord_pairWord, sndWord_pairWord]
    split_ifs with hc
    · simp [polyBound]
    · simp only [Bool.or_eq_true, List.isEmpty_iff, not_or] at hc
      obtain ⟨j, hj, hjeq, _⟩ := (findMissingProbe_spec _ _ _).2 hc.2
      simp only [List.length_replicate] at hj
      rw [decodeWordList_encodeWordList]
      simp only [encodeWordList_cons, encodeWordList_nil,
        pairWord_length, hjeq, probe_length, List.length_replicate, List.length_nil, polyBound]
      nlinarith
  have hB_inE : InE (sep3Base k) := inE_diagLang hb8 (polyFn_stepSep3 k) hsz
  have hA_inE : InE (sep3Xor k) := by
    obtain ⟨ca, fn, hfn, hspec⟩ := polyFn_diagLang_padded hb8 (polyFn_stepSep3 k) hsz
    let K := (2 + (k + 1) + 2) * (ca + 4)
    have hps := polyFn_probeList (polyFn_fst polyFn_id) (polyFn_const (List.replicate (k + 1) false))
    let xorStep : Word → Word → Word → Word := fun acc q xp =>
      [xor (wordToBool acc) (wordToBool (fn (pairWord q (sndWord xp))))]
    have hxorStep : PolyFn (fun p => xorStep (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
      polyFn_boolXor (polyFn_fst polyFn_id)
        (polyFn_comp hfn (polyFn_pair (polyFn_fst (polyFn_snd polyFn_id))
          (polyFn_snd (polyFn_snd (polyFn_snd polyFn_id)))))
    have hfold_eq : ∀ (qs : List Word) (pad : Word) (a : Bool),
        qs.foldl (fun acc q => [xor (wordToBool acc) (wordToBool (fn (pairWord q pad)))]) [a] =
          [(qs.map (fun q => wordToBool (fn (pairWord q pad)))).foldl xor a] := by
      intro qs; induction qs with
      | nil => intro _ _; rfl
      | cons q qs ih =>
          intro pad a; simp only [List.foldl_cons, List.map_cons, wordToBool_singleton]; exact ih pad _
    have hfold := polyFn_wordListFold hps (polyFn_const [false]) hxorStep ⟨1, fun xp m _ => by
      simp only [decodeWordList_encodeWordList, List.length_replicate]
      have heq := hfold_eq (((List.range (k + 1)).map (probe (fstWord xp))).take m) (sndWord xp) false
      change ((((List.range (k + 1)).map (probe (fstWord xp))).take m).foldl
        (fun acc q => [xor (wordToBool acc) (wordToBool (fn (pairWord q (sndWord xp))))]) [false]).length ≤ _
      rw [heq]; simp [polyBound]⟩
    have hE := inE_of_polyFn_padExp K hfold
    have heq : (fun x => wordToBool ((decodeWordList (encodeWordList
        ((List.range (List.replicate (k + 1) false).length).map (probe (fstWord (padExpWord K x)))))).foldl
          (fun acc q => xorStep acc q (padExpWord K x)) [false])) = sep3Xor k := by
      funext x
      obtain ⟨hd1, hd2⟩ := expPad_dominates_linear ca 2 (k + 1) x.length
      simp only [padExpWord, fstWord_pairWord, List.length_replicate,
        decodeWordList_encodeWordList, sep3Xor]
      have hf := hfold_eq ((List.range (k + 1)).map (probe x))
        (List.replicate (2 ^ (K * x.length + K)) false) false
      have hlhs : ((List.range (k + 1)).map (probe x)).foldl
          (fun acc q => xorStep acc q (pairWord x (List.replicate (2 ^ (K * x.length + K)) false))) [false] =
          [((List.range (k + 1)).map (probe x) |>.map (fun q =>
            wordToBool (fn (pairWord q (List.replicate (2 ^ (K * x.length + K)) false))))).foldl xor false] := by
        simpa only [xorStep, sndWord_pairWord] using hf
      rw [hlhs, wordToBool_singleton, List.map_map]
      congr 1; apply List.map_congr_left; intro i hi
      have hilt : i < k + 1 := List.mem_range.mp hi
      have hplen : (probe x i).length ≤ 2 * x.length + (k + 1) := by simp; omega
      exact hspec (probe x i) _
        (by rw [List.length_replicate]; exact le_trans (Nat.pow_le_pow_right (by omega) hplen) hd1)
        (by rw [List.length_replicate]
            exact le_trans (Nat.mul_le_mul (by omega) (polyBound_mono_n hplen)) hd2)
    rw [heq] at hE; exact hE
  have hk1 : RedKTT (k + 1) (sep3Xor k) (sep3Base k) := by
    have hQ : PolyFn (fun x => encodeWordList ((List.range (k + 1)).map (probe x))) := by
      simpa using polyFn_probeList polyFn_id (polyFn_const (List.replicate (k + 1) false))
    exact ⟨fun x => encodeWordList ((List.range (k + 1)).map (probe x)),
      fun p => [(sndWord p).foldl xor false], hQ,
      polyFn_comp polyFn_bitsXor (polyFn_snd polyFn_id),
      fun x => by simp [decodeWordList_encodeWordList],
      fun x => by simp [sep3Xor, decodeWordList_encodeWordList, List.map_map, Function.comp_def]⟩
  have hnk : ¬ RedKTT k (sep3Xor k) (sep3Base k) := by
    rintro ⟨Q, E, hQ, hE, hqlen, hred⟩
    obtain ⟨e, pQ, pE, cQ, cE, _, hcode, hevQ, hevE, hQbd, hQlen, hEbd⟩ :=
      exists_stage_code_pair (base := k + 8) hb8 hQ hE 0
    let n := stageLenFrom (k + 8) e
    let xe := List.replicate n false
    let bud := List.replicate (2 ^ n) false
    let tbl := stageTable (k + 8) (stepSep3 k) e
    have hni : k + 8 ≤ n := base_le_stageLenFrom (k + 8) e
    have hlt2 := linear_lt_two_pow (by omega : 8 ≤ n)
    have hsimQ : simOut (encodeProg pQ) xe bud = Q xe :=
      simOut_of_polyFn hevQ xe bud (by simpa [xe, bud] using le_of_lt hQbd)
    let ans0 := (decodeWordList (Q xe)).map (fun q => (decodeWordList tbl).contains q)
    have hsimE : simOut (encodeProg pE) (pairWord xe ans0) bud = E (pairWord xe ans0) :=
      simOut_of_polyFn hevE (pairWord xe ans0) bud (by
        have : ans0.length ≤ (Q xe).length := by simp [ans0, decodeWordList_length_le]
        have hbd := le_of_lt (hEbd ans0 this)
        simpa only [bud, List.length_replicate] using hbd)
    obtain ⟨j, hj, hmiss_eq, hj_not_in⟩ :=
      findMissingProbe_of_lt (x := xe) (boundW := List.replicate (k + 1) false) (qx := Q xe)
        (by simp; exact Nat.lt_succ_of_le (hqlen xe))
    simp only [List.length_replicate] at hj
    have hmiss_ne : (findMissingProbe xe (List.replicate (k + 1) false) (Q xe)).isEmpty = false := by
      rw [hmiss_eq]; simp [probe, pairWord, unary]
    have hstep_eq : stepSep3 k (pairWord (natToWord e) (pairWord xe (pairWord bud tbl))) =
        if wordToBool (E (pairWord xe ans0)) then [] else encodeWordList [probe xe j] := by
      simp only [stepSep3, fstWord_pairWord, sndWord_pairWord, hcode, hsimQ]
      change (if wordToBool (simOut (encodeProg pE) (pairWord xe ans0) bud) ||
          (findMissingProbe xe (List.replicate (k + 1) false) (Q xe)).isEmpty
        then [] else encodeWordList [findMissingProbe xe (List.replicate (k + 1) false) (Q xe)]) = _
      rw [hsimE, hmiss_ne, hmiss_eq, Bool.or_false]
    -- Every query `q ∈ decodeWordList (Q xe)` is `≠ probe xe j`, so `sep3Base k q = tbl.contains q`!
    have hmap_eq : (decodeWordList (Q xe)).map (sep3Base k) = ans0 := by
      apply List.map_congr_left; intro q hq
      have hq_lt : q.length < stageLenFrom (k + 8) (e + 1) := lt_trans (decodeWordList_mem_length_lt hq) hQlen
      by_cases hlt : q.length < stageLenFrom (k + 8) e
      · exact diagLang_eq_stageTable_of_lt hb8 hband hlt
      · have hne : q ≠ probe xe j := fun h => hj_not_in (h ▸ hq)
        have hBq : sep3Base k q = false := by
          have h1 := diagLang_eq_stageAdded hb8 hband (e := e) (w := q) (by omega) hq_lt
          change sep3Base k q = _ at h1
          rw [h1, hstep_eq]
          split_ifs
          · simp
          · rw [decodeWordList_encodeWordList]; simp [hne]
        have hnot_t : (decodeWordList tbl).contains q = false := by
          cases ht : (decodeWordList tbl).contains q with
          | false => rfl
          | true =>
              have hlt_t : ∀ m w, w ∈ decodeWordList (stageTable (k + 8) (stepSep3 k) m) →
                  w.length < stageLenFrom (k + 8) m := by
                intro m; induction m with
                | zero => intro w hw; simp [stageTable] at hw
                | succ m ih =>
                    intro w hw
                    simp only [stageTable, decodeWordList_encodeWordList, List.mem_append] at hw
                    rcases hw with hnew | hold
                    · exact (hband m _ w hnew).2
                    · exact lt_trans (ih w hold) (stageLenFrom_strictMono (Nat.lt_succ_self m))
              have := hlt_t e q (List.mem_of_elem_eq_true ht); omega
        rw [hBq, hnot_t]
    -- Evaluate `sep3Base k (probe xe i)` for all `i < k + 1`: only `i = j` can be `true`!
    have hBi : ∀ i < k + 1, sep3Base k (probe xe i) =
        (decide (i = j) && !wordToBool (E (pairWord xe ans0))) := by
      intro i hi
      have h1 := diagLang_eq_stageAdded hb8 hband (e := e) (w := probe xe i)
        (by simp [xe, n]; omega) (by dsimp only [n] at hlt2 hni; simp [xe, n, stageLenFrom]; omega)
      change sep3Base k (probe xe i) = _ at h1
      rw [h1, hstep_eq]
      cases wordToBool (E (pairWord xe ans0)) with
      | true => simp
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [decodeWordList_encodeWordList]
          by_cases hij : i = j
          · subst hij; simp
          · have hne : probe xe i ≠ probe xe j := fun h => hij (probe_inj h).2
            simp [hij, hne]
    -- XOR of a single bit at index `j < k + 1` equals `!wordToBool (E (pairWord xe ans0))`!
    have hxor_single : ∀ (m : Nat) (b : Bool), j < m →
        ((List.range m).map (fun i => decide (i = j) && b)).foldl xor false = b := by
      intro m b; induction m with
      | zero => intro h; omega
      | succ m ih =>
          intro hjm
          rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
            List.foldl_nil]
          by_cases hjm' : j = m
          · subst hjm'
            have hall0 : ∀ xs : List Bool, (∀ c ∈ xs, c = false) → xs.foldl xor false = false := by
              intro xs; induction xs with
              | nil => intro _; rfl
              | cons c cs ih' =>
                  intro hc
                  have hc0 := hc c (List.mem_cons_self ..)
                  subst hc0; simp only [List.foldl_cons, Bool.false_xor]
                  exact ih' (fun d hd => hc d (List.mem_cons_of_mem _ hd))
            have hleft : ((List.range j).map (fun i => decide (i = j) && b)).foldl xor false = false := by
              apply hall0; intro c hc; rw [List.mem_map] at hc
              obtain ⟨i, hi, rfl⟩ := hc; have := List.mem_range.mp hi
              simp [show i ≠ j by omega]
            rw [hleft]; simp
          · have hltm : j < m := by omega
            rw [ih hltm]; simp [show m ≠ j by omega]
    have hAxe : sep3Xor k xe = !wordToBool (E (pairWord xe ans0)) := by
      unfold sep3Xor
      have hcongr : (List.range (k + 1)).map (fun i => sep3Base k (probe xe i)) =
          (List.range (k + 1)).map (fun i => decide (i = j) && !wordToBool (E (pairWord xe ans0))) := by
        apply List.map_congr_left; intro i hi; exact hBi i (List.mem_range.mp hi)
      rw [hcongr]; exact hxor_single (k + 1) _ hj
    have hred_xe := hred xe
    rw [hAxe, hmap_eq] at hred_xe
    cases h : wordToBool (E (pairWord xe ans0)) <;> (rw [h] at hred_xe; cases hred_xe)
  exact ⟨hA_inE, hB_inE, hk1, hnk, polyFn_diagLang_padded hb8 (polyFn_stepSep3 k) hsz⟩

/-- Flagship Separation 3: for every `k ≥ 1`, `≤_{k-tt}^p ⊊ ≤_{(k+1)-tt}^p` unconditionally in `E`. -/
theorem sep_ktt_strict_succ_in_E (k : Nat) (hk : 1 ≤ k) :
    ∃ A B : Lang, InE A ∧ InE B ∧ RedKTT (k + 1) A B ∧ ¬ RedKTT k A B := by
  obtain ⟨hA, hB, hk1, hnk, _⟩ := sep3_witness_in_E k hk
  exact ⟨sep3Xor k, sep3Base k, hA, hB, hk1, hnk⟩

/-! ## Section 7: Separation 4 — `btt ⊊ tt` (and `dtt, ctt, pos ⊈ btt`) in `E` -/

/-- Stage transition for Separation 4: scans `|x_e| + 1` probes to find one unqueried by any
`k-tt` reduction (once `k ≤ e < |x_e| + 1`) and flips the disjunction `OR_{i ≤ |x|} B(probe x i)`. -/
def stepSep4 (arg : Word) : Word :=
  let eW := fstWord arg
  let xe := fstWord (sndWord arg)
  let bud := fstWord (sndWord (sndWord arg))
  let tbl := sndWord (sndWord (sndWord arg))
  let pQ := fstWord (fstWord eW)
  let pE := sndWord (fstWord eW)
  let qx := simOut pQ xe bud
  let ans := (decodeWordList qx).map (fun q => (decodeWordList tbl).contains q)
  let out := simOut pE (pairWord xe ans) bud
  let miss := findMissingProbe xe (false :: xe) qx
  if wordToBool out || miss.isEmpty then [] else encodeWordList [miss]

/-- `stepSep4` is `PolyFn`. -/
theorem polyFn_stepSep4 : PolyFn stepSep4 := by
  have heW := polyFn_fst polyFn_id
  have hxe := polyFn_fst (polyFn_snd polyFn_id)
  have hbud := polyFn_fst (polyFn_snd (polyFn_snd polyFn_id))
  have htbl := polyFn_snd (polyFn_snd (polyFn_snd polyFn_id))
  have hpQ := polyFn_fst (polyFn_fst heW); have hpE := polyFn_snd (polyFn_fst heW)
  have hqx := polyFn_simOut hpQ hxe hbud
  have hans := polyFn_evalTable htbl hqx
  have hout := polyFn_simOut hpE (polyFn_pair hxe hans) hbud
  have hmiss := polyFn_findMissingProbe hxe (polyFn_consBit false hxe) hqx
  have hcond := polyFn_boolOr hout (polyFn_unary .isNil hmiss)
  have h := polyFn_ite hcond (polyFn_const []) (polyFn_pair hmiss (polyFn_const []))
  convert h using 1; funext arg; simp [stepSep4, encodeWordList, evalUnaryOp]

/-- Base language `B` in `E` for Separation 4. -/
def sep4Base : Lang := diagLang 8 stepSep4

/-- Linear-arity disjunctive language `A(x) = OR_{i=0}^{|x|} B(probe x i)`. -/
def sep4Disj : Lang := fun x => (List.range (x.length + 1)).any (fun i => sep4Base (probe x i))

/-- Flagship Separation 4a: `RedDTT A B ∧ RedPosTT A B ∧ RedTT A B ∧ ¬ RedBTT A B` in `E`. -/
theorem sep_dtt_not_btt_in_E :
    ∃ A B : Lang, InE A ∧ InE B ∧ RedDTT A B ∧ RedPosTT A B ∧ RedTT A B ∧ ¬ RedBTT A B := by
  have hband : ∀ i tbl w,
      w ∈ decodeWordList (stepSep4 (pairWord (natToWord i)
        (pairWord (List.replicate (stageLenFrom 8 i) false)
          (pairWord (List.replicate (2 ^ stageLenFrom 8 i) false) tbl)))) →
      stageLenFrom 8 i ≤ w.length ∧ w.length < stageLenFrom 8 (i + 1) := by
    intro i tbl w hw
    have h8 : 8 ≤ stageLenFrom 8 i := base_le_stageLenFrom 8 i
    have hlt := linear_lt_two_pow h8
    simp only [stepSep4, fstWord_pairWord, sndWord_pairWord] at hw
    split_ifs at hw with hc
    · simp at hw
    · simp only [Bool.or_eq_true, List.isEmpty_iff, not_or] at hc
      obtain ⟨j, hj, hjeq, _⟩ := (findMissingProbe_spec _ _ _).2 hc.2
      simp only [List.length_cons, List.length_replicate] at hj
      simp only [decodeWordList_encodeWordList, List.mem_singleton] at hw
      rw [hw, hjeq, probe_length, List.length_replicate, stageLenFrom]; omega
  have hsz : ∃ ca, ∀ i tbl,
      (encodeWordList (decodeWordList (stepSep4 (pairWord (natToWord i)
        (pairWord (List.replicate (stageLenFrom 8 i) false)
          (pairWord (List.replicate (2 ^ stageLenFrom 8 i) false) tbl)))))).length ≤
        polyBound ca (stageLenFrom 8 i) := by
    refine ⟨3, fun i tbl => ?_⟩
    have h8 : 8 ≤ stageLenFrom 8 i := base_le_stageLenFrom 8 i
    have hsq : stageLenFrom 8 i * stageLenFrom 8 i ≥ 64 := by nlinarith
    have hcb : stageLenFrom 8 i ^ 3 = stageLenFrom 8 i * stageLenFrom 8 i * stageLenFrom 8 i := by ring
    simp only [stepSep4, fstWord_pairWord, sndWord_pairWord]
    split_ifs with hc
    · simp [polyBound]
    · simp only [Bool.or_eq_true, List.isEmpty_iff, not_or] at hc
      obtain ⟨j, hj, hjeq, _⟩ := (findMissingProbe_spec _ _ _).2 hc.2
      simp only [List.length_cons, List.length_replicate] at hj
      rw [decodeWordList_encodeWordList]
      simp only [encodeWordList_cons, encodeWordList_nil,
        pairWord_length, hjeq, probe_length, List.length_replicate, List.length_nil, polyBound]
      nlinarith
  have hB_inE : InE sep4Base := inE_diagLang (le_refl 8) polyFn_stepSep4 hsz
  have hA_inE : InE sep4Disj := by
    obtain ⟨ca, fn, hfn, hspec⟩ := polyFn_diagLang_padded (le_refl 8) polyFn_stepSep4 hsz
    let K := (3 + 1 + 2) * (ca + 4)
    have hps := polyFn_probeList (polyFn_fst polyFn_id) (polyFn_consBit false (polyFn_fst polyFn_id))
    let orStep : Word → Word → Word → Word := fun acc q xp =>
      [wordToBool acc || wordToBool (fn (pairWord q (sndWord xp)))]
    have horStep : PolyFn (fun p => orStep (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
      polyFn_boolOr (polyFn_fst polyFn_id)
        (polyFn_comp hfn (polyFn_pair (polyFn_fst (polyFn_snd polyFn_id))
          (polyFn_snd (polyFn_snd (polyFn_snd polyFn_id)))))
    have hfold_eq : ∀ (qs : List Word) (pad : Word) (a : Bool),
        qs.foldl (fun acc q => [wordToBool acc || wordToBool (fn (pairWord q pad))]) [a] =
          [a || qs.any (fun q => wordToBool (fn (pairWord q pad)))] := by
      intro qs; induction qs with
      | nil => intro _ _; simp
      | cons q qs ih =>
          intro pad a; simp only [List.foldl_cons, List.any_cons, wordToBool_singleton, ih, Bool.or_assoc]
    have hfold := polyFn_wordListFold hps (polyFn_const [false]) horStep ⟨1, fun xp m _ => by
      simp only [decodeWordList_encodeWordList, List.length_cons]
      have heq := hfold_eq (((List.range ((fstWord xp).length + 1)).map (probe (fstWord xp))).take m)
        (sndWord xp) false
      change ((((List.range ((fstWord xp).length + 1)).map (probe (fstWord xp))).take m).foldl
        (fun acc q => [wordToBool acc || wordToBool (fn (pairWord q (sndWord xp)))]) [false]).length ≤ _
      rw [heq]; simp [polyBound]⟩
    have hE := inE_of_polyFn_padExp K hfold
    have heq : (fun x => wordToBool ((decodeWordList (encodeWordList
        ((List.range (false :: fstWord (padExpWord K x)).length).map (probe (fstWord (padExpWord K x)))))).foldl
          (fun acc q => orStep acc q (padExpWord K x)) [false])) = sep4Disj := by
      funext x
      obtain ⟨hd1, hd2⟩ := expPad_dominates_linear ca 3 1 x.length
      simp only [padExpWord, fstWord_pairWord, List.length_cons,
        decodeWordList_encodeWordList, sep4Disj]
      have hf := hfold_eq ((List.range (x.length + 1)).map (probe x))
        (List.replicate (2 ^ (K * x.length + K)) false) false
      have hlhs : ((List.range (x.length + 1)).map (probe x)).foldl
          (fun acc q => orStep acc q (pairWord x (List.replicate (2 ^ (K * x.length + K)) false))) [false] =
          [false || ((List.range (x.length + 1)).map (probe x)).any (fun q =>
            wordToBool (fn (pairWord q (List.replicate (2 ^ (K * x.length + K)) false))))] := by
        simpa only [orStep, sndWord_pairWord] using hf
      rw [hlhs, wordToBool_singleton, Bool.false_or, List.any_map]
      have hany_congr : ∀ (l : List Nat) (f g : Nat → Bool),
          (∀ i ∈ l, f i = g i) → l.any f = l.any g := by
        intro l; induction l with
        | nil => intros; rfl
        | cons a as ih =>
            intro f g h; simp only [List.any_cons, h a (List.mem_cons_self ..)]
            congr 1; exact ih f g (fun b hb => h b (List.mem_cons_of_mem a hb))
      apply hany_congr; intro i hi
      have hilt : i < x.length + 1 := List.mem_range.mp hi
      have hplen : (probe x i).length ≤ 3 * x.length + 1 := by simp; omega
      exact hspec (probe x i) _
        (by rw [List.length_replicate]; exact le_trans (Nat.pow_le_pow_right (by omega) hplen) hd1)
        (by rw [List.length_replicate]
            exact le_trans (Nat.mul_le_mul (by omega) (polyBound_mono_n hplen)) hd2)
    rw [heq] at hE; exact hE
  have hdtt : RedDTT sep4Disj sep4Base := by
    have hQ : PolyFn (fun x => encodeWordList ((List.range (x.length + 1)).map (probe x))) := by
      simpa using polyFn_probeList polyFn_id (polyFn_consBit false polyFn_id)
    exact ⟨fun x => encodeWordList ((List.range (x.length + 1)).map (probe x)), hQ,
      fun x => by simp [sep4Disj, decodeWordList_encodeWordList, List.any_map, Function.comp_def]⟩
  have hnbtt : ¬ RedBTT sep4Disj sep4Base := by
    rintro ⟨k, Q, E, hQ, hE, hqlen, hred⟩
    obtain ⟨e, pQ, pE, cQ, cE, hke, hcode, hevQ, hevE, hQbd, hQlen, hEbd⟩ :=
      exists_stage_code_pair (base := 8) (le_refl 8) hQ hE k
    let n := stageLenFrom 8 e
    let xe := List.replicate n false
    let bud := List.replicate (2 ^ n) false
    let tbl := stageTable 8 stepSep4 e
    have h8 : 8 ≤ n := base_le_stageLenFrom 8 e
    have hlt2 := linear_lt_two_pow h8
    have hk_lt : k < n + 1 := by have := stageIdx_add_two_le 8 e (le_refl 8); omega
    have hsimQ : simOut (encodeProg pQ) xe bud = Q xe :=
      simOut_of_polyFn hevQ xe bud (by simpa [xe, bud] using le_of_lt hQbd)
    let ans0 := (decodeWordList (Q xe)).map (fun q => (decodeWordList tbl).contains q)
    have hsimE : simOut (encodeProg pE) (pairWord xe ans0) bud = E (pairWord xe ans0) :=
      simOut_of_polyFn hevE (pairWord xe ans0) bud (by
        have : ans0.length ≤ (Q xe).length := by simp [ans0, decodeWordList_length_le]
        have hbd := le_of_lt (hEbd ans0 this)
        simpa only [bud, List.length_replicate] using hbd)
    obtain ⟨j, hj, hmiss_eq, hj_not_in⟩ :=
      findMissingProbe_of_lt (x := xe) (boundW := false :: xe) (qx := Q xe)
        (by simp [xe]; exact lt_of_le_of_lt (hqlen xe) hk_lt)
    simp only [List.length_cons, xe, List.length_replicate] at hj
    have hmiss_ne : (findMissingProbe xe (false :: xe) (Q xe)).isEmpty = false := by
      rw [hmiss_eq]; simp [probe, pairWord, unary]
    have hstep_eq : stepSep4 (pairWord (natToWord e) (pairWord xe (pairWord bud tbl))) =
        if wordToBool (E (pairWord xe ans0)) then [] else encodeWordList [probe xe j] := by
      simp only [stepSep4, fstWord_pairWord, sndWord_pairWord, hcode, hsimQ]
      change (if wordToBool (simOut (encodeProg pE) (pairWord xe ans0) bud) ||
          (findMissingProbe xe (false :: xe) (Q xe)).isEmpty
        then [] else encodeWordList [findMissingProbe xe (false :: xe) (Q xe)]) = _
      rw [hsimE, hmiss_ne, hmiss_eq, Bool.or_false]
    have hmap_eq : (decodeWordList (Q xe)).map sep4Base = ans0 := by
      apply List.map_congr_left; intro q hq
      have hq_lt : q.length < stageLenFrom 8 (e + 1) := lt_trans (decodeWordList_mem_length_lt hq) hQlen
      by_cases hlt : q.length < stageLenFrom 8 e
      · exact diagLang_eq_stageTable_of_lt (le_refl 8) hband hlt
      · have hne : q ≠ probe xe j := fun h => hj_not_in (h ▸ hq)
        have hBq : sep4Base q = false := by
          have h1 := diagLang_eq_stageAdded (le_refl 8) hband (e := e) (w := q) (by omega) hq_lt
          change sep4Base q = _ at h1
          rw [h1, hstep_eq]
          split_ifs
          · simp
          · rw [decodeWordList_encodeWordList]; simp [hne]
        have hnot_t : (decodeWordList tbl).contains q = false := by
          cases ht : (decodeWordList tbl).contains q with
          | false => rfl
          | true =>
              have hlt_t : ∀ m w, w ∈ decodeWordList (stageTable 8 stepSep4 m) → w.length < stageLenFrom 8 m := by
                intro m; induction m with
                | zero => intro w hw; simp [stageTable] at hw
                | succ m ih =>
                    intro w hw
                    simp only [stageTable, decodeWordList_encodeWordList, List.mem_append] at hw
                    rcases hw with hnew | hold
                    · exact (hband m _ w hnew).2
                    · exact lt_trans (ih w hold) (stageLenFrom_strictMono (Nat.lt_succ_self m))
              have := hlt_t e q (List.mem_of_elem_eq_true ht); omega
        rw [hBq, hnot_t]
    have hred_xe := hred xe
    rw [hmap_eq] at hred_xe
    cases hout : wordToBool (E (pairWord xe ans0)) with
    | true =>
        have hall0 : sep4Disj xe = false := by
          unfold sep4Disj; simp only [List.any_eq_false, List.mem_range, xe, List.length_replicate]
          intro i hi
          have h1 := diagLang_eq_stageAdded (le_refl 8) hband (e := e) (w := probe xe i)
            (by simp [xe, n]; omega) (by dsimp only [n] at hlt2; simp [xe, n, stageLenFrom]; omega)
          change sep4Base (probe xe i) = _ at h1
          rw [h1, hstep_eq, hout]; simp
        rw [hall0, hout] at hred_xe; cases hred_xe
    | false =>
        have hBj : sep4Base (probe xe j) = true := by
          have h1 := diagLang_eq_stageAdded (le_refl 8) hband (e := e) (w := probe xe j)
            (by simp [xe, n]; omega) (by dsimp only [n] at hlt2; simp [xe, n, stageLenFrom]; omega)
          change sep4Base (probe xe j) = _ at h1
          rw [h1, hstep_eq, hout]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [decodeWordList_encodeWordList]; simp
        have hany1 : sep4Disj xe = true := by
          unfold sep4Disj; simp only [List.any_eq_true, List.mem_range, xe, List.length_replicate]
          exact ⟨j, hj, hBj⟩
        rw [hany1, hout] at hred_xe; cases hred_xe
  exact ⟨sep4Disj, sep4Base, hA_inE, hB_inE, hdtt, redDTT_to_redPosTT hdtt,
    redPosTT_to_redTT (redDTT_to_redPosTT hdtt), hnbtt⟩

/-- Flagship Separation 4b: dual `RedCTT A B ∧ ¬ RedBTT A B` in `E`. -/
theorem sep_ctt_not_btt_in_E :
    ∃ A B : Lang, InE A ∧ InE B ∧ RedCTT A B ∧ ¬ RedBTT A B := by
  obtain ⟨A, B, hA, hB, hdtt, _, _, hnbtt⟩ := sep_dtt_not_btt_in_E
  exact ⟨complLang A, complLang B, inE_compl hA, inE_compl hB,
    by simpa using redCTT_iff_redDTT_compl.mpr (by simpa using hdtt),
    fun h => hnbtt (redBTT_compl_iff.mpr h)⟩

/-- Flagship Separation 4c: `≤_{btt}^p ⊊ ≤_{tt}^p` unconditionally in `E`. -/
theorem sep_btt_strict_tt_in_E :
    ∃ A B : Lang, InE A ∧ InE B ∧ RedTT A B ∧ ¬ RedBTT A B := by
  obtain ⟨A, B, hA, hB, _, _, htt, hnbtt⟩ := sep_dtt_not_btt_in_E
  exact ⟨A, B, hA, hB, htt, hnbtt⟩

/-! ## Section 8: Separation 5 — Adaptive `≤_T^p` Strictly Separates from Non-Adaptive `≤_{tt}^p` in `E` -/

/-- Adaptive `m`-step pointer chase through oracle `A` starting from `[]`. -/
def chasePath (A : Lang) (x : Word) : Nat → Word
  | 0 => []
  | m + 1 => let p := chasePath A x m; p ++ [A (pairWord x p)]

/-- Length of `chasePath A x m` is always `m`. -/
@[simp] theorem chasePath_length (A : Lang) (x : Word) (m : Nat) :
    (chasePath A x m).length = m := by
  induction m with | zero => rfl | succ m ih => simp [chasePath, ih]

/-- Adaptive pointer-chasing language `chaseLang A x = A (pairWord x (chasePath A x |x|))`. -/
def chaseLang (A : Lang) (x : Word) : Bool := A (pairWord x (chasePath A x x.length))

/-- Every `chaseLang A` reduces to `A` via an adaptive `|x| + 1`-query `≤_T^p` machine. -/
theorem redT_chaseLang (A : Lang) : RedT (chaseLang A) A := by
  let stepP : LLSProg := .appendE (.var 0) (.oracleQuery (.pairE (.var 2) (.var 0)))
  let prog : LLSProg := .letE (.loopBits (.var 0) (.const []) stepP) (.oracleQuery (.pairE (.var 1) (.var 0)))
  refine ⟨prog, 64, by simp [prog, stepP, closedAt], fun x => ?_⟩
  let S := 8 * x.length + 16
  have hloop : ∀ (m : Nat) (bs : Word) (fuel : Nat), m + bs.length ≤ x.length →
      bs.length * (S + 1) ≤ fuel →
      ∃ sL qsL, sL ≤ bs.length * (S + 1) ∧
        evalLoop A stepP [x] bs (chasePath A x m) fuel =
          some (chasePath A x (m + bs.length), sL, qsL) := by
    intro m bs; induction bs generalizing m with
    | nil => intro fuel _ _; exact ⟨0, [], Nat.zero_le _, by simp [evalLoop]⟩
    | cons b bs ih =>
        intro fuel hlen hfuel
        cases fuel with
        | zero => simp only [List.length_cons] at hfuel; nlinarith
        | succ f =>
            have hmul : (bs.length + 1) * (S + 1) = bs.length * (S + 1) + (S + 1) := by ring
            have hSf : S ≤ f := by simp only [List.length_cons, hmul] at hfuel; omega
            have hpl : (chasePath A x m).length = m := chasePath_length A x m
            have hp_le : m ≤ x.length := by simp at hlen; omega
            have hpair := evalLLS_binary (op := .pairW)
              (evalLLS_var2 (A := A) (v₀ := chasePath A x m) (v₁ := [b]) (v₂ := x) (env := [])
                (f := 1) (le_refl 1))
              (evalLLS_var0 (A := A) (v := chasePath A x m) (env := [[b], x]) (f := 1) (le_refl 1))
              (f := 3 * x.length + 6) (by omega) (by omega) (by simp [binOpCost, hpl]; omega)
            have hq := evalLLS_oracleQuery hpair (f := 6 * x.length + 10) (by omega)
              (by simp [binOpCost, evalBinOp, pairWord_length, hpl]; omega)
            have happ := evalLLS_binary (op := .appendW)
              (evalLLS_var0 (A := A) (v := chasePath A x m) (env := [[b], x]) (f := 1) (le_refl 1))
              hq (f := S) (by omega) (by omega)
              (by simp [binOpCost, evalBinOp, pairWord_length, hpl, S]; omega)
            have hstep' : ∃ s₁ qs₁, s₁ ≤ S ∧
                evalLLS A stepP [chasePath A x m, [b], x] f = some (chasePath A x (m + 1), s₁, qs₁) :=
              ⟨_, _, evalLLS_steps_le happ, by
                simpa [stepP, evalBinOp, chasePath] using evalLLS_fuel_mono hSf happ⟩
            obtain ⟨s₁, qs₁, hs₁, hev₁⟩ := hstep'
            have hrem : bs.length * (S + 1) ≤ f - s₁ := by
              simp only [List.length_cons, hmul] at hfuel; omega
            obtain ⟨s₂, qs₂, hs₂, hev₂⟩ := ih (m + 1) (f - s₁) (by simp at hlen ⊢; omega) hrem
            have hadd : m + 1 + bs.length = m + (bs.length + 1) := by omega
            refine ⟨s₁ + s₂ + 1, qs₁ ++ qs₂, by simp only [List.length_cons, hmul]; omega, ?_⟩
            rw [evalLoop, hev₁]; dsimp only; rw [hev₂, hadd]; rfl
  obtain ⟨sL, qsL, hsL, hevL⟩ := hloop 0 x (x.length * (S + 1)) (by omega) (le_refl _)
  simp only [Nat.zero_add] at hevL
  have hloopE : evalLLS A (.loopBits (.var 0) (.const []) stepP) [x] (x.length * (S + 1) + 4) =
      some (chasePath A x x.length, 1 + 1 + sL + 1, qsL) := by
    have hfl : x.length * (S + 1) + 4 = (x.length * (S + 1) + 3) + 1 := by omega
    have hv0 := evalLLS_var0 (A := A) (v := x) (env := []) (f := x.length * (S + 1) + 3) (by omega)
    have hc0 := evalLLS_const (A := A) (w := []) (env := [x]) (f := x.length * (S + 1) + 3 - 1)
      (by simp)
    have hl' := evalLoop_fuel_mono (f₂ := x.length * (S + 1) + 3 - 1 - 1) (by omega) hevL
    rw [hfl, evalLLS, hv0]; dsimp only; rw [hc0]; dsimp only
    simp only [List.length_nil, Nat.zero_add]
    have hl'' : evalLoop A stepP [x] x [] (x.length * (S + 1) + 3 - 1 - 1) =
        some (chasePath A x x.length, sL, qsL) := hl'
    rw [hl'']; rfl
  have hfin_pair := evalLLS_binary (op := .pairW)
    (evalLLS_var1 (A := A) (v₀ := chasePath A x x.length) (v₁ := x) (env := []) (f := 1) (le_refl 1))
    (evalLLS_var0 (A := A) (v := chasePath A x x.length) (env := [x]) (f := 1) (le_refl 1))
    (f := 3 * x.length + 6) (by omega) (by omega) (by simp [binOpCost]; omega)
  have hfin_q := evalLLS_oracleQuery hfin_pair (f := 6 * x.length + 10) (by omega)
    (by simp [binOpCost, evalBinOp, pairWord_length]; omega)
  have hbud : x.length * (S + 1) + 6 * x.length + 20 ≤ polyBound 64 x.length := by
    unfold polyBound; dsimp only [S]
    by_cases hx0 : x.length = 0
    · simp [hx0]
    · by_cases hx1 : x.length = 1
      · simp [hx1]
      · have hx2 : 2 ≤ x.length := by omega
        have h5 : x.length * (8 * x.length + 16 + 1) + 6 * x.length + 20 =
            8 * (x.length * x.length) + 23 * x.length + 20 := by ring
        by_cases hx3 : x.length = 2
        · simp [hx3]
        · have hx3' : 3 ≤ x.length := by omega
          have h3' : x.length ^ 5 ≤ x.length ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
          have h5' : x.length ^ 5 = (x.length * x.length * x.length) * (x.length * x.length) := by ring
          have hcb27 : 27 ≤ x.length * x.length * x.length := by
            have : 9 ≤ x.length * x.length := by nlinarith
            nlinarith
          have h27 : 27 * (x.length * x.length) ≤
              (x.length * x.length * x.length) * (x.length * x.length) :=
            Nat.mul_le_mul_right (x.length * x.length) hcb27
          have hlin : 23 * x.length + 20 ≤ 19 * (x.length * x.length) := by nlinarith
          calc x.length * (8 * x.length + 16 + 1) + 6 * x.length + 20
              = 8 * (x.length * x.length) + 23 * x.length + 20 := h5
            _ ≤ 27 * (x.length * x.length) := by omega
            _ ≤ x.length ^ 5 := by rw [h5']; omega
            _ ≤ x.length ^ 64 + 64 := by omega
  have hfull := evalLLS_letE hloopE hfin_q (f := polyBound 64 x.length) (by omega) (by omega)
  exact ⟨[chaseLang A x], _, _, by simpa [prog, evalBinOp, chaseLang] using hfull, by simp⟩

/-- Unary cardinality word `listCardWord ws` has length `ws.length` and is `PolyFn`. -/
def listCardWord (w : Word) : Word := List.replicate (decodeWordList w).length false

/-- `listCardWord` is `PolyFn`. -/
theorem polyFn_listCardWord {wF : Word → Word} (hw : PolyFn wF) :
    PolyFn (fun x => listCardWord (wF x)) := by
  obtain ⟨cw, hcw⟩ := polyFn_length_bound hw
  have hstep : PolyFn (fun p => false :: fstWord p) := polyFn_consBit false (polyFn_fst polyFn_id)
  have hfold_eq : ∀ (ws : List Word) (acc : Word),
      ws.foldl (fun a _ => false :: a) acc = List.replicate ws.length false ++ acc := by
    intro ws; induction ws with
    | nil => intro _; simp
    | cons _ ws ih =>
        intro acc; simp only [List.foldl_cons, List.length_cons, ih, List.replicate_succ']
        simp [List.append_assoc]
  have hfold := polyFn_wordListFold hw (polyFn_const []) hstep ⟨cw, fun x k _ => by
    rw [hfold_eq]; simp only [List.append_nil, List.length_replicate, List.length_take]
    exact le_trans (Nat.min_le_right _ _) (le_trans (decodeWordList_length_le _) (hcw x))⟩
  convert hfold using 1; funext x; rw [hfold_eq]; simp [listCardWord]

/-- Filter a word list to tails of entries starting with bit `b`. -/
def filterBranch (b : Bool) : List Word → List Word
  | [] => []
  | [] :: ws => filterBranch b ws
  | (b' :: rest) :: ws => if b' == b then rest :: filterBranch b ws else filterBranch b ws

/-- `filterBranch b` preserves the total encoded bit length (strictly non-increasing). -/
theorem encodeWordList_filterBranch_le (b : Bool) (ws : List Word) :
    (encodeWordList (filterBranch b ws)).length ≤ (encodeWordList ws).length := by
  induction ws with
  | nil => simp [filterBranch]
  | cons w ws ih =>
      cases w with
      | nil => simp [filterBranch, pairWord_length]; omega
      | cons b' rest =>
          simp only [filterBranch, encodeWordList_cons, pairWord_length]
          split_ifs
          · simp only [encodeWordList_cons, pairWord_length, List.length_cons]; omega
          · omega

/-- Sum of branch sizes `|filterBranch false ws| + |filterBranch true ws| ≤ |ws|`. -/
theorem filterBranch_sum_le (ws : List Word) :
    (filterBranch false ws).length + (filterBranch true ws).length ≤ ws.length := by
  induction ws with
  | nil => simp [filterBranch]
  | cons w ws ih =>
      cases w with
      | nil => simp [filterBranch]; omega
      | cons b rest => cases b <;> (simp [filterBranch]; omega)

/-- Membership characterization for `filterBranch`. -/
theorem mem_filterBranch_iff {b : Bool} {ws : List Word} {rest : Word} :
    rest ∈ filterBranch b ws ↔ (b :: rest) ∈ ws := by
  induction ws with
  | nil => simp [filterBranch]
  | cons w ws ih =>
      cases w with
      | nil => simp [filterBranch, ih]
      | cons b' r =>
          simp only [filterBranch, List.mem_cons]
          cases b' <;> cases b <;> simp [ih]

private theorem filterBranch_append (b : Bool) (xs ys : List Word) :
    filterBranch b (xs ++ ys) = filterBranch b xs ++ filterBranch b ys := by
  induction xs with
  | nil => rfl
  | cons w ws ih =>
      cases w with
      | nil => exact ih
      | cons b' r => simp only [List.cons_append, filterBranch]; split_ifs <;> simp [ih]

/-- `filterBranch b` on an encoded word list is `PolyFn`. -/
theorem polyFn_filterBranch (b : Bool) {wF : Word → Word} (hw : PolyFn wF) :
    PolyFn (fun x => encodeWordList (filterBranch b (decodeWordList (wF x)))) := by
  obtain ⟨cw, hcw⟩ := polyFn_length_bound hw
  let stepF : Word → Word → Word → Word := fun acc w _ =>
    match w with
    | b' :: rest => if b' == b then pairWord rest acc else acc
    | [] => acc
  have hstepF : PolyFn (fun p => stepF (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hacc := polyFn_fst polyFn_id
    have hw0 := polyFn_fst (polyFn_snd polyFn_id)
    have hcond := polyFn_boolAnd (polyFn_boolNot (polyFn_unary .isNil hw0))
      (polyFn_eqWord (polyFn_unary .headBit hw0) (polyFn_const [b]))
    have h := polyFn_ite hcond (polyFn_pair (polyFn_unary .tailW hw0) hacc) hacc
    convert h using 1; funext p
    cases hw' : fstWord (sndWord p) with
    | nil => simp [stepF, evalUnaryOp]
    | cons b' rest => cases b' <;> cases b <;> simp [stepF, evalUnaryOp]
  have hfold_eq : ∀ (ws acc : List Word),
      ws.foldl (fun a w => stepF a w []) (encodeWordList acc) =
        encodeWordList ((filterBranch b ws).reverse ++ acc) := by
    intro ws; induction ws with
    | nil => intro _; simp [filterBranch]
    | cons w ws ih =>
        intro acc
        cases w with
        | nil => simpa [filterBranch, stepF] using ih acc
        | cons b' rest =>
            simp only [List.foldl_cons, stepF, filterBranch]
            split_ifs
            · simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
              exact ih (rest :: acc)
            · exact ih acc
  have hfold := polyFn_wordListFold (polyFn_wordListReverse hw) (polyFn_const []) hstepF ⟨cw, fun x k _ => by
    simp only [decodeWordList_encodeWordList]
    have heq : (((decodeWordList (wF x)).reverse.take k).foldl (fun a w => stepF a w x) []) =
        encodeWordList ((filterBranch b ((decodeWordList (wF x)).reverse.take k)).reverse) := by
      simpa using hfold_eq ((decodeWordList (wF x)).reverse.take k) []
    rw [heq]
    have hrev : ∀ us : List Word, (encodeWordList us.reverse).length = (encodeWordList us).length := by
      intro us; induction us with
      | nil => rfl
      | cons u us ih =>
          have happ : ∀ a c : List Word,
              (encodeWordList (a ++ c)).length = (encodeWordList a).length + (encodeWordList c).length := by
            intro a; induction a with | nil => intro _; simp | cons z zs ih' => intro c; simp [ih']; omega
          simp [List.reverse_cons, happ, ih]; omega
    have htk : ∀ (us : List Word) (m : Nat), (encodeWordList (us.take m)).length ≤ (encodeWordList us).length := by
      intro us; induction us with
      | nil => intro _; simp
      | cons u us ih => intro m; cases m with | zero => simp | succ m => simp [List.take_succ_cons]; have := ih m; omega
    have hdec : ∀ r : Word, (encodeWordList (decodeWordList r)).length ≤ r.length := by
      intro r; induction hn : r.length using Nat.strong_induction_on generalizing r with
      | _ n ih =>
          cases hu : unpairWord r with
          | none => rw [decodeWordList_of_unpair_none hu]; simp
          | some p =>
              rcases p with ⟨a, rest⟩
              rw [decodeWordList_unpair hu, encodeWordList_cons]
              have hs := unpairWord_sound hu; have hlt := sndWord_length_lt_of_unpair hu
              have h1 := ih rest.length (by omega) rest rfl
              have hrlen : r.length = 2 * a.length + rest.length + 1 := by rw [hs, pairWord_length]
              rw [pairWord_length]; omega
    rw [hrev]
    exact le_trans (encodeWordList_filterBranch_le b _)
      (le_trans (htk _ k) (by rw [hrev]; exact le_trans (hdec (wF x)) (hcw x)))⟩
  convert hfold using 1; funext x
  simp only [decodeWordList_encodeWordList]
  have heq : ((decodeWordList (wF x)).reverse.foldl (fun a w => stepF a w x) []) =
      encodeWordList (filterBranch b (decodeWordList (wF x)).reverse).reverse := by
    simpa using hfold_eq (decodeWordList (wF x)).reverse []
  rw [heq]; congr 1
  have hrev_fb : ∀ ws : List Word, (filterBranch b ws.reverse).reverse = filterBranch b ws := by
    intro ws; induction ws with
    | nil => rfl
    | cons w ws ih =>
        cases w with
        | nil => simp [List.reverse_cons, filterBranch_append, filterBranch, ih]
        | cons b' rest =>
            simp only [List.reverse_cons, filterBranch_append, filterBranch]
            split_ifs <;> simp [ih]
  exact (hrev_fb (decodeWordList (wF x))).symm

/-- Extract the candidate leaf suffixes `{w : |w| = |x| ∧ pairWord x w ∈ decodeWordList qx}`. -/
def extractLeaves (x qx : Word) : List Word :=
  (decodeWordList qx).filterMap (fun q =>
    if fstWord q == x && (sndWord q).length == x.length && isValidPair q then some (sndWord q) else none)

/-- `extractLeaves` has at most `(decodeWordList qx).length` entries and encoded size `≤ qx.length`. -/
theorem extractLeaves_bounds (x qx : Word) :
    (extractLeaves x qx).length ≤ (decodeWordList qx).length ∧
    (encodeWordList (extractLeaves x qx)).length ≤ qx.length := by
  have hlen : (extractLeaves x qx).length ≤ (decodeWordList qx).length := List.length_filterMap_le ..
  have henc : (encodeWordList (extractLeaves x qx)).length ≤ (encodeWordList (decodeWordList qx)).length := by
    unfold extractLeaves
    induction decodeWordList qx with
    | nil => simp
    | cons q qs ih =>
        simp only [List.filterMap_cons]
        cases hc : (fstWord q == x && (sndWord q).length == x.length && isValidPair q) with
        | true =>
            have hs := sndWord_length_le q
            simp only [↓reduceIte, encodeWordList_cons, pairWord_length]; omega
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, encodeWordList_cons, pairWord_length]; omega
  have hdec : ∀ r : Word, (encodeWordList (decodeWordList r)).length ≤ r.length := by
    intro r; induction hn : r.length using Nat.strong_induction_on generalizing r with
    | _ n ih =>
        cases hu : unpairWord r with
        | none => rw [decodeWordList_of_unpair_none hu]; simp
        | some p =>
            rcases p with ⟨a, rest⟩
            rw [decodeWordList_unpair hu, encodeWordList_cons]
            have hs := unpairWord_sound hu; have hlt := sndWord_length_lt_of_unpair hu
            have h1 := ih rest.length (by omega) rest rfl
            have hrlen : r.length = 2 * a.length + rest.length + 1 := by rw [hs, pairWord_length]
            rw [pairWord_length]; omega
  exact ⟨hlen, le_trans henc (hdec qx)⟩

/-- Constructive binary halving: given `x` (length `n`) and `qx`, returns a word `leaf` of length
`n` such that `pairWord x leaf ∉ decodeWordList qx` whenever `(decodeWordList qx).length < 2 ^ n`. -/
def findMissingLeaf (x qx : Word) : Word :=
  (fstWord (x.foldl (fun st _ =>
    let pref := fstWord st; let cur := sndWord st
    let lF := encodeWordList (filterBranch false (decodeWordList cur))
    let lT := encodeWordList (filterBranch true (decodeWordList cur))
    if (listCardWord lF).length ≤ (listCardWord lT).length then
      pairWord (false :: pref) lF
    else pairWord (true :: pref) lT) (pairWord [] (encodeWordList (extractLeaves x qx))))).reverse

/-- Exact specification of `findMissingLeaf`: always length `x.length`, and when
`(decodeWordList qx).length < 2 ^ x.length`, `pairWord x (findMissingLeaf x qx) ∉ decodeWordList qx`. -/
theorem findMissingLeaf_spec (x qx : Word) :
    (findMissingLeaf x qx).length = x.length ∧
    ((decodeWordList qx).length < 2 ^ x.length →
      pairWord x (findMissingLeaf x qx) ∉ decodeWordList qx) := by
  let stepH : Word → Bool → Word := fun st _ =>
    let pref := fstWord st; let cur := sndWord st
    let lF := encodeWordList (filterBranch false (decodeWordList cur))
    let lT := encodeWordList (filterBranch true (decodeWordList cur))
    if (listCardWord lF).length ≤ (listCardWord lT).length then
      pairWord (false :: pref) lF
    else pairWord (true :: pref) lT
  suffices hgen : ∀ (bs : Word) (pref : Word) (cur : List Word),
      let st := bs.foldl stepH (pairWord pref (encodeWordList cur))
      (∃ suf : Word, suf.length = bs.length ∧ (fstWord st).reverse = pref.reverse ++ suf) ∧
      ∃ cur', sndWord st = encodeWordList cur' ∧
        (cur.length < 2 ^ bs.length → cur'.length = 0) ∧
        (∀ w : Word, w.length = bs.length →
          ((fstWord st).reverse = pref.reverse ++ w → (w ∈ cur → [] ∈ cur'))) by
    have h0 := hgen x [] (extractLeaves x qx)
    obtain ⟨suf, hsuf_len, hsuf_eq⟩ := h0.1
    have hleaf_len : (findMissingLeaf x qx).length = x.length := by
      simp only [findMissingLeaf, stepH] at hsuf_eq ⊢
      simp only [List.reverse_nil, List.nil_append] at hsuf_eq
      rw [hsuf_eq]; exact hsuf_len
    refine ⟨hleaf_len, fun hlt hmem => ?_⟩
    obtain ⟨cur', hcur'_eq, hzero, htrack⟩ := h0.2
    have hle := (extractLeaves_bounds x qx).1
    have hnil : cur'.length = 0 := hzero (lt_of_le_of_lt hle hlt)
    have hleaf_in : findMissingLeaf x qx ∈ extractLeaves x qx := by
      unfold extractLeaves; rw [List.mem_filterMap]
      refine ⟨pairWord x (findMissingLeaf x qx), hmem, ?_⟩
      have hvp : isValidPair (pairWord x (findMissingLeaf x qx)) = true :=
        (isValidPair_eq_true_iff _).mpr ⟨x, findMissingLeaf x qx, unpairWord_pairWord _ _⟩
      simp [hvp, hleaf_len]
    have hmem_nil : [] ∈ cur' := htrack (findMissingLeaf x qx) hleaf_len
      (by simp [findMissingLeaf, stepH]) hleaf_in
    have hpos : 0 < cur'.length := List.length_pos_of_mem hmem_nil
    omega
  intro bs; induction bs with
  | nil =>
      intro pref cur
      simp only [List.foldl_nil, fstWord_pairWord, sndWord_pairWord, List.length_nil, Nat.pow_zero]
      exact ⟨⟨[], rfl, by simp⟩, cur, rfl, fun h => by omega,
        fun w hw _ hwc => by cases w with | nil => exact hwc | cons _ _ => simp at hw⟩
  | cons _ bs ih =>
      intro pref cur
      rw [List.foldl_cons]
      have houter : stepH (pairWord pref (encodeWordList cur)) =
          fun _ =>
            let lF := encodeWordList (filterBranch false cur)
            let lT := encodeWordList (filterBranch true cur)
            if (filterBranch false cur).length ≤ (filterBranch true cur).length then
              pairWord (false :: pref) lF
            else pairWord (true :: pref) lT := by
        funext _; simp [stepH, listCardWord]
      rw [houter]; dsimp only
      have hsum := filterBranch_sum_le cur
      split_ifs with hle
      · obtain ⟨⟨suf, hsuf_len, hsuf_eq⟩, cur', heq, hzero, htrack⟩ := ih (false :: pref) (filterBranch false cur)
        have hsuf_eq' : (fstWord (bs.foldl stepH
            (pairWord (false :: pref) (encodeWordList (filterBranch false cur))))).reverse =
            pref.reverse ++ (false :: suf) := by
          simpa [List.reverse_cons, List.append_assoc] using hsuf_eq
        refine ⟨⟨false :: suf, by simp [hsuf_len], hsuf_eq'⟩, cur', heq, fun hlt => ?_, fun w hw hrev hwc => ?_⟩
        · apply hzero; rw [List.length_cons, Nat.pow_succ] at hlt; omega
        · cases w with
          | nil => simp at hw
          | cons b rest =>
              have hrest_len : rest.length = bs.length := by simp at hw; omega
              have hcons : b :: rest = false :: suf := by
                have := hrev.symm.trans hsuf_eq'
                exact List.append_cancel_left this
              rcases List.cons.inj hcons with ⟨rfl, rfl⟩
              exact htrack rest hrest_len hsuf_eq (mem_filterBranch_iff.mpr hwc)
      · obtain ⟨⟨suf, hsuf_len, hsuf_eq⟩, cur', heq, hzero, htrack⟩ := ih (true :: pref) (filterBranch true cur)
        have hsuf_eq' : (fstWord (bs.foldl stepH
            (pairWord (true :: pref) (encodeWordList (filterBranch true cur))))).reverse =
            pref.reverse ++ (true :: suf) := by
          simpa [List.reverse_cons, List.append_assoc] using hsuf_eq
        refine ⟨⟨true :: suf, by simp [hsuf_len], hsuf_eq'⟩, cur', heq, fun hlt => ?_, fun w hw hrev hwc => ?_⟩
        · apply hzero; rw [List.length_cons, Nat.pow_succ] at hlt; omega
        · cases w with
          | nil => simp at hw
          | cons b rest =>
              have hrest_len : rest.length = bs.length := by simp at hw; omega
              have hcons : b :: rest = true :: suf := by
                have := hrev.symm.trans hsuf_eq'
                exact List.append_cancel_left this
              rcases List.cons.inj hcons with ⟨rfl, rfl⟩
              exact htrack rest hrest_len hsuf_eq (mem_filterBranch_iff.mpr hwc)

/-- `extractLeaves` (encoded via `encodeWordList`) is `PolyFn`. -/
theorem polyFn_extractLeaves {xF qF : Word → Word} (hx : PolyFn xF) (hq : PolyFn qF) :
    PolyFn (fun u => encodeWordList (extractLeaves (xF u) (qF u))) := by
  obtain ⟨cq, hcq⟩ := polyFn_length_bound hq
  let stepE : Word → Word → Word → Word := fun acc q u =>
    if fstWord q == xF u && (sndWord q).length == (xF u).length && isValidPair q then
      pairWord (sndWord q) acc
    else acc
  have hstepE : PolyFn (fun p => stepE (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hacc := polyFn_fst polyFn_id
    have hq0 := polyFn_fst (polyFn_snd polyFn_id)
    have hu := polyFn_snd (polyFn_snd polyFn_id)
    have hxu := polyFn_comp hx hu
    have hc1 := polyFn_eqWord (polyFn_fst hq0) hxu
    have hc2 := polyFn_wordEqLen (polyFn_snd hq0) hxu
    have hc3 := polyFn_isValidPair hq0
    have hcond := polyFn_boolAnd (polyFn_boolAnd hc1 hc2) hc3
    have h := polyFn_ite hcond (polyFn_pair (polyFn_snd hq0) hacc) hacc
    convert h using 1; funext p
    simp only [stepE, wordToBool_singleton]
    by_cases h1 : fstWord (fstWord (sndWord p)) = xF (sndWord (sndWord p)) <;>
      by_cases h2 : (sndWord (fstWord (sndWord p))).length = (xF (sndWord (sndWord p))).length <;>
      cases h3 : isValidPair (fstWord (sndWord p)) <;> simp [h1, h2]
  have hfold_eq : ∀ (qs acc : List Word) (u : Word),
      qs.foldl (fun a q => stepE a q u) (encodeWordList acc) =
        encodeWordList ((qs.filterMap (fun q =>
          if fstWord q == xF u && (sndWord q).length == (xF u).length && isValidPair q
          then some (sndWord q) else none)).reverse ++ acc) := by
    intro qs; induction qs with
    | nil => intro _ _; simp
    | cons q qs ih =>
        intro acc u; simp only [List.foldl_cons, stepE, List.filterMap_cons]
        split_ifs
        · simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
          exact ih (sndWord q :: acc) u
        · exact ih acc u
  have hfold := polyFn_wordListFold (polyFn_wordListReverse hq) (polyFn_const []) hstepE ⟨cq, fun u k _ => by
    simp only [decodeWordList_encodeWordList]
    have heq := hfold_eq ((decodeWordList (qF u)).reverse.take k) [] u
    simp only [encodeWordList_nil, List.append_nil] at heq
    rw [heq]
    have hrev : ∀ us : List Word, (encodeWordList us.reverse).length = (encodeWordList us).length := by
      intro us; induction us with
      | nil => rfl
      | cons z zs ih =>
          have happ : ∀ a c : List Word,
              (encodeWordList (a ++ c)).length = (encodeWordList a).length + (encodeWordList c).length := by
            intro a; induction a with | nil => intro _; simp | cons y ys ih' => intro c; simp [ih']; omega
          simp [List.reverse_cons, happ, ih]; omega
    have hfm : ∀ us : List Word, (encodeWordList (us.filterMap (fun q =>
        if fstWord q == xF u && (sndWord q).length == (xF u).length && isValidPair q
        then some (sndWord q) else none))).length ≤ (encodeWordList us).length := by
      intro us; induction us with
      | nil => simp
      | cons z zs ih =>
          simp only [List.filterMap_cons]
          cases hc : (fstWord z == xF u && (sndWord z).length == (xF u).length && isValidPair z) with
          | true =>
              have := sndWord_length_le z
              simp only [↓reduceIte, encodeWordList_cons, pairWord_length]; omega
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, encodeWordList_cons, pairWord_length]; omega
    have htk : ∀ (us : List Word) (m : Nat), (encodeWordList (us.take m)).length ≤ (encodeWordList us).length := by
      intro us; induction us with
      | nil => intro _; simp
      | cons z zs ih => intro m; cases m with | zero => simp | succ m => simp [List.take_succ_cons]; have := ih m; omega
    have hdec : ∀ r : Word, (encodeWordList (decodeWordList r)).length ≤ r.length := by
      intro r; induction hn : r.length using Nat.strong_induction_on generalizing r with
      | _ n ih =>
          cases hu : unpairWord r with
          | none => rw [decodeWordList_of_unpair_none hu]; simp
          | some p =>
              rcases p with ⟨a, rest⟩
              rw [decodeWordList_unpair hu, encodeWordList_cons]
              have hs := unpairWord_sound hu; have hlt := sndWord_length_lt_of_unpair hu
              have h1 := ih rest.length (by omega) rest rfl
              have hrlen : r.length = 2 * a.length + rest.length + 1 := by rw [hs, pairWord_length]
              rw [pairWord_length]; omega
    rw [hrev]
    exact le_trans (hfm _) (le_trans (htk _ k) (by rw [hrev]; exact le_trans (hdec (qF u)) (hcq u)))⟩
  convert hfold using 1; funext u
  simp only [decodeWordList_encodeWordList]
  have heq := hfold_eq (decodeWordList (qF u)).reverse [] u
  simp only [encodeWordList_nil, List.append_nil] at heq
  rw [heq]; congr 1; unfold extractLeaves
  have hrev_fm : ∀ (f : Word → Option Word) (ws : List Word),
      (ws.reverse.filterMap f).reverse = ws.filterMap f := by
    intro f ws; induction ws with
    | nil => rfl
    | cons w ws ih =>
        simp only [List.reverse_cons, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
        cases f w <;> simp only [List.append_nil, List.reverse_append, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.singleton_append, ih]
  exact (hrev_fm _ (decodeWordList (qF u))).symm

/-- `findMissingLeaf` is `PolyFn`. -/
theorem polyFn_findMissingLeaf {xF qF : Word → Word} (hx : PolyFn xF) (hq : PolyFn qF) :
    PolyFn (fun u => findMissingLeaf (xF u) (qF u)) := by
  obtain ⟨cx, hcx⟩ := polyFn_length_bound hx
  obtain ⟨cq, hcq⟩ := polyFn_length_bound hq
  obtain ⟨c1, hc1⟩ := polyBound_add_le cx cx; obtain ⟨c2, hc2⟩ := polyBound_add_le c1 cq
  obtain ⟨c3, hc3⟩ := polyBound_add_le c2 4
  let stepH : Word → Bool → Word → Word := fun st _ _ =>
    let pref := fstWord st; let cur := sndWord st
    let lF := encodeWordList (filterBranch false (decodeWordList cur))
    let lT := encodeWordList (filterBranch true (decodeWordList cur))
    if (listCardWord lF).length ≤ (listCardWord lT).length then
      pairWord (false :: pref) lF
    else pairWord (true :: pref) lT
  have hstepH : PolyFn (fun p => stepH (fstWord p) (wordToBool (fstWord (sndWord p))) (sndWord (sndWord p))) := by
    have hst := polyFn_fst polyFn_id
    have hpref := polyFn_fst hst; have hcur := polyFn_snd hst
    have hlF := polyFn_filterBranch false hcur
    have hlT := polyFn_filterBranch true hcur
    have hcond := polyFn_wordLeLen (polyFn_listCardWord hlF) (polyFn_listCardWord hlT)
    have h := polyFn_ite hcond (polyFn_pair (polyFn_consBit false hpref) hlF)
      (polyFn_pair (polyFn_consBit true hpref) hlT)
    convert h using 1; funext p; simp [stepH]
  have hinv : ∀ (bs : Word) (pref : Word) (cur : List Word),
      let st := bs.foldl (fun s b => stepH s b []) (pairWord pref (encodeWordList cur))
      ∃ pref' cur', st = pairWord pref' (encodeWordList cur') ∧
        pref'.length = pref.length + bs.length ∧
        (encodeWordList cur').length ≤ (encodeWordList cur).length := by
    intro bs; induction bs with
    | nil => intro pref cur; exact ⟨pref, cur, rfl, by simp, le_refl _⟩
    | cons _ bs ih =>
        intro pref cur
        simp only [List.foldl_cons, stepH, fstWord_pairWord, sndWord_pairWord,
          decodeWordList_encodeWordList]
        split_ifs
        · obtain ⟨p', c', heq, hp, hc⟩ := ih (false :: pref) (filterBranch false cur)
          exact ⟨p', c', heq, by simp at hp ⊢; omega, le_trans hc (encodeWordList_filterBranch_le false cur)⟩
        · obtain ⟨p', c', heq, hp, hc⟩ := ih (true :: pref) (filterBranch true cur)
          exact ⟨p', c', heq, by simp at hp ⊢; omega, le_trans hc (encodeWordList_filterBranch_le true cur)⟩
  have hfold := polyFn_bitFold hx (polyFn_pair (polyFn_const []) (polyFn_extractLeaves hx hq)) hstepH
    ⟨c3, fun u k _ => by
      have heq : ((xF u).take k).foldl (fun s b => stepH s b u)
            (pairWord [] (encodeWordList (extractLeaves (xF u) (qF u)))) =
          ((xF u).take k).foldl (fun s b => stepH s b [])
            (pairWord [] (encodeWordList (extractLeaves (xF u) (qF u)))) := rfl
      rw [heq]
      obtain ⟨p', c', hst, hp, hc⟩ := hinv ((xF u).take k) [] (extractLeaves (xF u) (qF u))
      rw [hst, pairWord_length]
      have htk : ((xF u).take k).length ≤ polyBound cx u.length := by
        simp only [List.length_take]; exact le_trans (Nat.min_le_right _ _) (hcx u)
      have hce := le_trans hc (le_trans (extractLeaves_bounds (xF u) (qF u)).2 (hcq u))
      have := hc1 u.length; have := hc2 u.length; have := hc3 u.length
      have : 4 ≤ polyBound 4 u.length := by simp [polyBound]
      simp only [List.length_nil, Nat.zero_add] at hp; omega⟩
  exact polyFn_rev (polyFn_fst hfold)

/-- Build the prefix-bit table for pointer-chasing along `leaf`: adds `pairWord x (leaf.take r)`
whenever `leaf[r] = true` (for `0 ≤ r < leaf.length`). -/
def prefixTable (x leaf : Word) : Word :=
  sndWord (leaf.foldl (fun st b =>
    let pref := fstWord st; let tbl := sndWord st
    let tbl' := if b then pairWord (pairWord x pref) tbl else tbl
    pairWord (pref ++ [b]) tbl') (pairWord [] []))

/-- Specification of `prefixTable`: every entry has the form `pairWord x (leaf.take r)` with
`r < leaf.length` and `leaf[r] = true`, and conversely every such entry is present. -/
theorem prefixTable_spec (x leaf : Word) :
    (∀ w ∈ decodeWordList (prefixTable x leaf),
      ∃ (r : Nat) (hr : r < leaf.length), leaf[r] = true ∧ w = pairWord x (leaf.take r)) ∧
    (∀ (r : Nat) (hr : r < leaf.length),
      (decodeWordList (prefixTable x leaf)).contains (pairWord x (leaf.take r)) = leaf[r]) ∧
    (prefixTable x leaf).length ≤ leaf.length * (4 * x.length + 2 * leaf.length + 4) := by
  let stepT : Word → Bool → Word := fun st b =>
    let pref := fstWord st; let tbl := sndWord st
    let tbl' := if b then pairWord (pairWord x pref) tbl else tbl
    pairWord (pref ++ [b]) tbl'
  suffices hgen : ∀ (bs pref : Word) (acc : List Word),
      let st := bs.foldl stepT (pairWord pref (encodeWordList acc))
      ∃ added : List Word, st = pairWord (pref ++ bs) (encodeWordList (added ++ acc)) ∧
        (∀ w ∈ added, ∃ (r : Nat) (hr : r < bs.length), bs[r] = true ∧ w = pairWord x (pref ++ bs.take r)) ∧
        (∀ (r : Nat) (hr : r < bs.length), added.contains (pairWord x (pref ++ bs.take r)) = bs[r]) ∧
        (encodeWordList added).length ≤ bs.length * (4 * x.length + 2 * (pref.length + bs.length) + 4) by
    obtain ⟨added, hst, hmem, hcont, hlen⟩ := hgen leaf [] []
    simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at hst hmem hcont hlen
    have hpt : prefixTable x leaf = encodeWordList added := by
      change sndWord (leaf.foldl stepT (pairWord [] (encodeWordList []))) = encodeWordList added
      rw [hst, sndWord_pairWord]
    rw [hpt, decodeWordList_encodeWordList]
    exact ⟨hmem, hcont, hlen⟩
  intro bs; induction bs with
  | nil =>
      intro pref acc
      exact ⟨[], by simp, fun _ h => (by cases h), fun r hr => (by simp at hr), by simp⟩
  | cons b bs ih =>
      intro pref acc
      simp only [List.foldl_cons, stepT, fstWord_pairWord, sndWord_pairWord]
      have hacc_eq : (if b = true then pairWord (pairWord x pref) (encodeWordList acc) else encodeWordList acc) =
          encodeWordList (if b then pairWord x pref :: acc else acc) := by cases b <;> rfl
      rw [hacc_eq]
      obtain ⟨added, hst, hmem, hcont, hlen⟩ := ih (pref ++ [b]) (if b then pairWord x pref :: acc else acc)
      let added' := if b then added ++ [pairWord x pref] else added
      have hst' : pairWord (pref ++ [b] ++ bs) (encodeWordList (added ++ if b then pairWord x pref :: acc else acc)) =
          pairWord (pref ++ (b :: bs)) (encodeWordList (added' ++ acc)) := by
        cases b <;> simp [added', List.append_assoc]
      refine ⟨added', hst.trans hst', ?_, ?_, ?_⟩
      · intro w hw
        cases b with
        | false =>
            simp only [added', Bool.false_eq_true, ↓reduceIte] at hw
            obtain ⟨r, hr, hbr, rfl⟩ := hmem w hw
            exact ⟨r + 1, by simp; omega, by simpa using hbr, by simp [List.append_assoc]⟩
        | true =>
            simp only [added', ↓reduceIte, List.mem_append, List.mem_singleton] at hw
            rcases hw with hw | rfl
            · obtain ⟨r, hr, hbr, rfl⟩ := hmem w hw
              exact ⟨r + 1, by simp; omega, by simpa using hbr, by simp [List.append_assoc]⟩
            · exact ⟨0, by simp, by simp, by simp⟩
      · intro r hr
        cases r with
        | zero =>
            simp only [List.take_zero, List.append_nil, List.getElem_cons_zero]
            have hnot_added : added.contains (pairWord x pref) = false := by
              cases hc : added.contains (pairWord x pref) with
              | false => rfl
              | true =>
                  obtain ⟨j, hj, _, heq⟩ := hmem _ (List.mem_of_elem_eq_true hc)
                  have h2 := (pairWord_inj heq).2
                  have hlen_eq := congrArg List.length h2
                  simp only [List.length_append, List.length_singleton, List.length_take] at hlen_eq
                  omega
            cases b with
            | false => simp only [added', Bool.false_eq_true, ↓reduceIte]; exact hnot_added
            | true => simp [added', List.contains_eq_mem]
        | succ r =>
            have hr' : r < bs.length := by simp at hr; omega
            have hneq : pairWord x (pref ++ (b :: bs).take (r + 1)) ≠ pairWord x pref := by
              intro h; have h2 := (pairWord_inj h).2
              have hl := congrArg List.length h2
              simp only [List.length_append, List.length_take, List.length_cons] at hl
              omega
            have htake : pref ++ (b :: bs).take (r + 1) = (pref ++ [b]) ++ bs.take r := by
              simp [List.take_succ_cons, List.append_assoc]
            rw [htake]
            have hc := hcont r hr'
            cases b with
            | false => simp only [added', Bool.false_eq_true, ↓reduceIte]; exact hc
            | true =>
                simp only [added', ↓reduceIte, List.contains_eq_mem, List.mem_append,
                  List.mem_singleton]
                have hneq' : pairWord x (pref ++ [true] ++ bs.take r) ≠ pairWord x pref := by
                  rw [← htake]; exact hneq
                simp only [hneq', or_false]
                simpa [List.contains_eq_mem] using hc
      · have happ : ∀ a c : List Word,
            (encodeWordList (a ++ c)).length = (encodeWordList a).length + (encodeWordList c).length := by
          intro a; induction a with | nil => intro _; simp | cons z zs ih' => intro c; simp [ih']; omega
        have hlen' : (encodeWordList added).length ≤
            bs.length * (4 * x.length + 2 * (pref.length + (bs.length + 1)) + 4) := by
          simp only [List.length_append, List.length_singleton] at hlen
          have : pref.length + 1 + bs.length = pref.length + (bs.length + 1) := by omega
          rwa [this] at hlen
        cases hb : b with
        | false => simp only [added', hb, Bool.false_eq_true, ↓reduceIte, List.length_cons]; nlinarith
        | true =>
            simp only [added', hb, ↓reduceIte, happ, encodeWordList_cons, encodeWordList_nil,
              pairWord_length, List.length_nil, List.length_cons]
            nlinarith

/-- `prefixTable` is `PolyFn`. -/
theorem polyFn_prefixTable {xF lF : Word → Word} (hx : PolyFn xF) (hl : PolyFn lF) :
    PolyFn (fun u => prefixTable (xF u) (lF u)) := by
  obtain ⟨cx, hcx⟩ := polyFn_length_bound hx
  obtain ⟨cl, hcl⟩ := polyFn_length_bound hl
  obtain ⟨c1, hc1⟩ := polyBound_add_le cx cx; obtain ⟨c2, hc2⟩ := polyBound_add_le c1 c1
  obtain ⟨c3, hc3⟩ := polyBound_add_le c2 cl; obtain ⟨c4, hc4⟩ := polyBound_add_le c3 cl
  obtain ⟨c5, hc5⟩ := polyBound_add_le c4 6
  obtain ⟨c6, hc6⟩ := polyBound_mul_le cl c5
  obtain ⟨c7, hc7⟩ := polyBound_add_le cl cl; obtain ⟨c8, hc8⟩ := polyBound_add_le c7 c6
  obtain ⟨c9, hc9⟩ := polyBound_add_le c8 4
  let stepT : Word → Bool → Word → Word := fun st b u =>
    let pref := fstWord st; let tbl := sndWord st
    let tbl' := if b then pairWord (pairWord (xF u) pref) tbl else tbl
    pairWord (pref ++ [b]) tbl'
  have hstepT : PolyFn (fun p => stepT (fstWord p) (wordToBool (fstWord (sndWord p))) (sndWord (sndWord p))) := by
    have hst := polyFn_fst polyFn_id
    have hb := polyFn_fst (polyFn_snd polyFn_id)
    have hu := polyFn_snd (polyFn_snd polyFn_id)
    have hpref := polyFn_fst hst; have htbl := polyFn_snd hst
    have htbl' := polyFn_ite hb (polyFn_pair (polyFn_pair (polyFn_comp hx hu) hpref) htbl) htbl
    have hpref' := polyFn_ite hb (polyFn_append hpref (polyFn_const [true]))
      (polyFn_append hpref (polyFn_const [false]))
    have h := polyFn_pair hpref' htbl'
    convert h using 1; funext p
    cases wordToBool (fstWord (sndWord p)) <;> simp [stepT]
  have hfold := polyFn_bitFold hl (polyFn_const (pairWord [] [])) hstepT ⟨c9, fun u k _ => by
    have hst : ((lF u).take k).foldl (fun s b => stepT s b u) (pairWord [] []) =
        pairWord ((lF u).take k) (prefixTable (xF u) ((lF u).take k)) := by
      have hfst : ∀ (bs pref tbl : Word),
          fstWord (bs.foldl (fun s b => stepT s b u) (pairWord pref tbl)) = pref ++ bs := by
        intro bs; induction bs with
        | nil => intro pref tbl; simp
        | cons b bs ih =>
            intro pref tbl
            simp only [List.foldl_cons, stepT, fstWord_pairWord, sndWord_pairWord]; rw [ih]; simp
      have hisp : ∀ (bs pref tbl : Word),
          ∃ a c, bs.foldl (fun s b => stepT s b u) (pairWord pref tbl) = pairWord a c := by
        intro bs; induction bs with
        | nil => intro pref tbl; exact ⟨pref, tbl, rfl⟩
        | cons b bs ih =>
            intro pref tbl
            simp only [List.foldl_cons, stepT, fstWord_pairWord, sndWord_pairWord]; exact ih _ _
      obtain ⟨a, c, heq⟩ := hisp ((lF u).take k) [] []
      have ha : a = (lF u).take k := by
        have := hfst ((lF u).take k) [] []; rw [heq, fstWord_pairWord, List.nil_append] at this; exact this
      have hc : c = prefixTable (xF u) ((lF u).take k) := by
        unfold prefixTable; rw [← sndWord_pairWord a c, ← heq]
      rw [heq, ha, hc]
    rw [hst, pairWord_length]
    have htk : ((lF u).take k).length ≤ polyBound cl u.length := by
      simp only [List.length_take]; exact le_trans (Nat.min_le_right _ _) (hcl u)
    have hpt_le := (prefixTable_spec (xF u) ((lF u).take k)).2.2
    have h2 : 4 * (xF u).length + 2 * ((lF u).take k).length + 4 ≤ polyBound c5 u.length := by
      have := hcx u; have := hc1 u.length; have := hc2 u.length; have := hc3 u.length
      have := hc4 u.length; have := hc5 u.length; have : 6 ≤ polyBound 6 u.length := by simp [polyBound]
      omega
    have h3 : ((lF u).take k).length * (4 * (xF u).length + 2 * ((lF u).take k).length + 4) ≤
        polyBound c6 u.length := le_trans (Nat.mul_le_mul htk h2) (hc6 u.length)
    have := hc7 u.length; have := hc8 u.length; have := hc9 u.length
    have : 4 ≤ polyBound 4 u.length := by simp [polyBound]
    omega⟩
  exact polyFn_snd hfold

/-- Stage transition for Separation 5 (`tt ⊊ T`): uses constructive binary halving to find an
unqueried leaf `leaf` of length `|x_e|`, installs its pointer-chasing path in `ptbl`, evaluates
`E_e` on `ptbl ++ tbl`, and flips the leaf bit `pairWord x_e leaf`. -/
def stepSep5 (arg : Word) : Word :=
  let eW := fstWord arg
  let xe := fstWord (sndWord arg)
  let bud := fstWord (sndWord (sndWord arg))
  let tbl := sndWord (sndWord (sndWord arg))
  let pQ := fstWord (fstWord eW)
  let pE := sndWord (fstWord eW)
  let qx := simOut pQ xe bud
  let leaf := findMissingLeaf xe qx
  let ptbl := prefixTable xe leaf
  let combTbl := encodeWordList (decodeWordList ptbl ++ decodeWordList tbl)
  let ans := (decodeWordList qx).map (fun q => (decodeWordList combTbl).contains q)
  let out := simOut pE (pairWord xe ans) bud
  if wordToBool out then ptbl else pairWord (pairWord xe leaf) ptbl

/-- `stepSep5` is `PolyFn`. -/
theorem polyFn_stepSep5 : PolyFn stepSep5 := by
  have heW := polyFn_fst polyFn_id
  have hxe := polyFn_fst (polyFn_snd polyFn_id)
  have hbud := polyFn_fst (polyFn_snd (polyFn_snd polyFn_id))
  have htbl := polyFn_snd (polyFn_snd (polyFn_snd polyFn_id))
  have hpQ := polyFn_fst (polyFn_fst heW); have hpE := polyFn_snd (polyFn_fst heW)
  have hqx := polyFn_simOut hpQ hxe hbud
  have hleaf := polyFn_findMissingLeaf hxe hqx
  have hptbl := polyFn_prefixTable hxe hleaf
  have hcomb := polyFn_wordListAppend hptbl htbl
  have hans := polyFn_evalTable hcomb hqx
  have hout := polyFn_simOut hpE (polyFn_pair hxe hans) hbud
  have h := polyFn_ite hout hptbl (polyFn_pair (polyFn_pair hxe hleaf) hptbl)
  convert h using 1; funext arg; simp [stepSep5]

/-- Base language `A` in `E` for Separation 5 (`tt ⊊ T`). -/
def sep5Base : Lang := diagLang 8 stepSep5

/-- Adaptive pointer-chasing target `B = chaseLang sep5Base` in `E`. -/
def sep5Chase : Lang := chaseLang sep5Base

/-- Flagship Separation 5: `≤_{tt}^p ⊊ ≤_T^p` unconditionally in `E` via adaptive pointer-chasing
and constructive binary halving leaf avoidance. -/
theorem sep_tt_strict_T_in_E :
    ∃ A B : Lang, InE A ∧ InE B ∧ RedT B A ∧ ¬ RedTT B A := by
  have hband : ∀ i tbl w,
      w ∈ decodeWordList (stepSep5 (pairWord (natToWord i)
        (pairWord (List.replicate (stageLenFrom 8 i) false)
          (pairWord (List.replicate (2 ^ stageLenFrom 8 i) false) tbl)))) →
      stageLenFrom 8 i ≤ w.length ∧ w.length < stageLenFrom 8 (i + 1) := by
    intro i tbl w hw
    have h8 : 8 ≤ stageLenFrom 8 i := base_le_stageLenFrom 8 i
    have hlt := linear_lt_two_pow h8
    simp only [stepSep5, fstWord_pairWord, sndWord_pairWord] at hw
    let xe := List.replicate (stageLenFrom 8 i) false
    let leaf := findMissingLeaf xe (simOut (fstWord (fstWord (natToWord i))) xe
      (List.replicate (2 ^ stageLenFrom 8 i) false))
    have hleaf_len : leaf.length = stageLenFrom 8 i := by
      simpa [xe] using (findMissingLeaf_spec xe _).1
    split_ifs at hw
    · obtain ⟨r, hr, _, rfl⟩ := (prefixTable_spec xe leaf).1 w hw
      simp only [pairWord_length, xe, List.length_replicate, List.length_take, stageLenFrom]
      omega
    · rw [decodeWordList_unpair (unpairWord_pairWord _ _)] at hw
      rcases List.mem_cons.mp hw with rfl | hrest
      · have hl := (findMissingLeaf_spec xe (simOut (fstWord (fstWord (natToWord i))) xe
          (List.replicate (2 ^ stageLenFrom 8 i) false))).1
        simp only [xe, List.length_replicate] at hl
        simp only [pairWord_length, List.length_replicate, hl, stageLenFrom]; omega
      · obtain ⟨r, hr, _, rfl⟩ := (prefixTable_spec xe leaf).1 w hrest
        simp only [pairWord_length, xe, List.length_replicate, List.length_take, stageLenFrom]
        omega
  have hsz : ∃ ca, ∀ i tbl,
      (encodeWordList (decodeWordList (stepSep5 (pairWord (natToWord i)
        (pairWord (List.replicate (stageLenFrom 8 i) false)
          (pairWord (List.replicate (2 ^ stageLenFrom 8 i) false) tbl)))))).length ≤
        polyBound ca (stageLenFrom 8 i) := by
    refine ⟨4, fun i tbl => ?_⟩
    have h8 : 8 ≤ stageLenFrom 8 i := base_le_stageLenFrom 8 i
    have hdec : ∀ r : Word, (encodeWordList (decodeWordList r)).length ≤ r.length := by
      intro r; induction hn : r.length using Nat.strong_induction_on generalizing r with
      | _ n ih =>
          cases hu : unpairWord r with
          | none => rw [decodeWordList_of_unpair_none hu]; simp
          | some p =>
              rcases p with ⟨a, rest⟩
              rw [decodeWordList_unpair hu, encodeWordList_cons]
              have hs := unpairWord_sound hu; have hlt := sndWord_length_lt_of_unpair hu
              have h1 := ih rest.length (by omega) rest rfl
              have hrlen : r.length = 2 * a.length + rest.length + 1 := by rw [hs, pairWord_length]
              rw [pairWord_length]; omega
    simp only [stepSep5, fstWord_pairWord, sndWord_pairWord]
    let xe := List.replicate (stageLenFrom 8 i) false
    let leaf := findMissingLeaf xe (simOut (fstWord (fstWord (natToWord i))) xe
      (List.replicate (2 ^ stageLenFrom 8 i) false))
    have hleaf_len : leaf.length = stageLenFrom 8 i := by
      simpa [xe] using (findMissingLeaf_spec xe _).1
    have hpt_le : (prefixTable xe leaf).length ≤
        stageLenFrom 8 i * (4 * stageLenFrom 8 i + 2 * stageLenFrom 8 i + 4) := by
      simpa [xe, hleaf_len] using (prefixTable_spec xe leaf).2.2
    have hsq : stageLenFrom 8 i * stageLenFrom 8 i ≥ 64 := by nlinarith
    have hcb : stageLenFrom 8 i * stageLenFrom 8 i * stageLenFrom 8 i ≥ 512 := by nlinarith
    have hpow4 : stageLenFrom 8 i ^ 4 =
        stageLenFrom 8 i * stageLenFrom 8 i * stageLenFrom 8 i * stageLenFrom 8 i := by ring
    split_ifs
    · have h1 := hdec (prefixTable xe leaf)
      have h2 : stageLenFrom 8 i * (4 * stageLenFrom 8 i + 2 * stageLenFrom 8 i + 4) =
          6 * (stageLenFrom 8 i * stageLenFrom 8 i) + 4 * stageLenFrom 8 i := by ring
      have h3 : stageLenFrom 8 i ^ 4 ≥ 64 * (stageLenFrom 8 i * stageLenFrom 8 i) := by nlinarith
      unfold polyBound; nlinarith
    · have h1 := hdec (pairWord (pairWord xe leaf) (prefixTable xe leaf))
      simp only [pairWord_length, xe, List.length_replicate, hleaf_len] at h1
      have h2 : stageLenFrom 8 i * (4 * stageLenFrom 8 i + 2 * stageLenFrom 8 i + 4) =
          6 * (stageLenFrom 8 i * stageLenFrom 8 i) + 4 * stageLenFrom 8 i := by ring
      have h3 : stageLenFrom 8 i ^ 4 ≥ 64 * (stageLenFrom 8 i * stageLenFrom 8 i) := by nlinarith
      unfold polyBound; nlinarith
  have hA_inE : InE sep5Base := inE_diagLang (le_refl 8) polyFn_stepSep5 hsz
  have hB_inE : InE sep5Chase := by
    obtain ⟨ca, fn, hfn, hspec⟩ := polyFn_diagLang_padded (le_refl 8) polyFn_stepSep5 hsz
    let K := (3 + 1 + 2) * (ca + 4)
    let chaseStep : Word → Bool → Word → Word := fun p _ xp =>
      p ++ [wordToBool (fn (pairWord (pairWord (fstWord xp) p) (sndWord xp)))]
    have hchaseStep : PolyFn (fun q =>
        chaseStep (fstWord q) (wordToBool (fstWord (sndWord q))) (sndWord (sndWord q))) := by
      have hp := polyFn_fst polyFn_id
      have hxp := polyFn_snd (polyFn_snd polyFn_id)
      have hbit := polyFn_comp hfn (polyFn_pair (polyFn_pair (polyFn_fst hxp) hp) (polyFn_snd hxp))
      have h := polyFn_ite hbit (polyFn_append hp (polyFn_const [true]))
        (polyFn_append hp (polyFn_const [false]))
      convert h using 1; funext q
      simp only [chaseStep]
      cases wordToBool (fn (pairWord (pairWord (fstWord (sndWord (sndWord q))) (fstWord q))
        (sndWord (sndWord (sndWord q))))) <;> rfl
    have hlen_inv : ∀ (xp bs p : Word),
        (bs.foldl (fun acc b => chaseStep acc b xp) p).length = p.length + bs.length := by
      intro xp bs; induction bs with
      | nil => intro _; simp
      | cons _ bs ih =>
          intro p; rw [List.foldl_cons, ih]
          simp only [chaseStep, List.length_append, List.length_singleton]
          simp only [List.length_cons]; omega
    have hpath := polyFn_bitFold (polyFn_fst polyFn_id) (polyFn_const []) hchaseStep ⟨1, fun xp k _ => by
      rw [hlen_inv]; simp only [List.length_nil, Nat.zero_add, List.length_take, polyBound, Nat.pow_one]
      have := fstWord_length_le xp; omega⟩
    have hfin := polyFn_comp hfn (polyFn_pair (polyFn_pair (polyFn_fst polyFn_id) hpath) (polyFn_snd polyFn_id))
    have hE := inE_of_polyFn_padExp K hfin
    have heq : (fun x => wordToBool
        (fn (pairWord (pairWord (fstWord (padExpWord K x))
          ((fstWord (padExpWord K x)).foldl (fun p b => chaseStep p b (padExpWord K x)) []))
          (sndWord (padExpWord K x))))) = sep5Chase := by
      funext x
      obtain ⟨hd1, hd2⟩ := expPad_dominates_linear ca 3 1 x.length
      simp only [padExpWord, fstWord_pairWord, sndWord_pairWord]
      let pad := List.replicate (2 ^ (K * x.length + K)) false
      have hpad_ok : ∀ p : Word, p.length ≤ x.length →
          wordToBool (fn (pairWord (pairWord x p) pad)) = sep5Base (pairWord x p) := by
        intro p hp
        have hplen : (pairWord x p).length ≤ 3 * x.length + 1 := by rw [pairWord_length]; omega
        exact hspec (pairWord x p) pad
          (by simp only [pad, List.length_replicate]; exact le_trans (Nat.pow_le_pow_right (by omega) hplen) hd1)
          (by simp only [pad, List.length_replicate]
              exact le_trans (Nat.mul_le_mul (by omega) (polyBound_mono_n hplen)) hd2)
      have hfold_chase : ∀ (bs : Word) (m : Nat), m + bs.length ≤ x.length →
          bs.foldl (fun p b => chaseStep p b (pairWord x pad)) (chasePath sep5Base x m) =
            chasePath sep5Base x (m + bs.length) := by
        intro bs; induction bs with
        | nil => intro m _; simp
        | cons b bs ih =>
            intro m hm
            rw [List.foldl_cons]
            have houter : chaseStep (chasePath sep5Base x m) b (pairWord x pad) =
                chasePath sep5Base x m ++ [wordToBool (fn (pairWord (pairWord x (chasePath sep5Base x m)) pad))] := by
              simp [chaseStep]
            rw [houter, hpad_ok (chasePath sep5Base x m) (by simp at hm ⊢; omega)]
            have hstep : chasePath sep5Base x m ++ [sep5Base (pairWord x (chasePath sep5Base x m))] =
                chasePath sep5Base x (m + 1) := rfl
            rw [hstep, ih (m + 1) (by simp at hm; omega)]
            congr 1; simp; omega
      have hpath_eq := hfold_chase x 0 (by omega)
      simp only [Nat.zero_add, chasePath] at hpath_eq
      change wordToBool (fn (pairWord (pairWord x
        (x.foldl (fun p b => chaseStep p b (pairWord x pad)) [])) pad)) = _
      rw [hpath_eq, hpad_ok (chasePath sep5Base x x.length) (by simp)]; rfl
    simpa [heq] using hE
  have hredT : RedT sep5Chase sep5Base := redT_chaseLang sep5Base
  have hnredTT : ¬ RedTT sep5Chase sep5Base := by
    rintro ⟨Q, E, hQ, hE, hred⟩
    obtain ⟨e, pQ, pE, cQ, cE, _, hcode, hevQ, hevE, hQbd, hQlen, hEbd⟩ :=
      exists_stage_code_pair (base := 8) (le_refl 8) hQ hE 0
    let n := stageLenFrom 8 e
    let xe := List.replicate n false
    let bud := List.replicate (2 ^ n) false
    let tbl := stageTable 8 stepSep5 e
    have h8 : 8 ≤ n := base_le_stageLenFrom 8 e
    have hlt2 := linear_lt_two_pow h8
    have hsimQ : simOut (encodeProg pQ) xe bud = Q xe :=
      simOut_of_polyFn hevQ xe bud (by simpa [xe, bud] using le_of_lt hQbd)
    let leaf := findMissingLeaf xe (Q xe)
    have hleaf_len : leaf.length = n := by simpa [xe] using (findMissingLeaf_spec xe (Q xe)).1
    have hleaf_miss : pairWord xe leaf ∉ decodeWordList (Q xe) :=
      (findMissingLeaf_spec xe (Q xe)).2 (by
        have h1 := decodeWordList_length_le (Q xe)
        simpa [xe] using lt_of_le_of_lt h1 hQlen)
    let ptbl := prefixTable xe leaf
    let combTbl := encodeWordList (decodeWordList ptbl ++ decodeWordList tbl)
    let ans0 := (decodeWordList (Q xe)).map (fun q => (decodeWordList combTbl).contains q)
    have hsimE : simOut (encodeProg pE) (pairWord xe ans0) bud = E (pairWord xe ans0) :=
      simOut_of_polyFn hevE (pairWord xe ans0) bud (by
        have : ans0.length ≤ (Q xe).length := by simp [ans0, decodeWordList_length_le]
        have hbd := le_of_lt (hEbd ans0 this)
        simpa only [bud, List.length_replicate] using hbd)
    have hstep_eq : stepSep5 (pairWord (natToWord e) (pairWord xe (pairWord bud tbl))) =
        if wordToBool (E (pairWord xe ans0)) then ptbl else pairWord (pairWord xe leaf) ptbl := by
      simp only [stepSep5, fstWord_pairWord, sndWord_pairWord, hcode, hsimQ, leaf, ptbl, combTbl, ans0, hsimE]
    -- 1. Show `sep5Base (pairWord xe (leaf.take r)) = leaf[r]` for all `r < n`, hence `chasePath sep5Base xe n = leaf`!
    have hpref_bit : ∀ (r : Nat) (hr : r < n),
        sep5Base (pairWord xe (leaf.take r)) = leaf[r]'(by omega) := by
      intro r hr
      have h1 := diagLang_eq_stageAdded (le_refl 8) hband (e := e) (w := pairWord xe (leaf.take r))
        (by simp [xe, n, pairWord_length]; omega)
        (by dsimp only [n] at hlt2; simp [xe, n, pairWord_length, List.length_take, stageLenFrom]; omega)
      change sep5Base (pairWord xe (leaf.take r)) = _ at h1
      rw [h1, hstep_eq]
      have hneq : pairWord xe (leaf.take r) ≠ pairWord xe leaf := by
        intro h; have h2 := (pairWord_inj h).2
        have hl := congrArg List.length h2; simp [hleaf_len] at hl; omega
      have hcont := (prefixTable_spec xe leaf).2.1 r (by omega)
      split_ifs
      · exact hcont
      · rw [decodeWordList_unpair (unpairWord_pairWord _ _)]
        simp only [List.contains_cons, beq_eq_false_iff_ne.mpr hneq, Bool.false_or]
        exact hcont
    have hchase : ∀ m ≤ n, chasePath sep5Base xe m = leaf.take m := by
      intro m; induction m with
      | zero => intro _; simp [chasePath]
      | succ m ih =>
          intro hm
          rw [chasePath, ih (by omega), hpref_bit m (by omega), List.take_succ_eq_append_getElem (by omega)]
    have hchase_n : chasePath sep5Base xe n = leaf := by
      rw [hchase n (le_refl _), List.take_of_length_le (by omega)]
    -- 2. Show `sep5Base q = (decodeWordList combTbl).contains q` for all `q ∈ decodeWordList (Q xe)`!
    have hmap_eq : (decodeWordList (Q xe)).map sep5Base = ans0 := by
      apply List.map_congr_left; intro q hq
      have hq_lt : q.length < stageLenFrom 8 (e + 1) := lt_trans (decodeWordList_mem_length_lt hq) hQlen
      have hne_leaf : q ≠ pairWord xe leaf := fun h => hleaf_miss (h ▸ hq)
      simp only [combTbl, decodeWordList_encodeWordList, List.contains_eq_mem, List.mem_append]
      by_cases hlt : q.length < stageLenFrom 8 e
      · have h1 := diagLang_eq_stageTable_of_lt (le_refl 8) hband hlt
        have hnot_pt : q ∉ decodeWordList ptbl := by
          intro hm; obtain ⟨r, hr, _, rfl⟩ := (prefixTable_spec xe leaf).1 q hm
          simp only [pairWord_length, xe, List.length_replicate, n] at hlt; omega
        change sep5Base q = (decodeWordList tbl).contains q at h1
        rw [h1, List.contains_eq_mem]; simp [hnot_pt]
      · have h1 := diagLang_eq_stageAdded (le_refl 8) hband (e := e) (w := q) (by omega) hq_lt
        change sep5Base q = _ at h1
        rw [h1, hstep_eq]
        have hnot_t : q ∉ decodeWordList tbl := by
          intro hm
          have hlt_t : ∀ k w, w ∈ decodeWordList (stageTable 8 stepSep5 k) → w.length < stageLenFrom 8 k := by
            intro k; induction k with
            | zero => intro w hw; simp [stageTable] at hw
            | succ k ih =>
                intro w hw
                simp only [stageTable, decodeWordList_encodeWordList, List.mem_append] at hw
                rcases hw with hnew | hold
                · exact (hband k _ w hnew).2
                · exact lt_trans (ih w hold) (stageLenFrom_strictMono (Nat.lt_succ_self k))
          have := hlt_t e q hm; omega
        split_ifs
        · simp [List.contains_eq_mem, hnot_t]
        · rw [decodeWordList_unpair (unpairWord_pairWord _ _)]
          simp [List.contains_eq_mem, hne_leaf, hnot_t]
    -- 3. Evaluate `sep5Chase xe = sep5Base (pairWord xe leaf) = !wordToBool (E (pairWord xe ans0))`!
    have hnot_leaf_pt : pairWord xe leaf ∉ decodeWordList ptbl := by
      intro hm; obtain ⟨r, hr, _, heq⟩ := (prefixTable_spec xe leaf).1 _ hm
      have h2 := (pairWord_inj heq).2
      have hl := congrArg List.length h2; simp [hleaf_len] at hl; omega
    have hBxe : sep5Chase xe = !wordToBool (E (pairWord xe ans0)) := by
      unfold sep5Chase chaseLang
      simp only [xe, List.length_replicate]
      rw [hchase_n]
      have h1 := diagLang_eq_stageAdded (le_refl 8) hband (e := e) (w := pairWord xe leaf)
        (by simp [xe, n, pairWord_length]; omega)
        (by dsimp only [n] at hlt2; simp [xe, n, pairWord_length, hleaf_len, stageLenFrom]; omega)
      change sep5Base (pairWord xe leaf) = _ at h1
      rw [h1, hstep_eq]
      cases wordToBool (E (pairWord xe ans0)) with
      | true => simp [List.contains_eq_mem, hnot_leaf_pt]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [decodeWordList_unpair (unpairWord_pairWord _ _)]
          simp [List.contains_eq_mem]
    have hred_xe := hred xe
    rw [hBxe, hmap_eq] at hred_xe
    cases h : wordToBool (E (pairWord xe ans0)) <;> (rw [h] at hred_xe; cases hred_xe)
  exact ⟨sep5Base, sep5Chase, hA_inE, hB_inE, hredT, hnredTT⟩

/-- Flagship Theorem 1 (Ladner–Lynch–Selman 1974): unconditional constructive diagonalization in
`E = DTIME(2^{O(n)})` establishing every strict separation and pairwise incomparability in the
polynomial-time reducibility lattice (`m ⊊ 1-tt`, `1-tt ⊈ pos`, `ctt ⊥ dtt`, `k-tt ⊊ (k+1)-tt` for
all `k ≥ 1`, `dtt/ctt ⊈ btt`, `btt ⊊ tt`, and `tt ⊊ T`). -/
theorem exp_diagonal_separations_all :
    (∃ A : Lang, InE A ∧ InE (complLang A) ∧ Red1TT (complLang A) A ∧ ¬ RedPosTT (complLang A) A) ∧
    (∃ A B : Lang, InE A ∧ InE B ∧ Red1TT A B ∧ ¬ RedM A B) ∧
    (∃ A₁ B₁ A₂ B₂ : Lang, InE A₁ ∧ InE B₁ ∧ InE A₂ ∧ InE B₂ ∧
      RedCTT A₁ B₁ ∧ ¬ RedDTT A₁ B₁ ∧ ¬ RedM A₁ B₁ ∧
      RedDTT A₂ B₂ ∧ ¬ RedCTT A₂ B₂ ∧ ¬ RedM A₂ B₂) ∧
    (∀ k : Nat, 1 ≤ k → ∃ A B : Lang, InE A ∧ InE B ∧ RedKTT (k + 1) A B ∧ ¬ RedKTT k A B) ∧
    (∃ A B : Lang, InE A ∧ InE B ∧ RedDTT A B ∧ RedPosTT A B ∧ RedTT A B ∧ ¬ RedBTT A B) ∧
    (∃ A B : Lang, InE A ∧ InE B ∧ RedCTT A B ∧ ¬ RedBTT A B) ∧
    (∃ A B : Lang, InE A ∧ InE B ∧ RedT B A ∧ ¬ RedTT B A) :=
  ⟨sep_1tt_not_pos_in_E, sep_m_strict_1tt_in_E, sep_ctt_dtt_incomparable_in_E,
   sep_ktt_strict_succ_in_E, sep_dtt_not_btt_in_E, sep_ctt_not_btt_in_E, sep_tt_strict_T_in_E⟩

end PNP.LLS74ExpDiagonalSeparationCore


