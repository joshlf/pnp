/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Nat.Pairing
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Berman78TallyDensityAndSelfRedCore
import PNP.Berman78TreePruningAndTallyCollapseCore

/-!
# Berman (1978): `E`-Hard Exponential Density, Non-Sparsity, and Sharpness Theorems

This module formalizes Flagship Theorem 2 and Flagship Theorem 3 of Piotr Berman,
*"Relationship between density and deterministic complexity of NP-complete languages"*
(*Automata, Languages and Programming*, 5th ICALP '78, LNCS Vol. 62, pp. 63–71, 1978,
`doi:10.1007/3-540-08860-1_6`).

## Main Components

1. **Berman's Self-Diagonalizing `E`-Language (`Section 1`):**
   - For every input `x` of length `n`, extracts `code := stageCodeWord x = natToBits (Nat.unpair n).1`
     and simulates `decodeProg (bitsToNat code)` on all `w ∈ {0, 1}^n` for `2^n` steps.
   - **Case A (collision on `{0, 1}^n`):** If distinct `u ≠ v` in `{0, 1}^n` produce identical
     simulated outputs, `bermanDiagLang` accepts the first colliding `u₀` and rejects all other
     words of length `n` (including its partner `v₀`), immediately refuting `code` as a `≤_m^p`
     reduction to ANY target language `S`.
   - **Case B (injectivity on `{0, 1}^n`):** Otherwise, `bermanDiagLang` accepts every word in
     `{0, 1}^n`, forcing any target language `S` receiving a `≤_m^p`-reduction from `bermanDiagLang`
     to contain all `2^n` distinct images of `{0, 1}^n` within polynomial length `c * (n + 1)^d`.
   - Compiles `bermanDiagLang` into a concrete `WProg` (`bermanDiagProg`) running in
     `DTIME(2^{O(n)})`, proving `InE bermanDiagLang`.
2. **Berman's `E`-Hard Exponential Density & Non-Sparsity Theorems (`Section 2`):**
   - `berman78_diag_forces_injective_or_refutes`: exact dichotomy on every stage slice.
   - `berman78_E_hard_exp_density`: every `≤_m^p`-hard language for `InE` has `HasExpDensity S`
     (`∃ c d, ∀ N, ∃ n ≥ N, 2^n ≤ censusLe S (c * (n + 1)^d)`).
   - `berman78_E_hard_not_sparse`: no `≤_m^p`-hard language for `InE` is sparse.
   - `berman78_E_hard_not_tally` & `berman78_E_hard_not_cosparse`: neither sparse, nor tally,
     nor co-sparse sets can be `≤_m^p`-hard for `InE`.
3. **Sharpness Theorems and Kernel-Checked `decide`/`rfl` Witnesses (`Section 3`):**
   - **Non-Tally Exponential Frontier Blowup (`non_tally_frontier_exp_blowup`):** explicit linear-size
     `2n`-variable `CNF` family (`markerCNF n`) whose breadth-first self-reducibility frontier reaches
     exact cardinality `2^n` when deduplicating under the identity reduction without a tally target.
   - **Dense `E`-Complete Set (`universalELang_complete_and_dense`):** concrete universal language
     `universalELang` proved `IsMComplete InE universalELang` and hence exponentially dense and
     neither sparse nor co-sparse, contrasted with `Red1TT S (complLang S)`.
   - **Kernel-checked witnesses:** concrete 3-variable SAT and UNSAT `CNF` formulas verified through
     `bermanPruneTree` against a concrete tally reduction, plus concrete `n = 3` collision and
     injectivity slice witnesses for Berman's diagonalizer.
-/

set_option autoImplicit false

namespace PNP.Berman78ExpHardDensityAndSharpnessTheorem

open PNP.Berman78TallyDensityAndSelfRedCore
open PNP.Berman78TreePruningAndTallyCollapseCore

/-! ## Section 1: Berman's Self-Diagonalizing `E`-Language (`bermanDiagLang ∈ InE`) -/

/-- Exact simulated output of `decodeProg (bitsToNat code)` on `[w]` within step budget `bud`,
matching `WProg.simProg` semantics (`true :: v` on halt with `v`, `[]` otherwise). -/
def simOutWord (code w : Word) (bud : Nat) : Word :=
  match decodeProg (bitsToNat code) with
  | none => []
  | some q =>
      match evalW bud q [w] with
      | none => []
      | some (v, _) => true :: v

/-- Output length of `simOutWord code w bud` is at most `w.length + bud + 1`. -/
theorem simOutWord_length_le (code w : Word) (bud : Nat) :
    (simOutWord code w bud).length ≤ w.length + bud + 1 := by
  unfold simOutWord
  cases decodeProg (bitsToNat code) with
  | none => simp
  | some q =>
      dsimp only
      cases hs : evalW bud q [w] with
      | none => simp
      | some r =>
          rcases r with ⟨v, u⟩
          have hl := evalW_length_le hs
          have hu := evalW_used_le hs
          simp only [envMaxLen, Nat.max_zero] at hl
          simp only [List.length_cons]
          omega

/-- Inner collision scan on `{0, 1}^n`: tests whether fixed `u` collides with any `v = fixedBits n j`
(`j < steps`) under `f : Word → Word`, updating `found` (`pairWord [true] u` on first hit). -/
def scanInner (f : Word → Word) (u : Word) : Nat → Word → Word → Word × Word
  | 0, curV, found => (curV, found)
  | k + 1, curV, found =>
      let found' :=
        if wordToBool (fstWord found) then found
        else if !(u == curV) && (f u == f curV) then pairWord [true] u
        else found
      scanInner f u k (nextLex curV) found'

/-- Outer collision scan on `{0, 1}^n`: scans `u = fixedBits n i` (`i < steps`), invoking
`scanInner f u (2^n)` for each `u`. -/
def scanOuter (f : Word → Word) (n : Nat) : Nat → Word → Word → Word × Word
  | 0, curU, found => (curU, found)
  | k + 1, curU, found =>
      let found' := (scanInner f curU (2 ^ n) (List.replicate n false) found).2
      scanOuter f n k (nextLex curU) found'

/-- Exact collision finder on slice `{0, 1}^n` for an arbitrary map `f : Word → Word`. -/
def findCollisionSlice (f : Word → Word) (n : Nat) : Word :=
  (scanOuter f n (2 ^ n) (List.replicate n false) (pairWord [false] [])).2

/-- Slice decision predicate for Berman's diagonalizer on an arbitrary map `f : Word → Word`. -/
def bermanDiagSlice (f : Word → Word) (n : Nat) (x : Word) : Bool :=
  let res := findCollisionSlice f n
  if wordToBool (fstWord res) then x == sndWord res else true

/-- Berman's (1978) concrete self-diagonalizing language `L_Berman`. -/
def bermanDiagLang (x : Word) : Bool :=
  bermanDiagSlice (fun w => simOutWord (stageCodeWord x) w (2 ^ x.length)) x.length x

/-- Helper: once `fstWord found = [true]`, `scanInner` never changes `found`. -/
theorem scanInner_found_stays (f : Word → Word) (u : Word) :
    ∀ (k : Nat) (curV found : Word), wordToBool (fstWord found) = true →
      (scanInner f u k curV found).2 = found
  | 0, _, _, _ => rfl
  | k + 1, curV, found, h => by
      simp only [scanInner, h, ↓reduceIte]
      exact scanInner_found_stays f u k (nextLex curV) found h

/-- Helper: once `fstWord found = [true]`, `scanOuter` never changes `found`. -/
theorem scanOuter_found_stays (f : Word → Word) (n : Nat) :
    ∀ (k : Nat) (curU found : Word), wordToBool (fstWord found) = true →
      (scanOuter f n k curU found).2 = found
  | 0, _, _, _ => rfl
  | k + 1, curU, found, h => by
      simp only [scanOuter, scanInner_found_stays f curU _ _ found h]
      exact scanOuter_found_stays f n k (nextLex curU) found h

/-- Soundness and completeness of `scanInner` over `fixedBits n j` (`j ∈ [start, start + k)`). -/
theorem scanInner_spec (f : Word → Word) (n : Nat) (u : Word) :
    ∀ (k start : Nat) (found : Word),
      start + k ≤ 2 ^ n →
      found = pairWord [false] [] →
      (let res := (scanInner f u k (fixedBits n start) found).2
       (res = pairWord [false] [] ∧
         ∀ j : Nat, start ≤ j → j < start + k → u ≠ fixedBits n j → f u ≠ f (fixedBits n j)) ∨
       (res = pairWord [true] u ∧
         ∃ j : Nat, start ≤ j ∧ j < start + k ∧ u ≠ fixedBits n j ∧ f u = f (fixedBits n j)))
  | 0, start, found, _, hf => Or.inl ⟨hf, fun j h1 h2 => by omega⟩
  | k + 1, start, found, hle, hf => by
      subst hf
      simp only [scanInner, fstWord_pairWord, wordToBool, Bool.false_eq_true, ↓reduceIte]
      by_cases hhit : (!(u == fixedBits n start) && (f u == f (fixedBits n start))) = true
      · simp only [hhit, ↓reduceIte]
        rw [scanInner_found_stays f u k _ (pairWord [true] u) (by simp [wordToBool])]
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at hhit
        exact Or.inr ⟨rfl, start, Nat.le_refl _, by omega, hhit.1, hhit.2⟩
      · have hhitF : (!(u == fixedBits n start) && (f u == f (fixedBits n start))) = false :=
          Bool.eq_false_iff.mpr hhit
        simp only [hhitF, Bool.false_eq_true, ↓reduceIte]
        cases k with
        | zero =>
            left
            refine ⟨rfl, fun j h1 h2 hne heq => ?_⟩
            have hj : j = start := by omega
            subst hj
            have htrue : (!(u == fixedBits n j) && (f u == f (fixedBits n j))) = true := by
              simp [beq_eq_false_iff_ne.mpr hne, heq]
            rw [htrue] at hhitF; cases hhitF
        | succ k' =>
            have hlt : start + 1 < 2 ^ n := by omega
            rw [nextLex_fixedBits hlt]
            rcases scanInner_spec f n u (k' + 1) (start + 1) (pairWord [false] []) (by omega) rfl with
              ⟨hres, hall⟩ | ⟨hres, j, hj1, hj2, hne, heq⟩
            · left
              refine ⟨hres, fun j h1 h2 hne heq => ?_⟩
              by_cases hjs : j = start
              · subst hjs
                have htrue : (!(u == fixedBits n j) && (f u == f (fixedBits n j))) = true := by
                  simp [beq_eq_false_iff_ne.mpr hne, heq]
                rw [htrue] at hhitF; cases hhitF
              · exact hall j (by omega) (by omega) hne heq
            · exact Or.inr ⟨hres, j, by omega, by omega, hne, heq⟩

/-- Soundness and completeness of `scanOuter` over `fixedBits n i` (`i ∈ [start, start + k)`). -/
theorem scanOuter_spec (f : Word → Word) (n : Nat) :
    ∀ (k start : Nat),
      start + k ≤ 2 ^ n →
      (let res := (scanOuter f n k (fixedBits n start) (pairWord [false] [])).2
       (res = pairWord [false] [] ∧
         ∀ i j : Nat, start ≤ i → i < start + k → j < 2 ^ n →
           fixedBits n i ≠ fixedBits n j → f (fixedBits n i) ≠ f (fixedBits n j)) ∨
       (∃ u v : Word, u.length = n ∧ v.length = n ∧ u ≠ v ∧ f u = f v ∧
         res = pairWord [true] u))
  | 0, start, _ => Or.inl ⟨rfl, fun i _ h1 h2 => by omega⟩
  | k + 1, start, hle => by
      simp only [scanOuter]
      rw [← fixedBits_zero n]
      rcases scanInner_spec f n (fixedBits n start) (2 ^ n) 0 (pairWord [false] []) (by omega) rfl with
        ⟨hres0, hall0⟩ | ⟨hres0, j, _, hj2, hne, heq⟩
      · rw [hres0]
        cases k with
        | zero =>
            left
            refine ⟨rfl, fun i j h1 h2 hj hne heq => ?_⟩
            have hi : i = start := by omega
            subst hi
            exact hall0 j (Nat.zero_le _) (by omega) hne heq
        | succ k' =>
            have hlt : start + 1 < 2 ^ n := by omega
            rw [nextLex_fixedBits hlt]
            rcases scanOuter_spec f n (k' + 1) (start + 1) (by omega) with
              ⟨hres1, hall1⟩ | ⟨u, v, hu, hv, hne, heq, hres1⟩
            · left
              refine ⟨hres1, fun i j h1 h2 hj hne heq => ?_⟩
              by_cases his : i = start
              · subst his; exact hall0 j (Nat.zero_le _) (by omega) hne heq
              · exact hall1 i j (by omega) (by omega) hj hne heq
            · exact Or.inr ⟨u, v, hu, hv, hne, heq, hres1⟩
      · rw [hres0, scanOuter_found_stays f n k _ (pairWord [true] (fixedBits n start))
          (by simp [wordToBool])]
        exact Or.inr ⟨fixedBits n start, fixedBits n j, fixedBits_length n start,
          fixedBits_length n j, hne, heq, rfl⟩

/-- Exact dichotomy of `findCollisionSlice f n`. -/
theorem findCollisionSlice_dichotomy (f : Word → Word) (n : Nat) :
    (findCollisionSlice f n = pairWord [false] [] ∧
      ∀ u v : Word, u.length = n → v.length = n → f u = f v → u = v) ∨
    (∃ u v : Word, u.length = n ∧ v.length = n ∧ u ≠ v ∧ f u = f v ∧
      findCollisionSlice f n = pairWord [true] u) := by
  unfold findCollisionSlice
  rw [← fixedBits_zero n]
  rcases scanOuter_spec f n (2 ^ n) 0 (by omega) with ⟨hres, hall⟩ | hcoll
  · left
    refine ⟨hres, fun u v hu hv heq => ?_⟩
    by_contra hne
    have hbu : bitsToNat u < 2 ^ n := by rw [← hu]; exact bitsToNat_lt_two_pow u
    have hbv : bitsToNat v < 2 ^ n := by rw [← hv]; exact bitsToNat_lt_two_pow v
    have h1 := hall (bitsToNat u) (bitsToNat v) (Nat.zero_le _) (by omega) hbv
    rw [fixedBits_bitsToNat hu, fixedBits_bitsToNat hv] at h1
    exact h1 hne heq
  · exact Or.inr hcoll

/-- Exact dichotomy of `bermanDiagSlice f n`. -/
theorem bermanDiagSlice_dichotomy (f : Word → Word) (n : Nat) :
    ((∀ u v : Word, u.length = n → v.length = n → f u = f v → u = v) ∧
      ∀ w : Word, w.length = n → bermanDiagSlice f n w = true) ∨
    (∃ u v : Word, u.length = n ∧ v.length = n ∧ f u = f v ∧
      bermanDiagSlice f n u = true ∧ bermanDiagSlice f n v = false) := by
  rcases findCollisionSlice_dichotomy f n with ⟨hres, hinj⟩ | ⟨u, v, hu, hv, hne, heq, hres⟩
  · left
    refine ⟨hinj, fun w _ => ?_⟩
    simp [bermanDiagSlice, hres, wordToBool]
  · right
    refine ⟨u, v, hu, hv, heq, ?_, ?_⟩
    · simp [bermanDiagSlice, hres, wordToBool]
    · simp [bermanDiagSlice, hres, wordToBool, beq_eq_false_iff_ne.mpr (Ne.symm hne)]

/-! ### Clean `evalW` Step Lemmas for Concrete Exponential-Time Compilation -/

private theorem evalW_var_of {f i : Nat} {env : List Word} (hf : 1 ≤ f) :
    evalW f (.var i) env = some (env.getD i [], 1) := by
  cases f with | zero => omega | succ _ => simp [evalW]

private theorem evalW_const_of {f : Nat} {w : Word} {env : List Word} (hf : w.length + 1 ≤ f) :
    evalW f (.const w) env = some (w, w.length + 1) := by
  cases f with | zero => omega | succ f' => simp [evalW, show w.length ≤ f' by omega]

private theorem evalW_unary_of {f u : Nat} {op : WUnOp} {e : WProg} {env : List Word} {v : Word}
    (hf : 1 ≤ f) (he : evalW (f - 1) e env = some (v, u)) :
    evalW f (.unary op e) env = some (evalWUnOp op v, u + 1) := by
  cases f with
  | zero => omega
  | succ f' => simp only [Nat.add_sub_cancel] at he; simp [evalW, he]

private theorem evalW_binary_of {f u₁ u₂ : Nat} {op : WBinOp} {e₁ e₂ : WProg}
    {env : List Word} {v₁ v₂ : Word}
    (hf : 1 ≤ f) (h1 : evalW (f - 1) e₁ env = some (v₁, u₁))
    (h2 : evalW (f - 1 - u₁) e₂ env = some (v₂, u₂))
    (hc : u₁ + u₂ + wBinOpCost op v₁ v₂ + 1 ≤ f) :
    evalW f (.binary op e₁ e₂) env = some (evalWBinOp op v₁ v₂, u₁ + u₂ + wBinOpCost op v₁ v₂ + 1) := by
  cases f with
  | zero => omega
  | succ f' =>
      simp only [evalW, Nat.add_sub_cancel] at h1 h2 ⊢
      rw [h1]; dsimp only; rw [h2]; dsimp only
      simp [show u₁ + u₂ + wBinOpCost op v₁ v₂ ≤ f' by omega]

private theorem evalW_letE_of {f u₁ u₂ : Nat} {e₁ e₂ : WProg} {env : List Word} {v₁ v₂ : Word}
    (hf : 1 ≤ f) (h1 : evalW (f - 1) e₁ env = some (v₁, u₁))
    (h2 : evalW (f - 1 - u₁) e₂ (v₁ :: env) = some (v₂, u₂)) :
    evalW f (.letE e₁ e₂) env = some (v₂, u₁ + u₂ + 1) := by
  cases f with
  | zero => omega
  | succ f' => simp only [Nat.add_sub_cancel] at h1 h2; simp [evalW, h1, h2]

private theorem evalW_ite_true_of {f u₁ u₂ : Nat} {c t e : WProg} {env : List Word} {vc vt : Word}
    (hf : 1 ≤ f) (hc : evalW (f - 1) c env = some (vc, u₁)) (hb : wordToBool vc = true)
    (ht : evalW (f - 1 - u₁) t env = some (vt, u₂)) :
    evalW f (.ite c t e) env = some (vt, u₁ + u₂ + 1) := by
  cases f with
  | zero => omega
  | succ f' => simp only [Nat.add_sub_cancel] at hc ht; simp [evalW, hc, hb, ht]

private theorem evalW_ite_false_of {f u₁ u₂ : Nat} {c t e : WProg} {env : List Word} {vc vf : Word}
    (hf : 1 ≤ f) (hc : evalW (f - 1) c env = some (vc, u₁)) (hb : wordToBool vc = false)
    (he : evalW (f - 1 - u₁) e env = some (vf, u₂)) :
    evalW f (.ite c t e) env = some (vf, u₁ + u₂ + 1) := by
  cases f with
  | zero => omega
  | succ f' => simp only [Nat.add_sub_cancel] at hc he; simp [evalW, hc, hb, he]

private theorem evalW_loopBits_of {f u₁ u₂ u₃ : Nat} {xs init step : WProg} {env : List Word}
    {bs acc res : Word} (hf : 1 ≤ f)
    (h1 : evalW (f - 1) xs env = some (bs, u₁))
    (h2 : evalW (f - 1 - u₁) init env = some (acc, u₂))
    (h3 : evalLoop (f - 1 - u₁ - u₂) bs step env acc = some (res, u₃)) :
    evalW f (.loopBits xs init step) env = some (res, u₁ + u₂ + u₃ + 1) := by
  cases f with
  | zero => omega
  | succ f' => simp only [Nat.add_sub_cancel] at h1 h2 h3; simp [evalW, h1, h2, h3]

private theorem evalW_simProg_of {f u₁ u₂ u₃ : Nat} {cE aE bE : WProg} {env : List Word}
    {c x b : Word} (hf : 1 ≤ f)
    (h1 : evalW (f - 1) cE env = some (c, u₁))
    (h2 : evalW (f - 1 - u₁) aE env = some (x, u₂))
    (h3 : evalW (f - 1 - u₁ - u₂) bE env = some (b, u₃))
    (hcost : u₁ + u₂ + u₃ + (b.length + c.length + x.length + 1) + 1 ≤ f) :
    evalW f (.simProg cE aE bE) env =
      some (simOutWord c x b.length, u₁ + u₂ + u₃ + (b.length + c.length + x.length + 1) + 1) := by
  cases f with
  | zero => omega
  | succ f' =>
      simp only [evalW, Nat.add_sub_cancel] at h1 h2 h3 ⊢
      rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]; dsimp only
      have hc : u₁ + u₂ + u₃ + (b.length + c.length + x.length + 1) ≤ f' := by omega
      simp [hc, simOutWord]; rfl

/-- `WProg` building a word of length `2 ^ n` from `env.getD k []` (of length `n`) by doubling. -/
def pow2ProgAt (k : Nat) : WProg :=
  .loopBits (.var k) (.const [true]) (.binary .appendW (.var 1) (.var 1))

/-- Exact evaluation of `pow2ProgAt k`: halts in `≤ 8 * 2^|w| + 8` steps with length `2^|w|`. -/
theorem evalW_pow2ProgAt (k : Nat) (env : List Word) :
    let w := env.getD k []
    ∃ (p2 : Word) (u : Nat), p2.length = 2 ^ w.length ∧ u ≤ 8 * 2 ^ w.length + 8 ∧
      evalW (8 * 2 ^ w.length + 8) (pow2ProgAt k) env = some (p2, u) := by
  intro w
  have hloop : ∀ (bs acc : Word) (fuel : Nat),
      4 * bs.length + 2 * acc.length * (2 * 2 ^ bs.length - 1) ≤ fuel →
      ∃ (res : Word) (u : Nat), res.length = acc.length * 2 ^ bs.length ∧
        u ≤ 4 * bs.length + 2 * acc.length * (2 * 2 ^ bs.length - 1) ∧
        evalLoop fuel bs (.binary .appendW (.var 1) (.var 1)) env acc = some (res, u) := by
    intro bs
    induction bs with
    | nil =>
        intro acc fuel _
        exact ⟨acc, 0, by simp, Nat.zero_le _, by simp [evalLoop]⟩
    | cons b tl ih =>
        intro acc fuel hfuel
        have hpow_pos : 1 ≤ 2 ^ tl.length := Nat.one_le_two_pow
        have htel : 2 * (acc ++ acc).length * (2 * 2 ^ tl.length - 1) + 2 * acc.length =
            2 * acc.length * (2 * 2 ^ (tl.length + 1) - 1) := by
          simp only [List.length_append]
          rw [pow_succ]
          zify [show 1 ≤ 2 * 2 ^ tl.length by omega, show 1 ≤ 2 * (2 ^ tl.length * 2) by omega]
          ring
        have hstep_le : 2 * acc.length + 4 ≤ fuel := by
          simp only [List.length_cons] at hfuel; omega
        cases fuel with
        | zero => omega
        | succ f =>
            have hstep : evalW f (.binary .appendW (.var 1) (.var 1)) ([b] :: acc :: env) =
                some (acc ++ acc, 2 * acc.length + 3) := by
              have h := evalW_binary_of (op := .appendW) (f := f) (by omega)
                (evalW_var_of (i := 1) (env := [b] :: acc :: env) (by omega))
                (evalW_var_of (i := 1) (env := [b] :: acc :: env) (by omega))
                (by simp [wBinOpCost]; omega)
              simpa [evalWBinOp, wBinOpCost, show 1 + 1 + (acc.length + acc.length) + 1 =
                2 * acc.length + 3 by omega] using h
            have hrem : 4 * tl.length + 2 * (acc ++ acc).length * (2 * 2 ^ tl.length - 1) ≤
                f - (2 * acc.length + 3) := by
              simp only [List.length_cons] at hfuel; omega
            obtain ⟨res, u₂, hres_len, hu₂, hloop₂⟩ := ih (acc ++ acc) (f - (2 * acc.length + 3)) hrem
            refine ⟨res, (2 * acc.length + 3) + u₂ + 1, ?_, ?_, ?_⟩
            · rw [hres_len, List.length_append, List.length_cons, pow_succ]; ring
            · simp only [List.length_cons]; omega
            · rw [evalLoop, hstep]; dsimp only; rw [hloop₂]
  have hlt : w.length < 2 ^ w.length := by
    induction w.length with | zero => decide | succ m ih => rw [pow_succ]; omega
  have hpos : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
  obtain ⟨p2, ul, hp2_len, hul, hlp⟩ := hloop w [true] ((8 * 2 ^ w.length + 8) - 1 - 1 - 2)
    (by simp only [List.length_singleton]; omega)
  simp only [List.length_singleton, Nat.mul_one, Nat.one_mul] at hp2_len hul
  refine ⟨p2, 1 + 2 + ul + 1, hp2_len, by omega, ?_⟩
  exact evalW_loopBits_of (by omega) (evalW_var_of (by omega))
    (evalW_const_of (by simp only [List.length_singleton]; omega)) hlp

/-- `WProg` building `List.replicate |env.getD k []| false`. -/
def zeroNProgAt (k : Nat) : WProg :=
  .loopBits (.var k) (.const []) (.unary (.consBit false) (.var 1))

/-- Exact evaluation of `zeroNProgAt k`: halts in `≤ 3 * |w| + 6` steps with `0^|w|`. -/
theorem evalW_zeroNProgAt (k : Nat) (env : List Word) :
    let w := env.getD k []
    ∃ u : Nat, u ≤ 3 * w.length + 6 ∧
      evalW (3 * w.length + 6) (zeroNProgAt k) env = some (List.replicate w.length false, u) := by
  intro w
  have hloop : ∀ (bs acc : Word) (fuel : Nat), 3 * bs.length ≤ fuel →
      evalLoop fuel bs (.unary (.consBit false) (.var 1)) env acc =
        some (List.replicate bs.length false ++ acc, 3 * bs.length) := by
    intro bs
    induction bs with
    | nil => intro acc fuel _; simp [evalLoop]
    | cons b tl ih =>
        intro acc fuel hfuel
        cases fuel with
        | zero => simp at hfuel
        | succ f =>
            have hstep : evalW f (.unary (.consBit false) (.var 1)) ([b] :: acc :: env) =
                some (false :: acc, 2) :=
              evalW_unary_of (by simp at hfuel; omega) (evalW_var_of (by simp at hfuel; omega))
            rw [evalLoop, hstep]; dsimp only
            rw [ih (false :: acc) (f - 2) (by simp at hfuel; omega)]
            simp only [Option.some.injEq, Prod.mk.injEq, List.length_cons]
            exact ⟨by
              have hr : ∀ m : Nat, List.replicate m false ++ false :: acc =
                  List.replicate (m + 1) false ++ acc := by
                intro m; induction m with
                | zero => rfl
                | succ m ihm => simp [List.replicate_succ, ihm]
              exact hr tl.length, by omega⟩
  refine ⟨1 + 1 + 3 * w.length + 1, by omega, ?_⟩
  have hlp := hloop w [] (3 * w.length + 6 - 1 - 1 - 1) (by omega)
  rw [List.append_nil] at hlp
  exact evalW_loopBits_of (by omega) (evalW_var_of (by omega)) (evalW_const_of (by simp)) hlp

/-- Inner loop step `WProg` for Berman's collision scan. -/
def bermanInnerStepProg : WProg :=
  .letE (.unary .fstW (.var 1))
    (.letE (.unary .sndW (.var 2))
      (.binary .pairW (.unary .nextLex (.var 1))
        (.ite (.unary .fstW (.var 0))
          (.var 0)
          (.ite (.binary .eqWord (.var 5) (.var 1))
            (.var 0)
            (.ite (.binary .eqWord (.var 4) (.simProg (.var 10) (.var 1) (.var 8)))
              (.binary .pairW (.const [true]) (.var 5))
              (.var 0))))))

/-- Outer loop step `WProg` for Berman's collision scan. -/
def bermanOuterStepProg : WProg :=
  .letE (.unary .fstW (.var 1))
    (.letE (.simProg (.var 5) (.var 0) (.var 3))
      (.binary .pairW (.unary .nextLex (.var 1))
        (.unary .sndW
          (.loopBits (.var 4)
            (.binary .pairW (.var 5) (.unary .sndW (.var 3)))
            bermanInnerStepProg))))

/-- Complete concrete `WProg` deciding `bermanDiagLang` in `DTIME(2^{O(n)})`. -/
def bermanDiagProg : WProg :=
  .letE (.unary .stageCode (.var 0))
    (.letE (zeroNProgAt 1)
      (.letE (pow2ProgAt 2)
        (.letE (.unary .sndW
            (.loopBits (.var 0)
              (.binary .pairW (.var 1) (.binary .pairW (.const [false]) (.const [])))
              bermanOuterStepProg))
          (.ite (.unary .fstW (.var 0))
            (.binary .eqWord (.var 4) (.unary .sndW (.var 0)))
            (.const [true])))))

/-- Single step evaluation of `bermanInnerStepProg`. -/
private theorem evalW_bermanInnerStepProg
    (n : Nat) (b b' : Bool) (curV found outU curU outerAcc p2 zeroN code x : Word)
    (hcurV : curV.length ≤ n) (hcurU : curU.length ≤ n)
    (hfound : found.length ≤ 2 * n + 5) (hcode : code.length ≤ n)
    (hp2 : p2.length = 2 ^ n) (houtU : outU = simOutWord code curU (2 ^ n)) :
    let env := [b'] :: pairWord curV found :: outU :: curU :: [b] :: outerAcc :: p2 :: zeroN :: code :: [x]
    let found' :=
      if wordToBool (fstWord found) then found
      else if !(curU == curV) && (simOutWord code curU (2 ^ n) == simOutWord code curV (2 ^ n)) then
        pairWord [true] curU
      else found
    ∃ u : Nat, u ≤ 2 ^ n + 10 * n + 40 ∧
      evalW (2 ^ n + 10 * n + 40) bermanInnerStepProg env =
        some (pairWord (nextLex curV) found', u) := by
  intro env found'
  let env1 := curV :: env
  let env2 := found :: env1
  let B := 2 ^ n + 10 * n + 40
  let fMid := B - 1 - 2 - 1 - 2 - 1 - 2
  have hite : ∃ ui : Nat, ui ≤ 2 ^ n + 4 * n + 25 ∧
      evalW fMid (.ite (.unary .fstW (.var 0)) (.var 0)
        (.ite (.binary .eqWord (.var 5) (.var 1)) (.var 0)
          (.ite (.binary .eqWord (.var 4) (.simProg (.var 10) (.var 1) (.var 8)))
            (.binary .pairW (.const [true]) (.var 5)) (.var 0)))) env2 = some (found', ui) := by
    have hc1 : evalW (fMid - 1) (.unary .fstW (.var 0)) env2 = some (fstWord found, 2) :=
      evalW_unary_of (by dsimp only [fMid, B]; omega) (evalW_var_of (by dsimp only [fMid, B]; omega))
    cases hf1 : wordToBool (fstWord found) with
    | true =>
        refine ⟨2 + 1 + 1, by omega, ?_⟩
        simpa [found', hf1, env2] using evalW_ite_true_of (by dsimp only [fMid, B]; omega) hc1 hf1
          (evalW_var_of (i := 0) (env := env2) (by dsimp only [fMid, B]; omega))
    | false =>
        have heq1 : evalW (fMid - 1 - 2 - 1) (.binary .eqWord (.var 5) (.var 1)) env2 =
            some ([curU == curV], 3) :=
          evalW_binary_of (op := .eqWord) (by dsimp only [fMid, B]; omega)
            (evalW_var_of (i := 5) (env := env2) (by dsimp only [fMid, B]; omega))
            (evalW_var_of (i := 1) (env := env2) (by dsimp only [fMid, B]; omega))
            (by simp [wBinOpCost]; dsimp only [fMid, B]; omega)
        cases huv : (curU == curV) with
        | true =>
            have hinner := evalW_ite_true_of
              (e := .ite (.binary .eqWord (.var 4) (.simProg (.var 10) (.var 1) (.var 8)))
                (.binary .pairW (.const [true]) (.var 5)) (.var 0))
              (by dsimp only [fMid, B]; omega) heq1 (by simp [huv, wordToBool])
              (evalW_var_of (i := 0) (env := env2) (by dsimp only [fMid, B]; omega))
            refine ⟨2 + (3 + 1 + 1) + 1, by omega, ?_⟩
            simpa [found', hf1, huv, env2] using evalW_ite_false_of (by dsimp only [fMid, B]; omega) hc1 hf1 hinner
        | false =>
            let uSim := 1 + 1 + 1 + (2 ^ n + code.length + curV.length + 1) + 1
            have hsim : evalW (fMid - 1 - 2 - 1 - 3 - 1 - 1 - 1)
                (.simProg (.var 10) (.var 1) (.var 8)) env2 =
                some (simOutWord code curV (2 ^ n), uSim) := by
              have h := evalW_simProg_of (f := fMid - 1 - 2 - 1 - 3 - 1 - 1 - 1) (by omega)
                (evalW_var_of (i := 10) (env := env2) (by omega))
                (evalW_var_of (i := 1) (env := env2) (by omega))
                (evalW_var_of (i := 8) (env := env2) (by omega))
                (by simp only [List.getD_cons_succ, List.getD_cons_zero, env2, env1, env, hp2]; omega)
              simpa only [List.getD_cons_succ, List.getD_cons_zero, env2, env1, env, hp2] using h
            have heq2 : evalW (fMid - 1 - 2 - 1 - 3 - 1)
                (.binary .eqWord (.var 4) (.simProg (.var 10) (.var 1) (.var 8))) env2 =
                some ([outU == simOutWord code curV (2 ^ n)], 1 + uSim + 0 + 1) :=
              evalW_binary_of (op := .eqWord) (by dsimp only [fMid, B]; omega)
                (evalW_var_of (i := 4) (env := env2) (by dsimp only [fMid, B]; omega))
                hsim (by simp [wBinOpCost]; dsimp only [fMid, B, uSim]; omega)
            rw [houtU] at heq2
            cases hcoll : (simOutWord code curU (2 ^ n) == simOutWord code curV (2 ^ n)) with
            | true =>
                have hpair := evalW_binary_of (op := .pairW)
                  (f := fMid - 1 - 2 - 1 - 3 - 1 - (1 + uSim + 0 + 1))
                  (by dsimp only [fMid, B, uSim]; omega)
                  (evalW_const_of (w := [true])
                    (by simp only [List.length_singleton]; dsimp only [fMid, B, uSim]; omega))
                  (evalW_var_of (i := 5) (env := env2)
                    (by simp only [List.length_singleton]; dsimp only [fMid, B, uSim]; omega))
                  (by simp [wBinOpCost, env2, env1, env]; dsimp only [fMid, B, uSim]; omega)
                have hi3 := evalW_ite_true_of (e := .var 0) (by dsimp only [fMid, B]; omega) heq2
                  (by simp [hcoll, wordToBool]) hpair
                have hi2 := evalW_ite_false_of (t := .var 0) (by dsimp only [fMid, B]; omega) heq1
                  (by simp [huv, wordToBool]) hi3
                have hi1 := evalW_ite_false_of (t := .var 0) (by dsimp only [fMid, B]; omega) hc1 hf1 hi2
                have hi1' : evalW fMid (.ite (.unary .fstW (.var 0)) (.var 0)
                    (.ite (.binary .eqWord (.var 5) (.var 1)) (.var 0)
                      (.ite (.binary .eqWord (.var 4) (.simProg (.var 10) (.var 1) (.var 8)))
                        (.binary .pairW (.const [true]) (.var 5)) (.var 0)))) env2 =
                    some (found', 2 + (3 + (1 + uSim + 0 + 1 +
                      ([true].length + 1 + 1 + wBinOpCost .pairW [true] curU + 1) + 1) + 1) + 1) := by
                  simpa [found', hf1, huv, hcoll, evalWBinOp, env2, env1, env] using hi1
                exact ⟨_, by simp only [List.length_singleton, wBinOpCost, uSim]; omega, hi1'⟩
            | false =>
                have hv0 := evalW_var_of (i := 0) (env := env2)
                  (f := fMid - 1 - 2 - 1 - 3 - 1 - (1 + uSim + 0 + 1))
                  (by dsimp only [fMid, B, uSim]; omega)
                have hi3 := evalW_ite_false_of (t := .binary .pairW (.const [true]) (.var 5))
                  (by dsimp only [fMid, B]; omega) heq2 (by simp [hcoll, wordToBool]) hv0
                have hi2 := evalW_ite_false_of (t := .var 0) (by dsimp only [fMid, B]; omega) heq1
                  (by simp [huv, wordToBool]) hi3
                have hi1 := evalW_ite_false_of (t := .var 0) (by dsimp only [fMid, B]; omega) hc1 hf1 hi2
                have hi1' : evalW fMid (.ite (.unary .fstW (.var 0)) (.var 0)
                    (.ite (.binary .eqWord (.var 5) (.var 1)) (.var 0)
                      (.ite (.binary .eqWord (.var 4) (.simProg (.var 10) (.var 1) (.var 8)))
                        (.binary .pairW (.const [true]) (.var 5)) (.var 0)))) env2 =
                    some (found', 2 + (3 + (1 + uSim + 0 + 1 + 1 + 1) + 1) + 1) := by
                  simpa [found', hf1, huv, hcoll, env2, env1, env] using hi1
                exact ⟨_, by dsimp only [uSim]; omega, hi1'⟩
  obtain ⟨ui, hui_le, hui⟩ := hite
  have hf'_len : found'.length ≤ 2 * n + 5 := by
    dsimp only [found']; split
    · exact hfound
    · split
      · simp only [pairWord_length, List.length_singleton]; omega
      · exact hfound
  have hnl := nextLex_length_le curV
  have hnext : evalW (B - 1 - 2 - 1 - 2 - 1) (.unary .nextLex (.var 1)) env2 = some (nextLex curV, 2) :=
    evalW_unary_of (by dsimp only [B]; omega) (evalW_var_of (i := 1) (env := env2) (by dsimp only [B]; omega))
  have hpair := evalW_binary_of (op := .pairW) (by dsimp only [B]; omega) hnext hui
    (by simp [wBinOpCost]; dsimp only [B]; omega)
  have hf1 : evalW (B - 1) (.unary .fstW (.var 1)) env = some (curV, 2) := by
    simpa [evalWUnOp, env] using evalW_unary_of (op := .fstW) (f := B - 1) (by omega)
      (evalW_var_of (i := 1) (env := env) (by omega))
  have hf2 : evalW (B - 1 - 2 - 1) (.unary .sndW (.var 2)) env1 = some (found, 2) := by
    simpa [evalWUnOp, env1, env] using evalW_unary_of (op := .sndW) (f := B - 1 - 2 - 1) (by omega)
      (evalW_var_of (i := 2) (env := env1) (by omega))
  have hlet2 := evalW_letE_of (f := B - 1 - 2) (by omega) hf2 hpair
  have hlet1 := evalW_letE_of (f := B) (by omega) hf1 hlet2
  have hlet1' : evalW B bermanInnerStepProg env =
      some (pairWord (nextLex curV) found',
        2 + (2 + (2 + ui + wBinOpCost .pairW (nextLex curV) found' + 1) + 1) + 1) := by
    simpa [bermanInnerStepProg, evalWBinOp, evalWUnOp, env2, env1, env] using hlet1
  refine ⟨_, ?_, hlet1'⟩
  dsimp only [wBinOpCost, B]; omega

/-- Inner loop evaluation matching `scanInner`. -/
private theorem evalLoop_bermanInner
    (n : Nat) (code p2 zeroN curU outerAcc x : Word) (b : Bool)
    (hcode : code.length ≤ n) (hp2 : p2.length = 2 ^ n) (hcurU : curU.length ≤ n) :
    let f := fun w => simOutWord code w (2 ^ n)
    let innerStepBudget := 2 ^ n + 10 * n + 40
    ∀ (bs curV found : Word) (fuel : Nat),
      curV.length ≤ n → found.length ≤ 2 * n + 5 →
      bs.length * (innerStepBudget + 1) ≤ fuel →
      ∃ u : Nat, u ≤ bs.length * (innerStepBudget + 1) ∧
        evalLoop fuel bs bermanInnerStepProg
          [simOutWord code curU (2 ^ n), curU, [b], outerAcc, p2, zeroN, code, x]
          (pairWord curV found) =
          some (let r := scanInner f curU bs.length curV found; pairWord r.1 r.2, u) := by
  intro f innerStepBudget bs
  induction bs with
  | nil =>
      intro curV found fuel _ _ _
      exact ⟨0, Nat.zero_le _, by simp [evalLoop, scanInner]⟩
  | cons b' tl ih =>
      intro curV found fuel hcurV hfound hfuel
      cases fuel with
      | zero => simp at hfuel
      | succ fl =>
          have hstep_sum : (tl.length + 1) * (innerStepBudget + 1) =
              tl.length * (innerStepBudget + 1) + innerStepBudget + 1 := by ring
          simp only [List.length_cons] at hfuel
          obtain ⟨us, hus_le, hus⟩ := evalW_bermanInnerStepProg n b b' curV found
            (simOutWord code curU (2 ^ n)) curU outerAcc p2 zeroN code x
            hcurV hcurU hfound hcode hp2 rfl
          have hus' := evalW_fuel_mono (fuel' := fl) (by omega) hus
          let found' :=
            if wordToBool (fstWord found) then found
            else if !(curU == curV) && (f curU == f curV) then pairWord [true] curU
            else found
          have hf'_len : found'.length ≤ 2 * n + 5 := by
            dsimp only [found']; split
            · exact hfound
            · split
              · simp only [pairWord_length, List.length_singleton]; omega
              · exact hfound
          obtain ⟨ut, hut_le, hut⟩ := ih (nextLex curV) found' (fl - us)
            (le_trans (nextLex_length_le curV) hcurV) hf'_len (by omega)
          refine ⟨us + ut + 1, by simp only [List.length_cons]; omega, ?_⟩
          rw [evalLoop, hus']; dsimp only; rw [hut]; simp [scanInner, f, found']

/-- Helper: `scanInner` keeps `found.length ≤ 2 * n + 5`. -/
private theorem scanInner_found_length_le (f : Word → Word) (n : Nat) (curU : Word)
    (hcurU : curU.length ≤ n) :
    ∀ (k : Nat) (cv fd : Word), fd.length ≤ 2 * n + 5 →
      (scanInner f curU k cv fd).2.length ≤ 2 * n + 5
  | 0, _, _, h => h
  | k + 1, cv, fd, h => by
      simp only [scanInner]
      apply scanInner_found_length_le f n curU hcurU k
      split
      · exact h
      · split
        · simp only [pairWord_length, List.length_singleton]; omega
        · exact h

/-- Single outer step evaluation of `bermanOuterStepProg`. -/
private theorem evalW_bermanOuterStep
    (n : Nat) (b : Bool) (curU found p2 code x : Word)
    (hcurU : curU.length ≤ n) (hfound : found.length ≤ 2 * n + 5)
    (hcode : code.length ≤ n) (hp2 : p2.length = 2 ^ n) :
    let zeroN := List.replicate n false
    let f := fun w => simOutWord code w (2 ^ n)
    let outerStepBudget := 2 ^ n * (2 ^ n + 10 * n + 41) + 2 ^ n + 14 * n + 40
    ∃ u : Nat, u ≤ outerStepBudget ∧
      evalW outerStepBudget bermanOuterStepProg ([b] :: pairWord curU found :: p2 :: zeroN :: code :: [x]) =
        some (pairWord (nextLex curU) (scanInner f curU (2 ^ n) zeroN found).2, u) := by
  intro zeroN f outerStepBudget
  let env0 := [b] :: pairWord curU found :: p2 :: zeroN :: code :: [x]
  let env1 := curU :: env0
  let outU := simOutWord code curU (2 ^ n)
  let env2 := outU :: env1
  let uSim := 1 + 1 + 1 + (2 ^ n + code.length + curU.length + 1) + 1
  have h1 : evalW (outerStepBudget - 1) (.unary .fstW (.var 1)) env0 = some (curU, 2) := by
    simpa [evalWUnOp, env0] using evalW_unary_of (op := .fstW) (by dsimp only [outerStepBudget]; omega)
      (evalW_var_of (i := 1) (env := env0) (by dsimp only [outerStepBudget]; omega))
  have h2 : evalW (outerStepBudget - 1 - 2 - 1) (.simProg (.var 5) (.var 0) (.var 3)) env1 =
      some (outU, uSim) := by
    have h := evalW_simProg_of (f := outerStepBudget - 1 - 2 - 1) (by omega)
      (evalW_var_of (i := 5) (env := env1) (by omega))
      (evalW_var_of (i := 0) (env := env1) (by omega))
      (evalW_var_of (i := 3) (env := env1) (by omega))
      (by simp only [List.getD_cons_succ, List.getD_cons_zero, env1, env0, hp2]; omega)
    simpa only [List.getD_cons_succ, List.getD_cons_zero, env1, env0, hp2] using h
  let f3 := outerStepBudget - 1 - 2 - 1 - uSim
  let f4 := f3 - 1 - 2
  let uInit := 1 + 2 + (2 * n + found.length) + 1
  have hinit : evalW (f4 - 1 - 1 - 1) (.binary .pairW (.var 5) (.unary .sndW (.var 3))) env2 =
      some (pairWord zeroN found, uInit) := by
    have h := evalW_binary_of (op := .pairW) (f := f4 - 1 - 1 - 1) (by omega)
      (evalW_var_of (i := 5) (env := env2) (by omega))
      (evalW_unary_of (op := .sndW) (by omega)
        (evalW_var_of (i := 3) (env := env2) (by omega)))
      (by simp [wBinOpCost, evalWUnOp, env2, env1, env0, zeroN]; omega)
    simpa [evalWBinOp, wBinOpCost, evalWUnOp, env2, env1, env0, zeroN, uInit] using h
  have h41 : 2 ^ n * (2 ^ n + 10 * n + 40 + 1) = 2 ^ n * (2 ^ n + 10 * n + 41) := by ring
  obtain ⟨uIn, huIn_le, huIn⟩ := evalLoop_bermanInner n code p2 zeroN curU (pairWord curU found) x b
    hcode hp2 hcurU p2 zeroN found (f4 - 1 - 1 - 1 - uInit) (by simp [zeroN]) hfound
    (by rw [hp2, h41]; dsimp only [f4, f3, outerStepBudget, uSim, uInit]; omega)
  rw [hp2, h41] at huIn_le
  rw [hp2] at huIn
  have hloop := evalW_loopBits_of (by dsimp only [f4, f3, outerStepBudget, uSim]; omega)
    (evalW_var_of (i := 4) (env := env2) (by dsimp only [f4, f3, outerStepBudget, uSim]; omega))
    hinit (by simpa [env2, env1, env0, outU] using huIn)
  have hsnd := evalW_unary_of (op := .sndW) (by dsimp only [f4, f3, outerStepBudget, uSim]; omega) hloop
  simp only [evalWUnOp, sndWord_pairWord] at hsnd
  have hnext : evalW (f3 - 1) (.unary .nextLex (.var 1)) env2 = some (nextLex curU, 2) :=
    evalW_unary_of (by dsimp only [f3, outerStepBudget, uSim]; omega)
      (evalW_var_of (i := 1) (env := env2) (by dsimp only [f3, outerStepBudget, uSim]; omega))
  have hfd_len := scanInner_found_length_le f n curU hcurU (2 ^ n) zeroN found hfound
  dsimp only [f] at hfd_len
  have hnl := nextLex_length_le curU
  have hpair := evalW_binary_of (op := .pairW) (by dsimp only [f3, outerStepBudget, uSim]; omega)
    hnext hsnd (by simp [wBinOpCost]; dsimp only [f3, outerStepBudget, uSim, uInit]; omega)
  have hlet2 := evalW_letE_of (by dsimp only [outerStepBudget]; omega) h2 hpair
  have hlet1 := evalW_letE_of (by dsimp only [outerStepBudget]; omega) h1 hlet2
  have hlet1' : evalW outerStepBudget bermanOuterStepProg
      ([b] :: pairWord curU found :: p2 :: zeroN :: code :: [x]) =
      some (pairWord (nextLex curU) (scanInner f curU (2 ^ n) zeroN found).2,
        2 + (uSim + (2 + (1 + uInit + uIn + 1 + 1) +
          wBinOpCost .pairW (nextLex curU) (scanInner f curU (2 ^ n) zeroN found).2 + 1) + 1) + 1) := by
    simpa [bermanOuterStepProg, evalWBinOp, env2, env1, env0, f] using hlet1
  refine ⟨_, ?_, hlet1'⟩
  dsimp only [wBinOpCost, outerStepBudget, uSim, uInit, f]; omega

/-- Outer loop evaluation matching `scanOuter`. -/
private theorem evalLoop_bermanOuter
    (n : Nat) (p2 code x : Word) (hcode : code.length ≤ n) (hp2 : p2.length = 2 ^ n) :
    let zeroN := List.replicate n false
    let f := fun w => simOutWord code w (2 ^ n)
    let outerStepBudget := 2 ^ n * (2 ^ n + 10 * n + 41) + 2 ^ n + 14 * n + 40
    ∀ (bs curU found : Word) (fuel : Nat),
      curU.length ≤ n → found.length ≤ 2 * n + 5 →
      bs.length * (outerStepBudget + 1) ≤ fuel →
      ∃ u : Nat, u ≤ bs.length * (outerStepBudget + 1) ∧
        evalLoop fuel bs bermanOuterStepProg [p2, zeroN, code, x] (pairWord curU found) =
          some (let r := scanOuter f n bs.length curU found; pairWord r.1 r.2, u) := by
  intro zeroN f outerStepBudget bs
  induction bs with
  | nil =>
      intro curU found fuel _ _ _
      exact ⟨0, Nat.zero_le _, by simp [evalLoop, scanOuter]⟩
  | cons b tl ih =>
      intro curU found fuel hcurU hfound hfuel
      cases fuel with
      | zero => simp at hfuel
      | succ fl =>
          have hstep_sum : (tl.length + 1) * (outerStepBudget + 1) =
              tl.length * (outerStepBudget + 1) + outerStepBudget + 1 := by ring
          simp only [List.length_cons] at hfuel
          obtain ⟨us, hus_le, hus⟩ := evalW_bermanOuterStep n b curU found p2 code x hcurU hfound hcode hp2
          have hus' := evalW_fuel_mono (fuel' := fl) (by omega) hus
          have hf'_len := scanInner_found_length_le f n curU hcurU (2 ^ n) zeroN found hfound
          obtain ⟨ut, hut_le, hut⟩ := ih (nextLex curU) (scanInner f curU (2 ^ n) zeroN found).2
            (fl - us) (le_trans (nextLex_length_le curU) hcurU) hf'_len (by omega)
          refine ⟨us + ut + 1, by simp only [List.length_cons]; omega, ?_⟩
          rw [evalLoop, hus']; dsimp only; rw [hut]; simp [scanOuter, zeroN]

/-- Berman's self-diagonalizing language `bermanDiagLang` belongs to concrete `InE = DTIME(2^{O(n)})`. -/
theorem bermanDiagLang_inE : InE bermanDiagLang := by
  refine ⟨bermanDiagProg, 10, fun x => ?_⟩
  let n := x.length
  let code := stageCodeWord x
  let zeroN := List.replicate n false
  have hcode_len : code.length ≤ n := stageCodeWord_length_le x
  let f : Word → Word := fun w => simOutWord code w (2 ^ n)
  let outerStepBudget := 2 ^ n * (2 ^ n + 10 * n + 41) + 2 ^ n + 14 * n + 40
  have hn_lt : n < 2 ^ n := by
    induction n with | zero => decide | succ m ih => rw [pow_succ]; omega
  have hpow10 : 2 ^ n * (outerStepBudget + 1) + 8 * 2 ^ n + 20 * n + 100 ≤ 2 ^ (10 * (n + 1)) := by
    have hpow8 : 2 ^ (10 * (n + 1)) = 1024 * (2 ^ n) ^ 10 := by
      rw [show 10 * (n + 1) = 10 + n * 10 by omega, pow_add, pow_mul]; norm_num
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hpow2 : (2 ^ n) ^ 2 ≤ (2 ^ n) ^ 10 := Nat.pow_le_pow_right hpos (by decide)
    have hpow3 : (2 ^ n) ^ 3 ≤ (2 ^ n) ^ 10 := Nat.pow_le_pow_right hpos (by decide)
    have hpow1 : 2 ^ n ≤ (2 ^ n) ^ 10 := by simpa using Nat.pow_le_pow_right hpos (by decide : 1 ≤ 10)
    have hout_ub : outerStepBudget + 1 ≤ 108 * (2 ^ n) ^ 2 := by
      dsimp only [outerStepBudget]
      have h1 : 2 ^ n * (2 ^ n + 10 * n + 41) ≤ 2 ^ n * (52 * 2 ^ n) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : 2 ^ n * (52 * 2 ^ n) = 52 * (2 ^ n) ^ 2 := by ring
      have h3 : 2 ^ n ≤ (2 ^ n) ^ 2 := by nlinarith
      nlinarith
    have htot1 : 2 ^ n * (outerStepBudget + 1) ≤ 108 * (2 ^ n) ^ 3 := by
      calc 2 ^ n * (outerStepBudget + 1)
          ≤ 2 ^ n * (108 * (2 ^ n) ^ 2) := Nat.mul_le_mul_left _ hout_ub
        _ = 108 * (2 ^ n) ^ 3 := by ring
    rw [hpow8]; nlinarith
  dsimp only [outerStepBudget] at hpow10
  let T := 2 ^ (10 * (n + 1))
  obtain ⟨uz, huz_le, huz⟩ := evalW_zeroNProgAt 1 [code, x]
  simp only [List.getD_cons_succ, List.getD_cons_zero] at huz_le huz
  obtain ⟨p2, up2, hp2_len, hup2_le, hp2_eval⟩ := evalW_pow2ProgAt 2 [zeroN, code, x]
  simp only [List.getD_cons_succ, List.getD_cons_zero] at hp2_len hup2_le hp2_eval
  have hxlen : x.length = n := rfl
  rw [hxlen] at huz_le huz hp2_len hup2_le hp2_eval
  have hst1 : evalW (T - 1) (.unary .stageCode (.var 0)) [x] = some (code, 2) :=
    evalW_unary_of (by omega) (evalW_var_of (by omega))
  have hst2 : evalW (T - 1 - 2 - 1) (zeroNProgAt 1) [code, x] = some (zeroN, uz) :=
    evalW_fuel_mono (by omega) huz
  have hst3 : evalW (T - 1 - 2 - 1 - uz - 1) (pow2ProgAt 2) [zeroN, code, x] = some (p2, up2) :=
    evalW_fuel_mono (by omega) hp2_eval
  let fL := T - 1 - 2 - 1 - uz - 1 - up2 - 1
  let uInitO := 1 + (2 + 1 + 2 + 1) + (2 * n + 3) + 1
  have hinitO : evalW (fL - 1 - 1 - 1)
      (.binary .pairW (.var 1) (.binary .pairW (.const [false]) (.const []))) [p2, zeroN, code, x] =
      some (pairWord zeroN (pairWord [false] []), uInitO) := by
    have hp0 := evalW_binary_of (op := .pairW) (f := fL - 1 - 1 - 1 - 1 - 1)
      (env := [p2, zeroN, code, x]) (by dsimp only [fL]; omega)
      (evalW_const_of (w := [false]) (by dsimp only [fL]; simp; omega))
      (evalW_const_of (w := []) (by dsimp only [fL]; simp; omega))
      (by simp [wBinOpCost]; dsimp only [fL]; omega)
    have hp1 := evalW_binary_of (op := .pairW) (by dsimp only [fL]; omega)
      (evalW_var_of (i := 1) (env := [p2, zeroN, code, x]) (by dsimp only [fL]; omega))
      hp0 (by simp [wBinOpCost, evalWBinOp, zeroN, pairWord_length]; dsimp only [fL]; omega)
    simpa [evalWBinOp, wBinOpCost, zeroN, pairWord_length, uInitO] using hp1
  obtain ⟨uOut, huOut_le, huOut⟩ := evalLoop_bermanOuter n p2 code x hcode_len hp2_len
    p2 zeroN (pairWord [false] []) (fL - 1 - 1 - 1 - uInitO)
    (by simp [zeroN]) (by simp [pairWord_length])
    (by rw [hp2_len]; dsimp only [fL, uInitO]; omega)
  rw [hp2_len] at huOut huOut_le
  have hloopO := evalW_loopBits_of (by dsimp only [fL]; omega)
    (evalW_var_of (i := 0) (env := [p2, zeroN, code, x]) (by dsimp only [fL]; omega)) hinitO huOut
  have hres := evalW_unary_of (op := .sndW) (by dsimp only [fL]; omega) hloopO
  simp only [evalWUnOp, sndWord_pairWord] at hres
  let uRes := 1 + uInitO + uOut + 1 + 1
  let fEnd := fL - uRes
  let envF := [findCollisionSlice f n, p2, zeroN, code, x]
  have hfEnd_ge : 10 ≤ fEnd := by dsimp only [fEnd, fL, uRes, uInitO]; omega
  have hcF : evalW (fEnd - 1) (.unary .fstW (.var 0)) envF =
      some (fstWord (findCollisionSlice f n), 2) :=
    evalW_unary_of (by omega) (evalW_var_of (by omega))
  have hend : ∃ uEnd : Nat,
      evalW fEnd (.ite (.unary .fstW (.var 0))
        (.binary .eqWord (.var 4) (.unary .sndW (.var 0))) (.const [true])) envF =
        some ([bermanDiagLang x], uEnd) := by
    cases hfst : wordToBool (fstWord (findCollisionSlice f n)) with
    | true =>
        have heq := evalW_binary_of (op := .eqWord) (f := fEnd - 1 - 2) (by omega)
          (evalW_var_of (i := 4) (env := envF) (by omega))
          (evalW_unary_of (op := .sndW) (by omega) (evalW_var_of (i := 0) (env := envF) (by omega)))
          (by simp [wBinOpCost]; omega)
        exact ⟨_, by
          simpa [bermanDiagLang, bermanDiagSlice, f, code, n, hfst, evalWBinOp, evalWUnOp, envF] using
            evalW_ite_true_of (by omega) hcF hfst heq⟩
    | false =>
        exact ⟨_, by
          simpa [bermanDiagLang, bermanDiagSlice, f, code, n, hfst] using
            evalW_ite_false_of (by omega) hcF hfst (evalW_const_of (w := [true]) (by simp; omega))⟩
  obtain ⟨uEnd, huEnd⟩ := hend
  have h4 := evalW_letE_of (f := T - 1 - 2 - 1 - uz - 1 - up2) (by omega)
    (by simpa [findCollisionSlice, zeroN] using hres) huEnd
  have h3 := evalW_letE_of (by omega) hst3 h4
  have h2 := evalW_letE_of (by omega) hst2 h3
  have h1 := evalW_letE_of (by omega) hst1 h2
  exact ⟨_, h1⟩

/-! ## Section 2: Berman's `E`-Hard Exponential Density & Non-Sparsity Theorems -/

/-- **Berman (1978) Stage Dichotomy (`berman78_diag_forces_injective_or_refutes`):**
For any `PolyTimeFn` `f` computed by `WProg` `p` in time `cf * (n + 1)^df`, there is a threshold
`N₀` such that for every `j ≥ N₀`, on the stage slice `n := Nat.pair (encodeProg p) j` (`n ≥ j`),
either `f` has a collision `f u = f v` with `bermanDiagLang u = true` and `bermanDiagLang v = false`
(refuting `f` as a `≤_m^p`-reduction from `bermanDiagLang` to ANY language `S`), or `f` is
injective on `{0, 1}^n` and `bermanDiagLang` accepts every word of length `n`. -/
theorem berman78_diag_forces_injective_or_refutes {f : Word → Word} (hf : PolyTimeFn f) :
    ∃ (e cf df N₀ : Nat),
      (∀ x : Word, (f x).length ≤ (cf + 1) * (x.length + 1) ^ (df + 1)) ∧
      ∀ j : Nat, N₀ ≤ j →
        let n := Nat.pair e j
        j ≤ n ∧
        (((∀ u v : Word, u.length = n → v.length = n → f u = f v → u = v) ∧
            ∀ w : Word, w.length = n → bermanDiagLang w = true) ∨
          (∃ u v : Word, u.length = n ∧ v.length = n ∧ f u = f v ∧
            bermanDiagLang u = true ∧ bermanDiagLang v = false)) := by
  obtain ⟨p, cf, df, _, _, hcomp, hlen⟩ := hf.exists_closed
  obtain ⟨N₀, hN₀⟩ := poly_lt_two_pow_eventually cf df
  refine ⟨encodeProg p, cf, df, N₀, hlen, fun j hj => ?_⟩
  let n := Nat.pair (encodeProg p) j
  have hjn : j ≤ n := Nat.right_le_pair (encodeProg p) j
  have hN : N₀ ≤ n := le_trans hj hjn
  have hbud : cf * (n + 1) ^ df ≤ 2 ^ n := Nat.le_of_lt (hN₀ n hN)
  have hcode_const : ∀ w : Word, w.length = n → stageCodeWord w = natToBits (encodeProg p) := by
    intro w hw; unfold stageCodeWord; rw [hw, Nat.unpair_pair]
  have hsim_n : ∀ z : Word, z.length = n →
      simOutWord (natToBits (encodeProg p)) z (2 ^ n) = true :: f z := by
    intro z hz
    unfold simOutWord
    rw [bitsToNat_natToBits, decodeProg_encodeProg]
    obtain ⟨u, hu⟩ := hcomp z
    have hu' := evalW_fuel_mono (fuel' := 2 ^ n) (by rw [hz]; exact hbud) hu
    dsimp only; rw [hu']
  have hcoll_eq : findCollisionSlice (fun z => simOutWord (natToBits (encodeProg p)) z (2 ^ n)) n =
      findCollisionSlice (fun z => true :: f z) n := by
    have hinner_ag : ∀ (curU : Word), curU.length = n →
        ∀ (m start : Nat) (fd : Word), start + m ≤ 2 ^ n →
          scanInner (fun z => simOutWord (natToBits (encodeProg p)) z (2 ^ n)) curU m (fixedBits n start) fd =
            scanInner (fun z => true :: f z) curU m (fixedBits n start) fd := by
      intro curU hcurU m; induction m with
      | zero => intro _ _ _; rfl
      | succ m ihm =>
          intro start fd hsm
          simp only [scanInner, hsim_n curU hcurU, hsim_n (fixedBits n start) (fixedBits_length n start)]
          cases m with
          | zero => rfl
          | succ m' =>
              rw [nextLex_fixedBits (by omega)]
              exact ihm (start + 1) _ (by omega)
    have houter_ag : ∀ (k i : Nat) (fd : Word), i + k ≤ 2 ^ n →
        scanOuter (fun z => simOutWord (natToBits (encodeProg p)) z (2 ^ n)) n k (fixedBits n i) fd =
          scanOuter (fun z => true :: f z) n k (fixedBits n i) fd := by
      intro k; induction k with
      | zero => intro _ _ _; rfl
      | succ k ihk =>
          intro i fd hik
          simp only [scanOuter]
          rw [← fixedBits_zero n, hinner_ag (fixedBits n i) (fixedBits_length n i) (2 ^ n) 0 fd (by omega)]
          cases k with
          | zero => rfl
          | succ k' =>
              rw [nextLex_fixedBits (by omega)]
              exact ihk (i + 1) _ (by omega)
    unfold findCollisionSlice
    rw [← fixedBits_zero n]
    exact congrArg Prod.snd (houter_ag (2 ^ n) 0 (pairWord [false] []) (by omega))
  have hlang_eq : ∀ w : Word, w.length = n →
      bermanDiagLang w = bermanDiagSlice (fun z => true :: f z) n w := by
    intro w hw
    unfold bermanDiagLang
    rw [hcode_const w hw, hw]
    simp only [bermanDiagSlice, hcoll_eq]
  refine ⟨hjn, ?_⟩
  rcases bermanDiagSlice_dichotomy (fun z => true :: f z) n with ⟨hinj, hall⟩ | ⟨u, v, hu, hv, heq, htu, hfv⟩
  · left
    refine ⟨fun u v hu hv heq => hinj u v hu hv (congrArg (List.cons true) heq),
      fun w hw => by rw [hlang_eq w hw]; exact hall w hw⟩
  · right
    have heq' : f u = f v := (List.cons.inj heq).2
    exact ⟨u, v, hu, hv, heq', by rw [hlang_eq u hu]; exact htu, by rw [hlang_eq v hv]; exact hfv⟩

/-- **Berman (1978) Flagship Theorem 2A (`berman78_E_hard_exp_density`):**
Every language `S` that is `≤_m^p`-hard for `InE = DTIME(2^{O(n)})` has exponential density
`HasExpDensity S`. -/
theorem berman78_E_hard_exp_density {S : Lang} (hHard : IsMHard InE S) : HasExpDensity S := by
  obtain ⟨f, hf, hred⟩ := hHard bermanDiagLang bermanDiagLang_inE
  obtain ⟨e, cf, df, N₀, hlen, hdich⟩ := berman78_diag_forces_injective_or_refutes hf
  refine ⟨cf + 1, df + 1, fun N => ?_⟩
  let j := max N N₀
  obtain ⟨hjn, hcases⟩ := hdich j (le_max_right N N₀)
  let n := Nat.pair e j
  rcases hcases with ⟨hinj, hall⟩ | ⟨u, v, _, _, hfuv, htu, hfv⟩
  · refine ⟨n, le_trans (le_max_left N N₀) hjn, ?_⟩
    exact censusLe_ge_of_inj_on_slice S f n ((cf + 1) * (n + 1) ^ (df + 1)) hinj
      (fun w hw => by simpa [hw] using hlen w)
      (fun w hw => by rw [← hred w]; exact hall w hw)
  · have hcontra : bermanDiagLang u = bermanDiagLang v := by rw [hred u, hred v, hfuv]
    rw [htu, hfv] at hcontra; cases hcontra

/-- **Berman (1978) Flagship Theorem 2B (`berman78_E_hard_not_sparse`):**
No sparse language can be `≤_m^p`-hard for `InE = DTIME(2^{O(n)})`. -/
theorem berman78_E_hard_not_sparse {S : Lang} (hHard : IsMHard InE S) : ¬ IsSparse S :=
  hasExpDensity_implies_not_isSparse (berman78_E_hard_exp_density hHard)

/-- **Berman (1978) Tally Corollary (`berman78_E_hard_not_tally`):**
No tally language can be `≤_m^p`-hard for `InE`. -/
theorem berman78_E_hard_not_tally {T : Lang} (hT : IsTally T) : ¬ IsMHard InE T :=
  fun hHard => berman78_E_hard_not_sparse hHard (isTally_implies_isSparse hT)

/-- **Berman (1978) Co-Sparse Corollary (`berman78_E_hard_not_cosparse`):**
Because `InE` is closed under complementation, no co-sparse language (`IsSparse (complLang S)`)
can be `≤_m^p`-hard for `InE`. -/
theorem berman78_E_hard_not_cosparse {S : Lang} (hHard : IsMHard InE S) :
    ¬ IsSparse (complLang S) := by
  have hHardC : IsMHard InE (complLang S) := fun L hL => by
    have hred := hHard (complLang L) (inE_compl hL)
    simpa [complLang_complLang] using redM_compl hred
  exact berman78_E_hard_not_sparse hHardC

/-- Every `≤_m^p`-hard language for `InE` beats every polynomial cumulative census bound. -/
theorem berman78_E_hard_superpoly_census {S : Lang} (hHard : IsMHard InE S) (cs ds : Nat) :
    ∃ m : Nat, cs * (m + 1) ^ ds < censusLe S m := by
  by_contra h
  push Not at h
  exact berman78_E_hard_not_sparse hHard ⟨cs, ds, h⟩

/-! ## Section 3: Sharpness Theorems & Kernel-Checked `decide`/`rfl` Witnesses -/

/-! ### Section 3A: Non-Tally Exponential Frontier Blowup -/

/-- Marker `CNF` family on `2 * n` variables with `n` clauses `(x_i ∨ x_{n+i})` (`0 ≤ i < n`).
Assigning `x_i = true` deletes clause `i` and erases marker variable `n + i`; assigning `x_i = false`
leaves the unit clause `(x_{n+i})`. Hence all `2^n` depth-`n` branch descendants are pairwise distinct. -/
def markerCNF (n : Nat) : List Clause :=
  (List.range n).map fun i => [(true, i), (true, n + i)]

/-- Iterated reversing variable-0 substitution on a `CNF` clause list along a branch path `bs`. -/
def iterSubstCNF : List Bool → List Clause → List Clause
  | [], cls => cls
  | b :: bs, cls => iterSubstCNF bs (substCNFRev b cls)

/-- Appending a single branch bit `b` applies `substCNFRev b` at the end of `iterSubstCNF`. -/
theorem iterSubstCNF_append_singleton (bs : List Bool) (b : Bool) (cls : List Clause) :
    iterSubstCNF (bs ++ [b]) cls = substCNFRev b (iterSubstCNF bs cls) := by
  induction bs generalizing cls with
  | nil => rfl
  | cons a tl ih => exact ih (substCNFRev a cls)

/-- Iterated non-reversing variable-0 substitution on a single clause. -/
def substClauseIter : List Bool → Clause → Option Clause
  | [], cl => some cl
  | b :: bs, cl => (substClause b cl).bind (substClauseIter bs)

/-- Tests whether variable index `v` appears anywhere in a single clause. -/
def clauseHasVar (v : Nat) (cl : Clause) : Bool :=
  cl.any fun lit => lit.2 == v

/-- Tests whether variable index `v` appears in any clause of a `CNF` formula. -/
def cnfHasVar (v : Nat) (cls : List Clause) : Bool :=
  cls.any (clauseHasVar v)

private theorem substClause_reverse (b : Bool) (cl : Clause) :
    substClause b cl.reverse = (substClause b cl).map List.reverse := by
  induction cl with
  | nil => rfl
  | cons l rest ih =>
      rcases l with ⟨pol, idx⟩
      have h_app : ∀ c₁ c₂ : Clause,
          substClause b (c₁ ++ c₂) =
            match substClause b c₁, substClause b c₂ with
            | some r₁, some r₂ => some (r₁ ++ r₂)
            | _, _ => none := by
        intro c₁; induction c₁ with
        | nil => intro c₂; cases h : substClause b c₂ <;> simp [substClause, h]
        | cons l₁ r₁ ih₁ =>
            intro c₂; rcases l₁ with ⟨p₁, i₁⟩
            cases i₁ with
            | zero =>
                simp only [List.cons_append, substClause]
                by_cases hp : (p₁ == b) = true
                · simp [hp]
                · simp [hp, ih₁]
            | succ j₁ =>
                simp only [List.cons_append, substClause, ih₁]
                cases substClause b r₁ <;> cases substClause b c₂ <;> rfl
      simp only [List.reverse_cons, h_app, ih]
      cases idx with
      | zero =>
          simp only [substClause]
          by_cases hp : (pol == b) = true
          · simp [hp]
          · simp [hp]; cases substClause b rest <;> simp
      | succ j =>
          simp only [substClause]
          cases substClause b rest <;> simp

private theorem substClauseIter_reverse (bs : List Bool) (cl : Clause) :
    substClauseIter bs cl.reverse = (substClauseIter bs cl).map List.reverse := by
  induction bs generalizing cl with
  | nil => rfl
  | cons b tl ih =>
      simp only [substClauseIter, substClause_reverse]
      cases substClause b cl with
      | none => rfl
      | some cl' => simpa using ih cl'

private theorem cnfHasVar_iterSubstCNF (v : Nat) (bs : List Bool) (cls : List Clause) :
    cnfHasVar v (iterSubstCNF bs cls) =
      cls.any (fun cl =>
        match substClauseIter bs cl with
        | none => false
        | some cl' => clauseHasVar v cl') := by
  induction bs generalizing cls with
  | nil => rfl
  | cons b tl ih =>
      simp only [iterSubstCNF, ih, substCNFRev_eq, List.any_reverse, List.any_map]
      apply Bool.eq_iff_iff.mpr
      simp only [substCNF, List.any_eq_true, List.mem_filterMap, Function.comp_apply]
      constructor
      · rintro ⟨cl', ⟨cl, hcl, hs⟩, hhit⟩
        refine ⟨cl, hcl, ?_⟩
        rw [substClauseIter_reverse] at hhit
        simp only [substClauseIter, hs, Option.bind_some]
        cases hres : substClauseIter tl cl' with
        | none => simp [hres] at hhit
        | some r =>
            simp only [hres, Option.map_some] at hhit
            simpa [clauseHasVar, List.any_reverse] using hhit
      · rintro ⟨cl, hcl, hhit⟩
        simp only [substClauseIter] at hhit
        cases hs : substClause b cl with
        | none => simp [hs] at hhit
        | some cl' =>
            simp only [hs, Option.bind_some] at hhit
            refine ⟨cl', ⟨cl, hcl, hs⟩, ?_⟩
            rw [substClauseIter_reverse]
            cases hres : substClauseIter tl cl' with
            | none => simp [hres] at hhit
            | some r =>
                simp only [hres] at hhit
                simpa [clauseHasVar, List.any_reverse] using hhit

private theorem substClauseIter_unit (bs : List Bool) (m : Nat) (h : bs.length ≤ m) :
    substClauseIter bs [(true, m)] = some [(true, m - bs.length)] := by
  induction bs generalizing m with
  | nil => simp [substClauseIter]
  | cons b tl ih =>
      cases m with
      | zero => simp at h
      | succ m' =>
          simp only [substClauseIter, substClause, Option.map_some, Option.bind_some,
            List.length_cons] at h ⊢
          simpa [Nat.succ_sub_succ] using ih m' (by omega)

private theorem substClauseIter_marker (bs : List Bool) (i m : Nat) (him : i < m)
    (hm : bs.length ≤ m) :
    substClauseIter bs [(true, i), (true, m)] =
      if i < bs.length then
        if bs.getD i false then none else some [(true, m - bs.length)]
      else
        some [(true, i - bs.length), (true, m - bs.length)] := by
  induction bs generalizing i m with
  | nil => simp [substClauseIter]
  | cons b tl ih =>
      cases m with
      | zero => omega
      | succ m' =>
          cases i with
          | zero =>
              simp only [substClauseIter, substClause, List.length_cons, Nat.zero_lt_succ, ↓reduceIte,
                List.getD_cons_zero] at hm ⊢
              cases b with
              | true => simp
              | false =>
                  simp only [Option.map_some, Bool.false_eq_true, ↓reduceIte]
                  simpa [Nat.succ_sub_succ] using substClauseIter_unit tl m' (by omega)
          | succ i' =>
              simp only [substClauseIter, substClause, Option.map_some, Option.bind_some,
                List.length_cons, List.getD_cons_succ] at hm ⊢
              rw [ih i' m' (by omega) (by omega)]
              by_cases hilt : i' < tl.length
              · have h1 : i' + 1 < tl.length + 1 := by omega
                simp [hilt, h1, Nat.succ_sub_succ]
              · have h1 : ¬ (i' + 1 < tl.length + 1) := by omega
                simp [hilt, h1, Nat.succ_sub_succ]

/-- Marker variable `n + j - bs.length` survives in `iterSubstCNF bs (markerCNF n)` iff
`bs.getD j false = false` (`j < bs.length ≤ n`). -/
theorem cnfHasVar_markerCNF (n : Nat) (bs : List Bool) (hbs : bs.length ≤ n)
    (j : Nat) (hj : j < bs.length) :
    cnfHasVar (n + j - bs.length) (iterSubstCNF bs (markerCNF n)) = !(bs.getD j false) := by
  rw [cnfHasVar_iterSubstCNF]
  apply Bool.eq_iff_iff.mpr
  simp only [markerCNF, List.any_map, List.any_eq_true, List.mem_range, Function.comp_apply,
    Bool.not_eq_true']
  constructor
  · rintro ⟨i, hi, hhit⟩
    rw [substClauseIter_marker bs i (n + i) (by omega) (by omega)] at hhit
    by_cases hir : i < bs.length
    · simp only [hir, ↓reduceIte] at hhit
      cases hbi : bs.getD i false with
      | true => rw [hbi] at hhit; simp at hhit
      | false =>
          rw [hbi] at hhit
          simp only [Bool.false_eq_true, ↓reduceIte, clauseHasVar, List.any_cons, List.any_nil,
            Bool.or_false, beq_iff_eq] at hhit
          have hij : i = j := by omega
          subst hij; exact hbi
    · simp only [hir, ↓reduceIte, clauseHasVar, List.any_cons, List.any_nil, Bool.or_false,
        Bool.or_eq_true, beq_iff_eq] at hhit
      omega
  · intro hbj
    refine ⟨j, by omega, ?_⟩
    rw [substClauseIter_marker bs j (n + j) (by omega) (by omega)]
    have hbj' : bs[j] = false := by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using hbj
    simp [hj, hbj', clauseHasVar]

/-- Encoded `CNF` branch descendant of `markerCNF n` along prefix `bs` (`|bs| ≤ n`). -/
def markerBranchNode (n : Nat) (bs : List Bool) : Word :=
  encodeCNF (2 * n - bs.length) (iterSubstCNF bs (markerCNF n))

/-- Distinct equal-length prefixes `bs₁, bs₂` (`|bs₁| = |bs₂| ≤ n`) produce distinct encoded
branch descendants `markerBranchNode n bs₁ ≠ markerBranchNode n bs₂`. -/
theorem markerBranchNode_inj (n r : Nat) (hr : r ≤ n) {bs₁ bs₂ : List Bool}
    (h1 : bs₁.length = r) (h2 : bs₂.length = r)
    (heq : markerBranchNode n bs₁ = markerBranchNode n bs₂) : bs₁ = bs₂ := by
  have hdec := congrArg decodeCNF heq
  simp only [markerBranchNode, decodeCNF_encodeCNF, Option.some.injEq, Prod.mk.injEq] at hdec
  have hcls := hdec.2
  apply List.ext_getElem (by omega)
  intro j hj1 hj2
  have hvar1 := cnfHasVar_markerCNF n bs₁ (by omega) j (by omega)
  have hvar2 := cnfHasVar_markerCNF n bs₂ (by omega) j (by omega)
  rw [h1, hcls] at hvar1
  rw [h2] at hvar2
  have hnot : (!bs₁.getD j false) = (!bs₂.getD j false) := hvar1.symm.trans hvar2
  have hgd : bs₁.getD j false = bs₂.getD j false := by
    cases h : bs₁.getD j false <;> cases h' : bs₂.getD j false <;> simp_all
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1,
    List.getElem?_eq_getElem hj2] using hgd

private theorem bermanInsert_id_nodup_mem (x : Word) (a : List Word) (ha : a.Nodup) :
    (bermanInsert id (fun _ => true) x a).Nodup ∧
    ∀ w : Word, w ∈ bermanInsert id (fun _ => true) x a ↔ (w = x ∨ w ∈ a) := by
  have hnd' := bermanInsert_nodup id (fun _ => true) x a (by simpa using ha)
  simp only [List.map_id] at hnd'
  refine ⟨hnd', fun w => ?_⟩
  unfold bermanInsert
  dsimp only [id]
  by_cases hs : hasSameImage id x a = true
  · simp only [hs, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨u, hu, heq⟩ := List.any_eq_true.mp hs
    have hux : u = x := beq_iff_eq.mp heq
    subst hux
    exact ⟨fun hw => Or.inr hw, fun h => h.elim (fun he => he ▸ hu) id⟩
  · have hsf : hasSameImage id x a = false := Bool.eq_false_iff.mpr hs
    simp [hsf]

private theorem bermanPruneFrontier_zero {L : Lang} (d : DisjSelfReducible L) (f : Word → Word)
    (keep : Word → Bool) (x : Word) :
    bermanPruneFrontier d f keep 0 x = bermanInsert f keep x [] := rfl

private theorem bermanPruneFrontier_succ {L : Lang} (d : DisjSelfReducible L) (f : Word → Word)
    (keep : Word → Bool) (r : Nat) (x : Word) :
    bermanPruneFrontier d f keep (r + 1) x =
      bermanRound d f keep (bermanPruneFrontier d f keep r x) :=
  Function.iterate_succ_apply' (bermanRound d f keep) r (bermanInsert f keep x [])

private theorem bermanRound_id_nonbase_spec {L : Lang} (d : DisjSelfReducible L)
    (F : List Word) (hnb : ∀ φ ∈ F, d.isBase φ = false) :
    (bermanRound d id (fun _ => true) F).Nodup ∧
    ∀ w : Word, w ∈ bermanRound d id (fun _ => true) F ↔
      ∃ φ ∈ F, w = d.left φ ∨ w = d.right φ := by
  have hfold : ∀ (Ls acc : List Word),
      (∀ φ ∈ Ls, d.isBase φ = false) → acc.Nodup →
      (Ls.foldl (fun a φ =>
        if d.isBase φ then bermanInsert id (fun _ => true) φ a
        else bermanInsert id (fun _ => true) (d.right φ)
          (bermanInsert id (fun _ => true) (d.left φ) a)) acc).Nodup ∧
      ∀ w : Word, w ∈ Ls.foldl (fun a φ =>
        if d.isBase φ then bermanInsert id (fun _ => true) φ a
        else bermanInsert id (fun _ => true) (d.right φ)
          (bermanInsert id (fun _ => true) (d.left φ) a)) acc ↔
        (w ∈ acc ∨ ∃ φ ∈ Ls, w = d.left φ ∨ w = d.right φ) := by
    intro Ls; induction Ls with
    | nil => intro acc _ hacc; exact ⟨hacc, fun w => by simp⟩
    | cons φ rest ihL =>
        intro acc hL hacc
        have hnb0 := hL φ List.mem_cons_self
        simp only [List.foldl_cons, hnb0, Bool.false_eq_true, ↓reduceIte]
        have h1 := bermanInsert_id_nodup_mem (d.left φ) acc hacc
        have h2 := bermanInsert_id_nodup_mem (d.right φ) _ h1.1
        obtain ⟨hndR, hmemR⟩ := ihL _ (fun ψ hψ => hL ψ (List.mem_cons_of_mem _ hψ)) h2.1
        refine ⟨hndR, fun w => ?_⟩
        rw [hmemR, h2.2, h1.2]
        simp only [List.mem_cons]
        constructor
        · rintro ((rfl | rfl | hw) | ⟨ψ, hψ, hch⟩)
          · exact Or.inr ⟨φ, Or.inl rfl, Or.inr rfl⟩
          · exact Or.inr ⟨φ, Or.inl rfl, Or.inl rfl⟩
          · exact Or.inl hw
          · exact Or.inr ⟨ψ, Or.inr hψ, hch⟩
        · rintro (hw | ⟨ψ, rfl | hψ, hch⟩)
          · exact Or.inl (Or.inr (Or.inr hw))
          · rcases hch with rfl | rfl
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨ψ, hψ, hch⟩
  obtain ⟨hnd, hmem⟩ := hfold F [] hnb List.nodup_nil
  exact ⟨hnd, fun w => by simpa [bermanRound] using hmem w⟩

private theorem bermanPruneFrontier_id_branch {L : Lang} (d : DisjSelfReducible L)
    (node : List Bool → Word) (n : Nat) (x : Word)
    (h0 : node [] = x)
    (hstep : ∀ (r : Nat), r < n → ∀ (bs : List Bool), bs.length = r →
      d.isBase (node bs) = false ∧
      d.left (node bs) = node (bs ++ [false]) ∧
      d.right (node bs) = node (bs ++ [true])) :
    ∀ r : Nat, r ≤ n →
      let F := bermanPruneFrontier d id (fun _ => true) r x
      F.Nodup ∧ ∀ w : Word, w ∈ F ↔ ∃ bs : List Bool, bs.length = r ∧ w = node bs := by
  intro r
  induction r with
  | zero =>
      intro _
      dsimp only
      rw [bermanPruneFrontier_zero]
      have hbi0 : bermanInsert id (fun _ => true) x [] = [x] := rfl
      rw [hbi0]
      refine ⟨List.nodup_singleton _, fun w => ?_⟩
      rw [List.mem_singleton]
      constructor
      · intro hw; exact ⟨[], rfl, hw.trans h0.symm⟩
      · rintro ⟨bs, hbs, rfl⟩
        have hnil : bs = [] := List.eq_nil_of_length_eq_zero hbs
        subst hnil; exact h0
  | succ r ih =>
      intro hr
      obtain ⟨hnd, hmem⟩ := ih (by omega)
      dsimp only
      rw [bermanPruneFrontier_succ]
      let F := bermanPruneFrontier d id (fun _ => true) r x
      have hnbF : ∀ φ ∈ F, d.isBase φ = false := by
        intro φ hφ
        obtain ⟨bs, hbs, rfl⟩ := (hmem φ).mp hφ
        exact (hstep r (by omega) bs hbs).1
      obtain ⟨hnd', hmem'⟩ := bermanRound_id_nonbase_spec d F hnbF
      refine ⟨hnd', fun w => ?_⟩
      rw [hmem']
      constructor
      · rintro ⟨φ, hφ, hch⟩
        obtain ⟨bs, hbs, rfl⟩ := (hmem φ).mp hφ
        rcases hch with rfl | rfl
        · exact ⟨bs ++ [false], by simp [hbs], (hstep r (by omega) bs hbs).2.1⟩
        · exact ⟨bs ++ [true], by simp [hbs], (hstep r (by omega) bs hbs).2.2⟩
      · rintro ⟨bs, hbs, rfl⟩
        have hne : bs ≠ [] := fun h => by subst h; simp at hbs
        have hsplit : bs.dropLast ++ [bs.getLast hne] = bs := List.dropLast_append_getLast hne
        let pref := bs.dropLast
        let b := bs.getLast hne
        have hplen : pref.length = r := by
          have h1 := congrArg List.length hsplit
          simp only [List.length_append, List.length_singleton, hbs] at h1
          dsimp only [pref]; omega
        refine ⟨node pref, (hmem _).mpr ⟨pref, hplen, rfl⟩, ?_⟩
        rw [← hsplit]
        cases hb : b with
        | false =>
            left
            have hstep' := (hstep r (by omega) pref hplen).2.1
            simpa [pref, b, hb] using hstep'.symm
        | true =>
            right
            have hstep' := (hstep r (by omega) pref hplen).2.2
            simpa [pref, b, hb] using hstep'.symm

private theorem cnfSR_isBase : cnfSatLang_disjSelfReducible.isBase = cnfIsBase := rfl
private theorem cnfSR_left : cnfSatLang_disjSelfReducible.left = cnfChild false := rfl
private theorem cnfSR_right : cnfSatLang_disjSelfReducible.right = cnfChild true := rfl

private theorem markerBranchNode_step (n r : Nat) (hr : r < n) (bs : List Bool)
    (hbs : bs.length = r) (b : Bool) :
    cnfIsBase (markerBranchNode n bs) = false ∧
    cnfChild b (markerBranchNode n bs) = markerBranchNode n (bs ++ [b]) := by
  have hsub : 2 * n - bs.length = (2 * n - (r + 1)) + 1 := by omega
  have hnb : cnfIsBase (markerBranchNode n bs) = false := by
    rw [Bool.eq_false_iff]; intro h
    have h0 : cnfRank (markerBranchNode n bs) = 0 := by
      unfold cnfIsBase at h; unfold cnfRank
      simp only [markerBranchNode, decodeCNF_encodeCNF] at h ⊢
      simp only [encodeCNF, fstWord_pairWord, sndWord_pairWord, beq_self_eq_true,
        isTallyWord_tallyWord, evalCNFRaw_spec, decodeWordList_encodeWordList,
        Option.bind_some] at h
      have hmap : List.mapM decodeClause ((iterSubstCNF bs (markerCNF n)).map encodeClause) =
          some (iterSubstCNF bs (markerCNF n)) := by
        induction (iterSubstCNF bs (markerCNF n)) with
        | nil => rfl
        | cons cl rest ih => simp [List.mapM_cons, ih]
      rw [hmap] at h
      rw [hsub] at h; simp [tallyWord, List.replicate_succ] at h
    simp [markerBranchNode, cnfRank, decodeCNF_encodeCNF] at h0; omega
  refine ⟨hnb, ?_⟩
  unfold markerBranchNode
  rw [hsub]
  unfold cnfChild
  have hnb' : cnfIsBase (encodeCNF (2 * n - (r + 1) + 1) (iterSubstCNF bs (markerCNF n))) = false := by
    simpa [markerBranchNode, hsub] using hnb
  rw [hnb']
  simp only [Bool.false_eq_true, ↓reduceIte, encodeCNF, fstWord_pairWord, sndWord_pairWord,
    tallyWord, List.replicate_succ, List.tail_cons, substCNFRaw_encodeClauses,
    List.length_append, List.length_singleton, hbs, iterSubstCNF_append_singleton]

/-- **Sharpness Theorem 3A (`non_tally_frontier_exp_blowup`):**
Without a polynomial-image / tally filter (`f = id`, `keep = fun _ => true`), Berman's exact
frontier-deduplication algorithm `bermanPruneFrontier` on `cnfSatLang_disjSelfReducible` suffers
an exact exponential `2^n` frontier blowup at depth `n` on `markerCNF n`. -/
theorem non_tally_frontier_exp_blowup (n : Nat) :
    (bermanPruneFrontier cnfSatLang_disjSelfReducible id (fun _ => true) n
      (encodeCNF (2 * n) (markerCNF n))).length = 2 ^ n := by
  have hmem_spec := bermanPruneFrontier_id_branch cnfSatLang_disjSelfReducible
    (markerBranchNode n) n (encodeCNF (2 * n) (markerCNF n))
    (by simp [markerBranchNode, iterSubstCNF])
    (fun r hr bs hbs => by
      rw [cnfSR_isBase, cnfSR_left, cnfSR_right]
      exact ⟨(markerBranchNode_step n r hr bs hbs false).1,
        (markerBranchNode_step n r hr bs hbs false).2,
        (markerBranchNode_step n r hr bs hbs true).2⟩)
    n (Nat.le_refl n)
  obtain ⟨hnd, hmem⟩ := hmem_spec
  let F := bermanPruneFrontier cnfSatLang_disjSelfReducible id (fun _ => true) n
    (encodeCNF (2 * n) (markerCNF n))
  let G := (allWords n).map (markerBranchNode n)
  have hG_nd : G.Nodup := by
    rw [List.nodup_map_iff_inj_on (allWords_nodup n)]
    intro u hu v hv heq
    exact markerBranchNode_inj n n (Nat.le_refl n)
      ((mem_allWords_iff n u).mp hu) ((mem_allWords_iff n v).mp hv) heq
  have hsub1 : ∀ w ∈ F, w ∈ G := by
    intro w hw
    obtain ⟨bs, hbs, rfl⟩ := (hmem w).mp hw
    exact List.mem_map.mpr ⟨bs, (mem_allWords_iff n bs).mpr hbs, rfl⟩
  have hsub2 : ∀ w ∈ G, w ∈ F := by
    intro w hw
    obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp hw
    exact (hmem _).mpr ⟨bs, (mem_allWords_iff n bs).mp hbs, rfl⟩
  have hle1 := nodup_length_le_of_subset hnd hsub1
  have hle2 := nodup_length_le_of_subset hG_nd hsub2
  have hGlen : G.length = 2 ^ n := by simp [G, allWords_length]
  rw [hGlen] at hle1 hle2
  exact Nat.le_antisymm hle1 hle2

/-! ### Section 3B: Concrete Dense `E`-Complete Set & `1-tt` Contrast -/

/-- Canonical universal `InE`-complete language `U_E`: decodes `(code, x)` from `w` via
`code := fstWord w`, `x := fstWord (sndWord w)`, runs `code` on `[x]` for `2 ^ |w|` steps,
and accepts iff the simulation halts with a true Boolean result. -/
def universalELang (w : Word) : Bool :=
  wordToBool (simOutWord (fstWord w) (fstWord (sndWord w)) (2 ^ w.length)).tail

/-- Concrete `WProg` deciding `universalELang` in `O(2^{|w|})` steps. -/
def universalEProg : WProg :=
  .letE (pow2ProgAt 0)
    (.ite
      (.unary .tailW
        (.simProg (.unary .fstW (.var 1)) (.unary .fstW (.unary .sndW (.var 1))) (.var 0)))
      (.const [true]) (.const [false]))

/-- `universalELang` belongs to concrete `InE = DTIME(2^{O(n)})`. -/
theorem universalELang_inE : InE universalELang := by
  refine ⟨universalEProg, 6, fun w => ?_⟩
  let n := w.length
  let T := 2 ^ (6 * (n + 1))
  have hn_lt : n < 2 ^ n := by
    induction n with | zero => decide | succ m ih => rw [pow_succ]; omega
  have hpow6 : 9 * 2 ^ n + 2 * n + 40 ≤ T := by
    have h6 : T = 64 * (2 ^ n) ^ 6 := by
      dsimp only [T]; rw [show 6 * (n + 1) = 6 + n * 6 by omega, pow_add, pow_mul]; norm_num
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h1 : 2 ^ n ≤ (2 ^ n) ^ 6 := by simpa using Nat.pow_le_pow_right hpos (by decide : 1 ≤ 6)
    rw [h6]; nlinarith
  obtain ⟨p2, up2, hp2_len, hup2_le, hp2_eval⟩ := evalW_pow2ProgAt 0 [w]
  simp only [List.getD_cons_zero] at hp2_len hup2_le hp2_eval
  have hwlen : w.length = n := rfl
  rw [hwlen] at hp2_len hup2_le hp2_eval
  have hfst_le : (fstWord w).length ≤ n := by rw [← hwlen]; exact fstWord_length_le w
  have hsnd_le : (fstWord (sndWord w)).length ≤ n :=
    le_trans (fstWord_length_le _) (by rw [← hwlen]; exact sndWord_length_le w)
  have hp2' := evalW_fuel_mono (fuel' := T - 1) (by omega) hp2_eval
  let env1 := [p2, w]
  let fB := T - 1 - up2
  have hcE : evalW (fB - 1 - 1 - 1) (.unary .fstW (.var 1)) env1 = some (fstWord w, 2) :=
    evalW_unary_of (by dsimp only [fB]; omega) (evalW_var_of (by dsimp only [fB]; omega))
  have haE : evalW (fB - 1 - 1 - 1 - 2) (.unary .fstW (.unary .sndW (.var 1))) env1 =
      some (fstWord (sndWord w), 3) :=
    evalW_unary_of (by dsimp only [fB]; omega)
      (evalW_unary_of (by dsimp only [fB]; omega) (evalW_var_of (by dsimp only [fB]; omega)))
  have hbE : evalW (fB - 1 - 1 - 1 - 2 - 3) (.var 0) env1 = some (p2, 1) :=
    evalW_var_of (by dsimp only [fB]; omega)
  have hsim := evalW_simProg_of (f := fB - 1 - 1) (by dsimp only [fB]; omega) hcE haE hbE
    (by rw [hp2_len]; dsimp only [fB]; omega)
  rw [hp2_len] at hsim
  have htail := evalW_unary_of (op := .tailW) (by dsimp only [fB]; omega) hsim
  cases hu : wordToBool (simOutWord (fstWord w) (fstWord (sndWord w)) (2 ^ n)).tail with
  | true =>
      have hite := evalW_ite_true_of (e := .const [false]) (by dsimp only [fB]; omega) htail
        (by simpa [evalWUnOp] using hu)
        (evalW_const_of (w := [true]) (by simp only [List.length_singleton]; dsimp only [fB]; omega))
      have hlet := evalW_letE_of (by omega) hp2' hite
      exact ⟨_, by simpa [universalEProg, universalELang, n, hu] using hlet⟩
  | false =>
      have hite := evalW_ite_false_of (t := .const [true]) (by dsimp only [fB]; omega) htail
        (by simpa [evalWUnOp] using hu)
        (evalW_const_of (w := [false]) (by simp only [List.length_singleton]; dsimp only [fB]; omega))
      have hlet := evalW_letE_of (by omega) hp2' hite
      exact ⟨_, by simpa [universalEProg, universalELang, n, hu] using hlet⟩

/-- Linear padding `1^{|x|+1}` built via `foldBitsWith`. -/
def padOne (x : Word) : Word :=
  foldBitsWith (fun z => true :: fstWord (sndWord z)) x x [true]

private theorem padOne_length (x : Word) : (padOne x).length = x.length + 1 := by
  have h : ∀ (bs acc : Word),
      (foldBitsWith (fun z => true :: fstWord (sndWord z)) x bs acc).length =
        bs.length + acc.length := by
    intro bs; induction bs with
    | nil => intro acc; simp [foldBitsWith]
    | cons b tl ih =>
        intro acc; simp only [foldBitsWith, fstWord_pairWord, sndWord_pairWord, ih,
          List.length_cons]; omega
  simpa [padOne] using h x [true]

private theorem polyTimeFn_padOne : PolyTimeFn padOne := by
  have hstep : PolyTimeFn (fun z => true :: fstWord (sndWord z)) :=
    polyTimeFn_consBit true (polyTimeFn_fst (polyTimeFn_snd polyTimeFn_id))
  exact polyTimeFn_foldBits polyTimeFn_id (polyTimeFn_const [true]) hstep 1 1 (fun x k hk => by
    have h : ∀ (bs acc : Word),
        (foldBitsWith (fun z => true :: fstWord (sndWord z)) x bs acc).length =
          bs.length + acc.length := by
      intro bs; induction bs with
      | nil => intro acc; simp [foldBitsWith]
      | cons b tl ih =>
          intro acc; simp only [foldBitsWith, fstWord_pairWord, sndWord_pairWord, ih,
            List.length_cons]; omega
    rw [h]; simp)

/-- Constant-multiple linear padding `1^{c * (|x| + 1)}`. -/
def padMul : Nat → Word → Word
  | 0, _ => []
  | k + 1, x => padMul k x ++ padOne x

private theorem padMul_length (k : Nat) (x : Word) : (padMul k x).length = k * (x.length + 1) := by
  induction k with
  | zero => simp [padMul]
  | succ k ih => simp [padMul, ih, padOne_length, Nat.succ_mul]

private theorem polyTimeFn_padMul (k : Nat) : PolyTimeFn (padMul k) := by
  induction k with
  | zero => exact polyTimeFn_const []
  | succ k ih => exact polyTimeFn_append ih polyTimeFn_padOne

/-- Every language `L ∈ InE` `≤_m^p`-reduces to `universalELang` via linear-time padding. -/
theorem universalELang_mHard : IsMHard InE universalELang := by
  intro L ⟨p, c, hcomp⟩
  let p' := p.sanitize 1
  let e := encodeProg p'
  let red : Word → Word := fun x => pairWord (natToBits e) (pairWord x (padMul c x))
  refine ⟨red, polyTimeFn_pair (polyTimeFn_const (natToBits e))
    (polyTimeFn_pair polyTimeFn_id (polyTimeFn_padMul c)), fun x => ?_⟩
  have hlen : c * (x.length + 1) ≤ (red x).length := by
    simp only [red, pairWord_length, padMul_length]; omega
  have hpow : 2 ^ (c * (x.length + 1)) ≤ 2 ^ (red x).length :=
    Nat.pow_le_pow_right (by decide) hlen
  obtain ⟨u, hu⟩ := hcomp x
  have hu_san : evalW (2 ^ (c * (x.length + 1))) p' [x] = some ([L x], u) := by
    have hs := (evalW_evalLoop_sanitize (2 ^ (c * (x.length + 1)))).1 p [x]
    simpa [p'] using hs.trans hu
  have hu' := evalW_fuel_mono (fuel' := 2 ^ (red x).length) hpow hu_san
  unfold universalELang
  simp only [red, fstWord_pairWord, sndWord_pairWord, simOutWord, bitsToNat_natToBits]
  change L x = wordToBool (match decodeProg (encodeProg p') with
    | none => []
    | some q => match evalW (2 ^ (red x).length) q [x] with
      | none => [] | some (v, _) => true :: v).tail
  rw [decodeProg_encodeProg]; dsimp only; rw [hu']
  cases L x <;> rfl

/-- **Sharpness Theorem 3B (`universalELang_complete_and_dense`):**
`universalELang` is concretely `≤_m^p`-complete for `InE`, has exponential density
`HasExpDensity universalELang`, and is neither sparse nor co-sparse. -/
theorem universalELang_complete_and_dense :
    IsMComplete InE universalELang ∧
    HasExpDensity universalELang ∧
    ¬ IsSparse universalELang ∧
    ¬ IsSparse (complLang universalELang) :=
  ⟨⟨universalELang_inE, universalELang_mHard⟩,
   berman78_E_hard_exp_density universalELang_mHard,
   berman78_E_hard_not_sparse universalELang_mHard,
   berman78_E_hard_not_cosparse universalELang_mHard⟩

/-- **Sharpness Theorem 3C (`sparse_1tt_cosparse_contrast`):**
Under `1`-truth-table reductions (`Red1TT`), every sparse language `S` reduces to its dense
co-sparse complement `complLang S` (which is NOT sparse), illustrating why Berman's non-sparsity
result (`berman78_E_hard_not_sparse`) holds for BOTH sparse and co-sparse sets under `≤_m^p`
via complement closure of `InE`. -/
theorem sparse_1tt_cosparse_contrast {S : Lang} (hS : IsSparse S) :
    Red1TT S (complLang S) ∧ ¬ IsSparse (complLang S) :=
  ⟨red1TT_compl S, isSparse_implies_not_isSparse_compl hS⟩

/-! ### Section 3C: Kernel-Checked `decide`/`rfl` Witnesses -/

/-- Concrete 3-variable satisfiable `CNF` formula `(x₀ ∨ ¬x₁) ∧ (x₁ ∨ x₂) ∧ (¬x₀ ∨ x₂)`. -/
def phi3Sat : Word :=
  encodeCNF 3 [[(true, 0), (false, 1)], [(true, 1), (true, 2)], [(false, 0), (true, 2)]]

/-- Concrete 3-variable unsatisfiable `CNF` formula `(x₀ ∨ x₁) ∧ (¬x₀ ∨ x₁) ∧ (x₀ ∨ ¬x₁) ∧ (¬x₀ ∨ ¬x₁)`. -/
def phi3Unsat : Word :=
  encodeCNF 3
    [[(true, 0), (true, 1)], [(false, 0), (true, 1)],
     [(true, 0), (false, 1)], [(false, 0), (false, 1)]]

/-- Computable tally truth oracle mapping `cnfSatLang w = true` to `[true]` and `false` to `[]`. -/
def satTallyOracle (w : Word) : Word :=
  if cnfSatLang w then [true] else []

/-- Kernel-checked witness: Berman's exact frontier-deduplication algorithm `bermanPruneFrontier`
and `bermanPruneTree` decide the 3-variable `SAT` witness `phi3Sat` (`true`) and `UNSAT` witness
`phi3Unsat` (`false`) while keeping the deduplicated frontier size `≤ 2` at every round `1, 2, 3`. -/
theorem bermanPrune_phi3_witness :
    cnfSatLang phi3Sat = true ∧
    cnfSatLang phi3Unsat = false ∧
    bermanPruneTree cnfSatLang_disjSelfReducible satTallyOracle
      (fun w => isTallyWord (satTallyOracle w)) phi3Sat = true ∧
    bermanPruneTree cnfSatLang_disjSelfReducible satTallyOracle
      (fun w => isTallyWord (satTallyOracle w)) phi3Unsat = false ∧
    (bermanPruneFrontier cnfSatLang_disjSelfReducible satTallyOracle
      (fun w => isTallyWord (satTallyOracle w)) 1 phi3Sat).length ≤ 2 ∧
    (bermanPruneFrontier cnfSatLang_disjSelfReducible satTallyOracle
      (fun w => isTallyWord (satTallyOracle w)) 2 phi3Sat).length ≤ 2 ∧
    (bermanPruneFrontier cnfSatLang_disjSelfReducible satTallyOracle
      (fun w => isTallyWord (satTallyOracle w)) 3 phi3Sat).length ≤ 2 := by
  have hsat3 : cnfSatLang phi3Sat = true := by
    unfold phi3Sat; rw [cnfSatLang_encodeCNF]; decide
  have hunsat3 : cnfSatLang phi3Unsat = false := by
    unfold phi3Unsat; rw [cnfSatLang_encodeCNF]; decide
  have hresp : ∀ u v : Word, satTallyOracle u = satTallyOracle v → cnfSatLang u = cnfSatLang v := by
    intro u v h
    unfold satTallyOracle at h
    cases hu : cnfSatLang u <;> cases hv : cnfSatLang v <;> simp [hu, hv] at h ⊢
  have hdrop : ∀ u : Word, isTallyWord (satTallyOracle u) = false → cnfSatLang u = false := by
    intro u h; unfold satTallyOracle at h
    cases hu : cnfSatLang u <;> simp [hu, isTallyWord] at h ⊢
  have htreeSat := bermanPruneTree_correct cnfSatLang_disjSelfReducible satTallyOracle
    (fun w => isTallyWord (satTallyOracle w)) hresp hdrop phi3Sat
  have htreeUnsat := bermanPruneTree_correct cnfSatLang_disjSelfReducible satTallyOracle
    (fun w => isTallyWord (satTallyOracle w)) hresp hdrop phi3Unsat
  have hcard : ∀ k : Nat,
      (bermanPruneFrontier cnfSatLang_disjSelfReducible satTallyOracle
        (fun w => isTallyWord (satTallyOracle w)) k phi3Sat).length ≤ 2 := by
    intro k
    have hnd := (bermanPruneFrontier_invariants cnfSatLang_disjSelfReducible satTallyOracle
      (fun w => isTallyWord (satTallyOracle w)) hresp hdrop phi3Sat k).2.1
    have hsub : ∀ w ∈ (bermanPruneFrontier cnfSatLang_disjSelfReducible satTallyOracle
        (fun w => isTallyWord (satTallyOracle w)) k phi3Sat).map satTallyOracle,
        w ∈ ([[true], []] : List Word) := by
      intro w hw
      rcases List.mem_map.mp hw with ⟨u, _, rfl⟩
      unfold satTallyOracle; cases cnfSatLang u <;> simp
    have hle := nodup_length_le_of_subset hnd hsub
    simpa using hle
  exact ⟨hsat3, hunsat3, htreeSat.trans hsat3, htreeUnsat.trans hunsat3,
    hcard 1, hcard 2, hcard 3⟩

/-- Concrete colliding map on 3-bit words dropping the last bit. -/
def collMap3 (w : Word) : Word := w.take 2

/-- Kernel-checked witness for both branches of `bermanDiagSlice` on slice `n = 3`:
(1) colliding `collMap3` yields an explicit collision `[false, false, false] ≠ [false, false, true]`
    separated by `bermanDiagSlice collMap3 3`;
(2) injective `id` yields `findCollisionSlice id 3 = pairWord [false] []` and full slice census
    `censusEq (bermanDiagSlice id 3) 3 = 8 = 2^3`. -/
theorem bermanDiagSlice_n3_witness :
    collMap3 [false, false, false] = collMap3 [false, false, true] ∧
    findCollisionSlice collMap3 3 = pairWord [true] [false, false, false] ∧
    bermanDiagSlice collMap3 3 [false, false, false] = true ∧
    bermanDiagSlice collMap3 3 [false, false, true] = false ∧
    findCollisionSlice id 3 = pairWord [false] [] ∧
    censusEq (bermanDiagSlice id 3) 3 = 8 := by
  have hcoll_eq : collMap3 [false, false, false] = collMap3 [false, false, true] := rfl
  have hfind_coll : findCollisionSlice collMap3 3 = pairWord [true] [false, false, false] := by
    have h1 : (scanInner collMap3 [false, false, false] (2 ^ 3) (List.replicate 3 false)
        (pairWord [false] [])).2 = pairWord [true] [false, false, false] := by
      rw [← fixedBits_zero 3]
      rcases scanInner_spec collMap3 3 [false, false, false] (2 ^ 3) 0
          (pairWord [false] []) (by decide) rfl with ⟨_, hall⟩ | ⟨hres, _⟩
      · exfalso
        exact hall 4 (by decide) (by decide) (by decide) (by decide)
      · exact hres
    unfold findCollisionSlice
    change (scanOuter collMap3 3 (7 + 1) [false, false, false] (pairWord [false] [])).2 = _
    rw [scanOuter, h1, scanOuter_found_stays _ _ _ _ _ (by simp [wordToBool])]
  have hfind_inj : findCollisionSlice id 3 = pairWord [false] [] := by
    rcases findCollisionSlice_dichotomy id 3 with ⟨hres, _⟩ | ⟨u, v, _, _, hne, heq, _⟩
    · exact hres
    · exact absurd heq hne
  have hT : bermanDiagSlice collMap3 3 [false, false, false] = true := by
    simp [bermanDiagSlice, hfind_coll, wordToBool]
  have hF : bermanDiagSlice collMap3 3 [false, false, true] = false := by
    simp [bermanDiagSlice, hfind_coll, wordToBool]
  have hcen : censusEq (bermanDiagSlice id 3) 3 = 8 := by
    have hall : ∀ w : Word, bermanDiagSlice id 3 w = true := fun w => by
      simp [bermanDiagSlice, hfind_inj, wordToBool]
    unfold censusEq
    have hfilt : (allWords 3).filter (bermanDiagSlice id 3) = allWords 3 :=
      List.filter_eq_self.mpr fun w _ => hall w
    rw [hfilt, allWords_length]; decide
  exact ⟨hcoll_eq, hfind_coll, hT, hF, hfind_inj, hcen⟩

end PNP.Berman78ExpHardDensityAndSharpnessTheorem
