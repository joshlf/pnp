/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import PNP.CK96BooleanHierarchyOverPHCore

/-!
# Chang–Kadin (1996) Core: Easy–Hard Sequence Induction and `Σ_3^P ⊆ BH_{2k-1}(Σ_2^P)` Collapse

This module formalizes the Chang–Kadin easy–hard sequence induction over fixed-length `UNSAT`
slices (`canonSAT = false`) from Richard Chang and Jim Kadin, *"The Boolean Hierarchy and the
Polynomial Hierarchy: A Closer Connection"*, *SIAM Journal on Computing* **25**(2):340–354 (1996),
`doi:10.1137/s0097539790178069`.

## Contents

1. **Level-`k` Complement Reduction Extraction & Tuple Splicing (Section 1):**
   Extracts a polynomial-time reduction `h` witnessing `canonCoBL k ≤_m^p canonBL k` from
   `co-BH_k(NP) ⊆ BH_k(NP)` (`extractLevelKReduction`), and defines coordinate extraction
   `hCoord`, tuple appending `appendTuple`, and slot splicing `spliceTuple`.
2. **Inductive Easy–Hard Definitions and Level-Dropping Theorem (Section 2):**
   Defines `IsEasyGiven h k m τ hτ y` and `IsHardTuple h k m τ` recursively on hard suffix
   tuples `τ` of length `j < k`. Proves the level-dropping reduction lemma
   `hardTuple_reduces_level`, universal soundness `easyGiven_sound` (holding for every hard
   tuple, maximal or not), top-level completeness `hardTuple_top_complete` (at `j = k - 1`),
   and maximal hard-tuple existence `exists_maximal_hardTuple`.
3. **`NP` / `co-NP` Classification of `IsEasyGiven` and `IsHardTuple` (Section 3):**
   Proves `easyLang_inNP` (deciding `IsEasyGiven` in `InNP` given `(m_unary, τ, y)`) and
   `hardTupleLang_inCoNP` (deciding `IsHardTuple` in `InCoNP` by induction on `j < k`), plus
   `forallOp_inCoNP` (`∀^p · co-NP ⊆ co-NP`) and `hasHardTupleLang_inSigma2`.
4. **Kadin Sparse-Advice Intermediate Theorem (`ck96_bh_collapse_implies_conp_in_nppoly`,
   Section 4):**
   Packages a maximal hard tuple `τ*` at each slice length `m` (together with its index `j* < k`)
   as linear-size advice, proving `complLang canonSAT ∈ InNPPoly` and via `padCanonSAT` uniform
   padding deducing **`∀ L, InCoNP L → InNPPoly L`**.
5. **Exact `BH_{2k-1}(Σ_2^P)` Collapse of `Σ_3^P` (`ck96_bh_collapse_sigma3_in_bh_sigma2`,
   Section 5):**
   For any `L ∈ InSigmaP 3`, pads the inner `InNP` predicate uniformly to length `m(|x|)`,
   constructs the `Σ_2^P` predicates `HardLang j` and `AcceptLang j`, assembles the
   `2 * k - 1` decreasing `Σ_2^P` chain
   `C_{2j} = AcceptLang j ∪ HardLang (j + 1)`, `C_{2j + 1} = HardLang (j + 1)`, verifies exact
   monotonicity and parity at the maximal index `j*`, and concludes
   **`InSigmaP 3 L → InBH (InSigmaP 2) (2 * k - 1) L`**.
-/

set_option autoImplicit false

namespace PNP.CK96

/-! ## Section 1: Level-`k` Complement Reduction Extraction and Tuple Splicing -/

/-- Extract a polynomial-time reduction `h` mapping `canonCoBL k` to `canonBL k` from
`co-BH_k(NP) ⊆ BH_k(NP)`. -/
theorem extractLevelKReduction {k : Nat} (hk : 1 ≤ k)
    (hCol : ∀ L : Lang, InCoBH InNP k L → InBH InNP k L) :
    ∃ h : Word → Word, PolyFn h ∧
      ∀ t : Fin k → Word, evalCoBL k t = evalBL k (decodeTuple k (h (encodeTuple t))) := by
  have hmem : InBH InNP k (canonCoBL k) := hCol (canonCoBL k) (canonCoBL_inCoBH k)
  obtain ⟨h, hh, hred⟩ := canonBL_hard_for_inBH hk hmem
  refine ⟨h, hh, fun t => ?_⟩
  have hr := hred (encodeTuple t)
  simpa [canonCoBL, canonBL, decodeTuple_encodeTuple] using hr

/-- Coordinate `i` of the tuple produced by `h` on `encodeTuple t`. -/
def hCoord (h : Word → Word) (k : Nat) (i : Fin k) (t : Fin k → Word) : Word :=
  decodeTuple k (h (encodeTuple t)) i

/-- Concatenate a prefix tuple `p : Fin r → Word` with a suffix list `τ : List Word` of length
`j` (where `r + j = k`) into a full `Fin k → Word` tuple. -/
def appendTuple {r j k : Nat} (hrj : r + j = k) (p : Fin r → Word) (τ : List Word)
    (hτ : τ.length = j) : Fin k → Word :=
  fun i =>
    if hi : i.1 < r then p ⟨i.1, hi⟩
    else τ[i.1 - r]'(by omega)

/-- Extend a prefix tuple `p : Fin r → Word` by a single word `y` at the last slot `Fin.last r`. -/
def snocTuple {r : Nat} (p : Fin r → Word) (y : Word) : Fin (r + 1) → Word :=
  fun i => if hi : i.1 < r then p ⟨i.1, hi⟩ else y

/-- Evaluating `snocTuple p y` at `i.castSucc` recovers `p i`. -/
@[simp] theorem snocTuple_castSucc {r : Nat} (p : Fin r → Word) (y : Word) (i : Fin r) :
    snocTuple p y i.castSucc = p i := by
  simp [snocTuple, i.2]

/-- Evaluating `snocTuple p y` at `Fin.last r` recovers `y`. -/
@[simp] theorem snocTuple_last {r : Nat} (p : Fin r → Word) (y : Word) :
    snocTuple p y (Fin.last r) = y := by
  simp [snocTuple]

/-- Splice a prefix `p : Fin (k - 1 - τ.length) → Word`, a probe word `y`, and a hard suffix
`τ : List Word` (`τ.length < k`) into a full `Fin k → Word` tuple. -/
def spliceTuple {k : Nat} (τ : List Word) (hτ : τ.length < k)
    (p : Fin (k - 1 - τ.length) → Word) (y : Word) : Fin k → Word :=
  appendTuple (r := k - τ.length) (j := τ.length) (by omega)
    (fun i => if hi : i.1 < k - 1 - τ.length then p ⟨i.1, hi⟩ else y) τ rfl

/-- Appending `p` with `x :: τ` agrees with appending `snocTuple p x` with `τ`. -/
theorem appendTuple_cons_eq {r j k : Nat} (hrj : r + (j + 1) = k) (p : Fin r → Word)
    (x : Word) (τ : List Word) (hτ : τ.length = j) :
    appendTuple hrj p (x :: τ) (by simp [hτ]) =
      appendTuple (r := r + 1) (j := j) (by omega) (snocTuple p x) τ hτ := by
  funext i
  simp only [appendTuple, snocTuple]
  by_cases h1 : i.1 < r
  · have h2 : i.1 < r + 1 := by omega
    simp [h1, h2]
  · by_cases h2 : i.1 < r + 1
    · have heq : i.1 - r = 0 := by omega
      simp [h1, h2, heq]
    · have hge : i.1 - r = (i.1 - (r + 1)) + 1 := by omega
      simp only [h1, h2, ↓reduceDIte]
      have hidx : (x :: τ)[i.1 - r]'(by simp [hτ]; omega) =
          (x :: τ)[(i.1 - (r + 1)) + 1]'(by simp [hτ]; omega) := by
        congr 1
      rw [hidx]; rfl

/-- Splicing `p`, `y`, and `τ` equals `appendTuple` applied to `snocTuple p y` and `τ`. -/
theorem spliceTuple_eq_appendTuple {k : Nat} (τ : List Word) (hτ : τ.length < k)
    (p : Fin (k - 1 - τ.length) → Word) (y : Word) :
    spliceTuple τ hτ p y =
      appendTuple (r := (k - 1 - τ.length) + 1) (j := τ.length) (by omega)
        (snocTuple p y) τ rfl := by
  funext i
  simp only [spliceTuple, appendTuple, snocTuple]
  by_cases h1 : i.1 < k - τ.length
  · have h2 : i.1 < k - 1 - τ.length + 1 := by omega
    simp only [h1, h2, ↓reduceDIte]
  · have h2 : ¬ (i.1 < k - 1 - τ.length + 1) := by omega
    simp only [h1, h2, ↓reduceDIte]
    have hsub : i.1 - (k - τ.length) = i.1 - (k - 1 - τ.length + 1) := by omega
    congr 1

/-! ## Section 2: Inductive Easy–Hard Definitions and Level-Dropping Theorem -/

/-- Chang–Kadin easy predicate at slice length `m` given suffix tuple `τ` (`τ.length < k`):
`y` is easy given `τ` iff some equal-length prefix `p ∈ ({0, 1}^m)^{k - 1 - |τ|}` drives the
top active coordinate `k - 1 - |τ|` of `h` into `canonSAT`. -/
def IsEasyGiven (h : Word → Word) (k m : Nat) (τ : List Word) (hτ : τ.length < k)
    (y : Word) : Prop :=
  ∃ p : Fin (k - 1 - τ.length) → Word,
    (∀ i, (p i).length = m) ∧
    canonSAT (hCoord h k ⟨k - 1 - τ.length, by omega⟩ (spliceTuple τ hτ p y)) = true

/-- Chang–Kadin inductive hard-tuple predicate at slice length `m`:
- `[]` is always a hard `0`-tuple,
- `x :: τ` is a hard `(j + 1)`-tuple iff `j + 1 < k`, `τ` is a hard `j`-tuple, `x.length = m`,
  `canonSAT x = false` (`x ∈ UNSAT^{=m}`), and `¬ IsEasyGiven h k m τ _ x`. -/
def IsHardTuple (h : Word → Word) (k m : Nat) : List Word → Prop
  | [] => True
  | x :: τ =>
      ∃ hlt : τ.length + 1 < k,
        IsHardTuple h k m τ ∧
        x.length = m ∧
        canonSAT x = false ∧
        ¬ IsEasyGiven h k m τ (by omega) x

/-- Every hard tuple has length strictly less than `k` (assuming `1 ≤ k`). -/
theorem IsHardTuple.length_lt {h : Word → Word} {k m : Nat} (hk : 1 ≤ k) {τ : List Word}
    (hH : IsHardTuple h k m τ) : τ.length < k := by
  cases τ with
  | nil => simp; omega
  | cons x τ =>
      rcases hH with ⟨hlt, _⟩
      simpa using hlt

/-- Every element of a hard tuple at slice length `m` has exact length `m`. -/
theorem IsHardTuple.mem_length {h : Word → Word} {k m : Nat} {τ : List Word}
    (hH : IsHardTuple h k m τ) : ∀ w ∈ τ, w.length = m := by
  induction τ with
  | nil => intro _ hw; cases hw
  | cons x τ ih =>
      rcases hH with ⟨_, hτ, hxlen, _, _⟩
      intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hmem
      · exact hxlen
      · exact ih hτ w hmem

/-- Reindexing congruence for `evalCoBL`. -/
theorem evalCoBL_congr {a b : Nat} (h : a = b) (p : Fin a → Word) :
    evalCoBL a p = evalCoBL b (fun i => p ⟨i.1, by omega⟩) := by
  subst h; rfl

/-- Reindexing congruence for `evalBL`. -/
theorem evalBL_congr {a b : Nat} (h : a = b) (p : Fin a → Word) :
    evalBL a p = evalBL b (fun i => p ⟨i.1, by omega⟩) := by
  subst h; rfl

/-- **Core Level-Dropping Induction (`hardTuple_reduces_level`):**
Fixing any hard `j`-tuple `τ` at slice length `m` drops the level-`k` reduction `h` to a valid
level-`(k - j)` reduction on all equal-length `m`-bit `(k - j)`-tuples. -/
theorem hardTuple_reduces_level {h : Word → Word} {k m : Nat} (hk : 1 ≤ k)
    (hRed : ∀ t : Fin k → Word, evalCoBL k t = evalBL k (decodeTuple k (h (encodeTuple t)))) :
    ∀ (τ : List Word) (hH : IsHardTuple h k m τ),
      ∀ (p : Fin (k - τ.length) → Word), (∀ i, (p i).length = m) →
        evalCoBL (k - τ.length) p =
          evalBL (k - τ.length) (fun i : Fin (k - τ.length) =>
            hCoord h k ⟨i.1, by have := hH.length_lt hk; omega⟩
              (appendTuple (by have := hH.length_lt hk; omega) p τ rfl)) := by
  intro τ
  induction τ with
  | nil =>
      intro hH p _
      have hAp : appendTuple (r := k - ([] : List Word).length) (j := ([] : List Word).length)
          (k := k) (by simp) p [] rfl = fun i : Fin k => p ⟨i.1, by simp⟩ := by
        funext i; simp [appendTuple, i.2]
      have hEq1 : evalCoBL (k - ([] : List Word).length) p =
          evalCoBL k (fun i : Fin k => p ⟨i.1, by simp⟩) := evalCoBL_congr (by simp) p
      have hEq2 : evalBL (k - ([] : List Word).length) (fun i : Fin (k - ([] : List Word).length) =>
            hCoord h k ⟨i.1, by simp⟩ (appendTuple (k := k) (by simp) p [] rfl)) =
          evalBL k (decodeTuple k (h (encodeTuple (fun i : Fin k => p ⟨i.1, by simp⟩)))) := by
        rw [hAp]
        exact evalBL_congr (by simp) _
      rw [hEq1, hEq2]
      exact hRed (fun i : Fin k => p ⟨i.1, by simp⟩)
  | cons x τ ih =>
      intro hH p hpLen
      rcases hH with ⟨hlt, hτH, hxlen, hxUnsat, hxNotEasy⟩
      have hprev := ih hτH
      let r := k - (x :: τ).length
      have hr_ge : 1 ≤ r := by simp only [r, List.length_cons]; omega
      have hprev_eq : k - τ.length = r + 1 := by simp only [r, List.length_cons]; omega
      let p' : Fin (k - τ.length) → Word := fun i =>
        snocTuple p x ⟨i.1, by omega⟩
      have hp'Len : ∀ i, (p' i).length = m := by
        intro i; dsimp only [p', snocTuple]
        split_ifs with h1
        · exact hpLen ⟨i.1, h1⟩
        · exact hxlen
      have hstep := hprev p' hp'Len
      let full : Fin k → Word := appendTuple (by simp only [List.length_cons]; omega) p (x :: τ) rfl
      have hfullEq : appendTuple (r := k - τ.length) (j := τ.length) (by omega) p' τ rfl = full := by
        have hac := appendTuple_cons_eq (r := r) (j := τ.length) (k := k)
          (by simp only [r, List.length_cons]; omega) p x τ rfl
        have hEqL : full = appendTuple (r := r) (j := τ.length + 1)
            (by simp only [r, List.length_cons]; omega) p (x :: τ) (by simp) := rfl
        rw [hEqL, hac]
        funext i
        simp only [appendTuple, p']
        by_cases hi : i.1 < k - τ.length
        · have hi' : i.1 < r + 1 := by omega
          simp [hi, hi']
        · have hi' : ¬ (i.1 < r + 1) := by omega
          simp only [hi, hi', ↓reduceDIte]
          congr 1; omega
      have htopFalse : canonSAT (hCoord h k ⟨r, by simp only [r, List.length_cons]; omega⟩ full) = false := by
        cases hsat : canonSAT (hCoord h k ⟨r, by simp only [r, List.length_cons]; omega⟩ full) with
        | false => rfl
        | true =>
            exfalso
            apply hxNotEasy
            refine ⟨fun i => p ⟨i.1, by simp only [List.length_cons]; omega⟩,
              fun i => hpLen ⟨i.1, by simp only [List.length_cons]; omega⟩, ?_⟩
            have hsp : spliceTuple τ (by omega)
                (fun i => p ⟨i.1, by simp only [List.length_cons]; omega⟩) x = full := by
              rw [spliceTuple_eq_appendTuple, ← hfullEq]
              funext i
              simp only [appendTuple, snocTuple, p']
              by_cases h1 : i.1 < k - 1 - τ.length + 1
              · have h2 : i.1 < k - τ.length := by omega
                simp only [h1, h2, ↓reduceDIte]
                by_cases h3 : i.1 < k - 1 - τ.length
                · have h4 : i.1 < k - (x :: τ).length := by simp only [List.length_cons]; omega
                  simp only [h3, h4, ↓reduceDIte]
                · have h4 : ¬ (i.1 < k - (x :: τ).length) := by simp only [List.length_cons]; omega
                  simp only [h3, h4, ↓reduceDIte]
              · have h2 : ¬ (i.1 < k - τ.length) := by omega
                simp only [h1, h2, ↓reduceDIte]
                congr 1; omega
            have hidxEq : (⟨k - 1 - τ.length, by omega⟩ : Fin k) =
                ⟨r, by simp only [r, List.length_cons]; omega⟩ := by
              apply Fin.ext; simp only [r, List.length_cons]; omega
            rw [hsp, hidxEq]
            exact hsat
      obtain ⟨q, hq⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
      have hEqCo : evalCoBL (k - τ.length) p' =
          evalCoBL (q + 2) (fun i : Fin (q + 2) => p' ⟨i.1, by omega⟩) :=
        evalCoBL_congr (by omega) p'
      have hEqBL : evalBL (k - τ.length)
            (fun i : Fin (k - τ.length) =>
              hCoord h k ⟨i.1, by omega⟩ (appendTuple (by omega) p' τ rfl)) =
          evalBL (q + 2) (fun i : Fin (q + 2) => hCoord h k ⟨i.1, by omega⟩ full) := by
        rw [hfullEq]
        exact evalBL_congr (by omega) _
      rw [hEqCo, hEqBL] at hstep
      simp only [evalCoBL, evalBL] at hstep
      have hlastP : p' ⟨(Fin.last (q + 1)).1, by omega⟩ = x := by
        simp only [p', snocTuple, Fin.val_last]
        split_ifs with hlt0
        · exfalso; simp only [r, List.length_cons] at hq; simp only [List.length_cons] at hlt0; omega
        · rfl
      have hlastZ : (⟨(Fin.last (q + 1)).1, by omega⟩ : Fin k) =
          ⟨r, by simp only [r, List.length_cons]; omega⟩ := by
        apply Fin.ext; simp [hq]
      have hinitP : (fun i : Fin (q + 1) => p' ⟨i.castSucc.1, by omega⟩) =
          (fun i : Fin (q + 1) => p ⟨i.1, by omega⟩) := by
        funext i
        simp only [p', snocTuple, Fin.val_castSucc]
        split_ifs with hi
        · rfl
        · exfalso; have := i.2; simp only [r, List.length_cons] at hq
          simp only [List.length_cons] at hi; omega
      have hinitEq : evalCoBL (q + 1) (fun i : Fin (q + 1) => p ⟨i.1, by omega⟩) =
          evalCoBL r p := (evalCoBL_congr hq p).symm
      have hinitBL : evalBL (q + 1)
            (fun i : Fin (q + 1) => hCoord h k ⟨i.castSucc.1, by omega⟩ full) =
          evalBL r (fun i : Fin r => hCoord h k ⟨i.1, by simp only [r, List.length_cons]; omega⟩ full) :=
        (evalBL_congr hq (fun i : Fin r =>
          hCoord h k ⟨i.1, by simp only [r, List.length_cons]; omega⟩ full)).symm
      split_ifs at hstep with heven
      · rw [hinitP, hlastP, hlastZ, hxUnsat, htopFalse] at hstep
        simp only [Bool.or_false, Bool.not_false, Bool.and_true] at hstep
        rw [hinitEq, hinitBL] at hstep
        exact hstep
      · rw [hinitP, hlastP, hlastZ, hxUnsat, htopFalse] at hstep
        simp only [Bool.not_false, Bool.and_true, Bool.or_false] at hstep
        rw [hinitEq, hinitBL] at hstep
        exact hstep

/-- **Universal Soundness of `IsEasyGiven` (`easyGiven_sound`):**
For EVERY hard tuple `τ` (maximal or not) and EVERY `m`-bit word `y`, if `y` is easy given `τ`,
then `canonSAT y = false` (`y ∈ UNSAT^{=m}`). -/
theorem easyGiven_sound {h : Word → Word} {k m : Nat} (hk : 1 ≤ k)
    (hRed : ∀ t : Fin k → Word, evalCoBL k t = evalBL k (decodeTuple k (h (encodeTuple t))))
    {τ : List Word} (hH : IsHardTuple h k m τ) {y : Word} (hylen : y.length = m)
    (heasy : IsEasyGiven h k m τ (hH.length_lt hk) y) :
    canonSAT y = false := by
  have hlt := hH.length_lt hk
  rcases heasy with ⟨p, hpLen, hsatTop⟩
  let r := k - τ.length
  have hr_ge : 1 ≤ r := by omega
  let py : Fin r → Word := fun i =>
    if hi : i.1 < k - 1 - τ.length then p ⟨i.1, hi⟩ else y
  have hpyLen : ∀ i, (py i).length = m := by
    intro i; dsimp only [py]; split_ifs with hi
    · exact hpLen ⟨i.1, hi⟩
    · exact hylen
  have hred := hardTuple_reduces_level hk hRed τ hH py hpyLen
  have hEqFull : appendTuple (r := k - τ.length) (j := τ.length) (by omega) py τ rfl =
      spliceTuple τ hlt p y := by
    funext i; rfl
  rw [hEqFull] at hred
  cases hr : r with
  | zero => omega
  | succ r' =>
      cases r' with
      | zero =>
          have hr1 : k - τ.length = 1 := hr
          have h1 : evalCoBL (k - τ.length) py = !canonSAT y := by
            have h0 : py ⟨0, by omega⟩ = y := by
              simp only [py]; split_ifs with h0 <;> [omega; rfl]
            rw [evalCoBL_congr hr1 py]
            simpa [evalCoBL] using congrArg (fun w => !canonSAT w) h0
          have h2 : evalBL (k - τ.length)
                (fun i => hCoord h k ⟨i.1, by omega⟩ (spliceTuple τ hlt p y)) =
              canonSAT (hCoord h k ⟨k - 1 - τ.length, by omega⟩ (spliceTuple τ hlt p y)) := by
            rw [evalBL_congr hr1]
            have hidx : (⟨0, by omega⟩ : Fin k) = ⟨k - 1 - τ.length, by omega⟩ := by
              apply Fin.ext; dsimp only; omega
            simp only [evalBL]
            exact congrArg (fun idx => canonSAT (hCoord h k idx (spliceTuple τ hlt p y))) hidx
          rw [h1, h2, hsatTop] at hred
          cases hc : canonSAT y <;> simp [hc] at hred ⊢
      | succ q =>
          have hrq : k - τ.length = q + 2 := hr
          rw [evalCoBL_congr hrq py, evalBL_congr hrq] at hred
          have hlastY : py ⟨(Fin.last (q + 1)).1, by omega⟩ = y := by
            simp only [py, Fin.val_last]; split_ifs with h0 <;> [omega; rfl]
          have hlastIdx : (⟨(Fin.last (q + 1)).1, by omega⟩ : Fin k) =
              ⟨k - 1 - τ.length, by omega⟩ := by
            apply Fin.ext; simp only [Fin.val_last]; omega
          simp only [evalCoBL, evalBL] at hred
          have htop : canonSAT (hCoord h k ⟨(Fin.last (q + 1)).1, by omega⟩ (spliceTuple τ hlt p y)) = true := by
            rw [hlastIdx]; exact hsatTop
          rw [hlastY, htop] at hred
          split_ifs at hred
          · simp only [Bool.not_true, Bool.and_false] at hred
            cases hc : canonSAT y <;> simp [hc] at hred ⊢
          · simp only [Bool.or_true] at hred
            cases hc : canonSAT y <;> simp [hc] at hred ⊢

/-- **Top-Level Completeness (`hardTuple_top_complete`):**
For any hard `(k - 1)`-tuple `τ`, `IsEasyGiven` is an exact characterization of `UNSAT^{=m}`:
`IsEasyGiven h k m τ _ y ↔ canonSAT y = false`. -/
theorem hardTuple_top_complete {h : Word → Word} {k m : Nat} (hk : 1 ≤ k)
    (hRed : ∀ t : Fin k → Word, evalCoBL k t = evalBL k (decodeTuple k (h (encodeTuple t))))
    {τ : List Word} (hH : IsHardTuple h k m τ) (htop : τ.length = k - 1)
    {y : Word} (hylen : y.length = m) :
    IsEasyGiven h k m τ (hH.length_lt hk) y ↔ canonSAT y = false := by
  constructor
  · exact easyGiven_sound hk hRed hH hylen
  · intro hyUnsat
    have hlt := hH.length_lt hk
    let p0 : Fin (k - 1 - τ.length) → Word := fun i => Fin.elim0 ⟨i.1, by have := i.2; omega⟩
    have hp0Len : ∀ i, (p0 i).length = m := fun i => False.elim (by have := i.2; omega)
    refine ⟨p0, hp0Len, ?_⟩
    let py : Fin (k - τ.length) → Word := fun i =>
      if hi : i.1 < k - 1 - τ.length then p0 ⟨i.1, hi⟩ else y
    have hpyLen : ∀ i, (py i).length = m := fun i => by
      dsimp only [py]; split_ifs with hi
      · omega
      · exact hylen
    have hred := hardTuple_reduces_level hk hRed τ hH py hpyLen
    have hr1 : k - τ.length = 1 := by omega
    have hEqFull : appendTuple (r := k - τ.length) (j := τ.length) (by omega) py τ rfl =
        spliceTuple τ hlt p0 y := by funext i; rfl
    rw [hEqFull] at hred
    have h1 : evalCoBL (k - τ.length) py = !canonSAT y := by
      have h0 : py ⟨0, by omega⟩ = y := by
        simp only [py]; split_ifs with h0 <;> [omega; rfl]
      rw [evalCoBL_congr hr1 py]
      simpa [evalCoBL] using congrArg (fun w => !canonSAT w) h0
    have h2 : evalBL (k - τ.length)
          (fun i => hCoord h k ⟨i.1, by omega⟩ (spliceTuple τ hlt p0 y)) =
        canonSAT (hCoord h k ⟨k - 1 - τ.length, by omega⟩ (spliceTuple τ hlt p0 y)) := by
      rw [evalBL_congr hr1]
      have hidx : (⟨0, by omega⟩ : Fin k) = ⟨k - 1 - τ.length, by omega⟩ := by
        apply Fin.ext; dsimp only; omega
      simp only [evalBL]
      exact congrArg (fun idx => canonSAT (hCoord h k idx (spliceTuple τ hlt p0 y))) hidx
    rw [h1, h2, hyUnsat] at hred
    simpa using hred.symm

/-- **Maximal Hard Tuple Existence (`exists_maximal_hardTuple`):**
At every slice length `m`, there exists a maximal hard-tuple order `jStar < k` such that:
1. A hard `jStar`-tuple exists,
2. No hard `(jStar + 1)`-tuple exists, and
3. Every hard `jStar`-tuple `τ` exactly decides `UNSAT^{=m}` via `IsEasyGiven h k m τ _ y`. -/
theorem exists_maximal_hardTuple {h : Word → Word} {k : Nat} (hk : 1 ≤ k)
    (hRed : ∀ t : Fin k → Word, evalCoBL k t = evalBL k (decodeTuple k (h (encodeTuple t))))
    (m : Nat) :
    ∃ jStar : Nat, jStar < k ∧
      (∃ τ : List Word, τ.length = jStar ∧ IsHardTuple h k m τ) ∧
      (¬ ∃ τ' : List Word, τ'.length = jStar + 1 ∧ IsHardTuple h k m τ') ∧
      (∀ (τ : List Word) (hH : IsHardTuple h k m τ), τ.length = jStar →
        ∀ (y : Word), y.length = m →
          (canonSAT y = false ↔ IsEasyGiven h k m τ (hH.length_lt hk) y)) := by
  -- Find the largest `j < k` admitting a hard `j`-tuple by downward recursion from `k - 1`.
  have hfind : ∀ n : Nat, n < k →
      (∃ τ : List Word, τ.length = n ∧ IsHardTuple h k m τ) ∨
      (∃ j : Nat, j < n ∧ (∃ τ : List Word, τ.length = j ∧ IsHardTuple h k m τ) ∧
        ¬ ∃ τ' : List Word, τ'.length = j + 1 ∧ IsHardTuple h k m τ') := by
    intro n
    induction n with
    | zero => intro _; exact Or.inl ⟨[], rfl, trivial⟩
    | succ n ih =>
        intro hlt
        open Classical in
        by_cases hex : ∃ τ : List Word, τ.length = n + 1 ∧ IsHardTuple h k m τ
        · exact Or.inl hex
        · rcases ih (by omega) with hprev | ⟨j, hjn, hexj, hno⟩
          · exact Or.inr ⟨n, Nat.lt_succ_self n, hprev, hex⟩
          · exact Or.inr ⟨j, by omega, hexj, hno⟩
  have hmax : ∃ jStar : Nat, jStar < k ∧
      (∃ τ : List Word, τ.length = jStar ∧ IsHardTuple h k m τ) ∧
      (¬ ∃ τ' : List Word, τ'.length = jStar + 1 ∧ IsHardTuple h k m τ') := by
    rcases hfind (k - 1) (by omega) with htop | ⟨j, hjlt, hexj, hno⟩
    · refine ⟨k - 1, by omega, htop, ?_⟩
      rintro ⟨τ', hlen', hH'⟩
      have := hH'.length_lt hk
      omega
    · exact ⟨j, by omega, hexj, hno⟩
  rcases hmax with ⟨jStar, hjlt, hex, hno⟩
  refine ⟨jStar, hjlt, hex, hno, fun τ hH hlen y hylen => ?_⟩
  constructor
  · intro hyUnsat
    by_cases htop : τ.length = k - 1
    · exact (hardTuple_top_complete hk hRed hH htop hylen).mpr hyUnsat
    · by_contra hnotEasy
      apply hno
      refine ⟨y :: τ, by simp [hlen], ?_⟩
      exact ⟨by omega, hH, hylen, hyUnsat, hnotEasy⟩
  · exact easyGiven_sound hk hRed hH hylen

/-! ## Section 3: `NP` and `co-NP` Classification of `IsEasyGiven` and `IsHardTuple` -/

/-- Decidable-in-`NP` language encoding `IsEasyGiven h k m (List.ofFn t) _ y` on
`pairWord (pairWord m_unary (encodeTuple t)) y` where `m = m_unary.length`. -/
noncomputable def easyLang (h : Word → Word) (k j : Nat) (hjk : j < k) : Lang :=
  fun z =>
    open Classical in
    let m := (fstWord (fstWord z)).length
    let t := decodeTuple j (sndWord (fstWord z))
    let y := sndWord z
    decide (IsEasyGiven h k m (List.ofFn t) (by simpa using hjk) y)

/-- Complement of any `InNP` language lies in `InCoNP`. -/
theorem complLang_inCoNP {L : Lang} (hL : InNP L) : InCoNP (complLang L) := by
  change InNP (complLang (complLang L))
  rw [complLang_complLang]
  exact hL

/-- Characterization of `easyLang h k j hjk z = true`. -/
theorem easyLang_eq_true_iff (h : Word → Word) (k j : Nat) (hjk : j < k) (z : Word) :
    easyLang h k j hjk z = true ↔
      IsEasyGiven h k (fstWord (fstWord z)).length
        (List.ofFn (decodeTuple j (sndWord (fstWord z)))) (by simpa using hjk) (sndWord z) := by
  unfold easyLang; simp

/-- `easyLang h k j hjk` belongs to `InNP` whenever `h` is a `PolyFn`. -/
theorem easyLang_inNP {h : Word → Word} (hh : PolyFn h) (k j : Nat) (hjk : j < k) :
    InNP (easyLang h k j hjk) := by
  rw [inNP_iff_exists_inP]
  obtain ⟨qh, hqh⟩ := hh.length_bound
  let r := k - 1 - j
  let qFull : PolyBound := ⟨2 * k + 1, 1⟩
  let qSatW : PolyBound := qh.comp qFull
  let qPref : PolyBound := ⟨2 * r + 1, 1⟩
  let qWit : PolyBound := (qPref.scale 2).add (qSatW.add (PolyBound.const 1))
  let fullCoord : Fin k → Word → Word := fun idx zw =>
    let z := fstWord zw
    let pEnc := fstWord (sndWord zw)
    if idx.1 < r then
      nthWordVal idx.1 pEnc
    else if idx.1 = r then
      sndWord z
    else
      nthWordVal (idx.1 - (r + 1)) (sndWord (fstWord z))
  have hfullCoord : ∀ idx : Fin k, PolyFn (fullCoord idx) := fun idx => by
    dsimp only [fullCoord]
    split_ifs
    · exact polyFn_nthConst idx.1 (polyFn_fst (polyFn_snd polyFn_id))
    · exact polyFn_snd (polyFn_fst polyFn_id)
    · exact polyFn_nthConst (idx.1 - (r + 1)) (polyFn_snd (polyFn_fst (polyFn_fst polyFn_id)))
  let hOutFn : Word → Word := fun zw =>
    nthWordVal r (h (encodeTuple (fun idx : Fin k => fullCoord idx zw)))
  have hhOut : PolyFn hOutFn :=
    polyFn_nthConst r (polyFn_comp hh (polyFn_encodeTuple fullCoord hfullCoord))
  have hLenAll : ∀ ls : List (Fin r),
      InP (fun zw => ls.all fun i =>
        decide ((nthWordVal i.1 (fstWord (sndWord zw))).length =
          (fstWord (fstWord (fstWord zw))).length)) := by
    intro ls
    induction ls with
    | nil => exact inP_constTrue
    | cons i ls ih =>
        have hi : InP (fun zw =>
            decide ((nthWordVal i.1 (fstWord (sndWord zw))).length =
              (fstWord (fstWord (fstWord zw))).length)) :=
          polyFn_lenEq (polyFn_nthConst i.1 (polyFn_fst (polyFn_snd polyFn_id)))
            (polyFn_fst (polyFn_fst (polyFn_fst polyFn_id)))
        exact (inP_inter hi ih).congr (fun zw => by simp [interLang])
  let V : Lang := fun zw =>
    ((List.finRange r).all fun i =>
      decide ((nthWordVal i.1 (fstWord (sndWord zw))).length =
        (fstWord (fstWord (fstWord zw))).length)) &&
    canonSATVerifier (hOutFn zw) (sndWord (sndWord zw))
  have hV : InP V := by
    have hsat : InP (fun zw => canonSATVerifier (hOutFn zw) (sndWord (sndWord zw))) :=
      inP_pullback ⟨fun zw => pairWord (hOutFn zw) (sndWord (sndWord zw)),
        polyFn_pair hhOut (polyFn_snd (polyFn_snd polyFn_id)),
        fun zw => by simp⟩ canonSATVerifier_inP
    exact inP_inter (hLenAll (List.finRange r)) hsat
  have hTupleEq : ∀ (z : Word) (p : Fin r → Word) (satWit : Word),
      (fun idx : Fin k => fullCoord idx (pairWord z (pairWord (encodeTuple p) satWit))) =
        spliceTuple (List.ofFn (decodeTuple j (sndWord (fstWord z)))) (by simpa using hjk)
          (fun i => p ⟨i.1, by simp only [r]; have := i.2; simp only [List.length_ofFn] at this; exact this⟩)
          (sndWord z) := by
    intro z p satWit
    funext idx
    simp only [fullCoord, fstWord_pairWord, sndWord_pairWord, spliceTuple, appendTuple]
    by_cases h1 : idx.1 < r
    · have h2 : idx.1 < k - (List.ofFn (decodeTuple j (sndWord (fstWord z)))).length := by
        simp only [List.length_ofFn]; omega
      have h3 : idx.1 < k - 1 - (List.ofFn (decodeTuple j (sndWord (fstWord z)))).length := by
        simp only [List.length_ofFn]; exact h1
      simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]
      have hnth := decodeTuple_encodeTuple p
      exact congrFun hnth ⟨idx.1, h1⟩
    · by_cases h2 : idx.1 = r
      · have h3 : r < k - j := by simp only [r]; omega
        have h4 : ¬ (r < k - 1 - j) := by simp only [r]; omega
        simp only [h2, lt_irrefl, List.length_ofFn, h3, h4, ↓reduceDIte, ↓reduceIte]
      · have h3 : ¬ (idx.1 < k - (List.ofFn (decodeTuple j (sndWord (fstWord z)))).length) := by
          simp only [List.length_ofFn]; omega
        simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte, List.getElem_ofFn, decodeTuple]
        congr 1; simp only [List.length_ofFn]; omega
  refine ⟨qWit, V, hV, fun z => ?_⟩
  rw [easyLang_eq_true_iff]
  unfold IsEasyGiven
  constructor
  · rintro ⟨p, hpLen, hsat⟩
    simp only [canonSAT, decide_eq_true_eq] at hsat
    rcases hsat with ⟨satWit, hsatLen, hsatOk⟩
    let p' : Fin r → Word := fun i => p ⟨i.1, by simp only [List.length_ofFn]; exact i.2⟩
    refine ⟨pairWord (encodeTuple p') satWit, ?_, ?_⟩
    · have hm_le : (fstWord (fstWord z)).length ≤ z.length :=
        le_trans (fstWord_length_le _) (fstWord_length_le _)
      have hpEncLe : (encodeTuple p').length ≤ qPref.eval z.length := by
        have h1 := encodeTuple_length_le p' z.length (fun i => by
          dsimp only [p']
          have := hpLen ⟨i.1, by simp only [List.length_ofFn]; exact i.2⟩
          omega)
        simp only [qPref, PolyBound.eval, pow_one]; nlinarith
      have hFullLen : (encodeTuple (spliceTuple (List.ofFn (decodeTuple j (sndWord (fstWord z))))
          (by simpa using hjk) p (sndWord z))).length ≤ qFull.eval z.length := by
        have hcoordLe : ∀ idx : Fin k,
            (spliceTuple (List.ofFn (decodeTuple j (sndWord (fstWord z))))
              (by simpa using hjk) p (sndWord z) idx).length ≤ z.length := by
          intro idx
          simp only [spliceTuple, appendTuple]
          split_ifs with h1 h2
          · have := hpLen ⟨idx.1, h2⟩; omega
          · exact sndWord_length_le z
          · simp only [List.getElem_ofFn]
            exact le_trans (decodeTuple_length_le j (sndWord (fstWord z)) _)
              (le_trans (sndWord_length_le _) (fstWord_length_le z))
        have h1 := encodeTuple_length_le _ z.length hcoordLe
        simp only [qFull, PolyBound.eval, pow_one]; nlinarith
      have hsatWitLe : satWit.length ≤ qSatW.eval z.length := by
        have h1 : (hCoord h k ⟨k - 1 - (List.ofFn (decodeTuple j (sndWord (fstWord z)))).length,
            by simp only [List.length_ofFn]; omega⟩
            (spliceTuple (List.ofFn (decodeTuple j (sndWord (fstWord z))))
              (by simpa using hjk) p (sndWord z))).length ≤
            (h (encodeTuple (spliceTuple (List.ofFn (decodeTuple j (sndWord (fstWord z))))
              (by simpa using hjk) p (sndWord z)))).length :=
          decodeTuple_length_le k _ _
        have h2 := hqh (encodeTuple (spliceTuple (List.ofFn (decodeTuple j (sndWord (fstWord z))))
          (by simpa using hjk) p (sndWord z)))
        have h3 := qh.eval_mono hFullLen
        have h4 := qh.eval_comp_le qFull z.length
        simp only [qSatW]; omega
      have hA := (qPref.scale 2).eval_add_le (qSatW.add (PolyBound.const 1)) z.length
      have hB := qSatW.eval_add_le (PolyBound.const 1) z.length
      simp only [PolyBound.eval_scale, PolyBound.eval_const] at hA hB
      simp only [pairWord_length, qWit]; omega
    · simp only [V, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, fstWord_pairWord,
        sndWord_pairWord]
      refine ⟨fun i _ => ?_, ?_⟩
      · have hnth := congrFun (decodeTuple_encodeTuple p') i
        simp only [decodeTuple] at hnth
        rw [hnth]
        exact hpLen ⟨i.1, by simp only [List.length_ofFn]; exact i.2⟩
      · have hOutEq : hOutFn (pairWord z (pairWord (encodeTuple p') satWit)) =
            hCoord h k ⟨k - 1 - (List.ofFn (decodeTuple j (sndWord (fstWord z)))).length,
              by simp only [List.length_ofFn]; omega⟩
              (spliceTuple (List.ofFn (decodeTuple j (sndWord (fstWord z))))
                (by simpa using hjk) p (sndWord z)) := by
          dsimp only [hOutFn, hCoord]
          have ht := hTupleEq z p' satWit
          have hpEq : (fun i : Fin (k - 1 - (List.ofFn (decodeTuple j (sndWord (fstWord z)))).length) =>
              p' ⟨i.1, by simp only [r]; have := i.2; simp only [List.length_ofFn] at this; exact this⟩) = p := by
            funext i; rfl
          rw [hpEq] at ht
          rw [ht]
          simp only [decodeTuple, r, List.length_ofFn]
        rw [hOutEq]; exact hsatOk
  · rintro ⟨w, _, hVok⟩
    simp only [V, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, fstWord_pairWord,
      sndWord_pairWord] at hVok
    rcases hVok with ⟨hallLen, hsatOk⟩
    let p : Fin (k - 1 - (List.ofFn (decodeTuple j (sndWord (fstWord z)))).length) → Word :=
      fun i => nthWordVal i.1 (fstWord w)
    refine ⟨p, fun i => hallLen ⟨i.1, by simp only [r]; have := i.2; simp only [List.length_ofFn] at this; exact this⟩
      (List.mem_finRange _), ?_⟩
    have hOutEq : hOutFn (pairWord z w) =
        hCoord h k ⟨k - 1 - (List.ofFn (decodeTuple j (sndWord (fstWord z)))).length,
          by simp only [List.length_ofFn]; omega⟩
          (spliceTuple (List.ofFn (decodeTuple j (sndWord (fstWord z))))
            (by simpa using hjk) p (sndWord z)) := by
      dsimp only [hOutFn, hCoord]
      have ht : (fun idx : Fin k => fullCoord idx (pairWord z w)) =
          spliceTuple (List.ofFn (decodeTuple j (sndWord (fstWord z)))) (by simpa using hjk)
            p (sndWord z) := by
        funext idx
        simp only [fullCoord, fstWord_pairWord, sndWord_pairWord, spliceTuple, appendTuple, p]
        by_cases h1 : idx.1 < r
        · have h2 : idx.1 < k - (List.ofFn (decodeTuple j (sndWord (fstWord z)))).length := by
            simp only [List.length_ofFn]; omega
          have h3 : idx.1 < k - 1 - (List.ofFn (decodeTuple j (sndWord (fstWord z)))).length := by
            simp only [List.length_ofFn]; exact h1
          simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]
        · by_cases h2 : idx.1 = r
          · have h3 : r < k - j := by simp only [r]; omega
            have h4 : ¬ (r < k - 1 - j) := by simp only [r]; omega
            simp only [h2, lt_irrefl, List.length_ofFn, h3, h4, ↓reduceDIte, ↓reduceIte]
          · have h3 : ¬ (idx.1 < k - (List.ofFn (decodeTuple j (sndWord (fstWord z)))).length) := by
              simp only [List.length_ofFn]; omega
            simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte, List.getElem_ofFn, decodeTuple]
            congr 1; simp only [List.length_ofFn]; omega
      rw [ht]; simp only [decodeTuple, r, List.length_ofFn]
    rw [hOutEq] at hsatOk
    simp only [canonSAT, decide_eq_true_eq]
    have hleW : (sndWord w).length ≤
        (hCoord h k ⟨k - 1 - (List.ofFn (decodeTuple j (sndWord (fstWord z)))).length,
          by simp only [List.length_ofFn]; omega⟩
          (spliceTuple (List.ofFn (decodeTuple j (sndWord (fstWord z))))
            (by simpa using hjk) p (sndWord z))).length := by
      simp only [canonSATVerifier, Bool.and_eq_true, decide_eq_true_eq] at hsatOk
      exact le_trans hsatOk.1
        (le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _) (fstWord_length_le _)))
    exact ⟨sndWord w, hleW, hsatOk⟩

/-- Language deciding `IsHardTuple h k m (List.ofFn (decodeTuple j τEnc))` on
`pairWord m_unary τEnc` where `m = m_unary.length`. -/
noncomputable def hardTupleLang (h : Word → Word) (k j : Nat) : Lang :=
  fun z =>
    open Classical in
    decide (IsHardTuple h k (fstWord z).length (List.ofFn (decodeTuple j (sndWord z))))

/-- Characterization of `hardTupleLang h k j z = true`. -/
theorem hardTupleLang_eq_true_iff (h : Word → Word) (k j : Nat) (z : Word) :
    hardTupleLang h k j z = true ↔
      IsHardTuple h k (fstWord z).length (List.ofFn (decodeTuple j (sndWord z))) := by
  unfold hardTupleLang; simp

/-- `hardTupleLang h k j` belongs to `InCoNP` for every `j < k` when `h` is a `PolyFn`. -/
theorem hardTupleLang_inCoNP {h : Word → Word} (hh : PolyFn h) (k : Nat) :
    ∀ (j : Nat), j < k → InCoNP (hardTupleLang h k j) := by
  intro j
  induction j with
  | zero =>
      intro _
      have hEq : hardTupleLang h k 0 = constTrueLang := by
        funext z; simp [hardTupleLang, IsHardTuple, constTrueLang]
      rw [hEq]; exact (closedBoolClass_inPiP 1).constTrue
  | succ j ih =>
      intro hjk
      let htailLang : Lang := fun z => hardTupleLang h k j (pairWord (fstWord z) (sndWord (sndWord z)))
      let hlenLang : Lang := fun z => decide ((fstWord (sndWord z)).length = (fstWord z).length)
      let hunsatLang : Lang := fun z => complLang canonSAT (fstWord (sndWord z))
      let hnotEasyLang : Lang := fun z =>
        complLang (easyLang h k j (by omega))
          (pairWord (pairWord (fstWord z) (sndWord (sndWord z))) (fstWord (sndWord z)))
      have htail : InCoNP htailLang :=
        (closedBoolClass_inPiP 1).pullback
          ⟨fun z => pairWord (fstWord z) (sndWord (sndWord z)),
            polyFn_pair (polyFn_fst polyFn_id) (polyFn_snd (polyFn_snd polyFn_id)),
            fun _ => rfl⟩ (ih (by omega))
      have hlen : InCoNP hlenLang :=
        (closedBoolClass_inPiP 1).inPSubset
          (polyFn_lenEq (polyFn_fst (polyFn_snd polyFn_id)) (polyFn_fst polyFn_id))
      have hunsat : InCoNP hunsatLang :=
        (closedBoolClass_inPiP 1).pullback
          ⟨fun z => fstWord (sndWord z), polyFn_fst (polyFn_snd polyFn_id), fun _ => rfl⟩
          (complLang_inCoNP canonSAT_inNP)
      have hnotEasy : InCoNP hnotEasyLang :=
        (closedBoolClass_inPiP 1).pullback
          ⟨fun z => pairWord (pairWord (fstWord z) (sndWord (sndWord z))) (fstWord (sndWord z)),
            polyFn_pair (polyFn_pair (polyFn_fst polyFn_id) (polyFn_snd (polyFn_snd polyFn_id)))
              (polyFn_fst (polyFn_snd polyFn_id)),
            fun _ => rfl⟩
          (complLang_inCoNP (easyLang_inNP hh k j (by omega)))
      have hcomb : InCoNP (interLang (interLang htailLang hlenLang) (interLang hunsatLang hnotEasyLang)) :=
        (closedBoolClass_inPiP 1).inter
          ((closedBoolClass_inPiP 1).inter htail hlen)
          ((closedBoolClass_inPiP 1).inter hunsat hnotEasy)
      have hEq : hardTupleLang h k (j + 1) =
          interLang (interLang htailLang hlenLang) (interLang hunsatLang hnotEasyLang) := by
        funext z
        apply Bool.eq_iff_iff.mpr
        have hlist : List.ofFn (decodeTuple (j + 1) (sndWord z)) =
            fstWord (sndWord z) :: List.ofFn (decodeTuple j (sndWord (sndWord z))) := by
          rw [List.ofFn_succ]; congr 1
        rw [hardTupleLang_eq_true_iff, hlist]
        simp only [IsHardTuple, interLang, htailLang, hlenLang, hunsatLang, hnotEasyLang,
          complLang, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
          hardTupleLang_eq_true_iff, fstWord_pairWord, sndWord_pairWord]
        have heasyF : easyLang h k j (by omega)
            (pairWord (pairWord (fstWord z) (sndWord (sndWord z))) (fstWord (sndWord z))) = false ↔
            ¬ IsEasyGiven h k (fstWord z).length
              (List.ofFn (decodeTuple j (sndWord (sndWord z))))
              (by simp only [List.length_ofFn]; omega)
              (fstWord (sndWord z)) := by
          rw [Bool.eq_false_iff, ne_eq, easyLang_eq_true_iff]
          simp only [fstWord_pairWord, sndWord_pairWord]
        rw [heasyF]
        constructor
        · rintro ⟨_, hτ, hxlen, hxU, hxNE⟩
          exact ⟨⟨hτ, hxlen⟩, hxU, fun he => hxNE (by simpa using he)⟩
        · rintro ⟨⟨hτ, hxlen⟩, hxU, hxNE⟩
          exact ⟨by simpa using hjk, hτ, hxlen, hxU, fun he => hxNE (by simpa using he)⟩
      rwa [hEq]

/-- Universal quantification preserves `InCoNP` (`∀^p · co-NP ⊆ co-NP`). -/
theorem forallOp_inCoNP {L : Lang} (hL : ForallOp InCoNP L) : InCoNP L := by
  rcases hL with ⟨q, V, hV, hspec⟩
  have hcomp : ExistsOp InNP (complLang L) := by
    refine ⟨q, complLang V, hV, fun x => ?_⟩
    have hx := hspec x
    simp only [complLang, Bool.not_eq_true'] at hx ⊢
    constructor
    · intro hLf
      by_contra hno
      push Not at hno
      have hLt : L x = true := hx.mpr fun w hw => by
        have := hno w hw
        cases hv : V (pairWord x w) <;> simp_all
      rw [hLf] at hLt; cases hLt
    · rintro ⟨w, hw, hVf⟩
      by_contra hne
      have hLt : L x = true := by cases hl : L x <;> simp_all
      have hVt := hx.mp hLt w hw
      rw [hVf] at hVt; cases hVt
  exact existsOp_idempotent (closedBoolClass_inPiP 0) hcomp

/-- Language `hasHardTupleLang h k j m_unary` deciding whether a hard `j`-tuple exists at
slice length `m = m_unary.length`. -/
noncomputable def hasHardTupleLang (h : Word → Word) (k j : Nat) : Lang :=
  fun m_unary =>
    open Classical in
    decide (∃ τ : List Word, τ.length = j ∧ IsHardTuple h k m_unary.length τ)

/-- `hasHardTupleLang h k j` belongs to `InSigmaP 2` for every `j < k` when `h` is a `PolyFn`. -/
theorem hasHardTupleLang_inSigma2 {h : Word → Word} (hh : PolyFn h) (k j : Nat) (hjk : j < k) :
    InSigmaP 2 (hasHardTupleLang h k j) := by
  let q : PolyBound := ⟨2 * j + 1, 1⟩
  refine ⟨q, hardTupleLang h k j, hardTupleLang_inCoNP hh k j hjk, fun m_unary => ?_⟩
  simp only [hasHardTupleLang, hardTupleLang, decide_eq_true_eq, fstWord_pairWord, sndWord_pairWord]
  constructor
  · rintro ⟨τ, hlen, hH⟩
    let t : Fin j → Word := fun i => τ[i.1]'(by omega)
    have hOfFn : List.ofFn t = τ := by
      apply List.ext_getElem (by simp [hlen])
      intro i hi _; simp [t]
    refine ⟨encodeTuple t, ?_, ?_⟩
    · have h1 := encodeTuple_length_le t m_unary.length (fun i =>
        le_of_eq (hH.mem_length _ (List.getElem_mem (by omega))))
      simp only [q, PolyBound.eval, pow_one]; nlinarith
    · rw [decodeTuple_encodeTuple, hOfFn]; exact hH
  · rintro ⟨w, _, hH⟩
    exact ⟨List.ofFn (decodeTuple j w), by simp, hH⟩

/-! ## Section 4: Kadin's Sparse-Advice Intermediate Theorem (`co-NP ⊆ NP/poly`) -/

/-- Under `co-BH_k(NP) ⊆ BH_k(NP)` (`k ≥ 1`), `complLang canonSAT` belongs to `InNPPoly`. -/
theorem complCanonSAT_inNPPoly {k : Nat} (hk : 1 ≤ k)
    (hCol : ∀ L : Lang, InCoBH InNP k L → InBH InNP k L) :
    InNPPoly (complLang canonSAT) := by
  obtain ⟨h, hh, hRed⟩ := extractLevelKReduction hk hCol
  -- For each `j : Fin k`, obtain an `InP` witness verifier `(qw j, Vj)` for `easyLang h k j.1 j.2`.
  have heasy : ∀ j : Fin k, ∃ (qw : PolyBound) (Vj : Lang), InP Vj ∧
      ∀ z : Word, easyLang h k j.1 j.2 z = true ↔
        ∃ w : Word, w.length ≤ qw.eval z.length ∧ Vj (pairWord z w) = true :=
    fun j => (inNP_iff_exists_inP _).mp (easyLang_inNP hh k j.1 j.2)
  choose qws Vs hVsP hVsSpec using heasy
  -- Uniform polynomial bounds across all `j : Fin k`:
  let qa : PolyBound := ⟨4 * k + 4, 1⟩
  -- For `|x| = n` and `|a| ≤ qa n`, the `easyLang` input `z = ((0^n, sndWord a), x)` has length
  -- bounded by `qEasyIn n`.
  let qEasyIn : PolyBound := ⟨16 * k + 24, 1⟩
  let qMaxW : PolyBound :=
    (List.finRange k).foldl (fun acc j => acc.add (qws j)) (PolyBound.const 0)
  have hqMaxW : ∀ j : Fin k, ∀ m : Nat, (qws j).eval m ≤ qMaxW.eval m := by
    intro j m
    have hfold : ∀ (ls : List (Fin k)) (init : PolyBound),
        (init.eval m ≤ (ls.foldl (fun acc i => acc.add (qws i)) init).eval m) ∧
        (∀ i ∈ ls, (qws i).eval m ≤ (ls.foldl (fun acc i => acc.add (qws i)) init).eval m) := by
      intro ls
      induction ls with
      | nil => intro init; exact ⟨le_refl _, fun _ hi => by cases hi⟩
      | cons i ls ih =>
          intro init
          obtain ⟨h1, h2⟩ := ih (init.add (qws i))
          refine ⟨le_trans (init.le_add_left (qws i) m) h1, fun r hr => ?_⟩
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hmem
          · exact le_trans (init.le_add_right (qws r) m) h1
          · exact h2 r hmem
    exact (hfold (List.finRange k) (PolyBound.const 0)).2 j (List.mem_finRange j)
  let qw : PolyBound := qMaxW.comp qEasyIn
  -- Combined `InP` verifier dispatching on `fstWord a == unary j.1`.
  let easyIn : Word → Word := fun xaw =>
    let xa := fstWord xaw
    let x := fstWord xa
    let a := sndWord xa
    pairWord (pairWord (List.replicate x.length false) (sndWord a)) x
  have heasyIn : PolyFn easyIn :=
    polyFn_pair
      (polyFn_pair (polyFn_unaryLen (polyFn_fst (polyFn_fst polyFn_id)))
        (polyFn_snd (polyFn_snd (polyFn_fst polyFn_id))))
      (polyFn_fst (polyFn_fst polyFn_id))
  let V : Lang := fun xaw =>
    (List.finRange k).any fun j =>
      (fstWord (sndWord (fstWord xaw)) == unary j.1) &&
      decide ((sndWord xaw).length ≤ (qws j).eval (easyIn xaw).length) &&
      Vs j (pairWord (easyIn xaw) (sndWord xaw))
  have hVP : InP V := by
    have haux : ∀ ls : List (Fin k),
        InP (fun xaw => ls.any fun j =>
          (fstWord (sndWord (fstWord xaw)) == unary j.1) &&
          decide ((sndWord xaw).length ≤ (qws j).eval (easyIn xaw).length) &&
          Vs j (pairWord (easyIn xaw) (sndWord xaw))) := by
      intro ls
      induction ls with
      | nil => exact inP_constFalse
      | cons j ls ih =>
          have htag : InP (fun xaw => fstWord (sndWord (fstWord xaw)) == unary j.1) :=
            polyFn_eq (polyFn_fst (polyFn_snd (polyFn_fst polyFn_id))) (polyFn_const (unary j.1))
          have hlen : InP (fun xaw => decide ((sndWord xaw).length ≤ (qws j).eval (easyIn xaw).length)) :=
            (polyFn_lenLe (polyFn_snd polyFn_id)
              (polyFn_comp (polyFn_polyUnary (qws j)) heasyIn)).congr (fun xaw => by simp)
          have hVj : InP (fun xaw => Vs j (pairWord (easyIn xaw) (sndWord xaw))) :=
            inP_pullback ⟨fun xaw => pairWord (easyIn xaw) (sndWord xaw),
              polyFn_pair heasyIn (polyFn_snd polyFn_id), fun _ => rfl⟩ (hVsP j)
          exact (inP_union (inP_inter (inP_inter htag hlen) hVj) ih).congr (fun xaw => by
            simp [unionLang, interLang])
    exact haux (List.finRange k)
  refine ⟨qa, qw, V, hVP, fun n => ?_⟩
  obtain ⟨jStar, hjlt, ⟨τStar, hτLen, hτHard⟩, _, hτExact⟩ := exists_maximal_hardTuple hk hRed n
  let jFin : Fin k := ⟨jStar, hjlt⟩
  let tStar : Fin jStar → Word := fun i => τStar[i.1]'(by omega)
  have hOfFn : List.ofFn tStar = τStar := by
    apply List.ext_getElem (by simp [hτLen])
    intro i hi _; simp [tStar]
  let a : Word := pairWord (unary jStar) (encodeTuple tStar)
  have haLen : a.length ≤ qa.eval n := by
    have htLen := encodeTuple_length_le tStar n (fun i =>
      le_of_eq (hτHard.mem_length _ (List.getElem_mem (by omega))))
    simp only [a, pairWord_length, unary_length, qa, PolyBound.eval, pow_one]
    nlinarith
  refine ⟨a, haLen, fun x hxlen => ?_⟩
  have hExact := hτExact τStar hτHard hτLen x hxlen
  have hEasyEq :
      easyLang h k jStar hjlt
        (pairWord (pairWord (List.replicate x.length false) (encodeTuple tStar)) x) = true ↔
      canonSAT x = false := by
    simp only [easyLang, decide_eq_true_eq, fstWord_pairWord, sndWord_pairWord,
      List.length_replicate, decodeTuple_encodeTuple]
    have hEq : IsEasyGiven h k x.length (List.ofFn tStar) (by simpa using hjlt) x ↔
        IsEasyGiven h k n τStar (hτHard.length_lt hk) x := by
      subst hxlen; simp [hOfFn]
    rw [hEq, hExact]
  have huniq : ∀ j : Fin k, (unary jStar == unary j.1) = (jFin == j) := by
    intro j
    by_cases hij : jFin = j
    · subst hij; simp [jFin]
    · have hne : unary jStar ≠ unary j.1 := by
        intro he; have hlen := congrArg List.length he; simp only [unary_length] at hlen
        exact hij (Fin.ext (by simp [jFin]; omega))
      simp [hij, beq_false_of_ne hne]
  have heasyInLen : (pairWord (pairWord (List.replicate x.length false) (encodeTuple tStar)) x).length ≤
      qEasyIn.eval n := by
    have htLen := encodeTuple_length_le tStar n (fun i =>
      le_of_eq (hτHard.mem_length _ (List.getElem_mem (by omega))))
    simp only [pairWord_length, List.length_replicate, hxlen, qEasyIn, PolyBound.eval, pow_one]
    nlinarith
  simp only [complLang, Bool.not_eq_true']
  constructor
  · intro hxUnsat
    have hE := hEasyEq.mpr hxUnsat
    let z0 := pairWord (pairWord (List.replicate x.length false) (encodeTuple tStar)) x
    obtain ⟨w, hw, hVw⟩ := (hVsSpec jFin z0).mp hE
    have hwQ : w.length ≤ qw.eval n := by
      have h1 := hqMaxW jFin z0.length
      have h2 : qMaxW.eval z0.length ≤ qMaxW.eval (qEasyIn.eval n) := qMaxW.eval_mono heasyInLen
      have h3 := qMaxW.eval_comp_le qEasyIn n
      simp only [qw]; omega
    refine ⟨w, hwQ, ?_⟩
    simp only [V, List.any_eq_true]
    refine ⟨jFin, List.mem_finRange jFin, ?_⟩
    simp only [fstWord_pairWord, sndWord_pairWord, easyIn, a, huniq, beq_self_eq_true,
      Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hw, hVw⟩
  · rintro ⟨w, _, hVw⟩
    simp only [V, List.any_eq_true] at hVw
    rcases hVw with ⟨j, _, hj⟩
    simp only [fstWord_pairWord, sndWord_pairWord, easyIn, a, huniq, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at hj
    rcases hj with ⟨⟨rfl, hw⟩, hVj⟩
    exact hEasyEq.mp ((hVsSpec jFin _).mpr ⟨w, hw, hVj⟩)

/-- **Kadin's Sparse-Advice Intermediate Theorem (`ck96_bh_collapse_implies_conp_in_nppoly`):**
If `co-BH_k(NP) ⊆ BH_k(NP)` for any `k ≥ 1`, then `co-NP ⊆ NP/poly`. -/
theorem ck96_bh_collapse_implies_conp_in_nppoly {k : Nat} (hk : 1 ≤ k)
    (hCol : ∀ L : Lang, InCoBH InNP k L → InBH InNP k L) :
    ∀ L : Lang, InCoNP L → InNPPoly L := by
  obtain ⟨qa, qw, V, hVP, hAdv⟩ := complCanonSAT_inNPPoly hk hCol
  intro L hL
  obtain ⟨f, hf, hred⟩ := canonSAT_hard_for_inNP hL
  obtain ⟨qf, hqf⟩ := hf.length_bound
  let pm : PolyBound := (qf.scale 2).add (PolyBound.const 1)
  let padFn : Word → Word := fun x => padCanonSAT (f x) (pm.eval x.length)
  have hpad : PolyFn padFn := polyFn_padCanonSAT hf pm
  let V' : Lang := fun xaw =>
    let y := padFn (fstWord (fstWord xaw))
    V (pairWord (pairWord y (sndWord (fstWord xaw))) ((sndWord xaw).take (qw.eval y.length)))
  have hVP' : InP V' := by
    let fy : Word → Word := fun xaw => padFn (fstWord (fstWord xaw))
    have hfy : PolyFn fy := polyFn_comp hpad (polyFn_fst (polyFn_fst polyFn_id))
    let fproj : Word → Word := fun xaw =>
      pairWord (pairWord (fy xaw) (sndWord (fstWord xaw)))
        ((sndWord xaw).take (qw.eval (fy xaw).length))
    have hfproj : PolyFn fproj :=
      (polyFn_pair
        (polyFn_pair hfy (polyFn_snd (polyFn_fst polyFn_id)))
        (polyFn_takeLen (polyFn_comp (polyFn_polyUnary qw) hfy) (polyFn_snd polyFn_id))).congr
        (fun xaw => by simp [fproj, fy])
    exact inP_pullback ⟨fproj, hfproj, fun _ => rfl⟩ hVP
  refine ⟨qa.comp pm, qw.comp pm, V', hVP', fun n => ?_⟩
  obtain ⟨a, haLen, haSpec⟩ := hAdv (pm.eval n)
  refine ⟨a, le_trans haLen (qa.eval_comp_le pm n), fun x hxlen => ?_⟩
  have hfit : 2 * (fstWord (f x)).length + 1 ≤ pm.eval x.length := by
    have h1 := fstWord_length_le (f x)
    have h2 := hqf x
    have h3 := (qf.scale 2).eval_add_le (PolyBound.const 1) x.length
    simp only [PolyBound.eval_scale, PolyBound.eval_const] at h3
    simp only [pm]; omega
  have hlenEq : (padFn x).length = pm.eval n := by
    simp only [padFn]; rw [padCanonSAT_length hfit, hxlen]
  have hLiff : L x = true ↔ complLang canonSAT (padFn x) = true := by
    simp only [padFn, complLang]
    rw [canonSAT_padCanonSAT hfit, ← hred x]
    simp [complLang]
  rw [hLiff, haSpec (padFn x) hlenEq]
  constructor
  · rintro ⟨w, hw, hVw⟩
    refine ⟨w, le_trans hw (qw.eval_comp_le pm n), ?_⟩
    have hw' : w.length ≤ qw.eval (padFn x).length := by rwa [hlenEq]
    simpa [V', List.take_of_length_le hw'] using hVw
  · rintro ⟨w, _, hVw⟩
    simp only [V', fstWord_pairWord, sndWord_pairWord] at hVw
    refine ⟨w.take (qw.eval (padFn x).length), ?_, hVw⟩
    rw [hlenEq]
    exact List.length_take_le (qw.eval (pm.eval n)) w

/-! ## Section 5: Exact `BH_{2k-1}(Σ_2^P)` Collapse of `Σ_3^P` -/

/-- Padding a `PolyFn` `f` to the length of another `PolyFn` `g` is in `PolyFn`. -/
theorem polyFn_padCanonSAT_len {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => padCanonSAT (f x) (g x).length) := by
  let coreFn : Word → Word := fun x => fstWord (f x)
  have hcore : PolyFn coreFn := polyFn_fst hf
  have hlen2 : PolyFn (fun x => false :: (coreFn x ++ coreFn x)) :=
    polyFn_consBit false (polyFn_append hcore hcore)
  have hdrop : PolyFn (fun x => (List.replicate (g x).length false).drop
      (false :: (coreFn x ++ coreFn x)).length) :=
    polyFn_dropLen hlen2 (polyFn_unaryLen hg)
  exact (polyFn_pair hcore hdrop).congr (fun x => by
    simp only [padCanonSAT, coreFn, List.drop_replicate, List.length_cons, List.length_append]
    congr 2; omega)

/-- Dropping the head of a hard `(j + 1)`-tuple leaves a hard `j`-tuple. -/
theorem isHardTuple_tail {h : Word → Word} {k m : Nat} {x : Word} {τ : List Word}
    (hH : IsHardTuple h k m (x :: τ)) : IsHardTuple h k m τ :=
  hH.2.1

/-- Existence of a hard `j`-tuple is downward closed: if a hard `j₂`-tuple exists and `j₁ ≤ j₂`,
then a hard `j₁`-tuple exists. -/
theorem exists_hardTuple_of_le {h : Word → Word} {k m j₁ j₂ : Nat} (hle : j₁ ≤ j₂)
    (hex : ∃ τ : List Word, τ.length = j₂ ∧ IsHardTuple h k m τ) :
    ∃ τ : List Word, τ.length = j₁ ∧ IsHardTuple h k m τ := by
  have hstep : ∀ d : Nat,
      (∃ τ : List Word, τ.length = j₁ + d ∧ IsHardTuple h k m τ) →
      ∃ τ : List Word, τ.length = j₁ ∧ IsHardTuple h k m τ := by
    intro d
    induction d with
    | zero => intro hex0; simpa using hex0
    | succ d ih =>
        rintro ⟨τ, hlen, hH⟩
        cases τ with
        | nil => simp at hlen
        | cons x τ' =>
            simp only [List.length_cons] at hlen
            exact ih ⟨τ', by omega, isHardTuple_tail hH⟩
  exact hstep (j₂ - j₁) (by rwa [Nat.add_sub_of_le hle])

/-- Helper establishing `InSigmaP 2` membership for the level-`j` acceptance predicate
`AcceptLang` inside the Chang–Kadin `Σ_3^P` collapse. -/
private theorem acceptLang_inSigma2 {h f : Word → Word} (hh : PolyFn h) (hf : PolyFn f)
    (q₁ q₂ pm : PolyBound) (k j : Nat) (hjk : j < k) :
    InSigmaP 2 (fun x =>
      open Classical in
      decide (∃ τ : List Word, ∃ hlen : τ.length = j, IsHardTuple h k (pm.eval x.length) τ ∧
        ∃ u : Word, u.length ≤ q₁.eval x.length ∧
          ∀ v : Word, v.length ≤ q₂.eval (pairWord x u).length →
            ¬ IsEasyGiven h k (pm.eval x.length) τ (by omega)
              (padCanonSAT (f (pairWord (pairWord x u) v)) (pm.eval x.length)))) := by
  let phi : Word → Word → Word → Word := fun x u v =>
    padCanonSAT (f (pairWord (pairWord x u) v)) (pm.eval x.length)
  let Inner : Lang := fun z =>
    open Classical in
    let x := fstWord (fstWord z)
    let τEnc := sndWord (fstWord z)
    let u := sndWord z
    decide (∀ v : Word, v.length ≤ q₂.eval (pairWord x u).length →
      easyLang h k j hjk
        (pairWord (pairWord (List.replicate (pm.eval x.length) false) τEnc) (phi x u v)) = false)
  have hInner_iff : ∀ z : Word, Inner z = true ↔
      ∀ v : Word, v.length ≤ q₂.eval (pairWord (fstWord (fstWord z)) (sndWord z)).length →
        easyLang h k j hjk
          (pairWord (pairWord (List.replicate (pm.eval (fstWord (fstWord z)).length) false)
            (sndWord (fstWord z))) (phi (fstWord (fstWord z)) (sndWord z) v)) = false := by
    intro z; unfold Inner; simp
  have hInner_inCoNP : InCoNP Inner := by
    let qXUOfZ : PolyBound := ⟨3, 1⟩
    let qV : PolyBound := q₂.comp qXUOfZ
    let fxZ : Word → Word := fun zv => fstWord (fstWord (fstWord zv))
    let fτZ : Word → Word := fun zv => sndWord (fstWord (fstWord zv))
    let fuZ : Word → Word := fun zv => sndWord (fstWord zv)
    let fvZ : Word → Word := fun zv => sndWord zv
    have hfx : PolyFn fxZ := polyFn_fst (polyFn_fst (polyFn_fst polyFn_id))
    have hfτ : PolyFn fτZ := polyFn_snd (polyFn_fst (polyFn_fst polyFn_id))
    have hfu : PolyFn fuZ := polyFn_snd (polyFn_fst polyFn_id)
    have hfv : PolyFn fvZ := polyFn_snd polyFn_id
    have hfxu : PolyFn (fun zv => pairWord (fxZ zv) (fuZ zv)) := polyFn_pair hfx hfu
    have hphiZ : PolyFn (fun zv => phi (fxZ zv) (fuZ zv) (fvZ zv)) :=
      (polyFn_padCanonSAT_len
        (polyFn_comp hf (polyFn_pair hfxu hfv))
        (polyFn_comp (polyFn_polyUnary pm) hfx)).congr (fun zv => by simp [phi])
    let argEasy : Word → Word := fun zv =>
      pairWord (pairWord (List.replicate (pm.eval (fxZ zv).length) false) (fτZ zv))
        (phi (fxZ zv) (fuZ zv) (fvZ zv))
    have hargEasy : PolyFn argEasy :=
      polyFn_pair (polyFn_pair (polyFn_comp (polyFn_polyUnary pm) hfx) hfτ) hphiZ
    have hnotEasyBody : InCoNP (fun zv => complLang (easyLang h k j hjk) (argEasy zv)) :=
      (closedBoolClass_inPiP 1).pullback ⟨argEasy, hargEasy, fun _ => rfl⟩
        (complLang_inCoNP (easyLang_inNP hh k j hjk))
    have hnotLeV : InP (fun zv =>
        !decide ((fvZ zv).length ≤ q₂.eval (pairWord (fxZ zv) (fuZ zv)).length)) :=
      inP_compl ((polyFn_lenLe hfv (polyFn_comp (polyFn_polyUnary q₂) hfxu)).congr
        (fun zv => by simp))
    let VBody : Lang := unionLang
      (fun zv => !decide ((fvZ zv).length ≤ q₂.eval (pairWord (fxZ zv) (fuZ zv)).length))
      (fun zv => complLang (easyLang h k j hjk) (argEasy zv))
    have hVBody : InCoNP VBody :=
      (closedBoolClass_inPiP 1).union ((closedBoolClass_inPiP 1).inPSubset hnotLeV) hnotEasyBody
    apply forallOp_inCoNP
    refine ⟨qV, VBody, hVBody, fun z => ?_⟩
    have hxuLe : (pairWord (fstWord (fstWord z)) (sndWord z)).length ≤ qXUOfZ.eval z.length := by
      have h1 := le_trans (fstWord_length_le _) (fstWord_length_le z)
      have h2 := sndWord_length_le z
      simp only [pairWord_length, qXUOfZ, PolyBound.eval, pow_one]; omega
    have hq2Le : q₂.eval (pairWord (fstWord (fstWord z)) (sndWord z)).length ≤ qV.eval z.length :=
      le_trans (q₂.eval_mono hxuLe) (q₂.eval_comp_le qXUOfZ z.length)
    rw [hInner_iff]
    simp only [VBody, unionLang, complLang, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, argEasy, fxZ, fτZ, fuZ, fvZ, fstWord_pairWord, sndWord_pairWord]
    constructor
    · intro hall v _
      by_cases hv : v.length ≤ q₂.eval (pairWord (fstWord (fstWord z)) (sndWord z)).length
      · exact Or.inr (hall v hv)
      · exact Or.inl hv
    · intro hall v hv
      rcases hall v (le_trans hv hq2Le) with hnot | hfalse
      · exact False.elim (hnot hv)
      · exact hfalse
  let qτEnc : PolyBound := (pm.scale (2 * j)).add (PolyBound.const j)
  let qWit : PolyBound := (qτEnc.scale 2).add (q₁.add (PolyBound.const 1))
  let fHardArg : Word → Word := fun xw =>
    pairWord (List.replicate (pm.eval (fstWord xw).length) false) (fstWord (sndWord xw))
  have hfHardArg : PolyFn fHardArg :=
    polyFn_pair (polyFn_comp (polyFn_polyUnary pm) (polyFn_fst polyFn_id))
      (polyFn_fst (polyFn_snd polyFn_id))
  let fInnerArg : Word → Word := fun xw =>
    pairWord (pairWord (fstWord xw) (fstWord (sndWord xw))) (sndWord (sndWord xw))
  have hfInnerArg : PolyFn fInnerArg :=
    polyFn_pair (polyFn_pair (polyFn_fst polyFn_id) (polyFn_fst (polyFn_snd polyFn_id)))
      (polyFn_snd (polyFn_snd polyFn_id))
  have hHardPart : InCoNP (fun xw => hardTupleLang h k j (fHardArg xw)) :=
    (closedBoolClass_inPiP 1).pullback ⟨fHardArg, hfHardArg, fun _ => rfl⟩
      (hardTupleLang_inCoNP hh k j hjk)
  have hLenU : InP (fun xw => decide ((sndWord (sndWord xw)).length ≤ q₁.eval (fstWord xw).length)) :=
    (polyFn_lenLe (polyFn_snd (polyFn_snd polyFn_id))
      (polyFn_comp (polyFn_polyUnary q₁) (polyFn_fst polyFn_id))).congr (fun xw => by simp)
  have hInnerPart : InCoNP (fun xw => Inner (fInnerArg xw)) :=
    (closedBoolClass_inPiP 1).pullback ⟨fInnerArg, hfInnerArg, fun _ => rfl⟩ hInner_inCoNP
  let Combined : Lang := interLang
    (interLang (fun xw => hardTupleLang h k j (fHardArg xw))
      (fun xw => decide ((sndWord (sndWord xw)).length ≤ q₁.eval (fstWord xw).length)))
    (fun xw => Inner (fInnerArg xw))
  have hCombined : InCoNP Combined :=
    (closedBoolClass_inPiP 1).inter
      ((closedBoolClass_inPiP 1).inter hHardPart ((closedBoolClass_inPiP 1).inPSubset hLenU))
      hInnerPart
  refine ⟨qWit, Combined, hCombined, fun x => ?_⟩
  simp only [decide_eq_true_eq, Combined, interLang, Bool.and_eq_true, fHardArg, fInnerArg,
    hardTupleLang_eq_true_iff, hInner_iff, fstWord_pairWord, sndWord_pairWord,
    List.length_replicate]
  constructor
  · rintro ⟨τ, hlen, hH, u, hu, hall⟩
    let t : Fin j → Word := fun i => τ[i.1]'(by omega)
    have hOfFn : List.ofFn t = τ := by
      apply List.ext_getElem (by simp [hlen])
      intro i hi _; simp [t]
    refine ⟨pairWord (encodeTuple t) u, ?_, ⟨?_, by simpa using hu⟩, ?_⟩
    · have htLen := encodeTuple_length_le t (pm.eval x.length) (fun i =>
        le_of_eq (hH.mem_length _ (List.getElem_mem (by omega))))
      have hqτ : (encodeTuple t).length ≤ qτEnc.eval x.length := by
        have hA := (pm.scale (2 * j)).eval_add_le (PolyBound.const j) x.length
        simp only [PolyBound.eval_scale, PolyBound.eval_const] at hA
        simp only [qτEnc]; nlinarith
      have hA := (qτEnc.scale 2).eval_add_le (q₁.add (PolyBound.const 1)) x.length
      have hB := q₁.eval_add_le (PolyBound.const 1) x.length
      simp only [PolyBound.eval_scale, PolyBound.eval_const] at hA hB
      simp only [pairWord_length, qWit]; omega
    · simp only [fstWord_pairWord, decodeTuple_encodeTuple, hOfFn]; exact hH
    · intro v hv
      simp only [fstWord_pairWord, sndWord_pairWord] at hv ⊢
      rw [Bool.eq_false_iff, ne_eq, easyLang_eq_true_iff]
      simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate, decodeTuple_encodeTuple]
      intro he
      exact hall v hv (by simpa [hOfFn, phi] using he)
  · rintro ⟨w, _, ⟨hH, hu⟩, hall⟩
    refine ⟨List.ofFn (decodeTuple j (fstWord w)), by simp, hH, sndWord w, hu, fun v hv he => ?_⟩
    have hf := hall v hv
    rw [Bool.eq_false_iff, ne_eq, easyLang_eq_true_iff] at hf
    simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate] at hf
    exact hf (by simpa [phi] using he)

/-- **Chang–Kadin `Σ_3^P` Collapse into `BH_{2k-1}(Σ_2^P)` (`ck96_bh_collapse_sigma3_in_bh_sigma2`):**
If `co-BH_k(NP) ⊆ BH_k(NP)` for any `k ≥ 1`, then every language in `Σ_3^P` belongs to
`InBH (InSigmaP 2) (2 * k - 1)`. -/
theorem ck96_bh_collapse_sigma3_in_bh_sigma2 {k : Nat} (hk : 1 ≤ k)
    (hCol : ∀ L : Lang, InCoBH InNP k L → InBH InNP k L) :
    ∀ L : Lang, InSigmaP 3 L → InBH (InSigmaP 2) (2 * k - 1) L := by
  obtain ⟨h, hh, hRed⟩ := extractLevelKReduction hk hCol
  intro L hL
  rcases hL with ⟨q₁, V₁, hV₁Pi2, hspecL⟩
  obtain ⟨q₂, V₂, hV₂NP, hspecV₁⟩ := (inPiP_succ_iff_forall 1 V₁).mp hV₁Pi2
  obtain ⟨f, hf, hredV₂⟩ := canonSAT_hard_for_inNP hV₂NP
  obtain ⟨qf, hqf⟩ := hf.length_bound
  let pXU : PolyBound := (PolyBound.linear.scale 2).add (q₁.add (PolyBound.const 1))
  let q₂' : PolyBound := q₂.comp pXU
  let pXUV : PolyBound := (pXU.scale 2).add (q₂'.add (PolyBound.const 1))
  let pm : PolyBound := ((qf.comp pXUV).scale 2).add (PolyBound.const 1)
  have hfit : ∀ (x u v : Word),
      u.length ≤ q₁.eval x.length →
      v.length ≤ q₂.eval (pairWord x u).length →
      2 * (fstWord (f (pairWord (pairWord x u) v))).length + 1 ≤ pm.eval x.length := by
    intro x u v hu hv
    have hxu : (pairWord x u).length ≤ pXU.eval x.length := by
      have hA := (PolyBound.linear.scale 2).eval_add_le (q₁.add (PolyBound.const 1)) x.length
      have hB := q₁.eval_add_le (PolyBound.const 1) x.length
      simp only [PolyBound.eval_scale, PolyBound.eval_linear, PolyBound.eval_const] at hA hB
      rw [pairWord_length]; simp only [pXU]; omega
    have hv' : v.length ≤ q₂'.eval x.length :=
      le_trans hv (le_trans (q₂.eval_mono hxu) (q₂.eval_comp_le pXU x.length))
    have hxuv : (pairWord (pairWord x u) v).length ≤ pXUV.eval x.length := by
      have hA := (pXU.scale 2).eval_add_le (q₂'.add (PolyBound.const 1)) x.length
      have hB := q₂'.eval_add_le (PolyBound.const 1) x.length
      simp only [PolyBound.eval_scale, PolyBound.eval_const] at hA hB
      rw [pairWord_length]; simp only [pXUV]; omega
    have hfLen : (f (pairWord (pairWord x u) v)).length ≤ (qf.comp pXUV).eval x.length :=
      le_trans (hqf _) (le_trans (qf.eval_mono hxuv) (qf.eval_comp_le pXUV x.length))
    have hfst := fstWord_length_le (f (pairWord (pairWord x u) v))
    have hA := ((qf.comp pXUV).scale 2).eval_add_le (PolyBound.const 1) x.length
    simp only [PolyBound.eval_scale, PolyBound.eval_const] at hA
    simp only [pm]; omega
  let phi : Word → Word → Word → Word := fun x u v =>
    padCanonSAT (f (pairWord (pairWord x u) v)) (pm.eval x.length)
  have hphiLen : ∀ (x u v : Word),
      u.length ≤ q₁.eval x.length →
      v.length ≤ q₂.eval (pairWord x u).length →
      (phi x u v).length = pm.eval x.length :=
    fun x u v hu hv => padCanonSAT_length (hfit x u v hu hv)
  have hphiSat : ∀ (x u v : Word),
      u.length ≤ q₁.eval x.length →
      v.length ≤ q₂.eval (pairWord x u).length →
      canonSAT (phi x u v) = V₂ (pairWord (pairWord x u) v) := by
    intro x u v hu hv; simp only [phi]; rw [canonSAT_padCanonSAT (hfit x u v hu hv), hredV₂]
  let HardOf : Nat → Lang := fun r x =>
    if r < k then hasHardTupleLang h k r (List.replicate (pm.eval x.length) false) else false
  have hHardOf_inSigma2 : ∀ r : Nat, InSigmaP 2 (HardOf r) := by
    intro r
    by_cases hr : r < k
    · have hEq : HardOf r = fun x =>
          hasHardTupleLang h k r (List.replicate (pm.eval x.length) false) := by
        funext x; simp [HardOf, hr]
      rw [hEq]
      exact closedBoolClass_inSigma2.pullback
        ⟨fun x => List.replicate (pm.eval x.length) false, polyFn_polyUnary pm, fun _ => rfl⟩
        (hasHardTupleLang_inSigma2 hh k r hr)
    · have hEq : HardOf r = constFalseLang := by funext x; simp [HardOf, hr, constFalseLang]
      rw [hEq]; exact closedBoolClass_inSigma2.constFalse
  have hHardOf_iff : ∀ (r : Nat) (x : Word),
      HardOf r x = true ↔
        r < k ∧ ∃ τ : List Word, τ.length = r ∧ IsHardTuple h k (pm.eval x.length) τ := by
    intro r x
    by_cases hr : r < k
    · simp only [HardOf, hr, ↓reduceIte, hasHardTupleLang, decide_eq_true_eq, List.length_replicate,
        true_and]
    · simp [HardOf, hr]
  let AcceptLang (j : Nat) (hjk : j < k) : Lang := fun x =>
    open Classical in
    decide (∃ τ : List Word, ∃ hlen : τ.length = j, IsHardTuple h k (pm.eval x.length) τ ∧
      ∃ u : Word, u.length ≤ q₁.eval x.length ∧
        ∀ v : Word, v.length ≤ q₂.eval (pairWord x u).length →
          ¬ IsEasyGiven h k (pm.eval x.length) τ (by omega) (phi x u v))
  have hAccept_inSigma2 : ∀ (j : Nat) (hjk : j < k), InSigmaP 2 (AcceptLang j hjk) :=
    fun j hjk => acceptLang_inSigma2 hh hf q₁ q₂ pm k j hjk
  let Cs : Fin (2 * k - 1) → Lang := fun i =>
    if h0 : i.1 % 2 = 0 then
      unionLang (AcceptLang (i.1 / 2) (by omega)) (HardOf (i.1 / 2 + 1))
    else
      HardOf (i.1 / 2 + 1)
  have hCs_inSigma2 : ∀ i : Fin (2 * k - 1), InSigmaP 2 (Cs i) := by
    intro i; dsimp only [Cs]; split_ifs
    · exact closedBoolClass_inSigma2.union (hAccept_inSigma2 (i.1 / 2) (by omega)) (hHardOf_inSigma2 _)
    · exact hHardOf_inSigma2 _
  have hAccept_imp_Hard : ∀ (j : Nat) (hjk : j < k) (x : Word),
      AcceptLang j hjk x = true → HardOf j x = true := by
    intro j hjk x hAcc
    simp only [AcceptLang, decide_eq_true_eq] at hAcc
    rcases hAcc with ⟨τ, hlen, hH, _⟩
    exact (hHardOf_iff j x).mpr ⟨hjk, τ, hlen, hH⟩
  have hHard_step : ∀ (j : Nat) (x : Word), HardOf (j + 1) x = true → HardOf j x = true := by
    intro j x hHj
    obtain ⟨hj1, hex⟩ := (hHardOf_iff (j + 1) x).mp hHj
    exact (hHardOf_iff j x).mpr ⟨by omega, exists_hardTuple_of_le (Nat.le_succ j) hex⟩
  have hStep : ∀ (i : Nat) (hi : i + 1 < 2 * k - 1) (x : Word),
      Cs ⟨i + 1, hi⟩ x = true → Cs ⟨i, by omega⟩ x = true := by
    intro i hi x h
    dsimp only [Cs] at h ⊢
    by_cases hev : i % 2 = 0
    · have hodd : (i + 1) % 2 ≠ 0 := by omega
      simp only [hodd, ↓reduceDIte] at h
      simp only [hev, ↓reduceDIte, unionLang, Bool.or_eq_true]
      have hdiv : (i + 1) / 2 = i / 2 := by omega
      rw [hdiv] at h
      exact Or.inr h
    · have hev' : (i + 1) % 2 = 0 := by omega
      simp only [hev', ↓reduceDIte, unionLang, Bool.or_eq_true] at h
      simp only [hev, ↓reduceDIte]
      have hdiv : (i + 1) / 2 = i / 2 + 1 := by omega
      rcases h with hAcc | hHnext
      · have := hAccept_imp_Hard ((i + 1) / 2) (by omega) x hAcc
        rwa [hdiv] at this
      · rw [hdiv] at hHnext
        exact hHard_step (i / 2 + 1) x hHnext
  have hCsMono : ∀ i j : Fin (2 * k - 1), i ≤ j → ∀ x, Cs j x = true → Cs i x = true := by
    intro i j hij x
    have haux : ∀ d (a : Nat) (ha : a + d < 2 * k - 1),
        Cs ⟨a + d, ha⟩ x = true → Cs ⟨a, by omega⟩ x = true := by
      intro d
      induction d with
      | zero => intro a _ h; simpa using h
      | succ d ihd =>
          intro a ha h
          exact ihd a (by omega)
            (hStep (a + d) (by omega) x (by simpa [Nat.add_assoc] using h))
    have h := haux (j.1 - i.1) i.1 (by have := j.2; omega)
    have hEq : (⟨i.1 + (j.1 - i.1), by have := j.2; omega⟩ : Fin (2 * k - 1)) = j := by
      apply Fin.ext; simp; omega
    rw [hEq] at h; exact h
  have hSpec : ∀ x : Word, L x = decide (chainCount Cs x % 2 = 1) := by
    intro x
    obtain ⟨jStar, hjlt, ⟨τStar, hτLen, hτHard⟩, hnoNext, hτExact⟩ :=
      exists_maximal_hardTuple hk hRed (pm.eval x.length)
    have hAccEq : AcceptLang jStar hjlt x = L x := by
      apply Bool.eq_iff_iff.mpr
      rw [hspecL x]
      simp only [AcceptLang, decide_eq_true_eq]
      constructor
      · rintro ⟨τ, hlen, hH, u, hu, hall⟩
        refine ⟨u, hu, (hspecV₁ (pairWord x u)).mpr fun v hv => ?_⟩
        rw [← hphiSat x u v hu hv]
        have hNotE := hall v hv
        have hEx := hτExact τ hH hlen (phi x u v) (hphiLen x u v hu hv)
        cases hc : canonSAT (phi x u v) with
        | true => rfl
        | false => exact False.elim (hNotE (hEx.mp hc))
      · rintro ⟨u, hu, hV1⟩
        have hallV2 := (hspecV₁ (pairWord x u)).mp hV1
        refine ⟨τStar, hτLen, hτHard, u, hu, fun v hv hEasy => ?_⟩
        have hSat := hallV2 v hv
        rw [← hphiSat x u v hu hv] at hSat
        have hUnsat := (hτExact τStar hτHard hτLen (phi x u v) (hphiLen x u v hu hv)).mpr hEasy
        rw [hSat] at hUnsat; cases hUnsat
    have hHardLe : ∀ r : Nat, r ≤ jStar → HardOf r x = true := fun r hr =>
      (hHardOf_iff r x).mpr ⟨by omega, exists_hardTuple_of_le hr ⟨τStar, hτLen, hτHard⟩⟩
    have hHardGt : ∀ r : Nat, jStar < r → HardOf r x = false := by
      intro r hr
      cases hval : HardOf r x with
      | false => rfl
      | true =>
          exfalso
          obtain ⟨_, hex⟩ := (hHardOf_iff r x).mp hval
          exact hnoNext (exists_hardTuple_of_le (by omega : jStar + 1 ≤ r) hex)
    have hFilt : (Finset.univ.filter fun i : Fin (2 * k - 1) => Cs i x = true) =
        Finset.univ.filter fun i : Fin (2 * k - 1) =>
          i.1 < 2 * jStar + (if L x = true then 1 else 0) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hlt : i.1 < 2 * jStar
      · have h1 : i.1 < 2 * jStar + (if L x = true then 1 else 0) := by omega
        simp only [h1, iff_true, Cs]
        have hH : HardOf (i.1 / 2 + 1) x = true := hHardLe (i.1 / 2 + 1) (by omega)
        split_ifs
        · simp [unionLang, hH]
        · exact hH
      · by_cases heq : i.1 = 2 * jStar
        · have hev : i.1 % 2 = 0 := by omega
          have hdiv : i.1 / 2 = jStar := by omega
          have hHnext : HardOf (i.1 / 2 + 1) x = false := hHardGt (i.1 / 2 + 1) (by omega)
          have hAcc : AcceptLang (i.1 / 2) (by omega) x = L x := by
            have hcongr : ∀ (a b : Nat) (ha : a < k) (hb : b < k), a = b →
                AcceptLang a ha x = AcceptLang b hb x := by
              rintro a _ ha hb rfl; rfl
            rw [hcongr (i.1 / 2) jStar (by omega) hjlt hdiv, hAccEq]
          simp only [Cs, hev, ↓reduceDIte, unionLang, hHnext, Bool.or_false, hAcc]
          cases hLx : L x <;> simp [heq]
        · have hgt : 2 * jStar < i.1 := by omega
          have hnot : ¬ (i.1 < 2 * jStar + (if L x = true then 1 else 0)) := by
            split_ifs <;> omega
          simp only [hnot, iff_false, Cs]
          have hHnext : HardOf (i.1 / 2 + 1) x = false := hHardGt (i.1 / 2 + 1) (by omega)
          split_ifs with hev
          · have hHj : HardOf (i.1 / 2) x = false := hHardGt (i.1 / 2) (by omega)
            have hAccF : AcceptLang (i.1 / 2) (by omega) x = false := by
              cases ha : AcceptLang (i.1 / 2) (by omega) x with
              | false => rfl
              | true =>
                  have := hAccept_imp_Hard (i.1 / 2) (by omega) x ha
                  rw [hHj] at this; cases this
            simp [unionLang, hAccF, hHnext]
          · simp [hHnext]
    have hCountEq : chainCount Cs x = 2 * jStar + (if L x = true then 1 else 0) := by
      unfold chainCount
      rw [hFilt]
      let target := 2 * jStar + (if L x = true then 1 else 0)
      have htle : target ≤ 2 * k - 1 := by simp only [target]; split_ifs <;> omega
      have hcard : (Finset.univ.filter fun i : Fin (2 * k - 1) => i.1 < target).card =
          (Finset.range target).card := by
        refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr hi
        · intro a _ b _ hab; exact Fin.ext hab
        · intro b hb; rw [Finset.mem_range] at hb
          exact ⟨⟨b, lt_of_lt_of_le hb htle⟩,
            by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hb, rfl⟩
      simpa [target] using hcard
    rw [hCountEq]
    cases L x <;> simp
  exact inBHNested_imp_inBH (by omega) ⟨Cs, hCs_inSigma2, hCsMono, hSpec⟩

end PNP.CK96
