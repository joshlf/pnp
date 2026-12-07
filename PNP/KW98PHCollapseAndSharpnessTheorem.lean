/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.KW98CertifiedCircuitLearnerCore

/-!
# The `ZPP^{NP}` Circuit Learner, `PH = ZPP^{NP}` Collapse, and Sharpness Witnesses

This module completes the formalization of the `PH = ZPP^{NP}` collapse theorem of Johannes Köbler
and Osamu Watanabe (1998), *"New Collapse Consequences of `NP` Having Small Circuits"*, *SIAM
Journal on Computing* **27**(3):632–646 (`doi:10.1137/s0097539795296206`; preliminary version *22nd
ICALP '95*, LNCS 944, pp. 196–207, `doi:10.1007/3-540-60084-1_74`).

## Contents

1. **Majority-Ensemble Evaluator and Pure-`ℕ` Rejection-Sampling Uniformity:**
   A polynomial-time majority-ensemble evaluator `evalMajCircuitsProg`, exact pure-`ℕ`
   rejection-sampling uniformity over isolated `GF(2)` hashes (`firstHit_card_eq`,
   `firstHit_tuple_bad_bound`), generalized majority halving, and adaptive-round union bounds.
2. **The `ZPP^{NP}` Exact Certified Circuit Learner (`kw98_zppnp_finds_certified_circuit`):**
   Combined `NP` oracle `kw98Oracle`, explicit `OracleProg` learner `kw98LearnerProg`,
   unconditional zero-error certification, and `≥ 1/2` success probability whenever small
   circuits exist.
3. **Flagship Collapse Theorems:**
   - `kw98_sat_in_ppoly_implies_sigma2_in_zppnp` and `kw98_np_in_ppoly_implies_ph_eq_zppnp`:
     `SAT ∈ P/poly` (equivalently `NP ⊆ P/poly`) collapses `PH` to `ZPP^{NP}`.
   - `polyTuringRed_sparse_implies_inPPoly` and `kw98_sparse_turing_implies_ph_eq_zppnp`:
     `SAT ≤_T^p S` for any sparse set `S` implies `SAT ∈ P/poly` and hence `PH = ZPP^{NP}`.
4. **Sharpness Witnesses and Master Theorem:**
   Three kernel-checked sharpness witnesses (factor-of-2 `GF(2)` isolation uniformity,
   self-reducibility certification necessity, and 3-sample majority vs. single sample) plus the
   consolidated master theorem `kw98_ph_collapse_and_sharpness_master`.
-/

namespace PNP.KW98

/-! ## Section 1: Majority-Ensemble Evaluator and Pure-`ℕ` Rejection-Sampling Uniformity -/

/-- `List.getD` helper when index is strictly in bounds. -/
private theorem kw98p_getD_lt {α : Type} (l : List α) (d : α) {i : Nat} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- `List.getD` helper when index is out of bounds. -/
private theorem kw98p_getD_ge {α : Type} (l : List α) (d : α) {i : Nat} (hi : l.length ≤ i) :
    l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

/-- `PolyProg` evaluating the `(2 * m + 1)`-sample majority of encoded circuits `zs ++ x`, where
`zs` is the concatenation of `2 * m + 1` circuit codes of length `circuitCodeLen NE SE` each and
`x` has length `NE`. -/
def evalMajCircuitsProg (NE SE mE : PolyExpr) : PolyProg :=
  let tE := PolyExpr.add (.mul (.const 2) mE) (.const 1)
  let cLen := circuitCodeLenExpr NE SE
  let zsLen := PolyExpr.mul tE cLen
  let dpLen := PolyExpr.add mE (.const 2)
  let initP : PolyProg :=
    .concat (.comp (.constBits [true]) (.slice (.const 0) dpLen))
      (.slice (.const 0) zsLen)
  let offX := zsLen
  let offDp := PolyExpr.add zsLen NE
  let offRem := PolyExpr.add offDp dpLen
  let xE := PolyProg.slice offX NE
  let dpE := PolyProg.slice offDp dpLen
  let remE := PolyProg.slice offRem zsLen
  let curZ := PolyProg.slice offRem cLen
  let curB := PolyProg.comp (.concat curZ xE) (evalCircuitProg NE SE)
  let dpShift := PolyProg.comp (.concat (.constBits [true]) dpE) (.slice (.const 0) dpLen)
  let nextDp := PolyProg.mux curB dpShift dpE
  let nextRem := PolyProg.comp remE (.slice cLen zsLen)
  let stepP : PolyProg := .concat nextDp nextRem
  .comp (.forRange tE (.const 0) initP stepP) (.slice (.add mE (.const 1)) (.const 1))

/-- Unpacks `t` fixed-width circuit codes of length `circuitCodeLen N S` from a bitstring `zs`. -/
def unpackCircuitTuple (N S t : Nat) (zs : Word) : Fin t → BinVec (circuitCodeLen N S) :=
  fun i => wordToBinVec (circuitCodeLen N S) (slicePad zs (i.1 * circuitCodeLen N S) (circuitCodeLen N S))

/-- Majority Boolean function denoted by a packed bitstring `zs` of `2 * m + 1` circuits. -/
def decodeMajEval (N S m : Nat) (zs : Word) (x : BinVec N) : Bool :=
  majBool (fun i : Fin (2 * m + 1) => decodeCircuitEval N S (unpackCircuitTuple N S (2 * m + 1) zs i) x)

/-- Helper: slicing the `idx`-th block of width `W` from `xs.flatMap f` recovers `f xs[idx]`. -/
private theorem kw98p_slicePad_flatMap_fixed {α : Type} (W : Nat) (f : α → Word)
    (hf : ∀ a, (f a).length = W) :
    ∀ (xs : List α) (idx : Nat) (hidx : idx < xs.length),
      slicePad (xs.flatMap f) (idx * W) W = f (xs[idx]'hidx)
  | [], _, h => by simp at h
  | x :: xs, 0, _ => by
    simp only [Nat.zero_mul, List.flatMap_cons, List.getElem_cons_zero]
    have h := slicePad_append_left (f x) (xs.flatMap f)
    rwa [hf x] at h
  | x :: xs, idx + 1, hidx => by
    have hlt : idx < xs.length := Nat.lt_of_succ_lt_succ hidx
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    have hEq : slicePad (f x ++ xs.flatMap f) ((idx + 1) * W) W =
        slicePad (xs.flatMap f) (idx * W) W := by
      apply List.ext_getElem; · simp
      intro i hi _; have hi' : i < W := by simpa using hi
      simp only [slicePad, List.getElem_map, List.getElem_range]
      have hge : (f x).length ≤ (idx + 1) * W + i := by rw [hf x]; rw [Nat.succ_mul]; omega
      by_cases hIn : (idx + 1) * W + i < (f x ++ xs.flatMap f).length
      · rw [kw98p_getD_lt _ _ hIn, List.getElem_append_right hge]
        have hsub : (idx + 1) * W + i - (f x).length = idx * W + i := by
          rw [hf x, Nat.succ_mul]; omega
        have hIn2 : idx * W + i < (xs.flatMap f).length := by
          simp only [List.length_append, hf x] at hIn; rw [Nat.succ_mul] at hIn; omega
        rw [kw98p_getD_lt _ _ hIn2]; simp [hsub]
      · rw [kw98p_getD_ge _ _ (by omega), kw98p_getD_ge _ _ (by
          simp only [List.length_append, hf x] at hIn; rw [Nat.succ_mul] at hIn; omega)]
    rw [hEq, kw98p_slicePad_flatMap_fixed W f hf xs idx hlt]

/-- Packing `cs : Fin t → BinVec cLen` and unpacking recovers `cs`. -/
theorem unpackCircuitTuple_flatMap (N S t : Nat)
    (cs : Fin t → BinVec (circuitCodeLen N S)) :
    unpackCircuitTuple N S t ((List.finRange t).flatMap fun i => List.ofFn (cs i)) = cs := by
  funext i
  have hFlat := kw98p_slicePad_flatMap_fixed (circuitCodeLen N S)
    (fun j : Fin t => List.ofFn (cs j)) (fun j => List.length_ofFn) (List.finRange t) i.1
    (by simp [i.2])
  simp only [List.getElem_finRange] at hFlat
  funext j
  simp only [unpackCircuitTuple, wordToBinVec, hFlat]
  rw [kw98p_getD_lt _ _ (by simp [j.2]), List.getElem_ofFn]
  rfl

/-- Exact evaluation of `evalMajCircuitsProg NE SE mE` on any packed `zs` of length `(2 * m + 1) * cLen`
concatenated with `x` of length `N`: returns `[decodeMajEval N S m zs (wordToBinVec N x)]`. -/
theorem evalMajCircuitsProg_eval_word (NE SE mE : PolyExpr) (n : Nat) (zs x : Word)
    (hzs : zs.length = (2 * mE.eval n + 1) * circuitCodeLen (NE.eval n) (SE.eval n))
    (hx : x.length = NE.eval n) :
    (evalMajCircuitsProg NE SE mE).eval n (zs ++ x) =
      [decodeMajEval (NE.eval n) (SE.eval n) (mE.eval n) zs (wordToBinVec (NE.eval n) x)] := by
  set N := NE.eval n
  set S := SE.eval n
  set m := mE.eval n
  set t := 2 * m + 1
  set cLen := circuitCodeLen N S
  set zsLen := t * cLen
  set dpLen := m + 2
  let cs := unpackCircuitTuple N S t zs
  let xVec := wordToBinVec N x
  have hxEq : List.ofFn xVec = x := list_ofFn_wordToBinVec_eq hx
  let cntAt (r : Nat) : Nat :=
    (Finset.univ.filter fun i : Fin t => i.1 < r ∧ decodeCircuitEval N S (cs i) xVec = true).card
  let dpAt (r : Nat) : Word := (List.range dpLen).map fun j => decide (j ≤ cntAt r)
  let stAt (r : Nat) : Word := dpAt r ++ slicePad zs (r * cLen) zsLen
  have hDpLen : ∀ r, (dpAt r).length = dpLen := fun _ => by simp [dpAt]
  have hStLen : ∀ r, (stAt r).length = dpLen + zsLen := fun _ => by simp [stAt, hDpLen]
  let tE := PolyExpr.add (.mul (.const 2) mE) (.const 1)
  let cLenE := circuitCodeLenExpr NE SE
  let zsLenE := PolyExpr.mul tE cLenE
  let dpLenE := PolyExpr.add mE (.const 2)
  let offDp := PolyExpr.add zsLenE NE
  let offRem := PolyExpr.add offDp dpLenE
  let stepP : PolyProg :=
    .concat (.mux (.comp (.concat (.slice offRem cLenE) (.slice zsLenE NE)) (evalCircuitProg NE SE))
        (.comp (.concat (.constBits [true]) (.slice offDp dpLenE)) (.slice (.const 0) dpLenE))
        (.slice offDp dpLenE))
      (.comp (.slice offRem zsLenE) (.slice cLenE zsLenE))
  have hStep : ∀ r < t, slicePad (stepP.eval n ((zs ++ x) ++ stAt r)) 0 (dpLen + zsLen) =
      stAt (r + 1) := by
    intro r hr
    set buf := (zs ++ x) ++ stAt r
    have hSx : slicePad buf zsLen N = x := by
      apply List.ext_getElem; · simp [hx]
      intro i hi _; have hi' : i < N := by simpa using hi
      simp only [slicePad, List.getElem_map, List.getElem_range, buf]
      rw [kw98p_getD_lt _ _ (by simp [hzs, hx]; omega),
        List.getElem_append_left (by simp [hzs, hx]; omega),
        List.getElem_append_right (by omega)]
      simp [hzs]
    have hSdp : slicePad buf (zsLen + N) dpLen = dpAt r := by
      apply List.ext_getElem; · simp [hDpLen]
      intro i hi _; have hi' : i < dpLen := by simpa using hi
      simp only [slicePad, List.getElem_map, List.getElem_range, buf]
      rw [kw98p_getD_lt _ _ (by simp [hzs, hx, hStLen]; omega),
        List.getElem_append_right (by simp [hzs, hx])]
      have hsub : zsLen + N + i - (zs ++ x).length = i := by simp [hzs, hx]
      simp only [hsub, stAt]; rw [List.getElem_append_left (by simp [hDpLen, hi'])]
    have hSrem : slicePad buf (zsLen + N + dpLen) zsLen = slicePad zs (r * cLen) zsLen := by
      apply List.ext_getElem; · simp
      intro i hi _; have hi' : i < zsLen := by simpa using hi
      simp only [slicePad, List.getElem_map, List.getElem_range, buf]
      rw [kw98p_getD_lt _ _ (by simp [hzs, hx, hStLen]; omega),
        List.getElem_append_right (by simp [hzs, hx]; omega)]
      have hsub : zsLen + N + dpLen + i - (zs ++ x).length = dpLen + i := by
        simp [hzs, hx]; omega
      simp only [hsub, stAt]; rw [List.getElem_append_right (by simp [hDpLen])]
      simp [hDpLen, slicePad]
    have hCurZ : slicePad buf (zsLen + N + dpLen) cLen = List.ofFn (cs ⟨r, hr⟩) := by
      have hcLe : cLen ≤ zsLen := by
        calc cLen = 1 * cLen := (Nat.one_mul _).symm
          _ ≤ t * cLen := Nat.mul_le_mul_right _ (by omega)
      have hCsEq : List.ofFn (cs ⟨r, hr⟩) = slicePad zs (r * cLen) cLen :=
        list_ofFn_wordToBinVec_eq (slicePad_length ..)
      rw [hCsEq]
      apply List.ext_getElem; · simp
      intro i hi _; have hi' : i < cLen := by simpa using hi
      have hAt := congrArg (fun l => l.getD i false) hSrem
      rw [kw98p_getD_lt _ _ (by simp; omega), kw98p_getD_lt _ _ (by simp; omega)] at hAt
      simp only [slicePad, List.getElem_map, List.getElem_range] at hAt ⊢
      exact hAt
    have hCntStep : cntAt (r + 1) =
        cntAt r + if decodeCircuitEval N S (cs ⟨r, hr⟩) xVec = true then 1 else 0 := by
      have hPart : (Finset.univ.filter fun i : Fin t => i.1 < r + 1 ∧ decodeCircuitEval N S (cs i) xVec = true) =
          (Finset.univ.filter fun i : Fin t => i.1 < r ∧ decodeCircuitEval N S (cs i) xVec = true) ∪
          (if decodeCircuitEval N S (cs ⟨r, hr⟩) xVec = true then {⟨r, hr⟩} else ∅) := by
        ext i
        cases hb : decodeCircuitEval N S (cs ⟨r, hr⟩) xVec
        · simp only [Bool.false_eq_true, ↓reduceIte, Finset.union_empty, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hi⟩
            have hne : i.1 ≠ r := fun heq => by
              have : i = ⟨r, hr⟩ := Fin.ext heq; rw [this, hb] at hi; cases hi
            exact ⟨by omega, hi⟩
          · rintro ⟨hlt, hi⟩; exact ⟨by omega, hi⟩
        · simp only [↓reduceIte, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hlt, hi⟩
            by_cases heq : i.1 = r
            · right; exact Fin.ext heq
            · left; exact ⟨by omega, hi⟩
          · rintro (⟨hlt, hi⟩ | rfl)
            · exact ⟨by omega, hi⟩
            · exact ⟨Nat.lt_succ_self r, hb⟩
      dsimp only [cntAt]
      rw [hPart, Finset.card_union_of_disjoint]
      · cases h : decodeCircuitEval N S (cs ⟨r, hr⟩) xVec <;> simp
      · cases hb : decodeCircuitEval N S (cs ⟨r, hr⟩) xVec
        · simp [Finset.disjoint_left]
        · simp only [↓reduceIte, Finset.disjoint_singleton_right, Finset.mem_filter,
            Finset.mem_univ, true_and, not_and]
          intro hlt; exact absurd hlt (Nat.lt_irrefl r)
    have hNextDp : (if decodeCircuitEval N S (cs ⟨r, hr⟩) xVec then slicePad (true :: dpAt r) 0 dpLen
        else slicePad (dpAt r) 0 (slicePad (true :: dpAt r) 0 dpLen).length) = dpAt (r + 1) := by
      cases hb : decodeCircuitEval N S (cs ⟨r, hr⟩) xVec
      · simp only [Bool.false_eq_true, ↓reduceIte, slicePad_length]
        have hSelf := slicePad_self (dpAt r)
        rw [hDpLen] at hSelf
        rw [hSelf]
        simp [dpAt, hCntStep, hb]
      · simp only [↓reduceIte]
        apply List.ext_getElem; · simp [hDpLen]
        intro j hj _; have hj' : j < dpLen := by simpa using hj
        simp only [slicePad, dpAt, List.getElem_map, List.getElem_range, Nat.zero_add, hCntStep, hb,
          ↓reduceIte]
        cases j with
        | zero => simp
        | succ j =>
          rw [kw98p_getD_lt _ _ (by simp; omega)]
          simp
    have hNextRem : slicePad (slicePad zs (r * cLen) zsLen) cLen zsLen =
        slicePad zs ((r + 1) * cLen) zsLen := by
      apply List.ext_getElem; · simp
      intro i hi _; have hi' : i < zsLen := by simpa using hi
      simp only [slicePad, List.getElem_map, List.getElem_range]
      by_cases h1 : cLen + i < zsLen
      · rw [kw98p_getD_lt _ _ (by simp [h1])]
        simp only [List.getElem_map, List.getElem_range]
        congr 1; ring
      · rw [kw98p_getD_ge _ _ (by simp; omega), kw98p_getD_ge _ _ (by
          rw [hzs]
          have : cLen ≤ (r + 1) * cLen := Nat.le_mul_of_pos_left _ (Nat.succ_pos r)
          omega)]
    have hEval : stepP.eval n buf = stAt (r + 1) := by
      simp only [stepP, PolyProg.eval, PolyExpr.eval, tE, cLenE, zsLenE, dpLenE, offDp, offRem,
        circuitCodeLenExpr_eval]
      rw [show 2 * m + 1 = t from rfl, show t * cLen = zsLen from rfl, show m + 2 = dpLen from rfl,
        hCurZ, hSx, hSdp, hSrem, evalCircuitProg_eval NE SE n (List.ofFn (cs ⟨r, hr⟩)) x
          List.length_ofFn hx, ← hxEq]
      simp only [List.headD_cons, List.cons_append, List.nil_append]
      change (if decodeCircuitEval N S (cs ⟨r, hr⟩) xVec then slicePad (true :: dpAt r) 0 dpLen
        else slicePad (dpAt r) 0 (slicePad (true :: dpAt r) 0 dpLen).length) ++
        slicePad (slicePad zs (r * cLen) zsLen) cLen zsLen = stAt (r + 1)
      rw [hNextDp, hNextRem]
    have hSelfSt := slicePad_self (stAt (r + 1))
    rw [hStLen] at hSelfSt
    rw [hEval, hSelfSt]
  have hLoop : ∀ rem r, r + rem ≤ t →
      forRangeAux (stepP.eval n) (zs ++ x) 0 (dpLen + zsLen) rem r (stAt r) =
        stAt (r + rem) := by
    intro rem
    induction rem with
    | zero => intro r _; rfl
    | succ rem ih =>
      intro r hrt
      simp only [forRangeAux, natToBits, List.append_nil]
      rw [hStep r (by omega), ih (r + 1) (by omega)]
      congr 1; omega
  have hInit : slicePad [true] 0 dpLen ++ slicePad (zs ++ x) 0 zsLen = stAt 0 := by
    have h0 : slicePad [true] 0 dpLen = dpAt 0 := by
      apply List.ext_getElem; · simp [hDpLen]
      intro j hj _; have hj' : j < dpLen := by simpa using hj
      simp only [slicePad, dpAt, cntAt, List.getElem_map, List.getElem_range, Nat.zero_add]
      cases j <;> simp
    have h1 : slicePad (zs ++ x) 0 zsLen = slicePad zs 0 zsLen := by
      have hA := slicePad_append_left zs x
      have hS := slicePad_self zs
      rw [hzs] at hA hS
      rw [hA, hS]
    simp only [stAt, Nat.zero_mul, h0, h1]
  have hFinCnt : cntAt t =
      (Finset.univ.filter fun i : Fin t => decodeCircuitEval N S (cs i) xVec = true).card := by
    simp [cntAt, Fin.is_lt]
  have hMajBit : (dpAt t).getD (m + 1) false =
      majBool (fun i => decodeCircuitEval N S (cs i) xVec) := by
    rw [kw98p_getD_lt _ _ (by simp [hDpLen]; omega)]
    simp only [dpAt, List.getElem_map, List.getElem_range, hFinCnt]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, majBool_eq_iff (m := m)]
  simp only [evalMajCircuitsProg, decodeMajEval, PolyProg.eval, PolyExpr.eval, circuitCodeLenExpr_eval]
  change slicePad (forRangeAux (stepP.eval n) (zs ++ x) 0
      (slicePad [true] 0 dpLen ++ slicePad (zs ++ x) 0 zsLen).length t 0
      (slicePad [true] 0 dpLen ++ slicePad (zs ++ x) 0 zsLen)) (m + 1) 1 = _
  rw [hInit, hStLen 0, hLoop t 0 (by omega), Nat.zero_add]
  simp only [slicePad, List.range_one, List.map_cons, List.map_nil, Nat.add_zero, stAt,
    List.cons.injEq, and_true]
  rw [kw98p_getD_lt _ _ (by simp [hDpLen]; omega), List.getElem_append_left (by simp [hDpLen]; omega),
    ← kw98p_getD_lt (dpAt t) false (by simp [hDpLen]; omega), hMajBit]

/-- Returns the first element of `U` occurring in a sequence `f : Fin r → α`, or `none`. -/
def firstHit {α : Type} [DecidableEq α] (U : Finset α) : {r : Nat} → (Fin r → α) → Option α
  | 0, _ => none
  | _ + 1, f => if f 0 ∈ U then some (f 0) else firstHit U (fun i => f i.succ)

/-- Exact characterization of `firstHit U f = none`: no entry lands in `U`. -/
theorem firstHit_eq_none_iff {α : Type} [DecidableEq α] (U : Finset α) :
    ∀ {r : Nat} (f : Fin r → α), firstHit U f = none ↔ ∀ i : Fin r, f i ∉ U
  | 0, _ => by simp [firstHit]
  | _ + 1, f => by
    simp only [firstHit]
    by_cases h0 : f 0 ∈ U
    · simp only [h0, ↓reduceIte, reduceCtorEq, false_iff, not_forall, not_not]
      exact ⟨0, h0⟩
    · simp only [h0, ↓reduceIte, firstHit_eq_none_iff U]
      constructor
      · intro h i
        refine Fin.cases ?_ ?_ i
        · exact h0
        · intro j; exact h j
      · intro h j; exact h j.succ

/-- Exact characterization of `firstHit U f = some u`: `u ∈ U` and some first index hits `u`. -/
theorem firstHit_eq_some_mem {α : Type} [DecidableEq α] {U : Finset α} {r : Nat}
    {f : Fin r → α} {u : α} (h : firstHit U f = some u) : u ∈ U := by
  induction r with
  | zero => simp [firstHit] at h
  | succ r ih =>
    simp only [firstHit] at h
    by_cases h0 : f 0 ∈ U
    · simp only [h0, ↓reduceIte, Option.some.injEq] at h
      rwa [← h]
    · simp only [h0, ↓reduceIte] at h
      exact ih h

/-- **Exact Pure-`ℕ` Rejection-Sampling Uniformity (`firstHit_card_eq`):**
For any `u₁, u₂ ∈ U`, the number of `r`-trial sequences whose first hit in `U` is `u₁` equals the
number whose first hit is `u₂`. -/
theorem firstHit_card_eq {α : Type} [Fintype α] [DecidableEq α] (U : Finset α) (r : Nat)
    {u₁ u₂ : α} (h₁ : u₁ ∈ U) (h₂ : u₂ ∈ U) :
    (Finset.univ.filter fun f : Fin r → α => firstHit U f = some u₁).card =
      (Finset.univ.filter fun f : Fin r → α => firstHit U f = some u₂).card := by
  let swap : α → α := fun a => if a = u₁ then u₂ else if a = u₂ then u₁ else a
  have hSwapInv : ∀ a, swap (swap a) = a := by
    intro a; simp only [swap]
    by_cases ha1 : a = u₁
    · subst a; by_cases h12 : u₁ = u₂ <;> simp [h12]
    · by_cases ha2 : a = u₂
      · subst a; simp [ha1]
      · simp [ha1, ha2]
  have hSwapMem : ∀ a, swap a ∈ U ↔ a ∈ U := by
    intro a; simp only [swap]
    by_cases ha1 : a = u₁
    · subst a; simp [h₁, h₂]
    · by_cases ha2 : a = u₂
      · subst a; simp [h₁, h₂, ha1]
      · simp [ha1, ha2]
  have hFirstSwap : ∀ {k : Nat} (f : Fin k → α),
      firstHit U (fun i => swap (f i)) = (firstHit U f).map swap := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro f
      simp only [firstHit, hSwapMem]
      by_cases h0 : f 0 ∈ U
      · simp [h0]
      · simp only [h0, ↓reduceIte]; exact ih (fun i => f i.succ)
  refine Finset.card_bij (fun f _ => fun i => swap (f i)) ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    rw [hFirstSwap f, hf]; simp [swap]
  · intro f₁ _ f₂ _ heq
    funext i
    have hi := congrFun heq i
    have := congrArg swap hi
    rwa [hSwapInv, hSwapInv] at this
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    refine ⟨fun i => swap (g i), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hFirstSwap g, hg]
      simp only [Option.map_some, Option.some.injEq, swap]
      by_cases h12 : u₂ = u₁ <;> simp [h12]
    · funext i; exact hSwapInv (g i)

/-- Every `u ∈ U` has fiber size `≤ |α|^r / |U|` under `firstHit U` (pure-`ℕ` form). -/
theorem firstHit_point_card_le {α : Type} [Fintype α] [DecidableEq α] (U : Finset α) (r : Nat)
    {u : α} (hu : u ∈ U) :
    U.card * (Finset.univ.filter fun f : Fin r → α => firstHit U f = some u).card ≤
      (Fintype.card α) ^ r := by
  have hSum : ∑ v ∈ U, (Finset.univ.filter fun f : Fin r → α => firstHit U f = some v).card =
      U.card * (Finset.univ.filter fun f : Fin r → α => firstHit U f = some u).card := by
    calc ∑ v ∈ U, (Finset.univ.filter fun f : Fin r → α => firstHit U f = some v).card
        = ∑ _v ∈ U, (Finset.univ.filter fun f : Fin r → α => firstHit U f = some u).card :=
          Finset.sum_congr rfl fun v hv => firstHit_card_eq U r hv hu
      _ = U.card * (Finset.univ.filter fun f : Fin r → α => firstHit U f = some u).card := by
          simp [Finset.sum_const]
  rw [← hSum, ← Finset.card_biUnion]
  · calc (U.biUnion fun v => Finset.univ.filter fun f : Fin r → α => firstHit U f = some v).card
        ≤ (Finset.univ : Finset (Fin r → α)).card := Finset.card_le_univ _
      _ = (Fintype.card α) ^ r := by simp [Fintype.card_pi]
  · intro v₁ _ v₂ _ hne
    refine Finset.disjoint_filter.mpr fun f _ h1 h2 => hne ?_
    rw [h1] at h2; exact Option.some.inj h2

/-- **Exact Tuple Rejection-Sampling Bound (`firstHit_tuple_bad_bound`):**
For any bad set `Bad ⊆ (Fin t → U)` with `D * |Bad| ≤ |U|^t`, the fraction of `t`-tuples of
`r`-trial blocks `(F : Fin t → Fin r → α)` whose `firstHit` outputs all succeed and form a tuple
in `Bad` is at most `1 / D` (pure-`ℕ` cross-multiplied form). -/
theorem firstHit_tuple_bad_bound {α : Type} [Fintype α] [DecidableEq α] (U : Finset α)
    (hNe : U.Nonempty) (t r D : Nat) (Bad : Finset (Fin t → α))
    (hBadSub : ∀ us ∈ Bad, ∀ i : Fin t, us i ∈ U)
    (hBadCard : D * Bad.card ≤ U.card ^ t) :
    D * (Finset.univ.filter fun F : Fin t → Fin r → α =>
      ∃ us ∈ Bad, ∀ i : Fin t, firstHit U (F i) = some (us i)).card ≤
      (Fintype.card α) ^ (t * r) := by
  have hFiber : ∀ us ∈ Bad,
      U.card ^ t * (Finset.univ.filter fun F : Fin t → Fin r → α =>
        ∀ i : Fin t, firstHit U (F i) = some (us i)).card ≤
      (Fintype.card α) ^ (t * r) := by
    intro us hus
    have hPi : (Finset.univ.filter fun F : Fin t → Fin r → α =>
        ∀ i : Fin t, firstHit U (F i) = some (us i)) =
        Fintype.piFinset fun i : Fin t =>
          Finset.univ.filter fun f : Fin r → α => firstHit U f = some (us i) := by
      ext F; simp [Fintype.mem_piFinset]
    rw [hPi, Fintype.card_piFinset, show U.card ^ t = ∏ _i : Fin t, U.card by simp,
      ← Finset.prod_mul_distrib, Nat.mul_comm t r, Nat.pow_mul,
      show ((Fintype.card α) ^ r) ^ t = ∏ _i : Fin t, (Fintype.card α) ^ r by simp]
    exact Finset.prod_le_prod fun i _ =>
      firstHit_point_card_le U r (hBadSub us hus i)
  have hDecomp : (Finset.univ.filter fun F : Fin t → Fin r → α =>
      ∃ us ∈ Bad, ∀ i : Fin t, firstHit U (F i) = some (us i)) =
      Bad.biUnion fun us => Finset.univ.filter fun F : Fin t → Fin r → α =>
        ∀ i : Fin t, firstHit U (F i) = some (us i) := by
    ext F; simp
  have hUpos : 0 < U.card ^ t := Nat.pow_pos (Finset.card_pos.mpr hNe)
  have hMul : U.card ^ t * (D * (Finset.univ.filter fun F : Fin t → Fin r → α =>
      ∃ us ∈ Bad, ∀ i : Fin t, firstHit U (F i) = some (us i)).card) ≤
      U.card ^ t * (Fintype.card α) ^ (t * r) := by
    rw [hDecomp]
    calc U.card ^ t * (D * (Bad.biUnion fun us => Finset.univ.filter fun F : Fin t → Fin r → α =>
            ∀ i : Fin t, firstHit U (F i) = some (us i)).card)
        ≤ U.card ^ t * (D * ∑ us ∈ Bad, (Finset.univ.filter fun F : Fin t → Fin r → α =>
            ∀ i : Fin t, firstHit U (F i) = some (us i)).card) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ Finset.card_biUnion_le)
      _ = D * ∑ us ∈ Bad, U.card ^ t * (Finset.univ.filter fun F : Fin t → Fin r → α =>
            ∀ i : Fin t, firstHit U (F i) = some (us i)).card := by
          rw [← Nat.mul_assoc, Nat.mul_comm (U.card ^ t) D, Nat.mul_assoc, Finset.mul_sum]
      _ ≤ D * ∑ _us ∈ Bad, (Fintype.card α) ^ (t * r) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum hFiber)
      _ = (D * Bad.card) * (Fintype.card α) ^ (t * r) := by simp [Finset.sum_const, Nat.mul_assoc]
      _ ≤ U.card ^ t * (Fintype.card α) ^ (t * r) := Nat.mul_le_mul_right _ hBadCard
  exact Nat.le_of_mul_le_mul_left hMul hUpos

/-- Exact arithmetic witness: `2 * 7^6 < 8^6` (`(7/8)^6 < 1/2`). -/
theorem two_mul_seven_pow_six_lt_eight_pow_six : 2 * 7 ^ 6 < 8 ^ 6 := by
  decide

/-- If `|α| ≤ 8 * |U|`, then `6 * q` independent trials miss `U` with fraction `< 2^{-q}`. -/
theorem firstHit_miss_card_le {α : Type} [Fintype α] [DecidableEq α] (U : Finset α) (q : Nat)
    (hEighth : Fintype.card α ≤ 8 * U.card) :
    2 ^ q * (Finset.univ.filter fun f : Fin (6 * q) → α => firstHit U f = none).card ≤
      (Fintype.card α) ^ (6 * q) := by
  have hMissEq : (Finset.univ.filter fun f : Fin (6 * q) → α => firstHit U f = none) =
      Fintype.piFinset fun _ : Fin (6 * q) => (Finset.univ \ U) := by
    ext f; simp [firstHit_eq_none_iff, Fintype.mem_piFinset]
  rw [hMissEq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hComp : 8 * (Fintype.card α - U.card) ≤ 7 * Fintype.card α := by
    have hUle : U.card ≤ Fintype.card α := Finset.card_le_univ U
    omega
  have hPow6 : 8 ^ (6 * q) * (Fintype.card α - U.card) ^ (6 * q) ≤
      7 ^ (6 * q) * (Fintype.card α) ^ (6 * q) := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left hComp (6 * q)
  have hStep : 2 ^ q * 7 ^ (6 * q) ≤ 8 ^ (6 * q) := by
    rw [Nat.pow_mul 7 6 q, Nat.pow_mul 8 6 q, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (le_of_lt two_mul_seven_pow_six_lt_eight_pow_six) q
  have h8pos : 0 < 8 ^ (6 * q) := Nat.pos_of_ne_zero (by positivity)
  have hMul : 8 ^ (6 * q) * (2 ^ q * (Fintype.card α - U.card) ^ (6 * q)) ≤
      8 ^ (6 * q) * (Fintype.card α) ^ (6 * q) := by
    calc 8 ^ (6 * q) * (2 ^ q * (Fintype.card α - U.card) ^ (6 * q))
        = 2 ^ q * (8 ^ (6 * q) * (Fintype.card α - U.card) ^ (6 * q)) := by ring
      _ ≤ 2 ^ q * (7 ^ (6 * q) * (Fintype.card α) ^ (6 * q)) := Nat.mul_le_mul_left _ hPow6
      _ = (2 ^ q * 7 ^ (6 * q)) * (Fintype.card α) ^ (6 * q) := by ring
      _ ≤ 8 ^ (6 * q) * (Fintype.card α) ^ (6 * q) := Nat.mul_le_mul_right _ hStep
  exact Nat.le_of_mul_le_mul_left hMul h8pos

/-- **Generalized Köbler–Watanabe Majority Halving Bound (`majority_error_implies_sixteenth_bad_extra`):**
Using `2 * (n + extra) + 1` isolated samples boosts the concentration denominator from `8` to
`8 * 2 ^ extra`, enabling union bounding over all `O(M)` adaptive learning rounds. -/
theorem majority_error_implies_sixteenth_bad_extra {M k n extra : Nat} (H : Finset (BinVec M))
    (hNe : H.Nonempty) (hScale : 2 * H.card ≤ 2 ^ k) (err : BinVec n → BinVec M → Bool) :
    let U : Finset (HashSpec M k) := Finset.univ.filter fun h => HasUniqueHit h H
    let smallErr : Finset (BinVec n) :=
      Finset.univ.filter fun φ => 16 * (H.filter fun z => err φ z = true).card ≤ H.card
    let badTuples : Finset (Fin (2 * (n + extra) + 1) → HashSpec M k) :=
      (Fintype.piFinset fun _ : Fin (2 * (n + extra) + 1) => U).filter fun hs =>
        ∃ φ ∈ smallErr,
          (n + extra) + 1 ≤ (Finset.univ.filter fun i =>
            ∃ z ∈ H, Isolates (hs i) H z ∧ err φ z = true).card
    8 * 2 ^ extra * badTuples.card ≤ U.card ^ (2 * (n + extra) + 1) := by
  intro U smallErr badTuples
  let badHit (φ : BinVec n) : Finset (HashSpec M k) :=
    U.filter fun h => ∃ z ∈ H, Isolates h H z ∧ err φ z = true
  have hSubU : ∀ φ, badHit φ ⊆ U := fun _ => Finset.filter_subset ..
  have hEighth : ∀ φ ∈ smallErr, 8 * (badHit φ).card ≤ U.card := by
    intro φ hφ
    have hφ' : 16 * (H.filter fun z => err φ z = true).card ≤ H.card := (Finset.mem_filter.mp hφ).2
    let B : Finset (BinVec M) := H.filter fun z => err φ z = true
    have hEqHit : badHit φ = Finset.univ.filter fun h : HashSpec M k => ∃ z ∈ B, Isolates h H z := by
      ext h
      constructor
      · intro hh
        obtain ⟨_, z, hzH, hiso, herr⟩ := Finset.mem_filter.mp hh
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, Finset.mem_filter.mpr ⟨hzH, herr⟩, hiso⟩
      · intro hh
        obtain ⟨_, z, hzB, hiso⟩ := Finset.mem_filter.mp hh
        obtain ⟨hzH, herr⟩ := Finset.mem_filter.mp hzB
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hzH, hiso⟩, z, hzH, hiso, herr⟩
    have hCond := gf2_hash_subset_cond_le_two_mul H B (Finset.filter_subset ..) hScale
    rw [← hEqHit] at hCond
    have hHpos : 0 < H.card := Finset.card_pos.mpr hNe
    have hMul : H.card * (8 * (badHit φ).card) ≤ H.card * U.card := by
      calc H.card * (8 * (badHit φ).card) = 8 * (H.card * (badHit φ).card) := by ring
        _ ≤ 8 * (2 * B.card * U.card) := Nat.mul_le_mul_left 8 hCond
        _ = (16 * B.card) * U.card := by ring
        _ ≤ H.card * U.card := Nat.mul_le_mul_right U.card hφ'
    exact Nat.le_of_mul_le_mul_left hMul hHpos
  have hCov : badTuples ⊆ smallErr.biUnion fun φ => majBadTuples (n + extra) U (badHit φ) := by
    intro hs hhs
    simp only [badTuples, Finset.mem_filter, Fintype.mem_piFinset] at hhs
    obtain ⟨hInU, φ, hφ, hMaj⟩ := hhs
    simp only [Finset.mem_biUnion, majBadTuples, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨φ, hφ, hInU, ?_⟩
    have hEqF : (Finset.univ.filter fun i : Fin (2 * (n + extra) + 1) => hs i ∈ badHit φ) =
        (Finset.univ.filter fun i : Fin (2 * (n + extra) + 1) =>
          ∃ z ∈ H, Isolates (hs i) H z ∧ err φ z = true) := by
      ext i; simp [badHit, hInU i]
    rw [hEqF]; exact hMaj
  have hSmallLe : smallErr.card ≤ 2 ^ n := by
    calc smallErr.card ≤ (Finset.univ : Finset (BinVec n)).card := Finset.card_le_univ _
      _ = 2 ^ n := by simp [Fintype.card_pi, Fintype.card_bool]
  have hPowPos : 0 < 2 ^ n := Nat.pos_of_ne_zero (by positivity)
  have hMulBound : 2 ^ n * (8 * 2 ^ extra * badTuples.card) ≤
      2 ^ n * U.card ^ (2 * (n + extra) + 1) := by
    have h2 : 2 ^ (n + extra + 3) = 2 ^ n * (8 * 2 ^ extra) := by
      rw [Nat.pow_add, Nat.pow_add]; ring
    calc 2 ^ n * (8 * 2 ^ extra * badTuples.card)
        = 2 ^ (n + extra + 3) * badTuples.card := by rw [h2]; ring
      _ ≤ 2 ^ (n + extra + 3) *
            (smallErr.biUnion fun φ => majBadTuples (n + extra) U (badHit φ)).card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card hCov)
      _ ≤ 2 ^ (n + extra + 3) * ∑ φ ∈ smallErr, (majBadTuples (n + extra) U (badHit φ)).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ φ ∈ smallErr, 2 ^ (n + extra + 3) * (majBadTuples (n + extra) U (badHit φ)).card := by
          rw [Finset.mul_sum]
      _ ≤ ∑ _φ ∈ smallErr, U.card ^ (2 * (n + extra) + 1) :=
          Finset.sum_le_sum fun φ hφ =>
            majority_bad_card_bound (n + extra) U (badHit φ) (hSubU φ) (hEighth φ hφ)
      _ = smallErr.card * U.card ^ (2 * (n + extra) + 1) := by simp [Finset.sum_const]
      _ ≤ 2 ^ n * U.card ^ (2 * (n + extra) + 1) := Nat.mul_le_mul_right _ hSmallLe
  exact Nat.le_of_mul_le_mul_left hMulBound hPowPos

/-- Evaluates an adaptive `R`-round coin sequence `ρ : Fin R → C` starting from `st0`. -/
def runRounds {St C : Type} (step : St → C → St) : {R : Nat} → St → (Fin R → C) → St
  | 0, st, _ => st
  | _ + 1, st, ρ => runRounds step (step st (ρ 0)) (fun i => ρ i.succ)

/-- Predicate asserting that every round `0 .. R - 1` satisfies `good` on its live state. -/
def allRoundsGood {St C : Type} (step : St → C → St) (good : St → C → Prop) :
    {R : Nat} → St → (Fin R → C) → Prop
  | 0, _, _ => True
  | _ + 1, st, ρ => good st (ρ 0) ∧ allRoundsGood step good (step st (ρ 0)) (fun i => ρ i.succ)

/-- Decidability instance for `allRoundsGood`. -/
instance decidableAllRoundsGood {St C : Type} (step : St → C → St) (good : St → C → Prop)
    [∀ st c, Decidable (good st c)] : ∀ {R : Nat} (st : St) (ρ : Fin R → C),
    Decidable (allRoundsGood step good st ρ)
  | 0, _, _ => isTrue trivial
  | _ + 1, st, ρ =>
    letI := decidableAllRoundsGood step good (step st (ρ 0)) (fun i => ρ i.succ)
    inferInstanceAs (Decidable (good st (ρ 0) ∧ _))

/-- **Pure-`ℕ` Adaptive Multi-Round Union Bound (`adaptive_rounds_bad_card_le`):**
If from EVERY reachable state `st`, at most `badNum` of all `|C|` fresh round-coin blocks fail
`good st`, then across `R` adaptive rounds at most `R * badNum * |C|^(R - 1)` full coin tuples fail
`allRoundsGood`. -/
theorem adaptive_rounds_bad_card_le {St C : Type} [Fintype C] [DecidableEq C]
    (step : St → C → St) (good : St → C → Prop) [∀ st c, Decidable (good st c)]
    (badNum : Nat) (hStepBad : ∀ st, (Finset.univ.filter fun c : C => ¬ good st c).card ≤ badNum) :
    ∀ (R : Nat) (st : St),
      Fintype.card C * (Finset.univ.filter fun ρ : Fin R → C => ¬ allRoundsGood step good st ρ).card ≤
        R * badNum * (Fintype.card C) ^ R := by
  intro R
  induction R with
  | zero =>
    intro st
    simp [allRoundsGood]
  | succ R ih =>
    intro st
    let eSplit : (Fin (R + 1) → C) ≃ C × (Fin R → C) :=
      { toFun := fun ρ => (ρ 0, fun i => ρ i.succ)
        invFun := fun p => Fin.cases p.1 p.2
        left_inv := fun ρ => by funext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun p => by cases p; rfl }
    let S_all : Finset (Fin (R + 1) → C) :=
      Finset.univ.filter fun ρ => ¬ allRoundsGood step good st ρ
    let S_pair : Finset (C × (Fin R → C)) :=
      Finset.univ.filter fun p => ¬ (good st p.1 ∧ allRoundsGood step good (step st p.1) p.2)
    have hCardEq : S_all.card = S_pair.card := by
      refine Finset.card_bij (fun ρ _ => eSplit ρ) ?_ ?_ ?_
      · intro ρ hρ
        have hρ' := (Finset.mem_filter.mp hρ).2
        simp only [S_pair, Finset.mem_filter, Finset.mem_univ, true_and, eSplit, Equiv.coe_fn_mk]
        exact hρ'
      · intro ρ₁ _ ρ₂ _ h; exact eSplit.injective h
      · intro p hp
        refine ⟨eSplit.symm p, ?_, eSplit.apply_symm_apply p⟩
        have hp' := (Finset.mem_filter.mp hp).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [allRoundsGood, eSplit] using hp'⟩
    let S_now : Finset (C × (Fin R → C)) :=
      (Finset.univ.filter fun c : C => ¬ good st c) ×ˢ (Finset.univ : Finset (Fin R → C))
    let S_later : Finset (C × (Fin R → C)) :=
      (Finset.univ : Finset C).biUnion fun c =>
        ({c} : Finset C) ×ˢ
          (Finset.univ.filter fun ρ' : Fin R → C => ¬ allRoundsGood step good (step st c) ρ')
    have hSub : S_pair ⊆ S_now ∪ S_later := by
      intro ⟨c, ρ'⟩ hp
      simp only [S_pair, Finset.mem_filter, not_and_or] at hp
      rcases hp.2 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
          Finset.mem_univ _⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩⟩)
    have hNowLe : Fintype.card C * S_now.card ≤ badNum * (Fintype.card C) ^ (R + 1) := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      calc Fintype.card C * ((Finset.univ.filter fun c : C => ¬ good st c).card * (Fintype.card C) ^ R)
          = (Finset.univ.filter fun c : C => ¬ good st c).card * (Fintype.card C) ^ (R + 1) := by
            rw [Nat.pow_succ]; ring
        _ ≤ badNum * (Fintype.card C) ^ (R + 1) := Nat.mul_le_mul_right _ (hStepBad st)
    have hLaterLe : Fintype.card C * S_later.card ≤ R * badNum * (Fintype.card C) ^ (R + 1) := by
      have h1 : S_later.card ≤ ∑ c : C,
          (Finset.univ.filter fun ρ' : Fin R → C => ¬ allRoundsGood step good (step st c) ρ').card := by
        calc S_later.card
            ≤ ∑ c : C, (({c} : Finset C) ×ˢ
                (Finset.univ.filter fun ρ' : Fin R → C => ¬ allRoundsGood step good (step st c) ρ')).card :=
              Finset.card_biUnion_le
          _ = ∑ c : C, (Finset.univ.filter fun ρ' : Fin R → C =>
                ¬ allRoundsGood step good (step st c) ρ').card := by
              refine Finset.sum_congr rfl fun c _ => ?_
              simp
      calc Fintype.card C * S_later.card
          ≤ Fintype.card C * ∑ c : C,
              (Finset.univ.filter fun ρ' : Fin R → C => ¬ allRoundsGood step good (step st c) ρ').card :=
            Nat.mul_le_mul_left _ h1
        _ = ∑ c : C, Fintype.card C *
              (Finset.univ.filter fun ρ' : Fin R → C => ¬ allRoundsGood step good (step st c) ρ').card := by
            rw [Finset.mul_sum]
        _ ≤ ∑ _c : C, R * badNum * (Fintype.card C) ^ R := Finset.sum_le_sum fun c _ => ih (step st c)
        _ = Fintype.card C * (R * badNum * (Fintype.card C) ^ R) := by simp [Finset.sum_const]
        _ = R * badNum * (Fintype.card C) ^ (R + 1) := by rw [Nat.pow_succ]; ring
    calc Fintype.card C * S_all.card
        = Fintype.card C * S_pair.card := by rw [hCardEq]
      _ ≤ Fintype.card C * (S_now.card + S_later.card) :=
          Nat.mul_le_mul_left _ ((Finset.card_le_card hSub).trans (Finset.card_union_le ..))
      _ = Fintype.card C * S_now.card + Fintype.card C * S_later.card := Nat.mul_add ..
      _ ≤ badNum * (Fintype.card C) ^ (R + 1) + R * badNum * (Fintype.card C) ^ (R + 1) :=
          Nat.add_le_add hNowLe hLaterLe
      _ = (R + 1) * badNum * (Fintype.card C) ^ (R + 1) := by ring

/-! ## Section 2: The `ZPP^{NP}` Exact Certified Circuit Learner

Given any `SelfRedSpec` `spec` and polynomial circuit-size bound `S`, we construct:
1. A 4-branch combined `NP` oracle `kw98Oracle spec S` (`kw98Oracle_inNP`) answering:
   - Tag 0 (`[false, false]`): consistent hash-zero prefix existence,
   - Tag 1 (`[false, true]`): non-uniqueness (collision) check,
   - Tag 2 (`[true, false]`): self-reducibility violation / counterexample prefix search,
   - Tag 3 (`[true, true]`): direct `spec.lang` membership.
2. A generic `OracleProg`-based prefix-search engine `prefixSearchOracle` built via
   `OracleProg.repeat`.
3. The full `OracleProg` learner `kw98LearnerProg spec S` together with its unconditional
   zero-error certification and `≥ 1/2` success-probability theorem
   `kw98_zppnp_finds_certified_circuit`. -/

/-- Helper: slicing a middle block `b` out of `a ++ b ++ c`. -/
private theorem slicePad_mid {a b c : Word} {la lb : Nat} (ha : a.length = la) (hb : b.length = lb) :
    slicePad (a ++ b ++ c) la lb = b := by
  apply List.ext_getElem
  · simp [hb]
  · intro i hi _
    have hi' : i < lb := by simpa using hi
    simp only [slicePad, List.getElem_map, List.getElem_range]
    rw [kw98p_getD_lt _ _ (by simp [ha, hb]; omega),
      List.getElem_append_left (by simp [ha, hb]; omega),
      List.getElem_append_right (by omega)]
    simp [ha]

/-- Helper: slicing a block `b` from `a ++ (b ++ c)`. -/
private theorem slicePad_midR {a b c : Word} {la lb : Nat} (ha : a.length = la) (hb : b.length = lb) :
    slicePad (a ++ (b ++ c)) la lb = b := by
  rw [← List.append_assoc]; exact slicePad_mid ha hb

/-- Helper: slicing a prefix of length `lb` from `b ++ c` when `b.length = lb`. -/
private theorem slicePad_left_eq {b c : Word} {lb : Nat} (hb : b.length = lb) :
    slicePad (b ++ c) 0 lb = b := by
  rw [← hb]; exact slicePad_append_left b c

/-- Helper: `slicePad (slicePad xs 0 L) off len = slicePad xs off len` when `off + len ≤ L`. -/
private theorem slicePad_sub_zero {xs : Word} {off len L : Nat} (h : off + len ≤ L) :
    slicePad (slicePad xs 0 L) off len = slicePad xs off len := by
  apply List.ext_getElem; · simp
  intro i hi _; have hi' : i < len := by simpa using hi
  simp only [slicePad, List.getElem_map, List.getElem_range, Nat.zero_add]
  rw [kw98p_getD_lt _ _ (by simp; omega)]
  simp only [List.getElem_map, List.getElem_range]

/-- Helper: `slicePad (slicePad xs off L) d L = slicePad xs (off + d) L` when `xs.length ≤ L`. -/
private theorem slicePad_shift_of_le {xs : Word} {off d L : Nat} (hxs : xs.length ≤ L) :
    slicePad (slicePad xs off L) d L = slicePad xs (off + d) L := by
  apply List.ext_getElem; · simp
  intro i hi _; have hi' : i < L := by simpa using hi
  simp only [slicePad, List.getElem_map, List.getElem_range]
  by_cases h1 : d + i < L
  · rw [kw98p_getD_lt _ _ (by simp [h1])]
    simp only [List.getElem_map, List.getElem_range]
    congr 1; omega
  · rw [kw98p_getD_ge _ _ (by simp; omega), kw98p_getD_ge _ _ (by omega)]

/-- Helper: prefix-agreement predicate on `W`-bit vectors. -/
def prefixAgree (W : Nat) (pMask pVals : Word) (z : BinVec W) : Prop :=
  ∀ j : Fin W, pMask.getD j.1 false = true → z j = pVals.getD j.1 false

/-- Decidability of `prefixAgree`. -/
instance decidablePrefixAgree (W : Nat) (pMask pVals : Word) (z : BinVec W) :
    Decidable (prefixAgree W pMask pVals z) :=
  by unfold prefixAgree; infer_instance

/-- `PolyProg` checking `prefixAgree W pMask pVals z` on input `pMask (WE) ++ pVals (WE) ++ z (WE)`. -/
def prefixAgreeProg (WE : PolyExpr) : PolyProg :=
  let pMask := PolyProg.slice (.const 0) WE
  let pVals := PolyProg.slice WE WE
  let zE := PolyProg.slice (.mul (.const 2) WE) WE
  .bitNot (.reduceOr (.bitAnd pMask (PolyProg.bitXor zE pVals)))

/-- `prefixAgreeProg WE` returns `[decide (prefixAgree W pMask pVals (wordToBinVec W z))]`. -/
theorem prefixAgreeProg_eval (WE : PolyExpr) (n : Nat) (pMask pVals z : Word)
    (hm : pMask.length = WE.eval n) (hv : pVals.length = WE.eval n) (hz : z.length = WE.eval n) :
    (prefixAgreeProg WE).eval n (pMask ++ pVals ++ z) =
      [decide (prefixAgree (WE.eval n) pMask pVals (wordToBinVec (WE.eval n) z))] := by
  set W := WE.eval n
  have hSm : slicePad (pMask ++ pVals ++ z) 0 W = pMask := by
    rw [List.append_assoc]; exact slicePad_left_eq hm
  have hSv : slicePad (pMask ++ pVals ++ z) W W = pVals := slicePad_mid hm hv
  have hSz : slicePad (pMask ++ pVals ++ z) (2 * W) W = z := by
    have hL : (pMask ++ pVals).length = 2 * W := by simp [hm, hv]; omega
    have h1 := slicePad_append_right (pMask ++ pVals) z
    rwa [hL, hz] at h1
  simp only [prefixAgreeProg, PolyProg.eval, PolyProg.reduceOr, PolyProg.bitXor, PolyProg.bitOr,
    PolyExpr.eval, List.map_cons, List.map_nil, Bool.not_not, List.cons.injEq, and_true]
  rw [show WE.eval n = W from rfl, hSm, hSv, hSz]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, List.all_eq_true]
  set badVec := binOpPad (· && ·) pMask
    (binOpPad (· && ·)
      ((binOpPad (· && ·) (z.map (! ·)) (pVals.map (! ·))).map (! ·))
      ((binOpPad (· && ·) z pVals).map (! ·)))
  have hBL : badVec.length = W := by simp [badVec, binOpPad, hm]
  have hAt : ∀ j : Fin W, badVec[j.1]'(by omega) =
      (pMask.getD j.1 false && (z.getD j.1 false != pVals.getD j.1 false)) := by
    intro j
    simp only [badVec]
    rw [binOpPad_getElem,
      kw98p_getD_lt (binOpPad (· && ·) _ _) false (by simp [binOpPad, hz, j.2]),
      binOpPad_getElem,
      kw98p_getD_lt ((binOpPad (· && ·) (z.map (! ·)) (pVals.map (! ·))).map (! ·))
        false (by simp [binOpPad, hz, j.2]),
      kw98p_getD_lt ((binOpPad (· && ·) z pVals).map (! ·)) false (by simp [binOpPad, hz, j.2]),
      List.getElem_map, List.getElem_map, binOpPad_getElem, binOpPad_getElem,
      kw98p_getD_lt (z.map (! ·)) false (by simp [hz, j.2]),
      kw98p_getD_lt (pVals.map (! ·)) false (by simp [hv, j.2]),
      List.getElem_map, List.getElem_map,
      ← kw98p_getD_lt z false (by omega), ← kw98p_getD_lt pVals false (by omega)]
    cases pMask.getD j.1 false <;> cases z.getD j.1 false <;> cases pVals.getD j.1 false <;> rfl
  constructor
  · intro hAll j hj
    have hb := hAll (!(badVec[j.1]'(by omega))) (List.mem_map.mpr ⟨badVec[j.1]'(by omega),
      List.getElem_mem _, rfl⟩)
    rw [hAt j, hj] at hb
    simp only [wordToBinVec]
    cases hz0 : z.getD j.1 false <;> cases hv0 : pVals.getD j.1 false <;>
      rw [hz0, hv0] at hb <;> simp at hb ⊢
  · intro hAgr x' hx'
    obtain ⟨b, hbMem, rfl⟩ := List.mem_map.mp hx'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hbMem
    have hbj := hAt ⟨j, by omega⟩
    have hF : badVec[j]'hj = false := by
      rw [hbj]
      cases hpm : pMask.getD j false
      · rfl
      · have := hAgr ⟨j, by omega⟩ hpm
        simp only [wordToBinVec] at this
        rw [this]; simp
    rw [hF]; rfl

/-- Sample-table consistency predicate: `z` agrees with every valid entry `(valid, φ, b)` in `tab`. -/
def tableConsistent (N S maxS : Nat) (tab : Word) (z : BinVec (circuitCodeLen N S)) : Prop :=
  ∀ i : Fin maxS,
    let entry := slicePad tab (i.1 * (N + 2)) (N + 2)
    entry.getD 0 false = true →
      decodeCircuitEval N S z (wordToBinVec N (slicePad entry 1 N)) = entry.getD (N + 1) false

/-- Decidability of `tableConsistent`. -/
instance decidableTableConsistent (N S maxS : Nat) (tab : Word) (z : BinVec (circuitCodeLen N S)) :
    Decidable (tableConsistent N S maxS tab z) :=
  by unfold tableConsistent; infer_instance

/-- `PolyProg` checking `tableConsistent N S maxS tab z` on input `tab (maxS * (N + 2)) ++ z (cLen)`. -/
def tableConsistentProg (NE SE maxSE : PolyExpr) : PolyProg :=
  let eW := PolyExpr.add NE (.const 2)
  let tabW := PolyExpr.mul maxSE eW
  let cLen := circuitCodeLenExpr NE SE
  let initP : PolyProg := .concat (.constBits [true]) (.slice (.const 0) tabW)
  let offZ := tabW
  let offAcc := PolyExpr.add tabW cLen
  let offRem := PolyExpr.add offAcc (.const 1)
  let zE := PolyProg.slice offZ cLen
  let accE := PolyProg.slice offAcc (.const 1)
  let remE := PolyProg.slice offRem tabW
  let vBit := PolyProg.slice offRem (.const 1)
  let phiE := PolyProg.slice (.add offRem (.const 1)) NE
  let bBit := PolyProg.slice (.add (.add offRem (.const 1)) NE) (.const 1)
  let evalB := PolyProg.comp (.concat zE phiE) (evalCircuitProg NE SE)
  let okE := PolyProg.bitOr (.bitNot vBit) (.bitNot (PolyProg.bitXor evalB bBit))
  let nextAcc := PolyProg.bitAnd accE okE
  let nextRem := PolyProg.comp remE (.slice eW tabW)
  let stepP : PolyProg := .concat nextAcc nextRem
  .comp (.forRange maxSE (.const 0) initP stepP) (.slice (.const 0) (.const 1))

/-- `tableConsistentProg` returns `[decide (tableConsistent N S maxS tab (wordToBinVec _ z))]`. -/
theorem tableConsistentProg_eval (NE SE maxSE : PolyExpr) (n : Nat) (tab z : Word)
    (htab : tab.length = maxSE.eval n * (NE.eval n + 2))
    (hz : z.length = circuitCodeLen (NE.eval n) (SE.eval n)) :
    (tableConsistentProg NE SE maxSE).eval n (tab ++ z) =
      [decide (tableConsistent (NE.eval n) (SE.eval n) (maxSE.eval n) tab
        (wordToBinVec (circuitCodeLen (NE.eval n) (SE.eval n)) z))] := by
  set N := NE.eval n
  set S := SE.eval n
  set maxS := maxSE.eval n
  set eW := N + 2
  set tabW := maxS * eW
  set cLen := circuitCodeLen N S
  let zVec := wordToBinVec cLen z
  have hzEq : List.ofFn zVec = z := list_ofFn_wordToBinVec_eq hz
  let okAt (i : Nat) : Bool :=
    let entry := slicePad tab (i * eW) eW
    !(entry.getD 0 false) ||
      (decodeCircuitEval N S zVec (wordToBinVec N (slicePad entry 1 N)) == entry.getD (N + 1) false)
  let accAt (r : Nat) : Bool := (List.range r).all okAt
  let stAt (r : Nat) : Word := [accAt r] ++ slicePad tab (r * eW) tabW
  have hStLen : ∀ r, (stAt r).length = 1 + tabW := fun _ => by simp [stAt]; omega
  let eWE := PolyExpr.add NE (.const 2)
  let tabWE := PolyExpr.mul maxSE eWE
  let cLenE := circuitCodeLenExpr NE SE
  let offAcc := PolyExpr.add tabWE cLenE
  let offRem := PolyExpr.add offAcc (.const 1)
  let zE := PolyProg.slice tabWE cLenE
  let accE := PolyProg.slice offAcc (.const 1)
  let remE := PolyProg.slice offRem tabWE
  let vBit := PolyProg.slice offRem (.const 1)
  let phiE := PolyProg.slice (.add offRem (.const 1)) NE
  let bBit := PolyProg.slice (.add (.add offRem (.const 1)) NE) (.const 1)
  let evalB := PolyProg.comp (.concat zE phiE) (evalCircuitProg NE SE)
  let stepP : PolyProg :=
    .concat (.bitAnd accE (PolyProg.bitOr (.bitNot vBit) (.bitNot (PolyProg.bitXor evalB bBit))))
      (.comp remE (.slice eWE tabWE))
  have hStep : ∀ r < maxS, slicePad (stepP.eval n ((tab ++ z) ++ stAt r)) 0 (1 + tabW) = stAt (r + 1) := by
    intro r hr
    set buf := (tab ++ z) ++ stAt r
    have hSz : slicePad buf tabW cLen = z := slicePad_mid htab hz
    have hSacc : slicePad buf (tabW + cLen) 1 = [accAt r] := by
      have h1 : (tab ++ z).length = tabW + cLen := by simp [htab, hz]
      have h2 : ([accAt r] : Word).length = 1 := rfl
      simpa [buf, stAt, List.append_assoc] using slicePad_midR h1 h2
    have hSrem : slicePad buf (tabW + cLen + 1) tabW = slicePad tab (r * eW) tabW := by
      have h1 : ((tab ++ z) ++ [accAt r]).length = tabW + cLen + 1 := by simp [htab, hz]; omega
      have h2 := slicePad_append_right ((tab ++ z) ++ [accAt r]) (slicePad tab (r * eW) tabW)
      have hbuf : buf = ((tab ++ z) ++ [accAt r]) ++ slicePad tab (r * eW) tabW := by
        simp [buf, stAt, List.append_assoc]
      rw [h1, slicePad_length] at h2; rw [hbuf]; exact h2
    have heLe : eW ≤ tabW := by
      calc eW = 1 * eW := (Nat.one_mul _).symm
        _ ≤ maxS * eW := Nat.mul_le_mul_right _ (by omega)
    have hSub : ∀ off len, off + len ≤ eW →
        slicePad buf (tabW + cLen + 1 + off) len = slicePad (slicePad tab (r * eW) eW) off len := by
      intro off len hol
      apply List.ext_getElem; · simp
      intro i hi _; have hi' : i < len := by simpa using hi
      have hAt := congrArg (fun l => l.getD (off + i) false) hSrem
      rw [kw98p_getD_lt _ _ (by simp; omega), kw98p_getD_lt _ _ (by simp; omega)] at hAt
      simp only [slicePad, List.getElem_map, List.getElem_range] at hAt ⊢
      rw [kw98p_getD_lt (List.map (fun j => tab.getD (r * eW + j) false) (List.range eW)) false
        (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range]
      rw [show tabW + cLen + 1 + off + i = tabW + cLen + 1 + (off + i) by omega, hAt]
    set ent := slicePad tab (r * eW) eW
    have hV : vBit.eval n buf = [ent.getD 0 false] := by
      have h := hSub 0 1 (by simp [eW])
      simpa [vBit, offRem, offAcc, tabWE, eWE, cLenE, PolyProg.eval, PolyExpr.eval, ent, slicePad] using h
    have hPhi : phiE.eval n buf = slicePad ent 1 N := by
      have h := hSub 1 N (by simp [eW]; omega)
      simpa [phiE, offRem, offAcc, tabWE, eWE, cLenE, PolyProg.eval, PolyExpr.eval, ent] using h
    have hB : bBit.eval n buf = [ent.getD (N + 1) false] := by
      have h := hSub (1 + N) 1 (by simp [eW]; omega)
      have hEq : tabW + cLen + 1 + (1 + N) = tabW + cLen + 1 + 1 + N := by omega
      rw [hEq, Nat.add_comm 1 N] at h
      simpa [bBit, offRem, offAcc, tabWE, eWE, cLenE, PolyProg.eval, PolyExpr.eval, slicePad] using h
    have hEv : evalB.eval n buf = [decodeCircuitEval N S zVec (wordToBinVec N (slicePad ent 1 N))] := by
      have hZ : zE.eval n buf = z := by
        simpa [zE, tabWE, eWE, cLenE, PolyProg.eval, PolyExpr.eval] using hSz
      simp only [evalB, PolyProg.eval, hZ, hPhi]
      rw [evalCircuitProg_eval NE SE n z (slicePad ent 1 N) hz (slicePad_length ..)]
      simp only [decodeCircuitEval, hzEq, list_ofFn_wordToBinVec_eq (slicePad_length ..), N, S]
    have hAccE : accE.eval n buf = [accAt r] := by
      simpa [accE, offAcc, tabWE, eWE, cLenE, PolyProg.eval, PolyExpr.eval] using hSacc
    have hRemE : remE.eval n buf = slicePad tab (r * eW) tabW := by
      simpa [remE, offRem, offAcc, tabWE, eWE, cLenE, PolyProg.eval, PolyExpr.eval] using hSrem
    have hAccStep : accAt (r + 1) = (accAt r && okAt r) := by
      simp [accAt, List.range_succ, List.all_append]
    have hBitComb :
        (PolyProg.bitAnd accE (PolyProg.bitOr (.bitNot vBit) (.bitNot (PolyProg.bitXor evalB bBit)))).eval n buf =
        [accAt (r + 1)] := by
      simp only [PolyProg.eval, PolyProg.bitOr, PolyProg.bitXor, hAccE, hV, hEv, hB, hAccStep, okAt]
      simp only [List.map_cons, List.map_nil, binOpPad, List.length_singleton, List.range_one,
        List.getD_cons_zero, List.cons.injEq, and_true, ent]
      cases accAt r <;> cases ent.getD 0 false <;>
        cases decodeCircuitEval N S zVec (wordToBinVec N (slicePad ent 1 N)) <;>
        cases ent.getD (N + 1) false <;> rfl
    have hRemStep : slicePad (slicePad tab (r * eW) tabW) eW tabW = slicePad tab ((r + 1) * eW) tabW := by
      rw [slicePad_shift_of_le (by omega)]
      congr 1; ring
    have hEval : stepP.eval n buf = stAt (r + 1) := by
      change (PolyProg.bitAnd accE (PolyProg.bitOr (.bitNot vBit)
          (.bitNot (PolyProg.bitXor evalB bBit)))).eval n buf ++
        slicePad (remE.eval n buf) (eWE.eval n) (tabWE.eval n) = stAt (r + 1)
      rw [hBitComb, hRemE]
      simp only [PolyExpr.eval, eWE, tabWE]
      rw [show N + 2 = eW from rfl, show maxS * eW = tabW from rfl, hRemStep]
    have hSelf := slicePad_self (stAt (r + 1))
    rw [hStLen] at hSelf; rw [hEval, hSelf]
  have hLoop : ∀ rem r, r + rem ≤ maxS →
      forRangeAux (stepP.eval n) (tab ++ z) 0 (1 + tabW) rem r (stAt r) = stAt (r + rem) := by
    intro rem
    induction rem with
    | zero => intro r _; rfl
    | succ rem ih =>
      intro r hrm
      simp only [forRangeAux, natToBits, List.append_nil]
      rw [hStep r (by omega), ih (r + 1) (by omega)]
      congr 1; omega
  have hInit : [true] ++ slicePad (tab ++ z) 0 tabW = stAt 0 := by
    simp only [stAt, accAt, List.range_zero, List.all_nil, Nat.zero_mul, slicePad_left_eq htab]
    have hSelf := slicePad_self tab
    rw [htab] at hSelf; rw [hSelf]
  simp only [tableConsistentProg, PolyProg.eval, PolyExpr.eval]
  change slicePad (forRangeAux (stepP.eval n) (tab ++ z) 0
      ([true] ++ slicePad (tab ++ z) 0 tabW).length maxS 0 ([true] ++ slicePad (tab ++ z) 0 tabW)) 0 1 = _
  rw [hInit, hStLen 0, hLoop maxS 0 (by omega), Nat.zero_add]
  simp only [stAt, slicePad, List.range_one, List.map_cons, List.map_nil, Nat.zero_add,
    List.cons_append, List.nil_append, List.getD_cons_zero, List.cons.injEq, and_true]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [accAt, List.all_eq_true, List.mem_range, okAt, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq, tableConsistent]
  constructor
  · intro h i hi
    rcases h i.1 i.2 with hF | hEq
    · rw [hi] at hF; cases hF
    · exact hEq
  · intro h i hi
    cases hv0 : (slicePad tab (i * eW) eW).getD 0 false
    · left; rfl
    · right; exact h ⟨i, hi⟩ hv0

/-- Decodes the `r`-th affine `GF(2)` hash row `(a_r, b_r)` from a packed hash word `hBits`. -/
def unpackHashRow (M : Nat) (hBits : Word) (r : Nat) : BinVec M × Bool :=
  let row := slicePad hBits (r * (M + 1)) (M + 1)
  (wordToBinVec M (slicePad row 0 M), row.getD M false)

/-- Unpacks the first `k` rows of a packed `(M + 1)`-row hash word into a `HashSpec M k`. -/
def unpackHashSpec (M k : Nat) (hBits : Word) : HashSpec M k :=
  (fun r : Fin k => (unpackHashRow M hBits r.1).1, fun r : Fin k => (unpackHashRow M hBits r.1).2)

/-- Predicate asserting that every active row (`kMask[r] = true`) of `hBits` maps `z` to `false`. -/
def hashRowsZero (M K : Nat) (hBits kMask : Word) (z : BinVec M) : Prop :=
  ∀ r : Fin K, kMask.getD r.1 false = true →
    gf2Dot (unpackHashRow M hBits r.1).1 z = (unpackHashRow M hBits r.1).2

/-- Decidability of `hashRowsZero`. -/
instance decidableHashRowsZero (M K : Nat) (hBits kMask : Word) (z : BinVec M) :
    Decidable (hashRowsZero M K hBits kMask z) :=
  by unfold hashRowsZero; infer_instance

/-- When `kMask` has `true` on `0 .. k - 1` and `false` on `k .. K - 1` (`k ≤ K`),
`hashRowsZero M K hBits kMask z` is equivalent to `hashZero (unpackHashSpec M k hBits) z`. -/
theorem hashRowsZero_iff_hashZero {M k K : Nat} (hk : k ≤ K) (hBits kMask : Word)
    (hMask : ∀ r < K, kMask.getD r false = decide (r < k)) (z : BinVec M) :
    hashRowsZero M K hBits kMask z ↔ hashZero (unpackHashSpec M k hBits) z := by
  simp only [hashRowsZero, hashZero, unpackHashSpec]
  constructor
  · intro h; funext r
    have hr := h ⟨r.1, lt_of_lt_of_le r.2 hk⟩ (by rw [hMask r.1 (lt_of_lt_of_le r.2 hk)]; simp [r.2])
    change xor (gf2Dot (unpackHashRow M hBits r.1).1 z) (unpackHashRow M hBits r.1).2 = false
    rw [hr]; cases (unpackHashRow M hBits r.1).2 <;> rfl
  · intro h r hr
    rw [hMask r.1 r.2, decide_eq_true_eq] at hr
    have h0 : xor (gf2Dot (unpackHashRow M hBits r.1).1 z) (unpackHashRow M hBits r.1).2 = false :=
      congrFun h ⟨r.1, hr⟩
    cases h1 : gf2Dot (unpackHashRow M hBits r.1).1 z <;>
      cases h2 : (unpackHashRow M hBits r.1).2 <;> simp_all

/-- `PolyProg` checking `hashRowsZero M K hBits kMask z` on `hBits (K * (M + 1)) ++ kMask (K) ++ z (M)`. -/
def hashRowsZeroProg (ME KE : PolyExpr) : PolyProg :=
  let rowW := PolyExpr.add ME (.const 1)
  let hW := PolyExpr.mul KE rowW
  let initP : PolyProg :=
    .concat (.constBits [true]) (.concat (.slice (.const 0) hW) (.slice hW KE))
  let offZ := PolyExpr.add hW KE
  let offAcc := PolyExpr.add offZ ME
  let offH := PolyExpr.add offAcc (.const 1)
  let offKm := PolyExpr.add offH hW
  let zE := PolyProg.slice offZ ME
  let accE := PolyProg.slice offAcc (.const 1)
  let hE := PolyProg.slice offH hW
  let kmE := PolyProg.slice offKm KE
  let aRow := PolyProg.slice offH ME
  let bBit := PolyProg.slice (.add offH ME) (.const 1)
  let actBit := PolyProg.slice offKm (.const 1)
  let dotB := PolyProg.reduceXor (.bitAnd aRow zE)
  let okE := PolyProg.bitOr (.bitNot actBit) (.bitNot (PolyProg.bitXor dotB bBit))
  let nextAcc := PolyProg.bitAnd accE okE
  let nextH := PolyProg.comp hE (.slice rowW hW)
  let nextKm := PolyProg.comp kmE (.slice (.const 1) KE)
  let stepP : PolyProg := .concat nextAcc (.concat nextH nextKm)
  .comp (.forRange KE (.const 0) initP stepP) (.slice (.const 0) (.const 1))

/-- Helper: `foldl xor false` on bitwise AND of two equal-length words equals `gf2Dot`. -/
private theorem foldl_xor_binOpPad_eq_gf2Dot (M : Nat) (a z : Word)
    (ha : a.length = M) (hz : z.length = M) :
    (binOpPad (· && ·) a z).foldl xor false = gf2Dot (wordToBinVec M a) (wordToBinVec M z) := by
  have hGen : ∀ (k : Nat) (hk : k ≤ M) (acc : Bool),
      ((List.range k).map fun i => a.getD i false && z.getD i false).foldl xor acc =
        (List.finRange k).foldl (fun s i => xor s (wordToBinVec M a ⟨i.1, lt_of_lt_of_le i.2 hk⟩ &&
          wordToBinVec M z ⟨i.1, lt_of_lt_of_le i.2 hk⟩)) acc := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro hk acc
      rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
        List.foldl_cons, List.foldl_nil, ih (by omega) acc]
      have hFin : List.finRange (k + 1) =
          (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
        apply List.ext_getElem
        · simp
        · intro i hi _
          have hi' : i < k + 1 := by simpa using hi
          by_cases hik : i < k
          · rw [List.getElem_append_left (by simp [hik]), List.getElem_map]
            simp
          · have hEq : i = k := by omega
            subst hEq
            rw [List.getElem_append_right (by simp)]
            simp [Fin.ext_iff]
      rw [hFin, List.foldl_append, List.foldl_map, List.foldl_cons, List.foldl_nil]
      rfl
  simpa [binOpPad, ha, gf2Dot] using hGen M le_rfl false

/-- `hashRowsZeroProg ME KE` returns `[decide (hashRowsZero M K hBits kMask (wordToBinVec M z))]`. -/
theorem hashRowsZeroProg_eval (ME KE : PolyExpr) (n : Nat) (hBits kMask z : Word)
    (hh : hBits.length = KE.eval n * (ME.eval n + 1)) (hk : kMask.length = KE.eval n)
    (hz : z.length = ME.eval n) :
    (hashRowsZeroProg ME KE).eval n (hBits ++ kMask ++ z) =
      [decide (hashRowsZero (ME.eval n) (KE.eval n) hBits kMask (wordToBinVec (ME.eval n) z))] := by
  set M := ME.eval n
  set K := KE.eval n
  set rowW := M + 1
  set hW := K * rowW
  let zVec := wordToBinVec M z
  let okAt (r : Nat) : Bool :=
    !(kMask.getD r false) ||
      (gf2Dot (unpackHashRow M hBits r).1 zVec == (unpackHashRow M hBits r).2)
  let accAt (t : Nat) : Bool := (List.range t).all okAt
  let stAt (t : Nat) : Word := [accAt t] ++ slicePad hBits (t * rowW) hW ++ slicePad kMask t K
  have hStLen : ∀ t, (stAt t).length = 1 + hW + K := fun _ => by simp [stAt]; omega
  let rowWE := PolyExpr.add ME (.const 1)
  let hWE := PolyExpr.mul KE rowWE
  let offZ := PolyExpr.add hWE KE
  let offAcc := PolyExpr.add offZ ME
  let offH := PolyExpr.add offAcc (.const 1)
  let offKm := PolyExpr.add offH hWE
  let zE := PolyProg.slice offZ ME
  let accE := PolyProg.slice offAcc (.const 1)
  let hE := PolyProg.slice offH hWE
  let kmE := PolyProg.slice offKm KE
  let aRow := PolyProg.slice offH ME
  let bBit := PolyProg.slice (.add offH ME) (.const 1)
  let actBit := PolyProg.slice offKm (.const 1)
  let dotB := PolyProg.reduceXor (.bitAnd aRow zE)
  let stepP : PolyProg :=
    .concat (.bitAnd accE (PolyProg.bitOr (.bitNot actBit) (.bitNot (PolyProg.bitXor dotB bBit))))
      (.concat (.comp hE (.slice rowWE hWE)) (.comp kmE (.slice (.const 1) KE)))
  have hStep : ∀ t < K, slicePad (stepP.eval n ((hBits ++ kMask ++ z) ++ stAt t)) 0 (1 + hW + K) =
      stAt (t + 1) := by
    intro t ht
    set buf := (hBits ++ kMask ++ z) ++ stAt t
    have hInL : (hBits ++ kMask ++ z).length = hW + K + M := by simp [hh, hk, hz]; omega
    have hSz : slicePad buf (hW + K) M = z := by
      have h1 : (hBits ++ kMask).length = hW + K := by simp [hh, hk]
      have hbuf : buf = (hBits ++ kMask) ++ (z ++ stAt t) := by simp [buf, List.append_assoc]
      rw [hbuf]; exact slicePad_midR h1 hz
    have hSacc : slicePad buf (hW + K + M) 1 = [accAt t] := by
      have h2 : ([accAt t] : Word).length = 1 := rfl
      have hbuf : buf = (hBits ++ kMask ++ z) ++
          ([accAt t] ++ (slicePad hBits (t * rowW) hW ++ slicePad kMask t K)) := by
        simp [buf, stAt, List.append_assoc]
      rw [hbuf]; exact slicePad_midR hInL h2
    have hSh : slicePad buf (hW + K + M + 1) hW = slicePad hBits (t * rowW) hW := by
      have h1 : ((hBits ++ kMask ++ z) ++ [accAt t]).length = hW + K + M + 1 := by simp [hh, hk, hz]; omega
      have hbuf : buf = ((hBits ++ kMask ++ z) ++ [accAt t]) ++
          (slicePad hBits (t * rowW) hW ++ slicePad kMask t K) := by
        simp [buf, stAt, List.append_assoc]
      rw [hbuf]; exact slicePad_midR h1 (slicePad_length ..)
    have hSkm : slicePad buf (hW + K + M + 1 + hW) K = slicePad kMask t K := by
      have h1 : ((hBits ++ kMask ++ z) ++ [accAt t] ++ slicePad hBits (t * rowW) hW).length =
          hW + K + M + 1 + hW := by simp [hh, hk, hz]; omega
      have h2 := slicePad_append_right ((hBits ++ kMask ++ z) ++ [accAt t] ++ slicePad hBits (t * rowW) hW)
        (slicePad kMask t K)
      have hbuf : buf = ((hBits ++ kMask ++ z) ++ [accAt t] ++ slicePad hBits (t * rowW) hW) ++ slicePad kMask t K := by
        simp [buf, stAt, List.append_assoc]
      rw [h1, slicePad_length] at h2; rw [hbuf]; exact h2
    have hrLe : rowW ≤ hW := by
      calc rowW = 1 * rowW := (Nat.one_mul _).symm
        _ ≤ K * rowW := Nat.mul_le_mul_right _ (by omega)
    have hSubH : ∀ off len, off + len ≤ rowW →
        slicePad buf (hW + K + M + 1 + off) len = slicePad (slicePad hBits (t * rowW) rowW) off len := by
      intro off len hol
      apply List.ext_getElem; · simp
      intro i hi _; have hi' : i < len := by simpa using hi
      have hAt := congrArg (fun l => l.getD (off + i) false) hSh
      rw [kw98p_getD_lt _ _ (by simp; omega), kw98p_getD_lt _ _ (by simp; omega)] at hAt
      simp only [slicePad, List.getElem_map, List.getElem_range] at hAt ⊢
      rw [kw98p_getD_lt (List.map (fun j => hBits.getD (t * rowW + j) false) (List.range rowW)) false
        (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range]
      rw [show hW + K + M + 1 + off + i = hW + K + M + 1 + (off + i) by omega, hAt]
    set row := slicePad hBits (t * rowW) rowW
    have hA : aRow.eval n buf = slicePad row 0 M := by
      have h := hSubH 0 M (by simp [rowW])
      simpa [aRow, offH, offAcc, offZ, hWE, rowWE, PolyProg.eval, PolyExpr.eval, row] using h
    have hB : bBit.eval n buf = [row.getD M false] := by
      have h := hSubH M 1 (by simp [rowW])
      simpa [bBit, offH, offAcc, offZ, hWE, rowWE, PolyProg.eval, PolyExpr.eval, row, slicePad] using h
    have hAct : actBit.eval n buf = [kMask.getD t false] := by
      have hAt := congrArg (fun l => l.getD 0 false) hSkm
      rw [kw98p_getD_lt _ _ (by simp; omega), kw98p_getD_lt _ _ (by simp; omega)] at hAt
      simp only [slicePad, List.getElem_map, List.getElem_range, Nat.add_zero] at hAt
      simp only [actBit, offKm, offH, offAcc, offZ, hWE, rowWE, PolyProg.eval, PolyExpr.eval,
        slicePad, List.range_one, List.map_cons, List.map_nil, Nat.add_zero, List.cons.injEq,
        and_true]
      exact hAt
    have hDot : dotB.eval n buf = [gf2Dot (unpackHashRow M hBits t).1 zVec] := by
      have hZ : zE.eval n buf = z := by
        simpa [zE, offZ, hWE, rowWE, PolyProg.eval, PolyExpr.eval] using hSz
      simp only [dotB, PolyProg.eval, hA, hZ, List.cons.injEq, and_true]
      simpa [unpackHashRow, row, rowW, zVec] using
        foldl_xor_binOpPad_eq_gf2Dot M (slicePad row 0 M) z (slicePad_length ..) hz
    have hAccE : accE.eval n buf = [accAt t] := by
      simpa [accE, offAcc, offZ, hWE, rowWE, PolyProg.eval, PolyExpr.eval] using hSacc
    have hHE : hE.eval n buf = slicePad hBits (t * rowW) hW := by
      simpa [hE, offH, offAcc, offZ, hWE, rowWE, PolyProg.eval, PolyExpr.eval] using hSh
    have hKmE : kmE.eval n buf = slicePad kMask t K := by
      simpa [kmE, offKm, offH, offAcc, offZ, hWE, rowWE, PolyProg.eval, PolyExpr.eval] using hSkm
    have hAccStep : accAt (t + 1) = (accAt t && okAt t) := by
      simp [accAt, List.range_succ, List.all_append]
    have hBitComb :
        (PolyProg.bitAnd accE (PolyProg.bitOr (.bitNot actBit) (.bitNot (PolyProg.bitXor dotB bBit)))).eval n buf =
        [accAt (t + 1)] := by
      simp only [PolyProg.eval, PolyProg.bitOr, PolyProg.bitXor, hAccE, hAct, hDot, hB, hAccStep,
        okAt, unpackHashRow]
      simp only [List.map_cons, List.map_nil, binOpPad, List.length_singleton, List.range_one,
        List.getD_cons_zero, List.cons.injEq, and_true, row, rowW]
      cases accAt t <;> cases kMask.getD t false <;>
        cases gf2Dot (wordToBinVec M (slicePad (slicePad hBits (t * (M + 1)) (M + 1)) 0 M)) zVec <;>
        cases (slicePad hBits (t * (M + 1)) (M + 1)).getD M false <;> rfl
    have hHStep : slicePad (slicePad hBits (t * rowW) hW) rowW hW =
        slicePad hBits ((t + 1) * rowW) hW := by
      rw [slicePad_shift_of_le (by omega)]; congr 1; ring
    have hKmStep : slicePad (slicePad kMask t K) 1 K = slicePad kMask (t + 1) K := by
      rw [slicePad_shift_of_le (by omega)]
    have hEval : stepP.eval n buf = stAt (t + 1) := by
      change (PolyProg.bitAnd accE (PolyProg.bitOr (.bitNot actBit)
          (.bitNot (PolyProg.bitXor dotB bBit)))).eval n buf ++
        (slicePad (hE.eval n buf) (rowWE.eval n) (hWE.eval n) ++
          slicePad (kmE.eval n buf) 1 (KE.eval n)) = stAt (t + 1)
      rw [hBitComb, hHE, hKmE]
      simp only [PolyExpr.eval, rowWE, hWE]
      rw [show M + 1 = rowW from rfl, show K * rowW = hW from rfl, show KE.eval n = K from rfl,
        hHStep, hKmStep]
      simp [stAt]
    have hSelf := slicePad_self (stAt (t + 1))
    rw [hStLen] at hSelf; rw [hEval, hSelf]
  have hLoop : ∀ rem t, t + rem ≤ K →
      forRangeAux (stepP.eval n) (hBits ++ kMask ++ z) 0 (1 + hW + K) rem t (stAt t) =
        stAt (t + rem) := by
    intro rem
    induction rem with
    | zero => intro t _; rfl
    | succ rem ih =>
      intro t htk
      simp only [forRangeAux, natToBits, List.append_nil]
      rw [hStep t (by omega), ih (t + 1) (by omega)]
      congr 1; omega
  have hInit : [true] ++ (slicePad (hBits ++ kMask ++ z) 0 hW ++ slicePad (hBits ++ kMask ++ z) hW K) =
      stAt 0 := by
    have h1 : slicePad (hBits ++ kMask ++ z) 0 hW = slicePad hBits 0 hW := by
      rw [List.append_assoc, slicePad_left_eq hh]
      have hSelf := slicePad_self hBits; rw [hh] at hSelf; exact hSelf.symm
    have h2 : slicePad (hBits ++ kMask ++ z) hW K = slicePad kMask 0 K := by
      rw [slicePad_mid hh hk]
      have hSelf := slicePad_self kMask; rw [hk] at hSelf; exact hSelf.symm
    simp only [stAt, accAt, List.range_zero, List.all_nil, Nat.zero_mul]
    rw [h1, h2, List.append_assoc]
  simp only [hashRowsZeroProg, PolyProg.eval, PolyExpr.eval]
  change slicePad (forRangeAux (stepP.eval n) (hBits ++ kMask ++ z) 0
      ([true] ++ (slicePad (hBits ++ kMask ++ z) 0 hW ++ slicePad (hBits ++ kMask ++ z) hW K)).length
      K 0 ([true] ++ (slicePad (hBits ++ kMask ++ z) 0 hW ++ slicePad (hBits ++ kMask ++ z) hW K))) 0 1 = _
  rw [hInit, hStLen 0, hLoop K 0 (by omega), Nat.zero_add]
  simp only [stAt, slicePad, List.range_one, List.map_cons, List.map_nil, Nat.zero_add,
    List.cons_append, List.nil_append, List.getD_cons_zero, List.cons.injEq, and_true]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [accAt, List.all_eq_true, List.mem_range, okAt, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq, hashRowsZero]
  constructor
  · intro h r hr
    rcases h r.1 r.2 with hF | hEq
    · rw [hr] at hF; cases hF
    · exact hEq
  · intro h r hr
    cases hk0 : kMask.getD r false
    · left; rfl
    · right; exact h ⟨r, hr⟩ hk0

/-- Self-reducibility violation predicate at input `φ` for packed majority circuits `zs`. -/
def violatesSelfRed (spec : SelfRedSpec) (S : PolyBound) (mE : PolyExpr) (n : Nat) (zs : Word)
    (φ : BinVec (spec.inLen.eval n)) : Bool :=
  let N := spec.inLen.eval n
  let Sn := S.eval N
  let m := mE.eval n
  let f := decodeMajEval N Sn m zs
  if spec.isBaseProg.acceptsAt n (List.ofFn φ) then
    f φ != spec.baseEvalProg.acceptsAt n (List.ofFn φ)
  else
    f φ != (f (wordToBinVec N (spec.child0Prog.eval n (List.ofFn φ))) ||
            f (wordToBinVec N (spec.child1Prog.eval n (List.ofFn φ))))

/-- No violation exists iff `decodeMajEval` satisfies `spec.Consistent`. -/
theorem not_exists_violatesSelfRed_iff (spec : SelfRedSpec) (S : PolyBound) (mE : PolyExpr)
    (n : Nat) (zs : Word) :
    (¬ ∃ φ : BinVec (spec.inLen.eval n), violatesSelfRed spec S mE n zs φ = true) ↔
      spec.Consistent n (decodeMajEval (spec.inLen.eval n) (S.eval (spec.inLen.eval n)) (mE.eval n) zs) := by
  simp only [not_exists, violatesSelfRed, SelfRedSpec.Consistent]
  constructor
  · intro h φ
    have hφ := h φ
    cases hb : spec.isBaseProg.acceptsAt n (List.ofFn φ) <;> simp [hb] at hφ ⊢ <;> exact hφ
  · intro h φ
    have hφ := h φ
    cases hb : spec.isBaseProg.acceptsAt n (List.ofFn φ) <;> simp [hb] at hφ ⊢ <;> exact hφ

/-- `PolyProg` evaluating `violatesSelfRed spec S mE` on `zs (t * cLen) ++ φ (NE)`. -/
def violatesSelfRedProg (spec : SelfRedSpec) (S : PolyBound) (mE : PolyExpr) : PolyProg :=
  let NE := spec.inLen
  let SE := S.toPolyExpr.subst NE
  let tE := PolyExpr.add (.mul (.const 2) mE) (.const 1)
  let majW := PolyExpr.mul tE (circuitCodeLenExpr NE SE)
  let zsE := PolyProg.slice (.const 0) majW
  let phiE := PolyProg.slice majW NE
  let fPhi := PolyProg.comp (.concat zsE phiE) (evalMajCircuitsProg NE SE mE)
  let isBase := PolyProg.comp phiE spec.isBaseProg
  let baseB := PolyProg.comp phiE spec.baseEvalProg
  let c0 := PolyProg.comp phiE spec.child0Prog
  let c1 := PolyProg.comp phiE spec.child1Prog
  let f0 := PolyProg.comp (.concat zsE c0) (evalMajCircuitsProg NE SE mE)
  let f1 := PolyProg.comp (.concat zsE c1) (evalMajCircuitsProg NE SE mE)
  let baseExp := PolyProg.comp baseB (.slice (.const 0) (.const 1))
  let stepExp := PolyProg.bitOr f0 f1
  .mux isBase (PolyProg.bitXor fPhi baseExp) (PolyProg.bitXor fPhi stepExp)

/-- `violatesSelfRedProg` evaluates identically to `[violatesSelfRed spec S mE n zs φ]`. -/
theorem violatesSelfRedProg_eval (spec : SelfRedSpec) (S : PolyBound) (mE : PolyExpr) (n : Nat)
    (zs : Word) (φ : BinVec (spec.inLen.eval n))
    (hzs : zs.length = (2 * mE.eval n + 1) * circuitCodeLen (spec.inLen.eval n) (S.eval (spec.inLen.eval n))) :
    (violatesSelfRedProg spec S mE).eval n (zs ++ List.ofFn φ) =
      [violatesSelfRed spec S mE n zs φ] := by
  let N := spec.inLen.eval n
  let Sn := S.eval N
  let m := mE.eval n
  let majW := (2 * m + 1) * circuitCodeLen N Sn
  have hS : (S.toPolyExpr.subst spec.inLen).eval n = Sn := by
    simp [Sn, N, PolyExpr.eval_subst, PolyBound.eval_toPolyExpr]
  have hZs : slicePad (zs ++ List.ofFn φ) 0 majW = zs := slicePad_left_eq hzs
  have hPhi : slicePad (zs ++ List.ofFn φ) majW N = List.ofFn φ := by
    have h1 := slicePad_append_right zs (List.ofFn φ)
    rw [hzs, List.length_ofFn] at h1; exact h1
  have hFphi : (evalMajCircuitsProg spec.inLen (S.toPolyExpr.subst spec.inLen) mE).eval n
      (zs ++ List.ofFn φ) = [decodeMajEval N Sn m zs φ] := by
    have h := evalMajCircuitsProg_eval_word spec.inLen (S.toPolyExpr.subst spec.inLen) mE n zs
      (List.ofFn φ) (by simpa [hS] using hzs) List.length_ofFn
    have hW : wordToBinVec N (List.ofFn φ) = φ := by
      funext i; simp only [wordToBinVec]
      rw [kw98p_getD_lt _ _ (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]
    simpa [hS, hW, N, Sn, m] using h
  have hC0L : (spec.child0Prog.eval n (List.ofFn φ)).length = N :=
    spec.child0_length n (List.ofFn φ) List.length_ofFn
  have hC1L : (spec.child1Prog.eval n (List.ofFn φ)).length = N :=
    spec.child1_length n (List.ofFn φ) List.length_ofFn
  have hF0 : (evalMajCircuitsProg spec.inLen (S.toPolyExpr.subst spec.inLen) mE).eval n
      (zs ++ spec.child0Prog.eval n (List.ofFn φ)) =
      [decodeMajEval N Sn m zs (wordToBinVec N (spec.child0Prog.eval n (List.ofFn φ)))] := by
    have h := evalMajCircuitsProg_eval_word spec.inLen (S.toPolyExpr.subst spec.inLen) mE n zs
      (spec.child0Prog.eval n (List.ofFn φ)) (by simpa [hS] using hzs) hC0L
    simpa [hS, N, Sn, m] using h
  have hF1 : (evalMajCircuitsProg spec.inLen (S.toPolyExpr.subst spec.inLen) mE).eval n
      (zs ++ spec.child1Prog.eval n (List.ofFn φ)) =
      [decodeMajEval N Sn m zs (wordToBinVec N (spec.child1Prog.eval n (List.ofFn φ)))] := by
    have h := evalMajCircuitsProg_eval_word spec.inLen (S.toPolyExpr.subst spec.inLen) mE n zs
      (spec.child1Prog.eval n (List.ofFn φ)) (by simpa [hS] using hzs) hC1L
    simpa [hS, N, Sn, m] using h
  have hBaseB : slicePad (spec.baseEvalProg.eval n (List.ofFn φ)) 0 1 =
      [spec.baseEvalProg.acceptsAt n (List.ofFn φ)] := by
    simp only [slicePad, List.range_one, List.map_cons, List.map_nil, Nat.zero_add,
      PolyProg.acceptsAt, List.cons.injEq, and_true]
    cases spec.baseEvalProg.eval n (List.ofFn φ) <;> rfl
  simp only [violatesSelfRedProg, violatesSelfRed, PolyProg.eval, PolyProg.bitXor, PolyProg.bitOr,
    PolyExpr.eval, circuitCodeLenExpr_eval, hS]
  change (if spec.isBaseProg.acceptsAt n (slicePad (zs ++ List.ofFn φ) majW N) = true then _ else _) = _
  rw [hZs, hPhi, hFphi, hF0, hF1, hBaseB]
  cases hb : spec.isBaseProg.acceptsAt n (List.ofFn φ)
  · simp only [Bool.false_eq_true, ↓reduceIte, binOpPad, List.length_singleton, List.range_one,
      List.map_cons, List.map_nil, List.getD_cons_zero, slicePad, Nat.zero_add, List.cons.injEq,
      and_true]
    cases decodeMajEval N Sn m zs φ <;>
      cases decodeMajEval N Sn m zs (wordToBinVec N (spec.child0Prog.eval n (List.ofFn φ))) <;>
      cases decodeMajEval N Sn m zs (wordToBinVec N (spec.child1Prog.eval n (List.ofFn φ))) <;> rfl
  · simp only [↓reduceIte, binOpPad, List.length_singleton, List.range_one, List.map_cons,
      List.map_nil, List.getD_cons_zero, List.cons.injEq, and_true]
    cases decodeMajEval N Sn m zs φ <;> cases spec.baseEvalProg.acceptsAt n (List.ofFn φ) <;> rfl

/-- Scale-expression bundle for the Köbler–Watanabe certified circuit learner. -/
structure KW98Params where
  -- Input bit-length `N(n)`.
  NE : PolyExpr
  -- Circuit size bound `S(N(n))`.
  SE : PolyExpr
  -- Majority parameter `m = N + M + 8`.
  mE : PolyExpr
  -- Majority sample count `t = 2 * m + 1`.
  tE : PolyExpr
  -- Encoded circuit length `M = circuitCodeLen N S`.
  ME : PolyExpr
  -- Outer halving rounds `R = 11 * (M + 1)`.
  RE : PolyExpr
  -- Number of hash scales `K = M + 1`.
  KE : PolyExpr
  -- Rejection-sampling exponent `q = 2 * M + N + 12`.
  qExpE : PolyExpr
  -- Hash trials per sample `6 * q`.
  qTriesE : PolyExpr
  -- Maximum sample-table entries `3 * R * K`.
  maxSE : PolyExpr
  -- Query body padding bound `qPadB`.
  qPadB : PolyBound

/-- Constructs the canonical `KW98Params` for `(spec, S)`. -/
def mkKW98Params (spec : SelfRedSpec) (S : PolyBound) : KW98Params :=
  let NE := spec.inLen
  let SE := S.toPolyExpr.subst NE
  let ME := circuitCodeLenExpr NE SE
  let mE := PolyExpr.add NE (.add ME (.const 8))
  let tE := PolyExpr.add (.mul (.const 2) mE) (.const 1)
  let RE := PolyExpr.mul (.const 11) (.add ME (.const 1))
  let KE := PolyExpr.add ME (.const 1)
  let qExpE := PolyExpr.add (.mul (.const 2) ME) (.add NE (.const 12))
  let qTriesE := PolyExpr.mul (.const 6) qExpE
  let maxSE := PolyExpr.mul (.const 3) (.mul RE KE)
  let tabW := PolyExpr.mul maxSE (.add NE (.const 2))
  let hashW := PolyExpr.mul KE (.add ME (.const 1))
  let majW := PolyExpr.mul tE ME
  let bodyE := PolyExpr.add (.add tabW (.add hashW (.add KE (.mul (.const 2) ME))))
    (.add majW (.mul (.const 2) NE))
  { NE, SE, mE, tE, ME, RE, KE, qExpE, qTriesE, maxSE, qPadB := bodyE.toPolyBound }

/-- Encoded query body length `n + qPadB.eval n`. -/
def kw98QueryBodyLen (P : KW98Params) (n : Nat) : Nat := n + P.qPadB.eval n

/-- `PolyExpr` for `kw98QueryBodyLen P`. -/
def kw98QueryBodyLenExpr (P : KW98Params) : PolyExpr := .add .varN P.qPadB.toPolyExpr

/-- `PolyExpr` for the full tagged oracle query length `2 + kw98QueryBodyLen P`. -/
def kw98QueryLenExpr (P : KW98Params) : PolyExpr := .add (.const 2) (kw98QueryBodyLenExpr P)

/-- Branch 0 of `kw98Oracle`: isolated-hash prefix existence over `H(tab)`. -/
def kw98ExistHashLang (spec : SelfRedSpec) (S : PolyBound) : Lang := fun q =>
  let P := mkKW98Params spec S
  match findSplit P.qPadB q.length with
  | none => false
  | some n =>
    let N := P.NE.eval n
    let Sn := P.SE.eval n
    let M := P.ME.eval n
    let K := P.KE.eval n
    let maxS := P.maxSE.eval n
    let tabW := maxS * (N + 2)
    let hW := K * (M + 1)
    let tab := slicePad q 0 tabW
    let hBits := slicePad q tabW hW
    let kMask := slicePad q (tabW + hW) K
    let pMask := slicePad q (tabW + hW + K) M
    let pVals := slicePad q (tabW + hW + K + M) M
    decide (∃ z : BinVec (circuitCodeLen N Sn),
      tableConsistent N Sn maxS tab z ∧
      hashRowsZero (circuitCodeLen N Sn) K hBits kMask z ∧
      prefixAgree (circuitCodeLen N Sn) pMask pVals z)

/-- Branch 1 of `kw98Oracle`: collision / non-uniqueness check over `H(tab)`. -/
def kw98DupHashLang (spec : SelfRedSpec) (S : PolyBound) : Lang := fun q =>
  let P := mkKW98Params spec S
  match findSplit P.qPadB q.length with
  | none => false
  | some n =>
    let N := P.NE.eval n
    let Sn := P.SE.eval n
    let M := P.ME.eval n
    let K := P.KE.eval n
    let maxS := P.maxSE.eval n
    let tabW := maxS * (N + 2)
    let hW := K * (M + 1)
    let tab := slicePad q 0 tabW
    let hBits := slicePad q tabW hW
    let kMask := slicePad q (tabW + hW) K
    let zTgt := slicePad q (tabW + hW + K) M
    decide (∃ z : BinVec (circuitCodeLen N Sn),
      z ≠ wordToBinVec (circuitCodeLen N Sn) zTgt ∧
      tableConsistent N Sn maxS tab z ∧
      hashRowsZero (circuitCodeLen N Sn) K hBits kMask z)

/-- Branch 2 of `kw98Oracle`: self-reducibility violation prefix existence. -/
def kw98CertBadLang (spec : SelfRedSpec) (S : PolyBound) : Lang := fun q =>
  let P := mkKW98Params spec S
  match findSplit P.qPadB q.length with
  | none => false
  | some n =>
    let N := P.NE.eval n
    let majW := P.tE.eval n * P.ME.eval n
    let zs := slicePad q 0 majW
    let pMask := slicePad q majW N
    let pVals := slicePad q (majW + N) N
    decide (∃ φ : BinVec (spec.inLen.eval n),
      prefixAgree (spec.inLen.eval n) pMask pVals φ ∧ violatesSelfRed spec S P.mE n zs φ = true)

/-- Branch 3 of `kw98Oracle`: direct `spec.lang` membership on the leading `N`-bit slice. -/
def kw98LangQuery (spec : SelfRedSpec) (S : PolyBound) : Lang := fun q =>
  let P := mkKW98Params spec S
  match findSplit P.qPadB q.length with
  | none => false
  | some n => spec.lang (slicePad q 0 (P.NE.eval n))

/-- Combined 4-branch `NP` oracle for the Köbler–Watanabe circuit learner. -/
def kw98Oracle (spec : SelfRedSpec) (S : PolyBound) : Lang :=
  taggedUnionLang 2 fun i =>
    match i.1 with
    | 0 => kw98ExistHashLang spec S
    | 1 => kw98DupHashLang spec S
    | 2 => kw98CertBadLang spec S
    | _ => kw98LangQuery spec S

/-- Helper proving `InNP` for any `onSplit`-guarded language whose body is decided by a `PolyProg`
consuming `q ++ witness`. -/
private theorem inNP_of_onSplit_body (padB : PolyBound) (wE : PolyExpr) (body : PolyProg)
    (L : Lang)
    (hSpec : ∀ (n : Nat) (q : Word), q.length = n + padB.eval n →
      (L q = true ↔ ∃ y : BinVec (wE.eval n), body.acceptsAt n (q ++ List.ofFn y) = true)) :
    (∀ q, findSplit padB q.length = none → L q = false) →
    InNP L := by
  intro hNone
  let wB := wE.toPolyBound
  let inner : PolyProg := .comp (.concat (.slice (.const 0) (.add .varN padB.toPolyExpr))
    (.slice (.add .varN padB.toPolyExpr) wE)) body
  let verif : PolyProg := .onSplit padB [wB] inner
  refine ⟨verif, wB, fun q => ?_⟩
  simp only [verif, PolyProg.acceptsAt, PolyProg.eval]
  cases hsp : findSplit padB q.length with
  | none =>
    simp [hNone q hsp]
  | some n =>
    have hqLen : q.length = n + padB.eval n := ((findSplit_eq_some_iff padB q.length n).mp hsp).symm
    have hnLe : n ≤ q.length := by omega
    have hwLe : wE.eval n ≤ wB.eval q.length :=
      le_trans (wE.eval_le_toPolyBound n) (wB.eval_mono hnLe)
    have hwNLe : wE.eval n ≤ wB.eval n := wE.eval_le_toPolyBound n
    have hRun : ∀ y : BinVec (wB.eval q.length),
        (inner.eval n (slicePad (q ++ List.ofFn y) 0 q.length ++
            unpackSplitBlocks n q.length [wB] q.length (q ++ List.ofFn y))).headD false =
          body.acceptsAt n (q ++ List.ofFn fun i : Fin (wE.eval n) => y ⟨i.1, lt_of_lt_of_le i.2 hwLe⟩) := by
      intro y
      let yT : BinVec (wE.eval n) := fun i => y ⟨i.1, lt_of_lt_of_le i.2 hwLe⟩
      have hHead : slicePad (q ++ List.ofFn y) 0 q.length = q := slicePad_append_left ..
      have hTail : unpackSplitBlocks n q.length [wB] q.length (q ++ List.ofFn y) =
          slicePad (List.ofFn y) 0 (wB.eval n) := by
        simp only [unpackSplitBlocks, List.append_nil]
        apply List.ext_getElem; · simp
        intro i hi _; have hi' : i < wB.eval n := by simpa using hi
        have hiy : i < (List.ofFn y).length := by
          simp; exact lt_of_lt_of_le hi' (wB.eval_mono hnLe)
        simp only [slicePad, List.getElem_map, List.getElem_range, Nat.zero_add]
        rw [kw98p_getD_lt _ _ (by simp only [List.length_append, List.length_ofFn] at hiy ⊢; omega),
          List.getElem_append_right (by omega), kw98p_getD_lt _ _ hiy]
        simp
      rw [hHead, hTail]
      have hS1 : slicePad (q ++ slicePad (List.ofFn y) 0 (wB.eval n)) 0 (n + padB.eval n) = q :=
        slicePad_left_eq hqLen
      have hS2 : slicePad (q ++ slicePad (List.ofFn y) 0 (wB.eval n)) (n + padB.eval n) (wE.eval n) =
          List.ofFn yT := by
        apply List.ext_getElem; · simp
        intro i hi _; have hi' : i < wE.eval n := by simpa using hi
        have hiy : i < (List.ofFn y).length := by simp; exact lt_of_lt_of_le hi' hwLe
        simp only [slicePad, List.getElem_map, List.getElem_range, List.getElem_ofFn, yT]
        rw [kw98p_getD_lt _ _ (by simp [hqLen]; omega), List.getElem_append_right (by omega)]
        have hsub : n + padB.eval n + i - q.length = i := by omega
        simp only [hsub, List.getElem_map, List.getElem_range, Nat.zero_add]
        rw [kw98p_getD_lt (List.ofFn y) false hiy, List.getElem_ofFn]
      simp only [inner, PolyProg.eval, PolyProg.acceptsAt, PolyExpr.eval, PolyBound.eval_toPolyExpr,
        hS1, hS2]
      rfl
    rw [hSpec n q hqLen]
    simp only [List.headD_cons]
    constructor
    · rintro ⟨y, hy⟩
      let yF : BinVec (wB.eval q.length) := fun i => if h : i.1 < wE.eval n then y ⟨i.1, h⟩ else false
      refine ⟨yF, ?_⟩
      rw [hRun yF]
      have hEq : (fun i : Fin (wE.eval n) => yF ⟨i.1, lt_of_lt_of_le i.2 hwLe⟩) = y := by
        funext i; simp [yF, i.2]
      rwa [hEq]
    · rintro ⟨y, hy⟩
      rw [hRun y] at hy
      exact ⟨fun i => y ⟨i.1, lt_of_lt_of_le i.2 hwLe⟩, hy⟩

/-- Every `kw98Oracle spec S` belongs to `InNP`. -/
theorem kw98Oracle_inNP (spec : SelfRedSpec) (S : PolyBound) : InNP (kw98Oracle spec S) := by
  let P := mkKW98Params spec S
  have hPadBound : ∀ n,
      (P.maxSE.eval n * (P.NE.eval n + 2) + P.KE.eval n * (P.ME.eval n + 1) + P.KE.eval n +
        2 * P.ME.eval n) + (P.tE.eval n * P.ME.eval n + 2 * P.NE.eval n) ≤ P.qPadB.eval n := by
    intro n
    let bodyE := PolyExpr.add
      (.add (.mul P.maxSE (.add P.NE (.const 2)))
        (.add (.mul P.KE (.add P.ME (.const 1))) (.add P.KE (.mul (.const 2) P.ME))))
      (.add (.mul P.tE P.ME) (.mul (.const 2) P.NE))
    have h := bodyE.eval_le_toPolyBound n
    simpa [P, mkKW98Params, bodyE, PolyExpr.eval, Nat.add_assoc] using h
  have hSubQ : ∀ (n : Nat) (q : Word) (off len : Nat), q.length = n + P.qPadB.eval n →
      off + len ≤ P.qPadB.eval n → ∀ extra : Word,
      slicePad (q ++ extra) off len = slicePad q off len := by
    intro n q off len hq hol extra
    apply List.ext_getElem; · simp
    intro i hi _; have hi' : i < len := by simpa using hi
    simp only [slicePad, List.getElem_map, List.getElem_range]
    rw [kw98p_getD_lt _ _ (by simp [hq]; omega), List.getElem_append_left (by omega),
      kw98p_getD_lt _ _ (by omega)]
  have hWordVec : ∀ (m : Nat) (z : BinVec m), wordToBinVec m (List.ofFn z) = z := by
    intro m z; funext i; simp only [wordToBinVec]; rw [kw98p_getD_lt _ _ (by simp [i.2]), List.getElem_ofFn]
  have hAnd1 : ∀ (a b : Bool), (binOpPad (· && ·) [a] [b]) = [a && b] := fun a b => by
    simp [binOpPad]
  have hB0 : InNP (kw98ExistHashLang spec S) := by
    let tabW := PolyExpr.mul P.maxSE (.add P.NE (.const 2))
    let hW := PolyExpr.mul P.KE (.add P.ME (.const 1))
    let qLen := kw98QueryBodyLenExpr P
    let tabE := PolyProg.slice (.const 0) tabW
    let hE := PolyProg.slice tabW hW
    let kmE := PolyProg.slice (.add tabW hW) P.KE
    let pmE := PolyProg.slice (.add (.add tabW hW) P.KE) P.ME
    let pvE := PolyProg.slice (.add (.add (.add tabW hW) P.KE) P.ME) P.ME
    let zE := PolyProg.slice qLen P.ME
    let b1 := PolyProg.comp (.concat tabE zE) (tableConsistentProg P.NE P.SE P.maxSE)
    let b2 := PolyProg.comp (.concat (.concat hE kmE) zE) (hashRowsZeroProg P.ME P.KE)
    let b3 := PolyProg.comp (.concat (.concat pmE pvE) zE) (prefixAgreeProg P.ME)
    let body := PolyProg.bitAnd b1 (.bitAnd b2 b3)
    refine inNP_of_onSplit_body P.qPadB P.ME body (kw98ExistHashLang spec S) (fun n q hq => ?_)
      (fun q hsp => by simp [kw98ExistHashLang, P, hsp])
    have hsp : findSplit P.qPadB q.length = some n :=
      (findSplit_eq_some_iff P.qPadB q.length n).mpr hq.symm
    change (match findSplit P.qPadB q.length with | none => false | some n => _) = true ↔ _
    rw [hsp, decide_eq_true_eq]
    have hPB := hPadBound n
    have hME : P.ME.eval n = circuitCodeLen (P.NE.eval n) (P.SE.eval n) := circuitCodeLenExpr_eval ..
    have hBodyAt : ∀ z : BinVec (P.ME.eval n),
        let zC : BinVec (circuitCodeLen (P.NE.eval n) (P.SE.eval n)) := fun i => z (Fin.cast hME.symm i)
        body.acceptsAt n (q ++ List.ofFn z) = true ↔
          tableConsistent (P.NE.eval n) (P.SE.eval n) (P.maxSE.eval n)
            (slicePad q 0 (P.maxSE.eval n * (P.NE.eval n + 2))) zC ∧
          hashRowsZero (circuitCodeLen (P.NE.eval n) (P.SE.eval n)) (P.KE.eval n)
            (slicePad q (P.maxSE.eval n * (P.NE.eval n + 2)) (P.KE.eval n * (P.ME.eval n + 1)))
            (slicePad q (P.maxSE.eval n * (P.NE.eval n + 2) + P.KE.eval n * (P.ME.eval n + 1)) (P.KE.eval n)) zC ∧
          prefixAgree (circuitCodeLen (P.NE.eval n) (P.SE.eval n))
            (slicePad q (P.maxSE.eval n * (P.NE.eval n + 2) + P.KE.eval n * (P.ME.eval n + 1) +
              P.KE.eval n) (P.ME.eval n))
            (slicePad q (P.maxSE.eval n * (P.NE.eval n + 2) + P.KE.eval n * (P.ME.eval n + 1) +
              P.KE.eval n + P.ME.eval n) (P.ME.eval n)) zC := by
      intro z zC
      have hListEq : List.ofFn zC = List.ofFn z := by
        apply List.ext_getElem; · simp [hME]
        intro i hi _; simp [zC]
      have hSz : slicePad (q ++ List.ofFn z) (n + P.qPadB.eval n) (P.ME.eval n) = List.ofFn z := by
        have h := slicePad_append_right q (List.ofFn z); simpa [hq] using h
      have h1 := hSubQ n q 0 (P.maxSE.eval n * (P.NE.eval n + 2)) hq (by omega) (List.ofFn z)
      have h2 := hSubQ n q (P.maxSE.eval n * (P.NE.eval n + 2))
        (P.KE.eval n * (P.ME.eval n + 1)) hq (by omega) (List.ofFn z)
      have h3 := hSubQ n q (P.maxSE.eval n * (P.NE.eval n + 2) + P.KE.eval n * (P.ME.eval n + 1))
        (P.KE.eval n) hq (by omega) (List.ofFn z)
      have h4 := hSubQ n q (P.maxSE.eval n * (P.NE.eval n + 2) + P.KE.eval n * (P.ME.eval n + 1) +
        P.KE.eval n) (P.ME.eval n) hq (by omega) (List.ofFn z)
      have h5 := hSubQ n q (P.maxSE.eval n * (P.NE.eval n + 2) + P.KE.eval n * (P.ME.eval n + 1) +
        P.KE.eval n + P.ME.eval n) (P.ME.eval n) hq (by omega) (List.ofFn z)
      have hE1 : b1.eval n (q ++ List.ofFn z) =
          [decide (tableConsistent (P.NE.eval n) (P.SE.eval n) (P.maxSE.eval n)
            (slicePad q 0 (P.maxSE.eval n * (P.NE.eval n + 2))) zC)] := by
        simp only [b1, tabE, zE, tabW, qLen, kw98QueryBodyLenExpr, PolyProg.eval, PolyExpr.eval,
          PolyBound.eval_toPolyExpr, h1, hSz]
        rw [← hListEq, tableConsistentProg_eval P.NE P.SE P.maxSE n _ _ (slicePad_length ..) List.length_ofFn, hWordVec]
      have hE2 : b2.eval n (q ++ List.ofFn z) =
          [decide (hashRowsZero (circuitCodeLen (P.NE.eval n) (P.SE.eval n)) (P.KE.eval n)
            (slicePad q (P.maxSE.eval n * (P.NE.eval n + 2)) (P.KE.eval n * (P.ME.eval n + 1)))
            (slicePad q (P.maxSE.eval n * (P.NE.eval n + 2) + P.KE.eval n * (P.ME.eval n + 1)) (P.KE.eval n)) zC)] := by
        simp only [b2, hE, kmE, zE, tabW, hW, qLen, kw98QueryBodyLenExpr, PolyProg.eval,
          PolyExpr.eval, PolyBound.eval_toPolyExpr, h2, h3, hSz]
        rw [hashRowsZeroProg_eval P.ME P.KE n _ _ _ (slicePad_length ..) (slicePad_length ..)
          List.length_ofFn, hWordVec]
        dsimp only [zC]; generalize hA : P.ME.eval n = a at hME z ⊢; subst hME; rfl
      have hE3 : b3.eval n (q ++ List.ofFn z) =
          [decide (prefixAgree (circuitCodeLen (P.NE.eval n) (P.SE.eval n))
            (slicePad q (P.maxSE.eval n * (P.NE.eval n + 2) + P.KE.eval n * (P.ME.eval n + 1) +
              P.KE.eval n) (P.ME.eval n))
            (slicePad q (P.maxSE.eval n * (P.NE.eval n + 2) + P.KE.eval n * (P.ME.eval n + 1) +
              P.KE.eval n + P.ME.eval n) (P.ME.eval n)) zC)] := by
        simp only [b3, pmE, pvE, zE, tabW, hW, qLen, kw98QueryBodyLenExpr, PolyProg.eval,
          PolyExpr.eval, PolyBound.eval_toPolyExpr, h4, h5, hSz]
        rw [prefixAgreeProg_eval P.ME n _ _ _ (slicePad_length ..) (slicePad_length ..) List.length_ofFn, hWordVec]
        dsimp only [zC]; generalize hA : P.ME.eval n = a at hME z ⊢; subst hME; rfl
      simp only [body, PolyProg.acceptsAt, PolyProg.eval, hE1, hE2, hE3, hAnd1, List.headD_cons,
        Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨zC, hz⟩
      refine ⟨fun i => zC (Fin.cast hME i), (hBodyAt _).mpr ?_⟩
      simpa using hz
    · rintro ⟨z, hz⟩
      exact ⟨fun i => z (Fin.cast hME.symm i), (hBodyAt z).mp hz⟩
  have hB1 : InNP (kw98DupHashLang spec S) := by
    let tabW := PolyExpr.mul P.maxSE (.add P.NE (.const 2))
    let hW := PolyExpr.mul P.KE (.add P.ME (.const 1))
    let qLen := kw98QueryBodyLenExpr P
    let tabE := PolyProg.slice (.const 0) tabW
    let hE := PolyProg.slice tabW hW
    let kmE := PolyProg.slice (.add tabW hW) P.KE
    let tgtE := PolyProg.slice (.add (.add tabW hW) P.KE) P.ME
    let zE := PolyProg.slice qLen P.ME
    let bNe := PolyProg.reduceOr (PolyProg.bitXor zE tgtE)
    let b1 := PolyProg.comp (.concat tabE zE) (tableConsistentProg P.NE P.SE P.maxSE)
    let b2 := PolyProg.comp (.concat (.concat hE kmE) zE) (hashRowsZeroProg P.ME P.KE)
    let body := PolyProg.bitAnd bNe (.bitAnd b1 b2)
    refine inNP_of_onSplit_body P.qPadB P.ME body (kw98DupHashLang spec S) (fun n q hq => ?_)
      (fun q hsp => by simp [kw98DupHashLang, P, hsp])
    have hsp : findSplit P.qPadB q.length = some n :=
      (findSplit_eq_some_iff P.qPadB q.length n).mpr hq.symm
    change (match findSplit P.qPadB q.length with | none => false | some n => _) = true ↔ _
    rw [hsp, decide_eq_true_eq]
    have hPB := hPadBound n
    have hME : P.ME.eval n = circuitCodeLen (P.NE.eval n) (P.SE.eval n) := circuitCodeLenExpr_eval ..
    have hBodyAt : ∀ z : BinVec (P.ME.eval n),
        let zC : BinVec (circuitCodeLen (P.NE.eval n) (P.SE.eval n)) := fun i => z (Fin.cast hME.symm i)
        body.acceptsAt n (q ++ List.ofFn z) = true ↔
          zC ≠ wordToBinVec (circuitCodeLen (P.NE.eval n) (P.SE.eval n))
            (slicePad q (P.maxSE.eval n * (P.NE.eval n + 2) + P.KE.eval n * (P.ME.eval n + 1) +
              P.KE.eval n) (P.ME.eval n)) ∧
          tableConsistent (P.NE.eval n) (P.SE.eval n) (P.maxSE.eval n)
            (slicePad q 0 (P.maxSE.eval n * (P.NE.eval n + 2))) zC ∧
          hashRowsZero (circuitCodeLen (P.NE.eval n) (P.SE.eval n)) (P.KE.eval n)
            (slicePad q (P.maxSE.eval n * (P.NE.eval n + 2)) (P.KE.eval n * (P.ME.eval n + 1)))
            (slicePad q (P.maxSE.eval n * (P.NE.eval n + 2) + P.KE.eval n * (P.ME.eval n + 1)) (P.KE.eval n)) zC := by
      intro z zC
      have hListEq : List.ofFn zC = List.ofFn z := by
        apply List.ext_getElem; · simp [hME]
        intro i hi _; simp [zC]
      have hSz : slicePad (q ++ List.ofFn z) (n + P.qPadB.eval n) (P.ME.eval n) = List.ofFn z := by
        have h := slicePad_append_right q (List.ofFn z); simpa [hq] using h
      have h1 := hSubQ n q 0 (P.maxSE.eval n * (P.NE.eval n + 2)) hq (by omega) (List.ofFn z)
      have h2 := hSubQ n q (P.maxSE.eval n * (P.NE.eval n + 2))
        (P.KE.eval n * (P.ME.eval n + 1)) hq (by omega) (List.ofFn z)
      have h3 := hSubQ n q (P.maxSE.eval n * (P.NE.eval n + 2) + P.KE.eval n * (P.ME.eval n + 1))
        (P.KE.eval n) hq (by omega) (List.ofFn z)
      have h4 := hSubQ n q (P.maxSE.eval n * (P.NE.eval n + 2) + P.KE.eval n * (P.ME.eval n + 1) +
        P.KE.eval n) (P.ME.eval n) hq (by omega) (List.ofFn z)
      set tgt := slicePad q (P.maxSE.eval n * (P.NE.eval n + 2) +
        P.KE.eval n * (P.ME.eval n + 1) + P.KE.eval n) (P.ME.eval n)
      have hENe : bNe.eval n (q ++ List.ofFn z) =
          [decide (zC ≠ wordToBinVec (circuitCodeLen (P.NE.eval n) (P.SE.eval n)) tgt)] := by
        simp only [bNe, tgtE, zE, tabW, hW, qLen, kw98QueryBodyLenExpr, PolyProg.eval,
          PolyProg.reduceOr, PolyProg.bitXor, PolyProg.bitOr, PolyExpr.eval,
          PolyBound.eval_toPolyExpr, h4, hSz, List.map_cons, List.map_nil, List.cons.injEq, and_true]
        set xv := binOpPad (· && ·)
          ((binOpPad (· && ·) ((List.ofFn z).map (! ·)) (tgt.map (! ·))).map (! ·))
          ((binOpPad (· && ·) (List.ofFn z) tgt).map (! ·))
        have hXL : xv.length = P.ME.eval n := by simp [xv, binOpPad]
        have hXAt : ∀ j : Fin (P.ME.eval n), xv[j.1]'(by omega) = (z j != tgt.getD j.1 false) := by
          intro j; simp only [xv]
          rw [binOpPad_getElem,
            kw98p_getD_lt _ false (by simp [binOpPad, j.2]),
            kw98p_getD_lt _ false (by simp [binOpPad, j.2]),
            List.getElem_map, List.getElem_map, binOpPad_getElem, binOpPad_getElem,
            kw98p_getD_lt ((List.ofFn z).map (! ·)) false (by simp [j.2]),
            kw98p_getD_lt (tgt.map (! ·)) false (by simp [tgt, j.2]),
            List.getElem_map, List.getElem_map, List.getElem_ofFn,
            kw98p_getD_lt (List.ofFn z) false (by simp [j.2]), List.getElem_ofFn,
            ← kw98p_getD_lt tgt false (by simp [tgt, j.2])]
          cases z j <;> cases tgt.getD j.1 false <;> rfl
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq, Bool.not_eq_true', List.all_eq_false]
        constructor
        · rintro ⟨b, hbMem, hb⟩
          obtain ⟨a, haMem, rfl⟩ := List.mem_map.mp hbMem
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem haMem
          intro heq
          have h1 := congrFun heq ⟨j, by omega⟩
          have h2 := hXAt ⟨j, by omega⟩
          rw [h2] at hb
          simp only [zC, wordToBinVec, Fin.cast] at h1
          rw [h1] at hb; simp at hb
        · intro hne
          have hEx : ∃ j : Fin (P.ME.eval n), z j ≠ tgt.getD j.1 false := by
            by_contra hall; push Not at hall
            exact hne (funext fun i => hall (Fin.cast hME.symm i))
          obtain ⟨j, hj⟩ := hEx
          refine ⟨!(xv[j.1]'(by omega)), List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩, ?_⟩
          rw [hXAt j]; cases hz0 : z j <;> cases ht0 : tgt.getD j.1 false <;>
            rw [hz0, ht0] at hj <;> simp at hj ⊢
      have hE1 : b1.eval n (q ++ List.ofFn z) =
          [decide (tableConsistent (P.NE.eval n) (P.SE.eval n) (P.maxSE.eval n)
            (slicePad q 0 (P.maxSE.eval n * (P.NE.eval n + 2))) zC)] := by
        simp only [b1, tabE, zE, tabW, qLen, kw98QueryBodyLenExpr, PolyProg.eval, PolyExpr.eval,
          PolyBound.eval_toPolyExpr, h1, hSz]
        rw [← hListEq, tableConsistentProg_eval P.NE P.SE P.maxSE n _ _ (slicePad_length ..) List.length_ofFn, hWordVec]
      have hE2 : b2.eval n (q ++ List.ofFn z) =
          [decide (hashRowsZero (circuitCodeLen (P.NE.eval n) (P.SE.eval n)) (P.KE.eval n)
            (slicePad q (P.maxSE.eval n * (P.NE.eval n + 2)) (P.KE.eval n * (P.ME.eval n + 1)))
            (slicePad q (P.maxSE.eval n * (P.NE.eval n + 2) + P.KE.eval n * (P.ME.eval n + 1)) (P.KE.eval n)) zC)] := by
        simp only [b2, hE, kmE, zE, tabW, hW, qLen, kw98QueryBodyLenExpr, PolyProg.eval,
          PolyExpr.eval, PolyBound.eval_toPolyExpr, h2, h3, hSz]
        rw [hashRowsZeroProg_eval P.ME P.KE n _ _ _ (slicePad_length ..) (slicePad_length ..)
          List.length_ofFn, hWordVec]
        dsimp only [zC]; generalize hA : P.ME.eval n = a at hME z ⊢; subst hME; rfl
      simp only [body, PolyProg.acceptsAt, PolyProg.eval, hENe, hE1, hE2, hAnd1, List.headD_cons,
        Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨zC, hz⟩
      refine ⟨fun i => zC (Fin.cast hME i), (hBodyAt _).mpr ?_⟩
      simpa using hz
    · rintro ⟨z, hz⟩
      exact ⟨fun i => z (Fin.cast hME.symm i), (hBodyAt z).mp hz⟩
  have hB2 : InNP (kw98CertBadLang spec S) := by
    let majW := PolyExpr.mul P.tE P.ME
    let qLen := kw98QueryBodyLenExpr P
    let zsE := PolyProg.slice (.const 0) majW
    let pmE := PolyProg.slice majW P.NE
    let pvE := PolyProg.slice (.add majW P.NE) P.NE
    let phiE := PolyProg.slice qLen P.NE
    let b1 := PolyProg.comp (.concat (.concat pmE pvE) phiE) (prefixAgreeProg P.NE)
    let b2 := PolyProg.comp (.concat zsE phiE) (violatesSelfRedProg spec S P.mE)
    let body := PolyProg.bitAnd b1 b2
    refine inNP_of_onSplit_body P.qPadB P.NE body (kw98CertBadLang spec S) (fun n q hq => ?_)
      (fun q hsp => by simp [kw98CertBadLang, P, hsp])
    have hsp : findSplit P.qPadB q.length = some n :=
      (findSplit_eq_some_iff P.qPadB q.length n).mpr hq.symm
    change (match findSplit P.qPadB q.length with | none => false | some n => _) = true ↔ _
    rw [hsp, decide_eq_true_eq]
    have hPB := hPadBound n
    have hBodyAt : ∀ φ : BinVec (P.NE.eval n),
        body.acceptsAt n (q ++ List.ofFn φ) = true ↔
          prefixAgree (P.NE.eval n) (slicePad q (P.tE.eval n * P.ME.eval n) (P.NE.eval n))
            (slicePad q (P.tE.eval n * P.ME.eval n + P.NE.eval n) (P.NE.eval n)) φ ∧
          violatesSelfRed spec S P.mE n (slicePad q 0 (P.tE.eval n * P.ME.eval n)) φ = true := by
      intro φ
      have hSphi : slicePad (q ++ List.ofFn φ) (n + P.qPadB.eval n) (P.NE.eval n) = List.ofFn φ := by
        have h := slicePad_append_right q (List.ofFn φ); simpa [hq] using h
      have h1 := hSubQ n q 0 (P.tE.eval n * P.ME.eval n) hq (by omega) (List.ofFn φ)
      have h2 := hSubQ n q (P.tE.eval n * P.ME.eval n) (P.NE.eval n) hq (by omega) (List.ofFn φ)
      have h3 := hSubQ n q (P.tE.eval n * P.ME.eval n + P.NE.eval n) (P.NE.eval n) hq (by omega) (List.ofFn φ)
      have hE1 : b1.eval n (q ++ List.ofFn φ) =
          [decide (prefixAgree (P.NE.eval n) (slicePad q (P.tE.eval n * P.ME.eval n) (P.NE.eval n))
            (slicePad q (P.tE.eval n * P.ME.eval n + P.NE.eval n) (P.NE.eval n)) φ)] := by
        simp only [b1, pmE, pvE, phiE, majW, qLen, kw98QueryBodyLenExpr, PolyProg.eval,
          PolyExpr.eval, PolyBound.eval_toPolyExpr, h2, h3, hSphi]
        rw [prefixAgreeProg_eval P.NE n _ _ _ (slicePad_length ..) (slicePad_length ..) List.length_ofFn, hWordVec]
      have hE2 : b2.eval n (q ++ List.ofFn φ) =
          [violatesSelfRed spec S P.mE n (slicePad q 0 (P.tE.eval n * P.ME.eval n)) φ] := by
        simp only [b2, zsE, phiE, majW, qLen, kw98QueryBodyLenExpr, PolyProg.eval, PolyExpr.eval,
          PolyBound.eval_toPolyExpr, h1, hSphi]
        exact violatesSelfRedProg_eval spec S P.mE n _ φ (by
          simp only [slicePad_length, P, mkKW98Params, PolyExpr.eval, circuitCodeLenExpr_eval,
            PolyExpr.eval_subst, PolyBound.eval_toPolyExpr])
      simp only [body, PolyProg.acceptsAt, PolyProg.eval, hE1, hE2, hAnd1, List.headD_cons,
        Bool.and_eq_true, decide_eq_true_eq]
    exact exists_congr fun φ => (hBodyAt φ).symm
  have hB3 : InNP (kw98LangQuery spec S) := by
    rcases spec.lang_inNP with ⟨V, w, hV⟩
    let wE : PolyExpr := w.toPolyExpr.subst P.NE
    let qLen := kw98QueryBodyLenExpr P
    let body : PolyProg := .comp (.concat (.slice (.const 0) P.NE) (.slice qLen wE)) (.rescale P.NE V)
    refine inNP_of_onSplit_body P.qPadB wE body (kw98LangQuery spec S) (fun n q hq => ?_)
      (fun q hsp => by simp [kw98LangQuery, P, hsp])
    have hsp : findSplit P.qPadB q.length = some n :=
      (findSplit_eq_some_iff P.qPadB q.length n).mpr hq.symm
    change (match findSplit P.qPadB q.length with | none => false | some n => _) = true ↔ _
    rw [hsp, hV (slicePad q 0 (P.NE.eval n))]
    simp only [slicePad_length]
    have hPB := hPadBound n
    have hWE : wE.eval n = w.eval (slicePad q 0 (P.NE.eval n)).length := by
      simp [wE, PolyExpr.eval_subst, PolyBound.eval_toPolyExpr]
    have hBodyAt : ∀ y : BinVec (wE.eval n),
        body.acceptsAt n (q ++ List.ofFn y) =
          V.acceptsAt (P.NE.eval n) (slicePad q 0 (P.NE.eval n) ++ List.ofFn fun i => y (Fin.cast hWE.symm i)) := by
      intro y
      have h1 := hSubQ n q 0 (P.NE.eval n) hq (by omega) (List.ofFn y)
      have h2 : slicePad (q ++ List.ofFn y) (n + P.qPadB.eval n) (wE.eval n) = List.ofFn y := by
        have h := slicePad_append_right q (List.ofFn y); simpa [hq] using h
      have hL : List.ofFn y = List.ofFn (fun i => y (Fin.cast hWE.symm i)) := by
        apply List.ext_getElem; · simp [hWE]
        intro i hi _; simp
      simp only [body, qLen, kw98QueryBodyLenExpr, PolyProg.acceptsAt, PolyProg.eval,
        PolyExpr.eval, PolyBound.eval_toPolyExpr, h1, h2]
      rw [hL]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨fun i => y (Fin.cast hWE i), ?_⟩
      rw [hBodyAt]; simpa using hy
    · rintro ⟨y, hy⟩
      refine ⟨fun i => y (Fin.cast hWE.symm i), ?_⟩
      rw [hBodyAt] at hy; simpa using hy
  exact inNP_taggedUnionLang 2 _ fun i => by
    rcases i with ⟨k, hk⟩
    match k with
    | 0 => exact hB0
    | 1 => exact hB1
    | 2 => exact hB2
    | _ + 3 => exact hB3

/-! ### Part 2B: Compositional Learner Construction & Zero-Error Success Analysis -/

/-- Zero-query `OracleProg` evaluating a pure `PolyProg`. -/
def OracleProg.pure (qLen : PolyExpr) (p : PolyProg) : OracleProg :=
  { queryCount := .const 0, queryLen := qLen, stateLen := .const 0
    initProg := .constBits [], queryProg := .constBits [], stepProg := .constBits [], outProg := p }

/-- `OracleProg.pure` evaluates identically to `p.eval n xs`. -/
theorem OracleProg.pure_eval (qLen : PolyExpr) (p : PolyProg) (O : Lang) (n : Nat) (xs : Word) :
    (OracleProg.pure qLen p).eval O n xs = p.eval n xs := by
  simp [OracleProg.eval, OracleProg.pure, PolyExpr.eval, oracleLoopAux, slicePad]

/-- Single-query `OracleProg`: computes query `qProg` on `xs (inW)`, queries `O`, and runs `outP`
on `xs ++ [ans]`. -/
def OracleProg.singleQuery (inW qLen : PolyExpr) (qProg outP : PolyProg) : OracleProg :=
  { queryCount := .const 1, queryLen := qLen, stateLen := .const 1
    initProg := .constBits [false]
    queryProg := .comp (.slice (.const 0) inW) qProg
    stepProg := .slice (.add inW (.const 1)) (.const 1)
    outProg := .comp (.concat (.slice (.const 0) inW) (.slice inW (.const 1))) outP }

/-- Exact operational semantics of `OracleProg.singleQuery`. -/
theorem OracleProg.singleQuery_eval (inW qLen : PolyExpr) (qProg outP : PolyProg)
    (O : Lang) (n : Nat) (xs : Word) (hxs : xs.length = inW.eval n) :
    (OracleProg.singleQuery inW qLen qProg outP).eval O n xs =
      outP.eval n (xs ++ [O (slicePad (qProg.eval n xs) 0 (qLen.eval n))]) := by
  let a := O (slicePad (qProg.eval n xs) 0 (qLen.eval n))
  have hf1 : slicePad [false] 0 1 = [false] := slicePad_self [false]
  have ha1 : slicePad [a] 0 1 = [a] := slicePad_self [a]
  have h1 : slicePad (xs ++ [false]) 0 (inW.eval n) = xs := slicePad_left_eq hxs
  have h2 : slicePad (xs ++ [false] ++ [a]) (inW.eval n + 1) 1 = [a] := by
    have hL : (xs ++ [false]).length = inW.eval n + 1 := by simp [hxs]
    simpa [hL] using slicePad_append_right (xs ++ [false]) [a]
  have h3 : slicePad (xs ++ [a]) 0 (inW.eval n) = xs := slicePad_left_eq hxs
  have h4 : slicePad (xs ++ [a]) (inW.eval n) 1 = [a] := by
    simpa [hxs] using slicePad_append_right xs [a]
  simp only [OracleProg.eval, OracleProg.singleQuery, PolyExpr.eval, PolyProg.eval,
    oracleLoopAux, hf1, h1]
  change outP.eval n (slicePad (xs ++ slicePad (slicePad (xs ++ [false] ++ [a])
      (inW.eval n + 1) 1) 0 1) 0 (inW.eval n) ++
    slicePad (xs ++ slicePad (slicePad (xs ++ [false] ++ [a]) (inW.eval n + 1) 1) 0 1) (inW.eval n) 1) = _
  rw [h2, ha1, h3, h4]

/-- Pre-composes an `OracleProg` with an input transformation `p` (consuming `inW` bits). -/
def OracleProg.mapInput (p : PolyProg) (inW : PolyExpr) (M : OracleProg) : OracleProg :=
  let xE := PolyProg.comp (.slice (.const 0) inW) p
  let sE := PolyProg.slice inW M.stateLen
  let aE := PolyProg.slice (.add inW M.stateLen) (.const 1)
  { queryCount := M.queryCount, queryLen := M.queryLen, stateLen := M.stateLen
    initProg := .comp xE M.initProg
    queryProg := .comp (.concat xE sE) M.queryProg
    stepProg := .comp (.concat (.concat xE sE) aE) M.stepProg
    outProg := .comp (.concat xE sE) M.outProg }

/-- Exact operational semantics of `OracleProg.mapInput`. -/
theorem OracleProg.mapInput_eval (p : PolyProg) (inW : PolyExpr) (M : OracleProg)
    (O : Lang) (n : Nat) (xs : Word) (hxs : xs.length = inW.eval n) :
    (M.mapInput p inW).eval O n xs = M.eval O n (p.eval n xs) := by
  have hLoop : ∀ k s, s.length = M.stateLen.eval n →
      oracleLoopAux (M.mapInput p inW) O n xs k s = oracleLoopAux M O n (p.eval n xs) k s := by
    intro k
    induction k with
    | zero => intro s _; rfl
    | succ k ih =>
      intro s hs
      have h1 : slicePad (xs ++ s) 0 (inW.eval n) = xs := slicePad_left_eq hxs
      have h2 : slicePad (xs ++ s) (inW.eval n) (M.stateLen.eval n) = s := by
        simpa [hxs, hs] using slicePad_append_right xs s
      have h3 : ∀ b : Bool, slicePad (xs ++ s ++ [b]) 0 (inW.eval n) = xs := fun b => by
        rw [List.append_assoc]; exact slicePad_left_eq hxs
      have h4 : ∀ b : Bool, slicePad (xs ++ s ++ [b]) (inW.eval n) (M.stateLen.eval n) = s := fun b =>
        slicePad_mid hxs hs
      have h5 : ∀ b : Bool, slicePad (xs ++ s ++ [b]) (inW.eval n + M.stateLen.eval n) 1 = [b] := fun b => by
        have hL : (xs ++ s).length = inW.eval n + M.stateLen.eval n := by simp [hxs, hs]
        simpa [hL] using slicePad_append_right (xs ++ s) [b]
      simp only [oracleLoopAux, OracleProg.mapInput, PolyProg.eval, PolyExpr.eval, h1, h2, h3, h4, h5]
      exact ih _ (slicePad_length ..)
  have hInit : slicePad ((M.mapInput p inW).initProg.eval n xs) 0 (M.stateLen.eval n) =
      slicePad (M.initProg.eval n (p.eval n xs)) 0 (M.stateLen.eval n) := by
    simp only [OracleProg.mapInput, PolyProg.eval, PolyExpr.eval]
    have hSelf := slicePad_self xs; rw [hxs] at hSelf; rw [hSelf]
  simp only [OracleProg.eval]
  have hL := hLoop (M.queryCount.eval n) (slicePad (M.initProg.eval n (p.eval n xs)) 0 (M.stateLen.eval n))
    (slicePad_length ..)
  have hSfinLen := oracleLoopAux_length M O n (p.eval n xs) (M.queryCount.eval n)
    (slicePad (M.initProg.eval n (p.eval n xs)) 0 (M.stateLen.eval n)) (slicePad_length ..)
  change (M.mapInput p inW).outProg.eval n
    (xs ++ oracleLoopAux (M.mapInput p inW) O n xs (M.queryCount.eval n)
      (slicePad ((M.mapInput p inW).initProg.eval n xs) 0 (M.stateLen.eval n))) = _
  rw [hInit, hL]
  simp only [OracleProg.mapInput, PolyProg.eval, PolyExpr.eval]
  rw [slicePad_left_eq hxs]
  have hR := slicePad_append_right xs (oracleLoopAux M O n (p.eval n xs) (M.queryCount.eval n)
    (slicePad (M.initProg.eval n (p.eval n xs)) 0 (M.stateLen.eval n)))
  rw [hxs, hSfinLen] at hR; rw [hR]

/-- Post-composes an `OracleProg`'s output with a pure `PolyProg`. -/
def OracleProg.mapOutput (M : OracleProg) (post : PolyProg) : OracleProg :=
  { M with outProg := .comp M.outProg post }

/-- Exact operational semantics of `OracleProg.mapOutput`. -/
theorem OracleProg.mapOutput_eval (M : OracleProg) (post : PolyProg) (O : Lang) (n : Nat) (xs : Word) :
    (M.mapOutput post).eval O n xs = post.eval n (M.eval O n xs) := by
  have hLoop : ∀ k s, oracleLoopAux (M.mapOutput post) O n xs k s = oracleLoopAux M O n xs k s := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro s; exact ih _
  rw [OracleProg.eval, OracleProg.eval, hLoop]; rfl

/-- Generic bit-by-bit oracle prefix search recovering a `bitW`-bit witness whenever one exists.
Given `x (inW)` and a query builder `mkQuery` consuming `x (inW) ++ pMask (bitW) ++ pVals (bitW)`,
returns `pVals (bitW)`. -/
def prefixSearchOracle (inW qLen bitW : PolyExpr) (mkQuery : PolyProg) : OracleProg :=
  let stW := PolyExpr.mul (.const 3) bitW
  let xE := PolyProg.slice (.const 0) inW
  let pmE := PolyProg.slice inW bitW
  let pvE := PolyProg.slice (.add inW bitW) bitW
  let curE := PolyProg.slice (.add inW (.mul (.const 2) bitW)) bitW
  let nextMask := PolyProg.bitOr pmE curE
  let tryVals := PolyProg.bitOr pvE curE
  let qP := PolyProg.comp (.concat xE (.concat nextMask tryVals)) mkQuery
  let ansE := PolyProg.slice (.add inW stW) (.const 1)
  let nextVals := PolyProg.mux ansE tryVals pvE
  let nextCur := PolyProg.comp (.concat (.constBits [false]) curE) (.slice (.const 0) bitW)
  let body := OracleProg.singleQuery (.add inW stW) qLen qP
    (.concat nextMask (.concat nextVals nextCur))
  let initSt : PolyProg :=
    .concat (.comp (.constBits []) (.slice (.const 0) (.mul (.const 2) bitW)))
      (.comp (.constBits [true]) (.slice (.const 0) bitW))
  let rep := OracleProg.repeat inW bitW (.const 0) stW body
  (OracleProg.seq inW stW (OracleProg.pure qLen initSt) rep).mapOutput (.slice bitW bitW)

/-- Helper: bitwise OR of two equal-length words at index `j < W`. -/
theorem bitOr_eval_getD (p q : PolyProg) (n : Nat) (xs : Word) (W j : Nat)
    (hp : (p.eval n xs).length = W) (hq : (q.eval n xs).length = W) (hj : j < W) :
    ((PolyProg.bitOr p q).eval n xs).getD j false =
      ((p.eval n xs).getD j false || (q.eval n xs).getD j false) := by
  simp only [PolyProg.bitOr, PolyProg.eval]
  rw [kw98p_getD_lt _ _ (by simp [binOpPad, hp, hj]), List.getElem_map, binOpPad_getElem,
    kw98p_getD_lt _ _ (by simp [hp, hj]), kw98p_getD_lt _ _ (by simp [hq, hj]),
    List.getElem_map, List.getElem_map,
    ← kw98p_getD_lt (p.eval n xs) false (by omega),
    ← kw98p_getD_lt (q.eval n xs) false (by omega)]
  cases (p.eval n xs).getD j false <;> cases (q.eval n xs).getD j false <;> rfl

/-- Exact semantics of `prefixSearchOracle`: if the oracle decides `∃ w, prefixAgree W pMask pVals w ∧ P w`
and `∃ w, P w`, then the returned `W`-bit word decodes to a witness satisfying `P`. -/
theorem prefixSearchOracle_spec (inW qLen bitW : PolyExpr) (mkQuery : PolyProg)
    (O : Lang) (n : Nat) (x : Word) (hx : x.length = inW.eval n)
    (P : BinVec (bitW.eval n) → Prop)
    (hOracle : ∀ pm pv : Word, pm.length = bitW.eval n → pv.length = bitW.eval n →
      (O (slicePad (mkQuery.eval n (x ++ (pm ++ pv))) 0 (qLen.eval n)) = true ↔
        ∃ w : BinVec (bitW.eval n), prefixAgree (bitW.eval n) pm pv w ∧ P w)) :
    let out := (prefixSearchOracle inW qLen bitW mkQuery).eval O n x
    out.length = bitW.eval n ∧
    ((∃ w : BinVec (bitW.eval n), P w) → P (wordToBinVec (bitW.eval n) out)) := by
  let W := bitW.eval n
  let stW := PolyExpr.mul (.const 3) bitW
  let xE := PolyProg.slice (.const 0) inW
  let pmE := PolyProg.slice inW bitW
  let pvE := PolyProg.slice (.add inW bitW) bitW
  let curE := PolyProg.slice (.add inW (.mul (.const 2) bitW)) bitW
  let nextMask := PolyProg.bitOr pmE curE
  let tryVals := PolyProg.bitOr pvE curE
  let qP := PolyProg.comp (.concat xE (.concat nextMask tryVals)) mkQuery
  let ansE := PolyProg.slice (.add inW stW) (.const 1)
  let nextVals := PolyProg.mux ansE tryVals pvE
  let nextCur := PolyProg.comp (.concat (.constBits [false]) curE) (.slice (.const 0) bitW)
  let body := OracleProg.singleQuery (.add inW stW) qLen qP
    (.concat nextMask (.concat nextVals nextCur))
  let initSt : PolyProg :=
    .concat (.comp (.constBits []) (.slice (.const 0) (.mul (.const 2) bitW)))
      (.comp (.constBits [true]) (.slice (.const 0) bitW))
  let rep := OracleProg.repeat inW bitW (.const 0) stW body
  have hInitSt : slicePad (initSt.eval n x) 0 (stW.eval n) =
      (slicePad [] 0 W ++ slicePad [] 0 W) ++ slicePad [true] 0 W := by
    have hZero : slicePad [] 0 (2 * W) = slicePad [] 0 W ++ slicePad [] 0 W := by
      apply List.ext_getElem; · simp; omega
      intro i hi _
      by_cases hiW : i < W
      · rw [List.getElem_append_left (by simp [hiW])]; simp [slicePad]
      · rw [List.getElem_append_right (by simp; omega)]; simp [slicePad]
    have hLen : ((slicePad [] 0 W ++ slicePad [] 0 W) ++ slicePad [true] 0 W).length = stW.eval n := by
      simp [stW, PolyExpr.eval, W]; omega
    simp only [initSt, PolyProg.eval, PolyExpr.eval]
    rw [show 2 * bitW.eval n = 2 * W from rfl, hZero]
    have hS := slicePad_self ((slicePad [] 0 W ++ slicePad [] 0 W) ++ slicePad [true] 0 W)
    rw [hLen] at hS; exact hS
  have hEvalSeq : (prefixSearchOracle inW qLen bitW mkQuery).eval O n x =
      slicePad (repeatSpec body O n x 0 (3 * W) 0 W []
        ((slicePad [] 0 W ++ slicePad [] 0 W) ++ slicePad [true] 0 W)) W W := by
    rw [prefixSearchOracle, OracleProg.mapOutput_eval]
    simp only [PolyProg.eval]
    rw [OracleProg.seq_eval inW stW (OracleProg.pure qLen initSt) rep rfl O n x hx,
      OracleProg.pure_eval, hInitSt]
    have hRep := OracleProg.repeat_eval inW bitW (.const 0) stW body O n x []
      ((slicePad [] 0 W ++ slicePad [] 0 W) ++ slicePad [true] 0 W) hx (by simp [PolyExpr.eval])
      (by simp [stW, PolyExpr.eval, W]; omega)
    simp only [PolyExpr.eval, stW, List.append_nil, Nat.mul_zero] at hRep
    rw [hRep]
  refine ⟨by rw [hEvalSeq]; exact slicePad_length .., fun hEx => ?_⟩
  let GoodSt (k : Nat) (st : Word) : Prop :=
    ∃ pm pv cur : Word, st = pm ++ pv ++ cur ∧
      pm.length = W ∧ pv.length = W ∧ cur.length = W ∧
      (∀ j < W, pm.getD j false = decide (j < k)) ∧
      (∀ j < W, cur.getD j false = decide (j = k)) ∧
      (∀ j < W, k ≤ j → pv.getD j false = false) ∧
      (∃ w : BinVec W, prefixAgree W pm pv w ∧ P w)
  have hStep : ∀ k < W, ∀ st, GoodSt k st →
      GoodSt (k + 1) (slicePad (body.eval O n (x ++ [] ++ st)) 0 (3 * W)) := by
    intro k hk st ⟨pm, pv, cur, hstEq, hpm, hpv, hcur, hPmAt, hCurAt, hPvZero, hwEx⟩
    subst hstEq
    have hInLen : (x ++ (pm ++ pv ++ cur)).length = (PolyExpr.add inW stW).eval n := by
      simp [PolyExpr.eval, stW, hx, hpm, hpv, hcur, W]; omega
    have hX : ∀ tail : Word, slicePad (x ++ (pm ++ pv ++ cur) ++ tail) 0 (inW.eval n) = x := fun tail => by
      rw [List.append_assoc]; exact slicePad_left_eq hx
    have hPm : ∀ tail : Word, slicePad (x ++ (pm ++ pv ++ cur) ++ tail) (inW.eval n) W = pm := fun tail => by
      have hre : x ++ (pm ++ pv ++ cur) ++ tail = x ++ (pm ++ (pv ++ cur ++ tail)) := by
        simp [List.append_assoc]
      rw [hre]; exact slicePad_midR hx hpm
    have hPv : ∀ tail : Word, slicePad (x ++ (pm ++ pv ++ cur) ++ tail) (inW.eval n + W) W = pv := fun tail => by
      have h1 : (x ++ pm).length = inW.eval n + W := by simp [hx, hpm]
      have hre : x ++ (pm ++ pv ++ cur) ++ tail = (x ++ pm) ++ (pv ++ (cur ++ tail)) := by
        simp [List.append_assoc]
      rw [hre]; exact slicePad_midR h1 hpv
    have hCur : ∀ tail : Word, slicePad (x ++ (pm ++ pv ++ cur) ++ tail) (inW.eval n + 2 * W) W = cur := fun tail => by
      have h1 : (x ++ pm ++ pv).length = inW.eval n + 2 * W := by simp [hx, hpm, hpv]; omega
      have hre : x ++ (pm ++ pv ++ cur) ++ tail = (x ++ pm ++ pv) ++ (cur ++ tail) := by
        simp [List.append_assoc]
      rw [hre]; exact slicePad_midR h1 hcur
    have hPm0 : pmE.eval n (x ++ (pm ++ pv ++ cur)) = pm := by
      simpa [pmE, PolyProg.eval, PolyExpr.eval, W] using hPm []
    have hPv0 : pvE.eval n (x ++ (pm ++ pv ++ cur)) = pv := by
      simpa [pvE, PolyProg.eval, PolyExpr.eval, W] using hPv []
    have hCur0 : curE.eval n (x ++ (pm ++ pv ++ cur)) = cur := by
      simpa [curE, PolyProg.eval, PolyExpr.eval, W] using hCur []
    have hPm1 : ∀ a : Bool, pmE.eval n (x ++ (pm ++ pv ++ cur) ++ [a]) = pm := fun a => hPm [a]
    have hPv1 : ∀ a : Bool, pvE.eval n (x ++ (pm ++ pv ++ cur) ++ [a]) = pv := fun a => hPv [a]
    have hCur1 : ∀ a : Bool, curE.eval n (x ++ (pm ++ pv ++ cur) ++ [a]) = cur := fun a => hCur [a]
    set pm' := nextMask.eval n (x ++ (pm ++ pv ++ cur))
    set tryV := tryVals.eval n (x ++ (pm ++ pv ++ cur))
    have hPm'L : pm'.length = W := by
      simp only [pm', nextMask, PolyProg.bitOr, PolyProg.eval, hPm0, hCur0, List.length_map,
        binOpPad, List.length_range, hpm]
    have hTryVL : tryV.length = W := by
      simp only [tryV, tryVals, PolyProg.bitOr, PolyProg.eval, hPv0, hCur0, List.length_map,
        binOpPad, List.length_range, hpv]
    have hPm'At : ∀ j < W, pm'.getD j false = decide (j < k + 1) := by
      intro j hj
      have h1 := bitOr_eval_getD pmE curE n (x ++ (pm ++ pv ++ cur)) W j
        (by rw [hPm0]; exact hpm) (by rw [hCur0]; exact hcur) hj
      rw [hPm0, hCur0, hPmAt j hj, hCurAt j hj] at h1
      simpa [pm', nextMask, decide_eq_true_eq] using
        (h1.trans (by by_cases hlt : j < k <;> by_cases heq : j = k <;> simp_all <;> omega))
    have hTryVAt : ∀ j < W, tryV.getD j false = (pv.getD j false || decide (j = k)) := by
      intro j hj
      have h1 := bitOr_eval_getD pvE curE n (x ++ (pm ++ pv ++ cur)) W j
        (by rw [hPv0]; exact hpv) (by rw [hCur0]; exact hcur) hj
      rw [hPv0, hCur0, hCurAt j hj] at h1
      exact h1
    have hQ : qP.eval n (x ++ (pm ++ pv ++ cur)) = mkQuery.eval n (x ++ (pm' ++ tryV)) := by
      have hX0 : xE.eval n (x ++ (pm ++ pv ++ cur)) = x := by
        simpa [xE, PolyProg.eval, PolyExpr.eval] using hX []
      change mkQuery.eval n (xE.eval n (x ++ (pm ++ pv ++ cur)) ++ (pm' ++ tryV)) = _
      rw [hX0]
    let ans := O (slicePad (mkQuery.eval n (x ++ (pm' ++ tryV))) 0 (qLen.eval n))
    have hBodyEq : body.eval O n (x ++ [] ++ (pm ++ pv ++ cur)) =
        pm' ++ (if ans then tryV else pv) ++ slicePad ([false] ++ cur) 0 W := by
      rw [List.append_nil, OracleProg.singleQuery_eval (.add inW stW) qLen qP _ O n _ hInLen, hQ]
      have hAns : ansE.eval n (x ++ (pm ++ pv ++ cur) ++ [ans]) = [ans] := by
        have hR := slicePad_append_right (x ++ (pm ++ pv ++ cur)) [ans]
        rw [hInLen] at hR; exact hR
      have hNmEq : nextMask.eval n (x ++ (pm ++ pv ++ cur) ++ [ans]) = pm' := by
        simp only [pm', nextMask, PolyProg.bitOr, PolyProg.eval, hPm1 ans, hCur1 ans, hPm0, hCur0]
      have hTvEq : tryVals.eval n (x ++ (pm ++ pv ++ cur) ++ [ans]) = tryV := by
        simp only [tryV, tryVals, PolyProg.bitOr, PolyProg.eval, hPv1 ans, hCur1 ans, hPv0, hCur0]
      have hMuxEq : nextVals.eval n (x ++ (pm ++ pv ++ cur) ++ [ans]) = if ans then tryV else pv := by
        simp only [nextVals, PolyProg.eval, hAns, hTvEq, hPv1 ans, List.headD_cons]
        cases hA : ans
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hTryVL, ← hpv, slicePad_self]
        · simp only [↓reduceIte]
      have hCurEq : nextCur.eval n (x ++ (pm ++ pv ++ cur) ++ [ans]) = slicePad ([false] ++ cur) 0 W := by
        simp only [nextCur, PolyProg.eval, PolyExpr.eval, hCur1 ans]; rfl
      change nextMask.eval n (x ++ (pm ++ pv ++ cur) ++ [ans]) ++
        (nextVals.eval n (x ++ (pm ++ pv ++ cur) ++ [ans]) ++
          nextCur.eval n (x ++ (pm ++ pv ++ cur) ++ [ans])) = _
      rw [hNmEq, hMuxEq, hCurEq, List.append_assoc]
    set pv' := if ans then tryV else pv
    set cur' := slicePad ([false] ++ cur) 0 W
    have hPv'L : pv'.length = W := by cases hA : ans <;> simp [pv', hA, hTryVL, hpv]
    have hCur'L : cur'.length = W := slicePad_length ..
    have hSelf : slicePad (pm' ++ pv' ++ cur') 0 (3 * W) = pm' ++ pv' ++ cur' := by
      have hL : (pm' ++ pv' ++ cur').length = 3 * W := by simp [hPm'L, hPv'L, hCur'L]; omega
      have hS := slicePad_self (pm' ++ pv' ++ cur'); rw [hL] at hS; exact hS
    rw [hBodyEq, hSelf]
    refine ⟨pm', pv', cur', rfl, hPm'L, hPv'L, hCur'L, hPm'At, ?_, ?_, ?_⟩
    · intro j hj
      rw [kw98p_getD_lt _ _ (by simp [cur', hj])]
      simp only [cur', slicePad, List.getElem_map, List.getElem_range, Nat.zero_add]
      cases j with
      | zero => simp
      | succ j' =>
        simp only [Nat.succ.injEq]
        exact hCurAt j' (by omega)
    · intro j hj hkj
      cases hA : ans
      · simp only [pv', hA, Bool.false_eq_true, ↓reduceIte]; exact hPvZero j hj (by omega)
      · simp only [pv', hA, ↓reduceIte, hTryVAt j hj, hPvZero j hj (by omega)]
        simp [show j ≠ k by omega]
    · cases hA : ans
      · rcases hwEx with ⟨w, hwPre, hwP⟩
        refine ⟨w, ?_, hwP⟩
        intro j hj
        rw [hPm'At j.1 j.2, decide_eq_true_eq] at hj
        simp only [pv', hA, Bool.false_eq_true, ↓reduceIte]
        by_cases hjk : j.1 < k
        · exact hwPre j (by rw [hPmAt j.1 j.2]; simp [hjk])
        · have hEq : j.1 = k := by omega
          have hWfalse : w j = false := by
            by_contra hWt
            have hWt' : w j = true := by cases hw0 : w j <;> simp_all
            have hT : ans = true := (hOracle pm' tryV hPm'L hTryVL).mpr ⟨w, fun i hi => by
              rw [hPm'At i.1 i.2, decide_eq_true_eq] at hi
              rw [hTryVAt i.1 i.2]
              by_cases hik : i.1 < k
              · simp [show i.1 ≠ k by omega, hwPre i (by rw [hPmAt i.1 i.2]; simp [hik])]
              · have hiEq : i = j := Fin.ext (by omega)
                subst hiEq; simp [hEq, hWt'], hwP⟩
            rw [hA] at hT; cases hT
          rw [hWfalse, hPvZero j.1 j.2 (by omega)]
      · have hEx' := (hOracle pm' tryV hPm'L hTryVL).mp hA
        simpa [pv', hA] using hEx'
  have hInitGood : GoodSt 0 ((slicePad [] 0 W ++ slicePad [] 0 W) ++ slicePad [true] 0 W) := by
    refine ⟨slicePad [] 0 W, slicePad [] 0 W, slicePad [true] 0 W, rfl,
      slicePad_length .., slicePad_length .., slicePad_length .., ?_, ?_, ?_, ?_⟩
    · intro j hj; simp [slicePad, hj]
    · intro j hj
      rw [kw98p_getD_lt _ _ (by simp [hj])]
      simp only [slicePad, List.getElem_map, List.getElem_range, Nat.zero_add]
      cases j <;> simp
    · intro j hj _; simp [slicePad, hj]
    · rcases hEx with ⟨w, hwP⟩
      refine ⟨w, fun j hj => ?_, hwP⟩
      simp [slicePad] at hj
  have hLoop : ∀ rem k st, k + rem ≤ W → GoodSt k st →
      GoodSt (k + rem) (repeatSpec body O n x 0 (3 * W) 0 rem [] st) := by
    intro rem
    induction rem with
    | zero => intro k st _ hg; simpa [repeatSpec] using hg
    | succ rem ih =>
      intro k st hkr hg
      have h1 := hStep k (by omega) st hg
      have h2 := ih (k + 1) _ (by omega) h1
      simpa [repeatSpec, slicePad, Nat.add_assoc, Nat.add_comm 1 rem] using h2
  obtain ⟨pm, pv, cur, hEq, hpm, hpv, _, hPmAt, _, _, w, hwPre, hwP⟩ :=
    hLoop W 0 _ (by omega) hInitGood
  have hOutEq : (prefixSearchOracle inW qLen bitW mkQuery).eval O n x = pv := by
    rw [hEvalSeq, hEq]; exact slicePad_mid hpm hpv
  rw [hOutEq]
  have hWVec : wordToBinVec W pv = w := by
    funext j
    have h1 := hwPre j (by rw [hPmAt j.1 j.2]; simp [j.2])
    simpa [wordToBinVec] using h1.symm
  rw [hWVec]; exact hwP

/-- Evaluates `kw98Oracle spec S` on a tagged, zero-padded query `[b0, b1] ++ slicePad pay 0 (n + qPadB n)`. -/
theorem kw98Oracle_tag_eval (spec : SelfRedSpec) (S : PolyBound) (n : Nat) (b0 b1 : Bool) (pay : Word) :
    let P := mkKW98Params spec S
    let q := [b0, b1] ++ slicePad pay 0 (kw98QueryBodyLen P n)
    kw98Oracle spec S q =
      match b0, b1 with
      | false, false => kw98ExistHashLang spec S (slicePad pay 0 (kw98QueryBodyLen P n))
      | true, false => kw98DupHashLang spec S (slicePad pay 0 (kw98QueryBodyLen P n))
      | false, true => kw98CertBadLang spec S (slicePad pay 0 (kw98QueryBodyLen P n))
      | true, true => kw98LangQuery spec S (slicePad pay 0 (kw98QueryBodyLen P n)) := by
  intro P q
  have hLen : 2 ≤ q.length := by simp [q]
  have hTag : slicePad q 0 2 = [b0, b1] := by
    have h2 : ([b0, b1] : Word).length = 2 := rfl
    exact slicePad_left_eq h2
  have hDrop : q.drop 2 = slicePad pay 0 (kw98QueryBodyLen P n) := by simp [q]
  simp only [kw98Oracle, taggedUnionLang, hLen, ↓reduceIte, hTag, hDrop]
  cases b0 <;> cases b1 <;> simp [bitsToNat]

/-- Helper: `kw98Params` payload lengths fit inside `qPadB.eval n`. -/
theorem kw98_body_le_qPadB (spec : SelfRedSpec) (S : PolyBound) (n : Nat) :
    (mkKW98Params spec S).maxSE.eval n * ((mkKW98Params spec S).NE.eval n + 2) +
      (mkKW98Params spec S).KE.eval n * ((mkKW98Params spec S).ME.eval n + 1) +
      (mkKW98Params spec S).KE.eval n + 2 * (mkKW98Params spec S).ME.eval n +
      ((mkKW98Params spec S).tE.eval n * (mkKW98Params spec S).ME.eval n +
        2 * (mkKW98Params spec S).NE.eval n) ≤
      (mkKW98Params spec S).qPadB.eval n := by
  let P := mkKW98Params spec S
  have h := PolyExpr.eval_le_toPolyBound
    (PolyExpr.add (.add (.mul P.maxSE (.add P.NE (.const 2)))
      (.add (.mul P.KE (.add P.ME (.const 1))) (.add P.KE (.mul (.const 2) P.ME))))
      (.add (.mul P.tE P.ME) (.mul (.const 2) P.NE))) n
  simp only [PolyExpr.eval] at h
  change P.maxSE.eval n * (P.NE.eval n + 2) + P.KE.eval n * (P.ME.eval n + 1) +
    P.KE.eval n + 2 * P.ME.eval n + (P.tE.eval n * P.ME.eval n + 2 * P.NE.eval n) ≤ P.qPadB.eval n
  have hEq : P.qPadB = (PolyExpr.add (.add (.mul P.maxSE (.add P.NE (.const 2)))
      (.add (.mul P.KE (.add P.ME (.const 1))) (.add P.KE (.mul (.const 2) P.ME))))
      (.add (.mul P.tE P.ME) (.mul (.const 2) P.NE))).toPolyBound := rfl
  rw [hEq]; omega

/-- Helper: slicing a sub-range from a zero-padded payload recovers the original slice. -/
theorem kw98_slice_of_pad (L : Nat) (pay : Word) (off len : Nat) (hFit : off + len ≤ L) :
    slicePad (slicePad pay 0 L) off len = slicePad pay off len := by
  apply List.ext_getElem; · simp
  intro i hi _; have hi' : i < len := by simpa using hi
  simp only [slicePad, List.getElem_map, List.getElem_range]
  rw [kw98p_getD_lt _ _ (by simp; omega), List.getElem_map, List.getElem_range, Nat.zero_add]

/-- **Layer A (`kw98TryHashOracle`):** Given `tab (tabW) ++ kMask (KE) ++ hBits (hW)`, tests whether
`hBits` isolates a unique `z ∈ H(tab)` and outputs `[hit] ++ z (ME)`. -/
def kw98TryHashOracle (spec : SelfRedSpec) (S : PolyBound) : OracleProg :=
  let P := mkKW98Params spec S
  let tabW := PolyExpr.mul P.maxSE (.add P.NE (.const 2))
  let hW := PolyExpr.mul P.KE (.add P.ME (.const 1))
  let qBodyW := kw98QueryBodyLenExpr P
  let qLen := kw98QueryLenExpr P
  let inW := PolyExpr.add tabW (.add P.KE hW)
  let mkTag (b0 b1 : Bool) (pay : PolyProg) : PolyProg :=
    .concat (.constBits [b0, b1]) (.comp pay (.slice (.const 0) qBodyW))
  let tabE := PolyProg.slice (.const 0) tabW
  let kmE := PolyProg.slice tabW P.KE
  let hE := PolyProg.slice (.add tabW P.KE) hW
  let zZero := PolyProg.comp (.constBits []) (.slice (.const 0) (.mul (.const 2) P.ME))
  -- Step 1: check existence of a hash-zero witness in `H(tab)` via Tag 0.
  let mExist := OracleProg.singleQuery inW qLen
    (mkTag false false (.concat tabE (.concat hE (.concat kmE zZero))))
    (.slice inW (.const 1))
  -- Step 2: recover a hash-zero witness `z` bit-by-bit via `prefixSearchOracle` on Tag 0.
  let pmS := PolyProg.slice inW P.ME
  let pvS := PolyProg.slice (.add inW P.ME) P.ME
  let mRecCore := prefixSearchOracle inW qLen P.ME
    (mkTag false false (.concat tabE (.concat hE (.concat kmE (.concat pmS pvS)))))
  let mRec := mRecCore.mapInput (.slice (.const 0) inW) (.add inW (.const 1))
  -- Step 3: check uniqueness via Tag 1 (`kw98DupHashLang`) and output `[ex && !dup] ++ z`.
  let in3 := PolyExpr.add (.add inW (.const 1)) P.ME
  let exE := PolyProg.slice inW (.const 1)
  let zE := PolyProg.slice (.add inW (.const 1)) P.ME
  let dupE := PolyProg.slice in3 (.const 1)
  let mDup := OracleProg.singleQuery in3 qLen
    (mkTag true false (.concat tabE (.concat hE (.concat kmE zE))))
    (.concat (.bitAnd exE (.bitNot dupE)) zE)
  OracleProg.seq inW (.const 1) mExist (OracleProg.seq (.add inW (.const 1)) P.ME mRec mDup)

/-- Exact semantics of `kw98TryHashOracle`: on `tab ++ kMask ++ hBits` (where `kMask` is `1^k 0^{K-k}`),
returns `[true] ++ List.ofFn z*` iff `h = unpackHashSpec M k hBits` isolates `z*` in `H(tab)`, and
`[false] ++ _` otherwise. -/
theorem kw98TryHashOracle_eval (spec : SelfRedSpec) (S : PolyBound) (n k : Nat)
    (tab kMask hBits : Word)
    (hk : k ≤ (mkKW98Params spec S).KE.eval n)
    (htab : tab.length = (mkKW98Params spec S).maxSE.eval n * ((mkKW98Params spec S).NE.eval n + 2))
    (hkm : kMask.length = (mkKW98Params spec S).KE.eval n)
    (hh : hBits.length = (mkKW98Params spec S).KE.eval n * ((mkKW98Params spec S).ME.eval n + 1))
    (hMask : ∀ r < (mkKW98Params spec S).KE.eval n, kMask.getD r false = decide (r < k)) :
    let P := mkKW98Params spec S
    let N := P.NE.eval n
    let Sn := P.SE.eval n
    let M := circuitCodeLen N Sn
    let H : Finset (BinVec M) := Finset.univ.filter fun z => tableConsistent N Sn (P.maxSE.eval n) tab z
    let hSpec := unpackHashSpec M k hBits
    let out := (kw98TryHashOracle spec S).eval (kw98Oracle spec S) n (tab ++ kMask ++ hBits)
    out.length = 1 + P.ME.eval n ∧
    (out.headD false = true ↔ HasUniqueHit hSpec H) ∧
    (out.headD false = true →
      ∃ z : BinVec M, Isolates hSpec H z ∧ slicePad out 1 (P.ME.eval n) = List.ofFn z) := by
  intro P N Sn M H hSpec
  have hME : P.ME.eval n = M := circuitCodeLenExpr_eval ..
  have hPB : P.maxSE.eval n * (P.NE.eval n + 2) + P.KE.eval n * (P.ME.eval n + 1) +
      P.KE.eval n + 2 * P.ME.eval n + (P.tE.eval n * P.ME.eval n + 2 * P.NE.eval n) ≤ P.qPadB.eval n :=
    kw98_body_le_qPadB spec S n
  let tabW := PolyExpr.mul P.maxSE (.add P.NE (.const 2))
  let hW := PolyExpr.mul P.KE (.add P.ME (.const 1))
  let qBodyW := kw98QueryBodyLenExpr P
  let qLen := kw98QueryLenExpr P
  let inW := PolyExpr.add tabW (.add P.KE hW)
  let xs := tab ++ kMask ++ hBits
  have htab' : tab.length = tabW.eval n := htab
  have hkm' : kMask.length = P.KE.eval n := hkm
  have hh' : hBits.length = hW.eval n := hh
  have hxsL : xs.length = inW.eval n := by
    simp only [xs, inW, PolyExpr.eval, List.length_append]
    rw [htab', hkm', hh']; omega
  -- Helper: evaluate Tag 0 query on `tab ++ hBits ++ kMask ++ pm ++ pv`
  have hTag0 : ∀ pm pv : Word, pm.length = P.ME.eval n → pv.length = P.ME.eval n →
      (kw98Oracle spec S (slicePad ([false, false] ++
        slicePad (tab ++ (hBits ++ (kMask ++ (pm ++ pv)))) 0 (n + P.qPadB.eval n)) 0
        (2 + (n + P.qPadB.eval n))) = true ↔
        ∃ z : BinVec M, z ∈ H ∧ hashZero hSpec z ∧ prefixAgree M pm pv z) := by
    intro pm pv hpm hpv
    set pay := tab ++ (hBits ++ (kMask ++ (pm ++ pv)))
    have hL : ([false, false] ++ slicePad pay 0 (n + P.qPadB.eval n)).length =
        2 + (n + P.qPadB.eval n) := by simp; omega
    have hSelf := slicePad_self ([false, false] ++ slicePad pay 0 (n + P.qPadB.eval n))
    rw [hL] at hSelf; rw [hSelf]
    have hEv := kw98Oracle_tag_eval spec S n false false pay
    dsimp only [kw98QueryBodyLen] at hEv; rw [hEv]
    have hBodyL : (slicePad pay 0 (n + P.qPadB.eval n)).length = n + P.qPadB.eval n := slicePad_length ..
    have hsp : findSplit P.qPadB (slicePad pay 0 (n + P.qPadB.eval n)).length = some n :=
      (findSplit_eq_some_iff P.qPadB _ n).mpr hBodyL.symm
    have hTW : tabW.eval n = P.maxSE.eval n * (P.NE.eval n + 2) := rfl
    have hHW : hW.eval n = P.KE.eval n * (P.ME.eval n + 1) := rfl
    have hS1 : slicePad (slicePad pay 0 (n + P.qPadB.eval n)) 0 (tabW.eval n) = tab := by
      rw [kw98_slice_of_pad (n + P.qPadB.eval n) pay _ _ (by omega)]
      exact slicePad_left_eq htab'
    have hS2 : slicePad (slicePad pay 0 (n + P.qPadB.eval n)) (tabW.eval n) (hW.eval n) = hBits := by
      rw [kw98_slice_of_pad (n + P.qPadB.eval n) pay _ _ (by omega)]
      exact slicePad_midR htab' hh'
    have hS3 : slicePad (slicePad pay 0 (n + P.qPadB.eval n)) (tabW.eval n + hW.eval n) (P.KE.eval n) = kMask := by
      rw [kw98_slice_of_pad (n + P.qPadB.eval n) pay _ _ (by omega)]
      have h1 : (tab ++ hBits).length = tabW.eval n + hW.eval n := by simp [htab', hh']
      have hre : pay = (tab ++ hBits) ++ (kMask ++ (pm ++ pv)) := by simp [pay, List.append_assoc]
      rw [hre]; exact slicePad_midR h1 hkm'
    have hS4 : slicePad (slicePad pay 0 (n + P.qPadB.eval n))
        (tabW.eval n + hW.eval n + P.KE.eval n) (P.ME.eval n) = pm := by
      rw [kw98_slice_of_pad (n + P.qPadB.eval n) pay _ _ (by omega)]
      have h1 : (tab ++ hBits ++ kMask).length = tabW.eval n + hW.eval n + P.KE.eval n := by
        simp [htab', hh', hkm']; omega
      have hre : pay = (tab ++ hBits ++ kMask) ++ (pm ++ pv) := by simp [pay, List.append_assoc]
      rw [hre]; exact slicePad_midR h1 hpm
    have hS5 : slicePad (slicePad pay 0 (n + P.qPadB.eval n))
        (tabW.eval n + hW.eval n + P.KE.eval n + P.ME.eval n) (P.ME.eval n) = pv := by
      rw [kw98_slice_of_pad (n + P.qPadB.eval n) pay _ _ (by omega)]
      have h1 : (tab ++ hBits ++ kMask ++ pm).length = tabW.eval n + hW.eval n + P.KE.eval n + P.ME.eval n := by
        simp [htab', hh', hkm', hpm]; omega
      have hre : pay = (tab ++ hBits ++ kMask ++ pm) ++ pv := by simp [pay, List.append_assoc]
      rw [hre]
      have hR := slicePad_append_right (tab ++ hBits ++ kMask ++ pm) pv
      rw [h1, hpv] at hR; exact hR
    simp only [kw98ExistHashLang]
    rw [show findSplit (mkKW98Params spec S).qPadB (slicePad pay 0 (n + P.qPadB.eval n)).length = some n from hsp]
    simp only [decide_eq_true_eq]
    rw [hTW] at hS1 hS2 hS3 hS4 hS5
    rw [hHW] at hS2 hS3 hS4 hS5
    change (∃ z : BinVec M,
      tableConsistent N Sn (P.maxSE.eval n)
        (slicePad (slicePad pay 0 (n + P.qPadB.eval n)) 0 (P.maxSE.eval n * (P.NE.eval n + 2))) z ∧
      hashRowsZero M (P.KE.eval n)
        (slicePad (slicePad pay 0 (n + P.qPadB.eval n)) (P.maxSE.eval n * (P.NE.eval n + 2))
          (P.KE.eval n * (P.ME.eval n + 1)))
        (slicePad (slicePad pay 0 (n + P.qPadB.eval n))
          (P.maxSE.eval n * (P.NE.eval n + 2) + P.KE.eval n * (P.ME.eval n + 1)) (P.KE.eval n)) z ∧
      prefixAgree M
        (slicePad (slicePad pay 0 (n + P.qPadB.eval n))
          (P.maxSE.eval n * (P.NE.eval n + 2) + P.KE.eval n * (P.ME.eval n + 1) + P.KE.eval n)
          (P.ME.eval n))
        (slicePad (slicePad pay 0 (n + P.qPadB.eval n))
          (P.maxSE.eval n * (P.NE.eval n + 2) + P.KE.eval n * (P.ME.eval n + 1) +
            P.KE.eval n + P.ME.eval n) (P.ME.eval n)) z) ↔ _
    rw [hS1, hS2, hS3, hS4, hS5]
    exact exists_congr fun z => by
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, hSpec]
      rw [hashRowsZero_iff_hashZero hk hBits kMask hMask z]
  -- Helper: evaluate Tag 1 query on `tab ++ hBits ++ kMask ++ zTgt`
  have hTag1 : ∀ zTgt : Word, zTgt.length = P.ME.eval n →
      (kw98Oracle spec S (slicePad ([true, false] ++
        slicePad (tab ++ (hBits ++ (kMask ++ zTgt))) 0 (n + P.qPadB.eval n)) 0
        (2 + (n + P.qPadB.eval n))) = true ↔
        ∃ z : BinVec M, z ≠ wordToBinVec M zTgt ∧ z ∈ H ∧ hashZero hSpec z) := by
    intro zTgt hzT
    set pay := tab ++ (hBits ++ (kMask ++ zTgt))
    have hL : ([true, false] ++ slicePad pay 0 (n + P.qPadB.eval n)).length =
        2 + (n + P.qPadB.eval n) := by simp; omega
    have hSelf := slicePad_self ([true, false] ++ slicePad pay 0 (n + P.qPadB.eval n))
    rw [hL] at hSelf; rw [hSelf]
    have hEv := kw98Oracle_tag_eval spec S n true false pay
    dsimp only [kw98QueryBodyLen] at hEv; rw [hEv]
    have hBodyL : (slicePad pay 0 (n + P.qPadB.eval n)).length = n + P.qPadB.eval n := slicePad_length ..
    have hsp : findSplit P.qPadB (slicePad pay 0 (n + P.qPadB.eval n)).length = some n :=
      (findSplit_eq_some_iff P.qPadB _ n).mpr hBodyL.symm
    have hTW : tabW.eval n = P.maxSE.eval n * (P.NE.eval n + 2) := rfl
    have hHW : hW.eval n = P.KE.eval n * (P.ME.eval n + 1) := rfl
    have hS1 : slicePad (slicePad pay 0 (n + P.qPadB.eval n)) 0 (tabW.eval n) = tab := by
      rw [kw98_slice_of_pad (n + P.qPadB.eval n) pay _ _ (by omega)]
      exact slicePad_left_eq htab'
    have hS2 : slicePad (slicePad pay 0 (n + P.qPadB.eval n)) (tabW.eval n) (hW.eval n) = hBits := by
      rw [kw98_slice_of_pad (n + P.qPadB.eval n) pay _ _ (by omega)]
      exact slicePad_midR htab' hh'
    have hS3 : slicePad (slicePad pay 0 (n + P.qPadB.eval n)) (tabW.eval n + hW.eval n) (P.KE.eval n) = kMask := by
      rw [kw98_slice_of_pad (n + P.qPadB.eval n) pay _ _ (by omega)]
      have h1 : (tab ++ hBits).length = tabW.eval n + hW.eval n := by simp [htab', hh']
      have hre : pay = (tab ++ hBits) ++ (kMask ++ zTgt) := by simp [pay, List.append_assoc]
      rw [hre]; exact slicePad_midR h1 hkm'
    have hS4 : slicePad (slicePad pay 0 (n + P.qPadB.eval n))
        (tabW.eval n + hW.eval n + P.KE.eval n) (P.ME.eval n) = zTgt := by
      rw [kw98_slice_of_pad (n + P.qPadB.eval n) pay _ _ (by omega)]
      have h1 : (tab ++ hBits ++ kMask).length = tabW.eval n + hW.eval n + P.KE.eval n := by
        simp [htab', hh', hkm']; omega
      have hre : pay = (tab ++ hBits ++ kMask) ++ zTgt := by simp [pay, List.append_assoc]
      rw [hre]
      have hR := slicePad_append_right (tab ++ hBits ++ kMask) zTgt
      rw [h1, hzT] at hR; exact hR
    simp only [kw98DupHashLang]
    rw [show findSplit (mkKW98Params spec S).qPadB (slicePad pay 0 (n + P.qPadB.eval n)).length = some n from hsp]
    simp only [decide_eq_true_eq]
    rw [hTW] at hS1 hS2 hS3 hS4
    rw [hHW] at hS2 hS3 hS4
    change (∃ z : BinVec M,
      z ≠ wordToBinVec M
        (slicePad (slicePad pay 0 (n + P.qPadB.eval n))
          (P.maxSE.eval n * (P.NE.eval n + 2) + P.KE.eval n * (P.ME.eval n + 1) + P.KE.eval n)
          (P.ME.eval n)) ∧
      tableConsistent N Sn (P.maxSE.eval n)
        (slicePad (slicePad pay 0 (n + P.qPadB.eval n)) 0 (P.maxSE.eval n * (P.NE.eval n + 2))) z ∧
      hashRowsZero M (P.KE.eval n)
        (slicePad (slicePad pay 0 (n + P.qPadB.eval n)) (P.maxSE.eval n * (P.NE.eval n + 2))
          (P.KE.eval n * (P.ME.eval n + 1)))
        (slicePad (slicePad pay 0 (n + P.qPadB.eval n))
          (P.maxSE.eval n * (P.NE.eval n + 2) + P.KE.eval n * (P.ME.eval n + 1)) (P.KE.eval n)) z) ↔ _
    rw [hS1, hS2, hS3, hS4]
    exact exists_congr fun z => by
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, hSpec]
      rw [hashRowsZero_iff_hashZero hk hBits kMask hMask z]
  -- Evaluate the 3 sequential stages of `kw98TryHashOracle`:
  let mkTag (b0 b1 : Bool) (pay : PolyProg) : PolyProg :=
    .concat (.constBits [b0, b1]) (.comp pay (.slice (.const 0) qBodyW))
  let tabE := PolyProg.slice (.const 0) tabW
  let kmE := PolyProg.slice tabW P.KE
  let hE := PolyProg.slice (.add tabW P.KE) hW
  let zZero := PolyProg.comp (.constBits []) (.slice (.const 0) (.mul (.const 2) P.ME))
  let mExist := OracleProg.singleQuery inW qLen
    (mkTag false false (.concat tabE (.concat hE (.concat kmE zZero))))
    (.slice inW (.const 1))
  let pmS := PolyProg.slice inW P.ME
  let pvS := PolyProg.slice (.add inW P.ME) P.ME
  let mRecCore := prefixSearchOracle inW qLen P.ME
    (mkTag false false (.concat tabE (.concat hE (.concat kmE (.concat pmS pvS)))))
  let mRec := mRecCore.mapInput (.slice (.const 0) inW) (.add inW (.const 1))
  let in3 := PolyExpr.add (.add inW (.const 1)) P.ME
  let exE := PolyProg.slice inW (.const 1)
  let zE := PolyProg.slice (.add inW (.const 1)) P.ME
  let dupE := PolyProg.slice in3 (.const 1)
  let mDup := OracleProg.singleQuery in3 qLen
    (mkTag true false (.concat tabE (.concat hE (.concat kmE zE))))
    (.concat (.bitAnd exE (.bitNot dupE)) zE)
  have hXsub : ∀ tail : Word,
      slicePad (xs ++ tail) 0 (tabW.eval n) = tab ∧
      slicePad (xs ++ tail) (tabW.eval n) (P.KE.eval n) = kMask ∧
      slicePad (xs ++ tail) (tabW.eval n + P.KE.eval n) (hW.eval n) = hBits := by
    intro tail
    refine ⟨?_, ?_, ?_⟩
    · have hre : xs ++ tail = tab ++ (kMask ++ hBits ++ tail) := by simp [xs, List.append_assoc]
      rw [hre]; exact slicePad_left_eq htab
    · have hre : xs ++ tail = tab ++ (kMask ++ (hBits ++ tail)) := by simp [xs, List.append_assoc]
      rw [hre]; exact slicePad_midR htab hkm
    · have h1 : (tab ++ kMask).length = tabW.eval n + P.KE.eval n := by
        simp [tabW, PolyExpr.eval, htab, hkm]; rfl
      have hre : xs ++ tail = (tab ++ kMask) ++ (hBits ++ tail) := by simp [xs, List.append_assoc]
      rw [hre]; exact slicePad_midR h1 hh
  have hZero2 : slicePad [] 0 (2 * P.ME.eval n) = slicePad [] 0 (P.ME.eval n) ++ slicePad [] 0 (P.ME.eval n) := by
    apply List.ext_getElem; · simp; omega
    intro i hi _
    by_cases h1 : i < P.ME.eval n
    · rw [List.getElem_append_left (by simp [h1])]; simp [slicePad]
    · rw [List.getElem_append_right (by simp; omega)]; simp [slicePad]
  set exBit := kw98Oracle spec S (slicePad ([false, false] ++
    slicePad (tab ++ (hBits ++ (kMask ++ (slicePad [] 0 (P.ME.eval n) ++ slicePad [] 0 (P.ME.eval n))))) 0
      (n + P.qPadB.eval n)) 0 (2 + (n + P.qPadB.eval n)))
  have hExistEval : mExist.eval (kw98Oracle spec S) n xs = [exBit] := by
    rw [OracleProg.singleQuery_eval inW qLen _ _ _ n xs hxsL]
    have h0 := hXsub []; simp only [List.append_nil] at h0
    simp only [mkTag, tabE, kmE, hE, zZero, qBodyW, qLen, kw98QueryBodyLenExpr, kw98QueryLenExpr,
      PolyProg.eval, PolyExpr.eval, PolyBound.eval_toPolyExpr, h0.1, h0.2.1, h0.2.2, hZero2]
    have hR := slicePad_append_right xs [exBit]
    rw [hxsL] at hR; exact hR
  have hExIff : exBit = true ↔ ∃ z : BinVec M, z ∈ H ∧ hashZero hSpec z := by
    rw [hTag0 _ _ (slicePad_length ..) (slicePad_length ..)]
    exact exists_congr fun z => by
      simp only [prefixAgree, slicePad]
      constructor
      · intro h; exact ⟨h.1, h.2.1⟩
      · intro h; refine ⟨h.1, h.2, fun j hj => ?_⟩
        rw [kw98p_getD_lt _ _ (by simp [show j.1 < P.ME.eval n by omega])] at hj
        simp at hj
  have hRecSpec := prefixSearchOracle_spec inW qLen P.ME
    (mkTag false false (.concat tabE (.concat hE (.concat kmE (.concat pmS pvS)))))
    (kw98Oracle spec S) n xs hxsL
    (fun z => (fun i => z (Fin.cast hME.symm i)) ∈ H ∧ hashZero hSpec (fun i => z (Fin.cast hME.symm i)))
    (fun pm pv hpm hpv => by
      have hsub := hXsub (pm ++ pv)
      have hPmS : slicePad (xs ++ (pm ++ pv)) (inW.eval n) (P.ME.eval n) = pm := slicePad_midR hxsL hpm
      have hPvS : slicePad (xs ++ (pm ++ pv)) (inW.eval n + P.ME.eval n) (P.ME.eval n) = pv := by
        have h1 : (xs ++ pm).length = inW.eval n + P.ME.eval n := by simp [hxsL, hpm]
        have hre : xs ++ (pm ++ pv) = (xs ++ pm) ++ pv := by simp [List.append_assoc]
        rw [hre]; simpa [h1, hpv] using slicePad_append_right (xs ++ pm) pv
      simp only [mkTag, tabE, kmE, hE, pmS, pvS, qBodyW, qLen, kw98QueryBodyLenExpr, kw98QueryLenExpr,
        PolyProg.eval, PolyExpr.eval, PolyBound.eval_toPolyExpr, hsub.1, hsub.2.1, hsub.2.2, hPmS, hPvS]
      rw [hTag0 pm pv hpm hpv]
      constructor
      · rintro ⟨z, hzH, hz0, hzPre⟩
        refine ⟨fun i => z (Fin.cast hME i), ?_, by simpa using hzH, by simpa using hz0⟩
        intro j hj; exact hzPre (Fin.cast hME j) hj
      · rintro ⟨z, hzPre, hzH, hz0⟩
        refine ⟨fun i => z (Fin.cast hME.symm i), hzH, hz0, ?_⟩
        intro j hj; exact hzPre (Fin.cast hME.symm j) hj)
  set zOut := mRecCore.eval (kw98Oracle spec S) n xs
  have hzOutL : zOut.length = P.ME.eval n := hRecSpec.1
  set dupBit := kw98Oracle spec S (slicePad ([true, false] ++
    slicePad (tab ++ (hBits ++ (kMask ++ zOut))) 0 (n + P.qPadB.eval n)) 0
    (2 + (n + P.qPadB.eval n)))
  have hDupIff : dupBit = true ↔
      ∃ z : BinVec M, z ≠ wordToBinVec M zOut ∧ z ∈ H ∧ hashZero hSpec z :=
    hTag1 zOut hzOutL
  have hFull : (kw98TryHashOracle spec S).eval (kw98Oracle spec S) n xs = [exBit && !dupBit] ++ zOut := by
    have hM2 := OracleProg.seq_eval inW (.const 1) mExist
      (OracleProg.seq (.add inW (.const 1)) P.ME mRec mDup) rfl (kw98Oracle spec S) n xs hxsL
    change (OracleProg.seq inW (.const 1) mExist
      (OracleProg.seq (.add inW (.const 1)) P.ME mRec mDup)).eval (kw98Oracle spec S) n xs = _
    rw [hM2, hExistEval]
    have hEx1 : slicePad [exBit] 0 1 = [exBit] := slicePad_self [exBit]
    rw [show (PolyExpr.const 1).eval n = 1 from rfl, hEx1]
    have hL1 : (xs ++ [exBit]).length = (PolyExpr.add inW (.const 1)).eval n := by
      simp [PolyExpr.eval, hxsL]
    rw [OracleProg.seq_eval (.add inW (.const 1)) P.ME mRec mDup rfl _ n (xs ++ [exBit]) hL1]
    have hRecEv : mRec.eval (kw98Oracle spec S) n (xs ++ [exBit]) = zOut := by
      rw [OracleProg.mapInput_eval _ (.add inW (.const 1)) mRecCore _ n _ hL1]
      simp only [PolyProg.eval, PolyExpr.eval, slicePad_left_eq hxsL]; rfl
    have hZSelf : slicePad zOut 0 (P.ME.eval n) = zOut := by
      have hS := slicePad_self zOut; rw [hzOutL] at hS; exact hS
    rw [hRecEv, hZSelf]
    have hL3 : (xs ++ [exBit] ++ zOut).length = in3.eval n := by
      simp [in3, PolyExpr.eval, hxsL, hzOutL]; omega
    rw [OracleProg.singleQuery_eval in3 qLen _ _ _ n (xs ++ [exBit] ++ zOut) hL3]
    have hSub3 := hXsub ([exBit] ++ zOut)
    have hZ3 : slicePad (xs ++ [exBit] ++ zOut) (inW.eval n + 1) (P.ME.eval n) = zOut := by
      have hR := slicePad_append_right (xs ++ [exBit]) zOut
      rw [hL1, hzOutL] at hR; exact hR
    have hEx3 : slicePad (xs ++ [exBit] ++ zOut ++ [dupBit]) (inW.eval n) 1 = [exBit] := by
      have hre : xs ++ [exBit] ++ zOut ++ [dupBit] = xs ++ ([exBit] ++ (zOut ++ [dupBit])) := by
        simp [List.append_assoc]
      rw [hre]; exact slicePad_midR hxsL rfl
    have hZ3' : slicePad (xs ++ [exBit] ++ zOut ++ [dupBit]) (inW.eval n + 1) (P.ME.eval n) = zOut :=
      slicePad_mid hL1 hzOutL
    have hDup3 : slicePad (xs ++ [exBit] ++ zOut ++ [dupBit]) (in3.eval n) 1 = [dupBit] := by
      have hR := slicePad_append_right (xs ++ [exBit] ++ zOut) [dupBit]
      rw [hL3] at hR; exact hR
    have hQ3 : (mkTag true false (.concat tabE (.concat hE (.concat kmE zE)))).eval n (xs ++ [exBit] ++ zOut) =
        [true, false] ++ slicePad (tab ++ (hBits ++ (kMask ++ zOut))) 0 (n + P.qPadB.eval n) := by
      have hAssoc : xs ++ [exBit] ++ zOut = xs ++ ([exBit] ++ zOut) := by simp [List.append_assoc]
      simp only [mkTag, tabE, kmE, hE, zE, qBodyW, kw98QueryBodyLenExpr, PolyProg.eval,
        PolyExpr.eval, PolyBound.eval_toPolyExpr, hZ3]
      rw [hAssoc, hSub3.1, hSub3.2.1, hSub3.2.2]
    rw [hQ3]
    have hQL : qLen.eval n = 2 + (n + P.qPadB.eval n) := by
      simp [qLen, kw98QueryLenExpr, kw98QueryBodyLenExpr, PolyExpr.eval, PolyBound.eval_toPolyExpr]
    rw [hQL]
    change binOpPad (· && ·) (exE.eval n (xs ++ [exBit] ++ zOut ++ [dupBit]))
        ((dupE.eval n (xs ++ [exBit] ++ zOut ++ [dupBit])).map (! ·)) ++
      zE.eval n (xs ++ [exBit] ++ zOut ++ [dupBit]) = [exBit && !dupBit] ++ zOut
    have hExE : exE.eval n (xs ++ [exBit] ++ zOut ++ [dupBit]) = [exBit] := hEx3
    have hDupE : dupE.eval n (xs ++ [exBit] ++ zOut ++ [dupBit]) = [dupBit] := hDup3
    have hZE : zE.eval n (xs ++ [exBit] ++ zOut ++ [dupBit]) = zOut := hZ3'
    rw [hExE, hDupE, hZE]
    simp [binOpPad]
  rw [hFull]
  refine ⟨by simp [hzOutL]; omega, ?_, ?_⟩
  · simp only [List.cons_append, List.nil_append, List.headD_cons, Bool.and_eq_true,
      Bool.not_eq_true', Bool.eq_false_iff, hExIff]
    rw [ne_eq, hDupIff]
    constructor
    · rintro ⟨hEx, hNoDup⟩
      have hEx' : ∃ z : BinVec (P.ME.eval n),
          (fun i => z (Fin.cast hME.symm i)) ∈ H ∧ hashZero hSpec (fun i => z (Fin.cast hME.symm i)) := by
        rcases hEx with ⟨z, hzH, hz0⟩
        exact ⟨fun i => z (Fin.cast hME i), by simpa using hzH, by simpa using hz0⟩
      have hzRec := hRecSpec.2 hEx'
      have hVecEq : (fun i => wordToBinVec (P.ME.eval n) zOut (Fin.cast hME.symm i)) =
          wordToBinVec M zOut := by funext i; rfl
      rw [hVecEq] at hzRec
      refine ⟨wordToBinVec M zOut, hzRec.1, hzRec.1, hzRec.2, fun z' hz'H hz'0 => ?_⟩
      by_contra hne
      exact hNoDup ⟨z', hne, hz'H, hz'0⟩
    · rintro ⟨zStar, hzStarH, _, hzStar0, hzStarUniq⟩
      have hEx : ∃ z : BinVec M, z ∈ H ∧ hashZero hSpec z := ⟨zStar, hzStarH, hzStar0⟩
      refine ⟨hEx, ?_⟩
      have hEx' : ∃ z : BinVec (P.ME.eval n),
          (fun i => z (Fin.cast hME.symm i)) ∈ H ∧ hashZero hSpec (fun i => z (Fin.cast hME.symm i)) :=
        ⟨fun i => zStar (Fin.cast hME i), by simpa using hzStarH, by simpa using hzStar0⟩
      have hzRec := hRecSpec.2 hEx'
      have hVecEq : (fun i => wordToBinVec (P.ME.eval n) zOut (Fin.cast hME.symm i)) =
          wordToBinVec M zOut := by funext i; rfl
      rw [hVecEq] at hzRec
      have hEqZ : wordToBinVec M zOut = zStar := hzStarUniq _ hzRec.1 hzRec.2
      rintro ⟨z', hne, hz'H, hz'0⟩
      exact hne ((hzStarUniq z' hz'H hz'0).trans hEqZ.symm)
  · intro hHit
    simp only [List.cons_append, List.nil_append, List.headD_cons, Bool.and_eq_true,
      Bool.not_eq_true', Bool.eq_false_iff, hExIff] at hHit
    rw [ne_eq, hDupIff] at hHit
    have hEx' : ∃ z : BinVec (P.ME.eval n),
        (fun i => z (Fin.cast hME.symm i)) ∈ H ∧ hashZero hSpec (fun i => z (Fin.cast hME.symm i)) := by
      rcases hHit.1 with ⟨z, hzH, hz0⟩
      exact ⟨fun i => z (Fin.cast hME i), by simpa using hzH, by simpa using hz0⟩
    have hzRec := hRecSpec.2 hEx'
    have hVecEq : (fun i => wordToBinVec (P.ME.eval n) zOut (Fin.cast hME.symm i)) =
        wordToBinVec M zOut := by funext i; rfl
    rw [hVecEq] at hzRec
    refine ⟨wordToBinVec M zOut, ⟨hzRec.1, hzRec.2, fun z' hz'H hz'0 => by
      by_contra hne; exact hHit.2 ⟨z', hne, hz'H, hz'0⟩⟩, ?_⟩
    have hSl : slicePad ([exBit && !dupBit] ++ zOut) 1 (P.ME.eval n) = zOut := by
      have h1 : ([exBit && !dupBit] : Word).length = 1 := rfl
      simpa [h1, hzOutL] using slicePad_append_right [exBit && !dupBit] zOut
    rw [hSl]
    exact (list_ofFn_wordToBinVec_eq (hzOutL.trans hME)).symm

/-- `List.ofFn ρ` equals the flattened list of `k` `m`-bit chunks given by `chunkEquiv k m`. -/
theorem list_ofFn_eq_flatten_chunkEquiv (k m : Nat) (ρ : BinVec (k * m)) :
    List.ofFn ρ = (List.ofFn (fun i : Fin k => List.ofFn (chunkEquiv k m ρ i))).flatten := by
  have hLen : ((List.ofFn (fun i : Fin k => List.ofFn (chunkEquiv k m ρ i))).flatten).length = k * m := by
    rw [List.length_flatten, List.map_ofFn]
    have h1 : (List.ofFn fun _ : Fin k => m) = List.replicate k m := by
      apply List.ext_getElem <;> simp
    simp [Function.comp_def, h1]
  apply List.ext_getElem
  · rw [List.length_ofFn, hLen]
  · intro idx hi _
    have hidx : idx < k * m := by simpa using hi
    have hm : 0 < m := by rcases Nat.eq_zero_or_pos m with rfl | h <;> [omega; exact h]
    have hAt : ∀ (c : Nat) (f : Fin c → BinVec m) (j : Nat) (hj : j < c * m),
        ((List.ofFn fun i : Fin c => List.ofFn (f i)).flatten).getD j false =
        f ⟨j / m, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩ ⟨j % m, Nat.mod_lt j hm⟩ := by
      intro c
      induction c with
      | zero => intro _ j hj; omega
      | succ c ih =>
        intro f j hj
        rw [List.ofFn_succ, List.flatten_cons]
        by_cases hjm : j < m
        · rw [kw98p_getD_lt _ _ (by simp; omega), List.getElem_append_left (by simp [hjm]),
            List.getElem_ofFn]
          have hd : j / m = 0 := Nat.div_eq_of_lt hjm
          have hr : j % m = j := Nat.mod_eq_of_lt hjm
          congr 1 <;> exact Fin.ext (by simp [hd, hr])
        · have hj' : j - m < c * m := by rw [Nat.succ_mul] at hj; omega
          have hStep := ih (fun i => f i.succ) (j - m) hj'
          have hDivS : (j - m) / m + 1 = j / m := by
            have h2 := Nat.div_eq_sub_div hm (show m ≤ j by omega); omega
          have hModS : (j - m) % m = j % m := by
            have h2 := Nat.mod_eq_sub_mod (show m ≤ j by omega); omega
          have hRight : (List.ofFn (f 0) ++ (List.ofFn fun i : Fin c => List.ofFn (f i.succ)).flatten).getD j false =
              ((List.ofFn fun i : Fin c => List.ofFn (f i.succ)).flatten).getD (j - m) false := by
            simp only [List.getD, List.getElem?_append_right (by simp; omega : (List.ofFn (f 0)).length ≤ j),
              List.length_ofFn]
          rw [hRight, hStep]
          congr 1 <;> exact Fin.ext (by simp [hDivS, hModS])
    rw [List.getElem_ofFn, ← kw98p_getD_lt _ false (by rw [hLen]; exact hidx),
      hAt k (chunkEquiv k m ρ) idx hidx]
    simp only [chunkEquiv, Equiv.coe_fn_mk]
    congr 1; apply Fin.ext; dsimp only; rw [Nat.mul_comm, Nat.div_add_mod]

/-- Connects `repeatSpec` on flattened fixed-width chunks directly to `runRounds`. -/
theorem repeatSpec_of_chunks (M_body : OracleProg) (O : Lang) (n : Nat) (x : Word)
    (chW stW remLen : Nat) :
    ∀ (c : Nat) (chunks : Fin c → Word) (tail st : Word),
      (∀ i, (chunks i).length = chW) → c * chW + tail.length = remLen →
      repeatSpec M_body O n x chW stW remLen c ((List.ofFn chunks).flatten ++ tail) st =
        runRounds (fun s ch => slicePad (M_body.eval O n (x ++ ch ++ s)) 0 stW) st chunks
  | 0, _, _, _, _, _ => rfl
  | c + 1, chunks, tail, st, hLen, hRem => by
    have hFlat : (List.ofFn chunks).flatten ++ tail =
        chunks 0 ++ ((List.ofFn fun i : Fin c => chunks i.succ).flatten ++ tail) := by
      rw [List.ofFn_succ, List.flatten_cons, List.append_assoc]
    have hCh0 : slicePad ((List.ofFn chunks).flatten ++ tail) 0 chW = chunks 0 := by
      rw [hFlat]; exact slicePad_left_eq (hLen 0)
    have hRestLen : ((List.ofFn fun i : Fin c => chunks i.succ).flatten ++ tail).length + chW = remLen := by
      have hSumRep : ∀ k : Nat, (List.replicate k chW).sum = k * chW := by
        intro k; induction k with
        | zero => simp
        | succ k ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]
      rw [List.length_append, List.length_flatten, List.map_ofFn]
      have h1 : (List.ofFn fun i : Fin c => (chunks i.succ).length) = List.replicate c chW := by
        apply List.ext_getElem <;> simp [hLen]
      simp only [Function.comp_def, h1, hSumRep]
      rw [Nat.succ_mul] at hRem; omega
    have hShift : slicePad ((List.ofFn chunks).flatten ++ tail) chW remLen =
        (List.ofFn fun i : Fin c => chunks i.succ).flatten ++ (tail ++ List.replicate chW false) := by
      rw [hFlat]
      set rest := (List.ofFn fun i : Fin c => chunks i.succ).flatten ++ tail
      have hRhsEq : (List.ofFn fun i : Fin c => chunks i.succ).flatten ++ (tail ++ List.replicate chW false) =
          rest ++ List.replicate chW false := by simp [rest, List.append_assoc]
      rw [hRhsEq]
      apply List.ext_getElem
      · simp [hRestLen]
      · intro i hi _; have hi' : i < remLen := by simpa using hi
        simp only [slicePad, List.getElem_map, List.getElem_range]
        have hGetR : (chunks 0 ++ rest).getD (chW + i) false = rest.getD i false := by
          simp only [List.getD, List.getElem?_append_right (by rw [hLen 0]; omega : (chunks 0).length ≤ chW + i),
            hLen 0, Nat.add_sub_cancel_left]
        rw [hGetR]
        by_cases hir : i < rest.length
        · rw [kw98p_getD_lt _ _ hir, List.getElem_append_left hir]
        · have hNone : rest.getD i false = false := by
            simp only [List.getD, List.getElem?_eq_none (by omega : rest.length ≤ i), Option.getD_none]
          rw [hNone, List.getElem_append_right (by omega), List.getElem_replicate]
    simp only [repeatSpec, runRounds, hCh0, hShift]
    exact repeatSpec_of_chunks M_body O n x chW stW remLen c (fun i => chunks i.succ)
      (tail ++ List.replicate chW false) _ (fun i => hLen i.succ) (by
        simp only [List.length_append, List.length_replicate]
        rw [Nat.succ_mul] at hRem; omega)

/-- Width of the consistent-sample table `maxSE * (NE + 2)`. -/
def kw98TabW (P : KW98Params) : PolyExpr := P.maxSE.mul (P.NE.add (.const 2))
/-- Width of the packed majority-circuit tuple `tE * ME`. -/
def kw98MajW (P : KW98Params) : PolyExpr := P.tE.mul P.ME
/-- Width of one `(M + 1)`-row affine `GF(2)` hash specification `KE * (ME + 1)`. -/
def kw98HashW (P : KW98Params) : PolyExpr := P.KE.mul (P.ME.add (.const 1))
/-- Width of one `qTries`-trial rejection-sampling coin block. -/
def kw98SampleW (P : KW98Params) : PolyExpr := P.qTriesE.mul (kw98HashW P)
/-- Width of one `t`-sample majority coin block. -/
def kw98TupleW (P : KW98Params) : PolyExpr := P.tE.mul (kw98SampleW P)
/-- Width of one full round scanning all `K = M + 1` hash scales. -/
def kw98RoundW (P : KW98Params) : PolyExpr := P.KE.mul (kw98TupleW P)
/-- Total random-bit length `R * K * t * qTries * hW` for `kw98LearnerProg`. -/
def kw98RandLenExpr (P : KW98Params) : PolyExpr := P.RE.mul (kw98RoundW P)

/-- **Layer B (`kw98SampleOneOracle`):** Runs `qTries = 6 * q` hash trials via `OracleProg.repeat`
on `(tab ++ kMask) ++ ρ_sample ++ st0`, returning the first isolated hit `[hit] ++ z`. -/
def kw98SampleOneOracle (spec : SelfRedSpec) (S : PolyBound) : OracleProg :=
  let P := mkKW98Params spec S
  let xW := PolyExpr.add (kw98TabW P) P.KE
  let hW := kw98HashW P
  let stW := PolyExpr.add (.const 1) P.ME
  let bodyIn := PolyExpr.add xW (.add hW stW)
  let tryM := (kw98TryHashOracle spec S).mapInput (.slice (.const 0) (.add xW hW)) bodyIn
  let oldHit := PolyProg.slice (.add xW hW) (.const 1)
  let oldSt := PolyProg.slice (.add xW hW) stW
  let newSt := PolyProg.slice bodyIn stW
  let stepM := OracleProg.seq bodyIn stW tryM
    (OracleProg.pure (kw98QueryLenExpr P) (.mux oldHit oldSt newSt))
  OracleProg.repeat xW P.qTriesE hW stW stepM

/-- Exact first-hit semantics of `kw98SampleOneOracle`. -/
theorem kw98SampleOneOracle_eval (spec : SelfRedSpec) (S : PolyBound) (n k : Nat)
    (tab kMask : Word)
    (f : Fin ((mkKW98Params spec S).qTriesE.eval n) → BinVec ((kw98HashW (mkKW98Params spec S)).eval n))
    (hk : k ≤ (mkKW98Params spec S).KE.eval n)
    (htab : tab.length = (kw98TabW (mkKW98Params spec S)).eval n)
    (hkm : kMask.length = (mkKW98Params spec S).KE.eval n)
    (hMask : ∀ r < (mkKW98Params spec S).KE.eval n, kMask.getD r false = decide (r < k)) :
    let P := mkKW98Params spec S
    let N := P.NE.eval n
    let Sn := P.SE.eval n
    let M := circuitCodeLen N Sn
    let H : Finset (BinVec M) := Finset.univ.filter fun z => tableConsistent N Sn (P.maxSE.eval n) tab z
    let U : Finset (HashSpec M k) := Finset.univ.filter fun h => HasUniqueHit h H
    let hs : Fin (P.qTriesE.eval n) → HashSpec M k := fun i => unpackHashSpec M k (List.ofFn (f i))
    let ρ := List.ofFn ((chunkEquiv (P.qTriesE.eval n) ((kw98HashW P).eval n)).symm f)
    let out := (kw98SampleOneOracle spec S).eval (kw98Oracle spec S) n
      ((tab ++ kMask) ++ ρ ++ slicePad [] 0 (1 + P.ME.eval n))
    out.length = 1 + P.ME.eval n ∧
    (∀ hStar, firstHit U hs = some hStar →
      out.headD false = true ∧
      ∃ z : BinVec M, Isolates hStar H z ∧ slicePad out 1 (P.ME.eval n) = List.ofFn z) := by
  intro P N Sn M H U hs ρ
  let xW := PolyExpr.add (kw98TabW P) P.KE
  let hW := kw98HashW P
  let stW := PolyExpr.add (.const 1) P.ME
  let bodyIn := PolyExpr.add xW (.add hW stW)
  let tryM := (kw98TryHashOracle spec S).mapInput (.slice (.const 0) (.add xW hW)) bodyIn
  let stepPost := OracleProg.pure (kw98QueryLenExpr P) (.mux (.slice (.add xW hW) (.const 1))
      (.slice (.add xW hW) stW) (.slice bodyIn stW))
  let stepM := OracleProg.seq bodyIn stW tryM stepPost
  have htab' : tab.length = (kw98TabW P).eval n := htab
  have hkm' : kMask.length = P.KE.eval n := hkm
  have hxL : (tab ++ kMask).length = xW.eval n := by simp [xW, PolyExpr.eval, htab', hkm']
  have hρL : ρ.length = P.qTriesE.eval n * hW.eval n := List.length_ofFn
  have hst0L : (slicePad [] 0 (1 + P.ME.eval n)).length = stW.eval n := by
    simp [stW, PolyExpr.eval]
  have hFlat : ρ = (List.ofFn fun i => List.ofFn (f i)).flatten ++ [] := by
    rw [List.append_nil]
    simpa [ρ, Equiv.apply_symm_apply] using
      list_ofFn_eq_flatten_chunkEquiv (P.qTriesE.eval n) (hW.eval n)
        ((chunkEquiv (P.qTriesE.eval n) (hW.eval n)).symm f)
  have hEv : (kw98SampleOneOracle spec S).eval (kw98Oracle spec S) n
      ((tab ++ kMask) ++ ρ ++ slicePad [] 0 (1 + P.ME.eval n)) =
      runRounds (fun s ch =>
        slicePad (stepM.eval (kw98Oracle spec S) n ((tab ++ kMask) ++ ch ++ s)) 0 (1 + P.ME.eval n))
        (slicePad [] 0 (1 + P.ME.eval n)) (fun i => List.ofFn (f i)) := by
    rw [kw98SampleOneOracle, OracleProg.repeat_eval xW P.qTriesE hW stW stepM _ n _ _ _ hxL hρL hst0L, hFlat]
    exact repeatSpec_of_chunks stepM (kw98Oracle spec S) n (tab ++ kMask) (hW.eval n) (1 + P.ME.eval n)
      (P.qTriesE.eval n * hW.eval n) (P.qTriesE.eval n) (fun i => List.ofFn (f i)) [] _
      (fun _ => List.length_ofFn) (by simp)
  have hStep : ∀ (ch s : Word), ch.length = hW.eval n → s.length = 1 + P.ME.eval n →
      slicePad (stepM.eval (kw98Oracle spec S) n ((tab ++ kMask) ++ ch ++ s)) 0 (1 + P.ME.eval n) =
        if s.headD false then s else (kw98TryHashOracle spec S).eval (kw98Oracle spec S) n (tab ++ kMask ++ ch) := by
    intro ch s hch hsL
    have hInL : ((tab ++ kMask) ++ ch ++ s).length = bodyIn.eval n := by
      simp only [bodyIn, PolyExpr.eval, stW, xW, List.length_append]; rw [htab', hkm', hch, hsL]; omega
    rw [OracleProg.seq_eval bodyIn stW tryM stepPost rfl _ n _ hInL, OracleProg.pure_eval]
    have hTryEv : tryM.eval (kw98Oracle spec S) n ((tab ++ kMask) ++ ch ++ s) =
        (kw98TryHashOracle spec S).eval (kw98Oracle spec S) n (tab ++ kMask ++ ch) := by
      rw [OracleProg.mapInput_eval _ bodyIn _ _ n _ hInL]
      simp only [PolyProg.eval, PolyExpr.eval]
      have h1 : ((tab ++ kMask) ++ ch).length = xW.eval n + hW.eval n := by
        simp only [List.length_append, xW, PolyExpr.eval, htab', hkm', hch]
      rw [slicePad_left_eq h1]
    set tOut := (kw98TryHashOracle spec S).eval (kw98Oracle spec S) n (tab ++ kMask ++ ch)
    have htOutL : tOut.length = 1 + P.ME.eval n :=
      (kw98TryHashOracle_eval spec S n k tab kMask ch hk htab hkm hch hMask).1
    have hTSelf : slicePad tOut 0 (stW.eval n) = tOut := by
      have hS := slicePad_self tOut; rw [htOutL] at hS; exact hS
    rw [hTryEv, hTSelf]
    have hbufL : ((tab ++ kMask) ++ ch).length = xW.eval n + hW.eval n := by
      simp only [List.length_append, xW, PolyExpr.eval, htab', hkm', hch]
    have hOldSt : slicePad (((tab ++ kMask) ++ ch ++ s) ++ tOut) (xW.eval n + hW.eval n) (1 + P.ME.eval n) = s :=
      slicePad_mid hbufL hsL
    have hOldHit : slicePad (((tab ++ kMask) ++ ch ++ s) ++ tOut) (xW.eval n + hW.eval n) 1 = [s.headD false] := by
      have hAt := congrArg (fun l => l.getD 0 false) hOldSt
      simp only [slicePad, List.range_one, List.map_cons, List.map_nil, Nat.add_zero]
      rw [kw98p_getD_lt _ _ (by simp)] at hAt
      simp only [slicePad, List.getElem_map, List.getElem_range, Nat.add_zero] at hAt
      rw [hAt]; cases s <;> rfl
    have hNewSt : slicePad (((tab ++ kMask) ++ ch ++ s) ++ tOut) (bodyIn.eval n) (1 + P.ME.eval n) = tOut := by
      have hR := slicePad_append_right ((tab ++ kMask) ++ ch ++ s) tOut
      rw [hInL, htOutL] at hR; exact hR
    simp only [PolyProg.eval, PolyExpr.eval, stW, hOldHit, hOldSt, hNewSt, List.headD_cons]
    cases hsB : s.headD false
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hS1 := slicePad_self tOut; rw [htOutL] at hS1
      rw [show s.length = 1 + P.ME.eval n from hsL, hS1, hS1]
    · simp only [↓reduceIte]
      have hS1 := slicePad_self s; rw [hsL] at hS1; rw [hS1]
  -- Induction on `runRounds` proving both length preservation and exact `firstHit` tracking:
  have hRun : ∀ (c : Nat) (g : Fin c → BinVec (hW.eval n)) (s : Word), s.length = 1 + P.ME.eval n →
      let res := runRounds (fun s ch => slicePad (stepM.eval (kw98Oracle spec S) n
        ((tab ++ kMask) ++ ch ++ s)) 0 (1 + P.ME.eval n)) s (fun i => List.ofFn (g i))
      res.length = 1 + P.ME.eval n ∧
      (s.headD false = true → res = s) ∧
      (s.headD false = false → ∀ hStar, firstHit U (fun i => unpackHashSpec M k (List.ofFn (g i))) = some hStar →
        res.headD false = true ∧ ∃ z : BinVec M, Isolates hStar H z ∧ slicePad res 1 (P.ME.eval n) = List.ofFn z) := by
    intro c
    induction c with
    | zero =>
      intro g s hsL
      refine ⟨hsL, fun _ => rfl, fun _ hStar hHit => by simp [firstHit] at hHit⟩
    | succ c ih =>
      intro g s hsL
      simp only [runRounds]
      rw [hStep (List.ofFn (g 0)) s List.length_ofFn hsL]
      cases hs0 : s.headD false
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hTry := kw98TryHashOracle_eval spec S n k tab kMask (List.ofFn (g 0)) hk htab hkm List.length_ofFn hMask
        set t0 := (kw98TryHashOracle spec S).eval (kw98Oracle spec S) n (tab ++ kMask ++ List.ofFn (g 0))
        have hRec := ih (fun i => g i.succ) t0 hTry.1
        refine ⟨hRec.1, ?_, ?_⟩
        · intro hF; cases hF
        · intro _ hStar hHit
          simp only [firstHit] at hHit
          by_cases hMem : unpackHashSpec M k (List.ofFn (g 0)) ∈ U
          · simp only [hMem, ↓reduceIte, Option.some.injEq] at hHit
            subst hHit
            have htTrue : t0.headD false = true := hTry.2.1.mpr (Finset.mem_filter.mp hMem).2
            rw [hRec.2.1 htTrue]
            exact ⟨htTrue, hTry.2.2 htTrue⟩
          · simp only [hMem, ↓reduceIte] at hHit
            have htFalse : t0.headD false = false := by
              cases h0 : t0.headD false
              · rfl
              · have hUH : HasUniqueHit (unpackHashSpec M k (List.ofFn (g 0))) H := hTry.2.1.mp h0
                have hInU : unpackHashSpec M k (List.ofFn (g 0)) ∈ U :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUH⟩
                exact absurd hInU hMem
            exact hRec.2.2 htFalse hStar hHit
      · simp only [↓reduceIte]
        have hRec := ih (fun i => g i.succ) s hsL
        refine ⟨hRec.1, fun _ => hRec.2.1 hs0, ?_⟩
        intro hF; cases hF
  have hMain := hRun (P.qTriesE.eval n) f (slicePad [] 0 (1 + P.ME.eval n)) (slicePad_length ..)
  rw [hEv]
  refine ⟨hMain.1, fun hStar hHit => hMain.2.2 ?_ hStar hHit⟩
  rw [Nat.add_comm 1]; simp [slicePad, List.replicate_succ]

/-- **Layer C (`kw98SampleTupleOracle`):** Draws `t = 2 * m + 1` independent samples via
`OracleProg.repeat` on `(tab ++ kMask) ++ ρ_tuple ++ st0`, returning `[allHit] ++ zs (t * M)`. -/
def kw98SampleTupleOracle (spec : SelfRedSpec) (S : PolyBound) : OracleProg :=
  let P := mkKW98Params spec S
  let xW := PolyExpr.add (kw98TabW P) P.KE
  let sW := kw98SampleW P
  let majW := kw98MajW P
  let stW := PolyExpr.add (.const 1) majW
  let bodyIn := PolyExpr.add xW (.add sW stW)
  let zeroInit := PolyProg.comp (.constBits []) (.slice (.const 0) (.add (.const 1) P.ME))
  let oneIn := PolyProg.concat (.slice (.const 0) (.add xW sW)) zeroInit
  let oneM := (kw98SampleOneOracle spec S).mapInput oneIn bodyIn
  let oldAll := PolyProg.slice (.add xW sW) (.const 1)
  let oldZs := PolyProg.slice (.add (.add xW sW) (.const 1)) majW
  let newHit := PolyProg.slice bodyIn (.const 1)
  let newZ := PolyProg.slice (.add bodyIn (.const 1)) P.ME
  let nextZs := PolyProg.comp (.concat oldZs newZ) (.slice P.ME majW)
  let stepM := OracleProg.seq bodyIn (.add (.const 1) P.ME) oneM
    (OracleProg.pure (kw98QueryLenExpr P) (.concat (.bitAnd oldAll newHit) nextZs))
  OracleProg.repeat xW P.tE sW stW stepM

/-- Exact tuple-sampling semantics of `kw98SampleTupleOracle`: if every sample `i < t` hits
`h_i = firstHit U (F i) ∈ U`, then `out = [true] ++ zs` where `unpackCircuitTuple zs i` is
the unique circuit `z_i ∈ H` isolated by `h_i`. -/
theorem kw98SampleTupleOracle_eval (spec : SelfRedSpec) (S : PolyBound) (n k : Nat)
    (tab kMask : Word)
    (F : Fin ((mkKW98Params spec S).tE.eval n) → Fin ((mkKW98Params spec S).qTriesE.eval n) →
      BinVec ((kw98HashW (mkKW98Params spec S)).eval n))
    (hk : k ≤ (mkKW98Params spec S).KE.eval n)
    (htab : tab.length = (kw98TabW (mkKW98Params spec S)).eval n)
    (hkm : kMask.length = (mkKW98Params spec S).KE.eval n)
    (hMask : ∀ r < (mkKW98Params spec S).KE.eval n, kMask.getD r false = decide (r < k)) :
    let P := mkKW98Params spec S
    let N := P.NE.eval n
    let Sn := P.SE.eval n
    let M := circuitCodeLen N Sn
    let H : Finset (BinVec M) := Finset.univ.filter fun z => tableConsistent N Sn (P.maxSE.eval n) tab z
    let U : Finset (HashSpec M k) := Finset.univ.filter fun h => HasUniqueHit h H
    let ρ := List.ofFn ((chunkEquiv (P.tE.eval n) ((kw98SampleW P).eval n)).symm fun i =>
      (chunkEquiv (P.qTriesE.eval n) ((kw98HashW P).eval n)).symm (F i))
    let out := (kw98SampleTupleOracle spec S).eval (kw98Oracle spec S) n
      ((tab ++ kMask) ++ ρ ++ ([true] ++ slicePad [] 0 ((kw98MajW P).eval n)))
    out.length = 1 + (kw98MajW P).eval n ∧
    (∀ hs : Fin (P.tE.eval n) → HashSpec M k,
      (∀ i, firstHit U (fun j => unpackHashSpec M k (List.ofFn (F i j))) = some (hs i)) →
      out.headD false = true ∧
      ∀ i : Fin (P.tE.eval n), ∃ z : BinVec M, Isolates (hs i) H z ∧
        slicePad (slicePad out 1 ((kw98MajW P).eval n)) (i.1 * P.ME.eval n) (P.ME.eval n) = List.ofFn z) := by
  intro P N Sn M H U ρ
  let xW := PolyExpr.add (kw98TabW P) P.KE
  let sW := kw98SampleW P
  let majW := kw98MajW P
  let stW := PolyExpr.add (.const 1) majW
  let bodyIn := PolyExpr.add xW (.add sW stW)
  let zeroInit := PolyProg.comp (.constBits []) (.slice (.const 0) (.add (.const 1) P.ME))
  let oneIn := PolyProg.concat (.slice (.const 0) (.add xW sW)) zeroInit
  let oneM := (kw98SampleOneOracle spec S).mapInput oneIn bodyIn
  let stepPost := OracleProg.pure (kw98QueryLenExpr P)
      (.concat (.bitAnd (.slice (.add xW sW) (.const 1)) (.slice bodyIn (.const 1)))
        (.comp (.concat (.slice (.add (.add xW sW) (.const 1)) majW)
          (.slice (.add bodyIn (.const 1)) P.ME)) (.slice P.ME majW)))
  let stepM := OracleProg.seq bodyIn (.add (.const 1) P.ME) oneM stepPost
  have htab' : tab.length = (kw98TabW P).eval n := htab
  have hkm' : kMask.length = P.KE.eval n := hkm
  have hxL : (tab ++ kMask).length = xW.eval n := by simp [xW, PolyExpr.eval, htab', hkm']
  have hρL : ρ.length = P.tE.eval n * sW.eval n := List.length_ofFn
  have hst0L : ([true] ++ slicePad [] 0 (majW.eval n)).length = stW.eval n := by
    simp [stW, PolyExpr.eval]; omega
  let chOf (i : Fin (P.tE.eval n)) : Word :=
    List.ofFn ((chunkEquiv (P.qTriesE.eval n) ((kw98HashW P).eval n)).symm (F i))
  have hFlat : ρ = (List.ofFn chOf).flatten ++ [] := by
    rw [List.append_nil]
    have h1 := list_ofFn_eq_flatten_chunkEquiv (P.tE.eval n) (sW.eval n)
      ((chunkEquiv (P.tE.eval n) (sW.eval n)).symm fun i =>
        (chunkEquiv (P.qTriesE.eval n) ((kw98HashW P).eval n)).symm (F i))
    have h2 : ∀ i, chunkEquiv (P.tE.eval n) (sW.eval n)
        ((chunkEquiv (P.tE.eval n) (sW.eval n)).symm fun j =>
          (chunkEquiv (P.qTriesE.eval n) ((kw98HashW P).eval n)).symm (F j)) i =
        (chunkEquiv (P.qTriesE.eval n) ((kw98HashW P).eval n)).symm (F i) :=
      congrFun (Equiv.apply_symm_apply _ _)
    simp only [h2] at h1
    exact h1
  have hEv : (kw98SampleTupleOracle spec S).eval (kw98Oracle spec S) n
      ((tab ++ kMask) ++ ρ ++ ([true] ++ slicePad [] 0 (majW.eval n))) =
      runRounds (fun s ch =>
        slicePad (stepM.eval (kw98Oracle spec S) n ((tab ++ kMask) ++ ch ++ s)) 0 (1 + majW.eval n))
        ([true] ++ slicePad [] 0 (majW.eval n)) chOf := by
    rw [kw98SampleTupleOracle, OracleProg.repeat_eval xW P.tE sW stW stepM _ n _ _ _ hxL hρL hst0L, hFlat]
    exact repeatSpec_of_chunks stepM (kw98Oracle spec S) n (tab ++ kMask) (sW.eval n) (1 + majW.eval n)
      (P.tE.eval n * sW.eval n) (P.tE.eval n) chOf [] _ (fun _ => List.length_ofFn) (by simp)
  have hStep : ∀ (f1 : Fin (P.qTriesE.eval n) → BinVec ((kw98HashW P).eval n)) (allH : Bool) (zs : Word),
      zs.length = majW.eval n →
      let ch := List.ofFn ((chunkEquiv (P.qTriesE.eval n) ((kw98HashW P).eval n)).symm f1)
      let oneOut := (kw98SampleOneOracle spec S).eval (kw98Oracle spec S) n
        ((tab ++ kMask) ++ ch ++ slicePad [] 0 (1 + P.ME.eval n))
      slicePad (stepM.eval (kw98Oracle spec S) n ((tab ++ kMask) ++ ch ++ ([allH] ++ zs))) 0 (1 + majW.eval n) =
        [allH && oneOut.headD false] ++
          slicePad (zs ++ slicePad oneOut 1 (P.ME.eval n)) (P.ME.eval n) (majW.eval n) := by
    intro f1 allH zs hzsL ch oneOut
    have hchL : ch.length = sW.eval n := List.length_ofFn
    have hsL : ([allH] ++ zs).length = stW.eval n := by simp [stW, PolyExpr.eval, hzsL]; omega
    have hInL : ((tab ++ kMask) ++ ch ++ ([allH] ++ zs)).length = bodyIn.eval n := by
      simp only [bodyIn, PolyExpr.eval, xW, stW, List.length_append, List.length_singleton]
      rw [htab', hkm', hchL, hzsL]; omega
    rw [OracleProg.seq_eval bodyIn (.add (.const 1) P.ME) oneM stepPost rfl _ n _ hInL, OracleProg.pure_eval]
    have hOneEv : oneM.eval (kw98Oracle spec S) n ((tab ++ kMask) ++ ch ++ ([allH] ++ zs)) = oneOut := by
      rw [OracleProg.mapInput_eval oneIn bodyIn _ _ n _ hInL]
      have h1 : ((tab ++ kMask) ++ ch).length = xW.eval n + sW.eval n := by
        simp only [List.length_append, xW, PolyExpr.eval, htab', hkm', hchL]
      simp only [oneIn, zeroInit, PolyProg.eval, PolyExpr.eval, slicePad_left_eq h1]; rfl
    have hOneL : oneOut.length = 1 + P.ME.eval n :=
      (kw98SampleOneOracle_eval spec S n k tab kMask f1 hk htab hkm hMask).1
    have hOneSelf : slicePad oneOut 0 (1 + P.ME.eval n) = oneOut := by
      have hS := slicePad_self oneOut; rw [hOneL] at hS; exact hS
    rw [hOneEv, show (PolyExpr.add (.const 1) P.ME).eval n = 1 + P.ME.eval n from rfl, hOneSelf]
    have hBuf1 : ((tab ++ kMask) ++ ch).length = xW.eval n + sW.eval n := by
      simp only [List.length_append, xW, PolyExpr.eval, htab', hkm', hchL]
    have hAllS : slicePad (((tab ++ kMask) ++ ch ++ ([allH] ++ zs)) ++ oneOut) (xW.eval n + sW.eval n) 1 = [allH] := by
      have hre : ((tab ++ kMask) ++ ch ++ ([allH] ++ zs)) ++ oneOut =
          ((tab ++ kMask) ++ ch) ++ ([allH] ++ (zs ++ oneOut)) := by simp [List.append_assoc]
      rw [hre]; exact slicePad_midR hBuf1 rfl
    have hZsS : slicePad (((tab ++ kMask) ++ ch ++ ([allH] ++ zs)) ++ oneOut)
        (xW.eval n + sW.eval n + 1) (majW.eval n) = zs := by
      have h1 : ((tab ++ kMask) ++ ch ++ [allH]).length = xW.eval n + sW.eval n + 1 := by
        simp only [List.length_append, List.length_singleton, xW, PolyExpr.eval, htab', hkm', hchL]
      have hre : ((tab ++ kMask) ++ ch ++ ([allH] ++ zs)) ++ oneOut =
          ((tab ++ kMask) ++ ch ++ [allH]) ++ (zs ++ oneOut) := by simp [List.append_assoc]
      rw [hre]; exact slicePad_midR h1 hzsL
    have hHitS : slicePad (((tab ++ kMask) ++ ch ++ ([allH] ++ zs)) ++ oneOut)
        (bodyIn.eval n) 1 = [oneOut.headD false] := by
      have hR := slicePad_append_right ((tab ++ kMask) ++ ch ++ ([allH] ++ zs)) oneOut
      rw [hInL, hOneL] at hR
      have hAt := congrArg (fun l => l.getD 0 false) hR
      simp only [slicePad, List.range_one, List.map_cons, List.map_nil, Nat.add_zero]
      rw [kw98p_getD_lt _ _ (by simp)] at hAt
      simp only [slicePad, List.getElem_map, List.getElem_range, Nat.add_zero] at hAt
      rw [hAt]; cases oneOut <;> rfl
    have hNewZS : slicePad (((tab ++ kMask) ++ ch ++ ([allH] ++ zs)) ++ oneOut) (bodyIn.eval n + 1) (P.ME.eval n) =
        slicePad oneOut 1 (P.ME.eval n) := by
      have hR := slicePad_append_right ((tab ++ kMask) ++ ch ++ ([allH] ++ zs)) oneOut
      rw [hInL, hOneL] at hR
      apply List.ext_getElem; · simp
      intro i hi _; have hi' : i < P.ME.eval n := by simpa using hi
      have hAt := congrArg (fun l => l.getD (1 + i) false) hR
      rw [kw98p_getD_lt _ _ (by simp; omega)] at hAt
      simp only [slicePad, List.getElem_map, List.getElem_range] at hAt ⊢
      rw [show bodyIn.eval n + 1 + i = bodyIn.eval n + (1 + i) by omega, hAt]
    simp only [PolyProg.eval, PolyExpr.eval, hAllS, hZsS, hHitS, hNewZS]
    have hAnd : binOpPad (· && ·) [allH] [oneOut.headD false] = [allH && oneOut.headD false] := by
      simp [binOpPad]
    rw [hAnd]
    have hOutL : ([allH && oneOut.headD false] ++
        slicePad (zs ++ slicePad oneOut 1 (P.ME.eval n)) (P.ME.eval n) (majW.eval n)).length =
        1 + majW.eval n := by simp; omega
    have hS := slicePad_self ([allH && oneOut.headD false] ++
      slicePad (zs ++ slicePad oneOut 1 (P.ME.eval n)) (P.ME.eval n) (majW.eval n))
    rw [hOutL] at hS; exact hS
  -- General FIFO queue shift induction over `r ≤ t`:
  have hFIFO : ∀ (rem : Nat) (acc : List Word)
      (G : Fin rem → Fin (P.qTriesE.eval n) → BinVec ((kw98HashW P).eval n))
      (allH : Bool), acc.length + rem = P.tE.eval n → (∀ w ∈ acc, w.length = P.ME.eval n) →
      let zs0 := slicePad [] 0 ((P.tE.eval n - acc.length) * P.ME.eval n) ++ acc.flatten
      let res := runRounds (fun s ch => slicePad (stepM.eval (kw98Oracle spec S) n
        ((tab ++ kMask) ++ ch ++ s)) 0 (1 + majW.eval n)) ([allH] ++ zs0)
        (fun i => List.ofFn ((chunkEquiv (P.qTriesE.eval n) ((kw98HashW P).eval n)).symm (G i)))
      res.length = 1 + majW.eval n ∧
      (∀ (hs : Fin rem → HashSpec M k),
        (∀ i, firstHit U (fun j => unpackHashSpec M k (List.ofFn (G i j))) = some (hs i)) →
        allH = true →
        res.headD false = true ∧
        ∃ tailZs : List Word, ∃ hTL : tailZs.length = rem,
          (∀ w ∈ tailZs, w.length = P.ME.eval n) ∧
          slicePad res 1 (majW.eval n) = (acc ++ tailZs).flatten ∧
          ∀ i : Fin rem, ∃ z : BinVec M, Isolates (hs i) H z ∧ tailZs[i.1]'(by omega) = List.ofFn z) := by
    intro rem
    induction rem with
    | zero =>
      intro acc G allH hSum hAccL
      have hAccLen : acc.length = P.tE.eval n := by omega
      have hFlatL : acc.flatten.length = majW.eval n := by
        have hSumRep : ∀ k : Nat, (List.replicate k (P.ME.eval n)).sum = k * P.ME.eval n := by
          intro k; induction k with
          | zero => simp
          | succ k ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]
        rw [List.length_flatten]
        have hM : acc.map List.length = List.replicate acc.length (P.ME.eval n) := by
          apply List.ext_getElem; · simp
          intro i hi _; simp [hAccL _ (List.getElem_mem _)]
        simp [hM, hSumRep, majW, kw98MajW, PolyExpr.eval, hAccLen]
      have hZs0 : slicePad [] 0 ((P.tE.eval n - acc.length) * P.ME.eval n) ++ acc.flatten = acc.flatten := by
        simp [hAccLen, slicePad]
      simp only [runRounds, hZs0]
      refine ⟨by simp [hFlatL]; omega, fun _ _ hA => ⟨by simp [hA], [], rfl, by simp, ?_, fun i => Fin.elim0 i⟩⟩
      have hSl := slicePad_append_right [allH] acc.flatten
      rw [hFlatL] at hSl; simpa using hSl
    | succ rem ih =>
      intro acc G allH hSum hAccL
      have hFlatL : acc.flatten.length = acc.length * P.ME.eval n := by
        have hSumRep : ∀ k : Nat, (List.replicate k (P.ME.eval n)).sum = k * P.ME.eval n := by
          intro k; induction k with
          | zero => simp
          | succ k ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]
        rw [List.length_flatten]
        have hM : acc.map List.length = List.replicate acc.length (P.ME.eval n) := by
          apply List.ext_getElem; · simp
          intro i hi _; simp [hAccL _ (List.getElem_mem _)]
        simp [hM, hSumRep]
      have hZs0L : (slicePad [] 0 ((P.tE.eval n - acc.length) * P.ME.eval n) ++ acc.flatten).length = majW.eval n := by
        simp only [List.length_append, slicePad_length, hFlatL, majW, kw98MajW, PolyExpr.eval]
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      simp only [runRounds]
      rw [hStep (G 0) allH _ hZs0L]
      set oneOut := (kw98SampleOneOracle spec S).eval (kw98Oracle spec S) n
        ((tab ++ kMask) ++ List.ofFn ((chunkEquiv (P.qTriesE.eval n) ((kw98HashW P).eval n)).symm (G 0)) ++
          slicePad [] 0 (1 + P.ME.eval n))
      set z0 := slicePad oneOut 1 (P.ME.eval n)
      have hShiftEq : slicePad ((slicePad [] 0 ((P.tE.eval n - acc.length) * P.ME.eval n) ++ acc.flatten) ++ z0)
          (P.ME.eval n) (majW.eval n) =
          slicePad [] 0 ((P.tE.eval n - (acc ++ [z0]).length) * P.ME.eval n) ++ (acc ++ [z0]).flatten := by
        have hRemEq : (P.tE.eval n - acc.length) * P.ME.eval n =
            P.ME.eval n + (P.tE.eval n - (acc ++ [z0]).length) * P.ME.eval n := by
          simp only [List.length_append, List.length_singleton]
          have h1 : P.tE.eval n - acc.length = 1 + (P.tE.eval n - (acc.length + 1)) := by omega
          rw [h1, Nat.add_mul, Nat.one_mul]
        have hSplitZ : slicePad [] 0 ((P.tE.eval n - acc.length) * P.ME.eval n) =
            slicePad [] 0 (P.ME.eval n) ++ slicePad [] 0 ((P.tE.eval n - (acc ++ [z0]).length) * P.ME.eval n) := by
          apply List.ext_getElem; · simp [hRemEq]
          intro i hi _
          by_cases h1 : i < P.ME.eval n
          · rw [List.getElem_append_left (by simp [h1])]; simp [slicePad]
          · rw [List.getElem_append_right (by simp; omega)]; simp [slicePad]
        have hRhsL : (slicePad [] 0 ((P.tE.eval n - (acc ++ [z0]).length) * P.ME.eval n) ++
            (acc ++ [z0]).flatten).length = majW.eval n := by
          simp only [List.length_append, slicePad_length, List.flatten_append,
            List.flatten_singleton, hFlatL, z0, majW, kw98MajW, PolyExpr.eval]
          have h1 : P.tE.eval n - (acc.length + 1) + acc.length + 1 = P.tE.eval n := by omega
          calc (P.tE.eval n - (acc.length + 1)) * P.ME.eval n + (acc.length * P.ME.eval n + P.ME.eval n)
              = (P.tE.eval n - (acc.length + 1) + acc.length + 1) * P.ME.eval n := by ring
            _ = P.tE.eval n * P.ME.eval n := by rw [h1]
        rw [hSplitZ]
        have hRe : (slicePad [] 0 (P.ME.eval n) ++
            slicePad [] 0 ((P.tE.eval n - (acc ++ [z0]).length) * P.ME.eval n) ++ acc.flatten) ++ z0 =
            slicePad [] 0 (P.ME.eval n) ++
              (slicePad [] 0 ((P.tE.eval n - (acc ++ [z0]).length) * P.ME.eval n) ++
                (acc ++ [z0]).flatten) := by
          simp [List.append_assoc, List.flatten_append]
        rw [hRe]
        have hR := slicePad_append_right (slicePad [] 0 (P.ME.eval n))
          (slicePad [] 0 ((P.tE.eval n - (acc ++ [z0]).length) * P.ME.eval n) ++ (acc ++ [z0]).flatten)
        rw [slicePad_length, hRhsL] at hR; exact hR
      rw [hShiftEq]
      have hRec := ih (acc ++ [z0]) (fun i => G i.succ) (allH && oneOut.headD false)
        (by simp; omega) (fun w hw => by
          rcases List.mem_append.mp hw with h1 | h2
          · exact hAccL w h1
          · rw [List.mem_singleton.mp h2]; exact slicePad_length ..)
      refine ⟨hRec.1, fun hs hHits hA => ?_⟩
      have hOne0 := (kw98SampleOneOracle_eval spec S n k tab kMask (G 0) hk htab hkm hMask).2 (hs 0) (hHits 0)
      have hA' : (allH && oneOut.headD false) = true := by rw [hA, hOne0.1]; rfl
      obtain ⟨hHead, tailZs, hTL, hTmem, hSl, hTiso⟩ := hRec.2 (fun i => hs i.succ) (fun i => hHits i.succ) hA'
      refine ⟨hHead, z0 :: tailZs, by simp [hTL], fun w hw => by
        rcases List.mem_cons.mp hw with rfl | h2
        · exact slicePad_length ..
        · exact hTmem w h2, by simpa [List.append_assoc] using hSl, fun i => ?_⟩
      refine Fin.cases ?_ (fun i' => ?_) i
      · exact hOne0.2
      · exact hTiso i'
  have hMain := hFIFO (P.tE.eval n) [] F true (by simp) (by simp)
  have hInitZs : slicePad [] 0 ((P.tE.eval n - ([] : List Word).length) * P.ME.eval n) ++ ([] : List Word).flatten =
      slicePad [] 0 (majW.eval n) := by simp [majW, kw98MajW, PolyExpr.eval]
  rw [hEv, ← hInitZs]
  refine ⟨hMain.1, fun hs hHits => ?_⟩
  obtain ⟨hHead, tailZs, hTL, hTmem, hSl, hTiso⟩ := hMain.2 hs hHits rfl
  refine ⟨hHead, fun i => ?_⟩
  obtain ⟨z, hIso, hAt⟩ := hTiso i
  refine ⟨z, hIso, ?_⟩
  rw [hSl, List.nil_append]
  have hFlatAt : ∀ (ws : List Word) (idx : Nat) (hi : idx < ws.length),
      (∀ w ∈ ws, w.length = P.ME.eval n) →
      slicePad ws.flatten (idx * P.ME.eval n) (P.ME.eval n) = ws[idx] := by
    intro ws
    induction ws with
    | nil => intro _ hi; simp at hi
    | cons w ws ih =>
      intro idx hi hW
      cases idx with
      | zero =>
        simp only [Nat.zero_mul, List.flatten_cons, List.getElem_cons_zero]
        exact slicePad_left_eq (hW w (List.mem_cons_self ..))
      | succ idx' =>
        simp only [List.flatten_cons, List.getElem_cons_succ]
        have h1 : (idx' + 1) * P.ME.eval n = P.ME.eval n + idx' * P.ME.eval n := by ring
        have hSl := slicePad_append_shift w ws.flatten (idx' * P.ME.eval n) (P.ME.eval n)
        rw [hW w (List.mem_cons_self ..)] at hSl
        rw [h1, hSl]
        exact ih idx' (by simpa using hi) (fun u hu => hW u (List.mem_cons_of_mem w hu))
  have hAt' : slicePad tailZs.flatten (i.1 * P.ME.eval n) (P.ME.eval n) = tailZs[i.1]'(by omega) :=
    hFlatAt tailZs i.1 (by omega) hTmem
  rw [hAt', hAt]

/-! ## Section 3: Executable Sharpness Witnesses -/

/-- **Sharpness Witness 1 (Factor-of-2 `GF(2)` Isolation Uniformity Tightness):**
At `M = 2`, `k = 2` (`2^k = 4`), and `H = {00, 01, 10}` (`|H| = 3`), every element `z ∈ H` is
isolated by exactly `9` of the `64` affine `GF(2)` hash functions `HashSpec 2 2`, witnessing the
exact factor-of-2 window `2^{-k} / 2 = 8/64 ≤ 9/64 ≤ 16/64 = 2^{-k}`. -/
theorem kw98_gf2_isolation_uniformity_witness :
    let z0 : BinVec 2 := fun _ => false
    let z1 : BinVec 2 := fun i => decide (i.1 = 1)
    let z2 : BinVec 2 := fun i => decide (i.1 = 0)
    let H : Finset (BinVec 2) := {z0, z1, z2}
    H.card = 3 ∧
    (∀ z ∈ H,
      (Finset.univ.filter fun h : HashSpec 2 2 => Isolates h H z).card = 9 ∧
      Fintype.card (HashSpec 2 2) ≤ 8 * (Finset.univ.filter fun h : HashSpec 2 2 => Isolates h H z).card ∧
      4 * (Finset.univ.filter fun h : HashSpec 2 2 => Isolates h H z).card ≤ Fintype.card (HashSpec 2 2)) := by
  decide

/-- **Sharpness Witness 2 (Self-Reducibility Certification Necessity):**
The constant-`true` circuit on `satSelfRedSpec` at `n = 1` agrees with `satLang` on two distinct
satisfiable formulas yet misclassifies a concrete unsatisfiable formula, and is therefore rejected
immediately by `¬ satSelfRedSpec.Consistent 1`. -/
theorem kw98_selfred_certification_necessity_witness :
    let N := satSelfRedSpec.inLen.eval 1
    let cBad : Circuit N := Circuit.constCircuit N true
    ∃ φ₁ φ₂ φ₃ : BinVec N,
      φ₁ ≠ φ₂ ∧
      cBad.eval φ₁ = satLang (List.ofFn φ₁) ∧
      cBad.eval φ₂ = satLang (List.ofFn φ₂) ∧
      cBad.eval φ₃ ≠ satLang (List.ofFn φ₃) ∧
      ¬ satSelfRedSpec.Consistent 1 cBad.eval := by
  let N := satSelfRedSpec.inLen.eval 1
  let cBad : Circuit N := Circuit.constCircuit N true
  -- `φ₁`: constant-true clause (`t0 = false, t1 = true` at bit `clOff + 1 = 3`), trivially SAT.
  let clOff := 2 * 1
  let φ₁ : BinVec N := fun i => decide (i.1 = clOff + 1)
  -- `φ₂`: free `x_0` (bit `0`) with literal `x_0` (`t0 = true, t1 = false` at bit `2`), SAT.
  let φ₂ : BinVec N := fun i => decide (i.1 = 0 ∨ i.1 = clOff)
  -- `φ₃`: all-false clause (`false ∨ false ∨ false`), UNSAT.
  let φ₃ : BinVec N := fun _ => false
  have hEv : ∀ φ : BinVec N, cBad.eval φ = true := fun _ => rfl
  have h1 : satLang (List.ofFn φ₁) = true := by decide
  have h2 : satLang (List.ofFn φ₂) = true := by decide
  have h3 : satLang (List.ofFn φ₃) = false := by decide
  have hNe : φ₁ ≠ φ₂ := by
    intro hEq
    have hAt := congrFun hEq ⟨clOff, by decide⟩
    simp [φ₁, φ₂] at hAt
  refine ⟨φ₁, φ₂, φ₃, hNe, by rw [hEv, h1], by rw [hEv, h2], by rw [hEv, h3]; decide, ?_⟩
  intro hCons
  have hAll := (selfRedConsistent_iff_eq_sat 1 cBad.eval).mp hCons φ₃
  rw [hEv, h3] at hAll; cases hAll

/-- **Sharpness Witness 3 (`3`-Sample Majority vs. Single-Sample Error):**
In a `4`-element hypothesis space with `1` bad hypothesis (single-sample error `1/4 = 8/32`),
`3`-sample majority voting reduces the bad-tuple fraction to `10/64 = 5/32 < 1/4`. -/
theorem kw98_majority_vs_single_sample_witness :
    let U : Finset (Fin 4) := Finset.univ
    let Bad : Finset (Fin 4) := {0}
    (majBadTuples 1 U Bad).card = 10 ∧
    U.card ^ 3 = 64 ∧
    (majBadTuples 1 U Bad).card * U.card < Bad.card * U.card ^ 3 := by
  decide

end PNP.KW98
