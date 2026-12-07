/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license.
See LICENSE for details.
-/

import PNP.KW98ApproxSamplingAndMajorityCore

/-!
# Köbler–Watanabe (1998) Self-Reducible Certified Circuit Learner Core

This module builds the concrete circuit-compilation, Boolean-formula self-reducibility,
Tseitin Cook–Levin reduction, and zero-error `ZPP^{NP}` circuit-learning core underlying
Johannes Köbler & Osamu Watanabe (1998), *"New Collapse Consequences of `NP` Having Small
Circuits"*, *SIAM Journal on Computing* **27**(3):632–646 (`doi:10.1137/s0097539795296206`;
preliminary version *22nd ICALP '95*, LNCS 944, pp. 196–207, `doi:10.1007/3-540-60084-1_74`).

## Contents

1. **Tagged `NP` Disjoint Unions & Compositional `OracleProg` Combinators:**
   Finite tagged disjoint unions of `InNP` languages, sequential `OracleProg.seq`, and
   iterated chunk-folding `OracleProg.repeat`.
2. **`PolyProg` → Fan-in-2 `Circuit` Compilation:**
   Constructive uniform compilation of every `PolyProg` to a well-formed polynomial-size
   fan-in-2 `Circuit`, yielding `inP_subset_inPPoly` and prefix hardwiring.
3. **Concrete `3-CNF` (`CNF3`), Constructive Tseitin Cook–Levin, & `SelfRedSpec`:**
   Fixed-width extended `3-CNF` formulas with bit-length-preserving head-variable substitution,
   `satLang ∈ InNP`, constructive Tseitin compilation (`sat_in_ppoly_iff_np_in_ppoly`), and
   the unified `SelfRedSpec` zero-error certification theorem.
4. **Circuit Encoding, Majority Circuits, & `PolyProg` Circuit Evaluation:**
   Fixed-width binary encoding of fan-in-2 circuits, DP-based fan-in-2 majority circuits
   `Circuit.maj`, and `evalCircuitProg`.
5. **The `ZPP^{NP}` Certified Circuit Learner:**
   Pure-`ℕ` exact rejection-sampling uniformity and the full `ZPP^{NP}` learner achieving
   unconditional zero error and success probability `≥ 1/2` whenever the target admits
   polynomial-size circuits.
-/

namespace PNP.KW98

/-! ## Section 1: Tagged `NP` Disjoint Unions & Compositional `OracleProg` Combinators -/

/-- Tagged disjoint union of `2 ^ tagBits` languages: a word of length `< tagBits` is rejected;
otherwise the leading `tagBits` bits select which component language decides the payload. -/
def taggedUnionLang (tagBits : Nat) (Ls : Fin (2 ^ tagBits) → Lang) : Lang :=
  fun x =>
    if tagBits ≤ x.length then
      let t := bitsToNat (slicePad x 0 tagBits)
      if h : t < 2 ^ tagBits then Ls ⟨t, h⟩ (x.drop tagBits) else false
    else false

/-- `PolyProg` testing whether `slicePad xs off len = target` (single-bit output). -/
def eqConstBitsProg (off len : Nat) (target : List Bool) : PolyProg :=
  .reduceAnd (.bitNot (.bitXor (.slice (.const off) (.const len)) (.constBits target)))

/-- `binOpPad` lookup at an in-bounds index `i < a.length`. -/
theorem binOpPad_getElem (op : Bool → Bool → Bool) (a b : List Bool) (i : Nat)
    (hi : i < (binOpPad op a b).length) :
    (binOpPad op a b)[i] = op (a.getD i false) (b.getD i false) := by
  simp [binOpPad]

/-- `eqConstBitsProg` returns `[true]` iff `slicePad xs off len = target` (when `target.length = len`). -/
theorem eqConstBitsProg_eval (off len : Nat) (target : List Bool) (ht : target.length = len)
    (n : Nat) (xs : List Bool) :
    (eqConstBitsProg off len target).eval n xs = [decide (slicePad xs off len = target)] := by
  simp only [eqConstBitsProg, PolyProg.bitXor, PolyProg.bitOr, PolyProg.eval, PolyExpr.eval,
    List.cons.injEq, and_true]
  set s := slicePad xs off len
  have hsLen : s.length = len := slicePad_length ..
  set res := (binOpPad (· && ·)
    ((binOpPad (· && ·) (s.map (! ·)) (target.map (! ·))).map (! ·))
    ((binOpPad (· && ·) s target).map (! ·))).map (! ·)
  have hResLen : res.length = len := by simp [res, hsLen]
  have hElem : ∀ i (hi : i < len),
      res[i]'(by omega) = (s[i]'(by omega) == target[i]'(by omega)) := by
    intro i hi
    have hsi : i < s.length := by omega
    have hti : i < target.length := by omega
    have hget : ∀ (l : List Bool) (h : i < l.length), l.getD i false = l[i]'h := fun l h => by
      simp [List.getD_eq_getElem?_getD, h]
    simp only [res, List.getElem_map, binOpPad_getElem]
    rw [hget _ (by simp [hsLen, hi]), hget _ (by simp [hsLen, hi])]
    simp only [List.getElem_map, binOpPad_getElem]
    rw [hget _ (by simp [hsLen, hi]), hget _ (by simp [ht, hi]), hget s hsi, hget target hti]
    simp only [List.getElem_map]
    cases s[i] <;> cases target[i] <;> rfl
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro hall
    apply List.ext_getElem (by omega)
    intro i h1 h2
    have hmem : res[i]'(by omega) = true := hall _ (List.getElem_mem (by omega))
    rw [hElem i (by omega)] at hmem
    simpa using hmem
  · intro heq b hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have hi' : i < len := by omega
    rw [hElem i hi']
    simp [heq]

/-- Helper combining a list of `(tag, verifier)` pairs into a single `PolyProg` selector. -/
private def selectTagProg (tagBits : Nat) : List (Nat × PolyProg) → PolyProg
  | [] => .constBits [false]
  | (t, v) :: rest =>
    .mux (eqConstBitsProg 0 tagBits (natToBits tagBits t)) v (selectTagProg tagBits rest)

/-- Evaluating `selectTagProg` on a word whose `tagBits`-prefix encodes `t₀ < 2^tagBits` runs
the matching verifier. -/
private theorem selectTagProg_eval (tagBits : Nat) (n : Nat) (xs : List Bool)
    (pairs : List (Nat × PolyProg))
    (h1 : ∀ p ∈ pairs, (p.2.eval n xs).length = 1)
    (hBound : ∀ p ∈ pairs, p.1 < 2 ^ tagBits)
    (hNodup : (pairs.map Prod.fst).Nodup) :
    (selectTagProg tagBits pairs).eval n xs =
      match pairs.find? (fun p => p.1 == bitsToNat (slicePad xs 0 tagBits)) with
      | some (_, v) => v.eval n xs
      | none => [false] := by
  induction pairs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨t, v⟩
    simp only [List.map_cons, List.nodup_cons] at hNodup
    simp only [selectTagProg, PolyProg.eval, List.find?_cons]
    rw [eqConstBitsProg_eval 0 tagBits (natToBits tagBits t) (natToBits_length ..) n xs]
    simp only [List.headD_cons]
    have htLt : t < 2 ^ tagBits := hBound (t, v) (by simp)
    have hEqIff : slicePad xs 0 tagBits = natToBits tagBits t ↔
        t = bitsToNat (slicePad xs 0 tagBits) := by
      constructor
      · intro h; rw [h, bitsToNat_natToBits htLt]
      · intro h
        rw [h]
        have hlen : (slicePad xs 0 tagBits).length = tagBits := slicePad_length ..
        have hrt := natToBits_bitsToNat (slicePad xs 0 tagBits)
        rw [hlen] at hrt
        exact hrt.symm
    by_cases heq : t = bitsToNat (slicePad xs 0 tagBits)
    · have hs : slicePad xs 0 tagBits = natToBits tagBits t := hEqIff.mpr heq
      have hbeq : (t == bitsToNat (slicePad xs 0 tagBits)) = true := beq_iff_eq.mpr heq
      rw [decide_eq_true hs, hbeq]; rfl
    · have hs : slicePad xs 0 tagBits ≠ natToBits tagBits t := fun h => heq (hEqIff.mp h)
      have hbeq : (t == bitsToNat (slicePad xs 0 tagBits)) = false := beq_false_of_ne heq
      have hv1 : (v.eval n xs).length = 1 := h1 (t, v) (by simp)
      have htl := ih (fun p hp => h1 p (by simp [hp])) (fun p hp => hBound p (by simp [hp])) hNodup.2
      rw [decide_eq_false hs, hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, hv1]
      rw [htl]
      cases hf : tl.find? (fun p => p.1 == bitsToNat (slicePad xs 0 tagBits)) with
      | none => rfl
      | some p =>
        have hpmem : p ∈ tl := List.mem_of_find?_eq_some hf
        have hp1 : (p.2.eval n xs).length = 1 := h1 p (by simp [hpmem])
        rw [← hp1, slicePad_self]

/-- Helper: `PolyBound` dominating the maximum of a finite family of `PolyBound`s. -/
def maxPolyBound {K : Nat} (ws : Fin K → PolyBound) : PolyBound :=
  { coeff := (List.finRange K).foldl (fun acc i => max acc (ws i).coeff) 1
    deg := (List.finRange K).foldl (fun acc i => max acc (ws i).deg) 0 }

/-- `maxPolyBound ws` dominates every `(ws i).eval n`. -/
theorem eval_le_maxPolyBound {K : Nat} (ws : Fin K → PolyBound) (i : Fin K) (n : Nat) :
    (ws i).eval n ≤ (maxPolyBound ws).eval n := by
  have hFoldMax : ∀ {α : Type} (f : α → Nat) (l : List α) (init : Nat),
      init ≤ l.foldl (fun acc a => max acc (f a)) init ∧
      ∀ a ∈ l, f a ≤ l.foldl (fun acc a => max acc (f a)) init := by
    intro α f l
    induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons a t ih =>
      intro init
      obtain ⟨h1, h2⟩ := ih (max init (f a))
      refine ⟨le_trans (Nat.le_max_left ..) h1, fun b hb => ?_⟩
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hmem
      · exact le_trans (Nat.le_max_right ..) h1
      · exact h2 b hmem
  have hc : (ws i).coeff ≤ (maxPolyBound ws).coeff :=
    (hFoldMax (fun j => (ws j).coeff) (List.finRange K) 1).2 i (List.mem_finRange i)
  have hd : (ws i).deg ≤ (maxPolyBound ws).deg :=
    (hFoldMax (fun j => (ws j).deg) (List.finRange K) 0).2 i (List.mem_finRange i)
  exact Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) hd)

/-- Every finite tagged disjoint union of `InNP` languages lies in `InNP`. -/
theorem inNP_taggedUnionLang (tagBits : Nat) (Ls : Fin (2 ^ tagBits) → Lang)
    (hLs : ∀ t, InNP (Ls t)) : InNP (taggedUnionLang tagBits Ls) := by
  choose Vs ws hVs using hLs
  let wMax : PolyBound := maxPolyBound ws
  let wTag : PolyBound := PolyBound.const tagBits
  let verifAt (t : Fin (2 ^ tagBits)) : PolyProg :=
    let inner : PolyProg :=
      .comp (.concat (.slice (.const tagBits) .varN)
          (.slice (.add .varN (.const tagBits)) (ws t).toPolyExpr))
        (.comp (Vs t) (.slice (.const 0) (.const 1)))
    .onSplit wTag [wMax] inner
  let bigPairs : List (Nat × PolyProg) :=
    (List.finRange (2 ^ tagBits)).map fun t => (t.1, verifAt t)
  let hasTag : PolyProg := .onSplit wTag [] (.constBits [true])
  let V : PolyProg := .mux hasTag (selectTagProg tagBits bigPairs) (.constBits [false])
  refine ⟨V, wMax, fun x => ?_⟩
  let tVal := bitsToNat (slicePad x 0 tagBits)
  have htLt : tVal < 2 ^ tagBits := by
    have h := bitsToNat_lt_two_pow (slicePad x 0 tagBits)
    simpa [slicePad_length] using h
  let tFin : Fin (2 ^ tagBits) := ⟨tVal, htLt⟩
  have hFind : bigPairs.find? (fun p => p.1 == tVal) = some (tVal, verifAt tFin) := by
    have hmem : (tVal, verifAt tFin) ∈ bigPairs :=
      List.mem_map.mpr ⟨tFin, List.mem_finRange tFin, rfl⟩
    cases hopt : bigPairs.find? (fun p => p.1 == tVal) with
    | none =>
      have hfalse := List.find?_eq_none.mp hopt _ hmem
      simp at hfalse
    | some p =>
      have hpmem := List.mem_of_find?_eq_some hopt
      have hpeq : p.1 = tVal := by simpa using List.find?_some hopt
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hpmem
      have hj : j = tFin := Fin.ext hpeq
      subst hj; rfl
  have hNodup : (bigPairs.map Prod.fst).Nodup := by
    have hmap : bigPairs.map Prod.fst = (List.finRange (2 ^ tagBits)).map Fin.val := by
      simp [bigPairs, List.map_map, Function.comp_def]
    rw [hmap]
    exact (List.nodup_finRange _).map (fun _ _ h => Fin.ext h)
  have hBound : ∀ p ∈ bigPairs, p.1 < 2 ^ tagBits := by
    intro p hp; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp; exact j.2
  by_cases hlen : tagBits ≤ x.length
  · have hTagVal : taggedUnionLang tagBits Ls x = Ls tFin (x.drop tagBits) := by
      simp [taggedUnionLang, hlen, tVal, htLt, tFin]
    rw [hTagVal]
    let m := x.length - tagBits
    have hsp : findSplit wTag x.length = some m := by
      rw [findSplit_eq_some_iff]; simp [wTag, m]; omega
    have hdropLen : (x.drop tagBits).length = m := by simp [m]
    have hEval : ∀ y : BinVec (wMax.eval x.length),
        V.acceptsAt x.length (x ++ List.ofFn y) =
          (Vs tFin).acceptsAt m (x.drop tagBits ++
            List.ofFn (fun i : Fin ((ws tFin).eval m) =>
              y ⟨i.1, lt_of_lt_of_le i.2 (le_trans (eval_le_maxPolyBound ws tFin m)
                (PolyBound.eval_mono wMax (by omega : m ≤ x.length)))⟩)) := by
      intro y
      have hhasTag : hasTag.eval x.length (x ++ List.ofFn y) = [true] := by
        simp [hasTag, PolyProg.eval, hsp]
      have hslX : slicePad (x ++ List.ofFn y) 0 tagBits = slicePad x 0 tagBits :=
        slicePad_append_prefix x _ hlen
      have hBig1 : ∀ p ∈ bigPairs, (p.2.eval x.length (x ++ List.ofFn y)).length = 1 := by
        intro p hp; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
        simp [verifAt, PolyProg.eval, hsp]
      simp only [PolyProg.acceptsAt, V, PolyProg.eval, hhasTag, List.headD_cons, ↓reduceIte]
      rw [selectTagProg_eval tagBits x.length (x ++ List.ofFn y) bigPairs hBig1 hBound hNodup]
      rw [hslX, hFind]
      simp only [verifAt, PolyProg.eval, PolyExpr.eval, PolyBound.eval_toPolyExpr, hsp,
        unpackSplitBlocks, List.append_nil, List.headD_cons]
      have hspX : slicePad (x ++ List.ofFn y) 0 x.length = x := slicePad_append_left x _
      have hspY : slicePad (x ++ List.ofFn y) x.length (wMax.eval m) =
          slicePad (List.ofFn y) 0 (wMax.eval m) := slicePad_append_shift_zero x _ _
      rw [hspX, hspY]
      have hPay : slicePad (x ++ slicePad (List.ofFn y) 0 (wMax.eval m)) tagBits m = x.drop tagBits := by
        apply List.ext_getElem
        · simp [m]
        · intro i h1 _
          have hi : i < m := by simpa using h1
          have hlt : tagBits + i < x.length := by omega
          simp [slicePad, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
            List.getElem?_eq_getElem hlt]
      have hWit : slicePad (x ++ slicePad (List.ofFn y) 0 (wMax.eval m)) (m + tagBits)
          ((ws tFin).eval m) =
          List.ofFn (fun i : Fin ((ws tFin).eval m) =>
            y ⟨i.1, lt_of_lt_of_le i.2 (le_trans (eval_le_maxPolyBound ws tFin m)
              (PolyBound.eval_mono wMax (by omega : m ≤ x.length)))⟩) := by
        have hxl : x.length = m + tagBits := by omega
        rw [← hxl, slicePad_append_shift_zero]
        apply List.ext_getElem
        · simp
        · intro i h1 _
          have hi : i < (ws tFin).eval m := by simpa using h1
          have hiM : i < wMax.eval m := lt_of_lt_of_le hi (eval_le_maxPolyBound ws tFin m)
          have hiX : i < wMax.eval x.length :=
            lt_of_lt_of_le hiM (PolyBound.eval_mono wMax (by omega : m ≤ x.length))
          simp [slicePad, List.getD_eq_getElem?_getD, hiM, hiX]
      rw [hPay, hWit]
      cases (Vs tFin).eval m (x.drop tagBits ++ List.ofFn (fun i : Fin ((ws tFin).eval m) =>
          y ⟨i.1, lt_of_lt_of_le i.2 (le_trans (eval_le_maxPolyBound ws tFin m)
            (PolyBound.eval_mono wMax (by omega : m ≤ x.length)))⟩)) <;>
        simp [slicePad, List.range_one]
    rw [hVs tFin (x.drop tagBits)]
    constructor
    · rintro ⟨w, hw⟩
      have hle : (ws tFin).eval m ≤ wMax.eval x.length :=
        le_trans (eval_le_maxPolyBound ws tFin m) (PolyBound.eval_mono wMax (by omega : m ≤ x.length))
      let y : BinVec (wMax.eval x.length) :=
        fun i => if h : i.1 < (ws tFin).eval m then w ⟨i.1, by simpa [hdropLen] using h⟩ else false
      refine ⟨y, ?_⟩
      rw [hEval y]
      have hwEq : (List.ofFn (fun i : Fin ((ws tFin).eval m) =>
          y ⟨i.1, lt_of_lt_of_le i.2 hle⟩)) = List.ofFn w := by
        apply List.ext_getElem
        · simp [hdropLen]
        · intro i h1 _; simp [y]
      rw [hwEq]; simpa [hdropLen] using hw
    · rintro ⟨y, hy⟩
      rw [hEval y] at hy
      have hle : (ws tFin).eval m ≤ wMax.eval x.length :=
        le_trans (eval_le_maxPolyBound ws tFin m) (PolyBound.eval_mono wMax (by omega : m ≤ x.length))
      let w : BinVec ((ws tFin).eval (x.drop tagBits).length) :=
        fun i => y ⟨i.1, lt_of_lt_of_le (by simpa [hdropLen] using i.2) hle⟩
      refine ⟨w, ?_⟩
      have hwEq : List.ofFn w = List.ofFn (fun i : Fin ((ws tFin).eval m) =>
          y ⟨i.1, lt_of_lt_of_le i.2 hle⟩) := by
        apply List.ext_getElem
        · simp [hdropLen]
        · intro i h1 _; simp [w]
      rw [hwEq, hdropLen]; exact hy
  · have hTagVal : taggedUnionLang tagBits Ls x = false := by simp [taggedUnionLang, hlen]
    rw [hTagVal]
    have hsp : findSplit wTag x.length = none := by
      cases h : findSplit wTag x.length with
      | none => rfl
      | some m =>
        have heq := (findSplit_eq_some_iff wTag x.length m).mp h
        simp [wTag] at heq; omega
    simp only [Bool.false_eq_true, false_iff, not_exists]
    intro y
    have hhasTag : hasTag.eval x.length (x ++ List.ofFn y) = [false] := by
      simp [hasTag, PolyProg.eval, hsp]
    have hBigLen : ((selectTagProg tagBits bigPairs).eval x.length (x ++ List.ofFn y)).length = 1 := by
      have hBig1 : ∀ p ∈ bigPairs, (p.2.eval x.length (x ++ List.ofFn y)).length = 1 := by
        intro p hp; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
        simp [verifAt, PolyProg.eval, hsp]
      rw [selectTagProg_eval tagBits x.length (x ++ List.ofFn y) bigPairs hBig1 hBound hNodup]
      cases hf : bigPairs.find? _ with
      | none => rfl
      | some p => exact hBig1 p (List.mem_of_find?_eq_some hf)
    simp [PolyProg.acceptsAt, V, PolyProg.eval, hhasTag, hBigLen, slicePad, List.range_one]

/-- Helper: splitting an `oracleLoopAux` run into two consecutive phases `a + b`. -/
theorem oracleLoopAux_add (M : OracleProg) (O : Lang) (n : Nat) (xs : List Bool)
    (a b : Nat) (s : List Bool) :
    oracleLoopAux M O n xs (a + b) s = oracleLoopAux M O n xs b (oracleLoopAux M O n xs a s) := by
  induction a generalizing s with
  | zero => simp [oracleLoopAux]
  | succ a ih =>
    have h : a + 1 + b = (a + b) + 1 := by omega
    rw [h, oracleLoopAux, oracleLoopAux, ih]

/-- **Sequential Oracle Composition (`OracleProg.seq`):**
Given `M₁, M₂ : OracleProg` sharing oracle query length `qLen`, where `M₁` takes an input of
width `inW` and produces a state of width `midW`, and `M₂` takes `(origInput ++ midState)` of
width `inW + midW`, `OracleProg.seq inW midW M₁ M₂` runs `M₁` followed by `M₂` inside a single
flat `OracleProg`. -/
def OracleProg.seq (inW midW : PolyExpr) (M₁ M₂ : OracleProg) : OracleProg :=
  let Q₁ := M₁.queryCount
  let Q₁1 := PolyExpr.add Q₁ (.const 1)
  let S₁ := M₁.stateLen
  let S₂ := M₂.stateLen
  -- State layout: `phase (1) ++ cnt (Q₁ + 1) ++ mid (midW) ++ s1 (S₁) ++ s2 (S₂)`:
  let offPhase := inW
  let offCnt := PolyExpr.add inW (.const 1)
  let offMid := PolyExpr.add offCnt Q₁1
  let offS1 := PolyExpr.add offMid midW
  let offS2 := PolyExpr.add offS1 S₁
  let offAns := PolyExpr.add offS2 S₂
  let xIn := PolyProg.slice (.const 0) inW
  let ph := PolyProg.slice offPhase (.const 1)
  let cnt := PolyProg.slice offCnt Q₁1
  let isTrans := PolyProg.slice (PolyExpr.add offCnt Q₁) (.const 1)
  let mid := PolyProg.slice offMid midW
  let s1 := PolyProg.slice offS1 S₁
  let s2 := PolyProg.slice offS2 S₂
  let ans := PolyProg.slice offAns (.const 1)
  let cnt0 := PolyProg.comp (.constBits [true]) (.slice (.const 0) Q₁1)
  let s10 := PolyProg.comp (.comp xIn M₁.initProg) (.slice (.const 0) S₁)
  let zMid := PolyProg.comp (.constBits []) (.slice (.const 0) midW)
  let zS2 := PolyProg.comp (.constBits []) (.slice (.const 0) S₂)
  let initP := PolyProg.concat (.constBits [false]) (.concat cnt0 (.concat zMid (.concat s10 zS2)))
  let q1 := PolyProg.comp (.comp (.concat xIn s1) M₁.queryProg) (.slice (.const 0) M₁.queryLen)
  let q2 := PolyProg.comp (.comp (.concat (.concat xIn mid) s2) M₂.queryProg)
    (.slice (.const 0) M₁.queryLen)
  let queryP := PolyProg.mux ph q2 q1
  -- Phase 0 normal step:
  let nextCnt := PolyProg.comp (.concat (.constBits [false]) cnt) (.slice (.const 0) Q₁1)
  let nextS1 := PolyProg.comp (.comp (.concat xIn (.concat s1 ans)) M₁.stepProg) (.slice (.const 0) S₁)
  let stPh0Norm := PolyProg.concat (.constBits [false])
    (.concat nextCnt (.concat mid (.concat nextS1 s2)))
  -- Phase 0 → Phase 1 transition step:
  let midOut := PolyProg.comp (.comp (.concat xIn s1) M₁.outProg) (.slice (.const 0) midW)
  let s2Init := PolyProg.comp (.comp (.concat xIn midOut) M₂.initProg) (.slice (.const 0) S₂)
  let stTrans := PolyProg.concat (.constBits [true])
    (.concat cnt (.concat midOut (.concat s1 s2Init)))
  -- Phase 1 step:
  let nextS2 := PolyProg.comp (.comp (.concat (.concat xIn mid) (.concat s2 ans)) M₂.stepProg)
    (.slice (.const 0) S₂)
  let stPh1 := PolyProg.concat (.constBits [true])
    (.concat cnt (.concat mid (.concat s1 nextS2)))
  { queryCount := .add Q₁1 M₂.queryCount
    queryLen := M₁.queryLen
    stateLen := .add (.const 1) (.add Q₁1 (.add midW (.add S₁ S₂)))
    initProg := initP
    queryProg := queryP
    stepProg := .mux ph stPh1 (.mux isTrans stTrans stPh0Norm)
    outProg := .comp (.concat (.concat xIn mid) s2) M₂.outProg }

/-- Local one-hot helper for `OracleProg` combinator proofs. -/
private def ohVec (pos len : Nat) : List Bool :=
  (List.range len).map fun i => decide (i = pos)

@[simp] private theorem ohVec_length (pos len : Nat) : (ohVec pos len).length = len := by
  simp [ohVec]

private theorem ohVec_getD (pos len i : Nat) :
    (ohVec pos len).getD i false = if i < len then decide (i = pos) else false := by
  unfold ohVec; by_cases hi : i < len <;> simp [List.getD_eq_getElem?_getD, hi]

private theorem slicePad_false_cons_ohVec (pos len : Nat) :
    slicePad (false :: ohVec pos len) 0 len = ohVec (pos + 1) len := by
  apply List.ext_getElem
  · simp
  · intro i h1 _
    have hi : i < len := by simpa using h1
    simp only [slicePad, ohVec, List.getElem_map, List.getElem_range, Nat.zero_add]
    cases i with
    | zero => simp
    | succ i' =>
      have hi' : i' < len := by omega
      simp [List.getD_eq_getElem?_getD, hi']

private theorem slicePad_true_ohVec_zero (k : Nat) :
    slicePad [true] 0 (k + 1) = ohVec 0 (k + 1) := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp only [slicePad, ohVec, List.getElem_map, List.getElem_range, Nat.zero_add]
    cases i <;> simp

/-- Exact semantics of `OracleProg.seq`: runs `M₁` on `xs`, passes its `midW`-truncated output
together with `xs` into `M₂`, and returns `M₂`'s output. -/
theorem OracleProg.seq_eval (inW midW : PolyExpr) (M₁ M₂ : OracleProg)
    (hqLen : M₂.queryLen = M₁.queryLen) (O : Lang) (n : Nat) (xs : List Bool)
    (hxs : xs.length = inW.eval n) :
    (OracleProg.seq inW midW M₁ M₂).eval O n xs =
      M₂.eval O n (xs ++ slicePad (M₁.eval O n xs) 0 (midW.eval n)) := by
  let Q₁ := M₁.queryCount.eval n
  let S₁ := M₁.stateLen.eval n
  let S₂ := M₂.stateLen.eval n
  let mW := midW.eval n
  let iW := inW.eval n
  let Mseq := OracleProg.seq inW midW M₁ M₂
  have hStW : Mseq.stateLen.eval n = 1 + (Q₁ + 1 + (mW + (S₁ + S₂))) := by
    simp [Mseq, OracleProg.seq, PolyExpr.eval, Q₁, S₁, S₂, mW]
  -- Helper slicing a full buffer `xs ++ [ph] ++ cnt ++ mid ++ s1 ++ s2 ++ tail`:
  have hSlices : ∀ (ph : Bool) (cnt mid s1 s2 tail : List Bool),
      cnt.length = Q₁ + 1 → mid.length = mW → s1.length = S₁ → s2.length = S₂ →
      let buf := xs ++ ([ph] ++ cnt ++ mid ++ s1 ++ s2) ++ tail
      slicePad buf 0 iW = xs ∧
      slicePad buf iW 1 = [ph] ∧
      slicePad buf (iW + 1) (Q₁ + 1) = cnt ∧
      slicePad buf (iW + 1 + (Q₁ + 1)) mW = mid ∧
      slicePad buf (iW + 1 + (Q₁ + 1) + mW) S₁ = s1 ∧
      slicePad buf (iW + 1 + (Q₁ + 1) + mW + S₁) S₂ = s2 ∧
      slicePad buf (iW + 1 + (Q₁ + 1) + mW + S₁ + S₂) 1 = slicePad tail 0 1 := by
    intro ph cnt mid s1 s2 tail hc hm h1 h2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hre : xs ++ ([ph] ++ cnt ++ mid ++ s1 ++ s2) ++ tail =
          xs ++ (([ph] ++ cnt ++ mid ++ s1 ++ s2) ++ tail) := by simp [List.append_assoc]
      have hl : xs.length = iW := hxs
      rw [hre, ← hl, slicePad_append_left]
    · have hre : xs ++ ([ph] ++ cnt ++ mid ++ s1 ++ s2) ++ tail =
          xs ++ ([ph] ++ (cnt ++ mid ++ s1 ++ s2 ++ tail)) := by simp [List.append_assoc]
      have hl : xs.length = iW := hxs
      rw [hre, ← hl, slicePad_append_shift_zero]; simp [slicePad, List.range_one]
    · have hre : xs ++ ([ph] ++ cnt ++ mid ++ s1 ++ s2) ++ tail =
          (xs ++ [ph]) ++ (cnt ++ (mid ++ s1 ++ s2 ++ tail)) := by simp [List.append_assoc]
      have hl : (xs ++ [ph]).length = iW + 1 := by simp [hxs, iW]
      rw [hre, ← hl, slicePad_append_shift_zero, ← hc, slicePad_append_left]
    · have hre : xs ++ ([ph] ++ cnt ++ mid ++ s1 ++ s2) ++ tail =
          (xs ++ [ph] ++ cnt) ++ (mid ++ (s1 ++ s2 ++ tail)) := by simp [List.append_assoc]
      have hl : (xs ++ [ph] ++ cnt).length = iW + 1 + (Q₁ + 1) := by simp [hxs, iW, hc]; omega
      rw [hre, ← hl, slicePad_append_shift_zero, ← hm, slicePad_append_left]
    · have hre : xs ++ ([ph] ++ cnt ++ mid ++ s1 ++ s2) ++ tail =
          (xs ++ [ph] ++ cnt ++ mid) ++ (s1 ++ (s2 ++ tail)) := by simp [List.append_assoc]
      have hl : (xs ++ [ph] ++ cnt ++ mid).length = iW + 1 + (Q₁ + 1) + mW := by
        simp [hxs, iW, hc, hm]; omega
      rw [hre, ← hl, slicePad_append_shift_zero, ← h1, slicePad_append_left]
    · have hre : xs ++ ([ph] ++ cnt ++ mid ++ s1 ++ s2) ++ tail =
          (xs ++ [ph] ++ cnt ++ mid ++ s1) ++ (s2 ++ tail) := by simp [List.append_assoc]
      have hl : (xs ++ [ph] ++ cnt ++ mid ++ s1).length = iW + 1 + (Q₁ + 1) + mW + S₁ := by
        simp [hxs, iW, hc, hm, h1]; omega
      rw [hre, ← hl, slicePad_append_shift_zero, ← h2, slicePad_append_left]
    · have hre : xs ++ ([ph] ++ cnt ++ mid ++ s1 ++ s2) ++ tail =
          (xs ++ [ph] ++ cnt ++ mid ++ s1 ++ s2) ++ tail := by simp [List.append_assoc]
      have hl : (xs ++ [ph] ++ cnt ++ mid ++ s1 ++ s2).length =
          iW + 1 + (Q₁ + 1) + mW + S₁ + S₂ := by simp [hxs, iW, hc, hm, h1, h2]; omega
      rw [hre, ← hl, slicePad_append_shift_zero]
  -- Phase 1 loop: runs `M₂` cleanly for `k` steps while keeping `cnt`, `mid`, `s1` fixed.
  have hPh1 : ∀ (k : Nat) (cnt mid s1 s2 : List Bool),
      cnt.length = Q₁ + 1 → mid.length = mW → s1.length = S₁ → s2.length = S₂ →
      oracleLoopAux Mseq O n xs k ([true] ++ cnt ++ mid ++ s1 ++ s2) =
        [true] ++ cnt ++ mid ++ s1 ++ oracleLoopAux M₂ O n (xs ++ mid) k s2 := by
    intro k
    induction k with
    | zero => intro cnt mid s1 s2 _ _ _ _; rfl
    | succ k ih =>
      intro cnt mid s1 s2 hc hm h1 h2
      rw [oracleLoopAux]; conv_rhs => rw [oracleLoopAux]
      obtain ⟨hX, hP, _, hM, _, hS2, _⟩ := hSlices true cnt mid s1 s2 [] hc hm h1 h2
      simp only [List.append_nil] at hX hP hM hS2
      have hQEq : slicePad (Mseq.queryProg.eval n (xs ++ ([true] ++ cnt ++ mid ++ s1 ++ s2))) 0
          (Mseq.queryLen.eval n) =
          slicePad (M₂.queryProg.eval n (xs ++ mid ++ s2)) 0 (M₂.queryLen.eval n) := by
        simp only [Mseq, OracleProg.seq, PolyProg.eval, PolyExpr.eval]
        change slicePad (if (slicePad (xs ++ ([true] ++ cnt ++ mid ++ s1 ++ s2)) iW 1).headD false = true
          then slicePad (M₂.queryProg.eval n ((slicePad _ 0 iW ++ slicePad _ (iW + 1 + (Q₁ + 1)) mW) ++
            slicePad _ (iW + 1 + (Q₁ + 1) + mW + S₁) S₂)) 0 (M₁.queryLen.eval n) else _) 0
          (M₁.queryLen.eval n) = _
        rw [hP, hX, hM, hS2, hqLen]
        simp only [List.headD_cons, ↓reduceIte]
        simpa using slicePad_self (slicePad (M₂.queryProg.eval n (xs ++ mid ++ s2)) 0 (M₁.queryLen.eval n))
      rw [hQEq, hStW]
      set ansBit := O (slicePad (M₂.queryProg.eval n (xs ++ mid ++ s2)) 0 (M₂.queryLen.eval n))
      obtain ⟨hX', hP', hC', hM', hS1', hS2', hA'⟩ :=
        hSlices true cnt mid s1 s2 [ansBit] hc hm h1 h2
      have hStep : slicePad (Mseq.stepProg.eval n (xs ++ ([true] ++ cnt ++ mid ++ s1 ++ s2) ++ [ansBit]))
          0 (1 + (Q₁ + 1 + (mW + (S₁ + S₂)))) =
          [true] ++ cnt ++ mid ++ s1 ++
            slicePad (M₂.stepProg.eval n (xs ++ mid ++ s2 ++ [ansBit])) 0 S₂ := by
        simp only [Mseq, OracleProg.seq, PolyProg.eval, PolyExpr.eval]
        change slicePad (if (slicePad _ iW 1).headD false = true then _ else _) 0 _ = _
        rw [hP', hX', hC', hM', hS1', hS2', hA']
        have ha1 : slicePad [ansBit] 0 1 = [ansBit] := rfl
        rw [ha1]
        have hlen : ([true] ++ (cnt ++ (mid ++ (s1 ++
            slicePad (M₂.stepProg.eval n (xs ++ mid ++ (s2 ++ [ansBit]))) 0 S₂)))).length =
            1 + (Q₁ + 1 + (mW + (S₁ + S₂))) := by simp [hc, hm, h1]; omega
        simp only [List.headD_cons, ↓reduceIte]
        rw [← hlen, slicePad_self]; simp [List.append_assoc, S₂]
      rw [hStep]
      exact ih cnt mid s1 _ hc hm h1 (slicePad_length ..)
  -- Phase 0 loop: `j` normal steps + 1 transition step from `ohVec p (Q₁ + 1)` with `p + j = Q₁`:
  have hPh0 : ∀ (j p : Nat), p + j = Q₁ → ∀ (mid s1 s2 : List Bool),
      mid.length = mW → s1.length = S₁ → s2.length = S₂ →
      let s1Fin := oracleLoopAux M₁ O n xs j s1
      let midOut := slicePad (M₁.outProg.eval n (xs ++ s1Fin)) 0 mW
      oracleLoopAux Mseq O n xs (j + 1) ([false] ++ ohVec p (Q₁ + 1) ++ mid ++ s1 ++ s2) =
        [true] ++ ohVec Q₁ (Q₁ + 1) ++ midOut ++ s1Fin ++
          slicePad (M₂.initProg.eval n (xs ++ midOut)) 0 S₂ := by
    intro j
    induction j with
    | zero =>
      intro p hp mid s1 s2 hm h1 h2
      have hpQ : p = Q₁ := by omega
      subst hpQ
      rw [oracleLoopAux, oracleLoopAux]
      rw [hStW]
      set ansBit := O (slicePad (Mseq.queryProg.eval n (xs ++ ([false] ++ ohVec Q₁ (Q₁ + 1) ++
        mid ++ s1 ++ s2))) 0 (Mseq.queryLen.eval n))
      obtain ⟨hX', hP', hC', hM', hS1', hS2', _⟩ :=
        hSlices false (ohVec Q₁ (Q₁ + 1)) mid s1 s2 [ansBit] (ohVec_length ..) hm h1 h2
      have hIsT : (slicePad (xs ++ ([false] ++ ohVec Q₁ (Q₁ + 1) ++ mid ++ s1 ++ s2) ++ [ansBit])
          (iW + 1 + Q₁) 1).headD false = true := by
        have hre : xs ++ ([false] ++ ohVec Q₁ (Q₁ + 1) ++ mid ++ s1 ++ s2) ++ [ansBit] =
            (xs ++ [false]) ++ (ohVec Q₁ (Q₁ + 1) ++ (mid ++ s1 ++ s2 ++ [ansBit])) := by
          simp [List.append_assoc]
        have hl : (xs ++ [false]).length = iW + 1 := by simp [hxs, iW]
        simp only [slicePad, List.range_one, List.map_cons, List.map_nil, Nat.add_zero, List.headD_cons]
        rw [hre, List.getD_eq_getElem?_getD, ← hl,
          List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
          List.getElem?_append_left (by simp)]
        have hg := ohVec_getD Q₁ (Q₁ + 1) Q₁
        simpa [List.getD_eq_getElem?_getD] using hg
      have hStep : slicePad (Mseq.stepProg.eval n (xs ++ ([false] ++ ohVec Q₁ (Q₁ + 1) ++ mid ++
          s1 ++ s2) ++ [ansBit])) 0 (1 + (Q₁ + 1 + (mW + (S₁ + S₂)))) =
          [true] ++ ohVec Q₁ (Q₁ + 1) ++ slicePad (M₁.outProg.eval n (xs ++ s1)) 0 mW ++ s1 ++
            slicePad (M₂.initProg.eval n (xs ++ slicePad (M₁.outProg.eval n (xs ++ s1)) 0 mW)) 0 S₂ := by
        simp only [Mseq, OracleProg.seq, PolyProg.eval, PolyExpr.eval]
        change slicePad (if (slicePad _ iW 1).headD false = true then _
          else slicePad (if (slicePad _ (iW + 1 + Q₁) 1).headD false = true then _ else _) 0 _) 0 _ = _
        rw [hP', hIsT, hX', hC', hM', hS1', hS2']
        simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte]
        have hlen1 : ∀ t : List Bool, ([true] ++ (ohVec Q₁ (Q₁ + 1) ++ (mid ++ (s1 ++
            slicePad t 0 S₂)))).length =
            1 + (Q₁ + 1 + (mW + (S₁ + S₂))) := fun _ => by simp [hm, h1]; omega
        have hlen2 : ([true] ++ (ohVec Q₁ (Q₁ + 1) ++ (slicePad (M₁.outProg.eval n (xs ++ s1)) 0 mW ++
            (s1 ++ slicePad (M₂.initProg.eval n (xs ++ slicePad (M₁.outProg.eval n (xs ++ s1)) 0 mW))
              0 S₂)))).length = 1 + (Q₁ + 1 + (mW + (S₁ + S₂))) := by simp [h1]; omega
        rw [hlen1, ← hlen2, slicePad_self, slicePad_self]
        simp only [List.append_assoc]; rfl
      rw [hStep]; rfl
    | succ j ih =>
      intro p hp mid s1 s2 hm h1 h2
      dsimp only
      rw [oracleLoopAux]
      obtain ⟨hX, hP, _, _, hS1, _, _⟩ :=
        hSlices false (ohVec p (Q₁ + 1)) mid s1 s2 [] (ohVec_length ..) hm h1 h2
      simp only [List.append_nil] at hX hP hS1
      have hQEq : slicePad (Mseq.queryProg.eval n (xs ++ ([false] ++ ohVec p (Q₁ + 1) ++ mid ++
          s1 ++ s2))) 0 (Mseq.queryLen.eval n) =
          slicePad (M₁.queryProg.eval n (xs ++ s1)) 0 (M₁.queryLen.eval n) := by
        simp only [Mseq, OracleProg.seq, PolyProg.eval, PolyExpr.eval]
        change slicePad (if (slicePad _ iW 1).headD false = true then _ else _) 0
          (M₁.queryLen.eval n) = _
        rw [hP, hX, hS1]
        simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte, slicePad_length]
        have hsp : ∀ l, slicePad (slicePad l 0 (M₁.queryLen.eval n)) 0 (M₁.queryLen.eval n) =
            slicePad l 0 (M₁.queryLen.eval n) := fun l => by
          simpa using slicePad_self (slicePad l 0 (M₁.queryLen.eval n))
        rw [hsp, hsp]
      rw [hQEq, hStW]
      set ansBit := O (slicePad (M₁.queryProg.eval n (xs ++ s1)) 0 (M₁.queryLen.eval n))
      obtain ⟨hX', hP', hC', hM', hS1', hS2', hA'⟩ :=
        hSlices false (ohVec p (Q₁ + 1)) mid s1 s2 [ansBit] (ohVec_length ..) hm h1 h2
      have hIsT : (slicePad (xs ++ ([false] ++ ohVec p (Q₁ + 1) ++ mid ++ s1 ++ s2) ++ [ansBit])
          (iW + 1 + Q₁) 1).headD false = false := by
        have hre : xs ++ ([false] ++ ohVec p (Q₁ + 1) ++ mid ++ s1 ++ s2) ++ [ansBit] =
            (xs ++ [false]) ++ (ohVec p (Q₁ + 1) ++ (mid ++ s1 ++ s2 ++ [ansBit])) := by
          simp [List.append_assoc]
        have hl : (xs ++ [false]).length = iW + 1 := by simp [hxs, iW]
        simp only [slicePad, List.range_one, List.map_cons, List.map_nil, Nat.add_zero, List.headD_cons]
        rw [hre, List.getD_eq_getElem?_getD, ← hl,
          List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
          List.getElem?_append_left (by simp)]
        have hg := ohVec_getD p (Q₁ + 1) Q₁
        have hne : Q₁ ≠ p := by omega
        simpa [List.getD_eq_getElem?_getD, hne] using hg
      have hStep : slicePad (Mseq.stepProg.eval n (xs ++ ([false] ++ ohVec p (Q₁ + 1) ++ mid ++
          s1 ++ s2) ++ [ansBit])) 0 (1 + (Q₁ + 1 + (mW + (S₁ + S₂)))) =
          [false] ++ ohVec (p + 1) (Q₁ + 1) ++ mid ++
            slicePad (M₁.stepProg.eval n (xs ++ s1 ++ [ansBit])) 0 S₁ ++ s2 := by
        simp only [Mseq, OracleProg.seq, PolyProg.eval, PolyExpr.eval]
        change slicePad (if (slicePad _ iW 1).headD false = true then _
          else slicePad (if (slicePad _ (iW + 1 + Q₁) 1).headD false = true then _ else _) 0 _) 0 _ = _
        rw [hP', hIsT, hX', hC', hM', hS1', hS2', hA']
        have ha1 : slicePad [ansBit] 0 1 = [ansBit] := rfl
        have hoh : slicePad ([false] ++ ohVec p (Q₁ + 1)) 0 (Q₁ + 1) = ohVec (p + 1) (Q₁ + 1) :=
          slicePad_false_cons_ohVec p (Q₁ + 1)
        rw [ha1, hoh]
        simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte]
        have hlen1 : ∀ t : List Bool, ([true] ++ (ohVec p (Q₁ + 1) ++ (mid ++ (s1 ++
            slicePad t 0 S₂)))).length =
            1 + (Q₁ + 1 + (mW + (S₁ + S₂))) := fun _ => by simp [hm, h1]; omega
        have hlenT : ([true] ++ (ohVec p (Q₁ + 1) ++ (slicePad (M₁.outProg.eval n (xs ++ s1)) 0 mW ++
            (s1 ++ slicePad (M₂.initProg.eval n (xs ++ slicePad (M₁.outProg.eval n (xs ++ s1)) 0 mW))
              0 S₂)))).length = 1 + (Q₁ + 1 + (mW + (S₁ + S₂))) := by simp [h1]; omega
        have hlenN : ([false] ++ (ohVec (p + 1) (Q₁ + 1) ++ (mid ++
            (slicePad (M₁.stepProg.eval n (xs ++ (s1 ++ [ansBit]))) 0 S₁ ++ s2)))).length =
            1 + (Q₁ + 1 + (mW + (S₁ + S₂))) := by simp [hm, h2]; omega
        rw [hlen1, hlenT, ← hlenN, slicePad_self, slicePad_self, slicePad_self]
        simp only [List.append_assoc]; rfl
      rw [hStep]
      have hRec := ih (p + 1) (by omega) mid
        (slicePad (M₁.stepProg.eval n (xs ++ s1 ++ [ansBit])) 0 S₁) s2 hm (slicePad_length ..) h2
      simpa [oracleLoopAux, ansBit] using hRec
  -- Assemble full run:
  change Mseq.outProg.eval n (xs ++ oracleLoopAux Mseq O n xs ((Q₁ + 1) + M₂.queryCount.eval n)
    (slicePad (Mseq.initProg.eval n xs) 0 (Mseq.stateLen.eval n))) = _
  rw [oracleLoopAux_add, hStW]
  have hInitEq : slicePad (Mseq.initProg.eval n xs) 0 (1 + (Q₁ + 1 + (mW + (S₁ + S₂)))) =
      [false] ++ ohVec 0 (Q₁ + 1) ++ slicePad [] 0 mW ++
        slicePad (M₁.initProg.eval n xs) 0 S₁ ++ slicePad [] 0 S₂ := by
    simp only [Mseq, OracleProg.seq, PolyProg.eval, PolyExpr.eval]
    have hxSelf : slicePad xs 0 iW = xs := by
      have hl : xs.length = iW := hxs
      rw [← hl, slicePad_self]
    rw [hxSelf, slicePad_true_ohVec_zero]
    have hlen : ([false] ++ (ohVec 0 (Q₁ + 1) ++ (slicePad [] 0 mW ++
        (slicePad (M₁.initProg.eval n xs) 0 S₁ ++ slicePad [] 0 S₂)))).length =
        1 + (Q₁ + 1 + (mW + (S₁ + S₂))) := by simp; omega
    rw [← hlen, slicePad_self]; simp only [List.append_assoc]; rfl
  rw [hInitEq]
  have h0 := hPh0 Q₁ 0 (Nat.zero_add Q₁) (slicePad [] 0 mW)
    (slicePad (M₁.initProg.eval n xs) 0 S₁) (slicePad [] 0 S₂)
    (slicePad_length ..) (slicePad_length ..) (slicePad_length ..)
  dsimp only at h0
  rw [h0]
  have h1 := hPh1 (M₂.queryCount.eval n) (ohVec Q₁ (Q₁ + 1))
    (slicePad (M₁.outProg.eval n (xs ++ oracleLoopAux M₁ O n xs Q₁
      (slicePad (M₁.initProg.eval n xs) 0 S₁))) 0 mW)
    (oracleLoopAux M₁ O n xs Q₁ (slicePad (M₁.initProg.eval n xs) 0 S₁))
    (slicePad (M₂.initProg.eval n (xs ++ slicePad (M₁.outProg.eval n (xs ++
      oracleLoopAux M₁ O n xs Q₁ (slicePad (M₁.initProg.eval n xs) 0 S₁))) 0 mW)) 0 S₂)
    (ohVec_length ..) (slicePad_length ..)
    (by
      have hlenLoop : ∀ k s, s.length = S₁ → (oracleLoopAux M₁ O n xs k s).length = S₁ := by
        intro k; induction k with
        | zero => intro s hs; exact hs
        | succ k ihk => intro s _; exact ihk _ (slicePad_length ..)
      exact hlenLoop Q₁ _ (slicePad_length ..))
    (slicePad_length ..)
  rw [h1]
  have hOut := hSlices true (ohVec Q₁ (Q₁ + 1))
    (slicePad (M₁.outProg.eval n (xs ++ oracleLoopAux M₁ O n xs Q₁
      (slicePad (M₁.initProg.eval n xs) 0 S₁))) 0 mW)
    (oracleLoopAux M₁ O n xs Q₁ (slicePad (M₁.initProg.eval n xs) 0 S₁))
    (oracleLoopAux M₂ O n (xs ++ slicePad (M₁.outProg.eval n (xs ++ oracleLoopAux M₁ O n xs Q₁
      (slicePad (M₁.initProg.eval n xs) 0 S₁))) 0 mW) (M₂.queryCount.eval n)
      (slicePad (M₂.initProg.eval n (xs ++ slicePad (M₁.outProg.eval n (xs ++
        oracleLoopAux M₁ O n xs Q₁ (slicePad (M₁.initProg.eval n xs) 0 S₁))) 0 mW)) 0 S₂))
    [] (ohVec_length ..) (slicePad_length ..)
    (by
      have hlenLoop : ∀ k s, s.length = S₁ → (oracleLoopAux M₁ O n xs k s).length = S₁ := by
        intro k; induction k with
        | zero => intro s hs; exact hs
        | succ k ihk => intro s _; exact ihk _ (slicePad_length ..)
      exact hlenLoop Q₁ _ (slicePad_length ..))
    (by
      have hlenLoop : ∀ k s, s.length = S₂ →
          (oracleLoopAux M₂ O n (xs ++ slicePad (M₁.outProg.eval n (xs ++ oracleLoopAux M₁ O n xs Q₁
            (slicePad (M₁.initProg.eval n xs) 0 S₁))) 0 mW) k s).length = S₂ := by
        intro k; induction k with
        | zero => intro s hs; exact hs
        | succ k ihk => intro s _; exact ihk _ (slicePad_length ..)
      exact hlenLoop (M₂.queryCount.eval n) _ (slicePad_length ..))
  obtain ⟨hXf, _, _, hMf, _, hS2f, _⟩ := hOut
  simp only [List.append_nil] at hXf hMf hS2f
  simp only [Mseq, OracleProg.seq, PolyProg.eval, PolyExpr.eval]
  change M₂.outProg.eval n ((slicePad _ 0 iW ++ slicePad _ (iW + 1 + (Q₁ + 1)) mW) ++
    slicePad _ (iW + 1 + (Q₁ + 1) + mW + S₁) S₂) = _
  rw [hXf, hMf, hS2f]; rfl

/-- Pure functional specification of `OracleProg.repeat`. -/
def repeatSpec (M_body : OracleProg) (O : Lang) (n : Nat) (x : List Bool)
    (chW stW remLen : Nat) : Nat → List Bool → List Bool → List Bool
  | 0, _, st => st
  | k + 1, rem, st =>
    let ch := slicePad rem 0 chW
    let st' := slicePad (M_body.eval O n (x ++ ch ++ st)) 0 stW
    repeatSpec M_body O n x chW stW remLen k (slicePad rem chW remLen) st'

/-- **Iterated Chunk-Folding Oracle Combinator (`OracleProg.repeat`):**
Takes input `x (inW) ++ ρ (count * chunkW) ++ st0 (stW)` and runs `M_body` `count` times,
passing `(x ++ curChunk ++ curSt)` into `M_body`, advancing `rem` by `chunkW` bits each
iteration, and outputting the final `st` of width `stW`. -/
def OracleProg.repeat (inW count chunkW stW : PolyExpr) (M_body : OracleProg) : OracleProg :=
  let remW := PolyExpr.mul count chunkW
  let totIn := PolyExpr.add inW (.add remW stW)
  let Q := M_body.queryCount
  let Q1 := PolyExpr.add Q (.const 1)
  let S := M_body.stateLen
  let offSt := totIn
  let offRem := PolyExpr.add totIn stW
  let offCnt := PolyExpr.add offRem remW
  let offS := PolyExpr.add offCnt Q1
  let offAns := PolyExpr.add offS S
  let xIn := PolyProg.slice (.const 0) inW
  let ρInit := PolyProg.slice inW remW
  let stInit := PolyProg.slice (.add inW remW) stW
  let ch0 := PolyProg.comp ρInit (.slice (.const 0) chunkW)
  let cnt0 := PolyProg.comp (.constBits [true]) (.slice (.const 0) Q1)
  let s0 := PolyProg.comp (.comp (.concat xIn (.concat ch0 stInit)) M_body.initProg)
    (.slice (.const 0) S)
  let initP := PolyProg.concat stInit (.concat ρInit (.concat cnt0 s0))
  let stC := PolyProg.slice offSt stW
  let remC := PolyProg.slice offRem remW
  let chC := PolyProg.comp remC (.slice (.const 0) chunkW)
  let cntC := PolyProg.slice offCnt Q1
  let isFin := PolyProg.slice (.add offCnt Q) (.const 1)
  let sC := PolyProg.slice offS S
  let ansC := PolyProg.slice offAns (.const 1)
  let queryP := PolyProg.comp (.concat (.concat xIn (.concat chC stC)) sC) M_body.queryProg
  let nextCnt := PolyProg.comp (.concat (.constBits [false]) cntC) (.slice (.const 0) Q1)
  let nextSN := PolyProg.comp
    (.comp (.concat (.concat xIn (.concat chC stC)) (.concat sC ansC)) M_body.stepProg)
    (.slice (.const 0) S)
  let stNorm := PolyProg.concat stC (.concat remC (.concat nextCnt nextSN))
  let nextStF := PolyProg.comp (.comp (.concat (.concat xIn (.concat chC stC)) sC) M_body.outProg)
    (.slice (.const 0) stW)
  let nextRemF := PolyProg.comp remC (.slice chunkW remW)
  let nextChF := PolyProg.comp nextRemF (.slice (.const 0) chunkW)
  let nextSF := PolyProg.comp (.comp (.concat xIn (.concat nextChF nextStF)) M_body.initProg)
    (.slice (.const 0) S)
  let stFin := PolyProg.concat nextStF (.concat nextRemF (.concat cnt0 nextSF))
  { queryCount := .mul count Q1
    queryLen := M_body.queryLen
    stateLen := .add stW (.add remW (.add Q1 S))
    initProg := initP
    queryProg := queryP
    stepProg := .mux isFin stFin stNorm
    outProg := stC }

/-- Exact semantics of `OracleProg.repeat`: evaluates identically to `repeatSpec`. -/
theorem OracleProg.repeat_eval (inW count chunkW stW : PolyExpr) (M_body : OracleProg)
    (O : Lang) (n : Nat) (x ρ st0 : List Bool)
    (hx : x.length = inW.eval n) (hρ : ρ.length = count.eval n * chunkW.eval n)
    (hst : st0.length = stW.eval n) :
    (OracleProg.repeat inW count chunkW stW M_body).eval O n (x ++ ρ ++ st0) =
      repeatSpec M_body O n x (chunkW.eval n) (stW.eval n) (count.eval n * chunkW.eval n)
        (count.eval n) ρ st0 := by
  let Mrep := OracleProg.repeat inW count chunkW stW M_body
  let iW := inW.eval n
  let cN := count.eval n
  let chW := chunkW.eval n
  let sW := stW.eval n
  let rW := cN * chW
  let Q := M_body.queryCount.eval n
  let S := M_body.stateLen.eval n
  let tot := iW + (rW + sW)
  have hInLen : (x ++ ρ ++ st0).length = tot := by
    simp only [List.length_append, hx, hρ, hst, tot, iW, rW, cN, chW, sW]; omega
  have hStLen : Mrep.stateLen.eval n = sW + (rW + (Q + 1 + S)) := by
    simp [Mrep, OracleProg.repeat, PolyExpr.eval, sW, rW, cN, chW, Q, S]
  have hSlices : ∀ (st rem cnt s tail : List Bool),
      st.length = sW → rem.length = rW → cnt.length = Q + 1 → s.length = S →
      let buf := (x ++ ρ ++ st0) ++ (st ++ rem ++ cnt ++ s) ++ tail
      slicePad buf 0 iW = x ∧
      slicePad buf tot sW = st ∧
      slicePad buf (tot + sW) rW = rem ∧
      slicePad buf (tot + sW + rW) (Q + 1) = cnt ∧
      slicePad buf (tot + sW + rW + (Q + 1)) S = s ∧
      slicePad buf (tot + sW + rW + (Q + 1) + S) 1 = slicePad tail 0 1 := by
    intro st rem cnt s tail hst' hrem' hcnt' hs'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hre : (x ++ ρ ++ st0) ++ (st ++ rem ++ cnt ++ s) ++ tail =
          x ++ (ρ ++ st0 ++ (st ++ rem ++ cnt ++ s) ++ tail) := by simp [List.append_assoc]
      have hl : x.length = iW := hx
      rw [hre, ← hl, slicePad_append_left]
    · have hre : (x ++ ρ ++ st0) ++ (st ++ rem ++ cnt ++ s) ++ tail =
          (x ++ ρ ++ st0) ++ (st ++ (rem ++ cnt ++ s ++ tail)) := by simp [List.append_assoc]
      rw [hre, ← hInLen, slicePad_append_shift_zero, ← hst', slicePad_append_left]
    · have hre : (x ++ ρ ++ st0) ++ (st ++ rem ++ cnt ++ s) ++ tail =
          ((x ++ ρ ++ st0) ++ st) ++ (rem ++ (cnt ++ s ++ tail)) := by simp [List.append_assoc]
      have hl : ((x ++ ρ ++ st0) ++ st).length = tot + sW := by
        simp only [List.length_append, hInLen, hst']
      rw [hre, ← hl, slicePad_append_shift_zero, ← hrem', slicePad_append_left]
    · have hre : (x ++ ρ ++ st0) ++ (st ++ rem ++ cnt ++ s) ++ tail =
          ((x ++ ρ ++ st0) ++ st ++ rem) ++ (cnt ++ (s ++ tail)) := by simp [List.append_assoc]
      have hl : ((x ++ ρ ++ st0) ++ st ++ rem).length = tot + sW + rW := by
        simp only [List.length_append, hInLen, hst', hrem']
      rw [hre, ← hl, slicePad_append_shift_zero, ← hcnt', slicePad_append_left]
    · have hre : (x ++ ρ ++ st0) ++ (st ++ rem ++ cnt ++ s) ++ tail =
          ((x ++ ρ ++ st0) ++ st ++ rem ++ cnt) ++ (s ++ tail) := by simp [List.append_assoc]
      have hl : ((x ++ ρ ++ st0) ++ st ++ rem ++ cnt).length = tot + sW + rW + (Q + 1) := by
        simp only [List.length_append, hInLen, hst', hrem', hcnt']
      rw [hre, ← hl, slicePad_append_shift_zero, ← hs', slicePad_append_left]
    · have hre : (x ++ ρ ++ st0) ++ (st ++ rem ++ cnt ++ s) ++ tail =
          ((x ++ ρ ++ st0) ++ st ++ rem ++ cnt ++ s) ++ tail := by simp [List.append_assoc]
      have hl : ((x ++ ρ ++ st0) ++ st ++ rem ++ cnt ++ s).length =
          tot + sW + rW + (Q + 1) + S := by
        simp only [List.length_append, hInLen, hst', hrem', hcnt', hs']
      rw [hre, ← hl, slicePad_append_shift_zero]
  have hOneChunk : ∀ (st rem : List Bool), st.length = sW → rem.length = rW →
      let ch := slicePad rem 0 chW
      ∀ (j p : Nat), p + j = Q → ∀ (s : List Bool), s.length = S →
        let sFin := oracleLoopAux M_body O n (x ++ ch ++ st) j s
        let nextSt := slicePad (M_body.outProg.eval n (x ++ ch ++ st ++ sFin)) 0 sW
        let nextRem := slicePad rem chW rW
        oracleLoopAux Mrep O n (x ++ ρ ++ st0) (j + 1) (st ++ rem ++ ohVec p (Q + 1) ++ s) =
          nextSt ++ nextRem ++ ohVec 0 (Q + 1) ++
            slicePad (M_body.initProg.eval n (x ++ slicePad nextRem 0 chW ++ nextSt)) 0 S := by
    intro st rem hst' hrem' ch j
    induction j with
    | zero =>
      intro p hp s hs'
      have hpQ : p = Q := by omega
      subst hpQ
      dsimp only
      rw [oracleLoopAux, oracleLoopAux, hStLen]
      set ansBit := O (slicePad (Mrep.queryProg.eval n ((x ++ ρ ++ st0) ++
        (st ++ rem ++ ohVec Q (Q + 1) ++ s))) 0 (Mrep.queryLen.eval n))
      obtain ⟨hX', hSt', hRem', _, hS', _⟩ :=
        hSlices st rem (ohVec Q (Q + 1)) s [ansBit] hst' hrem' (ohVec_length ..) hs'
      have hIsFin : (slicePad ((x ++ ρ ++ st0) ++ (st ++ rem ++ ohVec Q (Q + 1) ++ s) ++ [ansBit])
          (tot + sW + rW + Q) 1).headD false = true := by
        have hre : (x ++ ρ ++ st0) ++ (st ++ rem ++ ohVec Q (Q + 1) ++ s) ++ [ansBit] =
            ((x ++ ρ ++ st0) ++ st ++ rem) ++ (ohVec Q (Q + 1) ++ (s ++ [ansBit])) := by
          simp [List.append_assoc]
        have hl : ((x ++ ρ ++ st0) ++ st ++ rem).length = tot + sW + rW := by
          simp only [List.length_append, hInLen, hst', hrem']
        simp only [slicePad, List.range_one, List.map_cons, List.map_nil, Nat.add_zero, List.headD_cons]
        rw [hre, List.getD_eq_getElem?_getD, ← hl,
          List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
          List.getElem?_append_left (by simp)]
        have hg := ohVec_getD Q (Q + 1) Q
        simpa [List.getD_eq_getElem?_getD] using hg
      have hStep : slicePad (Mrep.stepProg.eval n ((x ++ ρ ++ st0) ++
          (st ++ rem ++ ohVec Q (Q + 1) ++ s) ++ [ansBit])) 0 (sW + (rW + (Q + 1 + S))) =
          slicePad (M_body.outProg.eval n (x ++ ch ++ st ++ s)) 0 sW ++
            slicePad rem chW rW ++ ohVec 0 (Q + 1) ++
            slicePad (M_body.initProg.eval n (x ++ slicePad (slicePad rem chW rW) 0 chW ++
              slicePad (M_body.outProg.eval n (x ++ ch ++ st ++ s)) 0 sW)) 0 S := by
        simp only [Mrep, OracleProg.repeat, PolyProg.eval, PolyExpr.eval]
        change slicePad (if (slicePad _ (tot + sW + rW + Q) 1).headD false = true then _ else _) 0 _ = _
        rw [hIsFin, hX', hSt', hRem', hS', slicePad_true_ohVec_zero]
        simp only [↓reduceIte]
        have hlen : (slicePad (M_body.outProg.eval n (x ++ (ch ++ st) ++ s)) 0 sW ++
            (slicePad rem chW rW ++ (ohVec 0 (Q + 1) ++
              slicePad (M_body.initProg.eval n (x ++ (slicePad (slicePad rem chW rW) 0 chW ++
                slicePad (M_body.outProg.eval n (x ++ (ch ++ st) ++ s)) 0 sW))) 0 S))).length =
            sW + (rW + (Q + 1 + S)) := by simp
        rw [← hlen, slicePad_self]; simp only [ch, List.append_assoc]; rfl
      rw [hStep]; rfl
    | succ j ih =>
      intro p hp s hs'
      dsimp only
      rw [oracleLoopAux]
      obtain ⟨hX, hSt, hRem, _, hS, _⟩ :=
        hSlices st rem (ohVec p (Q + 1)) s [] hst' hrem' (ohVec_length ..) hs'
      simp only [List.append_nil] at hX hSt hRem hS
      have hQEq : Mrep.queryProg.eval n ((x ++ ρ ++ st0) ++ (st ++ rem ++ ohVec p (Q + 1) ++ s)) =
          M_body.queryProg.eval n (x ++ ch ++ st ++ s) := by
        simp only [Mrep, OracleProg.repeat, PolyProg.eval, PolyExpr.eval]
        change M_body.queryProg.eval n ((slicePad _ 0 iW ++
          (slicePad (slicePad _ (tot + sW) rW) 0 chW ++ slicePad _ tot sW)) ++
          slicePad _ (tot + sW + rW + (Q + 1)) S) = _
        rw [hX, hSt, hRem, hS]; simp only [ch, List.append_assoc]
      rw [hQEq, show Mrep.queryLen = M_body.queryLen from rfl, hStLen]
      set ansBit := O (slicePad (M_body.queryProg.eval n (x ++ ch ++ st ++ s)) 0 (M_body.queryLen.eval n))
      obtain ⟨hX', hSt', hRem', hCnt', hS', hA'⟩ :=
        hSlices st rem (ohVec p (Q + 1)) s [ansBit] hst' hrem' (ohVec_length ..) hs'
      have hIsFin : (slicePad ((x ++ ρ ++ st0) ++ (st ++ rem ++ ohVec p (Q + 1) ++ s) ++ [ansBit])
          (tot + sW + rW + Q) 1).headD false = false := by
        have hre : (x ++ ρ ++ st0) ++ (st ++ rem ++ ohVec p (Q + 1) ++ s) ++ [ansBit] =
            ((x ++ ρ ++ st0) ++ st ++ rem) ++ (ohVec p (Q + 1) ++ (s ++ [ansBit])) := by
          simp [List.append_assoc]
        have hl : ((x ++ ρ ++ st0) ++ st ++ rem).length = tot + sW + rW := by
          simp only [List.length_append, hInLen, hst', hrem']
        simp only [slicePad, List.range_one, List.map_cons, List.map_nil, Nat.add_zero, List.headD_cons]
        rw [hre, List.getD_eq_getElem?_getD, ← hl,
          List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
          List.getElem?_append_left (by simp)]
        have hg := ohVec_getD p (Q + 1) Q
        have hne : Q ≠ p := by omega
        simpa [List.getD_eq_getElem?_getD, hne] using hg
      have hStep : slicePad (Mrep.stepProg.eval n ((x ++ ρ ++ st0) ++
          (st ++ rem ++ ohVec p (Q + 1) ++ s) ++ [ansBit])) 0 (sW + (rW + (Q + 1 + S))) =
          st ++ rem ++ ohVec (p + 1) (Q + 1) ++
            slicePad (M_body.stepProg.eval n (x ++ ch ++ st ++ s ++ [ansBit])) 0 S := by
        simp only [Mrep, OracleProg.repeat, PolyProg.eval, PolyExpr.eval]
        change slicePad (if (slicePad _ (tot + sW + rW + Q) 1).headD false = true then _ else _) 0 _ = _
        rw [hIsFin, hX', hSt', hRem', hCnt', hS', hA']
        have ha1 : slicePad [ansBit] 0 1 = [ansBit] := rfl
        have hoh : slicePad ([false] ++ ohVec p (Q + 1)) 0 (Q + 1) = ohVec (p + 1) (Q + 1) :=
          slicePad_false_cons_ohVec p (Q + 1)
        rw [ha1, hoh]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hlenF : (slicePad (M_body.outProg.eval n (x ++ (ch ++ st) ++ s)) 0 sW ++
            (slicePad rem chW rW ++ (slicePad [true] 0 (Q + 1) ++
              slicePad (M_body.initProg.eval n (x ++ (slicePad (slicePad rem chW rW) 0 chW ++
                slicePad (M_body.outProg.eval n (x ++ (ch ++ st) ++ s)) 0 sW))) 0 S))).length =
            sW + (rW + (Q + 1 + S)) := by simp
        have hlenN : (st ++ (rem ++ (ohVec (p + 1) (Q + 1) ++
            slicePad (M_body.stepProg.eval n (x ++ (ch ++ st) ++ (s ++ [ansBit]))) 0 S))).length =
            sW + (rW + (Q + 1 + S)) := by simp [hst', hrem']
        rw [hlenF, ← hlenN, slicePad_self, slicePad_self]; simp only [ch, List.append_assoc]; rfl
      rw [hStep]
      have hRec := ih (p + 1) (by omega)
        (slicePad (M_body.stepProg.eval n (x ++ ch ++ st ++ s ++ [ansBit])) 0 S) (slicePad_length ..)
      simpa [oracleLoopAux, ansBit] using hRec
  have hMulti : ∀ (m : Nat) (st rem : List Bool), st.length = sW → rem.length = rW →
      slicePad (oracleLoopAux Mrep O n (x ++ ρ ++ st0) (m * (Q + 1))
        (st ++ rem ++ ohVec 0 (Q + 1) ++
          slicePad (M_body.initProg.eval n (x ++ slicePad rem 0 chW ++ st)) 0 S)) 0 sW =
      repeatSpec M_body O n x chW sW rW m rem st := by
    intro m
    induction m with
    | zero =>
      intro st rem hst' _
      simp only [Nat.zero_mul, oracleLoopAux, repeatSpec]
      have hre : st ++ rem ++ ohVec 0 (Q + 1) ++
          slicePad (M_body.initProg.eval n (x ++ slicePad rem 0 chW ++ st)) 0 S =
          st ++ (rem ++ ohVec 0 (Q + 1) ++
            slicePad (M_body.initProg.eval n (x ++ slicePad rem 0 chW ++ st)) 0 S) := by
        simp [List.append_assoc]
      rw [hre, ← hst', slicePad_append_left]
    | succ m ih =>
      intro st rem hst' hrem'
      have hmul : (m + 1) * (Q + 1) = (Q + 1) + m * (Q + 1) := by ring
      rw [hmul, oracleLoopAux_add]
      have h1 := hOneChunk st rem hst' hrem' Q 0 (Nat.zero_add Q)
        (slicePad (M_body.initProg.eval n (x ++ slicePad rem 0 chW ++ st)) 0 S) (slicePad_length ..)
      dsimp only at h1
      rw [h1]
      exact ih _ _ (slicePad_length ..) (slicePad_length ..)
  unfold OracleProg.eval
  have hInit : slicePad (Mrep.initProg.eval n (x ++ ρ ++ st0)) 0 (Mrep.stateLen.eval n) =
      st0 ++ ρ ++ ohVec 0 (Q + 1) ++
        slicePad (M_body.initProg.eval n (x ++ slicePad ρ 0 chW ++ st0)) 0 S := by
    rw [hStLen]
    simp only [Mrep, OracleProg.repeat, PolyProg.eval, PolyExpr.eval]
    have hX0 : slicePad (x ++ ρ ++ st0) 0 iW = x := by
      have hre : x ++ ρ ++ st0 = x ++ (ρ ++ st0) := by simp [List.append_assoc]
      have hl : x.length = iW := hx
      rw [hre, ← hl, slicePad_append_left]
    have hR0 : slicePad (x ++ ρ ++ st0) iW rW = ρ := by
      have hre : x ++ ρ ++ st0 = x ++ (ρ ++ st0) := by simp [List.append_assoc]
      have hl : x.length = iW := hx
      have hrl : ρ.length = rW := hρ
      rw [hre, ← hl, slicePad_append_shift_zero, ← hrl, slicePad_append_left]
    have hS0 : slicePad (x ++ ρ ++ st0) (iW + rW) sW = st0 := by
      have hl : (x ++ ρ).length = iW + rW := by simp [hx, hρ, iW, rW, cN, chW]
      have hsl : st0.length = sW := hst
      rw [← hl, ← hsl, slicePad_append_right]
    change slicePad (slicePad (x ++ ρ ++ st0) (iW + rW) sW ++
      (slicePad (x ++ ρ ++ st0) iW rW ++ (slicePad [true] 0 (Q + 1) ++
        slicePad (M_body.initProg.eval n (slicePad (x ++ ρ ++ st0) 0 iW ++
          (slicePad (slicePad (x ++ ρ ++ st0) iW rW) 0 chW ++
            slicePad (x ++ ρ ++ st0) (iW + rW) sW))) 0 S))) 0 (sW + (rW + (Q + 1 + S))) = _
    rw [hX0, hR0, hS0, slicePad_true_ohVec_zero]
    have hlen : (st0 ++ (ρ ++ (ohVec 0 (Q + 1) ++
        slicePad (M_body.initProg.eval n (x ++ (slicePad ρ 0 chW ++ st0))) 0 S))).length =
        sW + (rW + (Q + 1 + S)) := by simp [hst, hρ, sW, rW, cN, chW]
    rw [← hlen, slicePad_self]; simp [List.append_assoc]
  rw [hInit]
  change slicePad ((x ++ ρ ++ st0) ++ oracleLoopAux Mrep O n (x ++ ρ ++ st0) (cN * (Q + 1)) _) tot sW = _
  rw [← hInLen, slicePad_append_shift_zero]
  exact hMulti cN st0 ρ hst hρ

/-! ## Section 2: Concrete `PolyProg` → Fan-in-2 `Circuit` Compilation & `InP ⊆ InPPoly` -/

/-- `PolyExpr.eval` is monotone in its scale argument. -/
theorem PolyExpr.eval_mono (e : PolyExpr) {m n : Nat} (h : m ≤ n) : e.eval m ≤ e.eval n := by
  induction e with
  | const c => exact le_refl c
  | varN => exact h
  | add a b iha ihb => exact Nat.add_le_add iha ihb
  | mul a b iha ihb => exact Nat.mul_le_mul iha ihb

/-- `List.getD` returns the element when the index is in bounds. -/
private theorem kw98_getD_lt {α : Type} (l : List α) (d : α) {i : Nat} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- `List.getD` returns the default when the index is out of bounds. -/
private theorem kw98_getD_ge {α : Type} (l : List α) (d : α) {i : Nat} (hi : l.length ≤ i) :
    l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

/-- Appends a single gate to a gate list and returns its wire index. -/
def addGate {inBits : Nat} (gs : List (Gate inBits)) (g : Gate inBits) :
    List (Gate inBits) × Nat :=
  (gs ++ [g], gs.length)

/-- Wire-vector semantic agreement: `ws` are in-bounds wires of `gs` whose values on `x`
equal `vals`. -/
def WiresAgree {inBits : Nat} (gs : List (Gate inBits)) (x : BinVec inBits)
    (ws : List Nat) (vals : List Bool) : Prop :=
  ws.length = vals.length ∧
  (∀ w ∈ ws, w < gs.length) ∧
  ∀ i (hi : i < ws.length), (evalGatesAux x [] gs).getD (ws[i]'hi) false = vals.getD i false

/-- Appending extra gates preserves `WiresAgree`. -/
theorem wiresAgree_append {inBits : Nat} {gs extra : List (Gate inBits)} {x : BinVec inBits}
    {ws : List Nat} {vals : List Bool} (h : WiresAgree gs x ws vals) :
    WiresAgree (gs ++ extra) x ws vals := by
  refine ⟨h.1, fun w hw => Nat.lt_of_lt_of_le (h.2.1 w hw) (by simp), fun i hi => ?_⟩
  rw [evalGatesAux_append_getD_lt x gs extra (h.2.1 _ (List.getElem_mem hi))]
  exact h.2.2 i hi

/-- `WiresAgree` is equivalent to `ws.map (evalGatesAux x [] gs).getD = vals` plus bounds. -/
theorem wiresAgree_iff_map {inBits : Nat} {gs : List (Gate inBits)} {x : BinVec inBits}
    {ws : List Nat} {vals : List Bool} :
    WiresAgree gs x ws vals ↔
      (∀ w ∈ ws, w < gs.length) ∧
      ws.map (fun w => (evalGatesAux x [] gs).getD w false) = vals := by
  constructor
  · rintro ⟨hlen, hb, hget⟩
    refine ⟨hb, List.ext_getElem (by simpa using hlen) fun i h1 h2 => ?_⟩
    have hi : i < ws.length := by simpa using h1
    rw [List.getElem_map, hget i hi, kw98_getD_lt _ _ h2]
  · rintro ⟨hb, hmap⟩
    have hlen : ws.length = vals.length := by rw [← hmap]; simp
    refine ⟨hlen, hb, fun i hi => ?_⟩
    have hiv : i < vals.length := by omega
    have h0 := congrArg (fun l => l[i]?) hmap
    rw [kw98_getD_lt _ _ hiv]
    simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hiv] using h0

/-- Emits constant wires for a bitstring `bs`. -/
def emitConstBits {inBits : Nat} (gs : List (Gate inBits)) :
    List Bool → List (Gate inBits) × List Nat
  | [] => (gs, [])
  | b :: bs =>
    let (gs1, w) := addGate gs (.const b)
    let (gs2, ws) := emitConstBits gs1 bs
    (gs2, w :: ws)

/-- Correctness and size of `emitConstBits`. -/
theorem emitConstBits_spec {inBits : Nat} (gs : List (Gate inBits)) (bs : List Bool)
    (hwf : GatesWellFormed 0 gs) :
    let r := emitConstBits gs bs
    (∃ extra, r.1 = gs ++ extra) ∧ GatesWellFormed 0 r.1 ∧ r.1.length = gs.length + bs.length ∧
    ∀ x : BinVec inBits, WiresAgree r.1 x r.2 bs := by
  induction bs generalizing gs with
  | nil =>
    refine ⟨⟨[], by simp [emitConstBits]⟩, hwf, by simp [emitConstBits], fun x =>
      ⟨rfl, (fun _ h => by cases h), (fun _ hi => absurd hi (Nat.not_lt_zero _))⟩⟩
  | cons b bs ih =>
    have hwf1 : GatesWellFormed 0 (gs ++ [Gate.const b]) := gatesWellFormed_snoc hwf trivial
    obtain ⟨⟨ext, hext⟩, hwf2, hlen2, hag2⟩ := ih (gs ++ [Gate.const b]) hwf1
    refine ⟨⟨Gate.const b :: ext, by simpa [emitConstBits, addGate, List.append_assoc] using hext⟩,
      hwf2, by simp only [emitConstBits, addGate, hlen2, List.length_append, List.length_cons,
        List.length_nil]; omega, fun x => ?_⟩
    obtain ⟨hb2, hmap2⟩ := wiresAgree_iff_map.mp (hag2 x)
    apply wiresAgree_iff_map.mpr
    refine ⟨fun w hw => ?_, ?_⟩
    · simp only [emitConstBits, addGate, List.mem_cons] at hw ⊢
      rcases hw with rfl | hmem
      · rw [hext]; simp
      · exact hb2 w hmem
    · simp only [emitConstBits, addGate, List.map_cons, List.cons.injEq]
      refine ⟨?_, hmap2⟩
      rw [hext, evalGatesAux_append_getD_lt x (gs ++ [Gate.const b]) ext (by simp),
        evalGatesAux_snoc_last]; rfl

/-- Emits bitwise NOT on wire list `ws`. -/
def emitNotVec {inBits : Nat} (gs : List (Gate inBits)) :
    List Nat → List (Gate inBits) × List Nat
  | [] => (gs, [])
  | w :: ws =>
    let (gs1, w') := addGate gs (.not w)
    let (gs2, ws') := emitNotVec gs1 ws
    (gs2, w' :: ws')

/-- Correctness and size of `emitNotVec`. -/
theorem emitNotVec_spec {inBits : Nat} (gs : List (Gate inBits)) (ws : List Nat)
    (hwf : GatesWellFormed 0 gs) (hb : ∀ w ∈ ws, w < gs.length) :
    let r := emitNotVec gs ws
    (∃ extra, r.1 = gs ++ extra) ∧ GatesWellFormed 0 r.1 ∧ r.1.length = gs.length + ws.length ∧
    ∀ x vals, WiresAgree gs x ws vals → WiresAgree r.1 x r.2 (vals.map (! ·)) := by
  induction ws generalizing gs with
  | nil =>
    refine ⟨⟨[], by simp [emitNotVec]⟩, hwf, by simp [emitNotVec], fun x vals h => ?_⟩
    obtain ⟨hlen, _, _⟩ := h
    cases vals with
    | nil => exact ⟨rfl, (fun _ h => by cases h), (fun _ hi => absurd hi (Nat.not_lt_zero _))⟩
    | cons _ _ => simp at hlen
  | cons w ws ih =>
    have hw : w < gs.length := hb w (by simp)
    have hwf1 : GatesWellFormed 0 (gs ++ [Gate.not w]) := gatesWellFormed_snoc hwf hw
    have hb1 : ∀ u ∈ ws, u < (gs ++ [Gate.not w]).length := fun u hu =>
      Nat.lt_of_lt_of_le (hb u (by simp [hu])) (by simp)
    obtain ⟨⟨ext, hext⟩, hwf2, hlen2, hag2⟩ := ih (gs ++ [Gate.not w]) hwf1 hb1
    refine ⟨⟨Gate.not w :: ext, by simpa [emitNotVec, addGate, List.append_assoc] using hext⟩,
      hwf2, by simp only [emitNotVec, addGate, hlen2, List.length_append, List.length_cons,
        List.length_nil]; omega, fun x vals h => ?_⟩
    cases vals with
    | nil => exact absurd h.1 (by simp)
    | cons v vs =>
      have hhead : (evalGatesAux x [] gs).getD w false = v := h.2.2 0 (Nat.zero_lt_succ _)
      have htail : WiresAgree (gs ++ [Gate.not w]) x ws vs := by
        apply wiresAgree_append
        exact ⟨by simpa using h.1, fun u hu => h.2.1 u (by simp [hu]),
          fun i hi => h.2.2 (i + 1) (Nat.succ_lt_succ hi)⟩
      obtain ⟨hb2, hmap2⟩ := wiresAgree_iff_map.mp (hag2 x vs htail)
      apply wiresAgree_iff_map.mpr
      refine ⟨fun u hu => ?_, ?_⟩
      · simp only [emitNotVec, addGate, List.mem_cons] at hu ⊢
        rcases hu with rfl | hmem
        · rw [hext]; simp
        · exact hb2 u hmem
      · simp only [emitNotVec, addGate, List.map_cons, List.cons.injEq]
        refine ⟨?_, hmap2⟩
        rw [hext, evalGatesAux_append_getD_lt x (gs ++ [Gate.not w]) ext (by simp),
          evalGatesAux_snoc_last]
        simp only [Gate.eval, hhead]

/-- Emits a single `false` wire and slices `ws` from `start` of length `len`. -/
def emitSlicePad {inBits : Nat} (gs : List (Gate inBits)) (ws : List Nat) (start len : Nat) :
    List (Gate inBits) × List Nat :=
  let (gs1, fWire) := addGate gs (.const false)
  (gs1, (List.range len).map fun i => ws.getD (start + i) fWire)

/-- Correctness and size of `emitSlicePad`. -/
theorem emitSlicePad_spec {inBits : Nat} (gs : List (Gate inBits)) (ws : List Nat) (start len : Nat)
    (hwf : GatesWellFormed 0 gs) (hb : ∀ w ∈ ws, w < gs.length) :
    let r := emitSlicePad gs ws start len
    (∃ extra, r.1 = gs ++ extra) ∧ GatesWellFormed 0 r.1 ∧ r.1.length = gs.length + 1 ∧
    ∀ x vals, WiresAgree gs x ws vals → WiresAgree r.1 x r.2 (slicePad vals start len) := by
  have hwf1 : GatesWellFormed 0 (gs ++ [Gate.const false]) := gatesWellFormed_snoc hwf trivial
  refine ⟨⟨[Gate.const false], rfl⟩, hwf1, by simp [emitSlicePad, addGate], fun x vals h => ?_⟩
  refine ⟨by simp [emitSlicePad, addGate], fun u hu => ?_, fun i hi => ?_⟩
  · simp only [emitSlicePad, addGate, List.mem_map, List.mem_range] at hu ⊢
    obtain ⟨j, _, rfl⟩ := hu
    by_cases hj : start + j < ws.length
    · rw [kw98_getD_lt _ _ hj]
      exact Nat.lt_of_lt_of_le (hb _ (List.getElem_mem hj)) (by simp)
    · rw [kw98_getD_ge _ _ (Nat.le_of_not_lt hj)]
      simp
  · have hi' : i < len := by simpa [emitSlicePad, addGate] using hi
    simp only [emitSlicePad, addGate, List.getElem_map, List.getElem_range]
    rw [kw98_getD_lt (slicePad vals start len) false (by simp [hi'])]
    simp only [slicePad, List.getElem_map, List.getElem_range]
    by_cases hj : start + i < ws.length
    · rw [kw98_getD_lt _ _ hj,
        evalGatesAux_append_getD_lt x gs [Gate.const false] (hb _ (List.getElem_mem hj))]
      exact h.2.2 (start + i) hj
    · have hjv : vals.length ≤ start + i := by have := h.1; omega
      rw [kw98_getD_ge _ _ (Nat.le_of_not_lt hj), evalGatesAux_snoc_last,
        kw98_getD_ge _ _ hjv]; rfl

/-- Emits a single binary gate over two wires `a, b` with constant `false` default. -/
def emitBitAndVecAux {inBits : Nat} (ws₁ ws₂ : List Nat) (fWire : Nat) :
    List (Gate inBits) → Nat → List (Gate inBits) × List Nat
  | cur, 0 => (cur, [])
  | cur, k + 1 =>
    let (cur1, rest) := emitBitAndVecAux ws₁ ws₂ fWire cur k
    let (cur2, w) := addGate cur1 (.and (ws₁.getD k fWire) (ws₂.getD k fWire))
    (cur2, rest ++ [w])

/-- Emits bitwise AND of two wire lists, padded to `ws₁.length`. -/
def emitBitAndVec {inBits : Nat} (gs : List (Gate inBits)) (ws₁ ws₂ : List Nat) :
    List (Gate inBits) × List Nat :=
  let (gs0, fWire) := addGate gs (.const false)
  emitBitAndVecAux ws₁ ws₂ fWire gs0 ws₁.length

/-- Correctness and size of `emitBitAndVec`. -/
theorem emitBitAndVec_spec {inBits : Nat} (gs : List (Gate inBits)) (ws₁ ws₂ : List Nat)
    (hwf : GatesWellFormed 0 gs) (hb₁ : ∀ w ∈ ws₁, w < gs.length) (hb₂ : ∀ w ∈ ws₂, w < gs.length) :
    let r := emitBitAndVec gs ws₁ ws₂
    (∃ extra, r.1 = gs ++ extra) ∧ GatesWellFormed 0 r.1 ∧ r.1.length = gs.length + 1 + ws₁.length ∧
    ∀ x v₁ v₂, WiresAgree gs x ws₁ v₁ → WiresAgree gs x ws₂ v₂ →
      WiresAgree r.1 x r.2 (binOpPad (· && ·) v₁ v₂) := by
  let gs0 : List (Gate inBits) := gs ++ [Gate.const false]
  let fWire := gs.length
  have hwf0 : GatesWellFormed 0 gs0 := gatesWellFormed_snoc hwf trivial
  have hfLt : fWire < gs0.length := by simp [gs0, fWire]
  have hgetLt : ∀ (ws : List Nat), (∀ w ∈ ws, w < gs.length) → ∀ k, ws.getD k fWire < gs0.length := by
    intro ws hbw k
    by_cases hk : k < ws.length
    · rw [kw98_getD_lt _ _ hk]
      exact Nat.lt_of_lt_of_le (hbw _ (List.getElem_mem hk)) (by simp [gs0])
    · rw [kw98_getD_ge _ _ (Nat.le_of_not_lt hk)]
      exact hfLt
  have hAux : ∀ k,
      let r := emitBitAndVecAux ws₁ ws₂ fWire gs0 k
      (∃ ext, r.1 = gs0 ++ ext) ∧ GatesWellFormed 0 r.1 ∧ r.1.length = gs0.length + k ∧
      r.2.length = k ∧ (∀ w ∈ r.2, w < r.1.length) ∧
      ∀ x v₁ v₂, WiresAgree gs x ws₁ v₁ → WiresAgree gs x ws₂ v₂ →
        ∀ i, i < k →
          (evalGatesAux x [] r.1).getD (r.2.getD i 0) false = (v₁.getD i false && v₂.getD i false) := by
    intro k
    induction k with
    | zero =>
      exact ⟨⟨[], by simp [emitBitAndVecAux]⟩, hwf0, by simp [emitBitAndVecAux], rfl,
        (fun _ h => by cases h), (fun _ _ _ _ _ _ hi => by omega)⟩
    | succ k ih =>
      obtain ⟨⟨ext, hext⟩, hwf1, hlen1, hrLen1, hrb1, hget1⟩ := ih
      let r1 := emitBitAndVecAux ws₁ ws₂ fWire gs0 k
      have hw1 : ws₁.getD k fWire < r1.1.length := by
        change ws₁.getD k fWire < (emitBitAndVecAux ws₁ ws₂ fWire gs0 k).1.length
        rw [hlen1]; exact Nat.lt_of_lt_of_le (hgetLt ws₁ hb₁ k) (by omega)
      have hw2 : ws₂.getD k fWire < r1.1.length := by
        change ws₂.getD k fWire < (emitBitAndVecAux ws₁ ws₂ fWire gs0 k).1.length
        rw [hlen1]; exact Nat.lt_of_lt_of_le (hgetLt ws₂ hb₂ k) (by omega)
      have hwf2 : GatesWellFormed 0 (r1.1 ++ [Gate.and (ws₁.getD k fWire) (ws₂.getD k fWire)]) :=
        gatesWellFormed_snoc hwf1 ⟨hw1, hw2⟩
      refine ⟨⟨ext ++ [Gate.and (ws₁.getD k fWire) (ws₂.getD k fWire)], ?_⟩,
        hwf2, ?_, ?_, fun w hw => ?_, fun x v₁ v₂ h1 h2 i hi => ?_⟩
      · simp only [emitBitAndVecAux, addGate]; rw [hext, List.append_assoc]
      · simp only [emitBitAndVecAux, addGate, List.length_append, List.length_cons,
          List.length_nil, hlen1]; omega
      · simp only [emitBitAndVecAux, addGate, List.length_append, List.length_cons,
          List.length_nil, hrLen1]
      · simp only [emitBitAndVecAux, addGate, List.mem_append, List.mem_singleton] at hw ⊢
        rcases hw with hmem | rfl
        · exact Nat.lt_of_lt_of_le (hrb1 w hmem) (by simp)
        · simp
      · simp only [emitBitAndVecAux, addGate]
        by_cases hik : i < k
        · have hiLen : i < (emitBitAndVecAux ws₁ ws₂ fWire gs0 k).2.length := by omega
          have hgetEq : ((emitBitAndVecAux ws₁ ws₂ fWire gs0 k).2 ++
              [(emitBitAndVecAux ws₁ ws₂ fWire gs0 k).1.length]).getD i 0 =
              (emitBitAndVecAux ws₁ ws₂ fWire gs0 k).2.getD i 0 := by
            rw [kw98_getD_lt _ _ (by simp; omega), List.getElem_append_left hiLen,
              kw98_getD_lt _ _ hiLen]
          rw [hgetEq, evalGatesAux_append_getD_lt x _ _ (by
            rw [kw98_getD_lt _ _ hiLen]; exact hrb1 _ (List.getElem_mem hiLen))]
          exact hget1 x v₁ v₂ h1 h2 i hik
        · have hikEq : i = k := by omega
          subst hikEq
          have hgetEq : ((emitBitAndVecAux ws₁ ws₂ fWire gs0 i).2 ++
              [(emitBitAndVecAux ws₁ ws₂ fWire gs0 i).1.length]).getD i 0 =
              (emitBitAndVecAux ws₁ ws₂ fWire gs0 i).1.length := by
            rw [kw98_getD_lt _ _ (by simp [hrLen1]),
              List.getElem_append_right (by omega)]; simp [hrLen1]
          rw [hgetEq, evalGatesAux_snoc_last]
          have hval : ∀ (ws : List Nat) (vs : List Bool), WiresAgree gs x ws vs →
              (evalGatesAux x [] (emitBitAndVecAux ws₁ ws₂ fWire gs0 i).1).getD
                (ws.getD i fWire) false = vs.getD i false := by
            intro ws vs hag
            rw [hext, evalGatesAux_append_getD_lt x gs0 ext (hgetLt ws hag.2.1 i)]
            by_cases hiw : i < ws.length
            · rw [kw98_getD_lt _ _ hiw,
                evalGatesAux_append_getD_lt x gs [Gate.const false] (hag.2.1 _ (List.getElem_mem hiw))]
              exact hag.2.2 i hiw
            · have hiv : vs.length ≤ i := by have := hag.1; omega
              rw [kw98_getD_ge _ _ (Nat.le_of_not_lt hiw), evalGatesAux_snoc_last,
                kw98_getD_ge _ _ hiv]; rfl
          simp only [Gate.eval, hval ws₁ v₁ h1, hval ws₂ v₂ h2]
  obtain ⟨⟨ext, hext⟩, hwfF, hlenF, hrLenF, hrbF, hgetF⟩ := hAux ws₁.length
  dsimp only [gs0, fWire] at hext hwfF hlenF hrLenF hrbF hgetF
  refine ⟨⟨Gate.const false :: ext, by simpa [emitBitAndVec, addGate, List.append_assoc] using hext⟩,
    hwfF, by simpa [emitBitAndVec, addGate] using hlenF, fun x v₁ v₂ h1 h2 => ?_⟩
  refine ⟨by simp only [emitBitAndVec, addGate, binOpPad, List.length_map, List.length_range]
             rw [hrLenF, h1.1], hrbF, fun i hi => ?_⟩
  have hi' : i < ws₁.length := by simpa [emitBitAndVec, addGate, hrLenF] using hi
  have hiv : i < v₁.length := by have := h1.1; omega
  have h0 := hgetF x v₁ v₂ h1 h2 i hi'
  rw [kw98_getD_lt (emitBitAndVecAux ws₁ ws₂ gs.length (gs ++ [Gate.const false]) ws₁.length).2 0
    (by rw [hrLenF]; exact hi')] at h0
  change (evalGatesAux x [] (emitBitAndVecAux ws₁ ws₂ gs.length (gs ++ [Gate.const false]) ws₁.length).1).getD
    ((emitBitAndVecAux ws₁ ws₂ gs.length (gs ++ [Gate.const false]) ws₁.length).2[i]'(by rw [hrLenF]; exact hi'))
    false = _
  rw [h0, kw98_getD_lt (binOpPad (· && ·) v₁ v₂) false (by simp [hiv])]
  simp [binOpPad]

/-- Emits AND-reduction of wire list `ws`. -/
def emitReduceAnd {inBits : Nat} (gs : List (Gate inBits)) (ws : List Nat) :
    List (Gate inBits) × Nat :=
  let (gs0, tWire) := addGate gs (.const true)
  ws.foldl (fun (acc : List (Gate inBits) × Nat) w => addGate acc.1 (.and acc.2 w)) (gs0, tWire)

/-- Correctness and size of `emitReduceAnd`. -/
theorem emitReduceAnd_spec {inBits : Nat} (gs : List (Gate inBits)) (ws : List Nat)
    (hwf : GatesWellFormed 0 gs) (hb : ∀ w ∈ ws, w < gs.length) :
    let r := emitReduceAnd gs ws
    (∃ extra, r.1 = gs ++ extra) ∧ GatesWellFormed 0 r.1 ∧ r.1.length = gs.length + 1 + ws.length ∧
    r.2 < r.1.length ∧
    ∀ x vals, WiresAgree gs x ws vals →
      (evalGatesAux x [] r.1).getD r.2 false = vals.all (fun b => b) := by
  have hFold : ∀ (cur : List (Gate inBits)) (acc : Nat) (us : List Nat),
      GatesWellFormed 0 cur → acc < cur.length → (∀ u ∈ us, u < cur.length) →
      let r := us.foldl (fun (p : List (Gate inBits) × Nat) u => addGate p.1 (.and p.2 u)) (cur, acc)
      (∃ ext, r.1 = cur ++ ext) ∧ GatesWellFormed 0 r.1 ∧ r.1.length = cur.length + us.length ∧
      r.2 < r.1.length ∧
      ∀ x (vs : List Bool) (a0 : Bool),
        (evalGatesAux x [] cur).getD acc false = a0 → WiresAgree cur x us vs →
        (evalGatesAux x [] r.1).getD r.2 false = (a0 && vs.all (fun b => b)) := by
    intro cur acc us
    induction us generalizing cur acc with
    | nil =>
      intro hwfC hacc _
      refine ⟨⟨[], by simp⟩, hwfC, by simp, hacc, fun x vs a0 ha0 hag => ?_⟩
      cases vs with
      | nil => simpa using ha0
      | cons _ _ => exact absurd hag.1 (by simp)
    | cons u us ih =>
      intro hwfC hacc hbu
      have hu : u < cur.length := hbu u (by simp)
      have hwf1 : GatesWellFormed 0 (cur ++ [Gate.and acc u]) := gatesWellFormed_snoc hwfC ⟨hacc, hu⟩
      obtain ⟨⟨ext, hext⟩, hwf2, hlen2, hlt2, hval2⟩ :=
        ih (cur ++ [Gate.and acc u]) cur.length hwf1 (by simp)
          (fun w hw => Nat.lt_of_lt_of_le (hbu w (by simp [hw])) (by simp))
      refine ⟨⟨Gate.and acc u :: ext, by
          simp only [List.foldl_cons]; change (List.foldl _ (cur ++ [Gate.and acc u], cur.length) us).1 = _
          rw [hext]; simp [List.append_assoc]⟩,
        hwf2, by
          simp only [List.foldl_cons, List.length_cons]
          change (List.foldl _ (cur ++ [Gate.and acc u], cur.length) us).1.length = _
          rw [hlen2]; simp; omega,
        hlt2, fun x vs a0 ha0 hag => ?_⟩
      cases vs with
      | nil => exact absurd hag.1 (by simp)
      | cons v vs =>
        have hhead : (evalGatesAux x [] cur).getD u false = v := hag.2.2 0 (Nat.zero_lt_succ _)
        have ha1 : (evalGatesAux x [] (cur ++ [Gate.and acc u])).getD cur.length false = (a0 && v) := by
          rw [evalGatesAux_snoc_last]; simp only [Gate.eval]; rw [ha0, hhead]
        have htail : WiresAgree (cur ++ [Gate.and acc u]) x us vs :=
          wiresAgree_append ⟨by simpa using hag.1, fun w hw => hag.2.1 w (by simp [hw]),
            fun i hi => hag.2.2 (i + 1) (Nat.succ_lt_succ hi)⟩
        have hres := hval2 x vs (a0 && v) ha1 htail
        simp only [List.foldl_cons, List.all_cons]
        rw [← Bool.and_assoc]
        exact hres
  have hwf0 : GatesWellFormed 0 (gs ++ [Gate.const true]) := gatesWellFormed_snoc hwf trivial
  obtain ⟨⟨ext, hext⟩, hwfF, hlenF, hltF, hvalF⟩ :=
    hFold (gs ++ [Gate.const true]) gs.length ws hwf0 (by simp)
      (fun w hw => Nat.lt_of_lt_of_le (hb w hw) (by simp))
  refine ⟨⟨Gate.const true :: ext, by simpa [emitReduceAnd, addGate, List.append_assoc] using hext⟩,
    hwfF, by simpa [emitReduceAnd, addGate] using hlenF, hltF, fun x vals hag => ?_⟩
  have ha0 : (evalGatesAux x [] (gs ++ [Gate.const true])).getD gs.length false = true := by
    rw [evalGatesAux_snoc_last]; rfl
  simpa [emitReduceAnd, addGate] using hvalF x vals true ha0 (wiresAgree_append hag)

/-- Emits a single XOR gate `a ⊕ b` in 4 fan-in-2 gates: `(a ∨ b) ∧ ¬(a ∧ b)`. -/
def emitXor1 {inBits : Nat} (gs : List (Gate inBits)) (a b : Nat) :
    List (Gate inBits) × Nat :=
  let (gs1, wOr) := addGate gs (.or a b)
  let (gs2, wAnd) := addGate gs1 (.and a b)
  let (gs3, wNand) := addGate gs2 (.not wAnd)
  addGate gs3 (.and wOr wNand)

/-- Correctness and size of `emitXor1`. -/
theorem emitXor1_spec {inBits : Nat} (gs : List (Gate inBits)) (a b : Nat)
    (hwf : GatesWellFormed 0 gs) (ha : a < gs.length) (hb : b < gs.length) :
    let r := emitXor1 gs a b
    (∃ ext, r.1 = gs ++ ext) ∧ GatesWellFormed 0 r.1 ∧ r.1.length = gs.length + 4 ∧
    r.2 < r.1.length ∧
    ∀ x : BinVec inBits,
      (evalGatesAux x [] r.1).getD r.2 false =
        xor ((evalGatesAux x [] gs).getD a false) ((evalGatesAux x [] gs).getD b false) := by
  have hwf1 : GatesWellFormed 0 (gs ++ [Gate.or a b]) := gatesWellFormed_snoc hwf ⟨ha, hb⟩
  have hwf2 : GatesWellFormed 0 (gs ++ [Gate.or a b] ++ [Gate.and a b]) :=
    gatesWellFormed_snoc hwf1 ⟨Nat.lt_of_lt_of_le ha (by simp), Nat.lt_of_lt_of_le hb (by simp)⟩
  have hwf3 : GatesWellFormed 0 (gs ++ [Gate.or a b] ++ [Gate.and a b] ++ [Gate.not (gs.length + 1)]) :=
    gatesWellFormed_snoc hwf2 (by simp [Gate.Bounded])
  have hwf4 : GatesWellFormed 0
      (gs ++ [Gate.or a b] ++ [Gate.and a b] ++ [Gate.not (gs.length + 1)] ++
        [Gate.and gs.length (gs.length + 2)]) :=
    gatesWellFormed_snoc hwf3 (by simp [Gate.Bounded])
  refine ⟨⟨[Gate.or a b, Gate.and a b, Gate.not (gs.length + 1), Gate.and gs.length (gs.length + 2)],
    by simp [emitXor1, addGate, List.append_assoc]⟩,
    by simpa [emitXor1, addGate] using hwf4, by simp [emitXor1, addGate], by simp [emitXor1, addGate],
    fun x => ?_⟩
  simp only [emitXor1, addGate]
  rw [evalGatesAux_snoc_last]
  simp only [Gate.eval]
  have h1 : (evalGatesAux x [] (gs ++ [Gate.or a b] ++ [Gate.and a b] ++ [Gate.not (gs.length + 1)])).getD
      gs.length false = ((evalGatesAux x [] gs).getD a false || (evalGatesAux x [] gs).getD b false) := by
    rw [show gs ++ [Gate.or a b] ++ [Gate.and a b] ++ [Gate.not (gs.length + 1)] =
        (gs ++ [Gate.or a b]) ++ [Gate.and a b, Gate.not (gs.length + 1)] by simp [List.append_assoc],
      evalGatesAux_append_getD_lt x (gs ++ [Gate.or a b]) _ (by simp), evalGatesAux_snoc_last]; rfl
  have h2 : (evalGatesAux x [] (gs ++ [Gate.or a b] ++ [Gate.and a b] ++ [Gate.not (gs.length + 1)])).getD
      (gs.length + 2) false =
      !((evalGatesAux x [] gs).getD a false && (evalGatesAux x [] gs).getD b false) := by
    have hl : (gs ++ [Gate.or a b] ++ [Gate.and a b]).length = gs.length + 2 := by simp
    rw [← hl, evalGatesAux_snoc_last]; simp only [Gate.eval]
    have hl1 : (gs ++ [Gate.or a b]).length = gs.length + 1 := by simp
    rw [← hl1, evalGatesAux_snoc_last]; simp only [Gate.eval]
    rw [evalGatesAux_append_getD_lt x gs [Gate.or a b] ha, evalGatesAux_append_getD_lt x gs [Gate.or a b] hb]
  have hlenEq : (gs ++ [Gate.or a b] ++ [Gate.and a b]).length = gs.length + 2 := by simp
  have hlenEq1 : (gs ++ [Gate.or a b]).length = gs.length + 1 := by simp
  rw [hlenEq1, hlenEq, h1, h2]
  cases (evalGatesAux x [] gs).getD a false <;> cases (evalGatesAux x [] gs).getD b false <;> rfl

/-- Emits XOR-reduction (parity) of wire list `ws`. -/
def emitReduceXor {inBits : Nat} (gs : List (Gate inBits)) (ws : List Nat) :
    List (Gate inBits) × Nat :=
  let (gs0, fWire) := addGate gs (.const false)
  ws.foldl (fun (acc : List (Gate inBits) × Nat) w => emitXor1 acc.1 acc.2 w) (gs0, fWire)

/-- Correctness and size of `emitReduceXor`. -/
theorem emitReduceXor_spec {inBits : Nat} (gs : List (Gate inBits)) (ws : List Nat)
    (hwf : GatesWellFormed 0 gs) (hb : ∀ w ∈ ws, w < gs.length) :
    let r := emitReduceXor gs ws
    (∃ extra, r.1 = gs ++ extra) ∧ GatesWellFormed 0 r.1 ∧ r.1.length = gs.length + 1 + 4 * ws.length ∧
    r.2 < r.1.length ∧
    ∀ x vals, WiresAgree gs x ws vals →
      (evalGatesAux x [] r.1).getD r.2 false = vals.foldl xor false := by
  have hFold : ∀ (cur : List (Gate inBits)) (acc : Nat) (us : List Nat),
      GatesWellFormed 0 cur → acc < cur.length → (∀ u ∈ us, u < cur.length) →
      let r := us.foldl (fun (p : List (Gate inBits) × Nat) u => emitXor1 p.1 p.2 u) (cur, acc)
      (∃ ext, r.1 = cur ++ ext) ∧ GatesWellFormed 0 r.1 ∧ r.1.length = cur.length + 4 * us.length ∧
      r.2 < r.1.length ∧
      ∀ x (vs : List Bool) (a0 : Bool),
        (evalGatesAux x [] cur).getD acc false = a0 → WiresAgree cur x us vs →
        (evalGatesAux x [] r.1).getD r.2 false = vs.foldl xor a0 := by
    intro cur acc us
    induction us generalizing cur acc with
    | nil =>
      intro hwfC hacc _
      refine ⟨⟨[], by simp⟩, hwfC, by simp, hacc, fun x vs a0 ha0 hag => ?_⟩
      cases vs with
      | nil => exact ha0
      | cons _ _ => exact absurd hag.1 (by simp)
    | cons u us ih =>
      intro hwfC hacc hbu
      have hu : u < cur.length := hbu u (by simp)
      obtain ⟨⟨ext1, hext1⟩, hwf1, hlen1, hlt1, hval1⟩ := emitXor1_spec cur acc u hwfC hacc hu
      obtain ⟨⟨ext2, hext2⟩, hwf2, hlen2, hlt2, hval2⟩ :=
        ih (emitXor1 cur acc u).1 (emitXor1 cur acc u).2 hwf1 hlt1
          (fun w hw => by rw [hlen1]; exact Nat.lt_of_lt_of_le (hbu w (by simp [hw])) (by omega))
      refine ⟨⟨ext1 ++ ext2, by rw [List.foldl_cons, hext2, hext1, List.append_assoc]⟩,
        hwf2, by simp only [List.foldl_cons, hlen2, hlen1, List.length_cons]; omega, hlt2,
        fun x vs a0 ha0 hag => ?_⟩
      cases vs with
      | nil => exact absurd hag.1 (by simp)
      | cons v vs =>
        have hhead : (evalGatesAux x [] cur).getD u false = v := hag.2.2 0 (Nat.zero_lt_succ _)
        have ha1 : (evalGatesAux x [] (emitXor1 cur acc u).1).getD (emitXor1 cur acc u).2 false =
            xor a0 v := by rw [hval1 x, ha0, hhead]
        have htail : WiresAgree (emitXor1 cur acc u).1 x us vs := by
          rw [hext1]
          exact wiresAgree_append ⟨by simpa using hag.1, fun w hw => hag.2.1 w (by simp [hw]),
            fun i hi => hag.2.2 (i + 1) (Nat.succ_lt_succ hi)⟩
        simpa [List.foldl_cons] using hval2 x vs (xor a0 v) ha1 htail
  have hwf0 : GatesWellFormed 0 (gs ++ [Gate.const false]) := gatesWellFormed_snoc hwf trivial
  obtain ⟨⟨ext, hext⟩, hwfF, hlenF, hltF, hvalF⟩ :=
    hFold (gs ++ [Gate.const false]) gs.length ws hwf0 (by simp)
      (fun w hw => Nat.lt_of_lt_of_le (hb w hw) (by simp))
  refine ⟨⟨Gate.const false :: ext, by simpa [emitReduceXor, addGate, List.append_assoc] using hext⟩,
    hwfF, by simpa [emitReduceXor, addGate] using hlenF, hltF, fun x vals hag => ?_⟩
  have ha0 : (evalGatesAux x [] (gs ++ [Gate.const false])).getD gs.length false = false := by
    rw [evalGatesAux_snoc_last]; rfl
  simpa [emitReduceXor, addGate] using hvalF x vals false ha0 (wiresAgree_append hag)

/-- Emits a 1-bit multiplexer `if c then t else e` in 4 gates: `(c ∧ t) ∨ (¬c ∧ e)`. -/
def emitMux1 {inBits : Nat} (gs : List (Gate inBits)) (c t e : Nat) :
    List (Gate inBits) × Nat :=
  let (gs1, nc) := addGate gs (.not c)
  let (gs2, ct) := addGate gs1 (.and c t)
  let (gs3, nce) := addGate gs2 (.and nc e)
  addGate gs3 (.or ct nce)

/-- Correctness and size of `emitMux1`. -/
theorem emitMux1_spec {inBits : Nat} (gs : List (Gate inBits)) (c t e : Nat)
    (hwf : GatesWellFormed 0 gs) (hc : c < gs.length) (ht : t < gs.length) (he : e < gs.length) :
    let r := emitMux1 gs c t e
    (∃ ext, r.1 = gs ++ ext) ∧ GatesWellFormed 0 r.1 ∧ r.1.length = gs.length + 4 ∧
    r.2 < r.1.length ∧
    ∀ x : BinVec inBits,
      (evalGatesAux x [] r.1).getD r.2 false =
        if (evalGatesAux x [] gs).getD c false then (evalGatesAux x [] gs).getD t false
        else (evalGatesAux x [] gs).getD e false := by
  have hwf1 : GatesWellFormed 0 (gs ++ [Gate.not c]) := gatesWellFormed_snoc hwf hc
  have hwf2 : GatesWellFormed 0 (gs ++ [Gate.not c] ++ [Gate.and c t]) :=
    gatesWellFormed_snoc hwf1 ⟨Nat.lt_of_lt_of_le hc (by simp), Nat.lt_of_lt_of_le ht (by simp)⟩
  have hwf3 : GatesWellFormed 0 (gs ++ [Gate.not c] ++ [Gate.and c t] ++ [Gate.and gs.length e]) :=
    gatesWellFormed_snoc hwf2 ⟨by simp, Nat.lt_of_lt_of_le he (by simp)⟩
  have hwf4 : GatesWellFormed 0
      (gs ++ [Gate.not c] ++ [Gate.and c t] ++ [Gate.and gs.length e] ++
        [Gate.or (gs.length + 1) (gs.length + 2)]) :=
    gatesWellFormed_snoc hwf3 (by simp [Gate.Bounded])
  refine ⟨⟨[Gate.not c, Gate.and c t, Gate.and gs.length e, Gate.or (gs.length + 1) (gs.length + 2)],
    by simp [emitMux1, addGate, List.append_assoc]⟩,
    by simpa [emitMux1, addGate] using hwf4, by simp [emitMux1, addGate], by simp [emitMux1, addGate],
    fun x => ?_⟩
  simp only [emitMux1, addGate]
  rw [evalGatesAux_snoc_last]; simp only [Gate.eval]
  have hlen1 : (gs ++ [Gate.not c]).length = gs.length + 1 := by simp
  have hlen2 : (gs ++ [Gate.not c] ++ [Gate.and c t]).length = gs.length + 2 := by simp
  have hct : (evalGatesAux x [] (gs ++ [Gate.not c] ++ [Gate.and c t] ++ [Gate.and gs.length e])).getD
      (gs.length + 1) false =
      ((evalGatesAux x [] gs).getD c false && (evalGatesAux x [] gs).getD t false) := by
    rw [evalGatesAux_append_getD_lt x (gs ++ [Gate.not c] ++ [Gate.and c t]) _ (by simp),
      ← hlen1, evalGatesAux_snoc_last]; simp only [Gate.eval]
    rw [evalGatesAux_append_getD_lt x gs [Gate.not c] hc, evalGatesAux_append_getD_lt x gs [Gate.not c] ht]
  have hnce : (evalGatesAux x [] (gs ++ [Gate.not c] ++ [Gate.and c t] ++ [Gate.and gs.length e])).getD
      (gs.length + 2) false =
      (!((evalGatesAux x [] gs).getD c false) && (evalGatesAux x [] gs).getD e false) := by
    rw [← hlen2, evalGatesAux_snoc_last]; simp only [Gate.eval]
    rw [evalGatesAux_append_getD_lt x (gs ++ [Gate.not c]) [Gate.and c t] (by simp),
      evalGatesAux_snoc_last,
      show gs ++ [Gate.not c] ++ [Gate.and c t] = gs ++ [Gate.not c, Gate.and c t] by simp [List.append_assoc],
      evalGatesAux_append_getD_lt x gs _ he]; rfl
  rw [hlen1, hlen2, hct, hnce]
  cases (evalGatesAux x [] gs).getD c false <;> cases (evalGatesAux x [] gs).getD t false <;>
    cases (evalGatesAux x [] gs).getD e false <;> rfl

/-- Auxiliary vector multiplexer emitting `k` bits. -/
def emitMuxVecAux {inBits : Nat} (c fWire : Nat) (tws ews : List Nat) :
    List (Gate inBits) → Nat → List (Gate inBits) × List Nat
  | cur, 0 => (cur, [])
  | cur, k + 1 =>
    let (cur1, rest) := emitMuxVecAux c fWire tws ews cur k
    let (cur2, w) := emitMux1 cur1 c (tws.getD k fWire) (ews.getD k fWire)
    (cur2, rest ++ [w])

/-- Emits a vector multiplexer selecting `tws` if `c` else `ews` (padded to `tws.length`). -/
def emitMuxVec {inBits : Nat} (gs : List (Gate inBits)) (c : Nat) (tws ews : List Nat) :
    List (Gate inBits) × List Nat :=
  let (gs0, fWire) := addGate gs (.const false)
  emitMuxVecAux c fWire tws ews gs0 tws.length

/-- Correctness and size of `emitMuxVec`. -/
theorem emitMuxVec_spec {inBits : Nat} (gs : List (Gate inBits)) (c : Nat) (tws ews : List Nat)
    (hwf : GatesWellFormed 0 gs) (hc : c < gs.length)
    (hbt : ∀ w ∈ tws, w < gs.length) (hbe : ∀ w ∈ ews, w < gs.length) :
    let r := emitMuxVec gs c tws ews
    (∃ ext, r.1 = gs ++ ext) ∧ GatesWellFormed 0 r.1 ∧ r.1.length = gs.length + 1 + 4 * tws.length ∧
    ∀ x tv ev, WiresAgree gs x tws tv → WiresAgree gs x ews ev →
      WiresAgree r.1 x r.2
        (if (evalGatesAux x [] gs).getD c false then tv else slicePad ev 0 tv.length) := by
  let gs0 : List (Gate inBits) := gs ++ [Gate.const false]
  let fWire := gs.length
  have hwf0 : GatesWellFormed 0 gs0 := gatesWellFormed_snoc hwf trivial
  have hgetLt : ∀ (ws : List Nat), (∀ w ∈ ws, w < gs.length) → ∀ k, ws.getD k fWire < gs0.length := by
    intro ws hbw k
    by_cases hk : k < ws.length
    · rw [kw98_getD_lt _ _ hk]
      exact Nat.lt_of_lt_of_le (hbw _ (List.getElem_mem hk)) (by simp [gs0])
    · rw [kw98_getD_ge _ _ (Nat.le_of_not_lt hk)]
      simp [gs0, fWire]
  have hAux : ∀ k,
      let r := emitMuxVecAux c fWire tws ews gs0 k
      (∃ ext, r.1 = gs0 ++ ext) ∧ GatesWellFormed 0 r.1 ∧ r.1.length = gs0.length + 4 * k ∧
      r.2.length = k ∧ (∀ w ∈ r.2, w < r.1.length) ∧
      ∀ x tv ev, WiresAgree gs x tws tv → WiresAgree gs x ews ev →
        ∀ i, i < k →
          (evalGatesAux x [] r.1).getD (r.2.getD i 0) false =
            if (evalGatesAux x [] gs).getD c false then tv.getD i false else ev.getD i false := by
    intro k
    induction k with
    | zero =>
      exact ⟨⟨[], by simp [emitMuxVecAux]⟩, hwf0, by simp [emitMuxVecAux], rfl,
        (fun _ h => by cases h), (fun _ _ _ _ _ _ hi => by omega)⟩
    | succ k ih =>
      obtain ⟨⟨ext, hext⟩, hwf1, hlen1, hrLen1, hrb1, hget1⟩ := ih
      have hc1 : c < (emitMuxVecAux c fWire tws ews gs0 k).1.length := by
        rw [hlen1]; exact Nat.lt_of_lt_of_le hc (by simp [gs0]; omega)
      have ht1 : tws.getD k fWire < (emitMuxVecAux c fWire tws ews gs0 k).1.length := by
        rw [hlen1]; exact Nat.lt_of_lt_of_le (hgetLt tws hbt k) (by omega)
      have he1 : ews.getD k fWire < (emitMuxVecAux c fWire tws ews gs0 k).1.length := by
        rw [hlen1]; exact Nat.lt_of_lt_of_le (hgetLt ews hbe k) (by omega)
      obtain ⟨⟨extM, hextM⟩, hwf2, hlen2, hlt2, hval2⟩ :=
        emitMux1_spec (emitMuxVecAux c fWire tws ews gs0 k).1 c _ _ hwf1 hc1 ht1 he1
      refine ⟨⟨ext ++ extM, by simp only [emitMuxVecAux]; rw [hextM, hext, List.append_assoc]⟩,
        hwf2, by simp only [emitMuxVecAux]; omega,
        by simp only [emitMuxVecAux, List.length_append, List.length_cons, List.length_nil, hrLen1],
        fun w hw => ?_, fun x tv ev htv hev i hi => ?_⟩
      · simp only [emitMuxVecAux, List.mem_append, List.mem_singleton] at hw ⊢
        rcases hw with hmem | rfl
        · rw [hlen2]; exact Nat.lt_of_lt_of_le (hrb1 w hmem) (by omega)
        · exact hlt2
      · simp only [emitMuxVecAux]
        by_cases hik : i < k
        · have hiLen : i < (emitMuxVecAux c fWire tws ews gs0 k).2.length := by omega
          have hgetEq : ((emitMuxVecAux c fWire tws ews gs0 k).2 ++
              [(emitMux1 (emitMuxVecAux c fWire tws ews gs0 k).1 c
                (tws.getD k fWire) (ews.getD k fWire)).2]).getD i 0 =
              (emitMuxVecAux c fWire tws ews gs0 k).2.getD i 0 := by
            rw [kw98_getD_lt _ _ (by simp; omega), List.getElem_append_left hiLen,
              kw98_getD_lt _ _ hiLen]
          rw [hgetEq, hextM, evalGatesAux_append_getD_lt x _ extM (by
            rw [kw98_getD_lt _ _ hiLen]; exact hrb1 _ (List.getElem_mem hiLen))]
          exact hget1 x tv ev htv hev i hik
        · have hikEq : i = k := by omega
          subst hikEq
          have hgetEq : ((emitMuxVecAux c fWire tws ews gs0 i).2 ++
              [(emitMux1 (emitMuxVecAux c fWire tws ews gs0 i).1 c
                (tws.getD i fWire) (ews.getD i fWire)).2]).getD i 0 =
              (emitMux1 (emitMuxVecAux c fWire tws ews gs0 i).1 c
                (tws.getD i fWire) (ews.getD i fWire)).2 := by
            rw [kw98_getD_lt _ _ (by simp [hrLen1]),
              List.getElem_append_right (by omega)]; simp [hrLen1]
          rw [hgetEq, hval2 x]
          have hvalC : (evalGatesAux x [] (emitMuxVecAux c fWire tws ews gs0 i).1).getD c false =
              (evalGatesAux x [] gs).getD c false := by
            rw [hext, evalGatesAux_append_getD_lt x gs0 ext (Nat.lt_of_lt_of_le hc (by simp [gs0])),
              evalGatesAux_append_getD_lt x gs [Gate.const false] hc]
          have hvalW : ∀ (ws : List Nat) (vs : List Bool), WiresAgree gs x ws vs →
              (evalGatesAux x [] (emitMuxVecAux c fWire tws ews gs0 i).1).getD
                (ws.getD i fWire) false = vs.getD i false := by
            intro ws vs hag
            rw [hext, evalGatesAux_append_getD_lt x gs0 ext (hgetLt ws hag.2.1 i)]
            by_cases hiw : i < ws.length
            · rw [kw98_getD_lt _ _ hiw,
                evalGatesAux_append_getD_lt x gs [Gate.const false] (hag.2.1 _ (List.getElem_mem hiw))]
              exact hag.2.2 i hiw
            · have hiv : vs.length ≤ i := by have := hag.1; omega
              rw [kw98_getD_ge _ _ (Nat.le_of_not_lt hiw), evalGatesAux_snoc_last,
                kw98_getD_ge _ _ hiv]; rfl
          rw [hvalC, hvalW tws tv htv, hvalW ews ev hev]
  obtain ⟨⟨ext, hext⟩, hwfF, hlenF, hrLenF, hrbF, hgetF⟩ := hAux tws.length
  dsimp only [gs0, fWire] at hext hwfF hlenF hrLenF hrbF hgetF
  refine ⟨⟨Gate.const false :: ext, by simpa [emitMuxVec, addGate, List.append_assoc] using hext⟩,
    hwfF, by simpa [emitMuxVec, addGate] using hlenF, fun x tv ev htv hev => ?_⟩
  refine ⟨by split_ifs
             · simp only [emitMuxVec, addGate]; rw [hrLenF, htv.1]
             · simp only [emitMuxVec, addGate, slicePad, List.length_map, List.length_range]
               rw [hrLenF, htv.1], hrbF, fun i hi => ?_⟩
  have hi' : i < tws.length := by simpa [emitMuxVec, addGate, hrLenF] using hi
  have hitv : i < tv.length := by have := htv.1; omega
  have h0 := hgetF x tv ev htv hev i hi'
  rw [kw98_getD_lt (emitMuxVecAux c gs.length tws ews (gs ++ [Gate.const false]) tws.length).2 0
    (by rw [hrLenF]; exact hi')] at h0
  change (evalGatesAux x [] (emitMuxVecAux c gs.length tws ews (gs ++ [Gate.const false]) tws.length).1).getD
    ((emitMuxVecAux c gs.length tws ews (gs ++ [Gate.const false]) tws.length).2[i]'(by rw [hrLenF]; exact hi'))
    false = _
  rw [h0]
  split_ifs
  · rfl
  · rw [kw98_getD_lt (slicePad ev 0 tv.length) false (by simp [hitv])]; simp [slicePad]

/-- Emits a single wire testing equality of wire vector `idxWs` with bitstring `bits`. -/
def emitEqBitsAux {inBits : Nat} :
    List (Gate inBits) → Nat → List Nat → List Bool → List (Gate inBits) × Nat
  | cur, acc, [], _ => (cur, acc)
  | cur, acc, _, [] => (cur, acc)
  | cur, acc, w :: ws, b :: bs =>
    let (cur1, lit) := if b then (cur, w) else addGate cur (.not w)
    let (cur2, acc') := addGate cur1 (.and acc lit)
    emitEqBitsAux cur2 acc' ws bs

/-- Emits a wire testing equality of `idxWs` with `target` (when `target.length = idxWs.length`). -/
def emitEqBits {inBits : Nat} (gs : List (Gate inBits)) (idxWs : List Nat) (target : List Bool) :
    List (Gate inBits) × Nat :=
  let (gs0, tWire) := addGate gs (.const true)
  emitEqBitsAux gs0 tWire idxWs target

/-- Correctness and size of `emitEqBits`. -/
theorem emitEqBits_spec {inBits : Nat} (gs : List (Gate inBits)) (idxWs : List Nat)
    (target : List Bool) (htLen : target.length = idxWs.length)
    (hwf : GatesWellFormed 0 gs) (hb : ∀ w ∈ idxWs, w < gs.length) :
    let r := emitEqBits gs idxWs target
    (∃ ext, r.1 = gs ++ ext) ∧ GatesWellFormed 0 r.1 ∧ r.1.length ≤ gs.length + 1 + 2 * idxWs.length ∧
    r.2 < r.1.length ∧
    ∀ x vals, WiresAgree gs x idxWs vals →
      (evalGatesAux x [] r.1).getD r.2 false = decide (vals = target) := by
  have hAux : ∀ (cur : List (Gate inBits)) (acc : Nat) (ws : List Nat) (bs : List Bool),
      bs.length = ws.length → GatesWellFormed 0 cur → acc < cur.length → (∀ w ∈ ws, w < cur.length) →
      let r := emitEqBitsAux cur acc ws bs
      (∃ ext, r.1 = cur ++ ext) ∧ GatesWellFormed 0 r.1 ∧ r.1.length ≤ cur.length + 2 * ws.length ∧
      r.2 < r.1.length ∧
      ∀ x (vs : List Bool) (a0 : Bool),
        (evalGatesAux x [] cur).getD acc false = a0 → WiresAgree cur x ws vs →
        (evalGatesAux x [] r.1).getD r.2 false = (a0 && decide (vs = bs)) := by
    intro cur acc ws
    induction ws generalizing cur acc with
    | nil =>
      intro bs hbs hwfC hacc _
      cases bs with
      | nil =>
        refine ⟨⟨[], by simp [emitEqBitsAux]⟩, hwfC, by simp [emitEqBitsAux], hacc,
          fun x vs a0 ha0 hag => ?_⟩
        cases vs with
        | nil => simpa [emitEqBitsAux] using ha0
        | cons _ _ => exact absurd hag.1 (by simp)
      | cons _ _ => simp at hbs
    | cons w ws ih =>
      intro bs hbs hwfC hacc hbw
      cases bs with
      | nil => simp at hbs
      | cons b bs =>
        have hbsLen : bs.length = ws.length := by simpa using hbs
        have hw : w < cur.length := hbw w (by simp)
        let p1 := if b then (cur, w) else addGate cur (Gate.not w)
        have hp1 : (∃ e1, p1.1 = cur ++ e1) ∧ GatesWellFormed 0 p1.1 ∧
            p1.1.length ≤ cur.length + 1 ∧ p1.2 < p1.1.length ∧
            ∀ x, (evalGatesAux x [] p1.1).getD p1.2 false =
              (if b then (evalGatesAux x [] cur).getD w false else !((evalGatesAux x [] cur).getD w false)) := by
          cases b
          · refine ⟨⟨[Gate.not w], rfl⟩, gatesWellFormed_snoc hwfC hw, by simp [p1, addGate],
              by simp [p1, addGate], fun x => ?_⟩
            simp only [p1, addGate, Bool.false_eq_true, ↓reduceIte]
            rw [evalGatesAux_snoc_last]; rfl
          · exact ⟨⟨[], by simp [p1]⟩, hwfC, by simp [p1], hw, fun x => by simp [p1]⟩
        obtain ⟨⟨e1, he1⟩, hwf1, hlen1, hlt1, hval1⟩ := hp1
        have hacc1 : acc < p1.1.length := by rw [he1]; exact Nat.lt_of_lt_of_le hacc (by simp)
        have hwf2 : GatesWellFormed 0 (p1.1 ++ [Gate.and acc p1.2]) :=
          gatesWellFormed_snoc hwf1 ⟨hacc1, hlt1⟩
        obtain ⟨⟨e2, he2⟩, hwfF, hlenF, hltF, hvalF⟩ :=
          ih (p1.1 ++ [Gate.and acc p1.2]) p1.1.length bs hbsLen hwf2 (by simp)
            (fun u hu => by
              rw [List.length_append, he1]
              exact Nat.lt_of_lt_of_le (hbw u (by simp [hu])) (by simp; omega))
        refine ⟨⟨e1 ++ (Gate.and acc p1.2 :: e2), by
            simp only [emitEqBitsAux, addGate]
            change (emitEqBitsAux (p1.1 ++ [Gate.and acc p1.2]) p1.1.length ws bs).1 = _
            rw [he2, he1]; simp [List.append_assoc]⟩,
          hwfF, by
            simp only [emitEqBitsAux, addGate]
            change (emitEqBitsAux (p1.1 ++ [Gate.and acc p1.2]) p1.1.length ws bs).1.length ≤ _
            simp only [List.length_append, List.length_cons, List.length_nil] at hlenF ⊢; omega,
          hltF, fun x vs a0 ha0 hag => ?_⟩
        cases vs with
        | nil => exact absurd hag.1 (by simp)
        | cons v vs =>
          have hhead : (evalGatesAux x [] cur).getD w false = v := hag.2.2 0 (Nat.zero_lt_succ _)
          have ha1 : (evalGatesAux x [] (p1.1 ++ [Gate.and acc p1.2])).getD p1.1.length false =
              (a0 && decide (v = b)) := by
            rw [evalGatesAux_snoc_last]; simp only [Gate.eval]
            rw [he1, evalGatesAux_append_getD_lt x cur e1 hacc, ha0, ← he1, hval1 x, hhead]
            cases v <;> cases b <;> rfl
          have htail : WiresAgree (p1.1 ++ [Gate.and acc p1.2]) x ws vs := by
            rw [he1, List.append_assoc]
            exact wiresAgree_append ⟨by simpa using hag.1, fun u hu => hag.2.1 u (by simp [hu]),
              fun i hi => hag.2.2 (i + 1) (Nat.succ_lt_succ hi)⟩
          have hRes := hvalF x vs (a0 && decide (v = b)) ha1 htail
          have hEqDec : (a0 && decide (v = b) && decide (vs = bs)) = (a0 && decide (v :: vs = b :: bs)) := by
            cases a0 <;> by_cases hv : v = b <;> by_cases hvs : vs = bs <;> simp [hv, hvs]
          rw [← hEqDec]
          exact hRes
  have hwf0 : GatesWellFormed 0 (gs ++ [Gate.const true]) := gatesWellFormed_snoc hwf trivial
  obtain ⟨⟨ext, hext⟩, hwfF, hlenF, hltF, hvalF⟩ :=
    hAux (gs ++ [Gate.const true]) gs.length idxWs target htLen hwf0 (by simp)
      (fun w hw => Nat.lt_of_lt_of_le (hb w hw) (by simp))
  refine ⟨⟨Gate.const true :: ext, by simpa [emitEqBits, addGate, List.append_assoc] using hext⟩,
    hwfF, by simpa [emitEqBits, addGate] using hlenF, hltF, fun x vals hag => ?_⟩
  have ha0 : (evalGatesAux x [] (gs ++ [Gate.const true])).getD gs.length false = true := by
    rw [evalGatesAux_snoc_last]; rfl
  simpa [emitEqBits, addGate] using hvalF x vals true ha0 (wiresAgree_append hag)

/-- Auxiliary dynamic lookup over `arrWs` starting at index `i`. -/
def emitDynLookupAux {inBits : Nat} (idxWs : List Nat) :
    List (Gate inBits) → Nat → Nat → List Nat → List (Gate inBits) × Nat
  | cur, acc, _, [] => (cur, acc)
  | cur, acc, i, aw :: rest =>
    if i < 2 ^ idxWs.length then
      let (cur1, eqW) := emitEqBits cur idxWs (natToBits idxWs.length i)
      let (cur2, hitW) := addGate cur1 (.and eqW aw)
      let (cur3, acc') := addGate cur2 (.or acc hitW)
      emitDynLookupAux idxWs cur3 acc' (i + 1) rest
    else (cur, acc)

/-- Emits dynamic lookup `[arrWs[bitsToNat idxWs]]`. -/
def emitDynLookup {inBits : Nat} (gs : List (Gate inBits)) (arrWs idxWs : List Nat) :
    List (Gate inBits) × Nat :=
  let (gs0, fWire) := addGate gs (.const false)
  emitDynLookupAux idxWs gs0 fWire 0 arrWs

/-- Correctness and size of `emitDynLookup`. -/
theorem emitDynLookup_spec {inBits : Nat} (gs : List (Gate inBits)) (arrWs idxWs : List Nat)
    (hwf : GatesWellFormed 0 gs)
    (hba : ∀ w ∈ arrWs, w < gs.length) (hbi : ∀ w ∈ idxWs, w < gs.length) :
    let r := emitDynLookup gs arrWs idxWs
    (∃ ext, r.1 = gs ++ ext) ∧ GatesWellFormed 0 r.1 ∧
    r.1.length ≤ gs.length + 1 + arrWs.length * (3 + 2 * idxWs.length) ∧
    r.2 < r.1.length ∧
    ∀ x arrVals idxVals, WiresAgree gs x arrWs arrVals → WiresAgree gs x idxWs idxVals →
      (evalGatesAux x [] r.1).getD r.2 false = arrVals.getD (bitsToNat idxVals) false := by
  have hAux : ∀ (cur : List (Gate inBits)) (acc i : Nat) (aws : List Nat),
      GatesWellFormed 0 cur → acc < cur.length →
      (∀ w ∈ aws, w < cur.length) → (∀ w ∈ idxWs, w < cur.length) →
      let r := emitDynLookupAux idxWs cur acc i aws
      (∃ ext, r.1 = cur ++ ext) ∧ GatesWellFormed 0 r.1 ∧
      r.1.length ≤ cur.length + aws.length * (3 + 2 * idxWs.length) ∧
      r.2 < r.1.length ∧
      ∀ x (avs ivs : List Bool) (a0 : Bool),
        (evalGatesAux x [] cur).getD acc false = a0 →
        WiresAgree cur x aws avs → WiresAgree cur x idxWs ivs →
        (evalGatesAux x [] r.1).getD r.2 false =
          (a0 || (if i ≤ bitsToNat ivs then avs.getD (bitsToNat ivs - i) false else false)) := by
    intro cur acc i aws
    induction aws generalizing cur acc i with
    | nil =>
      intro hwfC hacc _ _
      refine ⟨⟨[], by simp [emitDynLookupAux]⟩, hwfC, by simp [emitDynLookupAux], hacc,
        fun x avs ivs a0 ha0 hagA _ => ?_⟩
      cases avs with
      | nil =>
        simp only [emitDynLookupAux]
        split_ifs
        · rw [kw98_getD_ge [] false (Nat.zero_le _), Bool.or_false]; exact ha0
        · rw [Bool.or_false]; exact ha0
      | cons _ _ => exact absurd hagA.1 (by simp)
    | cons aw rest ih =>
      intro hwfC hacc hbA hbI
      by_cases hiLt : i < 2 ^ idxWs.length
      · obtain ⟨⟨e1, he1⟩, hwf1, hlen1, hlt1, hval1⟩ :=
          emitEqBits_spec cur idxWs (natToBits idxWs.length i) (natToBits_length ..) hwfC hbI
        let c1 := (emitEqBits cur idxWs (natToBits idxWs.length i)).1
        let eqW := (emitEqBits cur idxWs (natToBits idxWs.length i)).2
        have haw1 : aw < c1.length := by
          change aw < (emitEqBits cur idxWs (natToBits idxWs.length i)).1.length
          rw [he1]; exact Nat.lt_of_lt_of_le (hbA aw (by simp)) (by simp)
        have hacc1 : acc < c1.length := by
          change acc < (emitEqBits cur idxWs (natToBits idxWs.length i)).1.length
          rw [he1]; exact Nat.lt_of_lt_of_le hacc (by simp)
        have hwf2 : GatesWellFormed 0 (c1 ++ [Gate.and eqW aw]) := gatesWellFormed_snoc hwf1 ⟨hlt1, haw1⟩
        have hwf3 : GatesWellFormed 0 (c1 ++ [Gate.and eqW aw] ++ [Gate.or acc c1.length]) :=
          gatesWellFormed_snoc hwf2 ⟨Nat.lt_of_lt_of_le hacc1 (by simp), by simp⟩
        let c3 : List (Gate inBits) := c1 ++ [Gate.and eqW aw] ++ [Gate.or acc c1.length]
        have hc3Ext : c3 = cur ++ (e1 ++ [Gate.and eqW aw, Gate.or acc c1.length]) := by
          simp [c3, c1, he1, List.append_assoc]
        obtain ⟨⟨e2, he2⟩, hwfF, hlenF, hltF, hvalF⟩ :=
          ih c3 (c1.length + 1) (i + 1) hwf3 (by simp [c3])
            (fun w hw => by rw [hc3Ext]; exact Nat.lt_of_lt_of_le (hbA w (by simp [hw])) (by simp))
            (fun w hw => by rw [hc3Ext]; exact Nat.lt_of_lt_of_le (hbI w hw) (by simp))
        have hStepEq : emitDynLookupAux idxWs cur acc i (aw :: rest) =
            emitDynLookupAux idxWs c3 (c1.length + 1) (i + 1) rest := by
          simp only [emitDynLookupAux, hiLt, ↓reduceIte, addGate, c3, c1, eqW,
            List.length_append, List.length_cons, List.length_nil]
        refine ⟨⟨e1 ++ [Gate.and eqW aw, Gate.or acc c1.length] ++ e2, by
            rw [hStepEq, he2, hc3Ext, List.append_assoc]⟩,
          by rw [hStepEq]; exact hwfF,
          by rw [hStepEq]
             have h3 : c3.length ≤ cur.length + (3 + 2 * idxWs.length) := by
               have hl1 : c1.length ≤ cur.length + 1 + 2 * idxWs.length := hlen1
               simp only [c3, List.length_append, List.length_cons, List.length_nil]; omega
             have hmul : (rest.length + 1) * (3 + 2 * idxWs.length) =
                 (3 + 2 * idxWs.length) + rest.length * (3 + 2 * idxWs.length) := by ring
             simp only [List.length_cons]; omega,
          by rw [hStepEq]; exact hltF,
          fun x avs ivs a0 ha0 hagA hagI => ?_⟩
        cases avs with
        | nil => exact absurd hagA.1 (by simp)
        | cons v vs =>
          have hhead : (evalGatesAux x [] cur).getD aw false = v := hagA.2.2 0 (Nat.zero_lt_succ _)
          have hEqIff : (ivs = natToBits idxWs.length i) ↔ (bitsToNat ivs = i) := by
            constructor
            · intro h; rw [h, bitsToNat_natToBits hiLt]
            · intro h; rw [← h, hagI.1]; exact (natToBits_bitsToNat ivs).symm
          have hEqVal : (evalGatesAux x [] c1).getD eqW false = decide (bitsToNat ivs = i) := by
            rw [hval1 x ivs hagI]; exact decide_eq_decide.mpr hEqIff
          have haNext : (evalGatesAux x [] c3).getD (c1.length + 1) false =
              (a0 || (decide (bitsToNat ivs = i) && v)) := by
            have hl : (c1 ++ [Gate.and eqW aw]).length = c1.length + 1 := by simp
            rw [show c3 = (c1 ++ [Gate.and eqW aw]) ++ [Gate.or acc c1.length] from rfl, ← hl,
              evalGatesAux_snoc_last]; simp only [Gate.eval]
            rw [evalGatesAux_append_getD_lt x c1 [Gate.and eqW aw] hacc1,
              show c1 = cur ++ e1 from he1, evalGatesAux_append_getD_lt x cur e1 hacc, ha0,
              ← show c1 = cur ++ e1 from he1, evalGatesAux_snoc_last]; simp only [Gate.eval]
            rw [hEqVal, show c1 = cur ++ e1 from he1,
              evalGatesAux_append_getD_lt x cur e1 (hbA aw (by simp)), hhead]
          have hagRest : WiresAgree c3 x rest vs := by
            rw [hc3Ext]
            exact wiresAgree_append ⟨by simpa using hagA.1, fun w hw => hagA.2.1 w (by simp [hw]),
              fun j hj => hagA.2.2 (j + 1) (Nat.succ_lt_succ hj)⟩
          have hagI3 : WiresAgree c3 x idxWs ivs := by rw [hc3Ext]; exact wiresAgree_append hagI
          have hRes := hvalF x vs ivs _ haNext hagRest hagI3
          rw [hStepEq, hRes]
          by_cases hlt : bitsToNat ivs < i
          · have h1 : ¬ i ≤ bitsToNat ivs := by omega
            have h2 : ¬ i + 1 ≤ bitsToNat ivs := by omega
            have hne : bitsToNat ivs ≠ i := by omega
            simp [h1, h2, hne]
          · by_cases heq : bitsToNat ivs = i
            · simp [heq]
            · have h1 : i ≤ bitsToNat ivs := by omega
              have h2 : i + 1 ≤ bitsToNat ivs := by omega
              have hne : bitsToNat ivs ≠ i := by omega
              have hsub : bitsToNat ivs - i = (bitsToNat ivs - (i + 1)) + 1 := by omega
              simp only [h1, h2, hne, decide_false, Bool.false_and, Bool.or_false, ↓reduceIte, hsub]
              rfl
      · refine ⟨⟨[], by simp [emitDynLookupAux, hiLt]⟩, by simpa [emitDynLookupAux, hiLt] using hwfC,
          by simp [emitDynLookupAux, hiLt], by simpa [emitDynLookupAux, hiLt] using hacc,
          fun x avs ivs a0 ha0 _ hagI => ?_⟩
        have hlt : bitsToNat ivs < i := by
          have h := bitsToNat_lt_two_pow ivs
          rw [← hagI.1] at h; omega
        have hnot : ¬ i ≤ bitsToNat ivs := by omega
        simp only [emitDynLookupAux, hiLt, ↓reduceIte, hnot, Bool.or_false]
        exact ha0
  have hwf0 : GatesWellFormed 0 (gs ++ [Gate.const false]) := gatesWellFormed_snoc hwf trivial
  obtain ⟨⟨ext, hext⟩, hwfF, hlenF, hltF, hvalF⟩ :=
    hAux (gs ++ [Gate.const false]) gs.length 0 arrWs hwf0 (by simp)
      (fun w hw => Nat.lt_of_lt_of_le (hba w hw) (by simp))
      (fun w hw => Nat.lt_of_lt_of_le (hbi w hw) (by simp))
  refine ⟨⟨Gate.const false :: ext, by simpa [emitDynLookup, addGate, List.append_assoc] using hext⟩,
    hwfF, by simpa [emitDynLookup, addGate] using hlenF, hltF, fun x arrVals idxVals hagA hagI => ?_⟩
  have ha0 : (evalGatesAux x [] (gs ++ [Gate.const false])).getD gs.length false = false := by
    rw [evalGatesAux_snoc_last]; rfl
  simpa [emitDynLookup, addGate] using hvalF x arrVals idxVals false ha0
    (wiresAgree_append hagA) (wiresAgree_append hagI)

/-- Unpacks split blocks of wire indices matching `unpackSplitBlocks m N ws off xs`. -/
def emitUnpackSplitBlocks {inBits : Nat} (gs : List (Gate inBits)) (m N : Nat) :
    List PolyBound → Nat → List Nat → List (Gate inBits) × List Nat
  | [], _, _ => (gs, [])
  | b :: bs, off, ws =>
    let (gs1, blk) := emitSlicePad gs ws off (b.eval m)
    let (gs2, rest) := emitUnpackSplitBlocks gs1 m N bs (off + b.eval N) ws
    (gs2, blk ++ rest)

/-- Correctness and size of `emitUnpackSplitBlocks`. -/
theorem emitUnpackSplitBlocks_spec {inBits : Nat} (gs : List (Gate inBits)) (m N : Nat)
    (bs : List PolyBound) (off : Nat) (ws : List Nat)
    (hwf : GatesWellFormed 0 gs) (hb : ∀ w ∈ ws, w < gs.length) :
    let r := emitUnpackSplitBlocks gs m N bs off ws
    (∃ ext, r.1 = gs ++ ext) ∧ GatesWellFormed 0 r.1 ∧ r.1.length = gs.length + bs.length ∧
    ∀ x vals, WiresAgree gs x ws vals → WiresAgree r.1 x r.2 (unpackSplitBlocks m N bs off vals) := by
  induction bs generalizing gs off with
  | nil =>
    exact ⟨⟨[], by simp [emitUnpackSplitBlocks]⟩, hwf, by simp [emitUnpackSplitBlocks],
      fun _ _ _ => ⟨rfl, (fun _ h => by cases h), (fun _ hi => absurd hi (Nat.not_lt_zero _))⟩⟩
  | cons b bs ih =>
    obtain ⟨⟨e1, he1⟩, hwf1, hlen1, hval1⟩ := emitSlicePad_spec gs ws off (b.eval m) hwf hb
    have hb1 : ∀ w ∈ ws, w < (emitSlicePad gs ws off (b.eval m)).1.length := fun w hw => by
      rw [he1]; exact Nat.lt_of_lt_of_le (hb w hw) (by simp)
    obtain ⟨⟨e2, he2⟩, hwf2, hlen2, hval2⟩ := ih _ (off + b.eval N) hwf1 hb1
    refine ⟨⟨e1 ++ e2, by simp only [emitUnpackSplitBlocks]; rw [he2, he1, List.append_assoc]⟩,
      hwf2, by simp only [emitUnpackSplitBlocks, hlen2, hlen1, List.length_cons]; omega,
      fun x vals hag => ?_⟩
    have hag1 := hval1 x vals hag
    have hag2 := hval2 x vals (by rw [he1]; exact wiresAgree_append hag)
    have hag1' : WiresAgree (emitUnpackSplitBlocks (emitSlicePad gs ws off (b.eval m)).1 m N bs
        (off + b.eval N) ws).1 x (emitSlicePad gs ws off (b.eval m)).2 (slicePad vals off (b.eval m)) := by
      rw [he2]; exact wiresAgree_append hag1
    obtain ⟨hbA, hmapA⟩ := wiresAgree_iff_map.mp hag1'
    obtain ⟨hbB, hmapB⟩ := wiresAgree_iff_map.mp hag2
    apply wiresAgree_iff_map.mpr
    refine ⟨fun w hw => ?_, ?_⟩
    · simp only [emitUnpackSplitBlocks, List.mem_append] at hw
      rcases hw with h | h
      · exact hbA w h
      · exact hbB w h
    · simp only [emitUnpackSplitBlocks, unpackSplitBlocks, List.map_append, hmapA, hmapB]

/-- Explicit polynomial upper bound on the number of gates emitted by `compilePolyProg`. -/
def PolyProg.circSizeExpr : PolyProg → PolyExpr → PolyExpr → PolyExpr
  | .constBits bs, _, _ => .const bs.length
  | .id, _, _ => .const 0
  | .slice _ _, _, _ => .const 1
  | .concat p q, s, il => .add (p.circSizeExpr s il) (q.circSizeExpr s il)
  | .bitNot p, s, il => .add (p.circSizeExpr s il) (p.outLenExpr s il)
  | .bitAnd p q, s, il =>
    .add (p.circSizeExpr s il) (.add (q.circSizeExpr s il) (.add (.const 1) (p.outLenExpr s il)))
  | .reduceAnd p, s, il => .add (p.circSizeExpr s il) (.add (.const 1) (p.outLenExpr s il))
  | .reduceXor p, s, il =>
    .add (p.circSizeExpr s il) (.add (.const 1) (.mul (.const 4) (p.outLenExpr s il)))
  | .mux c t e, s, il =>
    .add (c.circSizeExpr s il)
      (.add (t.circSizeExpr s il)
        (.add (e.circSizeExpr s il) (.add (.const 2) (.mul (.const 4) (t.outLenExpr s il)))))
  | .comp p q, s, il => .add (p.circSizeExpr s il) (q.circSizeExpr s (p.outLenExpr s il))
  | .rescale r p, s, il => p.circSizeExpr (r.subst s) il
  | .onSplit _ ws p, s, _ =>
    let splitLen := ws.foldl (fun acc b => PolyExpr.add acc (b.toPolyExpr.subst s)) s
    .add (.const (ws.length + 2)) (p.circSizeExpr s splitLen)
  | .dynLookup arr idx, s, il =>
    .add (arr.circSizeExpr s il)
      (.add (idx.circSizeExpr s il)
        (.add (.const 1)
          (.mul (arr.outLenExpr s il) (.add (.const 3) (.mul (.const 2) (idx.outLenExpr s il))))))
  | .forRange count idxW init step, s, il =>
    let stW := init.outLenExpr s il
    let stepIn := PolyExpr.add (.add il stW) (idxW.subst s)
    .add (init.circSizeExpr s il)
      (.mul (count.subst s)
        (.add (idxW.subst s) (.add (step.circSizeExpr s stepIn) (.const 1))))

/-- Bounded loop helper for `compilePolyProg (.forRange ...)`. -/
def compileForRangeLoop {inBits : Nat}
    (stepCompile : List Nat → List (Gate inBits) → List (Gate inBits) × List Nat)
    (inWs : List Nat) (idxW stLen : Nat) :
    List (Gate inBits) → List Nat → Nat → Nat → List (Gate inBits) × List Nat
  | cur, st, _, 0 => (cur, st)
  | cur, st, i, k + 1 =>
    let (cur1, idxWs) := emitConstBits cur (natToBits idxW i)
    let (cur2, stNext) := stepCompile (inWs ++ st ++ idxWs) cur1
    let (cur3, stPad) := emitSlicePad cur2 stNext 0 stLen
    compileForRangeLoop stepCompile inWs idxW stLen cur3 stPad (i + 1) k

/-- Compiles any `PolyProg` at fixed scale `n` and input wires `inWs` into fan-in-2 gates. -/
def compilePolyProg {inBits : Nat} :
    PolyProg → Nat → List Nat → List (Gate inBits) → List (Gate inBits) × List Nat
  | .constBits bs, _, _, gs => emitConstBits gs bs
  | .id, _, inWs, gs => (gs, inWs)
  | .slice start len, n, inWs, gs => emitSlicePad gs inWs (start.eval n) (len.eval n)
  | .concat p q, n, inWs, gs =>
    let (gs1, wp) := compilePolyProg p n inWs gs
    let (gs2, wq) := compilePolyProg q n inWs gs1
    (gs2, wp ++ wq)
  | .bitNot p, n, inWs, gs =>
    let (gs1, wp) := compilePolyProg p n inWs gs
    emitNotVec gs1 wp
  | .bitAnd p q, n, inWs, gs =>
    let (gs1, wp) := compilePolyProg p n inWs gs
    let (gs2, wq) := compilePolyProg q n inWs gs1
    emitBitAndVec gs2 wp wq
  | .reduceAnd p, n, inWs, gs =>
    let (gs1, wp) := compilePolyProg p n inWs gs
    let (gs2, w) := emitReduceAnd gs1 wp
    (gs2, [w])
  | .reduceXor p, n, inWs, gs =>
    let (gs1, wp) := compilePolyProg p n inWs gs
    let (gs2, w) := emitReduceXor gs1 wp
    (gs2, [w])
  | .mux c t e, n, inWs, gs =>
    let (gs1, wc) := compilePolyProg c n inWs gs
    let (gs2, wt) := compilePolyProg t n inWs gs1
    let (gs3, we) := compilePolyProg e n inWs gs2
    let (gs4, fWire) := addGate gs3 (.const false)
    emitMuxVec gs4 (wc.headD fWire) wt we
  | .comp p q, n, inWs, gs =>
    let (gs1, wp) := compilePolyProg p n inWs gs
    compilePolyProg q n wp gs1
  | .rescale s p, n, inWs, gs => compilePolyProg p (s.eval n) inWs gs
  | .onSplit w ws p, n, inWs, gs =>
    match findSplit w n with
    | some m =>
      let (gs1, wHead) := emitSlicePad gs inWs 0 n
      let (gs2, wTail) := emitUnpackSplitBlocks gs1 m n ws n inWs
      let (gs3, wp) := compilePolyProg p m (wHead ++ wTail) gs2
      let (gs4, fWire) := addGate gs3 (.const false)
      (gs4, [wp.headD fWire])
    | none => emitConstBits gs [false]
  | .dynLookup arr idx, n, inWs, gs =>
    let (gs1, wArr) := compilePolyProg arr n inWs gs
    let (gs2, wIdx) := compilePolyProg idx n inWs gs1
    let (gs3, w) := emitDynLookup gs2 wArr wIdx
    (gs3, [w])
  | .forRange count idxW init step, n, inWs, gs =>
    let (gs1, st0) := compilePolyProg init n inWs gs
    compileForRangeLoop (compilePolyProg step n) inWs (idxW.eval n) st0.length gs1 st0 0 (count.eval n)

/-- `PolyProg.outLenExpr` is monotone in its scale and input-length arguments. -/
theorem PolyProg.outLenExpr_mono (p : PolyProg) {s₁ s₂ il₁ il₂ : PolyExpr} {n : Nat}
    (hs : s₁.eval n ≤ s₂.eval n) (hil : il₁.eval n ≤ il₂.eval n) :
    (p.outLenExpr s₁ il₁).eval n ≤ (p.outLenExpr s₂ il₂).eval n := by
  induction p generalizing s₁ s₂ il₁ il₂ with
  | constBits _ => exact le_refl _
  | id => exact hil
  | slice _ len =>
    simp only [outLenExpr, PolyExpr.eval_subst]; exact len.eval_mono hs
  | concat _ _ ihp ihq => exact Nat.add_le_add (ihp hs hil) (ihq hs hil)
  | bitNot _ ih => exact ih hs hil
  | bitAnd _ _ ih _ => exact ih hs hil
  | reduceAnd _ _ | reduceXor _ _ | onSplit _ _ _ | dynLookup _ _ _ _ => exact le_refl 1
  | mux _ _ _ _ iht _ => exact iht hs hil
  | comp p q ihp ihq => exact ihq hs (ihp hs hil)
  | rescale r _ ih =>
    simp only [outLenExpr]
    exact ih (by simpa [PolyExpr.eval_subst] using r.eval_mono hs) hil
  | forRange _ _ _ _ ihi _ => exact ihi hs hil

/-- `PolyProg.circSizeExpr` is monotone in its scale and input-length arguments. -/
theorem PolyProg.circSizeExpr_mono (p : PolyProg) {s₁ s₂ il₁ il₂ : PolyExpr} {n : Nat}
    (hs : s₁.eval n ≤ s₂.eval n) (hil : il₁.eval n ≤ il₂.eval n) :
    (p.circSizeExpr s₁ il₁).eval n ≤ (p.circSizeExpr s₂ il₂).eval n := by
  induction p generalizing s₁ s₂ il₁ il₂ with
  | constBits _ | id | slice _ _ => exact le_refl _
  | concat _ _ ihp ihq => exact Nat.add_le_add (ihp hs hil) (ihq hs hil)
  | bitNot p ih => exact Nat.add_le_add (ih hs hil) (p.outLenExpr_mono hs hil)
  | bitAnd p _ ihp ihq =>
    exact Nat.add_le_add (ihp hs hil) (Nat.add_le_add (ihq hs hil)
      (Nat.add_le_add_left (p.outLenExpr_mono hs hil) 1))
  | reduceAnd p ih =>
    exact Nat.add_le_add (ih hs hil) (Nat.add_le_add_left (p.outLenExpr_mono hs hil) 1)
  | reduceXor p ih =>
    exact Nat.add_le_add (ih hs hil) (Nat.add_le_add_left
      (Nat.mul_le_mul_left 4 (p.outLenExpr_mono hs hil)) 1)
  | mux _ t _ ihc iht ihe =>
    exact Nat.add_le_add (ihc hs hil) (Nat.add_le_add (iht hs hil)
      (Nat.add_le_add (ihe hs hil) (Nat.add_le_add_left
        (Nat.mul_le_mul_left 4 (t.outLenExpr_mono hs hil)) 2)))
  | comp p _ ihp ihq => exact Nat.add_le_add (ihp hs hil) (ihq hs (p.outLenExpr_mono hs hil))
  | rescale r _ ih =>
    exact ih (by simpa [PolyExpr.eval_subst] using r.eval_mono hs) hil
  | onSplit _ ws _ ih =>
    have hfold : ∀ (bs : List PolyBound) (a₁ a₂ : PolyExpr), a₁.eval n ≤ a₂.eval n →
        (bs.foldl (fun acc b => PolyExpr.add acc (b.toPolyExpr.subst s₁)) a₁).eval n ≤
        (bs.foldl (fun acc b => PolyExpr.add acc (b.toPolyExpr.subst s₂)) a₂).eval n := by
      intro bs; induction bs with
      | nil => intro _ _ h; exact h
      | cons b bs ihb =>
        intro _ _ h
        apply ihb
        simp only [PolyExpr.eval, PolyExpr.eval_subst, PolyBound.eval_toPolyExpr]
        exact Nat.add_le_add h (b.eval_mono hs)
    exact Nat.add_le_add_left (ih hs (hfold ws s₁ s₂ hs)) _
  | dynLookup arr idx iha ihi =>
    exact Nat.add_le_add (iha hs hil) (Nat.add_le_add (ihi hs hil) (Nat.add_le_add_left
      (Nat.mul_le_mul (arr.outLenExpr_mono hs hil)
        (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (idx.outLenExpr_mono hs hil)) 3)) 1))
  | forRange count idxW init _ ihi ihs =>
    have hst := init.outLenExpr_mono hs hil
    have hidx : (idxW.subst s₁).eval n ≤ (idxW.subst s₂).eval n := by
      simpa [PolyExpr.eval_subst] using idxW.eval_mono hs
    have hcnt : (count.subst s₁).eval n ≤ (count.subst s₂).eval n := by
      simpa [PolyExpr.eval_subst] using count.eval_mono hs
    have hstepIn : (PolyExpr.add (.add il₁ (init.outLenExpr s₁ il₁)) (idxW.subst s₁)).eval n ≤
        (PolyExpr.add (.add il₂ (init.outLenExpr s₂ il₂)) (idxW.subst s₂)).eval n :=
      Nat.add_le_add (Nat.add_le_add hil hst) hidx
    exact Nat.add_le_add (ihi hs hil) (Nat.mul_le_mul hcnt
      (Nat.add_le_add hidx (Nat.add_le_add_right (ihs hs hstepIn) 1)))

/-- Every wire list bounded by `gs.length` satisfies `WiresAgree` with its own evaluated bits. -/
theorem wiresAgree_self {inBits : Nat} (gs : List (Gate inBits)) (x : BinVec inBits)
    (ws : List Nat) (hb : ∀ w ∈ ws, w < gs.length) :
    WiresAgree gs x ws (ws.map fun w => (evalGatesAux x [] gs).getD w false) :=
  wiresAgree_iff_map.mpr ⟨hb, rfl⟩

/-- Output-length bound of `PolyProg.eval` in terms of `outLenExpr` at `(s, il)`. -/
theorem PolyProg.eval_length_le (p : PolyProg) (s il : PolyExpr) (n : Nat) (xs : List Bool)
    (hxs : xs.length ≤ il.eval n) :
    (p.eval (s.eval n) xs).length ≤ (p.outLenExpr s il).eval n := by
  have heq : (p.eval (s.eval n) xs).length =
      (p.outLenExpr (.const (s.eval n)) (.const xs.length)).eval 0 := by
    simpa [PolyExpr.eval] using p.eval_length (.const (s.eval n)) (.const xs.length) 0 xs rfl
  rw [heq]
  have hgen : ∀ (q : PolyProg) (se ie : PolyExpr),
      se.eval 0 = se.eval n → ie.eval 0 = ie.eval n →
      (q.outLenExpr se ie).eval 0 = (q.outLenExpr se ie).eval n := by
    intro q
    induction q with
    | constBits _ | reduceAnd _ | reduceXor _ | onSplit _ _ _ | dynLookup _ _ =>
      intro _ _ _ _; rfl
    | id => intro _ _ _ hi; exact hi
    | slice _ len =>
      intro se _ hs _
      simp only [PolyProg.outLenExpr, PolyExpr.eval_subst, hs]
    | concat _ _ i1 i2 =>
      intro se ie hs hi
      simp [PolyProg.outLenExpr, PolyExpr.eval, i1 se ie hs hi, i2 se ie hs hi]
    | bitNot _ i1 => intro se ie hs hi; exact i1 se ie hs hi
    | bitAnd _ _ i1 _ => intro se ie hs hi; exact i1 se ie hs hi
    | mux _ _ _ _ i1 _ => intro se ie hs hi; exact i1 se ie hs hi
    | comp _ _ i1 i2 => intro se ie hs hi; exact i2 se _ hs (i1 se ie hs hi)
    | rescale r' _ i1 =>
      intro se ie hs hi
      exact i1 _ ie (by simp [PolyExpr.eval_subst, hs]) hi
    | forRange _ _ _ _ i1 _ => intro se ie hs hi; exact i1 se ie hs hi
  rw [hgen p (.const (s.eval n)) (.const xs.length) rfl rfl]
  exact p.outLenExpr_mono (le_refl _) hxs

/-- **Main Uniform Compilation Theorem (`compilePolyProg_spec`):**
Every `PolyProg` compiles to a well-formed polynomial-size fan-in-2 gate sequence preserving
its exact bit-vector semantics on every input `x : BinVec inBits`. -/
theorem compilePolyProg_spec {inBits : Nat} (p : PolyProg) :
    ∀ (s il : PolyExpr) (n : Nat) (inWs : List Nat) (gs : List (Gate inBits)),
      GatesWellFormed 0 gs →
      (∀ w ∈ inWs, w < gs.length) →
      inWs.length ≤ il.eval n →
      let r := compilePolyProg p (s.eval n) inWs gs
      (∃ ext, r.1 = gs ++ ext) ∧
      GatesWellFormed 0 r.1 ∧
      r.1.length ≤ gs.length + (p.circSizeExpr s il).eval n ∧
      ∀ x vals, WiresAgree gs x inWs vals → WiresAgree r.1 x r.2 (p.eval (s.eval n) vals) := by
  induction p with
  | constBits bs =>
    intro s il n inWs gs hwf _ _
    obtain ⟨hext, hwf', hlen', hag'⟩ := emitConstBits_spec gs bs hwf
    exact ⟨hext, hwf', by simpa [compilePolyProg, PolyProg.circSizeExpr, PolyExpr.eval] using le_of_eq hlen',
      fun x _ _ => hag' x⟩
  | id =>
    intro s il n inWs gs hwf _ _
    exact ⟨⟨[], by simp [compilePolyProg]⟩, hwf, by simp [compilePolyProg, PolyProg.circSizeExpr],
      fun _ _ hag => hag⟩
  | slice start len =>
    intro s il n inWs gs hwf hb _
    obtain ⟨hext, hwf', hlen', hag'⟩ :=
      emitSlicePad_spec gs inWs (start.eval (s.eval n)) (len.eval (s.eval n)) hwf hb
    exact ⟨hext, hwf', by simpa [compilePolyProg, PolyProg.circSizeExpr, PolyExpr.eval] using le_of_eq hlen',
      hag'⟩
  | concat p q ihp ihq =>
    intro s il n inWs gs hwf hb hil
    obtain ⟨⟨e1, he1⟩, hwf1, hlen1, hag1⟩ := ihp s il n inWs gs hwf hb hil
    let r1 := compilePolyProg p (s.eval n) inWs gs
    have hb1 : ∀ w ∈ inWs, w < r1.1.length := fun w hw => by
      change w < (compilePolyProg p (s.eval n) inWs gs).1.length
      rw [he1]; exact Nat.lt_of_lt_of_le (hb w hw) (by simp)
    obtain ⟨⟨e2, he2⟩, hwf2, hlen2, hag2⟩ := ihq s il n inWs r1.1 hwf1 hb1 hil
    refine ⟨⟨e1 ++ e2, by simp only [compilePolyProg]; rw [he2, he1, List.append_assoc]⟩,
      hwf2, by simp only [compilePolyProg, PolyProg.circSizeExpr, PolyExpr.eval]
               dsimp only [r1] at hlen2; omega,
      fun x vals hag => ?_⟩
    have hp := hag1 x vals hag
    have hq := hag2 x vals (by rw [show r1.1 = gs ++ e1 from he1]; exact wiresAgree_append hag)
    have hp' : WiresAgree (compilePolyProg q (s.eval n) inWs r1.1).1 x r1.2 (p.eval (s.eval n) vals) := by
      rw [he2]; exact wiresAgree_append hp
    obtain ⟨hbp, hmp⟩ := wiresAgree_iff_map.mp hp'
    obtain ⟨hbq, hmq⟩ := wiresAgree_iff_map.mp hq
    apply wiresAgree_iff_map.mpr
    refine ⟨fun w hw => ?_, ?_⟩
    · simp only [compilePolyProg, List.mem_append] at hw
      rcases hw with h | h
      · exact hbp w h
      · exact hbq w h
    · simp only [compilePolyProg, PolyProg.eval, List.map_append]
      rw [hmp, hmq]
  | bitNot p ih =>
    intro s il n inWs gs hwf hb hil
    obtain ⟨⟨e1, he1⟩, hwf1, hlen1, hag1⟩ := ih s il n inWs gs hwf hb hil
    let r1 := compilePolyProg p (s.eval n) inWs gs
    have hSelf := hag1 (fun _ => false) _ (wiresAgree_self gs (fun _ => false) inWs hb)
    have hr1Len : r1.2.length ≤ (p.outLenExpr s il).eval n := by
      rw [hSelf.1]; exact p.eval_length_le s il n _ (by simpa using hil)
    obtain ⟨⟨e2, he2⟩, hwf2, hlen2, hag2⟩ := emitNotVec_spec r1.1 r1.2 hwf1 hSelf.2.1
    refine ⟨⟨e1 ++ e2, by simp only [compilePolyProg]; rw [he2, he1, List.append_assoc]⟩,
      hwf2, by simp only [compilePolyProg, PolyProg.circSizeExpr, PolyExpr.eval]
               dsimp only [r1] at hlen2 hr1Len; omega,
      fun x vals hag => hag2 x _ (hag1 x vals hag)⟩
  | bitAnd p q ihp ihq =>
    intro s il n inWs gs hwf hb hil
    obtain ⟨⟨e1, he1⟩, hwf1, hlen1, hag1⟩ := ihp s il n inWs gs hwf hb hil
    let r1 := compilePolyProg p (s.eval n) inWs gs
    have hSelf1 := hag1 (fun _ => false) _ (wiresAgree_self gs (fun _ => false) inWs hb)
    have hr1Len : r1.2.length ≤ (p.outLenExpr s il).eval n := by
      rw [hSelf1.1]; exact p.eval_length_le s il n _ (by simpa using hil)
    have hb1 : ∀ w ∈ inWs, w < r1.1.length := fun w hw => by
      change w < (compilePolyProg p (s.eval n) inWs gs).1.length
      rw [he1]; exact Nat.lt_of_lt_of_le (hb w hw) (by simp)
    obtain ⟨⟨e2, he2⟩, hwf2, hlen2, hag2⟩ := ihq s il n inWs r1.1 hwf1 hb1 hil
    let r2 := compilePolyProg q (s.eval n) inWs r1.1
    have hSelf2 := hag2 (fun _ => false) _ (wiresAgree_self r1.1 (fun _ => false) inWs hb1)
    have hbr1 : ∀ w ∈ r1.2, w < r2.1.length := fun w hw => by
      change w < (compilePolyProg q (s.eval n) inWs r1.1).1.length
      rw [he2]; exact Nat.lt_of_lt_of_le (hSelf1.2.1 w hw) (by dsimp only [r1]; simp)
    obtain ⟨⟨e3, he3⟩, hwf3, hlen3, hag3⟩ := emitBitAndVec_spec r2.1 r1.2 r2.2 hwf2 hbr1 hSelf2.2.1
    refine ⟨⟨e1 ++ e2 ++ e3, by simp only [compilePolyProg]; rw [he3, he2, he1]; simp [List.append_assoc]⟩,
      hwf3, by simp only [compilePolyProg, PolyProg.circSizeExpr, PolyExpr.eval]
               dsimp only [r2, r1] at hlen3 hlen2 hr1Len; omega,
      fun x vals hag => ?_⟩
    have hp := hag1 x vals hag
    have hq := hag2 x vals (by rw [show r1.1 = gs ++ e1 from he1]; exact wiresAgree_append hag)
    exact hag3 x _ _ (by rw [show r2.1 = r1.1 ++ e2 from he2]; exact wiresAgree_append hp) hq
  | reduceAnd p ih =>
    intro s il n inWs gs hwf hb hil
    obtain ⟨⟨e1, he1⟩, hwf1, hlen1, hag1⟩ := ih s il n inWs gs hwf hb hil
    let r1 := compilePolyProg p (s.eval n) inWs gs
    have hSelf := hag1 (fun _ => false) _ (wiresAgree_self gs (fun _ => false) inWs hb)
    have hr1Len : r1.2.length ≤ (p.outLenExpr s il).eval n := by
      rw [hSelf.1]; exact p.eval_length_le s il n _ (by simpa using hil)
    obtain ⟨⟨e2, he2⟩, hwf2, hlen2, hlt2, hval2⟩ := emitReduceAnd_spec r1.1 r1.2 hwf1 hSelf.2.1
    refine ⟨⟨e1 ++ e2, by simp only [compilePolyProg]; rw [he2, he1, List.append_assoc]⟩,
      hwf2, by simp only [compilePolyProg, PolyProg.circSizeExpr, PolyExpr.eval]
               dsimp only [r1] at hlen2 hr1Len; omega,
      fun x vals hag => ?_⟩
    apply wiresAgree_iff_map.mpr
    refine ⟨fun w hw => ?_, ?_⟩
    · simp only [compilePolyProg, List.mem_singleton] at hw
      subst hw; exact hlt2
    · simp only [compilePolyProg, PolyProg.eval, List.map_cons, List.map_nil, List.cons.injEq, and_true]
      exact hval2 x _ (hag1 x vals hag)
  | reduceXor p ih =>
    intro s il n inWs gs hwf hb hil
    obtain ⟨⟨e1, he1⟩, hwf1, hlen1, hag1⟩ := ih s il n inWs gs hwf hb hil
    let r1 := compilePolyProg p (s.eval n) inWs gs
    have hSelf := hag1 (fun _ => false) _ (wiresAgree_self gs (fun _ => false) inWs hb)
    have hr1Len : r1.2.length ≤ (p.outLenExpr s il).eval n := by
      rw [hSelf.1]; exact p.eval_length_le s il n _ (by simpa using hil)
    obtain ⟨⟨e2, he2⟩, hwf2, hlen2, hlt2, hval2⟩ := emitReduceXor_spec r1.1 r1.2 hwf1 hSelf.2.1
    refine ⟨⟨e1 ++ e2, by simp only [compilePolyProg]; rw [he2, he1, List.append_assoc]⟩,
      hwf2, by simp only [compilePolyProg, PolyProg.circSizeExpr, PolyExpr.eval]
               dsimp only [r1] at hlen2 hr1Len; omega,
      fun x vals hag => ?_⟩
    apply wiresAgree_iff_map.mpr
    refine ⟨fun w hw => ?_, ?_⟩
    · simp only [compilePolyProg, List.mem_singleton] at hw
      subst hw; exact hlt2
    · simp only [compilePolyProg, PolyProg.eval, List.map_cons, List.map_nil, List.cons.injEq, and_true]
      exact hval2 x _ (hag1 x vals hag)
  | mux c t e ihc iht ihe =>
    intro s il n inWs gs hwf hb hil
    obtain ⟨⟨e1, he1⟩, hwf1, hlen1, hag1⟩ := ihc s il n inWs gs hwf hb hil
    set r1 := compilePolyProg c (s.eval n) inWs gs
    have hSelf1 := hag1 (fun _ => false) _ (wiresAgree_self gs (fun _ => false) inWs hb)
    have hb1 : ∀ w ∈ inWs, w < r1.1.length := fun w hw => by
      rw [he1]; exact Nat.lt_of_lt_of_le (hb w hw) (by simp)
    obtain ⟨⟨e2, he2⟩, hwf2, hlen2, hag2⟩ := iht s il n inWs r1.1 hwf1 hb1 hil
    set r2 := compilePolyProg t (s.eval n) inWs r1.1
    have hSelf2 := hag2 (fun _ => false) _ (wiresAgree_self r1.1 (fun _ => false) inWs hb1)
    have hr2Len : r2.2.length ≤ (t.outLenExpr s il).eval n := by
      rw [hSelf2.1]; exact t.eval_length_le s il n _ (by simpa using hil)
    have hb2 : ∀ w ∈ inWs, w < r2.1.length := fun w hw => by
      rw [he2]; exact Nat.lt_of_lt_of_le (hb1 w hw) (by simp)
    obtain ⟨⟨e3, he3⟩, hwf3, hlen3, hag3⟩ := ihe s il n inWs r2.1 hwf2 hb2 hil
    set r3 := compilePolyProg e (s.eval n) inWs r2.1
    have hSelf3 := hag3 (fun _ => false) _ (wiresAgree_self r2.1 (fun _ => false) inWs hb2)
    let gs4 : List (Gate inBits) := r3.1 ++ [Gate.const false]
    let fWire := r3.1.length
    have hwf4 : GatesWellFormed 0 gs4 := gatesWellFormed_snoc hwf3 trivial
    have hc4 : r1.2.headD fWire < gs4.length := by
      cases hrc : r1.2 with
      | nil => simp [gs4, fWire]
      | cons w _ =>
        have hw : w < r1.1.length := hSelf1.2.1 w (by simp [hrc])
        have h13 : r3.1 = r1.1 ++ (e2 ++ e3) := by rw [he3, he2, List.append_assoc]
        simp only [List.headD_cons, gs4]
        rw [h13]; simp; omega
    have hbt4 : ∀ w ∈ r2.2, w < gs4.length := fun w hw => by
      simp only [gs4]; rw [he3]; exact Nat.lt_of_lt_of_le (hSelf2.2.1 w hw) (by simp)
    have hbe4 : ∀ w ∈ r3.2, w < gs4.length := fun w hw =>
      Nat.lt_of_lt_of_le (hSelf3.2.1 w hw) (by simp [gs4])
    obtain ⟨⟨e4, he4⟩, hwf5, hlen5, hag5⟩ := emitMuxVec_spec gs4 (r1.2.headD fWire) r2.2 r3.2 hwf4 hc4 hbt4 hbe4
    refine ⟨⟨e1 ++ e2 ++ e3 ++ (Gate.const false :: e4), by
        simp only [compilePolyProg, addGate]
        change (emitMuxVec gs4 (r1.2.headD fWire) r2.2 r3.2).1 = _
        rw [he4]; simp [gs4, he3, he2, he1, List.append_assoc]⟩,
      hwf5, by
        simp only [compilePolyProg, addGate, PolyProg.circSizeExpr, PolyExpr.eval]
        have hl5 : (emitMuxVec (r3.1 ++ [Gate.const false]) (r1.2.headD r3.1.length) r2.2 r3.2).1.length =
            r3.1.length + 1 + 1 + 4 * r2.2.length := by
          simpa [gs4, fWire] using hlen5
        change (emitMuxVec (r3.1 ++ [Gate.const false]) (r1.2.headD r3.1.length) r2.2 r3.2).1.length ≤ _
        omega,
      fun x vals hag => ?_⟩
    have hcAg := hag1 x vals hag
    have htAg := hag2 x vals (by rw [he1]; exact wiresAgree_append hag)
    have heAg := hag3 x vals (by rw [he2, he1, List.append_assoc]; exact wiresAgree_append hag)
    have htAg4 : WiresAgree gs4 x r2.2 (t.eval (s.eval n) vals) := by
      simp only [gs4]; rw [he3, List.append_assoc]; exact wiresAgree_append htAg
    have heAg4 : WiresAgree gs4 x r3.2 (e.eval (s.eval n) vals) := wiresAgree_append heAg
    have hcVal : (evalGatesAux x [] gs4).getD (r1.2.headD fWire) false =
        (c.eval (s.eval n) vals).headD false := by
      cases hrc : r1.2 with
      | nil =>
        have hcNil : c.eval (s.eval n) vals = [] := List.eq_nil_of_length_eq_zero (by simpa [hrc] using hcAg.1.symm)
        rw [hcNil]; simp only [List.headD_nil, gs4, fWire]; rw [evalGatesAux_snoc_last]; rfl
      | cons w ws =>
        cases hcv : c.eval (s.eval n) vals with
        | nil => exact absurd hcAg.1 (by simp [hrc, hcv])
        | cons b bs =>
          have h0 : (evalGatesAux x [] r1.1).getD w false = b := by
            have hget := hcAg.2.2 0 (by simp [hrc])
            simpa [hrc, hcv] using hget
          have hw : w < r1.1.length := hcAg.2.1 w (by simp [hrc])
          simp only [List.headD_cons, gs4]
          rw [show r3.1 ++ [Gate.const false] = r1.1 ++ (e2 ++ e3 ++ [Gate.const false]) by
            rw [he3, he2]; simp [List.append_assoc], evalGatesAux_append_getD_lt x r1.1 _ hw, h0]
    have hfin := hag5 x _ _ htAg4 heAg4
    rw [hcVal] at hfin
    exact hfin
  | comp p q ihp ihq =>
    intro s il n inWs gs hwf hb hil
    obtain ⟨⟨e1, he1⟩, hwf1, hlen1, hag1⟩ := ihp s il n inWs gs hwf hb hil
    let r1 := compilePolyProg p (s.eval n) inWs gs
    have hSelf1 := hag1 (fun _ => false) _ (wiresAgree_self gs (fun _ => false) inWs hb)
    have hr1Len : r1.2.length ≤ (p.outLenExpr s il).eval n := by
      rw [hSelf1.1]; exact p.eval_length_le s il n _ (by simpa using hil)
    obtain ⟨⟨e2, he2⟩, hwf2, hlen2, hag2⟩ := ihq s (p.outLenExpr s il) n r1.2 r1.1 hwf1 hSelf1.2.1 hr1Len
    refine ⟨⟨e1 ++ e2, by simp only [compilePolyProg]; rw [he2, he1, List.append_assoc]⟩,
      hwf2, by simp only [compilePolyProg, PolyProg.circSizeExpr, PolyExpr.eval]
               dsimp only [r1] at hlen2; omega,
      fun x vals hag => hag2 x _ (hag1 x vals hag)⟩
  | rescale r p ih =>
    intro s il n inWs gs hwf hb hil
    simpa [compilePolyProg, PolyProg.circSizeExpr, PolyProg.eval, PolyExpr.eval_subst] using
      ih (r.subst s) il n inWs gs hwf hb hil
  | onSplit w ws p ih =>
    intro s il n inWs gs hwf hb _
    cases hsp : findSplit w (s.eval n) with
    | none =>
      obtain ⟨hext, hwf', hlen', hag'⟩ := emitConstBits_spec gs [false] hwf
      refine ⟨by simpa [compilePolyProg, hsp] using hext,
        by simpa [compilePolyProg, hsp] using hwf',
        by simp only [compilePolyProg, hsp, PolyProg.circSizeExpr, PolyExpr.eval]
           simp only [List.length_singleton] at hlen'; omega,
        fun x vals _ => by simpa [compilePolyProg, PolyProg.eval, hsp] using hag' x⟩
    | some m =>
      have hmLe : m ≤ s.eval n := findSplit_le hsp
      obtain ⟨⟨e1, he1⟩, hwf1, hlen1, hag1⟩ := emitSlicePad_spec gs inWs 0 (s.eval n) hwf hb
      set r1 := emitSlicePad gs inWs 0 (s.eval n)
      have hb1 : ∀ u ∈ inWs, u < r1.1.length := fun u hu => by
        rw [he1]; exact Nat.lt_of_lt_of_le (hb u hu) (by simp)
      obtain ⟨⟨e2, he2⟩, hwf2, hlen2, hag2⟩ :=
        emitUnpackSplitBlocks_spec r1.1 m (s.eval n) ws (s.eval n) inWs hwf1 hb1
      set r2 := emitUnpackSplitBlocks r1.1 m (s.eval n) ws (s.eval n) inWs
      have hSelf1 := hag1 (fun _ => false) _ (wiresAgree_self gs (fun _ => false) inWs hb)
      have hSelf2 := hag2 (fun _ => false) _ (wiresAgree_self r1.1 (fun _ => false) inWs hb1)
      have hbComb : ∀ u ∈ r1.2 ++ r2.2, u < r2.1.length := fun u hu => by
        rcases List.mem_append.mp hu with h | h
        · rw [he2]; exact Nat.lt_of_lt_of_le (hSelf1.2.1 u h) (by simp)
        · exact hSelf2.2.1 u h
      let splitLen := ws.foldl (fun acc b => PolyExpr.add acc (b.toPolyExpr.subst s)) s
      have hCombLen : (r1.2 ++ r2.2).length ≤ splitLen.eval n := by
        have hunpLen : ∀ (bs : List PolyBound) (off : Nat) (xs : List Bool) (a : PolyExpr),
            a.eval n + (unpackSplitBlocks m (s.eval n) bs off xs).length ≤
              (bs.foldl (fun acc b => PolyExpr.add acc (b.toPolyExpr.subst s)) a).eval n := by
          intro bs; induction bs with
          | nil => intro _ _ _; simp [unpackSplitBlocks]
          | cons b bs ihb =>
            intro off xs a
            simp only [unpackSplitBlocks, List.length_append, slicePad_length, List.foldl_cons]
            have h1 := ihb (off + b.eval (s.eval n)) xs (PolyExpr.add a (b.toPolyExpr.subst s))
            have hbm : b.eval m ≤ b.eval (s.eval n) := PolyBound.eval_mono b hmLe
            simp only [PolyExpr.eval, PolyExpr.eval_subst, PolyBound.eval_toPolyExpr] at h1
            omega
        have hlen12 : (r1.2 ++ r2.2).length = s.eval n + (unpackSplitBlocks m (s.eval n) ws (s.eval n)
            (inWs.map fun u => (evalGatesAux (fun _ => false) [] r1.1).getD u false)).length := by
          rw [List.length_append, hSelf1.1, slicePad_length, hSelf2.1]
        rw [hlen12]
        exact hunpLen ws (s.eval n) _ s
      obtain ⟨⟨e3, he3⟩, hwf3, hlen3, hag3⟩ := ih (.const m) splitLen n (r1.2 ++ r2.2) r2.1 hwf2 hbComb hCombLen
      simp only [PolyExpr.eval] at he3 hwf3 hlen3 hag3
      set r3 := compilePolyProg p m (r1.2 ++ r2.2) r2.1
      have hSelf3 := hag3 (fun _ => false) _ (wiresAgree_self r2.1 (fun _ => false) (r1.2 ++ r2.2) hbComb)
      have hwf4 : GatesWellFormed 0 (r3.1 ++ [Gate.const false]) := gatesWellFormed_snoc hwf3 trivial
      have hMono : (p.circSizeExpr (.const m) splitLen).eval n ≤ (p.circSizeExpr s splitLen).eval n :=
        p.circSizeExpr_mono hmLe (le_refl _)
      refine ⟨⟨e1 ++ e2 ++ e3 ++ [Gate.const false], by
          simp only [compilePolyProg, hsp, addGate]
          change r3.1 ++ [Gate.const false] = _
          rw [he3, he2, he1]; simp [List.append_assoc]⟩,
        by simpa [compilePolyProg, hsp, addGate] using hwf4,
        by simp only [compilePolyProg, hsp, addGate, PolyProg.circSizeExpr, PolyExpr.eval]
           change (r3.1 ++ [Gate.const false]).length ≤ _
           simp only [List.length_append, List.length_cons, List.length_nil]
           have h3' : r3.1.length ≤ r2.1.length + (p.circSizeExpr (.const m) splitLen).eval n := hlen3
           have h2' : r2.1.length = r1.1.length + ws.length := hlen2
           have h1' : r1.1.length = gs.length + 1 := hlen1
           dsimp only [splitLen] at h3' hMono; omega,
        fun x vals hag => ?_⟩
      have hag1x := hag1 x vals hag
      have hag2x := hag2 x vals (by rw [he1]; exact wiresAgree_append hag)
      have hag1x2 : WiresAgree r2.1 x r1.2 (slicePad vals 0 (s.eval n)) := by
        rw [he2]; exact wiresAgree_append hag1x
      have hagComb : WiresAgree r2.1 x (r1.2 ++ r2.2)
          (slicePad vals 0 (s.eval n) ++ unpackSplitBlocks m (s.eval n) ws (s.eval n) vals) := by
        obtain ⟨hba, hma⟩ := wiresAgree_iff_map.mp hag1x2
        obtain ⟨hbb, hmb⟩ := wiresAgree_iff_map.mp hag2x
        apply wiresAgree_iff_map.mpr
        refine ⟨fun u hu => by rcases List.mem_append.mp hu with h | h; exact hba u h; exact hbb u h,
          by rw [List.map_append, hma, hmb]⟩
      have hag3x := hag3 x _ hagComb
      apply wiresAgree_iff_map.mpr
      refine ⟨fun u hu => ?_, ?_⟩
      · simp only [compilePolyProg, hsp, addGate, List.mem_singleton] at hu ⊢
        subst hu
        change r3.2.headD r3.1.length < (r3.1 ++ [Gate.const false]).length
        cases hr3 : r3.2 with
        | nil => simp
        | cons w _ =>
          have hw : w < r3.1.length := hSelf3.2.1 w (by simp [hr3])
          simp; omega
      · simp only [compilePolyProg, hsp, addGate, PolyProg.eval, List.map_cons, List.map_nil,
          List.cons.injEq, and_true]
        change (evalGatesAux x [] (r3.1 ++ [Gate.const false])).getD (r3.2.headD r3.1.length) false = _
        cases hr3 : r3.2 with
        | nil =>
          have hpNil : p.eval m (slicePad vals 0 (s.eval n) ++
              unpackSplitBlocks m (s.eval n) ws (s.eval n) vals) = [] :=
            List.eq_nil_of_length_eq_zero (by simpa [hr3] using hag3x.1.symm)
          rw [hpNil]; simp only [List.headD_nil]; rw [evalGatesAux_snoc_last]; rfl
        | cons w _ =>
          cases hpv : p.eval m (slicePad vals 0 (s.eval n) ++
              unpackSplitBlocks m (s.eval n) ws (s.eval n) vals) with
          | nil => exact absurd hag3x.1 (by simp [hr3, hpv])
          | cons b _ =>
            have h0 : (evalGatesAux x [] r3.1).getD w false = b := by
              have hget := hag3x.2.2 0 (by simp [hr3])
              simpa [hr3, hpv] using hget
            have hw : w < r3.1.length := hag3x.2.1 w (by simp [hr3])
            simp only [List.headD_cons]
            rw [evalGatesAux_append_getD_lt x r3.1 [Gate.const false] hw, h0]
  | dynLookup arr idx iha ihi =>
    intro s il n inWs gs hwf hb hil
    obtain ⟨⟨e1, he1⟩, hwf1, hlen1, hag1⟩ := iha s il n inWs gs hwf hb hil
    set r1 := compilePolyProg arr (s.eval n) inWs gs
    have hSelf1 := hag1 (fun _ => false) _ (wiresAgree_self gs (fun _ => false) inWs hb)
    have hr1Len : r1.2.length ≤ (arr.outLenExpr s il).eval n := by
      rw [hSelf1.1]; exact arr.eval_length_le s il n _ (by simpa using hil)
    have hb1 : ∀ w ∈ inWs, w < r1.1.length := fun w hw => by
      rw [he1]; exact Nat.lt_of_lt_of_le (hb w hw) (by simp)
    obtain ⟨⟨e2, he2⟩, hwf2, hlen2, hag2⟩ := ihi s il n inWs r1.1 hwf1 hb1 hil
    set r2 := compilePolyProg idx (s.eval n) inWs r1.1
    have hSelf2 := hag2 (fun _ => false) _ (wiresAgree_self r1.1 (fun _ => false) inWs hb1)
    have hr2Len : r2.2.length ≤ (idx.outLenExpr s il).eval n := by
      rw [hSelf2.1]; exact idx.eval_length_le s il n _ (by simpa using hil)
    have hbr1 : ∀ w ∈ r1.2, w < r2.1.length := fun w hw => by
      rw [he2]; exact Nat.lt_of_lt_of_le (hSelf1.2.1 w hw) (by simp)
    obtain ⟨⟨e3, he3⟩, hwf3, hlen3, hlt3, hval3⟩ := emitDynLookup_spec r2.1 r1.2 r2.2 hwf2 hbr1 hSelf2.2.1
    have hMulLe : r1.2.length * (3 + 2 * r2.2.length) ≤
        (arr.outLenExpr s il).eval n * (3 + 2 * (idx.outLenExpr s il).eval n) :=
      Nat.mul_le_mul hr1Len (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hr2Len) 3)
    refine ⟨⟨e1 ++ e2 ++ e3, by simp only [compilePolyProg]; rw [he3, he2, he1]; simp [List.append_assoc]⟩,
      hwf3, by
        simp only [compilePolyProg, PolyProg.circSizeExpr, PolyExpr.eval]
        change (emitDynLookup r2.1 r1.2 r2.2).1.length ≤ _; omega,
      fun x vals hag => ?_⟩
    have ha := hag1 x vals hag
    have hi := hag2 x vals (by rw [he1]; exact wiresAgree_append hag)
    apply wiresAgree_iff_map.mpr
    refine ⟨fun w hw => ?_, ?_⟩
    · simp only [compilePolyProg, List.mem_singleton] at hw
      subst hw; exact hlt3
    · simp only [compilePolyProg, PolyProg.eval, List.map_cons, List.map_nil, List.cons.injEq, and_true]
      exact hval3 x _ _ (by rw [he2]; exact wiresAgree_append ha) hi
  | forRange count idxW init step ihi ihs =>
    intro s il n inWs gs hwf hb hil
    obtain ⟨⟨e0, he0⟩, hwf0, hlen0, hag0⟩ := ihi s il n inWs gs hwf hb hil
    set r0 := compilePolyProg init (s.eval n) inWs gs
    have hSelf0 := hag0 (fun _ => false) _ (wiresAgree_self gs (fun _ => false) inWs hb)
    have hstWLe : r0.2.length ≤ (init.outLenExpr s il).eval n := by
      rw [hSelf0.1]; exact init.eval_length_le s il n _ (by simpa using hil)
    let stepIn := PolyExpr.add (.add il (init.outLenExpr s il)) (idxW.subst s)
    let perStep := (idxW.subst s).eval n + ((step.circSizeExpr s stepIn).eval n + 1)
    have hLoop : ∀ (k i : Nat) (cur : List (Gate inBits)) (st : List Nat),
        GatesWellFormed 0 cur → (∀ w ∈ inWs, w < cur.length) →
        (∀ w ∈ st, w < cur.length) → st.length = r0.2.length →
        let r := compileForRangeLoop (compilePolyProg step (s.eval n)) inWs
          (idxW.eval (s.eval n)) r0.2.length cur st i k
        (∃ ext, r.1 = cur ++ ext) ∧ GatesWellFormed 0 r.1 ∧
        r.1.length ≤ cur.length + k * perStep ∧
        ∀ x inVals stVals, WiresAgree cur x inWs inVals → WiresAgree cur x st stVals →
          WiresAgree r.1 x r.2
            (forRangeAux (step.eval (s.eval n)) inVals (idxW.eval (s.eval n)) r0.2.length k i stVals) := by
      intro k
      induction k with
      | zero =>
        intro i cur st hwfC _ _ _
        exact ⟨⟨[], by simp [compileForRangeLoop]⟩, hwfC, by simp [compileForRangeLoop],
          fun _ _ _ _ hst => hst⟩
      | succ k ihk =>
        intro i cur st hwfC hbIn hbSt hstL
        obtain ⟨⟨ea, hea⟩, hwfA, hlenA, hagA⟩ :=
          emitConstBits_spec cur (natToBits (idxW.eval (s.eval n)) i) hwfC
        set c1 := (emitConstBits cur (natToBits (idxW.eval (s.eval n)) i)).1
        set idxWs := (emitConstBits cur (natToBits (idxW.eval (s.eval n)) i)).2
        have hIdxSelf := hagA (fun _ => false)
        have hbComb : ∀ w ∈ inWs ++ st ++ idxWs, w < c1.length := fun w hw => by
          rcases List.mem_append.mp hw with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · rw [hea]; exact Nat.lt_of_lt_of_le (hbIn w h1) (by simp)
            · rw [hea]; exact Nat.lt_of_lt_of_le (hbSt w h2) (by simp)
          · exact hIdxSelf.2.1 w h3
        have hCombLen : (inWs ++ st ++ idxWs).length ≤ stepIn.eval n := by
          have h1 : idxWs.length = idxW.eval (s.eval n) := by rw [hIdxSelf.1, natToBits_length]
          simp only [List.length_append, hstL, h1, stepIn, PolyExpr.eval, PolyExpr.eval_subst]
          omega
        obtain ⟨⟨eb, heb⟩, hwfB, hlenB, hagB⟩ := ihs s stepIn n (inWs ++ st ++ idxWs) c1 hwfA hbComb hCombLen
        set c2 := (compilePolyProg step (s.eval n) (inWs ++ st ++ idxWs) c1).1
        set stNext := (compilePolyProg step (s.eval n) (inWs ++ st ++ idxWs) c1).2
        have hNextSelf := hagB (fun _ => false) _ (wiresAgree_self c1 (fun _ => false) _ hbComb)
        obtain ⟨⟨ec, hec⟩, hwfC3, hlenC3, hagC3⟩ := emitSlicePad_spec c2 stNext 0 r0.2.length hwfB hNextSelf.2.1
        set c3 := (emitSlicePad c2 stNext 0 r0.2.length).1
        set stPad := (emitSlicePad c2 stNext 0 r0.2.length).2
        have hPadSelf := hagC3 (fun _ => false) _ hNextSelf
        have hc3Ext : c3 = cur ++ (ea ++ eb ++ ec) := by rw [hec, heb, hea]; simp [List.append_assoc]
        have hbIn3 : ∀ w ∈ inWs, w < c3.length := fun w hw => by
          rw [hc3Ext]; exact Nat.lt_of_lt_of_le (hbIn w hw) (by simp)
        obtain ⟨⟨ed, hed⟩, hwfF, hlenF, hagF⟩ :=
          ihk (i + 1) c3 stPad hwfC3 hbIn3 hPadSelf.2.1 (by simpa using hPadSelf.1)
        refine ⟨⟨ea ++ eb ++ ec ++ ed, by
            simp only [compileForRangeLoop]; rw [hed, hc3Ext, List.append_assoc]⟩,
          hwfF, by
            simp only [compileForRangeLoop]
            have h3 : c3.length ≤ cur.length + perStep := by
              simp only [perStep, PolyExpr.eval_subst]
              have hlA : c1.length = cur.length + idxW.eval (s.eval n) := by
                simpa [natToBits_length] using hlenA
              omega
            have hmul : (k + 1) * perStep = perStep + k * perStep := by ring
            change (compileForRangeLoop (compilePolyProg step (s.eval n)) inWs
              (idxW.eval (s.eval n)) r0.2.length c3 stPad (i + 1) k).1.length ≤ _
            omega,
          fun x inVals stVals hIn hSt => ?_⟩
        have hIn1 : WiresAgree c1 x inWs inVals := by rw [hea]; exact wiresAgree_append hIn
        have hSt1 : WiresAgree c1 x st stVals := by rw [hea]; exact wiresAgree_append hSt
        have hCombAg : WiresAgree c1 x (inWs ++ st ++ idxWs)
            (inVals ++ stVals ++ natToBits (idxW.eval (s.eval n)) i) := by
          obtain ⟨hb1, hm1⟩ := wiresAgree_iff_map.mp hIn1
          obtain ⟨hb2, hm2⟩ := wiresAgree_iff_map.mp hSt1
          obtain ⟨hb3, hm3⟩ := wiresAgree_iff_map.mp (hagA x)
          apply wiresAgree_iff_map.mpr
          refine ⟨fun w hw => ?_, by rw [List.map_append, List.map_append, hm1, hm2, hm3]⟩
          rcases List.mem_append.mp hw with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · exact hb1 w h1
            · exact hb2 w h2
          · exact hb3 w h3
        have hNextAg := hagB x _ hCombAg
        have hPadAg := hagC3 x _ hNextAg
        have hIn3 : WiresAgree c3 x inWs inVals := by rw [hc3Ext]; exact wiresAgree_append hIn
        exact hagF x inVals _ hIn3 hPadAg
    have hbIn0 : ∀ w ∈ inWs, w < r0.1.length := fun w hw => by
      rw [he0]; exact Nat.lt_of_lt_of_le (hb w hw) (by simp)
    obtain ⟨⟨e1, he1⟩, hwfF, hlenF, hagF⟩ :=
      hLoop (count.eval (s.eval n)) 0 r0.1 r0.2 hwf0 hbIn0 hSelf0.2.1 rfl
    refine ⟨⟨e0 ++ e1, by simp only [compilePolyProg]; rw [he1, he0, List.append_assoc]⟩,
      hwfF, by
        simp only [compilePolyProg, PolyProg.circSizeExpr, PolyExpr.eval, PolyExpr.eval_subst]
        change (compileForRangeLoop (compilePolyProg step (s.eval n)) inWs
          (idxW.eval (s.eval n)) r0.2.length r0.1 r0.2 0 (count.eval (s.eval n))).1.length ≤ _
        simp only [perStep, PolyExpr.eval_subst, stepIn] at hlenF; omega,
      fun x vals hag => ?_⟩
    have h0 := hag0 x vals hag
    have hIn0 : WiresAgree r0.1 x inWs vals := by rw [he0]; exact wiresAgree_append hag
    have hFin := hagF x vals (init.eval (s.eval n) vals) hIn0 h0
    simp only [compilePolyProg, PolyProg.eval]
    rw [← h0.1]
    exact hFin

/-- Emits `inBits` input gates `0 .. inBits - 1` and returns the corresponding wire indices. -/
def emitInputWires (inBits : Nat) : List (Gate inBits) × List Nat :=
  ((List.finRange inBits).map Gate.input, List.range inBits)

/-- Well-formedness and wire agreement of `emitInputWires`. -/
theorem emitInputWires_spec (inBits : Nat) :
    let r := emitInputWires inBits
    GatesWellFormed 0 r.1 ∧ r.1.length = inBits ∧
    (∀ w ∈ r.2, w < r.1.length) ∧
    ∀ x : BinVec inBits, WiresAgree r.1 x r.2 (List.ofFn x) := by
  have hwfAux : ∀ (off : Nat) (l : List (Fin inBits)), GatesWellFormed off (l.map Gate.input) := by
    intro off l
    induction l generalizing off with
    | nil => trivial
    | cons a t ih => exact ⟨trivial, ih (off + 1)⟩
  have hEvalInp : ∀ (x : BinVec inBits) (vals : List Bool) (l : List (Fin inBits)),
      evalGatesAux x vals (l.map Gate.input) = vals ++ l.map x := by
    intro x vals l
    induction l generalizing vals with
    | nil => simp [evalGatesAux]
    | cons a t ih =>
      simp only [List.map_cons, evalGatesAux, Gate.eval, ih, List.append_assoc, List.singleton_append]
  refine ⟨hwfAux 0 _, by simp [emitInputWires], fun w hw => by
      simp only [emitInputWires, List.mem_range, List.length_map, List.length_finRange] at hw ⊢; exact hw,
    fun x => ?_⟩
  apply wiresAgree_iff_map.mpr
  refine ⟨fun w hw => by
      simp only [emitInputWires, List.mem_range, List.length_map, List.length_finRange] at hw ⊢; exact hw,
    ?_⟩
  simp only [emitInputWires, hEvalInp, List.nil_append]
  apply List.ext_getElem
  · simp
  · intro i h1 _
    have hi : i < inBits := by simpa using h1
    simp [List.getD_eq_getElem?_getD, hi]

/-- Compiles a `PolyProg` `p` into a standalone well-formed fan-in-2 `Circuit inBits` at scale `n`. -/
def polyProgToCircuit (p : PolyProg) (n inBits : Nat) : Circuit inBits :=
  let (gs0, inWs) := emitInputWires inBits
  let (gs1, outWs) := compilePolyProg p n inWs gs0
  let (gs2, fWire) := addGate gs1 (.const false)
  ⟨gs2, [outWs.headD fWire]⟩

/-- Correctness, well-formedness, and polynomial size of `polyProgToCircuit`. -/
theorem polyProgToCircuit_spec (p : PolyProg) (s il : PolyExpr) (n inBits : Nat)
    (hIn : inBits = il.eval n) :
    let c := polyProgToCircuit p (s.eval n) inBits
    c.WellFormed ∧
    c.size ≤ inBits + (p.circSizeExpr s il).eval n + 1 ∧
    ∀ x : BinVec inBits, c.eval x = p.acceptsAt (s.eval n) (List.ofFn x) := by
  obtain ⟨hwf0, hlen0, hb0, hag0⟩ := emitInputWires_spec inBits
  set r0 := emitInputWires inBits
  have hInLe : r0.2.length ≤ il.eval n := by simp [r0, emitInputWires, hIn]
  obtain ⟨⟨e1, _⟩, hwf1, hlen1, hag1⟩ := compilePolyProg_spec p s il n r0.2 r0.1 hwf0 hb0 hInLe
  set r1 := compilePolyProg p (s.eval n) r0.2 r0.1
  have hSelf1 := hag1 (fun _ => false) _ (hag0 (fun _ => false))
  have hwf2 : GatesWellFormed 0 (r1.1 ++ [Gate.const false]) := gatesWellFormed_snoc hwf1 trivial
  refine ⟨⟨hwf2, fun o ho => ?_⟩, ?_, fun x => ?_⟩
  · simp only [polyProgToCircuit, addGate, List.mem_singleton] at ho
    subst ho
    change r1.2.headD r1.1.length < (r1.1 ++ [Gate.const false]).length
    cases hr : r1.2 with
    | nil => simp
    | cons w _ => exact Nat.lt_of_lt_of_le (hSelf1.2.1 w (by simp [hr])) (by simp)
  · simp only [polyProgToCircuit, addGate, Circuit.size]
    change (r1.1 ++ [Gate.const false]).length ≤ _
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · have hAg := hag1 x (List.ofFn x) (hag0 x)
    simp only [polyProgToCircuit, addGate, Circuit.eval, Circuit.evalVec, Circuit.evalWires,
      PolyProg.acceptsAt, List.map_cons, List.map_nil, List.headD_cons]
    change (evalGatesAux x [] (r1.1 ++ [Gate.const false])).getD (r1.2.headD r1.1.length) false = _
    cases hr : r1.2 with
    | nil =>
      have hpNil : p.eval (s.eval n) (List.ofFn x) = [] :=
        List.eq_nil_of_length_eq_zero (by simpa [hr] using hAg.1.symm)
      rw [hpNil]; simp only [List.headD_nil]; rw [evalGatesAux_snoc_last]; rfl
    | cons w _ =>
      cases hpv : p.eval (s.eval n) (List.ofFn x) with
      | nil => exact absurd hAg.1 (by simp [hr, hpv])
      | cons b _ =>
        have h0 : (evalGatesAux x [] r1.1).getD w false = b := by
          have hget := hAg.2.2 0 (by simp [hr])
          simpa [hr, hpv] using hget
        have hw : w < r1.1.length := hAg.2.1 w (by simp [hr])
        simp only [List.headD_cons]
        rw [evalGatesAux_append_getD_lt x r1.1 [Gate.const false] hw, h0]

/-- Every language in `InP` lies in `InPPoly` via uniform `polyProgToCircuit` compilation. -/
theorem inP_subset_inPPoly {L : Lang} (hL : InP L) : InPPoly L := by
  rcases hL with ⟨p, hp⟩
  let S : PolyBound := (PolyExpr.add (.add .varN (p.circSizeExpr .varN .varN)) (.const 1)).toPolyBound
  refine ⟨S, fun n => ⟨polyProgToCircuit p n n, ?_, ?_, ?_⟩⟩
  · exact (polyProgToCircuit_spec p .varN .varN n n rfl).1
  · have hle := (polyProgToCircuit_spec p .varN .varN n n rfl).2.1
    have hS := (PolyExpr.add (.add .varN (p.circSizeExpr .varN .varN)) (.const 1)).eval_le_toPolyBound n
    simp only [PolyExpr.eval] at hle hS ⊢
    exact le_trans hle hS
  · intro x
    have hev : (polyProgToCircuit p n n).eval x = p.acceptsAt n (List.ofFn x) :=
      (polyProgToCircuit_spec p .varN .varN n n rfl).2.2 x
    rw [hev]
    have hpx := hp (List.ofFn x)
    simpa [PolyProg.accepts] using hpx

/-- Hardwires the leading `n` input bits of a `Circuit (n + m)` to a fixed `x : BinVec n`. -/
def Gate.hardwirePrefix {n m : Nat} (x : BinVec n) : Gate (n + m) → Gate m
  | .const b => .const b
  | .input i => if h : i.1 < n then .const (x ⟨i.1, h⟩) else .input ⟨i.1 - n, by omega⟩
  | .not g => .not g
  | .and g₁ g₂ => .and g₁ g₂
  | .or g₁ g₂ => .or g₁ g₂

/-- Hardwires the leading `n` input bits of `c : Circuit (n + m)` to `x : BinVec n`. -/
def Circuit.hardwirePrefix {n m : Nat} (c : Circuit (n + m)) (x : BinVec n) : Circuit m :=
  ⟨c.gates.map (Gate.hardwirePrefix x), c.outputs⟩

/-- Concatenates two `BinVec`s of lengths `n` and `m`. -/
def concatBinVec {n m : Nat} (x : BinVec n) (y : BinVec m) : BinVec (n + m) :=
  fun i => if h : i.1 < n then x ⟨i.1, h⟩ else y ⟨i.1 - n, by omega⟩

/-- `List.ofFn (concatBinVec x y) = List.ofFn x ++ List.ofFn y`. -/
theorem list_ofFn_concatBinVec {n m : Nat} (x : BinVec n) (y : BinVec m) :
    List.ofFn (concatBinVec x y) = List.ofFn x ++ List.ofFn y := by
  apply List.ext_getElem
  · simp
  · intro i h1 _
    simp only [List.getElem_ofFn, concatBinVec]
    by_cases hi : i < n
    · have hl1 : i < (List.ofFn x).length := by simp [hi]
      rw [List.getElem_append_left hl1]; simp [hi]
    · have hl2 : (List.ofFn x).length ≤ i := by simp; omega
      rw [List.getElem_append_right hl2]; simp [hi]

/-- Exact evaluation, well-formedness, and size preservation of `Circuit.hardwirePrefix`. -/
theorem Circuit.hardwirePrefix_spec {n m : Nat} (c : Circuit (n + m)) (x : BinVec n)
    (hwf : c.WellFormed) :
    (c.hardwirePrefix x).WellFormed ∧
    (c.hardwirePrefix x).size = c.size ∧
    ∀ y : BinVec m, (c.hardwirePrefix x).eval y = c.eval (concatBinVec x y) := by
  have hwfMap : ∀ off (gs : List (Gate (n + m))),
      GatesWellFormed off gs → GatesWellFormed off (gs.map (Gate.hardwirePrefix x)) := by
    intro off gs
    induction gs generalizing off with
    | nil => intro _; trivial
    | cons g gs ih =>
      intro h
      refine ⟨?_, ih (off + 1) h.2⟩
      cases g with
      | const _ => trivial
      | input i => by_cases hi : i.1 < n <;> simp [Gate.hardwirePrefix, hi, Gate.Bounded]
      | not _ | and _ _ | or _ _ => exact h.1
  have hEvalAux : ∀ (y : BinVec m) (vals : List Bool) (gs : List (Gate (n + m))),
      evalGatesAux y vals (gs.map (Gate.hardwirePrefix x)) =
        evalGatesAux (concatBinVec x y) vals gs := by
    intro y vals gs
    induction gs generalizing vals with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.map_cons, evalGatesAux]
      have hg : (Gate.hardwirePrefix x g).eval y vals = g.eval (concatBinVec x y) vals := by
        cases g with
        | const _ | not _ | and _ _ | or _ _ => rfl
        | input i => by_cases hi : i.1 < n <;> simp [Gate.hardwirePrefix, Gate.eval, concatBinVec, hi]
      rw [hg, ih]
  refine ⟨⟨hwfMap 0 c.gates hwf.1, fun o ho => by simpa [Circuit.hardwirePrefix] using hwf.2 o ho⟩,
    by simp [Circuit.hardwirePrefix, Circuit.size], fun y => by
      simp [Circuit.hardwirePrefix, Circuit.eval, Circuit.evalVec, Circuit.evalWires, hEvalAux]⟩

/-! ## Section 3: Circuit Composition, Parallel Stacking, and Majority Circuits

We construct fan-in-2 circuit composition (`Circuit.compose`), parallel circuit stacking
(`Circuit.stack`), and an exact polynomial-size majority-vote circuit (`Circuit.maj`) matching
`majBool` for odd ensembles of circuits. -/

/-- Shifts all internal gate indices of a gate by `off`, keeping constants and inputs unchanged. -/
def Gate.shift {inBits : Nat} (off : Nat) : Gate inBits → Gate inBits
  | .const b => .const b
  | .input i => .input i
  | .not g => .not (off + g)
  | .and g₁ g₂ => .and (off + g₁) (off + g₂)
  | .or g₁ g₂ => .or (off + g₁) (off + g₂)

/-- Remaps inputs of a `Gate m` to wire indices `outWs` (with default `fWire`) and shifts
internal gate indices by `off`. -/
def Gate.remapInput {n m : Nat} (outWs : List Nat) (off fWire : Nat) : Gate m → Gate n
  | .const b => .const b
  | .input i => .and (outWs.getD i.1 fWire) (outWs.getD i.1 fWire)
  | .not g => .not (off + g)
  | .and g₁ g₂ => .and (off + g₁) (off + g₂)
  | .or g₁ g₂ => .or (off + g₁) (off + g₂)

/-- Composes a multi-output circuit `c₁ : Circuit n` with a downstream circuit `c₂ : Circuit m`,
feeding `(c₁.evalVec x).getD i.1 false` to input `i` of `c₂`. -/
def Circuit.compose {n m : Nat} (c₁ : Circuit n) (c₂ : Circuit m) : Circuit n :=
  let gs0 := c₁.gates ++ [Gate.const false]
  let off := gs0.length
  let fWire := c₁.gates.length
  ⟨gs0 ++ c₂.gates.map (Gate.remapInput c₁.outputs off fWire),
    c₂.outputs.map (off + ·)⟩

/-- Well-formedness, exact size, and vector/scalar semantics of `Circuit.compose`. -/
theorem Circuit.compose_spec {n m : Nat} (c₁ : Circuit n) (c₂ : Circuit m)
    (hwf₁ : c₁.WellFormed) (hwf₂ : c₂.WellFormed) :
    (c₁.compose c₂).WellFormed ∧
    (c₁.compose c₂).size = c₁.size + 1 + c₂.size ∧
    ∀ x : BinVec n,
      (c₁.compose c₂).evalVec x =
        c₂.evalVec (fun i : Fin m => (c₁.evalVec x).getD i.1 false) := by
  let gs0 : List (Gate n) := c₁.gates ++ [Gate.const false]
  let off := gs0.length
  let fWire := c₁.gates.length
  have hwf0 : GatesWellFormed 0 gs0 := gatesWellFormed_snoc hwf₁.1 trivial
  have hwfRemap : ∀ (k : Nat) (gs : List (Gate m)),
      GatesWellFormed k gs →
      GatesWellFormed (inBits := n) (off + k)
        (gs.map (Gate.remapInput (n := n) c₁.outputs off fWire)) := by
    intro k gs
    induction gs generalizing k with
    | nil => intro _; trivial
    | cons g gs ih =>
      intro h
      refine ⟨?_, by simpa [Nat.add_assoc] using ih (k + 1) h.2⟩
      cases g with
      | const _ => trivial
      | input i =>
        have hlt : c₁.outputs.getD i.1 fWire < off := by
          by_cases hi : i.1 < c₁.outputs.length
          · rw [kw98_getD_lt _ _ hi]
            exact Nat.lt_of_lt_of_le (hwf₁.2 _ (List.getElem_mem hi)) (by simp [off, gs0])
          · rw [kw98_getD_ge _ _ (Nat.le_of_not_lt hi)]; simp [off, gs0, fWire]
        exact ⟨Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _),
          Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)⟩
      | not g => exact Nat.add_lt_add_left h.1 off
      | and g₁ g₂ => exact ⟨Nat.add_lt_add_left h.1.1 off, Nat.add_lt_add_left h.1.2 off⟩
      | or g₁ g₂ => exact ⟨Nat.add_lt_add_left h.1.1 off, Nat.add_lt_add_left h.1.2 off⟩
  have hwfAll : GatesWellFormed 0 (gs0 ++ c₂.gates.map (Gate.remapInput c₁.outputs off fWire)) :=
    gatesWellFormed_append hwf0 (by simpa using hwfRemap 0 c₂.gates hwf₂.1)
  have hEvalRemap : ∀ (x : BinVec n) (acc₂ : List Bool) (gs : List (Gate m)),
      evalGatesAux x (evalGatesAux x [] gs0 ++ acc₂)
        (gs.map (Gate.remapInput c₁.outputs off fWire)) =
      evalGatesAux x [] gs0 ++
        evalGatesAux (fun i : Fin m => (c₁.evalVec x).getD i.1 false) acc₂ gs := by
    intro x acc₂ gs
    induction gs generalizing acc₂ with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.map_cons, evalGatesAux]
      have hlen0 : (evalGatesAux x [] gs0).length = off := by
        rw [evalGatesAux_length]; simp [off]
      have hg : (Gate.remapInput c₁.outputs off fWire g).eval x (evalGatesAux x [] gs0 ++ acc₂) =
          g.eval (fun i : Fin m => (c₁.evalVec x).getD i.1 false) acc₂ := by
        cases g with
        | const _ => rfl
        | input i =>
          simp only [Gate.remapInput, Gate.eval, Bool.and_self]
          by_cases hi : i.1 < c₁.outputs.length
          · rw [kw98_getD_lt _ _ hi]
            have ho : c₁.outputs[i.1]'hi < gs0.length :=
              Nat.lt_of_lt_of_le (hwf₁.2 _ (List.getElem_mem hi)) (by simp [gs0])
            rw [kw98_getD_lt _ _ (by simp [hlen0, off]; omega),
              List.getElem_append_left (by rw [hlen0]; exact ho),
              ← kw98_getD_lt (evalGatesAux x [] gs0) false (by rw [hlen0]; exact ho),
              evalGatesAux_append_getD_lt x c₁.gates [Gate.const false]
                (hwf₁.2 _ (List.getElem_mem hi))]
            simp only [Circuit.evalVec, Circuit.evalWires]
            rw [kw98_getD_lt (c₁.outputs.map _) false (by simp [hi]), List.getElem_map]
          · rw [kw98_getD_ge _ _ (Nat.le_of_not_lt hi)]
            have hf : fWire < (evalGatesAux x [] gs0).length := by rw [hlen0]; simp [off, gs0, fWire]
            rw [kw98_getD_lt _ _ (by simp; omega), List.getElem_append_left hf,
              ← kw98_getD_lt _ false hf, evalGatesAux_snoc_last]
            simp only [Circuit.evalVec, Circuit.evalWires]
            rw [kw98_getD_ge (c₁.outputs.map _) false (by simp; omega)]; rfl
        | not g =>
          simp only [Gate.remapInput, Gate.eval]
          congr 1
          by_cases hg : g < acc₂.length
          · rw [kw98_getD_lt _ _ (by simp [hlen0]; omega),
              List.getElem_append_right (by rw [hlen0]; omega),
              kw98_getD_lt _ _ hg]; simp [hlen0]
          · rw [kw98_getD_ge _ _ (by simp [hlen0]; omega), kw98_getD_ge _ _ (by omega)]
        | and g₁ g₂ | or g₁ g₂ =>
          simp only [Gate.remapInput, Gate.eval]
          have hget : ∀ g, (evalGatesAux x [] gs0 ++ acc₂).getD (off + g) false = acc₂.getD g false := by
            intro g
            by_cases hg : g < acc₂.length
            · rw [kw98_getD_lt _ _ (by simp [hlen0]; omega),
                List.getElem_append_right (by rw [hlen0]; omega),
                kw98_getD_lt _ _ hg]; simp [hlen0]
            · rw [kw98_getD_ge _ _ (by simp [hlen0]; omega), kw98_getD_ge _ _ (by omega)]
          rw [hget g₁, hget g₂]
      rw [hg, List.append_assoc]
      exact ih (acc₂ ++ [g.eval (fun i : Fin m => (c₁.evalVec x).getD i.1 false) acc₂])
  refine ⟨⟨hwfAll, fun o ho => ?_⟩, by simp [Circuit.compose, Circuit.size]; omega, fun x => ?_⟩
  · simp only [Circuit.compose, List.mem_map] at ho
    obtain ⟨o₂, ho₂, rfl⟩ := ho
    simp only [Circuit.compose, List.length_append, List.length_map]
    exact Nat.add_lt_add_left (hwf₂.2 o₂ ho₂) _
  · simp only [Circuit.compose, Circuit.evalVec, Circuit.evalWires]
    rw [evalGatesAux_append]
    have h0 := hEvalRemap x [] c₂.gates
    simp only [List.append_nil] at h0
    rw [h0]
    have hlen0 : (evalGatesAux x [] gs0).length = gs0.length := by
      rw [evalGatesAux_length]; simp
    let out₂ := evalGatesAux (fun i : Fin m => (c₁.evalVec x).getD i.1 false) [] c₂.gates
    have hlen2 : out₂.length = c₂.gates.length := by rw [evalGatesAux_length]; simp
    rw [List.map_map]
    apply List.map_congr_left
    intro o₂ _
    simp only [Function.comp_apply]
    change (evalGatesAux x [] gs0 ++ out₂).getD (gs0.length + o₂) false = out₂.getD o₂ false
    by_cases ho : o₂ < c₂.gates.length
    · have hlt : gs0.length + o₂ < (evalGatesAux x [] gs0 ++ out₂).length := by
        simp [hlen0, hlen2, ho]
      rw [kw98_getD_lt _ _ hlt, List.getElem_append_right (by rw [hlen0]; omega),
        kw98_getD_lt _ _ (by rw [hlen2]; exact ho)]
      simp [hlen0]
    · have hge : (evalGatesAux x [] gs0 ++ out₂).length ≤ gs0.length + o₂ := by
        simp [hlen0, hlen2]; omega
      rw [kw98_getD_ge _ _ hge, kw98_getD_ge _ _ (by rw [hlen2]; omega)]

/-- Scalar corollary of `Circuit.compose_spec`. -/
theorem Circuit.compose_eval {n m : Nat} (c₁ : Circuit n) (c₂ : Circuit m)
    (hwf₁ : c₁.WellFormed) (hwf₂ : c₂.WellFormed) (x : BinVec n) :
    (c₁.compose c₂).eval x = c₂.eval (fun i : Fin m => (c₁.evalVec x).getD i.1 false) := by
  simp only [Circuit.eval, (Circuit.compose_spec c₁ c₂ hwf₁ hwf₂).2.2 x]

/-- Stacks a list of scalar circuits `cs` in parallel into a single multi-output circuit whose
`i`-th output wire computes `(cs[i]).eval x`. -/
def Circuit.stack {n : Nat} : List (Circuit n) → Circuit n
  | [] => ⟨[], []⟩
  | c :: cs =>
    let rest := Circuit.stack cs
    let (gs0, fWire) := addGate c.gates (.const false)
    let off := gs0.length
    ⟨gs0 ++ rest.gates.map (Gate.shift off),
      c.outputs.headD fWire :: rest.outputs.map (off + ·)⟩

/-- Exact well-formedness, size, and vector evaluation of `Circuit.stack`. -/
theorem Circuit.stack_spec {n : Nat} (cs : List (Circuit n))
    (hwf : ∀ c ∈ cs, c.WellFormed) :
    (Circuit.stack cs).WellFormed ∧
    (Circuit.stack cs).size = (cs.map (fun c => c.size + 1)).sum ∧
    ∀ x : BinVec n, (Circuit.stack cs).evalVec x = cs.map (fun c => c.eval x) := by
  have hwfShift : ∀ (off k : Nat) (gs : List (Gate n)),
      GatesWellFormed k gs → GatesWellFormed (off + k) (gs.map (Gate.shift off)) := by
    intro off k gs
    induction gs generalizing k with
    | nil => intro _; trivial
    | cons g gs ih =>
      intro h
      refine ⟨?_, by simpa [Nat.add_assoc] using ih (k + 1) h.2⟩
      cases g with
      | const _ | input _ => trivial
      | not g => exact Nat.add_lt_add_left h.1 off
      | and g₁ g₂ => exact ⟨Nat.add_lt_add_left h.1.1 off, Nat.add_lt_add_left h.1.2 off⟩
      | or g₁ g₂ => exact ⟨Nat.add_lt_add_left h.1.1 off, Nat.add_lt_add_left h.1.2 off⟩
  have hEvalShift : ∀ (x : BinVec n) (base acc : List Bool) (gs : List (Gate n)),
      evalGatesAux x (base ++ acc) (gs.map (Gate.shift base.length)) =
      base ++ evalGatesAux x acc gs := by
    intro x base acc gs
    induction gs generalizing acc with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.map_cons, evalGatesAux]
      have hget : ∀ idx, (base ++ acc).getD (base.length + idx) false = acc.getD idx false := by
        intro idx
        by_cases hi : idx < acc.length
        · rw [kw98_getD_lt _ _ (by simp; omega), List.getElem_append_right (by omega),
            kw98_getD_lt _ _ hi]; simp
        · rw [kw98_getD_ge _ _ (by simp; omega), kw98_getD_ge _ _ (by omega)]
      have hg : (Gate.shift base.length g).eval x (base ++ acc) = g.eval x acc := by
        cases g with
        | const _ | input _ => rfl
        | not g => simp only [Gate.shift, Gate.eval]; rw [hget]
        | and g₁ g₂ | or g₁ g₂ => simp only [Gate.shift, Gate.eval]; rw [hget, hget]
      rw [hg, List.append_assoc]
      exact ih (acc ++ [g.eval x acc])
  induction cs with
  | nil =>
    exact ⟨⟨trivial, fun _ h => by cases h⟩, rfl, fun _ => rfl⟩
  | cons c cs ih =>
    have hwfC : c.WellFormed := hwf c (by simp)
    obtain ⟨hwfR, hszR, hevR⟩ := ih (fun c' hc' => hwf c' (by simp [hc']))
    let gs0 : List (Gate n) := c.gates ++ [Gate.const false]
    have hwf0 : GatesWellFormed 0 gs0 := gatesWellFormed_snoc hwfC.1 trivial
    have hwfAll : GatesWellFormed 0 (gs0 ++ (Circuit.stack cs).gates.map (Gate.shift gs0.length)) :=
      gatesWellFormed_append hwf0 (by simpa using hwfShift gs0.length 0 _ hwfR.1)
    refine ⟨⟨hwfAll, fun o ho => ?_⟩, ?_, fun x => ?_⟩
    · simp only [Circuit.stack, addGate, List.mem_cons, List.mem_map] at ho
      rcases ho with rfl | ⟨o', ho', rfl⟩
      · cases hoc : c.outputs with
        | nil => simp [Circuit.stack, addGate]
        | cons w _ =>
          have hw : w < c.gates.length := hwfC.2 w (by simp [hoc])
          simp [Circuit.stack, addGate]; omega
      · simp only [Circuit.stack, addGate, List.length_append, List.length_map]
        exact Nat.add_lt_add_left (hwfR.2 o' ho') _
    · simp only [Circuit.stack, addGate, Circuit.size, List.length_append, List.length_map,
        List.map_cons, List.sum_cons, List.length_cons, List.length_nil]
      change c.size + 1 + (Circuit.stack cs).size = c.size + 1 + (cs.map (fun c => c.size + 1)).sum
      rw [hszR]
    · simp only [Circuit.stack, addGate, Circuit.evalVec, Circuit.evalWires, List.map_cons,
        List.cons.injEq]
      rw [evalGatesAux_append]
      have hlen0 : (evalGatesAux x [] gs0).length = gs0.length := by rw [evalGatesAux_length]; simp
      have hgs0L : gs0.length = c.gates.length + 1 := by simp [gs0]
      have hsh : evalGatesAux x (evalGatesAux x [] gs0)
          ((Circuit.stack cs).gates.map (Gate.shift gs0.length)) =
          evalGatesAux x [] gs0 ++ evalGatesAux x [] (Circuit.stack cs).gates := by
        simpa [hlen0] using hEvalShift x (evalGatesAux x [] gs0) [] (Circuit.stack cs).gates
      rw [hsh]
      refine ⟨?_, ?_⟩
      · cases hoc : c.outputs with
        | nil =>
          have hf : c.gates.length < (evalGatesAux x [] gs0).length := by rw [hlen0]; simp [gs0]
          rw [List.headD_nil, kw98_getD_lt _ _ (by simp; omega), List.getElem_append_left hf,
            ← kw98_getD_lt _ false hf, evalGatesAux_snoc_last]
          simp [Circuit.eval, Circuit.evalVec, hoc]; rfl
        | cons w _ =>
          have hw : w < c.gates.length := hwfC.2 w (by simp [hoc])
          have hw0 : w < (evalGatesAux x [] gs0).length := by rw [hlen0]; simp [gs0]; omega
          rw [List.headD_cons, kw98_getD_lt _ _ (by simp; omega), List.getElem_append_left hw0,
            ← kw98_getD_lt _ false hw0, evalGatesAux_append_getD_lt x c.gates [Gate.const false] hw]
          simp [Circuit.eval, Circuit.evalVec, Circuit.evalWires, hoc]
      · rw [List.map_map, ← hevR x]
        simp only [Circuit.evalVec, Circuit.evalWires]
        apply List.map_congr_left
        intro o' _
        simp only [Function.comp_apply]
        by_cases ho : o' < (evalGatesAux x [] (Circuit.stack cs).gates).length
        · rw [kw98_getD_lt _ _ (by simp [hlen0, hgs0L]; omega),
            List.getElem_append_right (by rw [hlen0, hgs0L]; omega), kw98_getD_lt _ _ ho]
          simp [hlen0, hgs0L]
        · rw [kw98_getD_ge _ _ (by simp [hlen0, hgs0L]; omega), kw98_getD_ge _ _ (by omega)]

/-- One DP layer for the threshold/majority circuit: given wire `inW` and `dp` of length `t + 1`
where `dp[j]` holds "≥ `j` ones so far", returns the updated DP wires after incorporating `inW`. -/
def emitMajStepAux {inBits : Nat} (inW : Nat) (dp : List Nat) (tWire fWire : Nat) :
    List (Gate inBits) → Nat → List (Gate inBits) × List Nat
  | cur, 0 => (cur, [tWire])
  | cur, j + 1 =>
    let (cur1, rest) := emitMajStepAux inW dp tWire fWire cur j
    let (cur2, wAnd) := addGate cur1 (.and inW (dp.getD j fWire))
    let (cur3, wOr) := addGate cur2 (.or (dp.getD (j + 1) fWire) wAnd)
    (cur3, rest ++ [wOr])

/-- Runs `emitMajStepAux` over all input wires `inWs` to build the `t + 1` threshold wires. -/
def emitMajLayers {inBits : Nat} (t tWire fWire : Nat) :
    List Nat → List (Gate inBits) → List Nat → List (Gate inBits) × List Nat
  | [], cur, dp => (cur, dp)
  | w :: ws, cur, dp =>
    let (cur1, dp1) := emitMajStepAux w dp tWire fWire cur t
    emitMajLayers t tWire fWire ws cur1 dp1

/-- Exact `O(t^2)`-size fan-in-2 majority circuit on `t` input bits computing `majBool`. -/
def Circuit.majCore (t : Nat) : Circuit t :=
  let (gs0, inWs) := emitInputWires t
  let (gs1, tWire) := addGate gs0 (.const true)
  let (gs2, fWire) := addGate gs1 (.const false)
  let dp0 := tWire :: List.replicate t fWire
  let (gs3, dpF) := emitMajLayers t tWire fWire inWs gs2 dp0
  ⟨gs3, [dpF.getD (t / 2 + 1) fWire]⟩

/-- Exact well-formedness, size `≤ t + 2 + 2 * t * t`, and `majBool` evaluation of `Circuit.majCore`. -/
theorem Circuit.majCore_spec (t : Nat) :
    (Circuit.majCore t).WellFormed ∧
    (Circuit.majCore t).size ≤ t + 2 + 2 * t * t ∧
    ∀ x : BinVec t, (Circuit.majCore t).eval x = majBool x := by
  have hStep : ∀ (inW tWire fWire : Nat) (dp : List Nat) (cur : List (Gate t)) (k : Nat),
      GatesWellFormed 0 cur → inW < cur.length → tWire < cur.length → fWire < cur.length →
      (∀ w ∈ dp, w < cur.length) →
      let r := emitMajStepAux inW dp tWire fWire cur k
      (∃ ext, r.1 = cur ++ ext) ∧ GatesWellFormed 0 r.1 ∧ r.1.length = cur.length + 2 * k ∧
      r.2.length = k + 1 ∧ (∀ w ∈ r.2, w < r.1.length) ∧
      ∀ (x : BinVec t) (cnt : Nat),
        (evalGatesAux x [] cur).getD tWire false = true →
        (evalGatesAux x [] cur).getD fWire false = false →
        (∀ j, j ≤ k → (evalGatesAux x [] cur).getD (dp.getD j fWire) false = decide (j ≤ cnt)) →
        ∀ j, j ≤ k →
          (evalGatesAux x [] r.1).getD (r.2.getD j fWire) false =
            decide (j ≤ cnt + if (evalGatesAux x [] cur).getD inW false then 1 else 0) := by
    intro inW tWire fWire dp cur k hwfC hin ht hf hbdp
    have hgetLt : ∀ j, dp.getD j fWire < cur.length := fun j => by
      by_cases hj : j < dp.length
      · rw [kw98_getD_lt _ _ hj]; exact hbdp _ (List.getElem_mem hj)
      · rw [kw98_getD_ge _ _ (Nat.le_of_not_lt hj)]; exact hf
    induction k with
    | zero =>
      refine ⟨⟨[], by simp [emitMajStepAux]⟩, hwfC, by simp [emitMajStepAux], rfl,
        (fun w hw => by rcases List.mem_singleton.mp hw with rfl; exact ht),
        fun x cnt htv _ _ j hj => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [emitMajStepAux, List.getD_cons_zero, Nat.zero_le, decide_true]
      exact htv
    | succ k ih =>
      obtain ⟨⟨ext, hext⟩, hwf1, hlen1, hrLen1, hrb1, hval1⟩ := ih
      set r1 := emitMajStepAux inW dp tWire fWire cur k
      have hin1 : inW < r1.1.length := by rw [hext]; exact Nat.lt_of_lt_of_le hin (by simp)
      have hdpk : dp.getD k fWire < r1.1.length := by rw [hext]; exact Nat.lt_of_lt_of_le (hgetLt k) (by simp)
      have hdpk1 : dp.getD (k + 1) fWire < r1.1.length := by
        rw [hext]; exact Nat.lt_of_lt_of_le (hgetLt (k + 1)) (by simp)
      have hwf2 : GatesWellFormed 0 (r1.1 ++ [Gate.and inW (dp.getD k fWire)]) :=
        gatesWellFormed_snoc hwf1 ⟨hin1, hdpk⟩
      have hwf3 : GatesWellFormed 0
          (r1.1 ++ [Gate.and inW (dp.getD k fWire)] ++ [Gate.or (dp.getD (k + 1) fWire) r1.1.length]) :=
        gatesWellFormed_snoc hwf2 ⟨Nat.lt_of_lt_of_le hdpk1 (by simp), by simp⟩
      refine ⟨⟨ext ++ [Gate.and inW (dp.getD k fWire), Gate.or (dp.getD (k + 1) fWire) r1.1.length], by
          simp only [emitMajStepAux, addGate]
          change r1.1 ++ [Gate.and inW (dp.getD k fWire)] ++ [Gate.or (dp.getD (k + 1) fWire) r1.1.length] = _
          rw [hext]; simp [List.append_assoc]⟩,
        hwf3, by
          simp only [emitMajStepAux, addGate]
          change (r1.1 ++ [Gate.and inW (dp.getD k fWire)] ++
            [Gate.or (dp.getD (k + 1) fWire) r1.1.length]).length = _
          simp only [List.length_append, List.length_cons, List.length_nil]; omega,
        by
          simp only [emitMajStepAux, addGate]
          change (r1.2 ++ [(r1.1 ++ [Gate.and inW (dp.getD k fWire)]).length]).length = _
          simp only [List.length_append, List.length_cons, List.length_nil, hrLen1],
        fun w hw => ?_, fun x cnt htv hfv hdp j hj => ?_⟩
      · simp only [emitMajStepAux, addGate] at hw ⊢
        change w ∈ r1.2 ++ [(r1.1 ++ [Gate.and inW (dp.getD k fWire)]).length] at hw
        change w < (r1.1 ++ [Gate.and inW (dp.getD k fWire)] ++
          [Gate.or (dp.getD (k + 1) fWire) r1.1.length]).length
        simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with hmem | rfl
        · exact Nat.lt_of_lt_of_le (hrb1 w hmem) (by simp)
        · simp
      · simp only [emitMajStepAux, addGate]
        change (evalGatesAux x [] (r1.1 ++ [Gate.and inW (dp.getD k fWire)] ++
          [Gate.or (dp.getD (k + 1) fWire) r1.1.length])).getD
            ((r1.2 ++ [(r1.1 ++ [Gate.and inW (dp.getD k fWire)]).length]).getD j fWire) false = _
        have hl1' : (r1.1 ++ [Gate.and inW (dp.getD k fWire)]).length = r1.1.length + 1 := by simp
        rw [hl1']
        by_cases hjk : j ≤ k
        · have hjLen : j < r1.2.length := by omega
          have hgetEq : (r1.2 ++ [r1.1.length + 1]).getD j fWire = r1.2.getD j fWire := by
            rw [kw98_getD_lt _ _ (by simp; omega), List.getElem_append_left hjLen,
              kw98_getD_lt _ _ hjLen]
          rw [hgetEq, show r1.1 ++ [Gate.and inW (dp.getD k fWire)] ++
              [Gate.or (dp.getD (k + 1) fWire) r1.1.length] =
              r1.1 ++ [Gate.and inW (dp.getD k fWire), Gate.or (dp.getD (k + 1) fWire) r1.1.length] by
              simp [List.append_assoc],
            evalGatesAux_append_getD_lt x r1.1 _ (by
              rw [kw98_getD_lt _ _ hjLen]; exact hrb1 _ (List.getElem_mem hjLen))]
          exact hval1 x cnt htv hfv (fun i hi => hdp i (by omega)) j hjk
        · have hjEq : j = k + 1 := by omega
          subst hjEq
          have hgetEq : (r1.2 ++ [r1.1.length + 1]).getD (k + 1) fWire = r1.1.length + 1 := by
            rw [kw98_getD_lt _ _ (by simp [hrLen1]), List.getElem_append_right (by omega)]
            simp [hrLen1]
          have hl2 : (r1.1 ++ [Gate.and inW (dp.getD k fWire)]).length = r1.1.length + 1 := by simp
          rw [hgetEq, ← hl2, evalGatesAux_snoc_last]; simp only [Gate.eval]
          rw [evalGatesAux_append_getD_lt x r1.1 _ hdpk1, hext,
            evalGatesAux_append_getD_lt x cur ext (hgetLt (k + 1)), hdp (k + 1) (le_refl _),
            ← hext, evalGatesAux_snoc_last]; simp only [Gate.eval]
          rw [hext, evalGatesAux_append_getD_lt x cur ext hin,
            evalGatesAux_append_getD_lt x cur ext (hgetLt k), hdp k (by omega)]
          cases (evalGatesAux x [] cur).getD inW false
          · simp
          · by_cases hc1 : k + 1 ≤ cnt
            · have hc0 : k ≤ cnt := by omega
              have hc2 : k + 1 ≤ cnt + 1 := by omega
              simp [hc1, hc0, hc2]
            · by_cases hc0 : k ≤ cnt
              · have hc2 : k + 1 ≤ cnt + 1 := by omega
                simp [hc1, hc0, hc2]
              · have hc2 : ¬ k + 1 ≤ cnt + 1 := by omega
                simp [hc1, hc0, hc2]
  have hLayers : ∀ (ws : List Nat) (cur : List (Gate t)) (dp : List Nat) (tWire fWire : Nat),
      GatesWellFormed 0 cur → (∀ w ∈ ws, w < cur.length) →
      tWire < cur.length → fWire < cur.length → (∀ w ∈ dp, w < cur.length) →
      let r := emitMajLayers t tWire fWire ws cur dp
      (∃ ext, r.1 = cur ++ ext) ∧ GatesWellFormed 0 r.1 ∧
      r.1.length = cur.length + 2 * ws.length * t ∧
      (∀ w ∈ r.2, w < r.1.length) ∧
      ∀ (x : BinVec t) (cnt : Nat) (bs : List Bool),
        (evalGatesAux x [] cur).getD tWire false = true →
        (evalGatesAux x [] cur).getD fWire false = false →
        WiresAgree cur x ws bs →
        (∀ j, j ≤ t → (evalGatesAux x [] cur).getD (dp.getD j fWire) false = decide (j ≤ cnt)) →
        ∀ j, j ≤ t →
          (evalGatesAux x [] r.1).getD (r.2.getD j fWire) false =
            decide (j ≤ cnt + bs.count true) := by
    intro ws
    induction ws with
    | nil =>
      intro cur dp tWire fWire hwfC _ _ _ hbdp
      refine ⟨⟨[], by simp [emitMajLayers]⟩, hwfC, by simp [emitMajLayers], hbdp,
        fun x cnt bs _ _ hag hdp j hj => ?_⟩
      cases bs with
      | nil => simpa [emitMajLayers] using hdp j hj
      | cons _ _ => exact absurd hag.1 (by simp)
    | cons w ws ih =>
      intro cur dp tWire fWire hwfC hbw ht hf hbdp
      obtain ⟨⟨e1, he1⟩, hwf1, hlen1, _, hbdp1, hval1⟩ :=
        hStep w tWire fWire dp cur t hwfC (hbw w (by simp)) ht hf hbdp
      set r1 := emitMajStepAux w dp tWire fWire cur t
      have hbw1 : ∀ u ∈ ws, u < r1.1.length := fun u hu => by
        rw [he1]; exact Nat.lt_of_lt_of_le (hbw u (by simp [hu])) (by simp)
      have ht1 : tWire < r1.1.length := by rw [he1]; exact Nat.lt_of_lt_of_le ht (by simp)
      have hf1 : fWire < r1.1.length := by rw [he1]; exact Nat.lt_of_lt_of_le hf (by simp)
      obtain ⟨⟨e2, he2⟩, hwf2, hlen2, hbdp2, hval2⟩ := ih r1.1 r1.2 tWire fWire hwf1 hbw1 ht1 hf1 hbdp1
      refine ⟨⟨e1 ++ e2, by simp only [emitMajLayers]; rw [he2, he1, List.append_assoc]⟩,
        hwf2, by
          simp only [emitMajLayers, List.length_cons]
          change (emitMajLayers t tWire fWire ws r1.1 r1.2).1.length = _
          have hmul : 2 * (ws.length + 1) * t = 2 * t + 2 * ws.length * t := by ring
          omega,
        hbdp2, fun x cnt bs htv hfv hag hdp j hj => ?_⟩
      cases bs with
      | nil => exact absurd hag.1 (by simp)
      | cons b bs =>
        have hhead : (evalGatesAux x [] cur).getD w false = b := hag.2.2 0 (Nat.zero_lt_succ _)
        have htail : WiresAgree r1.1 x ws bs := by
          rw [he1]
          exact wiresAgree_append ⟨by simpa using hag.1, fun u hu => hag.2.1 u (by simp [hu]),
            fun i hi => hag.2.2 (i + 1) (Nat.succ_lt_succ hi)⟩
        have htv1 : (evalGatesAux x [] r1.1).getD tWire false = true := by
          rw [he1, evalGatesAux_append_getD_lt x cur e1 ht, htv]
        have hfv1 : (evalGatesAux x [] r1.1).getD fWire false = false := by
          rw [he1, evalGatesAux_append_getD_lt x cur e1 hf, hfv]
        have hdp1 : ∀ i, i ≤ t →
            (evalGatesAux x [] r1.1).getD (r1.2.getD i fWire) false =
              decide (i ≤ cnt + if b then 1 else 0) := by
          intro i hi; rw [← hhead]; exact hval1 x cnt htv hfv hdp i hi
        have hFin := hval2 x (cnt + if b then 1 else 0) bs htv1 hfv1 htail hdp1 j hj
        have hCnt : cnt + (b :: bs).count true = (cnt + if b then 1 else 0) + bs.count true := by
          cases b
          · simp
          · simp; omega
        rw [hCnt]
        exact hFin
  obtain ⟨hwf0, hlen0, hb0, hag0⟩ := emitInputWires_spec t
  set r0 := emitInputWires t
  let gs1 : List (Gate t) := r0.1 ++ [Gate.const true]
  let gs2 : List (Gate t) := gs1 ++ [Gate.const false]
  let tWire := r0.1.length
  let fWire := gs1.length
  have hwf1 : GatesWellFormed 0 gs1 := gatesWellFormed_snoc hwf0 trivial
  have hwf2 : GatesWellFormed 0 gs2 := gatesWellFormed_snoc hwf1 trivial
  have hb2 : ∀ w ∈ r0.2, w < gs2.length := fun w hw => by
    have := hb0 w hw; simp [gs2, gs1]; omega
  have ht2 : tWire < gs2.length := by simp [gs2, gs1, tWire]
  have hf2 : fWire < gs2.length := by simp [gs2, fWire]
  have hbdp0 : ∀ w ∈ tWire :: List.replicate t fWire, w < gs2.length := fun w hw => by
    rcases List.mem_cons.mp hw with rfl | hmem
    · exact ht2
    · rw [List.eq_of_mem_replicate hmem]; exact hf2
  obtain ⟨⟨ext, hext⟩, hwfF, hlenF, hbdpF, hvalF⟩ :=
    hLayers r0.2 gs2 (tWire :: List.replicate t fWire) tWire fWire hwf2 hb2 ht2 hf2 hbdp0
  refine ⟨⟨hwfF, fun o ho => ?_⟩, ?_, fun x => ?_⟩
  · simp only [Circuit.majCore, addGate, List.mem_singleton] at ho
    subst ho
    change (emitMajLayers t tWire fWire r0.2 gs2 (tWire :: List.replicate t fWire)).2.getD (t / 2 + 1) fWire <
      (emitMajLayers t tWire fWire r0.2 gs2 (tWire :: List.replicate t fWire)).1.length
    by_cases hlt : t / 2 + 1 < (emitMajLayers t tWire fWire r0.2 gs2 (tWire :: List.replicate t fWire)).2.length
    · rw [kw98_getD_lt _ _ hlt]; exact hbdpF _ (List.getElem_mem hlt)
    · rw [kw98_getD_ge _ _ (Nat.le_of_not_lt hlt)]
      rw [hext]; exact Nat.lt_of_lt_of_le hf2 (by simp)
  · simp only [Circuit.majCore, addGate, Circuit.size]
    have hl2 : gs2.length = t + 2 := by simp [gs2, gs1, hlen0]
    have hr0Len : r0.2.length = t := by simp [r0, emitInputWires]
    change (emitMajLayers t tWire fWire r0.2 gs2 (tWire :: List.replicate t fWire)).1.length ≤ _
    rw [hlenF, hl2, hr0Len]
  · have htv : (evalGatesAux x [] gs2).getD tWire false = true := by
      rw [evalGatesAux_append_getD_lt x gs1 [Gate.const false] (by simp [gs1, tWire]),
        evalGatesAux_snoc_last]; rfl
    have hfv : (evalGatesAux x [] gs2).getD fWire false = false := by
      rw [evalGatesAux_snoc_last]; rfl
    have hag2 : WiresAgree gs2 x r0.2 (List.ofFn x) := by
      simp only [gs2, gs1, List.append_assoc]
      exact wiresAgree_append (hag0 x)
    have hdp0 : ∀ j, j ≤ t →
        (evalGatesAux x [] gs2).getD ((tWire :: List.replicate t fWire).getD j fWire) false =
          decide (j ≤ 0) := by
      intro j _
      cases j with
      | zero =>
        simp only [List.getD_cons_zero, Nat.zero_le, decide_true]; exact htv
      | succ j =>
        simp only [List.getD_cons_succ]
        have hfalse : decide (j + 1 ≤ 0) = false := by simp
        rw [hfalse]
        by_cases hj : j < t
        · rw [kw98_getD_lt (List.replicate t fWire) fWire (by simp [hj]), List.getElem_replicate]
          exact hfv
        · rw [kw98_getD_ge (List.replicate t fWire) fWire (by simp; omega)]
          exact hfv
    by_cases ht0 : t = 0
    · subst ht0
      simp only [Circuit.majCore, addGate, Circuit.eval, Circuit.evalVec, Circuit.evalWires,
        majBool, List.map_cons, List.map_nil, List.headD_cons]
      change (evalGatesAux x [] gs2).getD ((tWire :: List.replicate 0 fWire).getD 1 fWire) false = _
      rw [kw98_getD_ge (tWire :: List.replicate 0 fWire) fWire (by simp), hfv]
      simp
    · have hHalf : t / 2 + 1 ≤ t := by omega
      have hRes := hvalF x 0 (List.ofFn x) htv hfv hag2 hdp0 (t / 2 + 1) hHalf
      have hCountGen : ∀ (k : Nat) (y : Fin k → Bool),
          (List.ofFn y).count true = (Finset.univ.filter fun i : Fin k => y i = true).card := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ihk =>
          intro y
          rw [List.ofFn_succ, List.count_cons, ihk (fun i => y i.succ)]
          let S := Finset.univ.filter fun i : Fin (k + 1) => y i = true
          let S1 := Finset.univ.filter fun i : Fin k => y i.succ = true
          have hMap : S.erase 0 = S1.map ⟨Fin.succ, Fin.succ_injective k⟩ := by
            ext i
            simp only [S, S1, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_map, Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨hne, hy⟩
              refine ⟨i.pred hne, ?_, Fin.succ_pred i hne⟩
              simpa [Fin.succ_pred i hne] using hy
            · rintro ⟨j, hj, rfl⟩
              exact ⟨Fin.succ_ne_zero j, hj⟩
          have hCard : (S.erase 0).card = S1.card := by rw [hMap, Finset.card_map]
          cases hy0 : y 0
          · have h0 : (0 : Fin (k + 1)) ∉ S := by simp [S, hy0]
            rw [Finset.erase_eq_of_notMem h0] at hCard
            simp [S, S1, hCard]
          · have h0 : (0 : Fin (k + 1)) ∈ S := by simp [S, hy0]
            have h1 := Finset.card_erase_add_one h0
            rw [hCard] at h1
            simp only [beq_self_eq_true, ↓reduceIte, S, S1] at h1 ⊢
            omega
      have hDec : decide (t / 2 + 1 ≤ 0 + (List.ofFn x).count true) = majBool x := by
        rw [Nat.zero_add, hCountGen t x, majBool]
        exact decide_eq_decide.mpr (by omega)
      simp only [Circuit.majCore, addGate, Circuit.eval, Circuit.evalVec, Circuit.evalWires,
        List.map_cons, List.map_nil, List.headD_cons]
      change (evalGatesAux x [] (emitMajLayers t tWire fWire r0.2 gs2
        (tWire :: List.replicate t fWire)).1).getD
        ((emitMajLayers t tWire fWire r0.2 gs2 (tWire :: List.replicate t fWire)).2.getD (t / 2 + 1) fWire)
        false = _
      rw [hRes, hDec]

/-- Majority-vote fan-in-2 circuit over a list `cs` of circuits on `n` inputs. -/
def Circuit.maj {n : Nat} (cs : List (Circuit n)) : Circuit n :=
  (Circuit.stack cs).compose (Circuit.majCore cs.length)

/-- Exact well-formedness, size bound, and `majBool` evaluation of `Circuit.maj`. -/
theorem Circuit.maj_spec {n : Nat} (cs : List (Circuit n))
    (hwf : ∀ c ∈ cs, c.WellFormed) :
    (Circuit.maj cs).WellFormed ∧
    (Circuit.maj cs).size ≤
      (cs.map (fun c => c.size + 1)).sum + 3 + cs.length + 2 * cs.length * cs.length ∧
    ∀ x : BinVec n,
      (Circuit.maj cs).eval x = majBool (fun i : Fin cs.length => (cs[i.1]'i.2).eval x) := by
  obtain ⟨hwfS, hszS, hevS⟩ := Circuit.stack_spec cs hwf
  obtain ⟨hwfM, hszM, hevM⟩ := Circuit.majCore_spec cs.length
  obtain ⟨hwfC, hszC, _⟩ := Circuit.compose_spec (Circuit.stack cs) (Circuit.majCore cs.length) hwfS hwfM
  refine ⟨hwfC, by simp only [Circuit.maj]; omega, fun x => ?_⟩
  rw [Circuit.maj, Circuit.compose_eval _ _ hwfS hwfM x, hevM]
  congr 1
  ext i
  rw [hevS x, kw98_getD_lt _ _ (by simp [i.2])]
  simp

end PNP.KW98


