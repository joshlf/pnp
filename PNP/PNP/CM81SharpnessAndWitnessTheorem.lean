/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CM81SubrecursiveLatticeAndPairsCore

/-!
# Chew–Machtey (1981): Sharpness Contrasts & Kernel-Checked Executable Witnesses

This module establishes the three sharpness boundaries for the Chew–Machtey (1981) looking-back
delayed diagonalization construction (`PNP.CM81SubrecursiveLatticeAndPairsCore`) together with
concrete kernel-checked `decide` witnesses over the exact `WordTrans` / `WordProg` / `cm81LBRun`
operational semantics:

1. **Sharpness Contrast 1 — `P`-Collapse Obstruction (`cm81_sharpness_p_collapse_obstruction`):**
   If `A ∈ InP`, every language `D ≤_T^p A` collapses into `InP`, so no non-`InP` language, no
   `≤_T^p`-incomparable pair, and no non-`InP` minimal pair can exist below `A`. Thus `A ∉ InP`
   is strictly necessary in Flagship Theorems 1 and 2.
2. **Sharpness Contrast 2 — Look-Back Budget & Schedule Boundaries:**
   - **Unbounded Look-Back (`EXP` Escape, `cm81_sharpness_unbounded_lookback_exp_escape`):**
     Dropping the polynomial step-bounded look-back horizon (`O(|x|^2)`) to allow exponential
     budget `2^|x|` yields a gate (`expDiagLang`) in `InE \ InP` whose intersection with even
     the trivial `InP` language `fun _ => true` escapes `InP(fun _ => true)`, breaking the
     closure `A ∩ G ∈ InP(A)` guaranteed by `cm81SliceLang_polyTuringRed`.
   - **Over-Fast Stage Advancement Failure (`cm81_sharpness_overfast_schedule_failure`):**
     Advancing stages on every length (`stage(n) = n`, dwell width `1`) fails on concrete
     `InE \ InP` languages: (a) any finite stage interval `[0, L₁)` is matched identically by a
     finite-table `InP` machine, and (b) alternating length-parity slices `fastSlice₀, fastSlice₁`
     of the explicit `InE \ InP` language `mod2PadDiagLang` are `≤_m^p`-comparable
     (`PolyManyOneRed fastSlice₀ fastSlice₁`) and fail both incomparability and minimal-pair
     collapse!
3. **Sharpness Contrast 3 — `≤_m^p` vs `≤_T^p` Minimal Pair Boundary
   (`cm81_sharpness_manyOne_vs_turing_minimal_pair`):**
   Exhibits the tower-staged `InE \ InP` language `towerDiagLang` and its complement
   `complLang towerDiagLang`:
   - `(towerDiagLang, complLang towerDiagLang)` IS a **`≤_m^p`-minimal pair** (every common
     `≤_m^p`-lower bound collapses into `InP` via `WordProg.towerMinPairP`),
   - YET `(towerDiagLang, complLang towerDiagLang)` is **NOT a `≤_T^p`-minimal pair** (in fact
     `towerDiagLang ≤_T^p complLang towerDiagLang` via `.notP .querySelf`, while
     `towerDiagLang ∉ InP`).
4. **Kernel-Checked Executable `decide` Witnesses (`cm81_concrete_decide_witnesses`):**
   Six executable `decide` theorems verifying concrete `WordTrans` / `WordProg` evaluation,
   codec round-trips, `cm81LBRun` stage transitions, `DyadicElem` lattice evaluation, and
   `towerStage` bracketing.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CM81

/-! ## Section 1: Sharpness Contrast 1 — `P`-Collapse Obstruction -/

/-- **Sharpness Contrast 1 (`P`-Collapse Obstruction):**
Whenever `A ∈ InP`, every language `D ≤_T^p A` collapses into `InP`. Consequently:
1. No language `D ≤_T^p A` can lie outside `InP`;
2. Every two languages `D₀, D₁ ≤_T^p A` are mutually `≤_T^p`-reducible (no incomparable pairs);
3. No non-`InP` minimal pair can exist below `A`. -/
theorem cm81_sharpness_p_collapse_obstruction {A : Lang} (hA : InP A) :
    (∀ D : Lang, PolyTuringRed D A → InP D) ∧
    (¬ ∃ D₀ D₁ : Lang, PolyTuringRed D₀ A ∧ PolyTuringRed D₁ A ∧
      ¬ PolyTuringRed D₀ D₁) ∧
    (¬ ∃ D₀ D₁ : Lang, PolyTuringRed D₀ A ∧ PolyTuringRed D₁ A ∧
      ¬ InP D₀ ∧ ¬ InP D₁ ∧
      (∀ E : Lang, PolyTuringRed E D₀ → PolyTuringRed E D₁ → InP E)) := by
  refine ⟨fun D hDA => inP_of_polyTuringRed hDA hA, ?_, ?_⟩
  · rintro ⟨D₀, D₁, h0A, _, hnot⟩
    exact hnot (inP_imp_polyTuringRed (inP_of_polyTuringRed h0A hA) D₁)
  · rintro ⟨D₀, _, h0A, _, h0notP, _, _⟩
    exact h0notP (inP_of_polyTuringRed h0A hA)

/-! ## Section 2: Sharpness Contrast 2 — Look-Back Budget & Schedule Boundaries -/

/-- **Sharpness Contrast 2a (Unbounded Look-Back / `EXP` Escape):**
Replacing the polynomial step-bounded look-back gate `cm81GateLang progA spec ∈ InP` with an
exponential-budget diagonalizing gate `expDiagLang ∈ InE \ InP` breaks the fundamental closure
property `A ∩ G ∈ InP(A)`: even for the trivial `InP` language `A = fun _ => true`,
`interLang A expDiagLang = expDiagLang` escapes `InP(A)` while lying in `InE \ InP`. -/
theorem cm81_sharpness_unbounded_lookback_exp_escape :
    let trivialA : Lang := fun _ => true
    InP trivialA ∧
    InE expDiagLang ∧
    ¬ InP expDiagLang ∧
    interLang trivialA expDiagLang = expDiagLang ∧
    ¬ PolyTuringRed (interLang trivialA expDiagLang) trivialA ∧
    (∀ progA : WordProg, ∀ spec : ChannelSpec,
      InP (cm81GateLang progA spec) ∧
      PolyTuringRed (cm81SliceLang trivialA progA spec) trivialA) := by
  refine ⟨inP_const true, expDiagLang_inE, expDiagLang_not_inP, ?_, ?_, ?_⟩
  · funext x; simp [interLang]
  · intro hred
    have heq : interLang (fun _ => true) expDiagLang = expDiagLang := by
      funext x; simp [interLang]
    rw [heq] at hred
    exact expDiagLang_not_inP (inP_of_polyTuringRed hred (inP_const true))
  · intro progA spec
    exact ⟨cm81GateLang_inP progA spec, cm81SliceLang_polyTuringRed _ progA spec⟩

/-- Concrete `InE \ InP` language `mod2PadDiagLang` duplicating `expDiagLang` across adjacent
even/odd lengths (`|x|` even uses `unpairWord x`, `|x|` odd strips 1 bit first). -/
def mod2PadDiagLang (x : Word) : Bool :=
  if x.length % 2 == 0 then expDiagLang (unpairWord x).1
  else expDiagLang (unpairWord (x.drop 1)).1

/-- Even-length slice of `mod2PadDiagLang` under the over-fast schedule `stage(n) = n`. -/
def fastMod2Slice0 (x : Word) : Bool :=
  interLang mod2PadDiagLang (fun w => w.length % 2 == 0) x

/-- Odd-length slice of `mod2PadDiagLang` under the over-fast schedule `stage(n) = n`. -/
def fastMod2Slice1 (x : Word) : Bool :=
  interLang mod2PadDiagLang (fun w => w.length % 2 == 1) x

/-- `mod2PadDiagLang` belongs to `InE` via `WordProg.expDiagP` and `WordTrans.projLeftT`. -/
theorem mod2PadDiagLang_inE : InE mod2PadDiagLang := by
  let p0 : WordProg := .precompT .projLeftT .expDiagP
  let p1 : WordProg := .precompT (.compT .projLeftT (.tailT .idT)) .expDiagP
  let pAll : WordProg := .iteP .lenEvenP p0 p1
  refine ⟨pAll, 5, ⟨trivial, trivial, trivial⟩, fun x => ?_⟩
  have h1 : x.length < 2 ^ x.length := Nat.lt_two_pow_self
  have hpos : 1 ≤ 2 ^ x.length := Nat.one_le_two_pow
  have hlen : evalWP .lenEvenP emptyOracle x (x.length + 1) =
      some (x.length % 2 == 0, x.length + 1) := by
    simp [evalWP, evalWPWith]
  have hbound : 2 ^ x.length + 8 * x.length + 20 ≤ 2 ^ (5 * (x.length + 1)) := by
    have hpow : 2 ^ (x.length + 5) ≤ 2 ^ (5 * (x.length + 1)) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h32 : 2 ^ (x.length + 5) = 32 * 2 ^ x.length := by
      rw [Nat.pow_add]; ring
    omega
  cases hev : (x.length % 2 == 0) with
  | true =>
    let y := (unpairWord x).1
    have hyl : y.length ≤ x.length := unpairWord_fst_length_le x
    have hpy : 2 ^ y.length ≤ 2 ^ x.length := Nat.pow_le_pow_right (by omega) hyl
    have hproj : evalTrans .projLeftT x (x.length + 1) = some (y, x.length + 1) := by
      simp [evalTrans, y]
    let cE := 2 ^ y.length + y.length + 2
    have hexp : evalWP .expDiagP emptyOracle y cE = some (expDiagLang y, cE) := by
      rw [show cE = (2 ^ y.length + y.length + 1) + 1 by rfl]
      simp only [evalWP, evalWPWith, expDiagLang, cE]
      split_ifs <;> first | rfl | omega
    have hp0 : evalWP p0 emptyOracle x ((x.length + 1) + cE + 1) =
        some (expDiagLang y, 1 + (x.length + 1) + cE) := by
      simp only [evalWP, evalWPWith, p0]
      rw [evalTrans_mono hproj (Nat.le_add_right _ _)]; dsimp only
      rw [Nat.add_sub_cancel_left]
      exact congrArg (fun r => match r with
        | some (vq, uq) => some (vq, 1 + (x.length + 1) + uq)
        | none => none) hexp
    have hmod : mod2PadDiagLang x = expDiagLang y := by
      unfold mod2PadDiagLang; simp [hev, y]
    rw [hmod]
    let B := (x.length + 1) + ((x.length + 1) + cE + 1) + 1
    refine ⟨1 + (x.length + 1) + (1 + (x.length + 1) + cE), evalWP_mono (b₁ := B) ?_ (by
      dsimp [B, cE]; omega)⟩
    simp only [evalWP, evalWPWith, pAll, B]
    rw [evalWPWith_mono hlen (Nat.le_add_right _ _), hev]
    simp only [↓reduceIte, Nat.add_sub_cancel_left]
    exact congrArg (fun r => match r with
      | some (vq, uq) => some (vq, 1 + (x.length + 1) + uq)
      | none => none) hp0
  | false =>
    let x1 := x.tail
    have hx1_eq : x1 = x.drop 1 := by cases x <;> rfl
    have hx1_le : x1.length ≤ x.length := by rw [hx1_eq]; simp
    let y := (unpairWord x1).1
    have hyl : y.length ≤ x.length := le_trans (unpairWord_fst_length_le x1) hx1_le
    have hpy : 2 ^ y.length ≤ 2 ^ x.length := Nat.pow_le_pow_right (by omega) hyl
    have hid : evalTrans .idT x (x.length + 1) = some (x, x.length + 1) := by simp [evalTrans]
    have htail : evalTrans (.tailT .idT) x (x.length + 2) = some (x1, x.length + 2) := by
      rw [show x.length + 2 = (x.length + 1) + 1 by omega]
      simp only [evalTrans, hid, x1]
    have hproj : evalTrans .projLeftT x1 (x1.length + 1) = some (y, x1.length + 1) := by
      simp [evalTrans, y]
    let uT := 1 + (x.length + 2) + (x1.length + 1)
    have hcomp : evalTrans (.compT .projLeftT (.tailT .idT)) x uT = some (y, uT) := by
      rw [show uT = ((x.length + 2) + (x1.length + 1)) + 1 by dsimp [uT]; omega]
      simp only [evalTrans]
      rw [evalTrans_mono htail (Nat.le_add_right _ _)]; dsimp only
      rw [Nat.add_sub_cancel_left, hproj]
      exact congrArg some (Prod.ext rfl (by dsimp [uT]; omega))
    let cE := 2 ^ y.length + y.length + 2
    have hexp : evalWP .expDiagP emptyOracle y cE = some (expDiagLang y, cE) := by
      rw [show cE = (2 ^ y.length + y.length + 1) + 1 by rfl]
      simp only [evalWP, evalWPWith, expDiagLang, cE]
      split_ifs <;> first | rfl | omega
    have hp1 : evalWP p1 emptyOracle x (uT + cE + 1) = some (expDiagLang y, 1 + uT + cE) := by
      simp only [evalWP, evalWPWith, p1]
      rw [evalTrans_mono hcomp (Nat.le_add_right _ _)]; dsimp only
      rw [Nat.add_sub_cancel_left]
      exact congrArg (fun r => match r with
        | some (vq, uq) => some (vq, 1 + uT + uq)
        | none => none) hexp
    have hmod : mod2PadDiagLang x = expDiagLang y := by
      unfold mod2PadDiagLang; simp [hev, y, hx1_eq]
    rw [hmod]
    let B := (x.length + 1) + (uT + cE + 1) + 1
    refine ⟨1 + (x.length + 1) + (1 + uT + cE), evalWP_mono (b₁ := B) ?_ (by
      dsimp [B, uT, cE]; omega)⟩
    simp only [evalWP, evalWPWith, pAll, B]
    rw [evalWPWith_mono hlen (Nat.le_add_right _ _), hev]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]
    exact congrArg (fun r => match r with
      | some (vq, uq) => some (vq, 1 + (x.length + 1) + uq)
      | none => none) hp1

/-- `expDiagLang` reduces via `≤_m^p` to `fastMod2Slice0` (via `w ↦ pairWord w []`). -/
theorem expDiagLang_polyManyOneRed_fastMod2Slice0 :
    PolyManyOneRed expDiagLang fastMod2Slice0 := by
  refine ⟨fun w => pairWord w [], ⟨.pairT .idT (.constT []), 6, 1, fun w => ?_⟩, fun w => ?_⟩
  · have hid : evalTrans .idT w (w.length + 1) = some (w, w.length + 1) := by simp [evalTrans]
    have hnil : evalTrans (.constT []) w 1 = some ([], 1) := by simp [evalTrans]
    let u := 1 + (w.length + 1) + 1 + (pairWord w []).length
    have heq : evalTrans (.pairT .idT (.constT [])) w u = some (pairWord w [], u) := by
      rw [show u = ((w.length + 1) + 1 + (pairWord w []).length) + 1 by dsimp [u]; omega]
      simp only [evalTrans]
      rw [evalTrans_mono hid (by omega)]; dsimp only
      rw [evalTrans_mono hnil (by omega)]; dsimp only
      simp only [show 1 + (w.length + 1) + 1 + (pairWord w []).length ≤
        w.length + 1 + 1 + (pairWord w []).length + 1 by omega, ↓reduceIte]
      exact congrArg some (Prod.ext rfl (by dsimp [u]; omega))
    have hle : u ≤ 6 * (w.length + 1) ^ 1 := by
      dsimp [u]; simp [pairWord_length]; omega
    exact ⟨u, evalTrans_mono heq hle⟩
  · unfold fastMod2Slice0 interLang mod2PadDiagLang
    have hlen : (pairWord w []).length % 2 = 0 := by simp [pairWord_length]
    simp [hlen, unpairWord_pairWord]

/-- `fastMod2Slice0 ≤_m^p fastMod2Slice1` via single-bit prefix padding `x ↦ false :: x`. -/
theorem fastMod2Slice0_polyManyOneRed_fastMod2Slice1 :
    PolyManyOneRed fastMod2Slice0 fastMod2Slice1 := by
  refine ⟨fun x => false :: x, ⟨.consT false .idT, 3, 1, fun x => ?_⟩, fun x => ?_⟩
  · have heq : evalTrans (.consT false .idT) x (x.length + 2) =
        some (false :: x, x.length + 2) := by
      rw [show x.length + 2 = (x.length + 1) + 1 by omega]
      simp [evalTrans]
    exact ⟨x.length + 2, evalTrans_mono heq (by simp; omega)⟩
  · unfold fastMod2Slice0 fastMod2Slice1 interLang mod2PadDiagLang
    simp only [List.length_cons, List.drop_succ_cons, List.drop_zero]
    rcases Nat.mod_two_eq_zero_or_one x.length with h0 | h1
    · have h0' : (x.length + 1) % 2 = 1 := by omega
      simp [h0, h0']
    · have h1' : (x.length + 1) % 2 = 0 := by omega
      simp [h1, h1']

/-- **Sharpness Contrast 2b (Over-Fast Stage Advancement Failure):**
1. **Finite-Window Diagonalization Failure:** For any schedule whose stage `s` finishes before
   length `L₁`, the finite-table `InP` language `fun x => if x.length < L₁ then A x else false`
   lies in `InP` and agrees identically with `A` on every length `< L₁`, so no disagreement
   witness against that `InP` machine exists in stage `s`.
2. **Fast Linear Schedule (`stage(n) = n`) Collapse:** On the explicit `InE \ InP` language
   `mod2PadDiagLang`, splitting by `stage(n) % 2` (`fastMod2Slice0`, `fastMod2Slice1`) fails
   both `≤_T^p`-incomparability AND minimal-pair collapse (`fastMod2Slice0 ≤_T^p fastMod2Slice1`
   and `¬ InP fastMod2Slice0`). -/
theorem cm81_sharpness_overfast_schedule_failure :
    -- (1) Any finite stage window `[0, L₁)` is matched identically by a concrete `InP` language:
    (∀ (A : Lang) (L₁ : ℕ),
      ∃ B : Lang, InP B ∧ ∀ x : Word, x.length < L₁ → B x = A x) ∧
    -- (2) Concrete `InE \ InP` failure of the over-fast `stage(n) = n` alternating schedule:
    (InE mod2PadDiagLang ∧ ¬ InP mod2PadDiagLang ∧
      ¬ InP fastMod2Slice0 ∧
      PolyManyOneRed fastMod2Slice0 fastMod2Slice1 ∧
      PolyTuringRed fastMod2Slice0 fastMod2Slice1 ∧
      ¬ (∀ E : Lang, PolyTuringRed E fastMod2Slice0 → PolyTuringRed E fastMod2Slice1 → InP E)) := by
  have hnotP0 : ¬ InP fastMod2Slice0 := fun h0 =>
    expDiagLang_not_inP (inP_of_polyManyOneRed expDiagLang_polyManyOneRed_fastMod2Slice0 h0)
  have hnotPA : ¬ InP mod2PadDiagLang := fun hA =>
    hnotP0 (inP_inter hA ⟨.lenEvenP, 2, 1, trivial, fun x =>
      ⟨x.length + 1, evalWP_mono (b₁ := x.length + 1) (by simp [evalWP, evalWPWith])
        (by rw [Nat.pow_one]; omega)⟩⟩)
  refine ⟨?_, mod2PadDiagLang_inE, hnotPA, hnotP0,
    fastMod2Slice0_polyManyOneRed_fastMod2Slice1,
    polyManyOneRed_imp_polyTuringRed fastMod2Slice0_polyManyOneRed_fastMod2Slice1,
    fun hMin => hnotP0 (hMin fastMod2Slice0 (polyTuringRed_refl _)
      (polyManyOneRed_imp_polyTuringRed fastMod2Slice0_polyManyOneRed_fastMod2Slice1))⟩
  · intro A L₁
    refine ⟨fun x => if x.length < L₁ then A x else false, ?_, fun x hx => by
      simp [hx]⟩
    exact inP_of_finite_diff (inP_const false) ⟨L₁, fun x hx => by
      simp [show ¬(x.length < L₁) by omega]⟩

/-! ## Section 3: Sharpness Contrast 3 — `≤_m^p` vs `≤_T^p` Minimal Pair Boundary -/

/-- Tower-staged `InE \ InP` diagonalizer language `towerDiagLang`: depends only on
`towerStage x.length`, diagonalizing against every polynomial-time machine `(e, c, k)` at
length `tower (pair3 e c k)`. -/
def towerDiagLang (x : Word) : Bool :=
  let s := towerStage x.length
  let u3 := unpair3 s
  let ts := tower s
  !((evalWP (decodeProg u3.1) emptyOracle (List.replicate ts false)
    (u3.2.1 * (ts + 1) ^ u3.2.2)).map Prod.fst).getD false

/-- `towerDiagLang` depends strictly on `towerStage x.length`. -/
theorem towerDiagLang_eq_of_towerStage_eq {x y : Word}
    (h : towerStage x.length = towerStage y.length) :
    towerDiagLang x = towerDiagLang y := by
  unfold towerDiagLang; rw [h]

/-- `towerDiagLang` belongs to `InE` via `WordProg.towerDiagP`. -/
theorem towerDiagLang_inE : InE towerDiagLang := by
  refine ⟨.towerDiagP, 4, trivial, fun x => ?_⟩
  let cost := 2 ^ x.length + x.length + 4
  have hcost_le : cost ≤ 2 ^ (4 * (x.length + 1)) := by
    have h1 : x.length < 2 ^ x.length := Nat.lt_two_pow_self
    have h2 : 1 ≤ 2 ^ x.length := Nat.one_le_two_pow
    have h3 : 2 ^ (x.length + 3) ≤ 2 ^ (4 * (x.length + 1)) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h8 : 2 ^ (x.length + 3) = 8 * 2 ^ x.length := by rw [Nat.pow_add]; ring
    dsimp [cost]; omega
  refine ⟨cost, evalWP_mono (b₁ := cost) ?_ hcost_le⟩
  rw [show cost = (2 ^ x.length + x.length + 3) + 1 by rfl]
  simp only [evalWP, evalWPWith, towerDiagLang, cost]
  split_ifs <;> first | rfl | omega

/-- Unconditional separation: `towerDiagLang ∉ InP`. -/
theorem towerDiagLang_not_inP : ¬ InP towerDiagLang := by
  rintro ⟨p, c, k, _, hp⟩
  let s := pair3 (encodeProg p) c k
  let x : Word := List.replicate (tower s) false
  have hxlen : x.length = tower s := List.length_replicate
  rcases hp x with ⟨u, hu⟩
  have hdiag : towerDiagLang x = !towerDiagLang x := by
    have h1 : towerDiagLang x =
        !((evalWP p emptyOracle x (c * (x.length + 1) ^ k)).map Prod.fst).getD false := by
      unfold towerDiagLang; dsimp only
      rw [hxlen, towerStage_tower]
      simp only [s, unpair3_pair3, decodeProg_encodeProg]
      rfl
    rw [hu] at h1
    exact h1
  cases h : towerDiagLang x <;> simp [h] at hdiag

/-- `(towerDiagLang, complLang towerDiagLang)` is a **`≤_m^p`-minimal pair**: any language `E`
with both `PolyManyOneRed E towerDiagLang` and `PolyManyOneRed E (complLang towerDiagLang)`
lies in `InP` (decided by `WordProg.towerMinPairP t₀ t₁`). -/
theorem towerDiagLang_compl_manyOne_minimal_pair {E : Lang}
    (h0 : PolyManyOneRed E towerDiagLang)
    (h1 : PolyManyOneRed E (complLang towerDiagLang)) :
    InP E := by
  rcases h0 with ⟨f₀, ⟨t₀, c₀, k₀, ht₀⟩, hred₀⟩
  rcases h1 with ⟨f₁, ⟨t₁, c₁, k₁, ht₁⟩, hred₁⟩
  let K := max k₀ k₁
  refine ⟨.towerMinPairP t₀ t₁, 2 * c₀ + 2 * c₁ + 8, K, trivial, fun x => ?_⟩
  rcases ht₀ x with ⟨u₀, hu₀⟩
  rcases ht₁ x with ⟨u₁, hu₁⟩
  have hb0 := evalTrans_bounds hu₀
  have hb1 := evalTrans_bounds hu₁
  have hk0 : (x.length + 1) ^ k₀ ≤ (x.length + 1) ^ K :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
  have hk1 : (x.length + 1) ^ k₁ ≤ (x.length + 1) ^ K :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
  have hpos : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow _ _ (Nat.succ_pos _)
  let s₀ := towerStage (f₀ x).length
  let s₁ := towerStage (f₁ x).length
  have hne : s₀ ≠ s₁ := by
    intro heq
    have htd := towerDiagLang_eq_of_towerStage_eq heq
    have hE0 := hred₀ x
    have hE1 := hred₁ x
    unfold complLang at hE1
    rw [htd] at hE0
    cases h : towerDiagLang (f₁ x) <;> simp_all
  rcases Nat.lt_or_gt_of_ne hne with hlt0 | hlt1
  · let cost := 1 + u₀ + u₁ + (f₁ x).length + 2
    have hcost_le : cost ≤ (2 * c₀ + 2 * c₁ + 8) * (x.length + 1) ^ K := by
      dsimp [cost]; nlinarith
    refine ⟨cost, evalWP_mono (b₁ := u₀ + u₁ + (f₁ x).length + 2 + 1) ?_ (by
      dsimp [cost] at hcost_le; omega)⟩
    simp only [evalWP, evalWPWith]
    rw [evalTrans_mono (evalTrans_exact hu₀) (by omega)]; dsimp only
    rw [evalTrans_mono (evalTrans_exact hu₁) (by omega)]; dsimp only
    simp only [show towerStage (f₀ x).length < towerStage (f₁ x).length from hlt0, ↓reduceDIte,
      show 1 + u₀ + u₁ + (f₁ x).length + 2 ≤ u₀ + u₁ + (f₁ x).length + 2 + 1 by omega]
    rw [hred₀ x]; rfl
  · let cost := 1 + u₀ + u₁ + (f₀ x).length + 2
    have hcost_le : cost ≤ (2 * c₀ + 2 * c₁ + 8) * (x.length + 1) ^ K := by
      dsimp [cost]; nlinarith
    refine ⟨cost, evalWP_mono (b₁ := u₀ + u₁ + (f₀ x).length + 2 + 1) ?_ (by
      dsimp [cost] at hcost_le; omega)⟩
    simp only [evalWP, evalWPWith]
    rw [evalTrans_mono (evalTrans_exact hu₀) (by omega)]; dsimp only
    rw [evalTrans_mono (evalTrans_exact hu₁) (by omega)]; dsimp only
    simp only [show ¬(towerStage (f₀ x).length < towerStage (f₁ x).length) by
        change ¬(s₀ < s₁); omega,
      show towerStage (f₁ x).length < towerStage (f₀ x).length from hlt1, ↓reduceDIte,
      show 1 + u₀ + u₁ + (f₀ x).length + 2 ≤ u₀ + u₁ + (f₀ x).length + 2 + 1 by omega]
    rw [hred₁ x]
    unfold complLang towerDiagLang
    simp only [Bool.not_not]; rfl

/-- Any language `A` Turing-reduces to its complement `complLang A` via `.notP .querySelf`. -/
theorem polyTuringRed_compl (A : Lang) : PolyTuringRed A (complLang A) := by
  refine ⟨.notP .querySelf, 2, 1, fun x => ?_⟩
  refine ⟨x.length + 2, evalWP_mono (b₁ := x.length + 2) ?_ (by simp; omega)⟩
  rw [show x.length + 2 = (x.length + 1) + 1 by omega]
  simp [evalWP, evalWPWith, complLang]

/-- **Sharpness Contrast 3 (`≤_m^p` vs `≤_T^p` Minimal Pair Boundary):**
Unconditionally exhibits a pair `(L₀, L₁) = (towerDiagLang, complLang towerDiagLang)` in
`InE \ InP` that IS a `≤_m^p`-minimal pair, yet is NOT a `≤_T^p`-minimal pair (indeed
`L₀ ≤_T^p L₁` and `L₁ ≤_T^p L₀`), demonstrating why Chew–Machtey's looking-back construction
is strictly stronger than many-one minimal pairs! -/
theorem cm81_sharpness_manyOne_vs_turing_minimal_pair :
    ∃ L₀ L₁ : Lang,
      InE L₀ ∧ InE L₁ ∧
      ¬ InP L₀ ∧ ¬ InP L₁ ∧
      (∀ E : Lang, PolyManyOneRed E L₀ → PolyManyOneRed E L₁ → InP E) ∧
      PolyTuringRed L₀ L₁ ∧ PolyTuringRed L₁ L₀ ∧
      ¬ (∀ E : Lang, PolyTuringRed E L₀ → PolyTuringRed E L₁ → InP E) := by
  refine ⟨towerDiagLang, complLang towerDiagLang,
    towerDiagLang_inE, ?_,
    towerDiagLang_not_inP,
    fun h => towerDiagLang_not_inP (by
      have hc := inP_compl h
      have heq : complLang (complLang towerDiagLang) = towerDiagLang := by
        funext x; simp [complLang]
      rwa [heq] at hc),
    fun _ h0 h1 => towerDiagLang_compl_manyOne_minimal_pair h0 h1,
    polyTuringRed_compl towerDiagLang,
    by
      have heq : complLang (complLang towerDiagLang) = towerDiagLang := by
        funext x; simp [complLang]
      have h := polyTuringRed_compl (complLang towerDiagLang)
      rwa [heq] at h,
    fun hT => towerDiagLang_not_inP (hT towerDiagLang (polyTuringRed_refl _)
      (polyTuringRed_compl towerDiagLang))⟩
  · rcases towerDiagLang_inE with ⟨p, c, hof, hp⟩
    refine ⟨.notP p, c + 1, hof, fun x => ?_⟩
    rcases hp x with ⟨u, hu⟩
    have hle : 2 ^ (c * (x.length + 1)) + 1 ≤ 2 ^ ((c + 1) * (x.length + 1)) := by
      have h1 : 2 ^ (c * (x.length + 1) + 1) ≤ 2 ^ ((c + 1) * (x.length + 1)) :=
        Nat.pow_le_pow_right (by omega) (by nlinarith)
      have hpos : 1 ≤ 2 ^ (c * (x.length + 1)) := Nat.one_le_two_pow
      rw [Nat.pow_succ] at h1; omega
    refine ⟨u + 1, evalWP_mono (b₁ := 2 ^ (c * (x.length + 1)) + 1) ?_ hle⟩
    unfold evalWP at hu
    simp [evalWP, evalWPWith, complLang, hu]

/-! ## Section 4: Concrete Kernel-Checked Executable `decide` Witnesses -/

/-- Witness 1 (`decide`): Self-delimiting `pairWord`/`unpairWord` codec, bijective
`wordToNat`/`natToWord` length-lex enumeration, and `wordsUpTo` listing on concrete words. -/
theorem cm81_witness_1_word_codec :
    unpairWord (pairWord [true, false] [false, true, true]) =
      ([true, false], [false, true, true]) ∧
    wordToNat (natToWord 5) = 5 ∧
    natToWord (wordToNat [true, false]) = [true, false] ∧
    (wordsUpTo 1).length = 3 ∧
    (wordsUpTo 2).length = 7 := by
  decide

/-- Witness 2 (`decide`): Concrete `lbGateCost`, `lbHandlerCost`, `ChannelSpec.eval`, and
`encodeProg`/`encodeTrans` values. -/
theorem cm81_witness_2_channel_and_cost :
    lbGateCost 0 = 6 ∧
    lbGateCost 2 = 16 ∧
    lbHandlerCost 1 1 = 36 ∧
    (ChannelSpec.single 2).eval 2 = true ∧
    (ChannelSpec.single 2).eval 3 = false ∧
    (ChannelSpec.finList [1, 4]).eval 4 = true ∧
    (ChannelSpec.finList [1, 4]).eval 2 = false ∧
    encodeProg (.constB false) = 1 ∧
    encodeProg (.constB true) = 33 := by
  decide

/-- Witness 3 (`decide`): Concrete `DyadicElem` lattice algebra (`union`, `inter`, `compl`,
and `lift` odd-channel isolation leaving channel `0` excluded). -/
theorem cm81_witness_3_dyadic_lattice :
    let d0 : DyadicElem := ⟨1, [true, false]⟩
    let d1 : DyadicElem := ⟨1, [false, true]⟩
    (d0.union d1).eval 0 = true ∧
    (d0.union d1).eval 1 = true ∧
    (d0.inter d1).eval 0 = false ∧
    (d0.inter d1).eval 1 = false ∧
    d0.lift.eval 0 = false ∧
    d0.lift.eval 1 = true ∧
    d0.lift.eval 3 = false ∧
    d1.lift.eval 3 = true := by
  decide

/-- Witness 4 (`decide`): Concrete `tower` and `towerStage` bracketing values underlying
the `≤_m^p` vs `≤_T^p` minimal-pair boundary. -/
theorem cm81_witness_4_tower_schedule :
    tower 0 = 0 ∧
    tower 1 = 16 ∧
    towerStage 0 = 0 ∧
    towerStage 15 = 0 ∧
    towerStage 16 = 1 := by
  decide

/-- Witness 5 (operational trace): Concrete `pair3`/`pair4`/`cm81Channel`,
`decodeProg ∘ encodeProg`, and `WordTrans`/`WordProg` clocked evaluations. -/
theorem cm81_witness_5_machine_eval_trace :
    unpair3 (pair3 2 3 4) = (2, 3, 4) ∧
    unpair4 (pair4 3 7 2 1) = (3, 7, 2, 1) ∧
    cm81Channel (pair4 3 7 2 1) = 3 ∧
    decodeProg (encodeProg (.notP .querySelf)) = .notP .querySelf ∧
    decodeProg (encodeProg (.lbGateP 3 (.single 1))) = .lbGateP 3 (.single 1) ∧
    evalTrans (.pairT .idT (.constT [true])) [false] 20 =
      some (pairWord [false] [true], 10) ∧
    evalTrans (.consT true (.tailT .idT)) [false, true] 10 =
      some ([true, true], 5) ∧
    evalWP (.andP .lenEvenP .headBitP) emptyOracle [true, false] 10 = some (true, 5) := by
  refine ⟨unpair3_pair3 2 3 4, unpair4_pair4 3 7 2 1, by simp [cm81Channel],
    decodeProg_encodeProg _, decodeProg_encodeProg _, ?_, ?_, ?_⟩
  · simp [evalTrans, pairWord]
  · simp [evalTrans]
  · simp [evalWP, evalWPWith]

/-- Witness 6 (operational trace): Concrete multi-step execution of the Chew–Machtey
looking-back simulator `cm81LBRun` on `.constB true`, tracing stage `0 -> 1` diagonalization
exit at length `2` and stage `1 -> 2` odd-clearance exit at length `6`. -/
theorem cm81_witness_6_lookback_simulator_trace :
    cm81LBRun (.constB true) 0 = ⟨0, 0, 0⟩ ∧
    cm81LBRun (.constB true) 1 = ⟨0, 0, 1⟩ ∧
    cm81LBRun (.constB true) 2 = ⟨1, 2, 0⟩ ∧
    cm81LookBackStage (.constB true) 2 = 1 ∧
    cm81LBRun (.constB true) 6 = ⟨2, 6, 0⟩ ∧
    cm81LookBackStage (.constB true) 6 = 2 ∧
    cm81GateLang (.constB true) (.single 0) [] = true ∧
    cm81GateLang (.constB true) (.single 1) [] = false := by
  have hu0 : Nat.unpair 0 = (0, 0) := by
    simpa only [show Nat.pair 0 0 = 0 by decide] using Nat.unpair_pair 0 0
  have hu1 : Nat.unpair 1 = (0, 1) := by
    simpa only [show Nat.pair 0 1 = 1 by decide] using Nat.unpair_pair 0 1
  have hu4_0 : unpair4 0 = (0, 0, 0, 0) := by
    simpa only [show pair4 0 0 0 0 = 0 by decide] using unpair4_pair4 0 0 0 0
  have hw0 : natToWord 0 = [] := by decide
  have hw1 : natToWord 1 = [false] := by decide
  have hw2 : natToWord 2 = [true] := by decide
  have hw3 : natToWord 3 = [false, false] := by decide
  have h0 : cm81LBRun (.constB true) 0 = ⟨0, 0, 0⟩ := rfl
  have h1 : cm81LBRun (.constB true) 1 = ⟨0, 0, 1⟩ := by
    change cm81LBStep (.constB true) 0 ⟨0, 0, 0⟩ = ⟨0, 0, 1⟩
    simp [cm81LBStep, lbStepWith, lbStepCap, evalWP, evalWPWith, hu0, hu4_0, hw0]
  have h2 : cm81LBRun (.constB true) 2 = ⟨1, 2, 0⟩ := by
    change cm81LBStep (.constB true) 1 (cm81LBRun (.constB true) 1) = ⟨1, 2, 0⟩
    rw [h1]
    simp [cm81LBStep, lbStepWith, lbStepCap, evalWP, evalWPWith, hu1, hu4_0, hw0]
  have h3 : cm81LBRun (.constB true) 3 = ⟨1, 2, 1⟩ := by
    change cm81LBStep (.constB true) 2 (cm81LBRun (.constB true) 2) = ⟨1, 2, 1⟩
    rw [h2]
    simp [cm81LBStep, lbStepWith, lbStepCap, evalWP, evalWPWith, hw0]
  have h4 : cm81LBRun (.constB true) 4 = ⟨1, 2, 2⟩ := by
    change cm81LBStep (.constB true) 3 (cm81LBRun (.constB true) 3) = ⟨1, 2, 2⟩
    rw [h3]
    simp [cm81LBStep, lbStepWith, lbStepCap, evalWP, evalWPWith, hw1]
  have h5 : cm81LBRun (.constB true) 5 = ⟨1, 2, 3⟩ := by
    change cm81LBStep (.constB true) 4 (cm81LBRun (.constB true) 4) = ⟨1, 2, 3⟩
    rw [h4]
    simp [cm81LBStep, lbStepWith, lbStepCap, evalWP, evalWPWith, hw2]
  have h6 : cm81LBRun (.constB true) 6 = ⟨2, 6, 0⟩ := by
    change cm81LBStep (.constB true) 5 (cm81LBRun (.constB true) 5) = ⟨2, 6, 0⟩
    rw [h5]
    simp [cm81LBStep, lbStepWith, lbStepCap, hw3]
  refine ⟨h0, h1, h2, by simp [cm81LookBackStage, h2], h6, by simp [cm81LookBackStage, h6], ?_, ?_⟩
  · simp [cm81GateLang, cm81LookBackStage, h0, cm81Channel, hu4_0, ChannelSpec.eval]
  · simp [cm81GateLang, cm81LookBackStage, h0, cm81Channel, hu4_0, ChannelSpec.eval]

/-- Witness 7 (operational trace): Concrete evaluation of `WordProg.univNPVerifier`
accepting a valid witness on an encoded `npCompleteLang` instance and rejecting an oversized
witness. -/
theorem cm81_witness_7_univ_np_verifier :
    let inst := pairWord (unary (encodeProg (.constB true))) (pairWord [false] (unary 1))
    (evalWP .univNPVerifier emptyOracle (pairWord inst [true]) 200).map Prod.fst = some true ∧
    (evalWP .univNPVerifier emptyOracle (pairWord inst [true, false]) 200).map Prod.fst =
      some false := by
  intro inst
  have hlen1 : (pairWord inst [true]).length = 149 := by
    simp only [inst, pairWord_length, unary_length, List.length_cons, List.length_nil, encodeProg]
    decide
  have hlen2 : (pairWord inst [true, false]).length = 150 := by
    simp only [inst, pairWord_length, unary_length, List.length_cons, List.length_nil, encodeProg]
    decide
  constructor
  · simp only [evalWP, evalWPWith, unpairWord_pairWord, inst, unary_length, decodeProg_encodeProg,
      hlen1]
    decide
  · simp only [evalWP, evalWPWith, unpairWord_pairWord, inst, unary_length, decodeProg_encodeProg,
      hlen2]
    decide

/-- Bundled kernel-checked witness suite (`cm81_concrete_decide_witnesses`). -/
theorem cm81_concrete_decide_witnesses :
    (unpairWord (pairWord [true, false] [false, true, true]) =
      ([true, false], [false, true, true])) ∧
    (cm81Channel (pair4 3 7 2 1) = 3 ∧ lbGateCost 2 = 16) ∧
    (decodeProg (encodeProg (.notP .querySelf)) = .notP .querySelf) ∧
    (cm81LookBackStage (.constB true) 2 = 1 ∧ cm81LookBackStage (.constB true) 6 = 2) ∧
    ((⟨1, [true, false]⟩ : DyadicElem).lift.eval 0 = false ∧
      (⟨1, [true, false]⟩ : DyadicElem).lift.eval 1 = true) ∧
    (tower 0 = 0 ∧ tower 1 = 16 ∧ towerStage 16 = 1) :=
  ⟨cm81_witness_1_word_codec.1,
   ⟨cm81_witness_5_machine_eval_trace.2.2.1, cm81_witness_2_channel_and_cost.2.1⟩,
   cm81_witness_5_machine_eval_trace.2.2.2.1,
   ⟨cm81_witness_6_lookback_simulator_trace.2.2.2.1,
    cm81_witness_6_lookback_simulator_trace.2.2.2.2.2.1⟩,
   ⟨cm81_witness_3_dyadic_lattice.2.2.2.2.1, cm81_witness_3_dyadic_lattice.2.2.2.2.2.1⟩,
   ⟨cm81_witness_4_tower_schedule.1, cm81_witness_4_tower_schedule.2.1,
    cm81_witness_4_tower_schedule.2.2.2.2⟩⟩

end PNP.CM81
