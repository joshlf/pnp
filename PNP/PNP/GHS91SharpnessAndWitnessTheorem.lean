/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GHS91AETimeHierarchyTheoremCore

/-!
# Sharpness Contrasts & Executable Witnesses for Geske–Huynh–Seiferas (1991)

This module proves the three structural sharpness boundaries for the Geske–Huynh–Seiferas (1991)
almost-everywhere deterministic time hierarchy
(*Information and Computation* **92**(1):97–104, `doi:10.1016/0890-5401(91)90022-t`), together
with five kernel-checked (`decide`) executable finite witnesses:

1. **Sharpness Theorem 1 (`ghs91_tally_collapses_ae` — Tally/Unary Failure of `a.e.` Hardness):**
   - Any tally language `L ⊆ 0^*` (`IsTallyLang L`) is completely disjoint from the infinite
     linear-time language `1^+` (`allTrueNonEmptyLang`).
   - Consequently, for EVERY linear-or-above time bound `t`, `L` CANNOT be `DTIME(t)`-bi-immune,
     ALWAYS belongs to `InIODTIME t L` (via a sound partial decider rejecting all of `1^+`), and
     when decidable CANNOT be almost-everywhere `DTIME(t)`-hard (`¬ IsAEHardDTIME t L`) or a
     whole-domain complexity core (`¬ IsWholeDomainCore t L`).
   - Quantitatively, on every binary cube `{0, 1}^n`, `L` agrees with `constFalse` on at least
     `2^n - 1` of the `2^n` words.
2. **Sharpness Theorem 2 (`ghs91_unbounded_agenda_fails_time_bound` — Queue/Cancellation Necessity):**
   - Naively simulating all `n + 1` candidate indices `0, 1, ..., n` for `t(n)` steps per input
     (without Geske–Huynh–Seiferas's bounded lookback horizon `H(n)` and bitmask cancellation `C`)
     incurs step cost `≥ (n + 1) * (t n + 1) * (Nat.log 2 (t n + 2) + 1)` (and quadratically more
     with growing program sizes).
   - At the tight Hennie–Stearns polylog boundary `t(n) = (n + 2)^k` vs.
     `T(n) = (n + 2)^k * (Nat.log 2 ((n + 2)^k + 2) + 1)^2` (`k ≥ 1`), this naive uncancelled scan
     outgrows `C * T(n) + C` for EVERY constant `C`, whereas GHS91's cancelled bounded-budget
     diagonalizer `ghsLang t T` succeeds inside `InDTIME T` with full bi-immunity and `a.e.`
     hardness.
   - Verified both analytically (`naiveFixedSizeScanCost`, `naiveAllIndicesCost`) and at the
     concrete `DTMProg` level via sequential `simUniversal` step lower bounds (`seqSimProg`).
3. **Sharpness Theorem 3 (`ghs91_self_defeat_at_equal_bound` — Tight Gap Boundary):**
   - Every `L ∈ InDTIME t` trivially agrees with itself everywhere (`InAEDTIME t L`, `InIODTIME t L`)
     and fails `IsAEHardDTIME t L`, `IsWholeDomainCore t L`, and `IsBiImmuneDTIME t L`.
   - No linear inflation `T(n) = c * t(n) + c` (in particular `T = t`) satisfies
     `TimeHierarchyGap t T`, establishing strict necessity of the super-logarithmic simulation gap.
4. **Five Kernel-Checked (`decide`) Executable Witnesses (`Section 4`):**
   - Finite 4-machine FIFO queue-agenda cancellation trace on lengths `1..4`;
   - Exact binary-cube tally density witness on `{0, 1}^3` (`0^*` hits `1`, misses `7 = 2^3 - 1`);
   - Exact Hennie–Stearns `hsSimCost` overhead and naive-scan budget-breach witness;
   - Exhaustive agreement-count witness over all `256` total Boolean predicates on `{0, 1}^3`;
   - Concrete lookback-history `lookupHistPure` / `histCons` retrieval witness. -/

set_option autoImplicit false

namespace PNP.GHS91SharpnessAndWitnessTheorem

open PNP.GHS91AEComplexTimeModelCore
open PNP.GHS91AETimeHierarchyTheoremCore

/-! ## Section 1: Sharpness 1 — Tally / Unary Languages Collapse `a.e.` Hardness -/

/-- A language `L` is a unary tally language (`L ⊆ 0^*`) if every accepted word consists solely of
`false` (`0`) bits. -/
def IsTallyLang (L : Lang) : Prop :=
  ∀ x : Word, L x = true → x.all (fun b => !b) = true

/-- Exhaustive enumeration of all `2^n` binary words of exact length `n`. -/
def allWordsOfLen : Nat → List Word
  | 0 => [[]]
  | n + 1 =>
      (allWordsOfLen n).map (fun w => false :: w) ++
      (allWordsOfLen n).map (fun w => true :: w)

/-- Exact cardinality of the binary cube: `(allWordsOfLen n).length = 2 ^ n`. -/
theorem allWordsOfLen_length (n : Nat) : (allWordsOfLen n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [allWordsOfLen, List.length_append, List.length_map, ih, Nat.pow_succ]
      omega

/-- Every word in `allWordsOfLen n` has exact length `n`. -/
theorem allWordsOfLen_mem_length {n : Nat} {w : Word} (hw : w ∈ allWordsOfLen n) :
    w.length = n := by
  induction n generalizing w with
  | zero =>
      simp only [allWordsOfLen, List.mem_singleton] at hw
      subst hw; rfl
  | succ n ih =>
      simp only [allWordsOfLen, List.mem_append, List.mem_map] at hw
      rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;> simp [ih hu]

/-- Helper: at most one word in `allWordsOfLen n` consists solely of `false` bits. -/
private theorem allWordsOfLen_filter_allFalse_length (n : Nat) :
    ((allWordsOfLen n).filter (fun w => w.all (fun b => !b))).length = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hfalse : ((allWordsOfLen n).map (fun w => false :: w)).filter
          (fun w => w.all (fun b => !b)) =
          ((allWordsOfLen n).filter (fun w => w.all (fun b => !b))).map (fun w => false :: w) := by
        rw [List.filter_map]
        rfl
      have htrue : ((allWordsOfLen n).map (fun w => true :: w)).filter
          (fun w => w.all (fun b => !b)) = [] := by
        rw [List.filter_map]
        have hcomp : ((fun w => List.all w (fun b => !b)) ∘ fun w => true :: w) =
            fun _ => false := by
          funext w; rfl
        rw [hcomp]
        induction (allWordsOfLen n) with
        | nil => rfl
        | cons _ _ ih' => simp [ih']
      simp only [allWordsOfLen, List.filter_append, hfalse, htrue, List.append_nil,
        List.length_map, ih]

/-- Helper: filtering by a pointwise implied predicate cannot increase list length. -/
private theorem filter_length_le_of_imp {α : Type} (p q : α → Bool)
    (himp : ∀ a, p a = true → q a = true) :
    ∀ xs : List α, (xs.filter p).length ≤ (xs.filter q).length
  | [] => Nat.le_refl 0
  | x :: xs => by
      have ih := filter_length_le_of_imp p q himp xs
      cases hp : p x with
      | false =>
          cases hq : q x <;> simp [List.filter, hp, hq] <;> omega
      | true =>
          have hq : q x = true := himp x hp
          simp [List.filter, hp, hq]; omega

/-- Helper: complementing a Boolean filter predicate partitions list length exactly. -/
private theorem filter_add_filter_not_length {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.filter p).length + (xs.filter (fun a => !p a)).length = xs.length
  | [] => rfl
  | x :: xs => by
      have ih := filter_add_filter_not_length p xs
      cases hp : p x <;> simp [List.filter, hp] <;> omega

/-- Every tally language `L ⊆ 0^*` accepts at most `1` word of length `n`, and therefore agrees
with `constFalse` on at least `2^n - 1` of the `2^n` words in `{0, 1}^n`. -/
theorem tally_cube_agreement_lower_bound {L : Lang} (hL : IsTallyLang L) (n : Nat) :
    ((allWordsOfLen n).filter L).length ≤ 1 ∧
    2 ^ n - 1 ≤ ((allWordsOfLen n).filter (fun x => L x == false)).length := by
  have hle1 : ((allWordsOfLen n).filter L).length ≤ 1 := by
    rw [← allWordsOfLen_filter_allFalse_length n]
    exact filter_length_le_of_imp L (fun w => w.all (fun b => !b)) hL (allWordsOfLen n)
  have hpart := filter_add_filter_not_length L (allWordsOfLen n)
  have hlen := allWordsOfLen_length n
  have hbeq : (fun x : Word => L x == false) = (fun x : Word => !L x) := by
    funext x; cases L x <;> rfl
  rw [hbeq]
  exact ⟨hle1, by omega⟩

/-- Every tally language `L ⊆ 0^*` is completely disjoint from `1^+` (`allTrueNonEmptyLang`),
so `1^+ ⊆ complLang L`. -/
theorem tally_disjoint_allTrueNonEmpty {L : Lang} (hL : IsTallyLang L) (x : Word)
    (hx : allTrueNonEmptyLang x = true) : complLang L x = true := by
  unfold complLang
  cases hLx : L x with
  | false => rfl
  | true =>
      have hallF := hL x hLx
      cases x with
      | nil => simp [allTrueNonEmptyLang] at hx
      | cons b bs =>
          simp only [allTrueNonEmptyLang, List.isEmpty_cons, Bool.not_false, Bool.true_and,
            List.all_cons, id_eq, Bool.and_eq_true] at hx
          simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hallF
          rw [hx.1] at hallF
          exact Bool.noConfusion hallF.1

/-- `1^+` (`allTrueNonEmptyLang`) belongs to `InDTIME t` for every `LinearOrAbove t`. -/
theorem allTrueNonEmptyLang_inDTIME_of_linearOrAbove {t : Nat → Nat} (ht : LinearOrAbove t) :
    InDTIME t allTrueNonEmptyLang := by
  rcases ht with ⟨c₀, hc₀⟩
  refine allTrueNonEmptyLang_inDTIME_linear.mono ⟨c₀ + 1, fun n => ?_⟩
  have := hc₀ n
  nlinarith

/-- Non-halting `while` loop combinator used to construct a sound partial decider. -/
private def divLoopProg : DTMProg :=
  .whileLoop (.const (.nat 1)) (.const (.nat 1)) (.const (.nat 1))

/-- Helper: `divLoopProg` diverges for every fuel budget `F` and environment `env`. -/
private theorem evalDTM_divLoopProg_none (F : Nat) (env : List Val) :
    evalDTM F env divLoopProg = none := by
  have hloop : ∀ fuel env',
      evalWhile fuel env' (.nat 1) (.const (.nat 1)) (.const (.nat 1)) = none := by
    intro fuel
    induction fuel using Nat.strong_induction_on with
    | h fuel ih =>
        intro env'
        rw [evalWhile]
        by_cases h1 : 1 ≤ fuel
        · simp only [h1, ↓reduceDIte, evalDTM]
          by_cases h2 : 1 ≤ fuel - 1
          · simp only [h2, ↓reduceIte, Val.toBool, Bool.not_true, Bool.false_eq_true]
            have h3 : 1 + 1 ≤ fuel := by omega
            simp only [h3, ↓reduceDIte]
            by_cases h4 : 1 ≤ fuel - (1 + 1)
            · simp only [h4, ↓reduceIte]
              have h5 : 1 + 1 + 1 ≤ fuel := by omega
              simp only [h5, ↓reduceDIte, ih (fuel - (1 + 1 + 1)) (by omega)]
            · simp only [h4, ↓reduceIte]
          · simp only [h2, ↓reduceIte]
        · simp only [h1, ↓reduceDIte]
  unfold divLoopProg
  simp only [evalDTM]
  by_cases h1 : 1 ≤ F
  · simp only [h1, ↓reduceIte]
    by_cases h2 : 1 + 1 ≤ F
    · simp only [h2, ↓reduceDIte, hloop]
    · simp only [h2, ↓reduceDIte]
  · simp only [h1, ↓reduceIte]

/-- Every tally language `L ⊆ 0^*` lies in `InIODTIME t L` for every `LinearOrAbove t`: the
concrete partial decider returning `false` on `1^+` and diverging elsewhere is sound for `L` and
halts in `O(t(|x|))` steps on all infinitely many words in `1^+`. -/
theorem tally_inIODTIME {t : Nat → Nat} (ht : LinearOrAbove t) {L : Lang} (hL : IsTallyLang L) :
    InIODTIME t L := by
  rcases allTrueNonEmptyLang_inDTIME_of_linearOrAbove ht with ⟨M, c, hM⟩
  let P : DTMProg := .ite M (.const (Val.ofBool false)) divLoopProg
  refine ⟨P, c + 4, ?_, ?_⟩
  · intro x b s hrun
    rcases hM x with ⟨sM, hsM⟩
    have hsM' := runClocked_mono hsM (show c * t x.length + c ≤ (c + 4) * t x.length + (c + 4)
      by nlinarith)
    cases hx : allTrueNonEmptyLang x with
    | false =>
        rw [hx] at hsM'
        unfold runClocked at hsM' hrun
        rcases Option.map_eq_some_iff.mp hsM' with ⟨⟨vM, sM'⟩, hvM, hpM⟩
        rcases Prod.mk.inj hpM with ⟨hbM, rfl⟩
        have hPnone : evalDTM ((c + 4) * t x.length + (c + 4)) [Val.word x] P = none := by
          simp only [P, evalDTM, hvM]
          by_cases h1 : sM' + 1 ≤ (c + 4) * t x.length + (c + 4)
          · simp only [h1, ↓reduceDIte, hbM, Bool.false_eq_true, ↓reduceIte,
              evalDTM_divLoopProg_none]
          · simp only [h1, ↓reduceDIte]
        rw [hPnone] at hrun
        simp at hrun
    | true =>
        rw [hx] at hsM'
        unfold runClocked at hsM' hrun
        rcases Option.map_eq_some_iff.mp hsM' with ⟨⟨vM, sM'⟩, hvM, hpM⟩
        rcases Prod.mk.inj hpM with ⟨hbM, rfl⟩
        have hs0le : sM' ≤ c * t x.length + c := by
          rcases hM x with ⟨s0, hs0⟩
          unfold runClocked at hs0
          rcases Option.map_eq_some_iff.mp hs0 with ⟨⟨v0, s0'⟩, hv0, _⟩
          rcases evalDTM_unique hvM hv0 with ⟨_, rfl⟩
          exact evalDTM_steps_le hv0
        set B4 := (c + 4) * t x.length + (c + 4)
        have hB4_ge : sM' + 2 ≤ B4 := by dsimp [B4]; nlinarith
        have hPeval : evalDTM B4 [Val.word x] P = some (Val.ofBool false, sM' + 1 + 1) :=
          evalDTM_ite_true hvM hbM (evalDTM_const (by omega)) (by omega)
        change Option.map (fun p => (p.1.toBool, p.2)) (evalDTM B4 [Val.word x] P) =
          some (b, s) at hrun
        rw [hPeval] at hrun
        simp only [Option.map_some, Val.toBool_ofBool, Option.some.injEq, Prod.mk.injEq] at hrun
        have hLx : L x = false := by
          have hc := tally_disjoint_allTrueNonEmpty hL x hx
          simp only [complLang, Bool.not_eq_true'] at hc
          exact hc
        rw [hrun.1.symm, hLx]
  · intro N
    rcases allTrueNonEmptyLang_infinite N with ⟨x, hxlen, hx⟩
    rcases hM x with ⟨sM, hsM⟩
    rw [hx] at hsM
    unfold runClocked at hsM
    rcases Option.map_eq_some_iff.mp hsM with ⟨⟨vM, sM'⟩, hvM, hpM⟩
    rcases Prod.mk.inj hpM with ⟨hbM, rfl⟩
    have hsle : sM' ≤ c * t x.length + c := evalDTM_steps_le hvM
    set B4 := (c + 4) * t x.length + (c + 4)
    have hB4_ge : sM' + 2 ≤ B4 := by dsimp [B4]; nlinarith
    have hvM' := evalDTM_mono hvM (show c * t x.length + c ≤ B4 by dsimp [B4]; nlinarith)
    have hPeval : evalDTM B4 [Val.word x] P = some (Val.ofBool false, sM' + 1 + 1) :=
      evalDTM_ite_true hvM' hbM (evalDTM_const (by omega)) (by omega)
    refine ⟨x, hxlen, ?_⟩
    unfold runClocked
    change (Option.map (fun p => (p.1.toBool, p.2)) (evalDTM B4 [Val.word x] P)).isSome = true
    rw [hPeval]; rfl

/-- Short-circuiting `1^+` in front of any total decider `M_L` of a tally language `L ⊆ 0^*`
produces a total decider halting within `O(t(|x|))` on all of `1^+`, refuting both
`IsAEHardDTIME t L` and `IsWholeDomainCore t L`. -/
theorem tally_not_aeHard_of_decidable {t : Nat → Nat} (ht : LinearOrAbove t) {L : Lang}
    (hL : IsTallyLang L) (hdec : DecidableInDTM L) :
    ¬ IsAEHardDTIME t L ∧ ¬ IsWholeDomainCore t L := by
  rcases hdec with ⟨M_L, hML⟩
  rcases allTrueNonEmptyLang_inDTIME_of_linearOrAbove ht with ⟨M_S, c, hMS⟩
  let M' : DTMProg := .ite M_S (.const (Val.ofBool false)) M_L
  have hM'dec : Decides M' L := by
    intro x
    rcases hMS x with ⟨sS, hsS⟩
    unfold runClocked at hsS
    rcases Option.map_eq_some_iff.mp hsS with ⟨⟨vS, sS'⟩, hvS, hpS⟩
    rcases Prod.mk.inj hpS with ⟨hbS, rfl⟩
    have hsSle : sS' ≤ c * t x.length + c := evalDTM_steps_le hvS
    cases hx : allTrueNonEmptyLang x with
    | true =>
        rw [hx] at hbS
        set B := c * t x.length + c + 2
        have hvS' := evalDTM_mono hvS (show c * t x.length + c ≤ B by dsimp [B]; omega)
        have hM'eval : evalDTM B [Val.word x] M' = some (Val.ofBool false, sS' + 1 + 1) :=
          evalDTM_ite_true hvS' hbS (evalDTM_const (by dsimp [B]; omega)) (by dsimp [B]; omega)
        have hLx : L x = false := by
          have hc := tally_disjoint_allTrueNonEmpty hL x hx
          simp only [complLang, Bool.not_eq_true'] at hc
          exact hc
        refine ⟨B, sS' + 1 + 1, ?_⟩
        unfold runClocked
        rw [hM'eval, Option.map_some, Val.toBool_ofBool, hLx]
    | false =>
        rw [hx] at hbS
        rcases hML x with ⟨BL, sL, hBL⟩
        unfold runClocked at hBL
        rcases Option.map_eq_some_iff.mp hBL with ⟨⟨vL, sL'⟩, hvL, hpL⟩
        rcases Prod.mk.inj hpL with ⟨hbL, rfl⟩
        have hsLle := evalDTM_steps_le hvL
        set B := c * t x.length + c + BL + 2
        have hvS' := evalDTM_mono hvS (show c * t x.length + c ≤ B by dsimp [B]; omega)
        have hvL' := evalDTM_mono hvL (show BL ≤ B - (sS' + 1) by dsimp [B]; omega)
        have hM'eval : evalDTM B [Val.word x] M' = some (vL, sS' + sL' + 1) :=
          evalDTM_ite_false hvS' hbS hvL' (by dsimp [B]; omega)
        refine ⟨B, sS' + sL' + 1, ?_⟩
        unfold runClocked
        rw [hM'eval, Option.map_some, hbL]
  have hnotAE : ¬ IsAEHardDTIME t L := by
    intro hae
    rcases hae M' hM'dec (c + 2) with ⟨N, hN⟩
    rcases allTrueNonEmptyLang_infinite N with ⟨x, hxlen, hx⟩
    have hnone := hN x hxlen
    rcases hMS x with ⟨sS, hsS⟩
    rw [hx] at hsS
    unfold runClocked at hsS hnone
    rcases Option.map_eq_some_iff.mp hsS with ⟨⟨vS, sS'⟩, hvS, hpS⟩
    rcases Prod.mk.inj hpS with ⟨hbS, rfl⟩
    have hsSle : sS' ≤ c * t x.length + c := evalDTM_steps_le hvS
    set B2 := (c + 2) * t x.length + (c + 2)
    have hB2_ge : sS' + 2 ≤ B2 := by dsimp [B2]; nlinarith
    have hvS' := evalDTM_mono hvS (show c * t x.length + c ≤ B2 by dsimp [B2]; nlinarith)
    have hM'eval : evalDTM B2 [Val.word x] M' = some (Val.ofBool false, sS' + 1 + 1) :=
      evalDTM_ite_true hvS' hbS (evalDTM_const (by omega)) (by omega)
    change Option.map (fun p => (p.1.toBool, p.2)) (evalDTM B2 [Val.word x] M') = none at hnone
    rw [hM'eval] at hnone
    simp at hnone
  exact ⟨hnotAE, fun hcore => hnotAE ((isWholeDomainCore_iff_isAEHardDTIME t L).mp hcore)⟩

/-- **Sharpness Theorem 1 (`ghs91_tally_collapses_ae`):**
Any unary tally language `L ⊆ 0^*` (`IsTallyLang L`) fails almost-everywhere hardness against
every `LinearOrAbove t`:
1. `1^+ ⊆ complLang L` is an infinite `InDTIME t` subset, refuting `IsImmunityDTIME t (complLang L)`
   and `IsBiImmuneDTIME t L`;
2. `InIODTIME t L` always holds (via a sound partial decider rejecting all of `1^+`);
3. Whenever `DecidableInDTM L`, both `¬ IsAEHardDTIME t L` and `¬ IsWholeDomainCore t L` hold;
4. On every binary cube `{0, 1}^n`, `L` agrees with `constFalse` on at least `2^n - 1` strings. -/
theorem ghs91_tally_collapses_ae {t : Nat → Nat} (ht : LinearOrAbove t) {L : Lang}
    (hL : IsTallyLang L) :
    (∀ x, allTrueNonEmptyLang x = true → complLang L x = true) ∧
    InDTIME t allTrueNonEmptyLang ∧
    ¬ IsImmunityDTIME t (complLang L) ∧
    ¬ IsBiImmuneDTIME t L ∧
    InIODTIME t L ∧
    (DecidableInDTM L → ¬ IsAEHardDTIME t L ∧ ¬ IsWholeDomainCore t L) ∧
    (∀ n : Nat, 2 ^ n - 1 ≤ ((allWordsOfLen n).filter (fun x => L x == false)).length) := by
  have hsub := tally_disjoint_allTrueNonEmpty hL
  have hin := allTrueNonEmptyLang_inDTIME_of_linearOrAbove ht
  have hnotImm : ¬ IsImmunityDTIME t (complLang L) := by
    intro himm
    have hfin := himm.2 allTrueNonEmptyLang hin hsub
    exact ((not_isFiniteLang_iff_isInfiniteLang allTrueNonEmptyLang).mpr
      allTrueNonEmptyLang_infinite) hfin
  exact ⟨hsub, hin, hnotImm, fun hbi => hnotImm hbi.2, tally_inIODTIME ht hL,
    fun hdec => tally_not_aeHard_of_decidable ht hL hdec,
    fun n => (tally_cube_agreement_lower_bound hL n).2⟩

/-! ## Section 2: Sharpness 2 — Unbounded Uncancelled Agenda Breaks the `DTIME(T)` Budget -/

/-- Exact cumulative Hennie–Stearns cost of naively simulating `n + 1` programs of growing sizes
`1, 2, ..., n + 1` for `t(n)` steps each on input length `n` without cancellation. -/
def naiveAllIndicesCost (t : Nat → Nat) (n : Nat) : Nat :=
  go (n + 1) (t n)
where
  -- Helper summing `hsSimCost (i + 1) bud` for `i = 0, ..., m - 1`.
  go : Nat → Nat → Nat
    | 0, _ => 0
    | m + 1, bud => go m bud + hsSimCost (m + 1) bud

/-- Exact cumulative Hennie–Stearns cost of naively simulating `n + 1` programs of uniform syntactic
size `sz` for `t(n)` steps each on input length `n` without cancellation. -/
def naiveFixedSizeScanCost (sz : Nat) (t : Nat → Nat) (n : Nat) : Nat :=
  (n + 1) * hsSimCost sz (t n)

/-- Helper: triangular lower bound on `naiveAllIndicesCost.go`. -/
private theorem naiveAllIndicesCost_go_ge (m bud : Nat) :
    m * (m + 1) / 2 * (bud + 1) * (Nat.log 2 (bud + 2) + 1) ≤ naiveAllIndicesCost.go m bud := by
  induction m with
  | zero => simp [naiveAllIndicesCost.go]
  | succ m ih =>
      unfold naiveAllIndicesCost.go
      have htri : (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
        have h2 : 2 ∣ m * (m + 1) := Nat.even_mul_succ_self m |>.two_dvd
        rcases h2 with ⟨q, hq⟩
        have hnext : (m + 1) * (m + 2) = 2 * (q + (m + 1)) := by
          have : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
          omega
        omega
      have hterm : (m + 1) * (bud + 1) * (Nat.log 2 (bud + 2) + 1) ≤ hsSimCost (m + 1) bud := by
        unfold hsSimCost
        have h1 : m + 1 ≤ (m + 1) + 1 := Nat.le_succ _
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
      rw [htri]
      have hdist : (m * (m + 1) / 2 + (m + 1)) * (bud + 1) * (Nat.log 2 (bud + 2) + 1) =
          m * (m + 1) / 2 * (bud + 1) * (Nat.log 2 (bud + 2) + 1) +
          (m + 1) * (bud + 1) * (Nat.log 2 (bud + 2) + 1) := by ring
      omega

/-- Exact lower bound on `naiveAllIndicesCost`: quadratic factor `(n + 1)(n + 2) / 2` times the
single-machine Hennie–Stearns cost `(t n + 1) * (log(t n + 2) + 1)`. -/
theorem naiveAllIndicesCost_ge (t : Nat → Nat) (n : Nat) :
    (n + 1) * (n + 2) / 2 * (t n + 1) * (Nat.log 2 (t n + 2) + 1) ≤ naiveAllIndicesCost t n :=
  naiveAllIndicesCost_go_ge (n + 1) (t n)

/-- Exact lower bound on `naiveFixedSizeScanCost`: linear factor `n + 1` times the single-machine
Hennie–Stearns cost `(t n + 1) * (log(t n + 2) + 1)`. -/
theorem naiveFixedSizeScanCost_ge (sz : Nat) (t : Nat → Nat) (n : Nat) :
    (n + 1) * (t n + 1) * (Nat.log 2 (t n + 2) + 1) ≤ naiveFixedSizeScanCost sz t n := by
  unfold naiveFixedSizeScanCost hsSimCost
  have h1 : 1 ≤ sz + 1 := Nat.succ_pos sz
  have h2 : (t n + 1) * (Nat.log 2 (t n + 2) + 1) ≤
      (sz + 1) * (t n + 1) * (Nat.log 2 (t n + 2) + 1) := by
    have ha : (t n + 1) ≤ (sz + 1) * (t n + 1) := Nat.le_mul_of_pos_left _ h1
    exact Nat.mul_le_mul_right _ ha
  calc (n + 1) * (t n + 1) * (Nat.log 2 (t n + 2) + 1)
      = (n + 1) * ((t n + 1) * (Nat.log 2 (t n + 2) + 1)) := by ring
    _ ≤ (n + 1) * ((sz + 1) * (t n + 1) * (Nat.log 2 (t n + 2) + 1)) :=
      Nat.mul_le_mul_left _ h2

/-- Concrete `DTMProg` sequentially executing `simUniversal` for every Gödel index in `codes` on
input `var 0` with step budget `bud`. -/
def seqSimProg (bud : Nat) : List Nat → DTMProg
  | [] => .const (.nat 0)
  | code :: rest =>
      .letE (.simUniversal (.const (.nat code)) (.var 0) (.const (.nat bud)))
        (.withInput (.var 1) (seqSimProg bud rest))

/-- Concrete `DTMProg` step lower bound: any halting execution of `seqSimProg bud codes` takes at
least `codes.length * (bud + 1) * (Nat.log 2 (bud + 2) + 1)` honest steps. -/
theorem seqSimProg_steps_ge (bud : Nat) :
    ∀ (codes : List Nat) (fuel : Nat) (x : Word) (v : Val) (s : Nat),
      evalDTM fuel [Val.word x] (seqSimProg bud codes) = some (v, s) →
        codes.length * (bud + 1) * (Nat.log 2 (bud + 2) + 1) ≤ s
  | [], _, _, _, _, _ => by simp
  | code :: rest, fuel, x, v, s, he => by
      rw [seqSimProg, evalDTM] at he
      cases hsim : evalDTM fuel [Val.word x]
          (.simUniversal (.const (.nat code)) (.var 0) (.const (.nat bud))) with
      | none => simp [hsim] at he
      | some p =>
          rcases p with ⟨v1, s1⟩
          simp only [hsim] at he
          split at he
          · next hs1_le =>
              cases hwi : evalDTM (fuel - (s1 + 1)) [v1, Val.word x]
                  (.withInput (.var 1) (seqSimProg bud rest)) with
              | none => simp [hwi] at he
              | some p2 =>
                  rcases p2 with ⟨v2, s2⟩
                  simp only [hwi] at he
                  split at he
                  · next htot =>
                      simp only [Option.some.injEq, Prod.mk.injEq] at he
                      rcases he with ⟨rfl, rfl⟩
                      have hs1_ge : (bud + 1) * (Nat.log 2 (bud + 2) + 1) ≤ s1 := by
                        rw [evalDTM] at hsim
                        cases hc1 : evalDTM fuel [Val.word x] (.const (.nat code)) with
                        | none => simp [hc1] at hsim
                        | some pc1 =>
                            rcases pc1 with ⟨vc1, sc1⟩
                            simp only [hc1] at hsim
                            split at hsim
                            · cases hc2 : evalDTM (fuel - sc1) [Val.word x] (.var 0) with
                              | none => simp [hc2] at hsim
                              | some pc2 =>
                                  rcases pc2 with ⟨vc2, sc2⟩
                                  simp only [hc2] at hsim
                                  split at hsim
                                  · cases hc3 : evalDTM (fuel - (sc1 + sc2)) [Val.word x]
                                        (.const (.nat bud)) with
                                    | none => simp [hc3] at hsim
                                    | some pc3 =>
                                        rcases pc3 with ⟨vc3, sc3⟩
                                        simp only [hc3] at hsim
                                        have hvc3 : vc3 = .nat bud := by
                                          rw [evalDTM] at hc3
                                          split at hc3
                                          · exact (Prod.mk.inj (Option.some.inj hc3)).1.symm
                                          · cases hc3
                                        subst hvc3
                                        split at hsim
                                        · have hhs : (bud + 1) * (Nat.log 2 (bud + 2) + 1) ≤
                                              hsSimCost (progSize (decodeProg vc1.toNat)) bud := by
                                            unfold hsSimCost
                                            exact Nat.mul_le_mul_right _
                                              (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
                                          split at hsim <;>
                                          · simp only [Option.some.injEq, Prod.mk.injEq] at hsim
                                            rcases hsim with ⟨_, rfl⟩
                                            simp only [Val.toNat] at hhs ⊢
                                            omega
                                        · cases hsim
                                  · cases hsim
                            · cases hsim
                      have hs2_ge : rest.length * (bud + 1) * (Nat.log 2 (bud + 2) + 1) ≤ s2 := by
                        rw [evalDTM] at hwi
                        cases ha : evalDTM (fuel - (s1 + 1)) [v1, Val.word x] (.var 1) with
                        | none => simp [ha] at hwi
                        | some pa =>
                            rcases pa with ⟨va, sa⟩
                            simp only [ha] at hwi
                            have hva : va = .word x := by
                              rw [evalDTM] at ha
                              split at ha
                              · exact (Prod.mk.inj (Option.some.inj ha)).1.symm
                              · cases ha
                            subst hva
                            split at hwi
                            · cases hrec : evalDTM (fuel - (s1 + 1) - (sa + 1)) [Val.word x]
                                  (seqSimProg bud rest) with
                              | none => simp [hrec] at hwi
                              | some pr =>
                                  rcases pr with ⟨vr, sr⟩
                                  simp only [hrec] at hwi
                                  split at hwi
                                  · simp only [Option.some.injEq, Prod.mk.injEq] at hwi
                                    rcases hwi with ⟨_, rfl⟩
                                    have ih := seqSimProg_steps_ge bud rest _ x vr sr hrec
                                    omega
                                  · cases hwi
                            · cases hwi
                      have hlen : (code :: rest).length * (bud + 1) * (Nat.log 2 (bud + 2) + 1) =
                          (bud + 1) * (Nat.log 2 (bud + 2) + 1) +
                          rest.length * (bud + 1) * (Nat.log 2 (bud + 2) + 1) := by
                        simp only [List.length_cons]; ring
                      omega
                  · cases he
          · cases he

/-- Asymptotic budget breach: at the tight polylog hierarchy boundary `t(n) = (n + 2)^k` vs.
`T(n) = (n + 2)^k * (Nat.log 2 ((n + 2)^k + 2) + 1)^2` (`k ≥ 1`), naive uncancelled scanning of
all `n + 1` indices outgrows `C * T(n) + C` for every constant `C`. -/
theorem naive_scan_exceeds_tight_polylog (k sz C : Nat) (hk : 1 ≤ k) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      let t := fun m => (m + 2) ^ k
      let T := fun m => (m + 2) ^ k * (Nat.log 2 ((m + 2) ^ k + 2) + 1) ^ 2
      C * T n + C < naiveFixedSizeScanCost sz t n ∧
      C * T n + C < naiveAllIndicesCost t n := by
  rcases linear_dominates_log ((2 * C + 2) * (k + 2)) with ⟨N₀, hN₀⟩
  refine ⟨max (max N₀ C) 2, fun n hn => ?_⟩
  dsimp only
  set P := (n + 2) ^ k
  set L := Nat.log 2 (P + 2) + 1
  have hn_N0 : N₀ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn_C : C ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn_2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have hL1 : 1 ≤ L := by dsimp [L]; omega
  have hP_ge_n : n + 2 ≤ P := by
    simpa [P] using Nat.pow_le_pow_right (show 1 ≤ n + 2 by omega) hk
  have hlog : L ≤ (k + 2) * (Nat.log 2 (n + 2) + 1) := by
    have hle : P + 2 ≤ (n + 2) ^ (k + 1) := by
      rw [Nat.pow_succ]
      have h2 : 2 ≤ n + 2 := by omega
      have h3 : (n + 2) ^ k * 2 ≤ (n + 2) ^ k * (n + 2) := Nat.mul_le_mul_left _ h2
      dsimp [P]; omega
    have hmono := Nat.log_mono_right (b := 2) hle
    have hlp := nat_log_pow_le (n + 2) (k + 1)
    dsimp [L]; nlinarith
  have hdom : (2 * C + 2) * (k + 2) * (Nat.log 2 (n + 2) + 1) ≤ n + 2 := hN₀ n hn_N0
  have hCL_lt : (C + 1) * L < n + 1 := by
    have h1 : (2 * C + 2) * L ≤ n + 2 := by
      calc (2 * C + 2) * L
          ≤ (2 * C + 2) * ((k + 2) * (Nat.log 2 (n + 2) + 1)) := Nat.mul_le_mul_left _ hlog
        _ = (2 * C + 2) * (k + 2) * (Nat.log 2 (n + 2) + 1) := by ring
        _ ≤ n + 2 := hdom
    have hmul2 : (2 * C + 2) * L = 2 * ((C + 1) * L) := by ring
    have h2 : 2 ≤ (C + 1) * L := by
      have hL2 : 2 ≤ L := by
        have : 2 ≤ P + 2 := by omega
        have : 1 ≤ Nat.log 2 (P + 2) := Nat.le_log_of_pow_le (by omega) (by omega)
        dsimp [L]; omega
      nlinarith
    omega
  have hCT_lt : C * (P * L ^ 2) + C < (n + 1) * (P + 1) * L := by
    have hC_le_PL2 : C ≤ P * L ^ 2 := by
      have hL2_pos : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL1
      have hP_le : P ≤ P * L ^ 2 := Nat.le_mul_of_pos_right P hL2_pos
      omega
    have hC1 : C * (P * L ^ 2) + C ≤ (C + 1) * (P * L ^ 2) := by nlinarith
    have hstrict : (C + 1) * (P * L ^ 2) < (n + 1) * (P * L) := by
      have heq1 : (C + 1) * (P * L ^ 2) = ((C + 1) * L) * (P * L) := by ring
      rw [heq1]
      exact Nat.mul_lt_mul_of_pos_right hCL_lt (Nat.mul_pos hP1 hL1)
    have hle2 : (n + 1) * (P * L) ≤ (n + 1) * (P + 1) * L := by
      have : (n + 1) * (P * L) = (n + 1) * P * L := by ring
      rw [this]
      exact Nat.mul_le_mul_right L (Nat.mul_le_mul_left (n + 1) (Nat.le_succ P))
    omega
  have hfix := naiveFixedSizeScanCost_ge sz (fun m => (m + 2) ^ k) n
  have hall := naiveAllIndicesCost_ge (fun m => (m + 2) ^ k) n
  have htri_ge : n + 1 ≤ (n + 1) * (n + 2) / 2 := by
    have h2 : 2 * (n + 1) ≤ (n + 1) * (n + 2) := by nlinarith
    omega
  have hall' : (n + 1) * (P + 1) * L ≤ naiveAllIndicesCost (fun m => (m + 2) ^ k) n := by
    have h1 : (n + 1) * (P + 1) * L ≤ (n + 1) * (n + 2) / 2 * (P + 1) * L :=
      Nat.mul_le_mul_right L (Nat.mul_le_mul_right (P + 1) htri_ge)
    exact le_trans h1 hall
  exact ⟨lt_of_lt_of_le hCT_lt hfix, lt_of_lt_of_le hCT_lt hall'⟩

/-- **Sharpness Theorem 2 (`ghs91_unbounded_agenda_fails_time_bound`):**
Demonstrates why Geske–Huynh–Seiferas's bounded lookback horizon `H(n)` and bitmask cancellation
are structurally indispensable:
1. Any concrete `DTMProg` executing `seqSimProg (t n) codes` over `n + 1` indices requires at least
   `(n + 1) * (t n + 1) * (Nat.log 2 (t n + 2) + 1)` honest steps;
2. At the tight Hennie–Stearns polylog boundary `t(n) = (n + 2)^k` vs.
   `T(n) = (n + 2)^k * (Nat.log 2 ((n + 2)^k + 2) + 1)^2` (`k ≥ 1`), both the uniform-size and
   growing-size naive uncancelled scans strictly exceed `C * T(n) + C` for every constant `C` on
   all sufficiently large `n`;
3. Yet at that exact same `(t, T)` pair, GHS91's cancelled bounded-agenda diagonalizer constructs
   an explicit language `L ∈ InDTIME T` that is `DTIME(t)`-bi-immune and `IsAEHardDTIME t L`. -/
theorem ghs91_unbounded_agenda_fails_time_bound (k : Nat) (hk : 1 ≤ k) :
    let t := fun m => (m + 2) ^ k
    let T := fun m => (m + 2) ^ k * (Nat.log 2 ((m + 2) ^ k + 2) + 1) ^ 2
    (∀ (bud fuel : Nat) (codes : List Nat) (x : Word) (v : Val) (s : Nat),
      evalDTM fuel [Val.word x] (seqSimProg bud codes) = some (v, s) →
        codes.length * (bud + 1) * (Nat.log 2 (bud + 2) + 1) ≤ s) ∧
    (∀ (sz C : Nat), ∃ N : Nat, ∀ n : Nat, N ≤ n →
      C * T n + C < naiveFixedSizeScanCost sz t n ∧
      C * T n + C < naiveAllIndicesCost t n) ∧
    (∃ L : Lang, InDTIME T L ∧ IsBiImmuneDTIME t L ∧ IsAEHardDTIME t L) := by
  dsimp only
  rcases ghs91_poly_ae_hierarchy_and_bi_immunity.2.1 k hk with ⟨L, hT, hbi, hae, _⟩
  exact ⟨fun bud fuel codes x v s h => seqSimProg_steps_ge bud codes fuel x v s h,
    fun sz C => naive_scan_exceeds_tight_polylog k sz C hk,
    ⟨L, hT, hbi, hae⟩⟩

/-! ## Section 3: Sharpness 3 — Tight Gap Boundary & Self-Defeat at Equal Bounds -/

/-- Every `L ∈ InDTIME t` trivially agrees with itself everywhere: it belongs to `InAEDTIME t L`
and `InIODTIME t L`, and fails `IsAEHardDTIME t L`, `IsWholeDomainCore t L`, and
`IsBiImmuneDTIME t L`. -/
theorem inDTIME_self_defeat {t : Nat → Nat} {L : Lang} (hL : InDTIME t L) :
    InAEDTIME t L ∧ InIODTIME t L ∧ ¬ IsAEHardDTIME t L ∧
    ¬ IsWholeDomainCore t L ∧ ¬ IsBiImmuneDTIME t L := by
  rcases hL with ⟨M, c, hM⟩
  have hdec : Decides M L := hM.toDecides
  have haed : InAEDTIME t L := ⟨M, c, 0, hdec, fun x _ => hM x⟩
  have hiod : InIODTIME t L := by
    refine ⟨M, c, ?_, ?_⟩
    · intro x b s hrun
      rcases hM x with ⟨s', hs'⟩
      dsimp only at hs'
      rw [hs'] at hrun
      exact (Prod.mk.inj (Option.some.inj hrun)).1.symm
    · intro N
      refine ⟨List.replicate N false, by simp, ?_⟩
      rcases hM (List.replicate N false) with ⟨s, hs⟩
      dsimp only at hs ⊢
      rw [hs]; rfl
  have hnotAE : ¬ IsAEHardDTIME t L := by
    intro hae
    rcases hae M hdec c with ⟨N, hN⟩
    have hnone := hN (List.replicate N false) (by simp)
    rcases hM (List.replicate N false) with ⟨s, hs⟩
    dsimp only at hs
    rw [hs] at hnone
    simp at hnone
  have hnotCore : ¬ IsWholeDomainCore t L :=
    fun hcore => hnotAE ((isWholeDomainCore_iff_isAEHardDTIME t L).mp hcore)
  have hnotBi : ¬ IsBiImmuneDTIME t L := by
    intro hbi
    have hfin := hbi.1.2 L ⟨M, c, hM⟩ (fun _ hx => hx)
    exact ((not_isFiniteLang_iff_isInfiniteLang L).mpr hbi.1.1) hfin
  exact ⟨haed, hiod, hnotAE, hnotCore, hnotBi⟩

/-- No linear constant-factor inflation `T(n) = c * t(n) + c` satisfies `TimeHierarchyGap t T`. -/
theorem not_timeHierarchyGap_const_mul (t : Nat → Nat) (c : Nat) :
    ¬ TimeHierarchyGap t (fun n => c * t n + c) := by
  intro hgap
  rcases hgap (c + 1) with ⟨N, hN⟩
  have h := hN N (le_refl N)
  dsimp only at h
  have hlog : 1 ≤ Nat.log 2 (t N + 2) := Nat.le_log_of_pow_le (by omega) (by omega)
  have hmul : 2 * ((c + 1) * (t N + 1)) ≤ (c + 1) * (t N + 1) * (Nat.log 2 (t N + 2) + 1) := by
    have : (c + 1) * (t N + 1) * 2 ≤ (c + 1) * (t N + 1) * (Nat.log 2 (t N + 2) + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  nlinarith

/-- No time bound `t` satisfies `TimeHierarchyGap t t` with itself. -/
theorem not_timeHierarchyGap_self (t : Nat → Nat) : ¬ TimeHierarchyGap t t := by
  intro hgap
  apply not_timeHierarchyGap_const_mul t 1
  intro C
  rcases hgap C with ⟨N, hN⟩
  exact ⟨N, fun n hn => le_trans (hN n hn) (by dsimp only; omega)⟩

/-- **Sharpness Theorem 3 (`ghs91_self_defeat_at_equal_bound`):**
Strict super-logarithmic separation `TimeHierarchyGap t T` is necessary:
1. Every `L ∈ InDTIME t` satisfies `InAEDTIME t L ∧ InIODTIME t L` and refutes
   `IsAEHardDTIME t L`, `IsWholeDomainCore t L`, and `IsBiImmuneDTIME t L`;
2. No language can simultaneously lie in `InDTIME t` and be `IsAEHardDTIME t` or
   `IsBiImmuneDTIME t`;
3. Neither equal bounds `T = t` nor any constant-factor inflation `T(n) = c * t(n) + c` satisfies
   `TimeHierarchyGap t T`. -/
theorem ghs91_self_defeat_at_equal_bound (t : Nat → Nat) :
    (∀ L : Lang, InDTIME t L →
      InAEDTIME t L ∧ InIODTIME t L ∧ ¬ IsAEHardDTIME t L ∧
      ¬ IsWholeDomainCore t L ∧ ¬ IsBiImmuneDTIME t L) ∧
    (¬ ∃ L : Lang, InDTIME t L ∧ IsAEHardDTIME t L) ∧
    (¬ ∃ L : Lang, InDTIME t L ∧ IsBiImmuneDTIME t L) ∧
    ¬ TimeHierarchyGap t t ∧
    (∀ c : Nat, ¬ TimeHierarchyGap t (fun n => c * t n + c)) :=
  ⟨fun _ hL => inDTIME_self_defeat hL,
   fun ⟨_, h1, h2⟩ => (inDTIME_self_defeat h1).2.2.1 h2,
   fun ⟨_, h1, h2⟩ => (inDTIME_self_defeat h1).2.2.2.2 h2,
   not_timeHierarchyGap_self t,
   not_timeHierarchyGap_const_mul t⟩

/-! ## Section 4: Five Kernel-Checked (`decide`) Executable Witnesses -/

/-- Executable finite model of a 4-machine FIFO queue-agenda step: given current cancelled bitmask
`mask` and 4 candidate machines' halting-acceptance flags `[a0, a1, a2, a3]`, scans indices
`0, 1, 2, 3` in priority order, returning `(winner?, newMask)`. -/
def finiteAgendaStep (mask : Nat) (accepts : List Bool) : Option Nat × Nat :=
  go 0 accepts
where
  -- Helper scanning indices starting at `idx`.
  go (idx : Nat) : List Bool → Option Nat × Nat
    | [] => (none, mask)
    | acc :: rest =>
        if Nat.testBit mask idx then
          go (idx + 1) rest
        else if acc then
          (some idx, mask ||| (1 <<< idx))
        else
          go (idx + 1) rest

/-- Run `finiteAgendaStep` across a sequence of inputs, recording the list of `(winner?, newMask)`
transitions. -/
def finiteAgendaTrace (mask : Nat) : List (List Bool) → List (Option Nat × Nat)
  | [] => []
  | row :: rows =>
      let res := finiteAgendaStep mask row
      res :: finiteAgendaTrace res.2 rows

/-- **Executable Witness 1 (`decide`):** Finite 4-machine FIFO queue-agenda cancellation trace on
lengths `1..4`. Machine `1` fires on length `1` (`mask = 0b0010`), machine `0` fires on length `2`
(`mask = 0b0011`), machine `3` fires on length `3` (`mask = 0b1011`), and machine `2` fires on
length `4` (`mask = 0b1111 = 15`), cancelling every machine in exact priority order without
re-triggering already-cancelled indices. -/
theorem ghs91_witness_agenda_cancellation_trace :
    finiteAgendaTrace 0
      [ [false, true,  true,  false],
        [true,  true,  false, true],
        [true,  true,  false, true],
        [true,  true,  true,  true] ] =
      [ (some 1, 2), (some 0, 3), (some 3, 11), (some 2, 15) ] := by
  decide

/-- **Executable Witness 2 (`decide`):** Exact finite-domain check on `{0, 1}^3` (`2^3 = 8` words)
showing that the unary tally set `0^*` accepts only `1` word (`[false, false, false]`) and misses
`7 = 2^3 - 1` words, including `[true, true, true] ∈ allTrueNonEmptyLang`. -/
theorem ghs91_witness_tally_misses_binary_cube :
    (allWordsOfLen 3).length = 8 ∧
    ((allWordsOfLen 3).filter (fun w => w.all (fun b => !b))).length = 1 ∧
    ((allWordsOfLen 3).filter (fun w => !(w.all (fun b => !b)))).length = 7 ∧
    allTrueNonEmptyLang [true, true, true] = true ∧
    ([true, true, true].all (fun b => !b)) = false := by
  decide

/-- **Executable Witness 3 (`decide`):** Concrete Hennie–Stearns simulation cost `hsSimCost`
verification for small `(sz, bud)` showing strict overhead `bud < hsSimCost sz bud` and exact
step-budget breach where naive scanning over `n + 1` indices exceeds the tight polylog bound
`(n + 2) * (log(n + 4) + 1)^2` already at `n = 15`. -/
theorem ghs91_witness_hsSimCost_overhead :
    hsSimCost 1 4 = 30 ∧
    hsSimCost 2 8 = 108 ∧
    4 < hsSimCost 1 4 ∧
    8 < hsSimCost 2 8 ∧
    (15 + 2) * (Nat.log 2 (15 + 4) + 1) ^ 2 <
      naiveFixedSizeScanCost 1 (fun m => m + 2) 15 ∧
    (15 + 2) * (Nat.log 2 (15 + 4) + 1) ^ 2 <
      naiveAllIndicesCost (fun m => m + 2) 15 := by
  decide

/-- Count how many indices `i ∈ {0, ..., 7}` have bit `i` of `mask` equal to constant bit `c`. -/
def cubeAgreeCount (mask : Nat) (c : Bool) : Nat :=
  ((List.range 8).filter (fun i => Nat.testBit mask i == c)).length

/-- **Executable Witness 4 (`decide`):** Exhaustive strong-separation agreement-count check across
ALL `2^8 = 256` total Boolean predicates on `{0, 1}^3`: every total truth table agrees with either
`constFalse` or `constTrue` on at least `4 = 2^3 / 2` inputs (and the balanced parity mask `0x96`
achieves exact `4` agreements with both constants). -/
theorem ghs91_witness_strong_sep_cube_agreement :
    (∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      4 ≤ ([b0, b1, b2, b3, b4, b5, b6, b7].count false) ∨
      4 ≤ ([b0, b1, b2, b3, b4, b5, b6, b7].count true)) ∧
    cubeAgreeCount 150 false = 4 ∧
    cubeAgreeCount 150 true = 4 := by
  decide

/-- **Executable Witness 5 (`decide`):** Concrete lookback-history retrieval witness on a 4-entry
`histCons` stack, verifying that `lookupHistPure m B₁` selects the newest entry satisfying both
`len < m` and `cw ≤ B₁` (or `0` when no entry fits the lookback budget). -/
theorem ghs91_witness_lookupHist_retrieval :
    let h := histCons 3 40 15 (histCons 2 22 11 (histCons 1 9 3 (histCons 0 2 1 (.nat 0))))
    lookupHistPure 4 50 h = 15 ∧
    lookupHistPure 3 50 h = 11 ∧
    lookupHistPure 3 20 h = 3 ∧
    lookupHistPure 3 5 h = 1 ∧
    lookupHistPure 1 1 h = 0 := by
  decide

end PNP.GHS91SharpnessAndWitnessTheorem
