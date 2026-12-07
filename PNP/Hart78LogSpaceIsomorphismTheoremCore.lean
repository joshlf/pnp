/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Hart78LogSpaceTransducerAndPadCore

/-!
# Hartmanis (1978): Pointer-Window Log-Space Cantor–Bernstein & Isomorphism Theorem

This module formalizes the core isomorphism theorem of Juris Hartmanis (1978),
*"On log-tape isomorphisms of complete sets"*, *Theoretical Computer Science* 7(3):273–286
(`doi:10.1016/0304-3975(78)90018-x`), using the concrete two-way streaming transducer model
and subword-extractable padding framework of `PNP.Hart78LogSpaceTransducerAndPadCore`.

## Main Results

1. **Pointer-Window Inversion of Padded Reductions (`windowInverter_of_padding_red`):**
   Given a `LogSpacePadding B` witness `P` and any `r ∈ FL`, the padded reduction
   `f(x) := P.pad (r x) x` admits a `WindowInverter f` verified bit-by-bit in `O(log |w|)`
   workspace by the concrete 4-phase streaming subroutine `verifyPadInvSubroutine` without
   materializing intermediate strings.
2. **Pointer-Window Log-Space Cantor–Bernstein Theorem
   (`hart78_pointer_window_logspace_cantor_bernstein`, `hart78_logspace_cantor_bernstein`):**
   Given `f : A ≤_m^{log} B` and `g : B ≤_m^{log} A` equipped with pointer-window log-space
   inverters, the alternating ancestor chain is traced inside the read-only input tape using
   only a shrinking `(l, r, parity)` window pointer of at most `2 * log2(|x| + 2) + 3` bits,
   yielding an explicit `FL`-computable bijection `h : Word → Word` with `h⁻¹ ∈ FL` and
   `A x = B (h x)`.
3. **Hartmanis (1978) Paddable Interreducibility Theorem
   (`hart78_paddable_logspace_interreducible_iso`):**
   If `A` and `B` are both log-space paddable and `≤_m^{log}`-interreducible, then
   `IsLogSpaceIsomorphic A B`.
4. **Complete-Set Corollaries (`hart78_complete_paddable_iso`,
   `hart78_sat_qbf_reach_logspace_isomorphisms`):**
   Concrete log-space isomorphism theorems for `≤_m^{log}`-complete paddable languages,
   instantiated on `cnfSatLang`, `graphReachLang`, `cvpLang`, and `tqbfLang`.
-/

namespace PNP.Hart78LogSpaceIsomorphismTheoremCore

open PNP.Hart78LogSpaceTransducerAndPadCore

/-! ## Section 1: Pointer-Window Log-Space Inverters and Padding Upgrade -/

/-- **Pointer-Window Log-Space Inverter (`WindowInverter f`):**
    A windowed `O(log |w|)` subroutine `invStep w l r` that locates the exact contiguous
    subwindow `[l', r') ⊂ [l, r)` holding the unique preimage `z` whenever `f z = slice w l r`,
    and returns `none` otherwise. -/
structure WindowInverter (f : Word → Word) : Type where
  invStep : Word → Nat → Nat → Option (Nat × Nat)
  window_computable : WindowLogSpaceFn invStep
  sound : ∀ (w : Word) (l r l' r' : Nat), l ≤ r → r ≤ w.length →
    invStep w l r = some (l', r') →
    l ≤ l' ∧ l' ≤ r' ∧ r' ≤ r ∧ r' - l' < r - l ∧ f (slice w l' r') = slice w l r
  complete : ∀ (w : Word) (l r : Nat) (z : Word), l ≤ r → r ≤ w.length →
    f z = slice w l r → ∃ l' r', invStep w l r = some (l', r') ∧ slice w l' r' = z

/-- `f` is pointer-window log-space invertible if it admits a concrete `WindowInverter f`. -/
def IsPointerWindowLogSpaceInvertible (f : Word → Word) : Prop :=
  Nonempty (WindowInverter f)

/-- Every function admitting a `WindowInverter` is injective. -/
theorem WindowInverter.injective {f : Word → Word} (inv : WindowInverter f)
    {x y : Word} (h : f x = f y) : x = y := by
  have hx : f x = slice (f x) 0 (f x).length := (slice_full (f x)).symm
  have hy : f y = slice (f x) 0 (f x).length := h.symm.trans hx
  rcases inv.complete (f x) 0 (f x).length x (Nat.zero_le _) (Nat.le_refl _) hx with
    ⟨l₁, r₁, h1, hs1⟩
  rcases inv.complete (f x) 0 (f x).length y (Nat.zero_le _) (Nat.le_refl _) hy with
    ⟨l₂, r₂, h2, hs2⟩
  rw [h1] at h2
  injection h2 with hp
  have hl : l₁ = l₂ := congrArg Prod.fst hp
  have hr : r₁ = r₂ := congrArg Prod.snd hp
  subst hl; subst hr
  exact hs1.symm.trans hs2

/-- `inv.invStep w l r = none` holds if and only if `slice w l r` has no `f`-preimage. -/
theorem WindowInverter.none_iff_no_preimage {f : Word → Word} (inv : WindowInverter f)
    {w : Word} {l r : Nat} (hlr : l ≤ r) (hr : r ≤ w.length) :
    inv.invStep w l r = none ↔ ∀ z : Word, f z ≠ slice w l r := by
  constructor
  · intro hnone z hz
    rcases inv.complete w l r z hlr hr hz with ⟨l', r', hsome, _⟩
    rw [hnone] at hsome
    cases hsome
  · intro hno
    cases h : inv.invStep w l r with
    | none => rfl
    | some p =>
        rcases p with ⟨l', r'⟩
        have hs := inv.sound w l r l' r' hlr hr h
        exact absurd hs.2.2.2.2 (hno (slice w l' r'))

/-- Every pointer-window invertible function strictly increases word length. -/
theorem WindowInverter.length_lt {f : Word → Word} (inv : WindowInverter f) (x : Word) :
    x.length < (f x).length := by
  rcases inv.complete (f x) 0 (f x).length x (Nat.zero_le _) (Nat.le_refl _)
      (slice_full (f x)).symm with ⟨l', r', hsome, hslice⟩
  have hs := inv.sound (f x) 0 (f x).length l' r' (Nat.zero_le _) (Nat.le_refl _) hsome
  have hlen : (slice (f x) l' r').length = r' - l' :=
    slice_length hs.2.1 (Nat.le_trans hs.2.2.1 (Nat.le_refl _))
  rw [hslice] at hlen
  omega

/-- Pure specification of the verified padding-inversion step on window `[l, r)`. -/
def verifyPadInvFn (ext : Word → Nat → Nat → Option (Nat × Nat))
    (f : Word → Word) (w : Word) (l r : Nat) : Option (Nat × Nat) :=
  match ext w l r with
  | none => none
  | some (l', r') =>
      if l ≤ l' ∧ l' ≤ r' ∧ r' ≤ r ∧ r' - l' < r - l ∧ f (slice w l' r') = slice w l r then
        some (l', r')
      else none

/-- Concrete 4-phase windowed `O(log |w|)` subroutine implementing `verifyPadInvFn`:
    - Phase 0: run candidate extractor `S_ext` on `[l, r)`; check subwindow bounds; enter Phase 1.
    - Phase 1: rewind physical head to `0`; enter Phase 2 with `vHead = 0, j = 0, physH = 0`.
    - Phase 2: seek physical head to `l' + vHead` (for interior virtual positions), step `Mf`
      on virtual input `slice w l' r'`, and on bit emission enter Phase 3.
    - Phase 3: seek physical head to `l + j + 1`, verify `w[l + j]` equals the emitted bit,
      check `j + 1 = r - l` on halt, or increment `j` and return to Phase 2. -/
def verifyPadInvSubroutine (S_ext : WindowLogSpaceSubroutine)
    (Mf : LogSpaceMachine) : WindowLogSpaceSubroutine where
  startState := fun l r => tagPack 3 0 (pack8 (S_ext.startState l r) 0 0 0 0 0 0 0)
  step := fun l r s sym =>
    let (ph, pay) := tagUnpack 3 s
    let (a0, a1, a2, a3, a4, a5, a6, a7) := unpack8 pay
    if ph = 0 then
      match S_ext.step l r a0 sym with
      | .cont ns mv => .cont (tagPack 3 0 (pack8 ns 0 0 0 0 0 0 0)) mv
      | .done none => .done none
      | .done (some (l', r')) =>
          if l ≤ l' ∧ l' ≤ r' ∧ r' ≤ r ∧ r' - l' < r - l then
            .cont (tagPack 3 1 (pack8 l' r' 0 Mf.startState 0 0 0 0)) .stay
          else .done none
    else if ph = 1 then
      if sym = .leftEnd then
        .cont (tagPack 3 2 (pack8 a0 a1 a2 a3 a4 0 0 0)) .stay
      else
        .cont (tagPack 3 1 (pack8 a0 a1 a2 a3 a4 0 0 0)) .left
    else if ph = 2 then
      -- a0=l', a1=r', a2=vHead, a3=fState, a4=j, a5=physH
      let needSeek := 1 ≤ a2 ∧ a2 ≤ a1 - a0
      if needSeek ∧ a5 < a0 + a2 then
        .cont (tagPack 3 2 (pack8 a0 a1 a2 a3 a4 (a5 + 1) 0 0)) .right
      else if needSeek ∧ a0 + a2 < a5 then
        .cont (tagPack 3 2 (pack8 a0 a1 a2 a3 a4 (a5 - 1) 0 0)) .left
      else
        let vSym : TapeSym :=
          if a2 = 0 then .leftEnd else if a1 - a0 < a2 then .rightEnd else sym
        let res := Mf.step a3 vSym
        let vHead' := applyMove (a1 - a0) a2 res.move
        match res.emit with
        | none =>
            if res.halt then
              if a4 = r - l then .done (some (a0, a1)) else .done none
            else
              .cont (tagPack 3 2 (pack8 a0 a1 vHead' res.nextState a4 a5 0 0)) .stay
        | some b =>
            if a4 < r - l then
              .cont (tagPack 3 3 (pack8 a0 a1 vHead' res.nextState a4 a5
                (if b then 1 else 0) (if res.halt then 1 else 0))) .stay
            else .done none
    else
      -- ph = 3: a0=l', a1=r', a2=vHead', a3=fState', a4=j, a5=physH, a6=wantBit, a7=fHalted
      let target := l + a4 + 1
      if a5 < target then
        .cont (tagPack 3 3 (pack8 a0 a1 a2 a3 a4 (a5 + 1) a6 a7)) .right
      else if target < a5 then
        .cont (tagPack 3 3 (pack8 a0 a1 a2 a3 a4 (a5 - 1) a6 a7)) .left
      else
        if sym = .bit (a6 = 1) then
          if a7 = 1 then
            if a4 + 1 = r - l then .done (some (a0, a1)) else .done none
          else
            .cont (tagPack 3 2 (pack8 a0 a1 a2 a3 (a4 + 1) a5 0 0)) .stay
        else .done none

private theorem verifyPadInvSubroutine_seek2 (S_ext : WindowLogSpaceSubroutine)
    (Mf : LogSpaceMachine) (w : Word) (l r l' r' vHead fState j W : Nat)
    (hsub : l' ≤ r' ∧ r' ≤ w.length) (hv1 : 1 ≤ vHead) (hv2 : vHead ≤ r' - l')
    (hW : w.length + 2 ≤ 2 ^ W) (hfS : fState < 2 ^ W) (hj : j ≤ r - l) (hrw : r ≤ w.length) :
    ∀ (d physH : Nat), physH ≤ w.length + 1 →
      (physH + d = l' + vHead ∨ l' + vHead + d = physH) →
      winRunSteps (verifyPadInvSubroutine S_ext Mf) w l r d
        ⟨tagPack 3 2 (pack8 l' r' vHead fState j physH 0 0), physH, none⟩ =
        ⟨tagPack 3 2 (pack8 l' r' vHead fState j (l' + vHead) 0 0), l' + vHead, none⟩ ∧
      ∀ t ≤ d, (winRunSteps (verifyPadInvSubroutine S_ext Mf) w l r t
        ⟨tagPack 3 2 (pack8 l' r' vHead fState j physH 0 0), physH, none⟩).state <
        2 ^ (3 + 8 * W) := by
  have hz := Nat.two_pow_pos W
  intro d; induction d with
  | zero =>
      intro physH hph hdir
      have heq : physH = l' + vHead := by omega
      subst heq
      refine ⟨rfl, fun t ht => ?_⟩
      have ht0 : t = 0 := by omega
      subst ht0
      exact tagPack_lt_two_pow (t := 3) (by omega)
        (pack8_lt_two_pow (by omega) (by omega) (by omega) hfS (by omega) (by omega) hz hz)
  | succ d ih =>
      intro physH hph hdir
      have hb0 : tagPack 3 2 (pack8 l' r' vHead fState j physH 0 0) < 2 ^ (3 + 8 * W) :=
        tagPack_lt_two_pow (t := 3) (by omega)
          (pack8_lt_two_pow (by omega) (by omega) (by omega) hfS (by omega) (by omega) hz hz)
      rcases hdir with hlt_dir | hgt_dir
      · have hlt : physH < l' + vHead := by omega
        have hmv : applyMove w.length physH .right = physH + 1 := by simp [applyMove]; omega
        have hst : winStepCfg (verifyPadInvSubroutine S_ext Mf) w l r
            ⟨tagPack 3 2 (pack8 l' r' vHead fState j physH 0 0), physH, none⟩ =
            ⟨tagPack 3 2 (pack8 l' r' vHead fState j (physH + 1) 0 0), physH + 1, none⟩ := by
          simp [winStepCfg, verifyPadInvSubroutine, tagUnpack_tagPack (t := 3) (by omega : 2 < 8),
            hv1, hv2, hlt, hmv]
        have hrec := ih (physH + 1) (by omega) (Or.inl (by omega))
        exact ⟨by rw [winRunSteps, hst]; exact hrec.1, winRunSteps_succ_sp hst hb0 hrec.2⟩
      · have hgt : l' + vHead < physH := by omega
        have hnlt : ¬ physH < l' + vHead := by omega
        have hmv : applyMove w.length physH .left = physH - 1 := by simp [applyMove]
        have hst : winStepCfg (verifyPadInvSubroutine S_ext Mf) w l r
            ⟨tagPack 3 2 (pack8 l' r' vHead fState j physH 0 0), physH, none⟩ =
            ⟨tagPack 3 2 (pack8 l' r' vHead fState j (physH - 1) 0 0), physH - 1, none⟩ := by
          simp [winStepCfg, verifyPadInvSubroutine, tagUnpack_tagPack (t := 3) (by omega : 2 < 8),
            hv1, hv2, hnlt, hgt, hmv]
        have hrec := ih (physH - 1) (by omega) (Or.inr (by omega))
        exact ⟨by rw [winRunSteps, hst]; exact hrec.1, winRunSteps_succ_sp hst hb0 hrec.2⟩

private theorem verifyPadInvSubroutine_seek3 (S_ext : WindowLogSpaceSubroutine)
    (Mf : LogSpaceMachine) (w : Word) (l r l' r' vHead' fState' j wantBit fHalted W : Nat)
    (hsub : l' ≤ r' ∧ r' ≤ w.length) (hv' : vHead' ≤ r' - l' + 1)
    (hW : w.length + 2 ≤ 2 ^ W) (hfS' : fState' < 2 ^ W)
    (hj : j < r - l) (hrw : r ≤ w.length) (hwb : wantBit < 2 ^ W) (hfh : fHalted < 2 ^ W) :
    ∀ (d physH : Nat), physH ≤ w.length + 1 →
      (physH + d = l + j + 1 ∨ l + j + 1 + d = physH) →
      winRunSteps (verifyPadInvSubroutine S_ext Mf) w l r d
        ⟨tagPack 3 3 (pack8 l' r' vHead' fState' j physH wantBit fHalted), physH, none⟩ =
        ⟨tagPack 3 3 (pack8 l' r' vHead' fState' j (l + j + 1) wantBit fHalted),
          l + j + 1, none⟩ ∧
      ∀ t ≤ d, (winRunSteps (verifyPadInvSubroutine S_ext Mf) w l r t
        ⟨tagPack 3 3 (pack8 l' r' vHead' fState' j physH wantBit fHalted), physH, none⟩).state <
        2 ^ (3 + 8 * W) := by
  intro d; induction d with
  | zero =>
      intro physH hph hdir
      have heq : physH = l + j + 1 := by omega
      subst heq
      refine ⟨rfl, fun t ht => ?_⟩
      have ht0 : t = 0 := by omega
      subst ht0
      exact tagPack_lt_two_pow (t := 3) (by omega)
        (pack8_lt_two_pow (by omega) (by omega) (by omega) hfS' (by omega) (by omega) hwb hfh)
  | succ d ih =>
      intro physH hph hdir
      have hb0 : tagPack 3 3 (pack8 l' r' vHead' fState' j physH wantBit fHalted) <
          2 ^ (3 + 8 * W) :=
        tagPack_lt_two_pow (t := 3) (by omega)
          (pack8_lt_two_pow (by omega) (by omega) (by omega) hfS' (by omega) (by omega) hwb hfh)
      rcases hdir with hlt_dir | hgt_dir
      · have hlt : physH < l + j + 1 := by omega
        have hmv : applyMove w.length physH .right = physH + 1 := by simp [applyMove]; omega
        have hst : winStepCfg (verifyPadInvSubroutine S_ext Mf) w l r
            ⟨tagPack 3 3 (pack8 l' r' vHead' fState' j physH wantBit fHalted), physH, none⟩ =
            ⟨tagPack 3 3 (pack8 l' r' vHead' fState' j (physH + 1) wantBit fHalted),
              physH + 1, none⟩ := by
          simp [winStepCfg, verifyPadInvSubroutine, tagUnpack_tagPack (t := 3) (by omega : 3 < 8),
            hlt, hmv]
        have hrec := ih (physH + 1) (by omega) (Or.inl (by omega))
        exact ⟨by rw [winRunSteps, hst]; exact hrec.1, winRunSteps_succ_sp hst hb0 hrec.2⟩
      · have hgt : l + j + 1 < physH := by omega
        have hnlt : ¬ physH < l + j + 1 := by omega
        have hmv : applyMove w.length physH .left = physH - 1 := by simp [applyMove]
        have hst : winStepCfg (verifyPadInvSubroutine S_ext Mf) w l r
            ⟨tagPack 3 3 (pack8 l' r' vHead' fState' j physH wantBit fHalted), physH, none⟩ =
            ⟨tagPack 3 3 (pack8 l' r' vHead' fState' j (physH - 1) wantBit fHalted),
              physH - 1, none⟩ := by
          simp [winStepCfg, verifyPadInvSubroutine, tagUnpack_tagPack (t := 3) (by omega : 3 < 8),
            hnlt, hgt, hmv]
        have hrec := ih (physH - 1) (by omega) (Or.inr (by omega))
        exact ⟨by rw [winRunSteps, hst]; exact hrec.1, winRunSteps_succ_sp hst hb0 hrec.2⟩

private theorem verifyPadInvSubroutine_rewind (S_ext : WindowLogSpaceSubroutine)
    (Mf : LogSpaceMachine) (w : Word) (l r l' r' W : Nat)
    (hsub : l' ≤ r' ∧ r' ≤ w.length) (hW : w.length + 2 ≤ 2 ^ W) (hM0 : Mf.startState < 2 ^ W) :
    ∀ h : Nat, h ≤ w.length + 1 →
      winRunSteps (verifyPadInvSubroutine S_ext Mf) w l r (h + 1)
        ⟨tagPack 3 1 (pack8 l' r' 0 Mf.startState 0 0 0 0), h, none⟩ =
        ⟨tagPack 3 2 (pack8 l' r' 0 Mf.startState 0 0 0 0), 0, none⟩ ∧
      ∀ t ≤ h + 1, (winRunSteps (verifyPadInvSubroutine S_ext Mf) w l r t
        ⟨tagPack 3 1 (pack8 l' r' 0 Mf.startState 0 0 0 0), h, none⟩).state < 2 ^ (3 + 8 * W) := by
  have hz := Nat.two_pow_pos W
  have hb1 : tagPack 3 1 (pack8 l' r' 0 Mf.startState 0 0 0 0) < 2 ^ (3 + 8 * W) :=
    tagPack_lt_two_pow (t := 3) (by omega)
      (pack8_lt_two_pow (by omega) (by omega) hz hM0 hz hz hz hz)
  have hb2 : tagPack 3 2 (pack8 l' r' 0 Mf.startState 0 0 0 0) < 2 ^ (3 + 8 * W) :=
    tagPack_lt_two_pow (t := 3) (by omega)
      (pack8_lt_two_pow (by omega) (by omega) hz hM0 hz hz hz hz)
  intro h; induction h with
  | zero =>
      intro _
      have hst : winStepCfg (verifyPadInvSubroutine S_ext Mf) w l r
          ⟨tagPack 3 1 (pack8 l' r' 0 Mf.startState 0 0 0 0), 0, none⟩ =
          ⟨tagPack 3 2 (pack8 l' r' 0 Mf.startState 0 0 0 0), 0, none⟩ := by
        simp [winStepCfg, verifyPadInvSubroutine, tagUnpack_tagPack (t := 3) (by omega : 1 < 8),
          readInput, applyMove]
      exact ⟨by simp [winRunSteps, hst], winRunSteps_one_sp hst hb1 hb2⟩
  | succ h ih =>
      intro hle
      have hne : readInput w (h + 1) ≠ .leftEnd := fun e => by
        have := (readInput_eq_leftEnd_iff w (h + 1)).mp e; omega
      have hst : winStepCfg (verifyPadInvSubroutine S_ext Mf) w l r
          ⟨tagPack 3 1 (pack8 l' r' 0 Mf.startState 0 0 0 0), h + 1, none⟩ =
          ⟨tagPack 3 1 (pack8 l' r' 0 Mf.startState 0 0 0 0), h, none⟩ := by
        simp [winStepCfg, verifyPadInvSubroutine, tagUnpack_tagPack (t := 3) (by omega : 1 < 8),
          hne, applyMove]
      have hrec := ih (by omega)
      exact ⟨by rw [winRunSteps, hst]; exact hrec.1, winRunSteps_succ_sp hst hb1 hrec.2⟩

private theorem slice_drop_eq_nil_iff {w : Word} {l r j : Nat}
    (hlr : l ≤ r) (hr : r ≤ w.length) (hj : j ≤ r - l) :
    (slice w l r).drop j = [] ↔ j = r - l := by
  constructor
  · intro h
    have hlen := congrArg List.length h
    simp only [List.length_drop, slice_length hlr hr, List.length_nil] at hlen
    omega
  · intro heq; subst heq
    rw [List.drop_eq_nil_iff, slice_length hlr hr]
    exact Nat.le_refl _

private theorem slice_drop_eq_cons {w : Word} {l r j : Nat}
    (hlr : l ≤ r) (hr : r ≤ w.length) (hj : j < r - l) :
    (slice w l r).drop j = w[l + j]'(by omega) :: (slice w l r).drop (j + 1) := by
  have hjlen : j < (slice w l r).length := by rw [slice_length hlr hr]; exact hj
  have h1 := List.getElem_cons_drop hjlen
  have hg : (slice w l r)[j]? = some (w[l + j]'(by omega)) := by
    rw [slice_getElem? hj, List.getElem?_eq_getElem (by omega)]
  have hg2 : (slice w l r)[j]? = some ((slice w l r)[j]'hjlen) := List.getElem?_eq_getElem hjlen
  rw [hg2] at hg
  injection hg with helem
  rw [← helem]; exact h1.symm

private theorem winRunSteps_one_eq {S : WindowLogSpaceSubroutine} {w : Word} {l r : Nat}
    {c0 c1 : WinCfg} (hst : winStepCfg S w l r c0 = c1) :
    winRunSteps S w l r 1 c0 = c1 := by
  simp [winRunSteps, hst]

private theorem verifyPadInvSubroutine_phase23 (S_ext : WindowLogSpaceSubroutine)
    (Mf : LogSpaceMachine) (w : Word) (l r l' r' W : Nat)
    (hbounds : l ≤ l' ∧ l' ≤ r' ∧ r' ≤ r) (hrw : r ≤ w.length) (hW : w.length + 2 ≤ 2 ^ W) :
    let u := slice w l' r'
    ∀ (remT : Nat) (fCfg : Cfg) (j physH : Nat),
      fCfg.halted = false → fCfg.head ≤ u.length + 1 → j ≤ r - l → physH ≤ w.length + 1 →
      (runSteps Mf u remT fCfg).1.halted = true →
      (∀ t ≤ remT, (runSteps Mf u t fCfg).1.state < 2 ^ W) →
      ∃ T : Nat,
        (winRunSteps (verifyPadInvSubroutine S_ext Mf) w l r T
          ⟨tagPack 3 2 (pack8 l' r' fCfg.head fCfg.state j physH 0 0), physH, none⟩).result =
          some (if (runSteps Mf u remT fCfg).2 = (slice w l r).drop j then some (l', r') else none) ∧
        ∀ t ≤ T, (winRunSteps (verifyPadInvSubroutine S_ext Mf) w l r t
          ⟨tagPack 3 2 (pack8 l' r' fCfg.head fCfg.state j physH 0 0), physH, none⟩).state <
          2 ^ (3 + 8 * W) := by
  intro u; have hz := Nat.two_pow_pos W
  have huLen : u.length = r' - l' := slice_length hbounds.2.1 (Nat.le_trans hbounds.2.2 hrw)
  have h1ltW : 1 < 2 ^ W := by omega
  intro remT; induction remT with
  | zero => intro fCfg _ _ hnot _ _ _ hh; simp [runSteps] at hh; rw [hnot] at hh; cases hh
  | succ remT ih =>
      intro fCfg j physH hnot hhead hj hph hhalt hsp
      have hfS0 : fCfg.state < 2 ^ W := hsp 0 (Nat.zero_le _)
      have hhead' : fCfg.head ≤ r' - l' + 1 := by omega
      have hseek_ready : ∃ d phys₁, phys₁ ≤ w.length + 1 ∧
          winRunSteps (verifyPadInvSubroutine S_ext Mf) w l r d
            ⟨tagPack 3 2 (pack8 l' r' fCfg.head fCfg.state j physH 0 0), physH, none⟩ =
            ⟨tagPack 3 2 (pack8 l' r' fCfg.head fCfg.state j phys₁ 0 0), phys₁, none⟩ ∧
          (∀ t ≤ d, (winRunSteps (verifyPadInvSubroutine S_ext Mf) w l r t
            ⟨tagPack 3 2 (pack8 l' r' fCfg.head fCfg.state j physH 0 0), physH, none⟩).state <
            2 ^ (3 + 8 * W)) ∧
          (1 ≤ fCfg.head ∧ fCfg.head ≤ r' - l' → phys₁ = l' + fCfg.head) := by
        by_cases hmid : 1 ≤ fCfg.head ∧ fCfg.head ≤ r' - l'
        · by_cases hle : physH ≤ l' + fCfg.head
          · have hsk := verifyPadInvSubroutine_seek2 S_ext Mf w l r l' r' fCfg.head fCfg.state j W
              ⟨hbounds.2.1, Nat.le_trans hbounds.2.2 hrw⟩ hmid.1 hmid.2 hW hfS0 hj hrw
              (l' + fCfg.head - physH) physH hph (Or.inl (by omega))
            exact ⟨_, l' + fCfg.head, by omega, hsk.1, hsk.2, fun _ => rfl⟩
          · have hsk := verifyPadInvSubroutine_seek2 S_ext Mf w l r l' r' fCfg.head fCfg.state j W
              ⟨hbounds.2.1, Nat.le_trans hbounds.2.2 hrw⟩ hmid.1 hmid.2 hW hfS0 hj hrw
              (physH - (l' + fCfg.head)) physH hph (Or.inr (by omega))
            exact ⟨_, l' + fCfg.head, by omega, hsk.1, hsk.2, fun _ => rfl⟩
        · refine ⟨0, physH, hph, rfl, fun t ht => ?_, fun h => absurd h hmid⟩
          have ht0 : t = 0 := by omega
          subst ht0
          exact tagPack_lt_two_pow (t := 3) (by omega)
            (pack8_lt_two_pow (by omega) (by omega) (by omega) hfS0 (by omega) (by omega) hz hz)
      rcases hseek_ready with ⟨d, phys₁, hph1, hsk_eq, hsk_sp, hphys1_eq⟩
      let vSym := readInput u fCfg.head
      have hvSym_eq :
          (if fCfg.head = 0 then TapeSym.leftEnd
           else if r' - l' < fCfg.head then TapeSym.rightEnd
           else readInput w phys₁) = vSym := by
        by_cases h0 : fCfg.head = 0
        · simp [vSym, h0, readInput]
        · by_cases hgt : r' - l' < fCfg.head
          · simp only [h0, hgt, ↓reduceIte, vSym]
            cases hf : fCfg.head with
            | zero => omega
            | succ k =>
                simp only [readInput]
                rw [List.getElem?_eq_none (by omega)]
          · have hmid : 1 ≤ fCfg.head ∧ fCfg.head ≤ r' - l' := by omega
            simp only [h0, hgt, ↓reduceIte, vSym, hphys1_eq hmid]
            exact (slice_readInput hmid.1 hmid.2).symm
      have hnot_lt : ¬ ((1 ≤ fCfg.head ∧ fCfg.head ≤ r' - l') ∧ phys₁ < l' + fCfg.head) := by
        intro h; have := hphys1_eq h.1; omega
      have hnot_gt : ¬ ((1 ≤ fCfg.head ∧ fCfg.head ≤ r' - l') ∧ l' + fCfg.head < phys₁) := by
        intro h; have := hphys1_eq h.1; omega
      let res := Mf.step fCfg.state vSym
      let fCfg₁ : Cfg := ⟨res.nextState, applyMove u.length fCfg.head res.move, res.halt⟩
      have hstepF : stepCfg Mf u fCfg = (fCfg₁, res.emit) := by simp [stepCfg, hnot, res, fCfg₁, vSym]
      have hrunF : runSteps Mf u (remT + 1) fCfg =
          let rr := runSteps Mf u remT fCfg₁
          match res.emit with | none => (rr.1, rr.2) | some b => (rr.1, b :: rr.2) := by
        cases hE : res.emit <;> simp [runSteps, hstepF, hE]
      have hhalt₁ : (runSteps Mf u remT fCfg₁).1.halted = true := by
        rw [hrunF] at hhalt; cases hE : res.emit <;> simp only [hE] at hhalt <;> exact hhalt
      have hsp₁ : ∀ t ≤ remT, (runSteps Mf u t fCfg₁).1.state < 2 ^ W := fun t ht => by
        have hs := hsp (t + 1) (Nat.succ_le_succ ht); simp only [runSteps, hstepF] at hs
        cases hE : res.emit <;> simp only [hE] at hs <;> exact hs
      have hfS1 : fCfg₁.state < 2 ^ W := hsp₁ 0 (Nat.zero_le _)
      have hhead₁ : fCfg₁.head ≤ u.length + 1 := applyMove_le hhead _
      have hb_mid : tagPack 3 2 (pack8 l' r' fCfg.head fCfg.state j phys₁ 0 0) < 2 ^ (3 + 8 * W) :=
        tagPack_lt_two_pow (t := 3) (by omega)
          (pack8_lt_two_pow (by omega) (by omega) (by omega) hfS0 (by omega) (by omega) hz hz)
      have hmv_eq : applyMove (r' - l') fCfg.head res.move = fCfg₁.head := by
        simp [fCfg₁, huLen]
      cases hEmit : res.emit with
      | none =>
          have hEmit' : (Mf.step fCfg.state vSym).emit = none := hEmit
          cases hHalt : res.halt with
          | true =>
              have hHalt' : (Mf.step fCfg.state vSym).halt = true := hHalt
              have hnil : (runSteps Mf u (remT + 1) fCfg).2 = [] := by
                have h1 : fCfg₁.halted = true := hHalt
                rw [hrunF, hEmit]; dsimp only; rw [runSteps_halted h1 remT]
              have hiff : ([] = (slice w l r).drop j) ↔ j = r - l := by
                rw [eq_comm]; exact slice_drop_eq_nil_iff (by omega) hrw hj
              have hst : winStepCfg (verifyPadInvSubroutine S_ext Mf) w l r
                  ⟨tagPack 3 2 (pack8 l' r' fCfg.head fCfg.state j phys₁ 0 0), phys₁, none⟩ =
                  ⟨tagPack 3 2 (pack8 l' r' fCfg.head fCfg.state j phys₁ 0 0), phys₁,
                    some (if j = r - l then some (l', r') else none)⟩ := by
                by_cases hjr : j = r - l
                · simp [winStepCfg, verifyPadInvSubroutine,
                    tagUnpack_tagPack (t := 3) (by omega : 2 < 8),
                    hnot_lt, hnot_gt, hvSym_eq, hEmit', hHalt', hjr]
                · simp [winStepCfg, verifyPadInvSubroutine,
                    tagUnpack_tagPack (t := 3) (by omega : 2 < 8),
                    hnot_lt, hnot_gt, hvSym_eq, hEmit', hHalt', hjr]
              have hch := winRunSteps_chain hsk_eq (winRunSteps_one_eq hst) hsk_sp
                (winRunSteps_one_sp hst hb_mid hb_mid)
              refine ⟨d + 1, ?_, hch.2⟩
              rw [hch.1, hnil]; dsimp only
              by_cases hjr : j = r - l
              · simp [hjr, hiff.mpr hjr]
              · have hne : ¬ ([] = (slice w l r).drop j) := fun he => hjr (hiff.mp he)
                simp [hjr, hne]
          | false =>
              have hHalt' : (Mf.step fCfg.state vSym).halt = false := hHalt
              have houtEq : (runSteps Mf u (remT + 1) fCfg).2 = (runSteps Mf u remT fCfg₁).2 := by
                rw [hrunF, hEmit]
              have hst : winStepCfg (verifyPadInvSubroutine S_ext Mf) w l r
                  ⟨tagPack 3 2 (pack8 l' r' fCfg.head fCfg.state j phys₁ 0 0), phys₁, none⟩ =
                  ⟨tagPack 3 2 (pack8 l' r' fCfg₁.head fCfg₁.state j phys₁ 0 0), phys₁, none⟩ := by
                simp [winStepCfg, verifyPadInvSubroutine,
                  tagUnpack_tagPack (t := 3) (by omega : 2 < 8), hnot_lt, hnot_gt, hvSym_eq,
                  hEmit', hHalt', huLen, fCfg₁, res, applyMove]
              rcases ih fCfg₁ j phys₁ hHalt hhead₁ hj hph1 hhalt₁ hsp₁ with ⟨T2, hT2_res, hT2_sp⟩
              have hc1 := winRunSteps_chain hsk_eq (winRunSteps_one_eq hst) hsk_sp
                (winRunSteps_one_sp hst hb_mid
                  (tagPack_lt_two_pow (t := 3) (by omega)
                    (pack8_lt_two_pow (by omega) (by omega) (by omega) hfS1 (by omega) (by omega) hz hz)))
              refine ⟨(d + 1) + T2, ?_, fun t ht => ?_⟩
              · rw [winRunSteps_add, hc1.1, houtEq]; exact hT2_res
              · by_cases hle : t ≤ d + 1
                · exact hc1.2 t hle
                · rw [show t = (d + 1) + (t - (d + 1)) by omega, winRunSteps_add, hc1.1]
                  exact hT2_sp (t - (d + 1)) (by omega)
      | some b =>
          have hEmit' : (Mf.step fCfg.state vSym).emit = some b := hEmit
          by_cases hjlt : j < r - l
          · have hdropCons := slice_drop_eq_cons (by omega : l ≤ r) hrw hjlt
            have hst23 : winStepCfg (verifyPadInvSubroutine S_ext Mf) w l r
                ⟨tagPack 3 2 (pack8 l' r' fCfg.head fCfg.state j phys₁ 0 0), phys₁, none⟩ =
                ⟨tagPack 3 3 (pack8 l' r' fCfg₁.head fCfg₁.state j phys₁
                  (if b then 1 else 0) (if res.halt then 1 else 0)), phys₁, none⟩ := by
              simp [winStepCfg, verifyPadInvSubroutine,
                tagUnpack_tagPack (t := 3) (by omega : 2 < 8), hnot_lt, hnot_gt, hvSym_eq,
                hEmit', hjlt, huLen, fCfg₁, res, applyMove]
            have hwb : (if b then 1 else 0) < 2 ^ W := by split <;> omega
            have hfh : (if res.halt then 1 else 0) < 2 ^ W := by split <;> omega
            have hb3_0 : tagPack 3 3 (pack8 l' r' fCfg₁.head fCfg₁.state j phys₁
                (if b then 1 else 0) (if res.halt then 1 else 0)) < 2 ^ (3 + 8 * W) :=
              tagPack_lt_two_pow (t := 3) (by omega)
                (pack8_lt_two_pow (by omega) (by omega) (by omega) hfS1 (by omega) (by omega) hwb hfh)
            have hc1 := winRunSteps_chain hsk_eq (winRunSteps_one_eq hst23) hsk_sp
              (winRunSteps_one_sp hst23 hb_mid hb3_0)
            have hseek3 : ∃ d3,
                winRunSteps (verifyPadInvSubroutine S_ext Mf) w l r d3
                  ⟨tagPack 3 3 (pack8 l' r' fCfg₁.head fCfg₁.state j phys₁
                    (if b then 1 else 0) (if res.halt then 1 else 0)), phys₁, none⟩ =
                  ⟨tagPack 3 3 (pack8 l' r' fCfg₁.head fCfg₁.state j (l + j + 1)
                    (if b then 1 else 0) (if res.halt then 1 else 0)), l + j + 1, none⟩ ∧
                ∀ t ≤ d3, (winRunSteps (verifyPadInvSubroutine S_ext Mf) w l r t
                  ⟨tagPack 3 3 (pack8 l' r' fCfg₁.head fCfg₁.state j phys₁
                    (if b then 1 else 0) (if res.halt then 1 else 0)), phys₁, none⟩).state <
                  2 ^ (3 + 8 * W) := by
              by_cases hle3 : phys₁ ≤ l + j + 1
              · exact ⟨l + j + 1 - phys₁, verifyPadInvSubroutine_seek3 S_ext Mf w l r l' r'
                  fCfg₁.head fCfg₁.state j (if b then 1 else 0) (if res.halt then 1 else 0) W
                  ⟨hbounds.2.1, Nat.le_trans hbounds.2.2 hrw⟩ (by omega) hW hfS1 hjlt hrw hwb hfh
                  (l + j + 1 - phys₁) phys₁ hph1 (Or.inl (by omega))⟩
              · exact ⟨phys₁ - (l + j + 1), verifyPadInvSubroutine_seek3 S_ext Mf w l r l' r'
                  fCfg₁.head fCfg₁.state j (if b then 1 else 0) (if res.halt then 1 else 0) W
                  ⟨hbounds.2.1, Nat.le_trans hbounds.2.2 hrw⟩ (by omega) hW hfS1 hjlt hrw hwb hfh
                  (phys₁ - (l + j + 1)) phys₁ hph1 (Or.inr (by omega))⟩
            rcases hseek3 with ⟨d3, hsk3_eq, hsk3_sp⟩
            have hc2 := winRunSteps_chain hc1.1 hsk3_eq hc1.2 hsk3_sp
            have hreadW : readInput w (l + j + 1) = .bit (w[l + j]'(by omega)) := by
              simp [readInput, List.getElem?_eq_getElem (by omega : l + j < w.length)]
            have hwb_eq : (decide ((if b then 1 else 0) = 1)) = b := by cases b <;> rfl
            have hb3_1 : tagPack 3 3 (pack8 l' r' fCfg₁.head fCfg₁.state j (l + j + 1)
                (if b then 1 else 0) (if res.halt then 1 else 0)) < 2 ^ (3 + 8 * W) :=
              tagPack_lt_two_pow (t := 3) (by omega)
                (pack8_lt_two_pow (by omega) (by omega) (by omega) hfS1 (by omega) (by omega) hwb hfh)
            by_cases hbitEq : w[l + j]'(by omega) = b
            · have hsymMatch : readInput w (l + j + 1) = .bit (decide ((if b then 1 else 0) = 1)) := by
                rw [hreadW, hwb_eq, hbitEq]
              cases hHalt : res.halt with
              | true =>
                  have hremNil : (runSteps Mf u remT fCfg₁).2 = [] := by
                    have h1 : fCfg₁.halted = true := hHalt
                    rw [runSteps_halted h1 remT]
                  have houtEq : (runSteps Mf u (remT + 1) fCfg).2 = [b] := by
                    rw [hrunF, hEmit]; dsimp only; rw [hremNil]
                  have hst3 : winStepCfg (verifyPadInvSubroutine S_ext Mf) w l r
                      ⟨tagPack 3 3 (pack8 l' r' fCfg₁.head fCfg₁.state j (l + j + 1)
                        (if b then 1 else 0) (if res.halt then 1 else 0)), l + j + 1, none⟩ =
                      ⟨tagPack 3 3 (pack8 l' r' fCfg₁.head fCfg₁.state j (l + j + 1)
                        (if b then 1 else 0) (if res.halt then 1 else 0)), l + j + 1,
                        some (if j + 1 = r - l then some (l', r') else none)⟩ := by
                    by_cases hj1 : j + 1 = r - l
                    · simp [winStepCfg, verifyPadInvSubroutine,
                        tagUnpack_tagPack (t := 3) (by omega : 3 < 8), hsymMatch, hHalt, hj1]
                    · simp [winStepCfg, verifyPadInvSubroutine,
                        tagUnpack_tagPack (t := 3) (by omega : 3 < 8), hsymMatch, hHalt, hj1]
                  have hc3 := winRunSteps_chain hc2.1 (winRunSteps_one_eq hst3) hc2.2
                    (winRunSteps_one_sp hst3 hb3_1 hb3_1)
                  refine ⟨((d + 1) + d3) + 1, ?_, hc3.2⟩
                  rw [hc3.1, houtEq, hdropCons, hbitEq]; dsimp only
                  have hiff : ([b] = b :: (slice w l r).drop (j + 1)) ↔ j + 1 = r - l := by
                    constructor
                    · intro h; injection h with _ ht
                      exact (slice_drop_eq_nil_iff (by omega) hrw (by omega)).mp ht.symm
                    · intro h
                      rw [(slice_drop_eq_nil_iff (by omega) hrw (by omega)).mpr h]
                  by_cases hj1 : j + 1 = r - l
                  · simp [hj1, hiff.mpr hj1]
                  · have hne : ¬ ([b] = b :: (slice w l r).drop (j + 1)) := fun h => hj1 (hiff.mp h)
                    simp [hj1, hne]
              | false =>
                  have hst3 : winStepCfg (verifyPadInvSubroutine S_ext Mf) w l r
                      ⟨tagPack 3 3 (pack8 l' r' fCfg₁.head fCfg₁.state j (l + j + 1)
                        (if b then 1 else 0) (if res.halt then 1 else 0)), l + j + 1, none⟩ =
                      ⟨tagPack 3 2 (pack8 l' r' fCfg₁.head fCfg₁.state (j + 1) (l + j + 1) 0 0),
                        l + j + 1, none⟩ := by
                    simp [winStepCfg, verifyPadInvSubroutine,
                      tagUnpack_tagPack (t := 3) (by omega : 3 < 8), hsymMatch, hHalt, applyMove]
                  have hb2_next : tagPack 3 2 (pack8 l' r' fCfg₁.head fCfg₁.state (j + 1)
                      (l + j + 1) 0 0) < 2 ^ (3 + 8 * W) :=
                    tagPack_lt_two_pow (t := 3) (by omega)
                      (pack8_lt_two_pow (by omega) (by omega) (by omega) hfS1 (by omega) (by omega) hz hz)
                  have hc3 := winRunSteps_chain hc2.1 (winRunSteps_one_eq hst3) hc2.2
                    (winRunSteps_one_sp hst3 hb3_1 hb2_next)
                  rcases ih fCfg₁ (j + 1) (l + j + 1) hHalt hhead₁ (by omega) (by omega) hhalt₁ hsp₁ with
                    ⟨T2, hT2_res, hT2_sp⟩
                  refine ⟨(((d + 1) + d3) + 1) + T2, ?_, fun t ht => ?_⟩
                  · rw [winRunSteps_add, hc3.1, hrunF, hEmit, hdropCons, hbitEq]; dsimp only
                    have hiff : (b :: (runSteps Mf u remT fCfg₁).2 = b :: (slice w l r).drop (j + 1)) ↔
                        ((runSteps Mf u remT fCfg₁).2 = (slice w l r).drop (j + 1)) := by
                      constructor
                      · intro h; injection h
                      · intro h; rw [h]
                    rw [hT2_res]
                    by_cases heq : (runSteps Mf u remT fCfg₁).2 = (slice w l r).drop (j + 1)
                    · simp [heq]
                    · have hne : ¬ (b :: (runSteps Mf u remT fCfg₁).2 = b :: (slice w l r).drop (j + 1)) :=
                        fun h => heq (hiff.mp h)
                      simp [heq, hne]
                  · by_cases hle : t ≤ ((d + 1) + d3) + 1
                    · exact hc3.2 t hle
                    · rw [show t = (((d + 1) + d3) + 1) + (t - (((d + 1) + d3) + 1)) by omega,
                        winRunSteps_add, hc3.1]
                      exact hT2_sp (t - (((d + 1) + d3) + 1)) (by omega)
            · have hst3 : winStepCfg (verifyPadInvSubroutine S_ext Mf) w l r
                  ⟨tagPack 3 3 (pack8 l' r' fCfg₁.head fCfg₁.state j (l + j + 1)
                    (if b then 1 else 0) (if res.halt then 1 else 0)), l + j + 1, none⟩ =
                  ⟨tagPack 3 3 (pack8 l' r' fCfg₁.head fCfg₁.state j (l + j + 1)
                    (if b then 1 else 0) (if res.halt then 1 else 0)), l + j + 1, some none⟩ := by
                cases hbVal : b <;> simp [winStepCfg, verifyPadInvSubroutine,
                  tagUnpack_tagPack (t := 3) (by omega : 3 < 8), hreadW, hbVal] at hbitEq ⊢ <;>
                  simp [hbitEq]
              have hc3 := winRunSteps_chain hc2.1 (winRunSteps_one_eq hst3) hc2.2
                (winRunSteps_one_sp hst3 hb3_1 hb3_1)
              have hneOut : (runSteps Mf u (remT + 1) fCfg).2 ≠ (slice w l r).drop j := by
                rw [hrunF, hEmit, hdropCons]; dsimp only; intro h; injection h with hb _
                exact hbitEq hb.symm
              exact ⟨((d + 1) + d3) + 1, by rw [hc3.1]; simp [hneOut], hc3.2⟩
          · have hjEq : j = r - l := by omega
            have hdropNil : (slice w l r).drop j = [] :=
              (slice_drop_eq_nil_iff (by omega) hrw hj).mpr hjEq
            have hneOut : (runSteps Mf u (remT + 1) fCfg).2 ≠ (slice w l r).drop j := by
              rw [hrunF, hEmit, hdropNil]; dsimp only; intro h; cases h
            have hstFail : winStepCfg (verifyPadInvSubroutine S_ext Mf) w l r
                ⟨tagPack 3 2 (pack8 l' r' fCfg.head fCfg.state j phys₁ 0 0), phys₁, none⟩ =
                ⟨tagPack 3 2 (pack8 l' r' fCfg.head fCfg.state j phys₁ 0 0), phys₁, some none⟩ := by
              simp [winStepCfg, verifyPadInvSubroutine,
                tagUnpack_tagPack (t := 3) (by omega : 2 < 8), hnot_lt, hnot_gt, hvSym_eq,
                hEmit', hjlt]
            have hch := winRunSteps_chain hsk_eq (winRunSteps_one_eq hstFail) hsk_sp
              (winRunSteps_one_sp hstFail hb_mid hb_mid)
            exact ⟨d + 1, by rw [hch.1]; simp [hneOut], hch.2⟩

private theorem verifyPadInvSubroutine_phase0 (S_ext : WindowLogSpaceSubroutine)
    (Mf : LogSpaceMachine) (f : Word → Word) (w : Word) (l r W : Nat)
    (_hlr : l ≤ r) (hrw : r ≤ w.length) (hW : w.length + 2 ≤ 2 ^ W)
    (hMfW : ∀ u : Word, u.length ≤ w.length →
      (∀ t : Nat, (runSteps Mf u t (initCfg Mf)).1.state < 2 ^ W) ∧
      ∃ T : Nat, (runSteps Mf u T (initCfg Mf)).1.halted = true ∧
        (runSteps Mf u T (initCfg Mf)).2 = f u) :
    ∀ (extT : Nat) (eCfg : WinCfg) (res : Option (Nat × Nat)),
      eCfg.result = none → eCfg.head ≤ w.length + 1 →
      (winRunSteps S_ext w l r extT eCfg).result = some res →
      (∀ t ≤ extT, (winRunSteps S_ext w l r t eCfg).state < 2 ^ W) →
      ∃ T : Nat,
        (winRunSteps (verifyPadInvSubroutine S_ext Mf) w l r T
          ⟨tagPack 3 0 (pack8 eCfg.state 0 0 0 0 0 0 0), eCfg.head, none⟩).result =
          some (match res with
            | none => none
            | some (l', r') =>
                if l ≤ l' ∧ l' ≤ r' ∧ r' ≤ r ∧ r' - l' < r - l ∧
                    f (slice w l' r') = slice w l r then some (l', r') else none) ∧
        ∀ t ≤ T, (winRunSteps (verifyPadInvSubroutine S_ext Mf) w l r t
          ⟨tagPack 3 0 (pack8 eCfg.state 0 0 0 0 0 0 0), eCfg.head, none⟩).state <
          2 ^ (3 + 8 * W) := by
  have hz := Nat.two_pow_pos W
  intro extT; induction extT with
  | zero => intro eCfg _ hnone _ hres; simp [winRunSteps] at hres; rw [hnone] at hres; cases hres
  | succ extT ih =>
      intro eCfg res hnone hhead hres hsp
      have heS0 : eCfg.state < 2 ^ W := hsp 0 (Nat.zero_le _)
      have hb0 : tagPack 3 0 (pack8 eCfg.state 0 0 0 0 0 0 0) < 2 ^ (3 + 8 * W) :=
        tagPack_lt_two_pow (t := 3) (by omega) (pack8_lt_two_pow heS0 hz hz hz hz hz hz hz)
      cases hact : S_ext.step l r eCfg.state (readInput w eCfg.head) with
      | cont ns mv =>
          let eCfg₁ : WinCfg := ⟨ns, applyMove w.length eCfg.head mv, none⟩
          have hwstep : winStepCfg S_ext w l r eCfg = eCfg₁ := by simp [winStepCfg, hnone, hact, eCfg₁]
          rcases ih eCfg₁ res rfl (applyMove_le hhead mv) (by simpa [winRunSteps, hwstep] using hres)
            (fun t ht => by simpa [winRunSteps, hwstep] using hsp (t + 1) (Nat.succ_le_succ ht)) with
            ⟨T, hTres, hTsp⟩
          have hst : winStepCfg (verifyPadInvSubroutine S_ext Mf) w l r
              ⟨tagPack 3 0 (pack8 eCfg.state 0 0 0 0 0 0 0), eCfg.head, none⟩ =
              ⟨tagPack 3 0 (pack8 ns 0 0 0 0 0 0 0), eCfg₁.head, none⟩ := by
            simp [winStepCfg, verifyPadInvSubroutine, tagUnpack_tagPack (t := 3) (by omega : 0 < 8),
              hact, eCfg₁]
          exact ⟨T + 1, by rw [winRunSteps, hst]; exact hTres, winRunSteps_succ_sp hst hb0 hTsp⟩
      | done r0 =>
          have hwstep : winStepCfg S_ext w l r eCfg = ⟨eCfg.state, eCfg.head, some r0⟩ := by
            simp [winStepCfg, hnone, hact]
          have hr_eq : r0 = res := by
            rw [winRunSteps, hwstep,
              winRunSteps_done (cfg := ⟨eCfg.state, eCfg.head, some r0⟩) (res := r0) rfl] at hres
            injection hres
          subst hr_eq
          cases r0 with
          | none =>
              have hst : winStepCfg (verifyPadInvSubroutine S_ext Mf) w l r
                  ⟨tagPack 3 0 (pack8 eCfg.state 0 0 0 0 0 0 0), eCfg.head, none⟩ =
                  ⟨tagPack 3 0 (pack8 eCfg.state 0 0 0 0 0 0 0), eCfg.head, some none⟩ := by
                simp [winStepCfg, verifyPadInvSubroutine,
                  tagUnpack_tagPack (t := 3) (by omega : 0 < 8), hact]
              exact ⟨1, by simp [winRunSteps, hst], winRunSteps_one_sp hst hb0 hb0⟩
          | some p =>
              rcases p with ⟨l', r'⟩
              by_cases hb : l ≤ l' ∧ l' ≤ r' ∧ r' ≤ r ∧ r' - l' < r - l
              · have hst01 : winStepCfg (verifyPadInvSubroutine S_ext Mf) w l r
                    ⟨tagPack 3 0 (pack8 eCfg.state 0 0 0 0 0 0 0), eCfg.head, none⟩ =
                    ⟨tagPack 3 1 (pack8 l' r' 0 Mf.startState 0 0 0 0), eCfg.head, none⟩ := by
                  simp [winStepCfg, verifyPadInvSubroutine,
                    tagUnpack_tagPack (t := 3) (by omega : 0 < 8), hact, hb, applyMove]
                have huLen : (slice w l' r').length ≤ w.length := by
                  rw [slice_length hb.2.1 (Nat.le_trans hb.2.2.1 hrw)]; omega
                rcases hMfW (slice w l' r') huLen with ⟨hMsp, Tf, hTf_halt, hTf_out⟩
                have hM0 : Mf.startState < 2 ^ W := hMsp 0
                have hb1 : tagPack 3 1 (pack8 l' r' 0 Mf.startState 0 0 0 0) < 2 ^ (3 + 8 * W) :=
                  tagPack_lt_two_pow (t := 3) (by omega)
                    (pack8_lt_two_pow (by omega) (by omega) hz hM0 hz hz hz hz)
                have hrew := verifyPadInvSubroutine_rewind S_ext Mf w l r l' r' W
                  ⟨hb.2.1, Nat.le_trans hb.2.2.1 hrw⟩ hW hM0 eCfg.head hhead
                have hc1 := winRunSteps_chain (winRunSteps_one_eq hst01) hrew.1
                  (winRunSteps_one_sp hst01 hb0 hb1) hrew.2
                rcases verifyPadInvSubroutine_phase23 S_ext Mf w l r l' r' W
                    ⟨hb.1, hb.2.1, hb.2.2.1⟩ hrw hW Tf (initCfg Mf) 0 0 rfl (Nat.zero_le _)
                    (Nat.zero_le _) (Nat.zero_le _) hTf_halt (fun t _ => hMsp t) with
                  ⟨T2, hT2_res, hT2_sp⟩
                refine ⟨(1 + (eCfg.head + 1)) + T2, ?_, fun t ht => ?_⟩
                · rw [winRunSteps_add, hc1.1]
                  change (winRunSteps (verifyPadInvSubroutine S_ext Mf) w l r T2
                    ⟨tagPack 3 2 (pack8 l' r' (initCfg Mf).head (initCfg Mf).state 0 0 0 0), 0, none⟩).result = _
                  rw [hT2_res, hTf_out, List.drop_zero]
                  by_cases hfeq : f (slice w l' r') = slice w l r
                  · simp [hb, hfeq]
                  · simp [hb, hfeq]
                · by_cases hle : t ≤ 1 + (eCfg.head + 1)
                  · exact hc1.2 t hle
                  · rw [show t = (1 + (eCfg.head + 1)) + (t - (1 + (eCfg.head + 1))) by omega,
                      winRunSteps_add, hc1.1]
                    exact hT2_sp (t - (1 + (eCfg.head + 1))) (by omega)
              · have hst : winStepCfg (verifyPadInvSubroutine S_ext Mf) w l r
                    ⟨tagPack 3 0 (pack8 eCfg.state 0 0 0 0 0 0 0), eCfg.head, none⟩ =
                    ⟨tagPack 3 0 (pack8 eCfg.state 0 0 0 0 0 0 0), eCfg.head, some none⟩ := by
                  simp [winStepCfg, verifyPadInvSubroutine,
                    tagUnpack_tagPack (t := 3) (by omega : 0 < 8), hact, hb]
                have hneg : ¬ (l ≤ l' ∧ l' ≤ r' ∧ r' ≤ r ∧ r' - l' < r - l ∧
                    f (slice w l' r') = slice w l r) := fun h => hb ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
                exact ⟨1, by simp [winRunSteps, hst, hneg], winRunSteps_one_sp hst hb0 hb0⟩

/-- `verifyPadInvFn ext f` is computable by a windowed `O(log |w|)` subroutine whenever
    `ext` is windowed `O(log |w|)` and `f ∈ FL`. -/
theorem windowLogSpaceFn_verifyPadInv {ext : Word → Nat → Nat → Option (Nat × Nat)}
    {f : Word → Word} (hext : WindowLogSpaceFn ext) (hf : LogSpaceFn f) :
    WindowLogSpaceFn (verifyPadInvFn ext f) := by
  rcases hext with ⟨S_ext, ce, de, hSe⟩
  rcases hf with ⟨Mf, cf, df, hMf⟩
  let C := max 1 (max ce cf)
  let D := max 1 (max de df)
  refine ⟨verifyPadInvSubroutine S_ext Mf, 8 * C, 3 + 8 * D, fun w l r hlr hrw => ?_⟩
  let W := C * Nat.log2 (w.length + 2) + D
  have hWlen : w.length + 2 ≤ 2 ^ W := by
    have hC : 1 ≤ C := Nat.le_max_left _ _
    have hD : 1 ≤ D := Nat.le_max_left _ _
    have hm := Nat.mul_le_mul_right (Nat.log2 (w.length + 2)) hC
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le (lt_two_pow_log2_succ (w.length + 2))
      (Nat.pow_le_pow_right (by omega) (by dsimp [W]; omega)))
  have hWe_le : workSpaceLimit ce de w.length ≤ W := by
    have hC : ce ≤ C := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have hD : de ≤ D := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have hm := Nat.mul_le_mul_right (Nat.log2 (w.length + 2)) hC
    dsimp [W, workSpaceLimit]; omega
  have hMfW : ∀ u : Word, u.length ≤ w.length →
      (∀ t : Nat, (runSteps Mf u t (initCfg Mf)).1.state < 2 ^ W) ∧
      ∃ T : Nat, (runSteps Mf u T (initCfg Mf)).1.halted = true ∧
        (runSteps Mf u T (initCfg Mf)).2 = f u := fun u hu => by
    have hCf : cf ≤ C := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    have hDf : df ≤ D := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    have hlog := log2_mono (Nat.add_le_add_right hu 2)
    have hWu_le : workSpaceLimit cf df u.length ≤ W := by
      have hm1 := Nat.mul_le_mul_left cf hlog
      have hm2 := Nat.mul_le_mul_right (Nat.log2 (w.length + 2)) hCf
      dsimp [W, workSpaceLimit]; omega
    rcases hMf u with ⟨hsp, T, hTh, hTo⟩
    exact ⟨fun t => Nat.lt_of_lt_of_le (hsp t) (Nat.pow_le_pow_right (by omega) hWu_le), T, hTh, hTo⟩
  rcases hSe w l r hlr hrw with ⟨heSp, extT, heDone⟩
  rcases verifyPadInvSubroutine_phase0 S_ext Mf f w l r W hlr hrw hWlen hMfW
      extT (winInitCfg S_ext l r) (ext w l r) rfl (Nat.zero_le _) heDone
      (fun t _ => Nat.lt_of_lt_of_le (heSp t) (Nat.pow_le_pow_right (by omega) hWe_le)) with
    ⟨T, hTdone, hTsp⟩
  have hlim : 3 + 8 * W = workSpaceLimit (8 * C) (3 + 8 * D) w.length := by
    dsimp [W, workSpaceLimit]; rw [Nat.mul_add, Nat.mul_assoc]; omega
  have hTdone' : (winRunSteps (verifyPadInvSubroutine S_ext Mf) w l r T
      (winInitCfg (verifyPadInvSubroutine S_ext Mf) l r)).result =
      some (verifyPadInvFn ext f w l r) := by
    simpa [winInitCfg, verifyPadInvSubroutine, verifyPadInvFn] using hTdone
  exact ⟨fun t => by
    rw [← hlim]
    exact winRunSteps_all_sp_of_done hTdone'
      (fun t' ht' => by simpa [winInitCfg, verifyPadInvSubroutine] using hTsp t' ht') t,
    T, hTdone'⟩

/-- **Padding-to-Window-Inverter Upgrade (`windowInverter_of_padding_red`):**
    Given a `LogSpacePadding B` witness `P` and any `r ∈ FL`, the padded reduction
    `f(x) := P.pad (r x) x` admits a concrete `WindowInverter f`. -/
def windowInverter_of_padding_red {B : Word → Bool} (P : LogSpacePadding B)
    {r : Word → Word} (hr : LogSpaceFn r) :
    WindowInverter (fun x => P.pad (r x) x) :=
  let f : Word → Word := fun x => P.pad (r x) x
  { invStep := verifyPadInvFn P.extractWindow f
    window_computable := windowLogSpaceFn_verifyPadInv P.extract_in_WFL (P.pad_with_FL r hr)
    sound := fun w l r0 l' r' hlr hrw h => by
      unfold verifyPadInvFn at h
      cases hext : P.extractWindow w l r0 with
      | none => rw [hext] at h; cases h
      | some p =>
          rw [hext] at h; rcases p with ⟨a, b⟩; dsimp only at h
          by_cases hc : l ≤ a ∧ a ≤ b ∧ b ≤ r0 ∧ b - a < r0 - l ∧ f (slice w a b) = slice w l r0
          · simp only [hc] at h; injection h with hp
            have ha : a = l' := congrArg Prod.fst hp
            have hb : b = r' := congrArg Prod.snd hp
            subst ha; subst hb; exact hc
          · simp only [hc] at h; cases h
    complete := fun w l r0 z hlr hrw hfz => by
      rcases P.extract_complete w l r0 (r z) z hlr hrw hfz.symm with ⟨l', r', hext, hslice⟩
      have hb := P.extract_bounds w l r0 l' r' hlr hrw hext
      refine ⟨l', r', ?_, hslice⟩
      unfold verifyPadInvFn
      have hcond : l ≤ l' ∧ l' ≤ r' ∧ r' ≤ r0 ∧ r' - l' < r0 - l ∧
          f (slice w l' r') = slice w l r0 :=
        ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, by rw [hslice]; exact hfz⟩
      simp [hext, hcond] }

/-- Prop-level corollary: `x ↦ P.pad (r x) x` is pointer-window log-space invertible. -/
theorem isPointerWindowLogSpaceInvertible_of_padding_red {B : Word → Bool}
    (P : LogSpacePadding B) {r : Word → Word} (hr : LogSpaceFn r) :
    IsPointerWindowLogSpaceInvertible (fun x => P.pad (r x) x) :=
  ⟨windowInverter_of_padding_red P hr⟩

/-! ## Section 2: Pointer-Window Chain Tracer, Bit-Budget, and Bijection Algebra -/

/-- Exact bit-width needed to store the `(l, r, parity)` pointer triple for `l ≤ r ≤ n`. -/
def pointerWindowBits (l r : Nat) : Nat :=
  (Nat.log2 (l + 1) + 1) + (Nat.log2 (r + 1) + 1) + 1

/-- The `(l, r, parity)` pointer triple always uses at most `2 * log2(n + 2) + 3` bits. -/
theorem pointerWindowBits_le_log {n l r : Nat} (hlr : l ≤ r) (hr : r ≤ n) :
    pointerWindowBits l r ≤ 2 * Nat.log2 (n + 2) + 3 := by
  have h1 : Nat.log2 (l + 1) ≤ Nat.log2 (n + 2) := log2_mono (by omega)
  have h2 : Nat.log2 (r + 1) ≤ Nat.log2 (n + 2) := log2_mono (by omega)
  unfold pointerWindowBits; omega

/-- Pure executable pointer-window chain tracer: alternates `inv1` (when `parity = false`) and
    `inv2` (when `parity = true`) on strictly shrinking windows `[l, r)` until termination,
    returning the terminal parity (`false` = even chain length, `true` = odd chain length). -/
def traceWindowChain (inv1 inv2 : Word → Nat → Nat → Option (Nat × Nat))
    (w : Word) (l r : Nat) (parity : Bool) : Bool :=
  let stepRes := if parity then inv2 w l r else inv1 w l r
  match stepRes with
  | none => parity
  | some (l', r') =>
      if _h : r' - l' < r - l then
        traceWindowChain inv1 inv2 w l' r' (!parity)
      else parity
termination_by r - l

/-- Executable trace recorder returning the full sequence of `(l, r, parity)` window states
    visited along the alternating ancestor chain. -/
def traceWindowHistory (inv1 inv2 : Word → Nat → Nat → Option (Nat × Nat))
    (w : Word) (l r : Nat) (parity : Bool) : List (Nat × Nat × Bool) :=
  let stepRes := if parity then inv2 w l r else inv1 w l r
  (l, r, parity) ::
    match stepRes with
    | none => []
    | some (l', r') =>
        if _h : r' - l' < r - l then
          traceWindowHistory inv1 inv2 w l' r' (!parity)
        else []
termination_by r - l

/-- Swapping `(inv1, inv2)` and flipping the starting parity complements `traceWindowChain`. -/
theorem traceWindowChain_flip (inv1 inv2 : Word → Nat → Nat → Option (Nat × Nat))
    (w : Word) (l r : Nat) (parity : Bool) :
    traceWindowChain inv1 inv2 w l r (!parity) = !(traceWindowChain inv2 inv1 w l r parity) := by
  induction hn : r - l using Nat.strongRecOn generalizing l r parity with
  | ind m ih =>
      unfold traceWindowChain
      cases parity with
      | false =>
          simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
          cases inv2 w l r with
          | none => rfl
          | some p =>
              rcases p with ⟨l', r'⟩
              by_cases hlt : r' - l' < r - l
              · simp only [hlt, ↓reduceDIte, Bool.not_true]
                have hrec := ih (r' - l') (by omega) l' r' true rfl
                simpa [Bool.not_true] using hrec
              · simp [hlt]
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases inv1 w l r with
          | none => rfl
          | some p =>
              rcases p with ⟨l', r'⟩
              by_cases hlt : r' - l' < r - l
              · simp only [hlt, ↓reduceDIte, Bool.not_false]
                have hrec := ih (r' - l') (by omega) l' r' false rfl
                simpa [Bool.not_false] using hrec
              · simp [hlt]

/-- Congruence of `traceWindowChain` across equal slices when driven by sound, complete
    `WindowInverter`s: the terminal parity depends only on the subword `slice w l r` and `parity`. -/
theorem traceWindowChain_slice_congr {f g : Word → Word}
    (inv1 : WindowInverter g) (inv2 : WindowInverter f) :
    ∀ (m : Nat) (w₁ w₂ : Word) (l₁ r₁ l₂ r₂ : Nat) (p : Bool),
      r₁ - l₁ = m → l₁ ≤ r₁ → r₁ ≤ w₁.length → l₂ ≤ r₂ → r₂ ≤ w₂.length →
      slice w₁ l₁ r₁ = slice w₂ l₂ r₂ →
      traceWindowChain inv1.invStep inv2.invStep w₁ l₁ r₁ p =
        traceWindowChain inv1.invStep inv2.invStep w₂ l₂ r₂ p := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
      intro w₁ w₂ l₁ r₁ l₂ r₂ p hm hlr1 hr1 hlr2 hr2 hEq
      have hlenEq : r₁ - l₁ = r₂ - l₂ := by
        have h1 := slice_length hlr1 hr1
        have h2 := slice_length hlr2 hr2
        rw [hEq] at h1; omega
      unfold traceWindowChain
      cases p with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases h1 : inv1.invStep w₁ l₁ r₁ with
          | none =>
              have hno := (inv1.none_iff_no_preimage hlr1 hr1).mp h1
              have h2 : inv1.invStep w₂ l₂ r₂ = none :=
                (inv1.none_iff_no_preimage hlr2 hr2).mpr (fun z hz => hno z (hz.trans hEq.symm))
              simp [h2]
          | some q1 =>
              rcases q1 with ⟨l₁', r₁'⟩
              have hs1 := inv1.sound w₁ l₁ r₁ l₁' r₁' hlr1 hr1 h1
              rcases inv1.complete w₂ l₂ r₂ (slice w₁ l₁' r₁') hlr2 hr2
                  (hs1.2.2.2.2.trans hEq) with ⟨l₂', r₂', h2, hsliceEq⟩
              have hs2 := inv1.sound w₂ l₂ r₂ l₂' r₂' hlr2 hr2 h2
              simp only [h2, hs1.2.2.2.1, hs2.2.2.2.1, ↓reduceDIte]
              exact ih (r₁' - l₁') (by omega) w₁ w₂ l₁' r₁' l₂' r₂' true rfl
                hs1.2.1 (Nat.le_trans hs1.2.2.1 hr1) hs2.2.1 (Nat.le_trans hs2.2.2.1 hr2) hsliceEq.symm
      | true =>
          simp only [↓reduceIte]
          cases h1 : inv2.invStep w₁ l₁ r₁ with
          | none =>
              have hno := (inv2.none_iff_no_preimage hlr1 hr1).mp h1
              have h2 : inv2.invStep w₂ l₂ r₂ = none :=
                (inv2.none_iff_no_preimage hlr2 hr2).mpr (fun z hz => hno z (hz.trans hEq.symm))
              simp [h2]
          | some q1 =>
              rcases q1 with ⟨l₁', r₁'⟩
              have hs1 := inv2.sound w₁ l₁ r₁ l₁' r₁' hlr1 hr1 h1
              rcases inv2.complete w₂ l₂ r₂ (slice w₁ l₁' r₁') hlr2 hr2
                  (hs1.2.2.2.2.trans hEq) with ⟨l₂', r₂', h2, hsliceEq⟩
              have hs2 := inv2.sound w₂ l₂ r₂ l₂' r₂' hlr2 hr2 h2
              simp only [h2, hs1.2.2.2.1, hs2.2.2.2.1, ↓reduceDIte]
              exact ih (r₁' - l₁') (by omega) w₁ w₂ l₁' r₁' l₂' r₂' false rfl
                hs1.2.1 (Nat.le_trans hs1.2.2.1 hr1) hs2.2.1 (Nat.le_trans hs2.2.2.1 hr2) hsliceEq.symm

/-- Applying `f` shifts the alternating ancestor chain length by `+1` and therefore flips parity. -/
theorem traceWindowChain_apply_shift {f g : Word → Word}
    (invF : WindowInverter f) (invG : WindowInverter g) (x : Word) :
    traceWindowChain invF.invStep invG.invStep (f x) 0 (f x).length false =
      !(traceWindowChain invG.invStep invF.invStep x 0 x.length false) := by
  rcases invF.complete (f x) 0 (f x).length x (Nat.zero_le _) (Nat.le_refl _)
      (slice_full (f x)).symm with ⟨l', r', hstep, hslice⟩
  have hs := invF.sound (f x) 0 (f x).length l' r' (Nat.zero_le _) (Nat.le_refl _) hstep
  conv => lhs; unfold traceWindowChain
  simp only [Bool.false_eq_true, ↓reduceIte, hstep, hs.2.2.2.1, ↓reduceDIte, Bool.not_false]
  rw [show true = !false by rfl, traceWindowChain_flip]
  congr 1
  exact traceWindowChain_slice_congr invG invF (r' - l') (f x) x l' r' 0 x.length false
    rfl hs.2.1 hs.2.2.1 (Nat.zero_le _) (Nat.le_refl _) (hslice.trans (slice_full x).symm)

/-- The pointer-window Cantor–Bernstein map: sends even-chain inputs `x` to `f x` and
    odd-chain inputs `x` to their unique `g`-preimage extracted from `[l₁, r₁) ⊂ [0, |x|)`. -/
def cbForward (f : Word → Word) (invG invF : Word → Nat → Nat → Option (Nat × Nat))
    (x : Word) : Word :=
  if traceWindowChain invG invF x 0 x.length false = false then
    f x
  else
    match invG x 0 x.length with
    | some (l', r') => slice x l' r'
    | none => f x

/-- Exact left-inverse identity `cbForward g invF invG (cbForward f invG invF x) = x`. -/
theorem cbForward_left_inv {f g : Word → Word}
    (invF : WindowInverter f) (invG : WindowInverter g) (x : Word) :
    cbForward g invF.invStep invG.invStep (cbForward f invG.invStep invF.invStep x) = x := by
  unfold cbForward
  cases hpar : traceWindowChain invG.invStep invF.invStep x 0 x.length false with
  | false =>
      simp only [↓reduceIte]
      have hshift := traceWindowChain_apply_shift invF invG x
      rw [hpar] at hshift
      simp only [hshift, Bool.not_false, Bool.true_eq_false, ↓reduceIte]
      rcases invF.complete (f x) 0 (f x).length x (Nat.zero_le _) (Nat.le_refl _)
          (slice_full (f x)).symm with ⟨l', r', hstep, hslice⟩
      simp [hstep, hslice]
  | true =>
      simp only [Bool.true_eq_false, ↓reduceIte]
      cases hG : invG.invStep x 0 x.length with
      | none =>
          exfalso
          have : traceWindowChain invG.invStep invF.invStep x 0 x.length false = false := by
            unfold traceWindowChain; simp [hG]
          rw [this] at hpar; cases hpar
      | some p =>
          rcases p with ⟨l', r'⟩
          have hs := invG.sound x 0 x.length l' r' (Nat.zero_le _) (Nat.le_refl _) hG
          let y := slice x l' r'
          have hgy : g y = x := hs.2.2.2.2.trans (slice_full x)
          have hshift := traceWindowChain_apply_shift invG invF y
          rw [hgy, hpar] at hshift
          have hyEven : traceWindowChain invF.invStep invG.invStep y 0 y.length false = false := by
            cases hc : traceWindowChain invF.invStep invG.invStep y 0 y.length false with
            | false => rfl
            | true => rw [hc] at hshift; cases hshift
          simp [y, hyEven, hgy]

/-- Exact language preservation `A x = B (cbForward f invG invF x)` for reductions `f, g`. -/
theorem cbForward_preserves_lang {A B : Word → Bool} {f g : Word → Word}
    (invF : WindowInverter f) (invG : WindowInverter g)
    (hf : ∀ x, A x = B (f x)) (hg : ∀ y, B y = A (g y)) (x : Word) :
    A x = B (cbForward f invG.invStep invF.invStep x) := by
  unfold cbForward
  cases hpar : traceWindowChain invG.invStep invF.invStep x 0 x.length false with
  | false => simp [hf x]
  | true =>
      simp only [Bool.true_eq_false, ↓reduceIte]
      cases hG : invG.invStep x 0 x.length with
      | none => simp [hf x]
      | some p =>
          rcases p with ⟨l', r'⟩; dsimp only
          have hs := invG.sound x 0 x.length l' r' (Nat.zero_le _) (Nat.le_refl _) hG
          have hgy : g (slice x l' r') = x := hs.2.2.2.2.trans (slice_full x)
          calc A x = A (g (slice x l' r')) := by rw [hgy]
            _ = B (slice x l' r') := (hg (slice x l' r')).symm

/-! ## Section 3: Concrete Log-Space Transducer `cbMachine` and Flagship Theorems -/

/-- Concrete 8-phase `LogSpaceMachine` computing `cbForward f invG invF` in `O(log |x|)` space:
    - Phase 0: measure input length `|x|`; enter Phase 1 with `(l=0, r=|x|, l1=0, r1=0, par=0, has1=0)`.
    - Phase 1: rewind head to `0`; launch `invG` (if `par = 0`) or `invF` (if `par = 1`) in Phase 2.
    - Phase 2: step the active windowed inverter on `[l, r)`; on `some (l', r')` save `(l1, r1)`
      on step 0, flip `par`, and return to Phase 1; on `none`, route to Phase 3 (`par = 0`,
      output `f x`) or Phase 5 (`par = 1`, output `slice x l1 r1`).
    - Phase 3–4: rewind to `0` and run `Mf` verbatim.
    - Phase 5–7: rewind to `0`, seek to `l1 + 1`, and emit `r1 - l1` bits of `slice x l1 r1`. -/
def cbMachine (Mf : LogSpaceMachine)
    (invG invF : WindowLogSpaceSubroutine) : LogSpaceMachine where
  startState := tagPack 3 0 (pack8 0 0 0 0 0 0 0 0)
  step := fun s sym =>
    let (ph, pay) := tagUnpack 3 s
    let (a0, a1, a2, a3, a4, a5, a6, _a7) := unpack8 pay
    if ph = 0 then
      match sym with
      | .leftEnd => ⟨tagPack 3 0 (pack8 0 0 0 0 0 0 0 0), .right, none, false⟩
      | .bit _ => ⟨tagPack 3 0 (pack8 (a0 + 1) 0 0 0 0 0 0 0), .right, none, false⟩
      | .rightEnd => ⟨tagPack 3 1 (pack8 0 a0 0 0 0 0 0 0), .stay, none, false⟩
    else if ph = 1 then
      if sym = .leftEnd then
        let subS := if a4 = 0 then invG.startState a0 a1 else invF.startState a0 a1
        ⟨tagPack 3 2 (pack8 a0 a1 a2 a3 a4 a5 subS 0), .stay, none, false⟩
      else
        ⟨tagPack 3 1 (pack8 a0 a1 a2 a3 a4 a5 0 0), .left, none, false⟩
    else if ph = 2 then
      let act := if a4 = 0 then invG.step a0 a1 a6 sym else invF.step a0 a1 a6 sym
      match act with
      | .cont ns mv => ⟨tagPack 3 2 (pack8 a0 a1 a2 a3 a4 a5 ns 0), mv, none, false⟩
      | .done (some (l', r')) =>
          let l1' := if a5 = 0 then l' else a2
          let r1' := if a5 = 0 then r' else a3
          let par' := if a4 = 0 then 1 else 0
          ⟨tagPack 3 1 (pack8 l' r' l1' r1' par' 1 0 0), .stay, none, false⟩
      | .done none =>
          if a4 = 0 then
            ⟨tagPack 3 3 (pack8 0 0 0 0 0 0 0 0), .stay, none, false⟩
          else
            ⟨tagPack 3 5 (pack8 a2 a3 0 0 0 0 0 0), .stay, none, false⟩
    else if ph = 3 then
      if sym = .leftEnd then
        ⟨tagPack 3 4 (pack8 Mf.startState 0 0 0 0 0 0 0), .stay, none, false⟩
      else
        ⟨tagPack 3 3 (pack8 0 0 0 0 0 0 0 0), .left, none, false⟩
    else if ph = 4 then
      let res := Mf.step a0 sym
      ⟨tagPack 3 4 (pack8 res.nextState 0 0 0 0 0 0 0), res.move, res.emit, res.halt⟩
    else if ph = 5 then
      if sym = .leftEnd then
        ⟨tagPack 3 6 (pack8 a0 a1 0 0 0 0 0 0), .right, none, false⟩
      else
        ⟨tagPack 3 5 (pack8 a0 a1 0 0 0 0 0 0), .left, none, false⟩
    else if ph = 6 then
      if a2 < a0 then
        ⟨tagPack 3 6 (pack8 a0 a1 (a2 + 1) 0 0 0 0 0), .right, none, false⟩
      else
        ⟨tagPack 3 7 (pack8 (a1 - a0) 0 0 0 0 0 0 0), .stay, none, false⟩
    else
      if a0 = 0 then
        ⟨tagPack 3 7 (pack8 0 0 0 0 0 0 0 0), .stay, none, true⟩
      else
        match sym with
        | .bit b => ⟨tagPack 3 7 (pack8 (a0 - 1) 0 0 0 0 0 0 0), .right, some b, false⟩
        | _ => ⟨tagPack 3 7 (pack8 0 0 0 0 0 0 0 0), .stay, none, true⟩

private theorem cbMachine_phase0 (Mf : LogSpaceMachine)
    (invG invF : WindowLogSpaceSubroutine) (x : Word) (W : Nat) (hW : x.length + 2 ≤ 2 ^ W) :
    runSteps (cbMachine Mf invG invF) x (x.length + 2) (initCfg (cbMachine Mf invG invF)) =
      (⟨tagPack 3 1 (pack8 0 x.length 0 0 0 0 0 0), x.length + 1, false⟩, []) ∧
    ∀ t ≤ x.length + 2, (runSteps (cbMachine Mf invG invF) x t
      (initCfg (cbMachine Mf invG invF))).1.state < 2 ^ (3 + 8 * W) := by
  have hz := Nat.two_pow_pos W
  have hscan : ∀ k : Nat, k ≤ x.length →
      runSteps (cbMachine Mf invG invF) x (x.length - k + 1)
        ⟨tagPack 3 0 (pack8 k 0 0 0 0 0 0 0), k + 1, false⟩ =
        (⟨tagPack 3 1 (pack8 0 x.length 0 0 0 0 0 0), x.length + 1, false⟩, []) ∧
      ∀ t ≤ x.length - k + 1, (runSteps (cbMachine Mf invG invF) x t
        ⟨tagPack 3 0 (pack8 k 0 0 0 0 0 0 0), k + 1, false⟩).1.state < 2 ^ (3 + 8 * W) := by
    intro k hk; induction hrem : x.length - k generalizing k with
    | zero =>
        have hkeq : k = x.length := by omega
        subst hkeq
        have hst : stepCfg (cbMachine Mf invG invF) x
            ⟨tagPack 3 0 (pack8 x.length 0 0 0 0 0 0 0), x.length + 1, false⟩ =
            (⟨tagPack 3 1 (pack8 0 x.length 0 0 0 0 0 0), x.length + 1, false⟩, none) := by
          simp [stepCfg, cbMachine, tagUnpack_tagPack (t := 3) (by omega : 0 < 8), readInput, applyMove]
        exact ⟨by simp [runSteps, hst], runSteps_one_sp hst
          (tagPack_lt_two_pow (t := 3) (by omega) (pack8_lt_two_pow (by omega) hz hz hz hz hz hz hz))
          (tagPack_lt_two_pow (t := 3) (by omega) (pack8_lt_two_pow hz (by omega) hz hz hz hz hz hz))⟩
    | succ m ih =>
        have hlt : k < x.length := by omega
        have hread : readInput x (k + 1) = .bit x[k] := by simp [readInput, List.getElem?_eq_getElem hlt]
        have hmv : applyMove x.length (k + 1) .right = k + 2 := by simp [applyMove]; omega
        have hst : stepCfg (cbMachine Mf invG invF) x
            ⟨tagPack 3 0 (pack8 k 0 0 0 0 0 0 0), k + 1, false⟩ =
            (⟨tagPack 3 0 (pack8 (k + 1) 0 0 0 0 0 0 0), k + 2, false⟩, none) := by
          simp [stepCfg, cbMachine, tagUnpack_tagPack (t := 3) (by omega : 0 < 8), hread, hmv]
        have hrec := ih (k + 1) (by omega) (by omega)
        exact ⟨by rw [runSteps, hst]; exact hrec.1,
          runSteps_succ_sp hst
            (tagPack_lt_two_pow (t := 3) (by omega) (pack8_lt_two_pow (by omega) hz hz hz hz hz hz hz))
            hrec.2⟩
  have hst0 : stepCfg (cbMachine Mf invG invF) x (initCfg (cbMachine Mf invG invF)) =
      (⟨tagPack 3 0 (pack8 0 0 0 0 0 0 0 0), 1, false⟩, none) := by
    simp [stepCfg, initCfg, cbMachine, tagUnpack_tagPack (t := 3) (by omega : 0 < 8), readInput, applyMove]
  have hsc := hscan 0 (Nat.zero_le _)
  have hb0 : tagPack 3 0 (pack8 0 0 0 0 0 0 0 0) < 2 ^ (3 + 8 * W) :=
    tagPack_lt_two_pow (t := 3) (by omega) (pack8_lt_two_pow hz hz hz hz hz hz hz hz)
  exact ⟨by rw [show x.length + 2 = (x.length - 0 + 1) + 1 by omega, runSteps, hst0]; exact hsc.1,
    by rw [show x.length + 2 = (x.length - 0 + 1) + 1 by omega]; exact runSteps_succ_sp hst0 hb0 hsc.2⟩

private theorem cbMachine_phase34 (Mf : LogSpaceMachine)
    (invG invF : WindowLogSpaceSubroutine) (x : Word) {y : Word} (W : Nat) (_hW : x.length + 2 ≤ 2 ^ W)
    (hMfSp : ∀ t : Nat, (runSteps Mf x t (initCfg Mf)).1.state < 2 ^ W)
    {Tf : Nat} (hTf_halt : (runSteps Mf x Tf (initCfg Mf)).1.halted = true)
    (hTf_out : (runSteps Mf x Tf (initCfg Mf)).2 = y) :
    ∀ h : Nat, h ≤ x.length + 1 →
      ∃ T : Nat,
        (runSteps (cbMachine Mf invG invF) x T
          ⟨tagPack 3 3 (pack8 0 0 0 0 0 0 0 0), h, false⟩).1.halted = true ∧
        (runSteps (cbMachine Mf invG invF) x T
          ⟨tagPack 3 3 (pack8 0 0 0 0 0 0 0 0), h, false⟩).2 = y ∧
        ∀ t ≤ T, (runSteps (cbMachine Mf invG invF) x t
          ⟨tagPack 3 3 (pack8 0 0 0 0 0 0 0 0), h, false⟩).1.state < 2 ^ (3 + 8 * W) := by
  have hz := Nat.two_pow_pos W
  have hM0 : Mf.startState < 2 ^ W := hMfSp 0
  have hp3 : ∀ h : Nat, h ≤ x.length + 1 →
      runSteps (cbMachine Mf invG invF) x (h + 1)
        ⟨tagPack 3 3 (pack8 0 0 0 0 0 0 0 0), h, false⟩ =
        (⟨tagPack 3 4 (pack8 Mf.startState 0 0 0 0 0 0 0), 0, false⟩, []) ∧
      ∀ t ≤ h + 1, (runSteps (cbMachine Mf invG invF) x t
        ⟨tagPack 3 3 (pack8 0 0 0 0 0 0 0 0), h, false⟩).1.state < 2 ^ (3 + 8 * W) := by
    have hb3 : tagPack 3 3 (pack8 0 0 0 0 0 0 0 0) < 2 ^ (3 + 8 * W) :=
      tagPack_lt_two_pow (t := 3) (by omega) (pack8_lt_two_pow hz hz hz hz hz hz hz hz)
    have hb4 : tagPack 3 4 (pack8 Mf.startState 0 0 0 0 0 0 0) < 2 ^ (3 + 8 * W) :=
      tagPack_lt_two_pow (t := 3) (by omega) (pack8_lt_two_pow hM0 hz hz hz hz hz hz hz)
    intro h; induction h with
    | zero =>
        intro _
        have hst : stepCfg (cbMachine Mf invG invF) x
            ⟨tagPack 3 3 (pack8 0 0 0 0 0 0 0 0), 0, false⟩ =
            (⟨tagPack 3 4 (pack8 Mf.startState 0 0 0 0 0 0 0), 0, false⟩, none) := by
          simp [stepCfg, cbMachine, tagUnpack_tagPack (t := 3) (by omega : 3 < 8), readInput, applyMove]
        exact ⟨by simp [runSteps, hst], runSteps_one_sp hst hb3 hb4⟩
    | succ h ih =>
        intro hle
        have hne : readInput x (h + 1) ≠ .leftEnd := fun e => by
          have := (readInput_eq_leftEnd_iff x (h + 1)).mp e; omega
        have hst : stepCfg (cbMachine Mf invG invF) x
            ⟨tagPack 3 3 (pack8 0 0 0 0 0 0 0 0), h + 1, false⟩ =
            (⟨tagPack 3 3 (pack8 0 0 0 0 0 0 0 0), h, false⟩, none) := by
          simp [stepCfg, cbMachine, tagUnpack_tagPack (t := 3) (by omega : 3 < 8), hne, applyMove]
        have hrec := ih (by omega)
        exact ⟨by rw [runSteps, hst]; exact hrec.1, runSteps_succ_sp hst hb3 hrec.2⟩
  have hp4 : ∀ (remT : Nat) (fCfg : Cfg),
      (∀ t ≤ remT, (runSteps Mf x t fCfg).1.state < 2 ^ W) →
      (runSteps (cbMachine Mf invG invF) x remT
        ⟨tagPack 3 4 (pack8 fCfg.state 0 0 0 0 0 0 0), fCfg.head, fCfg.halted⟩).1 =
        ⟨tagPack 3 4 (pack8 (runSteps Mf x remT fCfg).1.state 0 0 0 0 0 0 0),
          (runSteps Mf x remT fCfg).1.head, (runSteps Mf x remT fCfg).1.halted⟩ ∧
      (runSteps (cbMachine Mf invG invF) x remT
        ⟨tagPack 3 4 (pack8 fCfg.state 0 0 0 0 0 0 0), fCfg.head, fCfg.halted⟩).2 =
        (runSteps Mf x remT fCfg).2 ∧
      ∀ t ≤ remT, (runSteps (cbMachine Mf invG invF) x t
        ⟨tagPack 3 4 (pack8 fCfg.state 0 0 0 0 0 0 0), fCfg.head, fCfg.halted⟩).1.state <
        2 ^ (3 + 8 * W) := by
    intro remT; induction remT with
    | zero =>
        intro fCfg hsp
        refine ⟨rfl, rfl, fun t ht => ?_⟩
        have ht0 : t = 0 := by omega
        subst ht0
        exact tagPack_lt_two_pow (t := 3) (by omega)
          (pack8_lt_two_pow (hsp 0 (Nat.zero_le _)) hz hz hz hz hz hz hz)
    | succ remT ih =>
        intro fCfg hsp
        have hfS0 : fCfg.state < 2 ^ W := hsp 0 (Nat.zero_le _)
        have hb0 : tagPack 3 4 (pack8 fCfg.state 0 0 0 0 0 0 0) < 2 ^ (3 + 8 * W) :=
          tagPack_lt_two_pow (t := 3) (by omega) (pack8_lt_two_pow hfS0 hz hz hz hz hz hz hz)
        cases hH : fCfg.halted with
        | true =>
            have hrunF := runSteps_halted (M := Mf) (x := x) hH (remT + 1)
            have hrunC := runSteps_halted (M := cbMachine Mf invG invF) (x := x)
              (cfg := ⟨tagPack 3 4 (pack8 fCfg.state 0 0 0 0 0 0 0), fCfg.head, true⟩) rfl (remT + 1)
            refine ⟨by simp [hrunF, hrunC, hH], by simp [hrunF, hrunC], fun t _ => ?_⟩
            rw [runSteps_halted (M := cbMachine Mf invG invF) (x := x)
              (cfg := ⟨tagPack 3 4 (pack8 fCfg.state 0 0 0 0 0 0 0), fCfg.head, true⟩) rfl t]
            exact hb0
        | false =>
            let res := Mf.step fCfg.state (readInput x fCfg.head)
            let fCfg₁ : Cfg := ⟨res.nextState, applyMove x.length fCfg.head res.move, res.halt⟩
            have hstF : stepCfg Mf x fCfg = (fCfg₁, res.emit) := by simp [stepCfg, hH, res, fCfg₁]
            have hstC : stepCfg (cbMachine Mf invG invF) x
                ⟨tagPack 3 4 (pack8 fCfg.state 0 0 0 0 0 0 0), fCfg.head, false⟩ =
                (⟨tagPack 3 4 (pack8 fCfg₁.state 0 0 0 0 0 0 0), fCfg₁.head, fCfg₁.halted⟩, res.emit) := by
              simp [stepCfg, cbMachine, tagUnpack_tagPack (t := 3) (by omega : 4 < 8), res, fCfg₁]
            have hsp₁ : ∀ t ≤ remT, (runSteps Mf x t fCfg₁).1.state < 2 ^ W := fun t ht => by
              have hs := hsp (t + 1) (Nat.succ_le_succ ht); simp only [runSteps, hstF] at hs
              cases hE : res.emit <;> simp only [hE] at hs <;> exact hs
            have hrec := ih fCfg₁ hsp₁
            refine ⟨?_, ?_, runSteps_succ_sp hstC hb0 hrec.2.2⟩
            · rw [runSteps, hstC, runSteps, hstF]; cases res.emit <;> exact hrec.1
            · rw [runSteps, hstC, runSteps, hstF]; cases res.emit <;> simp [hrec.2.1]
  intro h hh
  have h3 := hp3 h hh
  have h4 := hp4 Tf (initCfg Mf) (fun t _ => hMfSp t)
  refine ⟨(h + 1) + Tf, ?_, ?_, fun t ht => ?_⟩
  · rw [runSteps_add, h3.1]; dsimp only
    change (runSteps (cbMachine Mf invG invF) x Tf
      ⟨tagPack 3 4 (pack8 (initCfg Mf).state 0 0 0 0 0 0 0), (initCfg Mf).head, (initCfg Mf).halted⟩).1.halted = true
    rw [h4.1]; exact hTf_halt
  · rw [runSteps_add, h3.1]; dsimp only; rw [List.nil_append]
    change (runSteps (cbMachine Mf invG invF) x Tf
      ⟨tagPack 3 4 (pack8 (initCfg Mf).state 0 0 0 0 0 0 0), (initCfg Mf).head, (initCfg Mf).halted⟩).2 = y
    rw [h4.2.1, hTf_out]
  · by_cases hle : t ≤ h + 1
    · exact h3.2 t hle
    · rw [show t = (h + 1) + (t - (h + 1)) by omega, runSteps_add, h3.1]; dsimp only
      exact h4.2.2 (t - (h + 1)) (by omega)

private theorem cbMachine_phase567 (Mf : LogSpaceMachine)
    (invG invF : WindowLogSpaceSubroutine) (x : Word) (l1 r1 W : Nat)
    (hlr : l1 ≤ r1) (hr : r1 ≤ x.length) (hW : x.length + 2 ≤ 2 ^ W) :
    ∀ h : Nat, h ≤ x.length + 1 →
      ∃ T : Nat,
        (runSteps (cbMachine Mf invG invF) x T
          ⟨tagPack 3 5 (pack8 l1 r1 0 0 0 0 0 0), h, false⟩).1.halted = true ∧
        (runSteps (cbMachine Mf invG invF) x T
          ⟨tagPack 3 5 (pack8 l1 r1 0 0 0 0 0 0), h, false⟩).2 = slice x l1 r1 ∧
        ∀ t ≤ T, (runSteps (cbMachine Mf invG invF) x t
          ⟨tagPack 3 5 (pack8 l1 r1 0 0 0 0 0 0), h, false⟩).1.state < 2 ^ (3 + 8 * W) := by
  have hz := Nat.two_pow_pos W
  have hp7 : ∀ (rem pos : Nat), pos + rem ≤ x.length →
      (runSteps (cbMachine Mf invG invF) x (rem + 1)
        ⟨tagPack 3 7 (pack8 rem 0 0 0 0 0 0 0), pos + 1, false⟩).1.halted = true ∧
      (runSteps (cbMachine Mf invG invF) x (rem + 1)
        ⟨tagPack 3 7 (pack8 rem 0 0 0 0 0 0 0), pos + 1, false⟩).2 = slice x pos (pos + rem) ∧
      ∀ t ≤ rem + 1, (runSteps (cbMachine Mf invG invF) x t
        ⟨tagPack 3 7 (pack8 rem 0 0 0 0 0 0 0), pos + 1, false⟩).1.state < 2 ^ (3 + 8 * W) := by
    intro rem; induction rem with
    | zero =>
        intro pos _
        have hst : stepCfg (cbMachine Mf invG invF) x
            ⟨tagPack 3 7 (pack8 0 0 0 0 0 0 0 0), pos + 1, false⟩ =
            (⟨tagPack 3 7 (pack8 0 0 0 0 0 0 0 0), pos + 1, true⟩, none) := by
          simp [stepCfg, cbMachine, tagUnpack_tagPack (t := 3) (by omega : 7 < 8), applyMove]
        have hb : tagPack 3 7 (pack8 0 0 0 0 0 0 0 0) < 2 ^ (3 + 8 * W) :=
          tagPack_lt_two_pow (t := 3) (by omega) (pack8_lt_two_pow hz hz hz hz hz hz hz hz)
        exact ⟨by simp [runSteps, hst], by simp [runSteps, hst, slice], runSteps_one_sp hst hb hb⟩
    | succ m ih =>
        intro pos hle; have hlt : pos < x.length := by omega
        have hst : stepCfg (cbMachine Mf invG invF) x
            ⟨tagPack 3 7 (pack8 (m + 1) 0 0 0 0 0 0 0), pos + 1, false⟩ =
            (⟨tagPack 3 7 (pack8 m 0 0 0 0 0 0 0), (pos + 1) + 1, false⟩, some x[pos]) := by
          have hread : readInput x (pos + 1) = .bit x[pos] := by
            simp [readInput, List.getElem?_eq_getElem hlt]
          have hmv : applyMove x.length (pos + 1) .right = (pos + 1) + 1 := by simp [applyMove]; omega
          simp [stepCfg, cbMachine, tagUnpack_tagPack (t := 3) (by omega : 7 < 8), hread, hmv]
        have hrec := ih (pos + 1) (by omega)
        refine ⟨by rw [runSteps, hst]; exact hrec.1, ?_, runSteps_succ_sp hst
          (tagPack_lt_two_pow (t := 3) (by omega) (pack8_lt_two_pow (by omega) hz hz hz hz hz hz hz))
          hrec.2.2⟩
        rw [runSteps, hst]; dsimp only; rw [hrec.2.1]; unfold slice
        rw [show pos + (m + 1) - pos = m + 1 by omega, show pos + 1 + m - (pos + 1) = m by omega,
          ← List.getElem_cons_drop hlt]; rfl
  have hp6 : ∀ c : Nat, c ≤ l1 →
      runSteps (cbMachine Mf invG invF) x (l1 - c + 1)
        ⟨tagPack 3 6 (pack8 l1 r1 c 0 0 0 0 0), c + 1, false⟩ =
        (⟨tagPack 3 7 (pack8 (r1 - l1) 0 0 0 0 0 0 0), l1 + 1, false⟩, []) ∧
      ∀ t ≤ l1 - c + 1, (runSteps (cbMachine Mf invG invF) x t
        ⟨tagPack 3 6 (pack8 l1 r1 c 0 0 0 0 0), c + 1, false⟩).1.state < 2 ^ (3 + 8 * W) := by
    intro c hc; induction hrem : l1 - c generalizing c with
    | zero =>
        have hceq : c = l1 := by omega
        subst c
        have hst : stepCfg (cbMachine Mf invG invF) x
            ⟨tagPack 3 6 (pack8 l1 r1 l1 0 0 0 0 0), l1 + 1, false⟩ =
            (⟨tagPack 3 7 (pack8 (r1 - l1) 0 0 0 0 0 0 0), l1 + 1, false⟩, none) := by
          simp [stepCfg, cbMachine, tagUnpack_tagPack (t := 3) (by omega : 6 < 8), applyMove]
        exact ⟨by simp [runSteps, hst], runSteps_one_sp hst
          (tagPack_lt_two_pow (t := 3) (by omega)
            (pack8_lt_two_pow (by omega) (by omega) (by omega) hz hz hz hz hz))
          (tagPack_lt_two_pow (t := 3) (by omega)
            (pack8_lt_two_pow (by omega) hz hz hz hz hz hz hz))⟩
    | succ m ih =>
        have hlt : c < l1 := by omega
        have hmv : applyMove x.length (c + 1) .right = c + 2 := by simp [applyMove]; omega
        have hst : stepCfg (cbMachine Mf invG invF) x
            ⟨tagPack 3 6 (pack8 l1 r1 c 0 0 0 0 0), c + 1, false⟩ =
            (⟨tagPack 3 6 (pack8 l1 r1 (c + 1) 0 0 0 0 0), c + 2, false⟩, none) := by
          simp [stepCfg, cbMachine, tagUnpack_tagPack (t := 3) (by omega : 6 < 8), hlt, hmv]
        have hrec := ih (c + 1) (by omega) (by omega)
        exact ⟨by rw [runSteps, hst]; exact hrec.1, runSteps_succ_sp hst
          (tagPack_lt_two_pow (t := 3) (by omega)
            (pack8_lt_two_pow (by omega) (by omega) (by omega) hz hz hz hz hz)) hrec.2⟩
  have hp5 : ∀ h : Nat, h ≤ x.length + 1 →
      runSteps (cbMachine Mf invG invF) x (h + 1)
        ⟨tagPack 3 5 (pack8 l1 r1 0 0 0 0 0 0), h, false⟩ =
        (⟨tagPack 3 6 (pack8 l1 r1 0 0 0 0 0 0), 1, false⟩, []) ∧
      ∀ t ≤ h + 1, (runSteps (cbMachine Mf invG invF) x t
        ⟨tagPack 3 5 (pack8 l1 r1 0 0 0 0 0 0), h, false⟩).1.state < 2 ^ (3 + 8 * W) := by
    have hb5 : tagPack 3 5 (pack8 l1 r1 0 0 0 0 0 0) < 2 ^ (3 + 8 * W) :=
      tagPack_lt_two_pow (t := 3) (by omega)
        (pack8_lt_two_pow (by omega) (by omega) hz hz hz hz hz hz)
    have hb6 : tagPack 3 6 (pack8 l1 r1 0 0 0 0 0 0) < 2 ^ (3 + 8 * W) :=
      tagPack_lt_two_pow (t := 3) (by omega)
        (pack8_lt_two_pow (by omega) (by omega) hz hz hz hz hz hz)
    intro h; induction h with
    | zero =>
        intro _
        have hst : stepCfg (cbMachine Mf invG invF) x
            ⟨tagPack 3 5 (pack8 l1 r1 0 0 0 0 0 0), 0, false⟩ =
            (⟨tagPack 3 6 (pack8 l1 r1 0 0 0 0 0 0), 1, false⟩, none) := by
          simp [stepCfg, cbMachine, tagUnpack_tagPack (t := 3) (by omega : 5 < 8), readInput, applyMove]
        exact ⟨by simp [runSteps, hst], runSteps_one_sp hst hb5 hb6⟩
    | succ h ih =>
        intro hle
        have hne : readInput x (h + 1) ≠ .leftEnd := fun e => by
          have := (readInput_eq_leftEnd_iff x (h + 1)).mp e; omega
        have hst : stepCfg (cbMachine Mf invG invF) x
            ⟨tagPack 3 5 (pack8 l1 r1 0 0 0 0 0 0), h + 1, false⟩ =
            (⟨tagPack 3 5 (pack8 l1 r1 0 0 0 0 0 0), h, false⟩, none) := by
          simp [stepCfg, cbMachine, tagUnpack_tagPack (t := 3) (by omega : 5 < 8), hne, applyMove]
        have hrec := ih (by omega)
        exact ⟨by rw [runSteps, hst]; exact hrec.1, runSteps_succ_sp hst hb5 hrec.2⟩
  intro h hh
  have h5 := hp5 h hh; have h6 := hp6 0 (Nat.zero_le _)
  have h56 := runSteps_chain h5.1 (by simpa using h6.1) h5.2 (by simpa using h6.2)
  have h7 := hp7 (r1 - l1) l1 (by omega)
  refine ⟨((h + 1) + (l1 + 1)) + ((r1 - l1) + 1),
    by rw [runSteps_add, h56.1]; dsimp only; exact h7.1,
    by rw [runSteps_add, h56.1]; dsimp only; rw [h7.2.1, show l1 + (r1 - l1) = r1 by omega]; simp,
    fun t ht => ?_⟩
  by_cases hle : t ≤ (h + 1) + (l1 + 1)
  · exact h56.2 t hle
  · rw [show t = ((h + 1) + (l1 + 1)) + (t - ((h + 1) + (l1 + 1))) by omega, runSteps_add, h56.1]
    dsimp only; exact h7.2.2 (t - ((h + 1) + (l1 + 1))) (by omega)

private theorem cbMachine_phase1_rew (Mf : LogSpaceMachine)
    (invG invF : WindowLogSpaceSubroutine) (x : Word)
    (l r l1 r1 par has1 W : Nat)
    (hl : l ≤ x.length) (hr : r ≤ x.length) (hl1 : l1 ≤ x.length) (hr1 : r1 ≤ x.length)
    (hpar : par ≤ 1) (hhas1 : has1 ≤ 1) (hW : x.length + 2 ≤ 2 ^ W)
    (hS0 : (if par = 0 then invG.startState l r else invF.startState l r) < 2 ^ W) :
    ∀ h : Nat, h ≤ x.length + 1 →
      runSteps (cbMachine Mf invG invF) x (h + 1)
        ⟨tagPack 3 1 (pack8 l r l1 r1 par has1 0 0), h, false⟩ =
        (⟨tagPack 3 2 (pack8 l r l1 r1 par has1
          (if par = 0 then invG.startState l r else invF.startState l r) 0), 0, false⟩, []) ∧
      ∀ t ≤ h + 1, (runSteps (cbMachine Mf invG invF) x t
        ⟨tagPack 3 1 (pack8 l r l1 r1 par has1 0 0), h, false⟩).1.state < 2 ^ (3 + 8 * W) := by
  have hz := Nat.two_pow_pos W
  have hb1 : tagPack 3 1 (pack8 l r l1 r1 par has1 0 0) < 2 ^ (3 + 8 * W) :=
    tagPack_lt_two_pow (t := 3) (by omega)
      (pack8_lt_two_pow (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hz hz)
  have hb2 : tagPack 3 2 (pack8 l r l1 r1 par has1
      (if par = 0 then invG.startState l r else invF.startState l r) 0) < 2 ^ (3 + 8 * W) :=
    tagPack_lt_two_pow (t := 3) (by omega)
      (pack8_lt_two_pow (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hS0 hz)
  intro h; induction h with
  | zero =>
      intro _
      have hst : stepCfg (cbMachine Mf invG invF) x
          ⟨tagPack 3 1 (pack8 l r l1 r1 par has1 0 0), 0, false⟩ =
          (⟨tagPack 3 2 (pack8 l r l1 r1 par has1
            (if par = 0 then invG.startState l r else invF.startState l r) 0), 0, false⟩, none) := by
        simp [stepCfg, cbMachine, tagUnpack_tagPack (t := 3) (by omega : 1 < 8), readInput, applyMove]
      exact ⟨by simp [runSteps, hst], runSteps_one_sp hst hb1 hb2⟩
  | succ h ih =>
      intro hle
      have hne : readInput x (h + 1) ≠ .leftEnd := fun e => by
        have := (readInput_eq_leftEnd_iff x (h + 1)).mp e; omega
      have hst : stepCfg (cbMachine Mf invG invF) x
          ⟨tagPack 3 1 (pack8 l r l1 r1 par has1 0 0), h + 1, false⟩ =
          (⟨tagPack 3 1 (pack8 l r l1 r1 par has1 0 0), h, false⟩, none) := by
        simp [stepCfg, cbMachine, tagUnpack_tagPack (t := 3) (by omega : 1 < 8), hne, applyMove]
      have hrec := ih (by omega)
      exact ⟨by rw [runSteps, hst]; exact hrec.1, runSteps_succ_sp hst hb1 hrec.2⟩

private theorem cbMachine_phase2_sub (Mf : LogSpaceMachine)
    (invG invF : WindowLogSpaceSubroutine) (x : Word)
    (l r l1 r1 par has1 W : Nat)
    (hl : l ≤ x.length) (hr : r ≤ x.length) (hl1 : l1 ≤ x.length) (hr1 : r1 ≤ x.length)
    (hpar : par ≤ 1) (hhas1 : has1 ≤ 1) (hW : x.length + 2 ≤ 2 ^ W) :
    let S := if par = 0 then invG else invF
    ∀ (subT : Nat) (wCfg : WinCfg) (res : Option (Nat × Nat)),
      wCfg.result = none → wCfg.head ≤ x.length + 1 →
      (winRunSteps S x l r subT wCfg).result = some res →
      (∀ t ≤ subT, (winRunSteps S x l r t wCfg).state < 2 ^ W) →
      (∀ l' r', res = some (l', r') → l' ≤ x.length ∧ r' ≤ x.length) →
      ∃ stepCnt endH : Nat, endH ≤ x.length + 1 ∧
        runSteps (cbMachine Mf invG invF) x stepCnt
          ⟨tagPack 3 2 (pack8 l r l1 r1 par has1 wCfg.state 0), wCfg.head, false⟩ =
          (match res with
            | some (l', r') =>
                (⟨tagPack 3 1 (pack8 l' r' (if has1 = 0 then l' else l1)
                  (if has1 = 0 then r' else r1) (if par = 0 then 1 else 0) 1 0 0), endH, false⟩, [])
            | none =>
                if par = 0 then
                  (⟨tagPack 3 3 (pack8 0 0 0 0 0 0 0 0), endH, false⟩, [])
                else
                  (⟨tagPack 3 5 (pack8 l1 r1 0 0 0 0 0 0), endH, false⟩, [])) ∧
        ∀ t ≤ stepCnt, (runSteps (cbMachine Mf invG invF) x t
          ⟨tagPack 3 2 (pack8 l r l1 r1 par has1 wCfg.state 0), wCfg.head, false⟩).1.state <
          2 ^ (3 + 8 * W) := by
  intro S; have hz := Nat.two_pow_pos W
  intro subT; induction subT with
  | zero => intro wCfg _ hnone _ hres; simp [winRunSteps] at hres; rw [hnone] at hres; cases hres
  | succ subT ih =>
      intro wCfg res hnone hhead hres hsp hresB
      have hs0 : wCfg.state < 2 ^ W := hsp 0 (Nat.zero_le _)
      have hb0 : tagPack 3 2 (pack8 l r l1 r1 par has1 wCfg.state 0) < 2 ^ (3 + 8 * W) :=
        tagPack_lt_two_pow (t := 3) (by omega)
          (pack8_lt_two_pow (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hs0 hz)
      have hactEq : (if par = 0 then invG.step l r wCfg.state (readInput x wCfg.head)
          else invF.step l r wCfg.state (readInput x wCfg.head)) =
          S.step l r wCfg.state (readInput x wCfg.head) := by
        dsimp [S]; split <;> rfl
      cases hact : S.step l r wCfg.state (readInput x wCfg.head) with
      | cont ns mv =>
          let wCfg₁ : WinCfg := ⟨ns, applyMove x.length wCfg.head mv, none⟩
          have hwstep : winStepCfg S x l r wCfg = wCfg₁ := by simp [winStepCfg, hnone, hact, wCfg₁]
          rcases ih wCfg₁ res rfl (applyMove_le hhead mv) (by simpa [winRunSteps, hwstep] using hres)
            (fun t ht => by simpa [winRunSteps, hwstep] using hsp (t + 1) (Nat.succ_le_succ ht))
            hresB with ⟨sc, endH, hendH, hrun, hspC⟩
          have hst : stepCfg (cbMachine Mf invG invF) x
              ⟨tagPack 3 2 (pack8 l r l1 r1 par has1 wCfg.state 0), wCfg.head, false⟩ =
              (⟨tagPack 3 2 (pack8 l r l1 r1 par has1 ns 0), wCfg₁.head, false⟩, none) := by
            simp [stepCfg, cbMachine, tagUnpack_tagPack (t := 3) (by omega : 2 < 8),
              hactEq, hact, wCfg₁]
          exact ⟨sc + 1, endH, hendH, by rw [runSteps, hst]; exact hrun,
            runSteps_succ_sp hst hb0 hspC⟩
      | done r0 =>
          have hwstep : winStepCfg S x l r wCfg = ⟨wCfg.state, wCfg.head, some r0⟩ := by
            simp [winStepCfg, hnone, hact]
          have hr_eq : r0 = res := by
            rw [winRunSteps, hwstep,
              winRunSteps_done (cfg := ⟨wCfg.state, wCfg.head, some r0⟩) (res := r0) rfl] at hres
            injection hres
          subst hr_eq
          cases r0 with
          | some p =>
              rcases p with ⟨l', r'⟩
              have hbp := hresB l' r' rfl
              have hst : stepCfg (cbMachine Mf invG invF) x
                  ⟨tagPack 3 2 (pack8 l r l1 r1 par has1 wCfg.state 0), wCfg.head, false⟩ =
                  (⟨tagPack 3 1 (pack8 l' r' (if has1 = 0 then l' else l1)
                    (if has1 = 0 then r' else r1) (if par = 0 then 1 else 0) 1 0 0),
                    wCfg.head, false⟩, none) := by
                simp [stepCfg, cbMachine, tagUnpack_tagPack (t := 3) (by omega : 2 < 8),
                  hactEq, hact, applyMove]
              have hb1 : tagPack 3 1 (pack8 l' r' (if has1 = 0 then l' else l1)
                  (if has1 = 0 then r' else r1) (if par = 0 then 1 else 0) 1 0 0) <
                  2 ^ (3 + 8 * W) :=
                tagPack_lt_two_pow (t := 3) (by omega)
                  (pack8_lt_two_pow (by omega) (by omega) (by split <;> omega)
                    (by split <;> omega) (by split <;> omega) (by omega) hz hz)
              exact ⟨1, wCfg.head, hhead, by simp [runSteps, hst], runSteps_one_sp hst hb0 hb1⟩
          | none =>
              by_cases hp0 : par = 0
              · have hactG : invG.step l r wCfg.state (readInput x wCfg.head) = .done none := by
                  simpa [S, hp0] using hact
                have hst : stepCfg (cbMachine Mf invG invF) x
                    ⟨tagPack 3 2 (pack8 l r l1 r1 par has1 wCfg.state 0), wCfg.head, false⟩ =
                    (⟨tagPack 3 3 (pack8 0 0 0 0 0 0 0 0), wCfg.head, false⟩, none) := by
                  simp [stepCfg, cbMachine, tagUnpack_tagPack (t := 3) (by omega : 2 < 8),
                    hp0, hactG, applyMove]
                have hb3 : tagPack 3 3 (pack8 0 0 0 0 0 0 0 0) < 2 ^ (3 + 8 * W) :=
                  tagPack_lt_two_pow (t := 3) (by omega) (pack8_lt_two_pow hz hz hz hz hz hz hz hz)
                exact ⟨1, wCfg.head, hhead, by rw [runSteps, hst]; simp [runSteps, hp0],
                  runSteps_one_sp hst hb0 hb3⟩
              · have hactF : invF.step l r wCfg.state (readInput x wCfg.head) = .done none := by
                  simpa [S, hp0] using hact
                have hst : stepCfg (cbMachine Mf invG invF) x
                    ⟨tagPack 3 2 (pack8 l r l1 r1 par has1 wCfg.state 0), wCfg.head, false⟩ =
                    (⟨tagPack 3 5 (pack8 l1 r1 0 0 0 0 0 0), wCfg.head, false⟩, none) := by
                  simp [stepCfg, cbMachine, tagUnpack_tagPack (t := 3) (by omega : 2 < 8),
                    hp0, hactF, applyMove]
                have hb5 : tagPack 3 5 (pack8 l1 r1 0 0 0 0 0 0) < 2 ^ (3 + 8 * W) :=
                  tagPack_lt_two_pow (t := 3) (by omega)
                    (pack8_lt_two_pow (by omega) (by omega) hz hz hz hz hz hz)
                exact ⟨1, wCfg.head, hhead, by rw [runSteps, hst]; simp [runSteps, hp0],
                  runSteps_one_sp hst hb0 hb5⟩

private theorem cbMachine_loop {f g : Word → Word} (invF : WindowInverter f) (invG : WindowInverter g)
    (Mf : LogSpaceMachine) (SG SF : WindowLogSpaceSubroutine) (x : Word) (W : Nat)
    (hW : x.length + 2 ≤ 2 ^ W)
    (hSG : ∀ l r, l ≤ r → r ≤ x.length →
      (∀ t, (winRunSteps SG x l r t (winInitCfg SG l r)).state < 2 ^ W) ∧
      ∃ T, (winRunSteps SG x l r T (winInitCfg SG l r)).result = some (invG.invStep x l r))
    (hSF : ∀ l r, l ≤ r → r ≤ x.length →
      (∀ t, (winRunSteps SF x l r t (winInitCfg SF l r)).state < 2 ^ W) ∧
      ∃ T, (winRunSteps SF x l r T (winInitCfg SF l r)).result = some (invF.invStep x l r))
    (hMfSp : ∀ t, (runSteps Mf x t (initCfg Mf)).1.state < 2 ^ W)
    {Tf : Nat} (hTf_halt : (runSteps Mf x Tf (initCfg Mf)).1.halted = true)
    (hTf_out : (runSteps Mf x Tf (initCfg Mf)).2 = f x) :
    ∀ (m l r l1 r1 par has1 h : Nat),
      r - l = m → l ≤ r → r ≤ x.length → l1 ≤ r1 → r1 ≤ x.length →
      par ≤ 1 → has1 ≤ 1 → h ≤ x.length + 1 →
      (has1 = 0 → par = 0 ∧ l = 0 ∧ r = x.length) →
      (has1 = 1 → invG.invStep x 0 x.length = some (l1, r1)) →
      ∃ T : Nat,
        (runSteps (cbMachine Mf SG SF) x T
          ⟨tagPack 3 1 (pack8 l r l1 r1 par has1 0 0), h, false⟩).1.halted = true ∧
        (runSteps (cbMachine Mf SG SF) x T
          ⟨tagPack 3 1 (pack8 l r l1 r1 par has1 0 0), h, false⟩).2 =
          (if traceWindowChain invG.invStep invF.invStep x l r (decide (par = 1)) = false then
            f x
          else
            match invG.invStep x 0 x.length with
            | some (a, b) => slice x a b
            | none => f x) ∧
        ∀ t ≤ T, (runSteps (cbMachine Mf SG SF) x t
          ⟨tagPack 3 1 (pack8 l r l1 r1 par has1 0 0), h, false⟩).1.state < 2 ^ (3 + 8 * W) := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
      intro l r l1 r1 par has1 h hm hlr hr hl1r1 hr1 hpar hhas1 hh h0inv h1inv
      have hS0 : (if par = 0 then SG.startState l r else SF.startState l r) < 2 ^ W := by
        by_cases hp : par = 0
        · simp only [hp, ↓reduceIte]; exact (hSG l r hlr hr).1 0
        · simp only [hp, ↓reduceIte]; exact (hSF l r hlr hr).1 0
      have hrew := cbMachine_phase1_rew Mf SG SF x l r l1 r1 par has1 W
        (by omega) hr (by omega) hr1 hpar hhas1 hW hS0 h hh
      let S := if par = 0 then SG else SF
      let fnStep := if par = 0 then invG.invStep x l r else invF.invStep x l r
      have hSspec : (∀ t, (winRunSteps S x l r t (winInitCfg S l r)).state < 2 ^ W) ∧
          ∃ T, (winRunSteps S x l r T (winInitCfg S l r)).result = some fnStep := by
        by_cases hp : par = 0
        · simp only [S, fnStep, hp, ↓reduceIte]; exact hSG l r hlr hr
        · simp only [S, fnStep, hp, ↓reduceIte]; exact hSF l r hlr hr
      rcases hSspec with ⟨hSsp, subT, hSubDone⟩
      have hresB : ∀ l' r', fnStep = some (l', r') → l' ≤ x.length ∧ r' ≤ x.length := fun l' r' hq => by
        by_cases hp : par = 0
        · simp only [fnStep, hp, ↓reduceIte] at hq
          have hs := invG.sound x l r l' r' hlr hr hq; omega
        · simp only [fnStep, hp, ↓reduceIte] at hq
          have hs := invF.sound x l r l' r' hlr hr hq; omega
      rcases cbMachine_phase2_sub Mf SG SF x l r l1 r1 par has1 W
          (by omega) hr (by omega) hr1 hpar hhas1 hW subT (winInitCfg S l r) fnStep
          rfl (Nat.zero_le _) hSubDone (fun t _ => hSsp t) hresB with
        ⟨sc, endH, hendH, hsubRun, hsubSp⟩
      have hinitS : (if par = 0 then SG.startState l r else SF.startState l r) =
          (winInitCfg S l r).state := by
        dsimp [winInitCfg, S]; split <;> rfl
      rw [hinitS] at hrew
      have hc1 := runSteps_chain hrew.1 hsubRun hrew.2 hsubSp
      have hparBool : (if decide (par = 1) then invF.invStep x l r else invG.invStep x l r) = fnStep := by
        dsimp [fnStep]; by_cases hp : par = 0
        · simp [hp]
        · have hp1 : par = 1 := by omega
          simp [hp1]
      cases hfn : fnStep with
      | none =>
          have htr : traceWindowChain invG.invStep invF.invStep x l r (decide (par = 1)) =
              decide (par = 1) := by
            unfold traceWindowChain; rw [hparBool, hfn]
          by_cases hp : par = 0
          · rcases cbMachine_phase34 Mf SG SF x W hW hMfSp hTf_halt hTf_out endH hendH with
              ⟨T3, hT3_h, hT3_o, hT3_sp⟩
            refine ⟨((h + 1) + sc) + T3, ?_, ?_, fun t ht => ?_⟩
            · rw [runSteps_add, hc1.1]; simp only [hfn, hp, ↓reduceIte]; exact hT3_h
            · rw [runSteps_add, hc1.1, hfn, htr]; simp [hp]; exact hT3_o
            · by_cases hle : t ≤ (h + 1) + sc
              · exact hc1.2 t hle
              · rw [show t = ((h + 1) + sc) + (t - ((h + 1) + sc)) by omega, runSteps_add, hc1.1]
                simp only [hfn, hp, ↓reduceIte]; exact hT3_sp (t - ((h + 1) + sc)) (by omega)
          · have hp1 : par = 1 := by omega
            have hhas1_eq : has1 = 1 := by
              cases hhas : has1 with
              | zero => have := (h0inv hhas).1; omega
              | succ _ => omega
            have hG0 := h1inv hhas1_eq
            rcases cbMachine_phase567 Mf SG SF x l1 r1 W hl1r1 hr1 hW endH hendH with
              ⟨T5, hT5_h, hT5_o, hT5_sp⟩
            refine ⟨((h + 1) + sc) + T5, ?_, ?_, fun t ht => ?_⟩
            · rw [runSteps_add, hc1.1]; simp only [hfn, hp, ↓reduceIte]; exact hT5_h
            · rw [runSteps_add, hc1.1, hfn, htr]; simp [hp1, hG0]; exact hT5_o
            · by_cases hle : t ≤ (h + 1) + sc
              · exact hc1.2 t hle
              · rw [show t = ((h + 1) + sc) + (t - ((h + 1) + sc)) by omega, runSteps_add, hc1.1]
                simp only [hfn, hp, ↓reduceIte]; exact hT5_sp (t - ((h + 1) + sc)) (by omega)
      | some p =>
          rcases p with ⟨l', r'⟩
          have hs_bounds : l ≤ l' ∧ l' ≤ r' ∧ r' ≤ r ∧ r' - l' < r - l := by
            by_cases hp : par = 0
            · simp only [fnStep, hp, ↓reduceIte] at hfn
              have hs := invG.sound x l r l' r' hlr hr hfn; exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
            · simp only [fnStep, hp, ↓reduceIte] at hfn
              have hs := invF.sound x l r l' r' hlr hr hfn; exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
          let l1' := if has1 = 0 then l' else l1
          let r1' := if has1 = 0 then r' else r1
          let par' := if par = 0 then 1 else 0
          have hl1' : l1' ≤ r1' ∧ r1' ≤ x.length := by
            dsimp [l1', r1']; split
            · exact ⟨hs_bounds.2.1, Nat.le_trans hs_bounds.2.2.1 hr⟩
            · exact ⟨hl1r1, hr1⟩
          have h1inv' : (1 : Nat) = 1 → invG.invStep x 0 x.length = some (l1', r1') := fun _ => by
            dsimp [l1', r1']; by_cases hz1 : has1 = 0
            · simp only [hz1, ↓reduceIte]
              rcases h0inv hz1 with ⟨hp0, hl0, hr0⟩
              simp only [fnStep, hp0, hl0, hr0, ↓reduceIte] at hfn; exact hfn
            · simp only [hz1, ↓reduceIte]; exact h1inv (by omega)
          rcases ih (r' - l') (by omega) l' r' l1' r1' par' 1 endH rfl
              hs_bounds.2.1 (Nat.le_trans hs_bounds.2.2.1 hr) hl1'.1 hl1'.2
              (by dsimp [par']; split <;> omega) (Nat.le_refl _) hendH
              (fun h0 => by cases h0) h1inv' with ⟨T2, hT2_h, hT2_o, hT2_sp⟩
          have htrStep : traceWindowChain invG.invStep invF.invStep x l r (decide (par = 1)) =
              traceWindowChain invG.invStep invF.invStep x l' r' (decide (par' = 1)) := by
            conv => lhs; unfold traceWindowChain
            rw [hparBool, hfn]
            simp only [hs_bounds.2.2.2, ↓reduceDIte]
            congr 1; dsimp [par']; by_cases hp : par = 0 <;> simp [hp]; omega
          refine ⟨((h + 1) + sc) + T2, ?_, ?_, fun t ht => ?_⟩
          · rw [runSteps_add, hc1.1]; simp only [hfn]; exact hT2_h
          · rw [runSteps_add, hc1.1]; simp only [hfn, List.nil_append, htrStep]; exact hT2_o
          · by_cases hle : t ≤ (h + 1) + sc
            · exact hc1.2 t hle
            · rw [show t = ((h + 1) + sc) + (t - ((h + 1) + sc)) by omega, runSteps_add, hc1.1]
              simp only [hfn]; exact hT2_sp (t - ((h + 1) + sc)) (by omega)

/-- `cbForward f invG.invStep invF.invStep` belongs to `FL` whenever `f ∈ FL` and
    `invF`, `invG` are `WindowInverter`s. -/
theorem logSpaceFn_cbForward {f g : Word → Word} (hf : LogSpaceFn f)
    (invF : WindowInverter f) (invG : WindowInverter g) :
    LogSpaceFn (cbForward f invG.invStep invF.invStep) := by
  rcases hf with ⟨Mf, cf, df, hMf⟩
  rcases invG.window_computable with ⟨SG, cg, dg, hSG⟩
  rcases invF.window_computable with ⟨SF, cf', df', hSF⟩
  let C := max 1 (max cf (max cg cf'))
  let D := max 1 (max df (max dg df'))
  refine ⟨cbMachine Mf SG SF, 8 * C, 3 + 8 * D, fun x => ?_⟩
  let W := C * Nat.log2 (x.length + 2) + D
  have hWlen : x.length + 2 ≤ 2 ^ W := by
    have hC : 1 ≤ C := Nat.le_max_left _ _
    have hD : 1 ≤ D := Nat.le_max_left _ _
    have hm := Nat.mul_le_mul_right (Nat.log2 (x.length + 2)) hC
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le (lt_two_pow_log2_succ (x.length + 2))
      (Nat.pow_le_pow_right (by omega) (by dsimp [W]; omega)))
  have hWf_le : workSpaceLimit cf df x.length ≤ W := by
    have hC : cf ≤ C := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have hD : df ≤ D := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have hm := Nat.mul_le_mul_right (Nat.log2 (x.length + 2)) hC
    dsimp [W, workSpaceLimit]; omega
  have hWg_le : workSpaceLimit cg dg x.length ≤ W := by
    have hC : cg ≤ C := Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    have hD : dg ≤ D := Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    have hm := Nat.mul_le_mul_right (Nat.log2 (x.length + 2)) hC
    dsimp [W, workSpaceLimit]; omega
  have hWfi_le : workSpaceLimit cf' df' x.length ≤ W := by
    have hC : cf' ≤ C := Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    have hD : df' ≤ D := Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    have hm := Nat.mul_le_mul_right (Nat.log2 (x.length + 2)) hC
    dsimp [W, workSpaceLimit]; omega
  rcases hMf x with ⟨hMfSp0, Tf, hTf_halt, hTf_out⟩
  have hMfSp : ∀ t, (runSteps Mf x t (initCfg Mf)).1.state < 2 ^ W := fun t =>
    Nat.lt_of_lt_of_le (hMfSp0 t) (Nat.pow_le_pow_right (by omega) hWf_le)
  have hSGW : ∀ l r, l ≤ r → r ≤ x.length →
      (∀ t, (winRunSteps SG x l r t (winInitCfg SG l r)).state < 2 ^ W) ∧
      ∃ T, (winRunSteps SG x l r T (winInitCfg SG l r)).result = some (invG.invStep x l r) :=
    fun l r hlr hr =>
      let h := hSG x l r hlr hr
      ⟨fun t => Nat.lt_of_lt_of_le (h.1 t) (Nat.pow_le_pow_right (by omega) hWg_le), h.2⟩
  have hSFW : ∀ l r, l ≤ r → r ≤ x.length →
      (∀ t, (winRunSteps SF x l r t (winInitCfg SF l r)).state < 2 ^ W) ∧
      ∃ T, (winRunSteps SF x l r T (winInitCfg SF l r)).result = some (invF.invStep x l r) :=
    fun l r hlr hr =>
      let h := hSF x l r hlr hr
      ⟨fun t => Nat.lt_of_lt_of_le (h.1 t) (Nat.pow_le_pow_right (by omega) hWfi_le), h.2⟩
  have hp0 := cbMachine_phase0 Mf SG SF x W hWlen
  rcases cbMachine_loop invF invG Mf SG SF x W hWlen hSGW hSFW hMfSp hTf_halt hTf_out
      x.length 0 x.length 0 0 0 0 (x.length + 1) rfl (Nat.zero_le _) (Nat.le_refl _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.le_refl _)
      (fun _ => ⟨rfl, rfl, rfl⟩) (fun h => by cases h) with ⟨Tloop, hTh, hTo, hTsp⟩
  have hlim : 3 + 8 * W = workSpaceLimit (8 * C) (3 + 8 * D) x.length := by
    dsimp [W, workSpaceLimit]; rw [Nat.mul_add, Nat.mul_assoc]; omega
  have hHalted : (runSteps (cbMachine Mf SG SF) x ((x.length + 2) + Tloop)
      (initCfg (cbMachine Mf SG SF))).1.halted = true := by
    rw [runSteps_add, hp0.1]; exact hTh
  have hSpLe : ∀ t ≤ (x.length + 2) + Tloop,
      (runSteps (cbMachine Mf SG SF) x t (initCfg (cbMachine Mf SG SF))).1.state <
        2 ^ (3 + 8 * W) := fun t ht => by
    by_cases hle : t ≤ x.length + 2
    · exact hp0.2 t hle
    · rw [show t = (x.length + 2) + (t - (x.length + 2)) by omega, runSteps_add, hp0.1]
      exact hTsp (t - (x.length + 2)) (by omega)
  exact ⟨fun t => by rw [← hlim]; exact runSteps_all_sp_of_halted hHalted hSpLe t,
    (x.length + 2) + Tloop, hHalted, by
      rw [runSteps_add, hp0.1]; dsimp only; rw [List.nil_append, hTo]; rfl⟩

/-- **Flagship Theorem 1 (`hart78_pointer_window_logspace_cantor_bernstein`):**
    Pointer-window log-space Cantor–Bernstein theorem (Hartmanis 1978, Theorem 1):
    given `f : A ≤_m^{log} B` and `g : B ≤_m^{log} A` with `WindowInverter`s `invF`, `invG`,
    the explicit pointer-window bijection `cbForward f invG.invStep invF.invStep` witnesses
    `IsLogSpaceIsomorphic A B`. -/
theorem hart78_pointer_window_logspace_cantor_bernstein {A B : Word → Bool} {f g : Word → Word}
    (hf_fl : LogSpaceFn f) (hg_fl : LogSpaceFn g)
    (hf_red : ∀ x, A x = B (f x)) (hg_red : ∀ y, B y = A (g y))
    (invF : WindowInverter f) (invG : WindowInverter g) :
    IsLogSpaceIsomorphic A B :=
  ⟨cbForward f invG.invStep invF.invStep,
   cbForward g invF.invStep invG.invStep,
   logSpaceFn_cbForward hf_fl invF invG,
   logSpaceFn_cbForward hg_fl invG invF,
   cbForward_left_inv invF invG,
   cbForward_left_inv invG invF,
   cbForward_preserves_lang invF invG hf_red hg_red⟩

/-- Prop-level wrapper for the pointer-window log-space Cantor–Bernstein theorem. -/
theorem hart78_logspace_cantor_bernstein {A B : Word → Bool} {f g : Word → Word}
    (hf_fl : LogSpaceFn f) (hg_fl : LogSpaceFn g)
    (hf_red : ∀ x, A x = B (f x)) (hg_red : ∀ y, B y = A (g y))
    (hinvF : IsPointerWindowLogSpaceInvertible f)
    (hinvG : IsPointerWindowLogSpaceInvertible g) :
    IsLogSpaceIsomorphic A B := by
  rcases hinvF with ⟨invF⟩
  rcases hinvG with ⟨invG⟩
  exact hart78_pointer_window_logspace_cantor_bernstein hf_fl hg_fl hf_red hg_red invF invG

/-- **Flagship Theorem 2 (`hart78_paddable_logspace_interreducible_iso`):**
    Hartmanis (1978), Theorem 2: if `A` and `B` are both log-space paddable and
    `≤_m^{log}`-interreducible, then `A` and `B` are log-space isomorphic (`A ≅_{log} B`). -/
theorem hart78_paddable_logspace_interreducible_iso {A B : Word → Bool}
    (hPadA : IsLogSpacePaddable A) (hPadB : IsLogSpacePaddable B)
    (hAB : LogSpaceRed A B) (hBA : LogSpaceRed B A) :
    IsLogSpaceIsomorphic A B := by
  rcases hPadA with ⟨PA⟩
  rcases hPadB with ⟨PB⟩
  rcases hAB with ⟨r, hr_fl, hr_red⟩
  rcases hBA with ⟨s, hs_fl, hs_red⟩
  let f : Word → Word := fun x => PB.pad (r x) x
  let g : Word → Word := fun y => PA.pad (s y) y
  have hf_fl : LogSpaceFn f := PB.pad_with_FL r hr_fl
  have hg_fl : LogSpaceFn g := PA.pad_with_FL s hs_fl
  have hf_red : ∀ x, A x = B (f x) := fun x => by
    dsimp [f]; rw [PB.preserves (r x) x]; exact hr_red x
  have hg_red : ∀ y, B y = A (g y) := fun y => by
    dsimp [g]; rw [PA.preserves (s y) y]; exact hs_red y
  exact hart78_pointer_window_logspace_cantor_bernstein hf_fl hg_fl hf_red hg_red
    (windowInverter_of_padding_red PB hr_fl)
    (windowInverter_of_padding_red PA hs_fl)

/-- Log-space many-one completeness of a language `L` for a complexity class `C`. -/
def IsLogSpaceComplete (C : (Word → Bool) → Prop) (L : Word → Bool) : Prop :=
  C L ∧ ∀ A : Word → Bool, C A → LogSpaceRed A L

/-- Any two log-space-paddable `≤_m^{log}`-complete languages for any class `C` are `≅_{log}`. -/
theorem hart78_complete_paddable_iso {C : (Word → Bool) → Prop} {A B : Word → Bool}
    (hCA : IsLogSpaceComplete C A) (hCB : IsLogSpaceComplete C B)
    (hPadA : IsLogSpacePaddable A) (hPadB : IsLogSpacePaddable B) :
    IsLogSpaceIsomorphic A B :=
  hart78_paddable_logspace_interreducible_iso hPadA hPadB (hCB.2 A hCA.1) (hCA.2 B hCB.1)

/-- **Complete-Set Corollaries (`hart78_sat_qbf_reach_logspace_isomorphisms`):**
    Any log-space-paddable language `≤_m^{log}`-interreducible with `cnfSatLang`,
    `graphReachLang`, `cvpLang`, or `tqbfLang` is log-space isomorphic to it. -/
theorem hart78_sat_qbf_reach_logspace_isomorphisms :
    (∀ L : Word → Bool, IsLogSpacePaddable L →
      LogSpaceRed L cnfSatLang → LogSpaceRed cnfSatLang L →
      IsLogSpaceIsomorphic L cnfSatLang) ∧
    (∀ L : Word → Bool, IsLogSpacePaddable L →
      LogSpaceRed L graphReachLang → LogSpaceRed graphReachLang L →
      IsLogSpaceIsomorphic L graphReachLang) ∧
    (∀ L : Word → Bool, IsLogSpacePaddable L →
      LogSpaceRed L cvpLang → LogSpaceRed cvpLang L →
      IsLogSpaceIsomorphic L cvpLang) ∧
    (∀ L : Word → Bool, IsLogSpacePaddable L →
      LogSpaceRed L tqbfLang → LogSpaceRed tqbfLang L →
      IsLogSpaceIsomorphic L tqbfLang) :=
  ⟨fun _ hP h1 h2 => hart78_paddable_logspace_interreducible_iso hP cnfSatLang_paddable h1 h2,
   fun _ hP h1 h2 => hart78_paddable_logspace_interreducible_iso hP graphReachLang_paddable h1 h2,
   fun _ hP h1 h2 => hart78_paddable_logspace_interreducible_iso hP cvpLang_paddable h1 h2,
   fun _ hP h1 h2 => hart78_paddable_logspace_interreducible_iso hP tqbfLang_paddable h1 h2⟩

end PNP.Hart78LogSpaceIsomorphismTheoremCore
