/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Selman94MultivaluedFnClassesCore

/-!
# Collapse Equivalences and Disjoint `co-NP` Separability (Selman 1994)

This module proves the core structural collapse equivalences and disjoint `co-NP` separability
theorems of Alan L. Selman, *"A taxonomy of complexity classes of functions"*, *Journal of Computer
and System Sciences* **48**(2):357–381 (April 1994), `doi:10.1016/s0022-0000(05)80009-1`.

## Main Results

1. **Flagship Theorem 1A (`selman94_npsvt_eq_pft_iff_p_eq_np_inter_conp`):**
   `NPSV_t = PF_t ↔ P = NP ∩ co-NP`.
2. **Flagship Theorem 1B (`selman94_npsv_eq_pf_iff_p_eq_np`,
   `selman94_npmv_refines_pf_iff_p_eq_np`, `selman94_npmvt_refines_pft_iff`):**
   - `NPSV = PF ↔ NPMV ⊆_c PF ↔ P = NP` (establishing the exact partial-vs-total dichotomy between
     `NPSV = PF` and `NPSV_t = PF_t`).
   - `P = NP → NPMV_t ⊆_c PF_t`, and the exact decomposition
     `NPMV_t ⊆_c PF_t ↔ (NPMV_t ⊆_c NPSV_t ∧ P = NP ∩ co-NP)`.
3. **Flagship Theorem 1C (`selman94_pfnp_eq_npsv_iff_np_eq_conp`,
   `selman94_pftnp_eq_npsvt_iff_np_eq_conp`):**
   `PF^{NP} = NPSV ↔ PF_t^{NP} = NPSV_t ↔ NP = co-NP`.
4. **Flagship Theorem 2 (Disjoint `co-NP` Separability):**
   - Exact equivalence for Boolean-valued and constant-length total multivalued functions:
     `NPMV_{t,bool} ⊆_c NPSV_t ↔ (∀ k, NPMV_{t,len k} ⊆_c NPSV_t) ↔` every disjoint `co-NP` pair
     has an `NP ∩ co-NP` separator (`selman94_npmvtBool_refines_npsvt_iff_conp_sep`,
     `selman94_npmvtLen_refines_npsvt_iff_conp_sep`), and analogously for `P`-separability against
     `PF_t` (`selman94_npmvtBool_refines_pft_iff_conp_psep`).
   - Full `NPMV_t ⊆_c NPSV_t` implies global disjoint `co-NP` separability
     (`selman94_npmvt_refines_npsvt_implies_conp_sep`) and follows via fixed-length padded prefix
     extension from `NP`-promise-disjoint `co-NP` separability
     (`selman94_npmvt_refines_npsvt_of_promise_conp_sep`).

## Scope Notes

- As established by Homer–Selman (1992) and Fenner–Fortnow–Naik–Rogers (1996), `NPMV_t ⊆_c PF_t`
  does not imply `P = NP` by relativizing techniques; accordingly, this module proves the exact
  characterization `NPMV_t ⊆_c PF_t ↔ (NPMV_t ⊆_c NPSV_t ∧ P = NP ∩ co-NP)` together with the
  unconditional implication `P = NP → NPMV_t ⊆_c PF_t`.
- In bit-by-bit prefix extension for arbitrary polynomial-length `NPMV_t` functions, the no-0 and
  no-1 extension languages are disjoint on the `NP` promise of valid prefixes (though both hold on
  unreachable dead-end prefixes); both the global-disjoint equivalence for `NPMV_{t,bool}` /
  `NPMV_{t,len k}` and the promise-disjoint sufficient condition for full `NPMV_t` are proved.
-/

set_option autoImplicit false

namespace PNP.Selman94CollapseAndSeparabilityCore

open PNP.Selman94MultivaluedFnClassesCore

/-! ## Section 1: Additional `PolyDetProg` Utilities, Characteristic Functions, and Oracle Elimination -/

/-- Exact length equality test on `PolyDetProg` outputs: returns `[decide (u.length = v.length)]`. -/
def PolyDetProg.eqLen (P Q : PolyDetProg) : PolyDetProg :=
  (PolyDetProg.eq (PolyDetProg.comp PolyDetProg.lenUnary P)
    (PolyDetProg.comp PolyDetProg.lenUnary Q)).ofEq
    (fun x => match P.eval x, Q.eval x with
      | some u, some v => some [decide (u.length = v.length)]
      | _, _ => none)
    (fun x => by
      simp only [PolyDetProg.eq_eval, PolyDetProg.comp_eval]
      cases P.eval x with
      | none => rfl
      | some u =>
        cases Q.eval x with
        | none => rfl
        | some v =>
          simp only [Option.bind_some, PolyDetProg.lenUnary_eval, Option.some.injEq]
          congr 1; congr 1
          have hiff : unaryOfNat u.length = unaryOfNat v.length ↔ u.length = v.length := by
            constructor
            · intro h; have := congrArg List.length h; simpa using this
            · intro h; rw [h]
          exact propext hiff)

/-- Evaluation simp lemma for `PolyDetProg.eqLen`. -/
@[simp] theorem PolyDetProg.eqLen_eval (P Q : PolyDetProg) (x : Word) :
    (PolyDetProg.eqLen P Q).eval x =
      match P.eval x, Q.eval x with
      | some u, some v => some [decide (u.length = v.length)]
      | _, _ => none := rfl

private theorem foldBitsEval_tail (iter ctx acc : Word) :
    foldBitsEval (fun u => some (fstWord (sndWord u)).tail) iter ctx acc =
      some (acc.drop iter.length) := by
  induction iter generalizing acc with
  | nil => simp [foldBitsEval]
  | cons _ rest ih =>
    simp only [foldBitsEval, fstWord_pairWord, sndWord_pairWord, List.length_cons]
    rw [ih acc.tail, ← List.drop_one, List.drop_drop, Nat.add_comm]

/-- Extract the `idx.length`-th bit of `y` from `pairWord y idx`, defaulting to `false` past end. -/
def PolyDetProg.getBit : PolyDetProg :=
  let step : PolyDetProg :=
    (PolyDetProg.tail (PolyDetProg.fst (PolyDetProg.snd .id))).ofEq
      (fun u => some (fstWord (sndWord u)).tail) (fun _ => rfl)
  let dropP : PolyDetProg :=
    PolyDetProg.foldBits .id step 1 1 (fun w pref _ _ acc hinit _ hfe => by
      simp only [PolyDetProg.id_eval, Option.some.injEq] at hinit; subst hinit
      have hfe' : foldBitsEval (fun u => some (fstWord (sndWord u)).tail) pref (sndWord w) (sndWord w) =
          some acc := hfe
      rw [foldBitsEval_tail] at hfe'; cases hfe'
      have h1 : ((sndWord w).drop pref.length).length ≤ (sndWord w).length := by simp
      have h2 := sndWord_length_le w
      have h3 : w.length ≤ polyBound 1 1 w.length := by
        have := linear_le_polyBound 1 0 w.length; simpa using this
      omega)
  let shifted : PolyDetProg :=
    PolyDetProg.comp dropP (PolyDetProg.pair (PolyDetProg.snd .id) (PolyDetProg.fst .id))
  (PolyDetProg.cond (PolyDetProg.head shifted) (.const [true]) (.const [false])).ofEq
    (fun w => some [(fstWord w)[(sndWord w).length]?.getD false])
    (fun w => by
      simp only [PolyDetProg.cond_eval, PolyDetProg.head_eval, shifted, PolyDetProg.comp_eval,
        PolyDetProg.pair_eval, PolyDetProg.snd_eval, PolyDetProg.fst_eval, PolyDetProg.id_eval,
        PolyDetProg.const_eval, Option.map_some, Option.bind_some, dropP, PolyDetProg.foldBits_eval,
        sndWord_pairWord, fstWord_pairWord]
      change (match (foldBitsEval (fun u => some (fstWord (sndWord u)).tail) (sndWord w) (fstWord w)
        (fstWord w)).map headWord with
        | none => none | some (true :: _) => some [true] | some _ => some [false]) = _
      rw [foldBitsEval_tail]
      simp only [Option.map_some]
      cases hdrop : (fstWord w).drop (sndWord w).length with
      | nil =>
        have hnone : (fstWord w)[(sndWord w).length]? = none := by
          have := congrArg List.head? hdrop; simpa [List.head?_drop] using this
        simp [headWord, hnone]
      | cons b _ =>
        have hsome : (fstWord w)[(sndWord w).length]? = some b := by
          have := congrArg List.head? hdrop; simpa [List.head?_drop] using this
        cases b <;> simp [headWord, hsome])

/-- Evaluation simp lemma for `PolyDetProg.getBit`. -/
@[simp] theorem PolyDetProg.getBit_eval (w : Word) :
    PolyDetProg.getBit.eval w = some [(fstWord w)[(sndWord w).length]?.getD false] := rfl

/-- Characteristic total single-valued function `χ_L` of a decision language `L`. -/
def charFn (L : Lang) : MVFn :=
  fun x y => (L x ∧ y = [true]) ∨ (¬L x ∧ y = [false])

/-- `charFn L` is total for every language `L`. -/
theorem charFn_isTotal (L : Lang) : IsTotal (charFn L) := by
  intro x
  by_cases hx : L x
  · exact ⟨[true], Or.inl ⟨hx, rfl⟩⟩
  · exact ⟨[false], Or.inr ⟨hx, rfl⟩⟩

/-- `charFn L` is single-valued for every language `L`. -/
theorem charFn_isSingleValued (L : Lang) : IsSingleValued (charFn L) := by
  intro x y₁ y₂ h₁ h₂
  rcases h₁ with ⟨hx, rfl⟩ | ⟨hx, rfl⟩ <;> rcases h₂ with ⟨hx', rfl⟩ | ⟨hx', rfl⟩
  · rfl
  · exact absurd hx hx'
  · exact absurd hx' hx
  · rfl

/-- `χ_L ∈ PF_t` if and only if `L ∈ P`. -/
theorem charFn_inPFt_iff (L : Lang) : InPFt (charFn L) ↔ InP L := by
  constructor
  · rintro ⟨⟨P, hP⟩, _⟩
    refine ⟨P, fun x => ?_, fun x => ?_⟩
    · by_cases hx : L x
      · exact ⟨true, (hP x [true]).mp (Or.inl ⟨hx, rfl⟩)⟩
      · exact ⟨false, (hP x [false]).mp (Or.inr ⟨hx, rfl⟩)⟩
    · constructor
      · intro hx; exact (hP x [true]).mp (Or.inl ⟨hx, rfl⟩)
      · intro hev
        rcases (hP x [true]).mpr hev with ⟨hx, _⟩ | ⟨_, hne⟩
        · exact hx
        · cases hne
  · rintro ⟨P, hBool, hP⟩
    refine ⟨⟨P, fun x y => ?_⟩, charFn_isTotal L⟩
    obtain ⟨b, hb⟩ := hBool x
    constructor
    · rintro (⟨hx, rfl⟩ | ⟨hnx, rfl⟩)
      · exact (hP x).mp hx
      · cases b with
        | true => exact absurd ((hP x).mpr hb) hnx
        | false => exact hb
    · intro hev
      rw [hb] at hev; cases hev
      cases b with
      | true => exact Or.inl ⟨(hP x).mpr hb, rfl⟩
      | false =>
        refine Or.inr ⟨fun hx => ?_, rfl⟩
        have ht := (hP x).mp hx; rw [hb] at ht; cases ht

/-- If `L ∈ NP ∩ co-NP`, then `χ_L ∈ NPSV_t`. -/
theorem charFn_inNPSVt_of_np_inter_conp {L : Lang} (hNP : InNP L) (hCoNP : InCoNP L) :
    InNPSVt (charFn L) := by
  rcases hNP with ⟨V₁, hV₁⟩
  rcases hCoNP with ⟨V₀, hV₀⟩
  let cw := max V₁.cw V₀.cw + 4
  let dw := max V₁.dw V₀.dw
  let xP : PolyDetProg := PolyDetProg.fst .id
  let wP : PolyDetProg := PolyDetProg.snd .id
  let bP : PolyDetProg := PolyDetProg.fst wP
  let vP : PolyDetProg := PolyDetProg.snd wP
  let chk1 : PolyDetProg :=
    PolyDetProg.andBool (PolyDetProg.leLen vP (PolyDetProg.comp (PolyDetProg.polyUnary V₁.cw V₁.dw) xP))
      (PolyDetProg.tryElse (PolyDetProg.eq (PolyDetProg.comp V₁.prog (PolyDetProg.pair xP vP)) (.const [true]))
        (.const [false]))
  let chk0 : PolyDetProg :=
    PolyDetProg.andBool (PolyDetProg.leLen vP (PolyDetProg.comp (PolyDetProg.polyUnary V₀.cw V₀.dw) xP))
      (PolyDetProg.tryElse (PolyDetProg.eq (PolyDetProg.comp V₀.prog (PolyDetProg.pair xP vP)) (.const [true]))
        (.const [false]))
  let prog : PolyDetProg :=
    PolyDetProg.cond bP (PolyDetProg.cond chk1 (.const [true]) .undef)
      (PolyDetProg.cond chk0 (.const [false]) .undef)
  have hT : ∀ x y, charFn L x y ↔ (NondetFnTransducer.mk prog cw dw).rel x y := by
    intro x y
    have hchk1 : ∀ w, chk1.eval (pairWord x w) = some [decide (
        (sndWord w).length ≤ polyBound V₁.cw V₁.dw x.length ∧
        V₁.prog.eval (pairWord x (sndWord w)) = some [true])] := fun w => by
      simp only [chk1, PolyDetProg.andBool_eval, PolyDetProg.leLen_eval, PolyDetProg.comp_eval,
        PolyDetProg.polyUnary_eval, PolyDetProg.tryElse_eval, PolyDetProg.eq_eval, PolyDetProg.pair_eval,
        PolyDetProg.const_eval, xP, vP, wP, PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval,
        Option.map_some, Option.bind_some, fstWord_pairWord, sndWord_pairWord, unaryOfNat_length]
      cases V₁.prog.eval (pairWord x (sndWord w)) with
      | none => by_cases hl : (sndWord w).length ≤ polyBound V₁.cw V₁.dw x.length <;> simp [hl]
      | some u =>
        by_cases hl : (sndWord w).length ≤ polyBound V₁.cw V₁.dw x.length <;>
          by_cases hu : u = [true] <;> simp [hl, hu]
    have hchk0 : ∀ w, chk0.eval (pairWord x w) = some [decide (
        (sndWord w).length ≤ polyBound V₀.cw V₀.dw x.length ∧
        V₀.prog.eval (pairWord x (sndWord w)) = some [true])] := fun w => by
      simp only [chk0, PolyDetProg.andBool_eval, PolyDetProg.leLen_eval, PolyDetProg.comp_eval,
        PolyDetProg.polyUnary_eval, PolyDetProg.tryElse_eval, PolyDetProg.eq_eval, PolyDetProg.pair_eval,
        PolyDetProg.const_eval, xP, vP, wP, PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval,
        Option.map_some, Option.bind_some, fstWord_pairWord, sndWord_pairWord, unaryOfNat_length]
      cases V₀.prog.eval (pairWord x (sndWord w)) with
      | none => by_cases hl : (sndWord w).length ≤ polyBound V₀.cw V₀.dw x.length <;> simp [hl]
      | some u =>
        by_cases hl : (sndWord w).length ≤ polyBound V₀.cw V₀.dw x.length <;>
          by_cases hu : u = [true] <;> simp [hl, hu]
    have hbw : ∀ v n, v.length ≤ polyBound (max V₁.cw V₀.cw) dw n →
        (pairWord [true] v).length ≤ polyBound cw dw n ∧
        (pairWord [false] v).length ≤ polyBound cw dw n := fun v n hv => by
      have h4 : polyBound (max V₁.cw V₀.cw) dw n + 4 ≤ polyBound cw dw n :=
        polyBound_add_const_le (max V₁.cw V₀.cw) dw 4 n
      simp only [pairWord_length, List.length_singleton]; omega
    constructor
    · rintro (⟨hx, rfl⟩ | ⟨hnx, rfl⟩)
      · obtain ⟨v, hv, hacc⟩ := (hV₁ x).mp hx
        have hv' : v.length ≤ polyBound (max V₁.cw V₀.cw) dw x.length :=
          le_trans hv (polyBound_mono (le_max_left _ _) (le_max_left _ _) le_rfl)
        refine ⟨pairWord [true] v, (hbw v x.length hv').1, ?_⟩
        simp only [prog, PolyDetProg.cond_eval, bP, wP, PolyDetProg.fst_eval, PolyDetProg.snd_eval,
          PolyDetProg.id_eval, Option.map_some, fstWord_pairWord, sndWord_pairWord, hchk1,
          PolyDetProg.const_eval, hv, hacc, and_self, decide_true]
      · obtain ⟨v, hv, hacc⟩ := (hV₀ x).mp hnx
        have hv' : v.length ≤ polyBound (max V₁.cw V₀.cw) dw x.length :=
          le_trans hv (polyBound_mono (le_max_right _ _) (le_max_right _ _) le_rfl)
        refine ⟨pairWord [false] v, (hbw v x.length hv').2, ?_⟩
        simp only [prog, PolyDetProg.cond_eval, bP, wP, PolyDetProg.fst_eval, PolyDetProg.snd_eval,
          PolyDetProg.id_eval, Option.map_some, fstWord_pairWord, sndWord_pairWord, hchk0,
          PolyDetProg.const_eval, hv, hacc, and_self, decide_true]
    · rintro ⟨w, _, hev⟩
      simp only [prog, PolyDetProg.cond_eval, bP, wP, PolyDetProg.fst_eval, PolyDetProg.snd_eval,
        PolyDetProg.id_eval, Option.map_some, sndWord_pairWord, hchk1, hchk0,
        PolyDetProg.const_eval, PolyDetProg.undef_eval] at hev
      cases hfw : fstWord w with
      | nil =>
        rw [hfw] at hev
        by_cases hc : (sndWord w).length ≤ polyBound V₀.cw V₀.dw x.length ∧
            V₀.prog.eval (pairWord x (sndWord w)) = some [true]
        · rw [decide_eq_true hc] at hev; cases hev
          exact Or.inr ⟨(hV₀ x).mpr ⟨sndWord w, hc.1, hc.2⟩, rfl⟩
        · rw [decide_eq_false hc] at hev; cases hev
      | cons b _ =>
        rw [hfw] at hev
        cases b with
        | true =>
          by_cases hc : (sndWord w).length ≤ polyBound V₁.cw V₁.dw x.length ∧
              V₁.prog.eval (pairWord x (sndWord w)) = some [true]
          · rw [decide_eq_true hc] at hev; cases hev
            exact Or.inl ⟨(hV₁ x).mpr ⟨sndWord w, hc.1, hc.2⟩, rfl⟩
          · rw [decide_eq_false hc] at hev; cases hev
        | false =>
          by_cases hc : (sndWord w).length ≤ polyBound V₀.cw V₀.dw x.length ∧
              V₀.prog.eval (pairWord x (sndWord w)) = some [true]
          · rw [decide_eq_true hc] at hev; cases hev
            exact Or.inr ⟨(hV₀ x).mpr ⟨sndWord w, hc.1, hc.2⟩, rfl⟩
          · rw [decide_eq_false hc] at hev; cases hev
  exact ⟨⟨⟨⟨prog, cw, dw⟩, hT⟩, charFn_isSingleValued L⟩, charFn_isTotal L⟩

/-- If `χ_L ∈ NPMV`, then `L ∈ NP`. -/
theorem inNP_of_charFn_inNPMV {L : Lang} (h : InNPMV (charFn L)) : InNP L := by
  rcases h with ⟨T, hT⟩
  let ver : PolyDetProg :=
    PolyDetProg.tryElse (PolyDetProg.eq T.prog (.const [true])) (.const [false])
  refine ⟨⟨ver, T.cw, T.dw⟩, fun x => ?_⟩
  have hver : ∀ w, ver.eval (pairWord x w) = some [true] ↔ T.prog.eval (pairWord x w) = some [true] :=
    fun w => by
      simp only [ver, PolyDetProg.tryElse_eval, PolyDetProg.eq_eval, PolyDetProg.const_eval]
      cases T.prog.eval (pairWord x w) <;> simp
  constructor
  · intro hx
    obtain ⟨w, hw, hev⟩ := (hT x [true]).mp (Or.inl ⟨hx, rfl⟩)
    exact ⟨w, hw, (hver w).mpr hev⟩
  · rintro ⟨w, hw, hacc⟩
    rcases (hT x [true]).mpr ⟨w, hw, (hver w).mp hacc⟩ with ⟨hx, _⟩ | ⟨_, hne⟩
    · exact hx
    · cases hne

/-- If `χ_L ∈ NPMV`, then `L ∈ co-NP`. -/
theorem inCoNP_of_charFn_inNPMV {L : Lang} (h : InNPMV (charFn L)) : InCoNP L := by
  rcases h with ⟨T, hT⟩
  let ver : PolyDetProg :=
    PolyDetProg.tryElse (PolyDetProg.eq T.prog (.const [false])) (.const [false])
  refine ⟨⟨ver, T.cw, T.dw⟩, fun x => ?_⟩
  have hver : ∀ w, ver.eval (pairWord x w) = some [true] ↔ T.prog.eval (pairWord x w) = some [false] :=
    fun w => by
      simp only [ver, PolyDetProg.tryElse_eval, PolyDetProg.eq_eval, PolyDetProg.const_eval]
      cases T.prog.eval (pairWord x w) <;> simp
  constructor
  · intro hnx
    obtain ⟨w, hw, hev⟩ := (hT x [false]).mp (Or.inr ⟨hnx, rfl⟩)
    exact ⟨w, hw, (hver w).mpr hev⟩
  · rintro ⟨w, hw, hacc⟩
    rcases (hT x [false]).mpr ⟨w, hw, (hver w).mp hacc⟩ with ⟨_, hne⟩ | ⟨hnx, _⟩
    · cases hne
    · exact hnx

/-- Every `L ∈ co-NP` has `χ_L ∈ PF_t^{NP}` (1 oracle query to `¬L ∈ NP`). -/
theorem charFn_inPFtNP_of_inCoNP {L : Lang} (h : InCoNP L) : InPFtNP (charFn L) := by
  obtain ⟨A, hA⟩ := exists_oracle_for (fun x => ¬L x)
  let nextQ : PolyDetProg :=
    PolyDetProg.cond (PolyDetProg.eq (PolyDetProg.snd .id) (.const [])) (PolyDetProg.fst .id) .undef
  let finP : PolyDetProg :=
    PolyDetProg.cond (PolyDetProg.snd .id) (.const [false]) (.const [true])
  let M : OracleFnProg := ⟨nextQ, finP⟩
  refine ⟨⟨A, fun x => ¬L x, h, hA, ⟨M, 1, 0, fun x y => ?_⟩⟩, charFn_isTotal L⟩
  have h1 : polyBound 1 0 x.length = 2 := by unfold polyBound; simp
  rw [h1]
  have hrun : M.run A x 2 = some [!(A x)] := by
    unfold OracleFnProg.run runAdaptiveAux
    simp only [M, nextQ, finP, PolyDetProg.cond_eval, PolyDetProg.eq_eval, PolyDetProg.fst_eval,
      PolyDetProg.snd_eval, PolyDetProg.id_eval, PolyDetProg.const_eval,
      Option.map_some, fstWord_pairWord, sndWord_pairWord, decide_true, List.nil_append]
    cases A x <;> simp [runAdaptiveAux]
  rw [hrun]
  cases hAx : A x with
  | true =>
    have hnx : ¬L x := (hA x).mp hAx
    simp [charFn, hnx, eq_comm]
  | false =>
    have hx : L x := by
      by_contra hnx
      have := (hA x).mpr hnx; rw [hAx] at this; cases this
    simp [charFn, hx, eq_comm]

/-- Partial constant-true function supported on a language `L`: `f(x) = {[true]}` if `L x`, else `∅`. -/
def partialConstTrue (L : Lang) : MVFn :=
  fun x y => L x ∧ y = [true]

/-- Every `L ∈ NP` yields `partialConstTrue L ∈ NPSV`. -/
theorem partialConstTrue_inNPSV {L : Lang} (hL : InNP L) : InNPSV (partialConstTrue L) := by
  rcases hL with ⟨V, hV⟩
  let prog : PolyDetProg :=
    PolyDetProg.cond (PolyDetProg.tryElse (PolyDetProg.eq V.prog (.const [true])) (.const [false]))
      (.const [true]) .undef
  refine ⟨⟨⟨prog, V.cw, V.dw⟩, fun x y => ?_⟩, fun _ _ _ h₁ h₂ => by rw [h₁.2, h₂.2]⟩
  have hp : ∀ w, prog.eval (pairWord x w) = some y ↔
      V.prog.eval (pairWord x w) = some [true] ∧ y = [true] := fun w => by
    simp only [prog, PolyDetProg.cond_eval, PolyDetProg.tryElse_eval, PolyDetProg.eq_eval,
      PolyDetProg.const_eval, PolyDetProg.undef_eval]
    cases V.prog.eval (pairWord x w) with
    | none => simp
    | some u =>
      by_cases hu : u = [true]
      · subst hu; simp [eq_comm]
      · simp [hu]
  simp only [partialConstTrue, NondetFnTransducer.rel, hV, NPVerifier.accepts]
  constructor
  · rintro ⟨⟨w, hw, hacc⟩, rfl⟩; exact ⟨w, hw, (hp w).mpr ⟨hacc, rfl⟩⟩
  · rintro ⟨w, hw, hev⟩; rcases (hp w).mp hev with ⟨hacc, rfl⟩; exact ⟨⟨w, hw, hacc⟩, rfl⟩

/-- If `partialConstTrue L ∈ PF`, then `L ∈ P`. -/
theorem inP_of_partialConstTrue_inPF {L : Lang} (h : InPF (partialConstTrue L)) : InP L := by
  rcases h with ⟨P, hP⟩
  let dec : PolyDetProg := PolyDetProg.tryElse (PolyDetProg.eq P (.const [true])) (.const [false])
  refine ⟨dec, fun x => ?_, fun x => ?_⟩
  · by_cases hx : L x
    · exact ⟨true, by simp [dec, (hP x [true]).mp ⟨hx, rfl⟩]⟩
    · have hnone : P.eval x = none := by
        cases hpx : P.eval x with
        | none => rfl
        | some y => exact absurd ((hP x y).mpr hpx).1 hx
      exact ⟨false, by simp [dec, hnone]⟩
  · constructor
    · intro hx; simp [dec, (hP x [true]).mp ⟨hx, rfl⟩]
    · intro hd
      cases hpx : P.eval x with
      | none => simp [dec, hpx] at hd
      | some y => exact ((hP x y).mpr hpx).1

/-- **Oracle Elimination (`P^A` / `PF^A` Collapse when `A ∈ P`):**
if oracle `A` decides a language `L ∈ P`, then every adaptive `PF^A` function lies in `PF`. -/
theorem inPForacle_inPF_of_oracle_inP {A : Oracle} {L : Lang} (hL : InP L) (hA : IsOracleFor A L)
    {f : MVFn} (hf : InPForacle A f) : InPF f := by
  rcases hL with ⟨PA, hBool, hPA⟩
  rcases hf with ⟨M, c, d, hM⟩
  have hPA_eq : ∀ q : Word, PA.eval q = some [A q] := by
    intro q
    obtain ⟨b, hb⟩ := hBool q
    cases hAq : A q with
    | true => exact (hPA q).mp ((hA q).mp hAq)
    | false =>
      cases b with
      | false => exact hb
      | true =>
        have hLq := (hPA q).mpr hb
        have hAt := (hA q).mpr hLq
        rw [hAq] at hAt; cases hAt
  let stP : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd .id)
  let xP : PolyDetProg := PolyDetProg.snd (PolyDetProg.snd .id)
  let stopP : PolyDetProg := PolyDetProg.fst stP
  let histP : PolyDetProg := PolyDetProg.snd stP
  let nqP : PolyDetProg := PolyDetProg.comp M.nextQuery (PolyDetProg.pair xP histP)
  let hasQ : PolyDetProg := PolyDetProg.tryElse (PolyDetProg.comp (.const [true]) nqP) (.const [false])
  let ansP : PolyDetProg := PolyDetProg.tryElse (PolyDetProg.comp PA nqP) (.const [false])
  let step : PolyDetProg :=
    PolyDetProg.cond stopP stP
      (PolyDetProg.cond hasQ
        (PolyDetProg.pair (.const [false]) (PolyDetProg.append histP ansP))
        (PolyDetProg.pair (.const [true]) histP))
  let loop : PolyDetProg :=
    PolyDetProg.guardedFoldBits (.const (pairWord [false] [])) step (c + 6) d (fun ctx acc₀ h => by
      simp only [PolyDetProg.const_eval, Option.some.injEq] at h; subst h
      simp only [pairWord_length, List.length_singleton, List.length_nil]
      have := polyBound_add_const_le c d 6 ctx.length
      unfold polyBound at *; omega)
  let sim : PolyDetProg :=
    PolyDetProg.comp M.finish (PolyDetProg.pair .id
      (PolyDetProg.snd (PolyDetProg.comp loop (PolyDetProg.pair (PolyDetProg.polyUnary c d) .id))))
  refine ⟨sim, fun x y => ?_⟩
  rw [hM x y]
  set k := polyBound c d x.length
  have hlenB : ∀ h : Word, h.length ≤ k →
      (pairWord [false] h).length ≤ polyBound (c + 6) d x.length := fun h hh => by
    have h6 := polyBound_add_const_le c d 6 x.length
    simp only [pairWord_length, List.length_singleton]; dsimp only [k] at hh; omega
  have hreplay : ∀ (rem : ℕ) (hist : Word), hist.length + rem ≤ k →
      ∃ stFin, foldBitsEval step.eval (unaryOfNat rem) x (pairWord [false] hist) = some stFin ∧
        M.finish.eval (pairWord x (sndWord stFin)) = runAdaptiveAux M A x hist rem ∧
        (∀ pref suf a, unaryOfNat rem = pref ++ suf →
          foldBitsEval step.eval pref x (pairWord [false] hist) = some a →
          a.length ≤ polyBound (c + 6) d x.length) := by
    intro rem; induction rem with
    | zero =>
      intro hist hle
      refine ⟨pairWord [false] hist, rfl, by simp [runAdaptiveAux], fun pref _ a hsp hfe => ?_⟩
      cases pref with
      | nil => simp [foldBitsEval] at hfe; subst hfe; exact hlenB hist (by omega)
      | cons _ _ => simp [unaryOfNat] at hsp
    | succ r ih =>
      intro hist hle
      have hstEq : step.eval (pairWord [true] (pairWord (pairWord [false] hist) x)) =
          match M.nextQuery.eval (pairWord x hist) with
          | none => some (pairWord [true] hist)
          | some q => some (pairWord [false] (hist ++ [A q])) := by
        simp only [step, PolyDetProg.cond_eval, hasQ, ansP, nqP, stopP, histP, stP, xP,
          PolyDetProg.tryElse_eval, PolyDetProg.comp_eval, PolyDetProg.pair_eval,
          PolyDetProg.append_eval, PolyDetProg.const_eval, PolyDetProg.fst_eval,
          PolyDetProg.snd_eval, PolyDetProg.id_eval, Option.map_some, Option.bind_some,
          fstWord_pairWord, sndWord_pairWord]
        cases hnq : M.nextQuery.eval (pairWord x hist) with
        | none => rfl
        | some q => simp [hPA_eq q]
      have hcur := hlenB hist (by omega)
      cases hnq : M.nextQuery.eval (pairWord x hist) with
      | none =>
        have hstayS : ∀ it, foldBitsEval step.eval it x (pairWord [true] hist) =
            some (pairWord [true] hist) := by
          intro it; induction it with
          | nil => rfl
          | cons _ _ ihs =>
            simp only [foldBitsEval, step, PolyDetProg.cond_eval, stopP, stP, PolyDetProg.fst_eval,
              PolyDetProg.snd_eval, PolyDetProg.id_eval, Option.map_some, fstWord_pairWord,
              sndWord_pairWord]; exact ihs
        refine ⟨pairWord [true] hist, ?_, by simp [runAdaptiveAux, hnq], fun pref _ a hsp hfe => ?_⟩
        · simp only [unaryOfNat, List.replicate_succ, foldBitsEval, hstEq, hnq]; exact hstayS _
        · cases pref with
          | nil => simp [foldBitsEval] at hfe; subst hfe; exact hcur
          | cons b pref' =>
            have hb : b = true := by
              have h0 := congrArg List.head? hsp; simp [unaryOfNat, List.replicate_succ] at h0; exact h0
            subst hb; simp only [foldBitsEval, hstEq, hnq, hstayS, Option.some.injEq] at hfe
            subst hfe; simpa [pairWord_length] using hcur
      | some q =>
        obtain ⟨stFin, hfeRec, hfinRec, hstayRec⟩ := ih (hist ++ [A q]) (by simp; omega)
        refine ⟨stFin, ?_, by simp [runAdaptiveAux, hnq, hfinRec], fun pref suf a hsp hfe => ?_⟩
        · simp only [unaryOfNat, List.replicate_succ, foldBitsEval, hstEq, hnq]; exact hfeRec
        · cases pref with
          | nil => simp [foldBitsEval] at hfe; subst hfe; exact hcur
          | cons b pref' =>
            have hb : b = true := by
              have h0 := congrArg List.head? hsp; simp [unaryOfNat, List.replicate_succ] at h0; exact h0
            subst hb
            have hsp' : unaryOfNat r = pref' ++ suf := by
              simp [unaryOfNat, List.replicate_succ] at hsp; exact hsp
            simp only [foldBitsEval, hstEq, hnq] at hfe; exact hstayRec pref' suf a hsp' hfe
  obtain ⟨stFin, hfe, hfin, hstay⟩ := hreplay k [] (by simp)
  have hloop : loop.eval (pairWord (unaryOfNat k) x) = some stFin := by
    rw [PolyDetProg.guardedFoldBits_eq (.const (pairWord [false] [])) step (c + 6) d _ (unaryOfNat k)
      x (pairWord [false] []) rfl hstay]; exact hfe
  unfold OracleFnProg.run
  simp only [sim, PolyDetProg.comp_eval, PolyDetProg.pair_eval, PolyDetProg.id_eval,
    PolyDetProg.snd_eval, PolyDetProg.polyUnary_eval, Option.bind_some, Option.map_some, k, hloop, hfin]

/-! ## Section 2: Flagship Theorem 1A (`NPSV_t = PF_t ↔ P = NP ∩ co-NP`) -/

/-- Exact output-length language of a multivalued function `f`:
`pairWord x u ∈ lenEqLang f` iff `f x y` for some `y` with `y.length = u.length`. -/
def lenEqLang (f : MVFn) : Lang :=
  fun w => ∃ y : Word, f (fstWord w) y ∧ y.length = (sndWord w).length

/-- Bit-projection language of a multivalued function `f`:
`pairWord x u ∈ bitTrueLang f` iff `f x y` for some `y` whose `u.length`-th bit is `true`. -/
def bitTrueLang (f : MVFn) : Lang :=
  fun w => ∃ y : Word, f (fstWord w) y ∧ y[(sndWord w).length]? = some true

/-- For any `f ∈ NPSV_t`, `lenEqLang f ∈ NP ∩ co-NP`. -/
theorem lenEqLang_in_np_inter_conp {f : MVFn} (hf : InNPSVt f) :
    InNP (lenEqLang f) ∧ InCoNP (lenEqLang f) := by
  rcases hf with ⟨⟨⟨T, hT⟩, hSV⟩, hTot⟩
  let xP : PolyDetProg := PolyDetProg.fst (PolyDetProg.fst .id)
  let uP : PolyDetProg := PolyDetProg.snd (PolyDetProg.fst .id)
  let vP : PolyDetProg := PolyDetProg.snd .id
  let runT : PolyDetProg := PolyDetProg.comp T.prog (PolyDetProg.pair xP vP)
  let chkV : PolyDetProg := PolyDetProg.leLen vP (PolyDetProg.comp (PolyDetProg.polyUnary T.cw T.dw) xP)
  let eqL : PolyDetProg := PolyDetProg.tryElse (PolyDetProg.eqLen runT uP) (.const [false])
  let neqL : PolyDetProg :=
    PolyDetProg.tryElse (PolyDetProg.notBool (PolyDetProg.eqLen runT uP)) (.const [false])
  let verY : PolyDetProg := PolyDetProg.andBool chkV eqL
  let verN : PolyDetProg := PolyDetProg.andBool chkV neqL
  have hY : ∀ w v, verY.eval (pairWord w v) = some [true] ↔
      v.length ≤ polyBound T.cw T.dw (fstWord w).length ∧
      ∃ y, T.prog.eval (pairWord (fstWord w) v) = some y ∧ y.length = (sndWord w).length := fun w v => by
    have he : eqL.eval (pairWord w v) = some [decide (∃ y, T.prog.eval (pairWord (fstWord w) v) = some y ∧
        y.length = (sndWord w).length)] := by
      simp only [eqL, PolyDetProg.tryElse_eval, PolyDetProg.eqLen_eval, runT, PolyDetProg.comp_eval,
        PolyDetProg.pair_eval, PolyDetProg.const_eval, xP, uP, vP, PolyDetProg.fst_eval,
        PolyDetProg.snd_eval, PolyDetProg.id_eval, Option.map_some, Option.bind_some, fstWord_pairWord,
        sndWord_pairWord]
      cases T.prog.eval (pairWord (fstWord w) v) <;> simp
    simp only [verY, PolyDetProg.andBool_eval, chkV, PolyDetProg.leLen_eval, PolyDetProg.comp_eval,
      PolyDetProg.polyUnary_eval, xP, vP, PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval,
      Option.map_some, Option.bind_some, fstWord_pairWord, sndWord_pairWord, unaryOfNat_length, he]
    by_cases hl : v.length ≤ polyBound T.cw T.dw (fstWord w).length
    · rw [decide_eq_true hl]
      by_cases hy : ∃ y, T.prog.eval (pairWord (fstWord w) v) = some y ∧ y.length = (sndWord w).length
      · rw [decide_eq_true hy]; exact ⟨fun _ => ⟨hl, hy⟩, fun _ => rfl⟩
      · rw [decide_eq_false hy]; simp [hy]
    · rw [decide_eq_false hl]; simp [hl]
  have hN : ∀ w v, verN.eval (pairWord w v) = some [true] ↔
      v.length ≤ polyBound T.cw T.dw (fstWord w).length ∧
      ∃ y, T.prog.eval (pairWord (fstWord w) v) = some y ∧ y.length ≠ (sndWord w).length := fun w v => by
    have he : neqL.eval (pairWord w v) = some [decide (∃ y, T.prog.eval (pairWord (fstWord w) v) = some y ∧
        y.length ≠ (sndWord w).length)] := by
      simp only [neqL, PolyDetProg.tryElse_eval, PolyDetProg.notBool_eval, PolyDetProg.eqLen_eval, runT,
        PolyDetProg.comp_eval, PolyDetProg.pair_eval, PolyDetProg.const_eval, xP, uP, vP,
        PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval, Option.map_some,
        Option.bind_some, fstWord_pairWord, sndWord_pairWord]
      cases T.prog.eval (pairWord (fstWord w) v) with
      | none => simp
      | some y => by_cases hlen : y.length = (sndWord w).length <;> simp [hlen]
    simp only [verN, PolyDetProg.andBool_eval, chkV, PolyDetProg.leLen_eval, PolyDetProg.comp_eval,
      PolyDetProg.polyUnary_eval, xP, vP, PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval,
      Option.map_some, Option.bind_some, fstWord_pairWord, sndWord_pairWord, unaryOfNat_length, he]
    by_cases hl : v.length ≤ polyBound T.cw T.dw (fstWord w).length
    · rw [decide_eq_true hl]
      by_cases hy : ∃ y, T.prog.eval (pairWord (fstWord w) v) = some y ∧ y.length ≠ (sndWord w).length
      · rw [decide_eq_true hy]; exact ⟨fun _ => ⟨hl, hy⟩, fun _ => rfl⟩
      · rw [decide_eq_false hy]; simp [hy]
    · rw [decide_eq_false hl]; simp [hl]
  constructor
  · refine ⟨⟨verY, T.cw, T.dw⟩, fun w => ?_⟩
    simp only [lenEqLang, NPVerifier.accepts]
    constructor
    · rintro ⟨y, hfxy, hlen⟩
      obtain ⟨v, hv, hev⟩ := (hT (fstWord w) y).mp hfxy
      exact ⟨v, le_trans hv (polyBound_mono_n T.cw T.dw (fstWord_length_le w)),
        (hY w v).mpr ⟨hv, y, hev, hlen⟩⟩
    · rintro ⟨v, _, hacc⟩
      rcases (hY w v).mp hacc with ⟨hv, y, hev, hlen⟩
      exact ⟨y, (hT (fstWord w) y).mpr ⟨v, hv, hev⟩, hlen⟩
  · refine ⟨⟨verN, T.cw, T.dw⟩, fun w => ?_⟩
    simp only [lenEqLang, NPVerifier.accepts]
    constructor
    · intro hnot
      obtain ⟨y, hfxy⟩ := hTot (fstWord w)
      have hne : y.length ≠ (sndWord w).length := fun heq => hnot ⟨y, hfxy, heq⟩
      obtain ⟨v, hv, hev⟩ := (hT (fstWord w) y).mp hfxy
      exact ⟨v, le_trans hv (polyBound_mono_n T.cw T.dw (fstWord_length_le w)),
        (hN w v).mpr ⟨hv, y, hev, hne⟩⟩
    · rintro ⟨v, _, hacc⟩ ⟨y', hfxy', hlen'⟩
      rcases (hN w v).mp hacc with ⟨hv, y, hev, hne⟩
      have hfxy : f (fstWord w) y := (hT (fstWord w) y).mpr ⟨v, hv, hev⟩
      exact hne (by rw [hSV (fstWord w) y y' hfxy hfxy']; exact hlen')

/-- For any `f ∈ NPSV_t`, `bitTrueLang f ∈ NP ∩ co-NP`. -/
theorem bitTrueLang_in_np_inter_conp {f : MVFn} (hf : InNPSVt f) :
    InNP (bitTrueLang f) ∧ InCoNP (bitTrueLang f) := by
  rcases hf with ⟨⟨⟨T, hT⟩, hSV⟩, hTot⟩
  let xP : PolyDetProg := PolyDetProg.fst (PolyDetProg.fst .id)
  let uP : PolyDetProg := PolyDetProg.snd (PolyDetProg.fst .id)
  let vP : PolyDetProg := PolyDetProg.snd .id
  let runT : PolyDetProg := PolyDetProg.comp T.prog (PolyDetProg.pair xP vP)
  let chkV : PolyDetProg := PolyDetProg.leLen vP (PolyDetProg.comp (PolyDetProg.polyUnary T.cw T.dw) xP)
  let bitP : PolyDetProg := PolyDetProg.comp PolyDetProg.getBit (PolyDetProg.pair runT uP)
  let isT : PolyDetProg := PolyDetProg.tryElse bitP (.const [false])
  let isF : PolyDetProg := PolyDetProg.tryElse (PolyDetProg.notBool bitP) (.const [false])
  let verY : PolyDetProg := PolyDetProg.andBool chkV isT
  let verN : PolyDetProg := PolyDetProg.andBool chkV isF
  have hY : ∀ w v, verY.eval (pairWord w v) = some [true] ↔
      v.length ≤ polyBound T.cw T.dw (fstWord w).length ∧
      ∃ y, T.prog.eval (pairWord (fstWord w) v) = some y ∧ y[(sndWord w).length]? = some true := fun w v => by
    have he : isT.eval (pairWord w v) = some [decide (∃ y, T.prog.eval (pairWord (fstWord w) v) = some y ∧
        y[(sndWord w).length]? = some true)] := by
      simp only [isT, bitP, PolyDetProg.tryElse_eval, PolyDetProg.comp_eval, PolyDetProg.pair_eval,
        PolyDetProg.const_eval, runT, xP, uP, vP, PolyDetProg.fst_eval, PolyDetProg.snd_eval,
        PolyDetProg.id_eval, Option.map_some, Option.bind_some, fstWord_pairWord, sndWord_pairWord]
      cases htr : T.prog.eval (pairWord (fstWord w) v) with
      | none => simp
      | some y =>
        simp only [Option.bind_some, PolyDetProg.getBit_eval, fstWord_pairWord, sndWord_pairWord]
        cases hget : y[(sndWord w).length]? with
        | none => simp [hget]
        | some b => cases b <;> simp [hget]
    simp only [verY, PolyDetProg.andBool_eval, chkV, PolyDetProg.leLen_eval, PolyDetProg.comp_eval,
      PolyDetProg.polyUnary_eval, xP, vP, PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval,
      Option.map_some, Option.bind_some, fstWord_pairWord, sndWord_pairWord, unaryOfNat_length, he]
    by_cases hl : v.length ≤ polyBound T.cw T.dw (fstWord w).length
    · rw [decide_eq_true hl]
      by_cases hy : ∃ y, T.prog.eval (pairWord (fstWord w) v) = some y ∧ y[(sndWord w).length]? = some true
      · rw [decide_eq_true hy]; exact ⟨fun _ => ⟨hl, hy⟩, fun _ => rfl⟩
      · rw [decide_eq_false hy]; simp [hy]
    · rw [decide_eq_false hl]; simp [hl]
  have hN : ∀ w v, verN.eval (pairWord w v) = some [true] ↔
      v.length ≤ polyBound T.cw T.dw (fstWord w).length ∧
      ∃ y, T.prog.eval (pairWord (fstWord w) v) = some y ∧ y[(sndWord w).length]? ≠ some true := fun w v => by
    have he : isF.eval (pairWord w v) = some [decide (∃ y, T.prog.eval (pairWord (fstWord w) v) = some y ∧
        y[(sndWord w).length]? ≠ some true)] := by
      simp only [isF, bitP, PolyDetProg.tryElse_eval, PolyDetProg.notBool_eval, PolyDetProg.comp_eval,
        PolyDetProg.pair_eval, PolyDetProg.const_eval, runT, xP, uP, vP, PolyDetProg.fst_eval,
        PolyDetProg.snd_eval, PolyDetProg.id_eval, Option.map_some, Option.bind_some, fstWord_pairWord,
        sndWord_pairWord]
      cases T.prog.eval (pairWord (fstWord w) v) with
      | none => simp
      | some y =>
        simp only [Option.bind_some, PolyDetProg.getBit_eval, fstWord_pairWord, sndWord_pairWord]
        cases hget : y[(sndWord w).length]? with
        | none => simp [hget]
        | some b => cases b <;> simp [hget]
    simp only [verN, PolyDetProg.andBool_eval, chkV, PolyDetProg.leLen_eval, PolyDetProg.comp_eval,
      PolyDetProg.polyUnary_eval, xP, vP, PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval,
      Option.map_some, Option.bind_some, fstWord_pairWord, sndWord_pairWord, unaryOfNat_length, he]
    by_cases hl : v.length ≤ polyBound T.cw T.dw (fstWord w).length
    · rw [decide_eq_true hl]
      by_cases hy : ∃ y, T.prog.eval (pairWord (fstWord w) v) = some y ∧ y[(sndWord w).length]? ≠ some true
      · rw [decide_eq_true hy]; exact ⟨fun _ => ⟨hl, hy⟩, fun _ => rfl⟩
      · rw [decide_eq_false hy]; simp [hy]
    · rw [decide_eq_false hl]; simp [hl]
  constructor
  · refine ⟨⟨verY, T.cw, T.dw⟩, fun w => ?_⟩
    simp only [bitTrueLang, NPVerifier.accepts]
    constructor
    · rintro ⟨y, hfxy, hb⟩
      obtain ⟨v, hv, hev⟩ := (hT (fstWord w) y).mp hfxy
      exact ⟨v, le_trans hv (polyBound_mono_n T.cw T.dw (fstWord_length_le w)),
        (hY w v).mpr ⟨hv, y, hev, hb⟩⟩
    · rintro ⟨v, _, hacc⟩
      rcases (hY w v).mp hacc with ⟨hv, y, hev, hb⟩
      exact ⟨y, (hT (fstWord w) y).mpr ⟨v, hv, hev⟩, hb⟩
  · refine ⟨⟨verN, T.cw, T.dw⟩, fun w => ?_⟩
    simp only [bitTrueLang, NPVerifier.accepts]
    constructor
    · intro hnot
      obtain ⟨y, hfxy⟩ := hTot (fstWord w)
      have hne : y[(sndWord w).length]? ≠ some true := fun heq => hnot ⟨y, hfxy, heq⟩
      obtain ⟨v, hv, hev⟩ := (hT (fstWord w) y).mp hfxy
      exact ⟨v, le_trans hv (polyBound_mono_n T.cw T.dw (fstWord_length_le w)),
        (hN w v).mpr ⟨hv, y, hev, hne⟩⟩
    · rintro ⟨v, _, hacc⟩ ⟨y', hfxy', hb'⟩
      rcases (hN w v).mp hacc with ⟨hv, y, hev, hne⟩
      have hfxy : f (fstWord w) y := (hT (fstWord w) y).mpr ⟨v, hv, hev⟩
      exact hne (by rw [hSV (fstWord w) y y' hfxy hfxy']; exact hb')

/-- **Flagship Theorem 1A (Selman 1994):**
`NPSV_t = PF_t` if and only if `P = NP ∩ co-NP`. -/
theorem selman94_npsvt_eq_pft_iff_p_eq_np_inter_conp :
    (∀ f : MVFn, InNPSVt f ↔ InPFt f) ↔ (∀ L : Lang, InNP L ∧ InCoNP L → InP L) := by
  constructor
  · intro heq L ⟨hNP, hCoNP⟩
    exact (charFn_inPFt_iff L).mp ((heq (charFn L)).mp (charFn_inNPSVt_of_np_inter_conp hNP hCoNP))
  · intro hCollapse f
    refine ⟨fun hf => ?_, inPFt_subset_inNPSVt⟩
    obtain ⟨_, cy, dy, hLen⟩ := (inNPMV_iff_graph_inNP_and_polyLen f).mp hf.1.1
    obtain ⟨PL, hPLBool, hPL⟩ := hCollapse (lenEqLang f) (lenEqLang_in_np_inter_conp hf)
    obtain ⟨PB, hPBBool, hPB⟩ := hCollapse (bitTrueLang f) (bitTrueLang_in_np_inter_conp hf)
    let stP : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd .id)
    let xP : PolyDetProg := PolyDetProg.snd (PolyDetProg.snd .id)
    let stopP : PolyDetProg := PolyDetProg.fst stP
    let idxP : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd stP)
    let outP : PolyDetProg := PolyDetProg.snd (PolyDetProg.snd stP)
    let isLen : PolyDetProg := PolyDetProg.comp PL (PolyDetProg.pair xP idxP)
    let nextBit : PolyDetProg := PolyDetProg.comp PB (PolyDetProg.pair xP idxP)
    let step : PolyDetProg :=
      PolyDetProg.cond stopP stP
        (PolyDetProg.cond isLen
          (PolyDetProg.pair (.const [true]) (PolyDetProg.pair idxP outP))
          (PolyDetProg.pair (.const [false])
            (PolyDetProg.pair (PolyDetProg.cons true idxP) (PolyDetProg.append outP nextBit))))
    let capC := 3 * cy + 12
    let loop : PolyDetProg :=
      PolyDetProg.guardedFoldBits (.const (pairWord [false] (pairWord [] []))) step capC dy
        (fun ctx _ h => by
          simp only [PolyDetProg.const_eval, Option.some.injEq] at h; subst h
          simp only [pairWord_length, List.length_singleton, List.length_nil]
          have h1 : 1 ≤ (ctx.length + 1) ^ dy := Nat.one_le_pow _ _ (Nat.succ_pos _)
          unfold capC polyBound; nlinarith)
    let prog : PolyDetProg :=
      PolyDetProg.snd (PolyDetProg.snd (PolyDetProg.comp loop
        (PolyDetProg.pair (PolyDetProg.cons true (PolyDetProg.polyUnary cy dy)) .id)))
    refine ⟨⟨prog, fun x y => ?_⟩, hf.2⟩
    obtain ⟨yStar, hfyStar⟩ := hf.2 x
    have hyLen : yStar.length ≤ polyBound cy dy x.length := hLen x yStar hfyStar
    have hPL_eval : ∀ k : ℕ, PL.eval (pairWord x (unaryOfNat k)) = some [decide (yStar.length = k)] := by
      intro k
      obtain ⟨b, hb⟩ := hPLBool (pairWord x (unaryOfNat k))
      by_cases hk : yStar.length = k
      · have hmem : lenEqLang f (pairWord x (unaryOfNat k)) := ⟨yStar, by simpa using hfyStar, by simpa using hk⟩
        simpa [hk] using (hPL _).mp hmem
      · cases b with
        | false => simpa [hk] using hb
        | true =>
          obtain ⟨y', hfy', hlen'⟩ := (hPL _).mpr hb
          have heq' := hf.1.2 x yStar y' hfyStar (by simpa using hfy')
          subst heq'; simp at hlen'; exact absurd hlen' hk
    have hPB_eval : ∀ (k : ℕ) (hk : k < yStar.length),
        PB.eval (pairWord x (unaryOfNat k)) = some [yStar[k]'hk] := by
      intro k hk
      obtain ⟨b, hb⟩ := hPBBool (pairWord x (unaryOfNat k))
      cases hbit : yStar[k]'hk with
      | true =>
        have hmem : bitTrueLang f (pairWord x (unaryOfNat k)) :=
          ⟨yStar, by simpa using hfyStar, by simp [List.getElem?_eq_getElem hk, hbit]⟩
        exact (hPB _).mp hmem
      | false =>
        cases b with
        | false => exact hb
        | true =>
          obtain ⟨y', hfy', hbit'⟩ := (hPB _).mpr hb
          have heq' := hf.1.2 x yStar y' hfyStar (by simpa using hfy')
          subst heq'; simp [List.getElem?_eq_getElem hk, hbit] at hbit'
    have hstSize : ∀ (b : Bool) (u v : Word), u.length ≤ polyBound cy dy x.length →
        v.length ≤ polyBound cy dy x.length →
        (pairWord [b] (pairWord u v)).length ≤ polyBound capC dy x.length := fun b u v hu hv => by
      have h1 : 1 ≤ (x.length + 1) ^ dy := Nat.one_le_pow _ _ (Nat.succ_pos _)
      simp only [pairWord_length, List.length_singleton]
      unfold polyBound at hu hv ⊢; unfold capC; nlinarith
    have hfreeze : ∀ it,
        foldBitsEval step.eval it x (pairWord [true] (pairWord (unaryOfNat yStar.length) yStar)) =
          some (pairWord [true] (pairWord (unaryOfNat yStar.length) yStar)) := by
      intro it; induction it with
      | nil => rfl
      | cons _ _ ihf =>
        simp only [foldBitsEval, step, PolyDetProg.cond_eval, stopP, stP, PolyDetProg.fst_eval,
          PolyDetProg.snd_eval, PolyDetProg.id_eval, Option.map_some, fstWord_pairWord,
          sndWord_pairWord]; exact ihf
    have hstep_run : ∀ (rem j : ℕ), j ≤ yStar.length → yStar.length - j < rem →
        foldBitsEval step.eval (unaryOfNat rem) x
          (pairWord [false] (pairWord (unaryOfNat j) (yStar.take j))) =
          some (pairWord [true] (pairWord (unaryOfNat yStar.length) yStar)) ∧
        (∀ pref suf a, unaryOfNat rem = pref ++ suf →
          foldBitsEval step.eval pref x
            (pairWord [false] (pairWord (unaryOfNat j) (yStar.take j))) = some a →
          a.length ≤ polyBound capC dy x.length) := by
      intro rem; induction rem with
      | zero => intro _ _ hlt; omega
      | succ r ih =>
        intro j hj hlt
        have hcurB : (pairWord [false] (pairWord (unaryOfNat j) (yStar.take j))).length ≤
            polyBound capC dy x.length :=
          hstSize false _ _ (by simp; omega) (by simp; omega)
        have huSucc : unaryOfNat (r + 1) = true :: unaryOfNat r := by
          simp [unaryOfNat, List.replicate_succ]
        by_cases heqj : yStar.length = j
        · subst heqj
          have hst1 : step.eval (pairWord [true]
              (pairWord (pairWord [false] (pairWord (unaryOfNat yStar.length) (yStar.take yStar.length))) x)) =
              some (pairWord [true] (pairWord (unaryOfNat yStar.length) yStar)) := by
            simp only [step, PolyDetProg.cond_eval, isLen, stopP, idxP, outP, stP, xP,
              PolyDetProg.comp_eval, PolyDetProg.pair_eval, PolyDetProg.const_eval, PolyDetProg.fst_eval,
              PolyDetProg.snd_eval, PolyDetProg.id_eval, Option.map_some, Option.bind_some,
              fstWord_pairWord, sndWord_pairWord, hPL_eval yStar.length, decide_true, List.take_length]
          refine ⟨by rw [huSucc]; simp only [foldBitsEval, hst1]; exact hfreeze _, ?_⟩
          intro pref _ a hsp hfe
          cases pref with
          | nil => simp [foldBitsEval] at hfe; subst hfe; simpa [List.take_length] using hcurB
          | cons b pref' =>
            have hb : b = true := by
              have h0 := congrArg List.head? hsp; simp [unaryOfNat, List.replicate_succ] at h0; exact h0
            subst hb; simp only [foldBitsEval, hst1, hfreeze, Option.some.injEq] at hfe
            subst hfe; exact hstSize true _ _ (by simp; omega) hyLen
        · have hjlt : j < yStar.length := by omega
          have hst1 : step.eval (pairWord [true]
              (pairWord (pairWord [false] (pairWord (unaryOfNat j) (yStar.take j))) x)) =
              some (pairWord [false] (pairWord (unaryOfNat (j + 1)) (yStar.take (j + 1)))) := by
            simp only [step, PolyDetProg.cond_eval, isLen, nextBit, stopP, idxP, outP, stP, xP,
              PolyDetProg.comp_eval, PolyDetProg.pair_eval, PolyDetProg.cons_eval, PolyDetProg.append_eval,
              PolyDetProg.const_eval, PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval,
              Option.map_some, Option.bind_some, fstWord_pairWord, sndWord_pairWord, hPL_eval j,
              hPB_eval j hjlt, heqj, decide_false]
            congr 1; congr 1
            · rw [List.take_add_one, List.getElem?_eq_getElem hjlt, Option.toList_some]
              simp [unaryOfNat, List.replicate_succ]
          obtain ⟨hrec, hstayRec⟩ := ih (j + 1) (by omega) (by omega)
          refine ⟨by rw [huSucc]; simp only [foldBitsEval, hst1]; exact hrec, ?_⟩
          intro pref suf a hsp hfe
          cases pref with
          | nil => simp [foldBitsEval] at hfe; subst hfe; exact hcurB
          | cons b pref' =>
            have hb : b = true := by
              have h0 := congrArg List.head? hsp; simp [unaryOfNat, List.replicate_succ] at h0; exact h0
            subst hb
            have hsp' : unaryOfNat r = pref' ++ suf := by
              simp [unaryOfNat, List.replicate_succ] at hsp; exact hsp
            simp only [foldBitsEval, hst1] at hfe; exact hstayRec pref' suf a hsp' hfe
    obtain ⟨hrun, hstay⟩ := hstep_run (polyBound cy dy x.length + 1) 0 (Nat.zero_le _) (by omega)
    have hprog_eval : prog.eval x = some yStar := by
      simp only [prog, PolyDetProg.snd_eval, PolyDetProg.comp_eval, PolyDetProg.pair_eval,
        PolyDetProg.cons_eval, PolyDetProg.polyUnary_eval, PolyDetProg.id_eval, Option.map_some,
        Option.bind_some]
      have hcons : true :: unaryOfNat (polyBound cy dy x.length) =
          unaryOfNat (polyBound cy dy x.length + 1) := by simp [unaryOfNat, List.replicate_succ]
      rw [hcons, PolyDetProg.guardedFoldBits_eq _ step capC dy _ _ x
        (pairWord [false] (pairWord [] [])) rfl (by simpa [unaryOfNat] using hstay)]
      have hrun' : foldBitsEval step.eval (unaryOfNat (polyBound cy dy x.length + 1)) x
          (pairWord [false] (pairWord [] [])) =
          some (pairWord [true] (pairWord (unaryOfNat yStar.length) yStar)) := by
        simpa [unaryOfNat] using hrun
      rw [hrun']; simp
    rw [hprog_eval]
    constructor
    · intro hfxy; rw [hf.1.2 x yStar y hfyStar hfxy]
    · intro hEq; cases hEq; exact hfyStar

/-! ## Section 3: Flagship Theorem 1B (`NPSV = PF ↔ NPMV ⊆_c PF ↔ P = NP` and `NPMV_t ⊆_c PF_t`) -/

/-- Under `P = NP`, every `PF^{NP}` function collapses to `PF`. -/
theorem inPFNP_subset_inPF_of_p_eq_np (hPNP : ∀ L : Lang, InNP L → InP L)
    {f : MVFn} (hf : InPFNP f) : InPF f := by
  rcases hf with ⟨A, L, hL, hA, hPF⟩
  exact inPForacle_inPF_of_oracle_inP (hPNP L hL) hA hPF

/-- **Flagship Theorem 1B (Part 1, Selman 1994):**
`NPMV ⊆_c PF` if and only if `P = NP`. -/
theorem selman94_npmv_refines_pf_iff_p_eq_np :
    RefinesClass InNPMV InPF ↔ (∀ L : Lang, InNP L → InP L) := by
  constructor
  · intro href L hL
    have hpsv : InNPSV (partialConstTrue L) := partialConstTrue_inNPSV hL
    obtain ⟨g, hg, hgf⟩ := href (partialConstTrue L) hpsv.1
    have hEq := refines_eq_of_singleValued hgf hpsv.2
    rcases hg with ⟨P, hP⟩
    exact inP_of_partialConstTrue_inPF ⟨P, fun x y => by rw [← hEq x y]; exact hP x y⟩
  · intro hPNP f hf
    obtain ⟨g, hg, hgf⟩ := selman94_npmv_refines_pfnp f hf
    exact ⟨g, inPFNP_subset_inPF_of_p_eq_np hPNP hg, hgf⟩

/-- **Flagship Theorem 1B (Part 2, Selman 1994):**
`NPSV = PF` if and only if `P = NP` (contrasting with `NPSV_t = PF_t ↔ P = NP ∩ co-NP`). -/
theorem selman94_npsv_eq_pf_iff_p_eq_np :
    (∀ f : MVFn, InNPSV f ↔ InPF f) ↔ (∀ L : Lang, InNP L → InP L) := by
  constructor
  · intro heq L hL
    exact inP_of_partialConstTrue_inPF ((heq (partialConstTrue L)).mp (partialConstTrue_inNPSV hL))
  · intro hPNP f
    refine ⟨fun hf => ?_, inPF_subset_inNPSV⟩
    obtain ⟨g, hg, hgf⟩ := selman94_npmv_refines_pf_iff_p_eq_np.mpr hPNP f hf.1
    have hEq := refines_eq_of_singleValued hgf hf.2
    rcases hg with ⟨P, hP⟩
    exact ⟨P, fun x y => by rw [← hEq x y]; exact hP x y⟩

/-- Combined equivalence `NPSV = PF ↔ NPMV ⊆_c PF ↔ P = NP`. -/
theorem selman94_npsv_npmv_pf_equiv :
    ((∀ f : MVFn, InNPSV f ↔ InPF f) ↔ RefinesClass InNPMV InPF) ∧
    (RefinesClass InNPMV InPF ↔ (∀ L : Lang, InNP L → InP L)) :=
  ⟨selman94_npsv_eq_pf_iff_p_eq_np.trans selman94_npmv_refines_pf_iff_p_eq_np.symm,
   selman94_npmv_refines_pf_iff_p_eq_np⟩

/-- Unconditional implication: `P = NP → NPMV_t ⊆_c PF_t`. -/
theorem selman94_npmvt_refines_pft_of_p_eq_np (hPNP : ∀ L : Lang, InNP L → InP L) :
    RefinesClass InNPMVt InPFt := by
  intro f ⟨hf, htot⟩
  obtain ⟨g, hg, hgf⟩ := selman94_npmv_refines_pf_iff_p_eq_np.mpr hPNP f hf
  exact ⟨g, ⟨hg, hgf.isTotal htot⟩, hgf⟩

/-- Exact characterization of `NPMV_t ⊆_c PF_t`:
`NPMV_t ⊆_c PF_t ↔ (NPMV_t ⊆_c NPSV_t ∧ P = NP ∩ co-NP)`. -/
theorem selman94_npmvt_refines_pft_iff :
    RefinesClass InNPMVt InPFt ↔
      (RefinesClass InNPMVt InNPSVt ∧ (∀ L : Lang, InNP L ∧ InCoNP L → InP L)) := by
  constructor
  · intro href
    refine ⟨fun f hf => ?_, fun L ⟨hNP, hCoNP⟩ => ?_⟩
    · obtain ⟨g, hg, hgf⟩ := href f hf
      exact ⟨g, inPFt_subset_inNPSVt hg, hgf⟩
    · have hχ := charFn_inNPSVt_of_np_inter_conp hNP hCoNP
      obtain ⟨g, hg, hgf⟩ := href (charFn L) (inNPSVt_subset_inNPMVt hχ)
      have hEq := refines_eq_of_singleValued hgf hχ.1.2
      rcases hg with ⟨⟨P, hP⟩, hgtot⟩
      exact (charFn_inPFt_iff L).mp ⟨⟨P, fun x y => by rw [← hEq x y]; exact hP x y⟩, charFn_isTotal L⟩
  · rintro ⟨href, hCol⟩ f hf
    obtain ⟨g, hg, hgf⟩ := href f hf
    exact ⟨g, (selman94_npsvt_eq_pft_iff_p_eq_np_inter_conp.mpr hCol g).mp hg, hgf⟩

/-! ## Section 4: Flagship Theorem 1C (`PF^{NP} = NPSV ↔ PF_t^{NP} = NPSV_t ↔ NP = co-NP`) -/

private def verifyTranscriptStepFn (M : OracleFnProg) (V₁ V₀ : NPVerifier) (x st : Word) : Word :=
  let mode := fstWord st
  let pref := fstWord (sndWord st)
  let remH := fstWord (sndWord (sndWord st))
  let remW := sndWord (sndWord (sndWord st))
  if mode = [] then
    match M.nextQuery.eval (pairWord x pref) with
    | none =>
      if remH = [] then pairWord [true] (pairWord pref (pairWord [] []))
      else pairWord [false] (pairWord [] (pairWord [] []))
    | some q =>
      match remH, remW with
      | b :: remH', true :: restW =>
        let v := fstWord restW
        let remW' := sndWord restW
        let ok : Bool :=
          if b then
            decide (v.length ≤ polyBound V₁.cw V₁.dw q.length) &&
              decide (V₁.prog.eval (pairWord q v) = some [true])
          else
            decide (v.length ≤ polyBound V₀.cw V₀.dw q.length) &&
              decide (V₀.prog.eval (pairWord q v) = some [true])
        if ok then pairWord [] (pairWord (pref ++ [b]) (pairWord remH' remW'))
        else pairWord [false] (pairWord [] (pairWord [] []))
      | _, _ => pairWord [false] (pairWord [] (pairWord [] []))
  else st

private def mkVerifyTranscriptStep (M : OracleFnProg) (V₁ V₀ : NPVerifier) : PolyDetProg :=
  let stP : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd .id)
  let xP : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd (PolyDetProg.snd .id))
  let modeP : PolyDetProg := PolyDetProg.fst stP
  let prefP : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd stP)
  let remHP : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd (PolyDetProg.snd stP))
  let remWP : PolyDetProg := PolyDetProg.snd (PolyDetProg.snd (PolyDetProg.snd stP))
  let errSt : PolyDetProg := .const (pairWord [false] (pairWord [] (pairWord [] [])))
  let doneSt : PolyDetProg :=
    PolyDetProg.cond (PolyDetProg.eq remHP (.const []))
      (PolyDetProg.pair (.const [true]) (PolyDetProg.pair prefP (.const (pairWord [] []))))
      errSt
  let qP : PolyDetProg := PolyDetProg.comp M.nextQuery (PolyDetProg.pair xP prefP)
  let bHead : PolyDetProg := PolyDetProg.head remHP
  let remH' : PolyDetProg := PolyDetProg.tail remHP
  let vP : PolyDetProg := PolyDetProg.fst (PolyDetProg.tail remWP)
  let remW' : PolyDetProg := PolyDetProg.snd (PolyDetProg.tail remWP)
  let hasBoth : PolyDetProg :=
    PolyDetProg.andBool (PolyDetProg.notBool (PolyDetProg.eq remHP (.const []))) (PolyDetProg.head remWP)
  let chk1 : PolyDetProg :=
    PolyDetProg.andBool (PolyDetProg.leLen vP (PolyDetProg.comp (PolyDetProg.polyUnary V₁.cw V₁.dw) qP))
      (PolyDetProg.tryElse (PolyDetProg.eq (PolyDetProg.comp V₁.prog (PolyDetProg.pair qP vP)) (.const [true]))
        (.const [false]))
  let chk0 : PolyDetProg :=
    PolyDetProg.andBool (PolyDetProg.leLen vP (PolyDetProg.comp (PolyDetProg.polyUnary V₀.cw V₀.dw) qP))
      (PolyDetProg.tryElse (PolyDetProg.eq (PolyDetProg.comp V₀.prog (PolyDetProg.pair qP vP)) (.const [true]))
        (.const [false]))
  let chkB : PolyDetProg := PolyDetProg.cond bHead chk1 chk0
  let hasQ : PolyDetProg :=
    PolyDetProg.tryElse (PolyDetProg.comp (.const [true]) qP) (.const [false])
  let stepQ : PolyDetProg :=
    PolyDetProg.cond hasBoth
      (PolyDetProg.cond chkB
        (PolyDetProg.pair (.const []) (PolyDetProg.pair (PolyDetProg.append prefP bHead)
          (PolyDetProg.pair remH' remW')))
        errSt)
      errSt
  let body : PolyDetProg :=
    PolyDetProg.cond (PolyDetProg.eq modeP (.const [])) (PolyDetProg.cond hasQ stepQ doneSt) stP
  body.ofEq (fun u => some (verifyTranscriptStepFn M V₁ V₀ (fstWord (sndWord (sndWord u)))
    (fstWord (sndWord u)))) (fun u => by
      simp only [body, PolyDetProg.cond_eval, PolyDetProg.eq_eval, PolyDetProg.tryElse_eval,
        hasQ, doneSt, errSt, stepQ, hasBoth, chkB, chk1, chk0, qP, bHead, remH', vP, remW',
        modeP, prefP, remHP, remWP, stP, xP, PolyDetProg.andBool_eval, PolyDetProg.notBool_eval,
        PolyDetProg.leLen_eval, PolyDetProg.comp_eval, PolyDetProg.polyUnary_eval,
        PolyDetProg.pair_eval, PolyDetProg.append_eval, PolyDetProg.head_eval, PolyDetProg.tail_eval,
        PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval, PolyDetProg.const_eval,
        Option.map_some, Option.bind_some, verifyTranscriptStepFn]
      by_cases hm : fstWord (fstWord (sndWord u)) = []
      · simp only [hm, decide_true, ↓reduceIte]
        cases hq : M.nextQuery.eval (pairWord (fstWord (sndWord (sndWord u)))
            (fstWord (sndWord (fstWord (sndWord u))))) with
        | none =>
          simp only [Option.bind_none]
          by_cases hrem : fstWord (sndWord (sndWord (fstWord (sndWord u)))) = [] <;> simp [hrem]
        | some q =>
          simp only [Option.bind_some]
          cases hrh : fstWord (sndWord (sndWord (fstWord (sndWord u)))) with
          | nil => simp
          | cons b rest =>
            cases hrw : sndWord (sndWord (sndWord (fstWord (sndWord u)))) with
            | nil => simp [headWord]
            | cons bw rw' =>
              cases bw with
              | false => simp [headWord]
              | true =>
                simp only [headWord, List.tail_cons, reduceCtorEq, decide_false]
                cases b with
                | true =>
                  by_cases hl : (fstWord rw').length ≤ polyBound V₁.cw V₁.dw q.length
                  · cases hv : V₁.prog.eval (pairWord q (fstWord rw')) with
                    | none => simp [hl]
                    | some yv => by_cases hy : yv = [true] <;> simp [hl, hy]
                  · simp [hl]
                | false =>
                  by_cases hl : (fstWord rw').length ≤ polyBound V₀.cw V₀.dw q.length
                  · cases hv : V₀.prog.eval (pairWord q (fstWord rw')) with
                    | none => simp [hl]
                    | some yv => by_cases hy : yv = [true] <;> simp [hl, hy]
                  · simp [hl]
      · simp only [hm, decide_false, ↓reduceIte])

private theorem verifyTranscriptStepFn_freeze (M : OracleFnProg) (V₁ V₀ : NPVerifier) (x : Word)
    (b : Bool) (rest : Word) (st : Word) (hmode : fstWord st = b :: rest) :
    verifyTranscriptStepFn M V₁ V₀ x st = st := by
  unfold verifyTranscriptStepFn; simp [hmode]

private theorem verifyTranscriptStepFn_fold_freeze (M : OracleFnProg) (V₁ V₀ : NPVerifier)
    (x : Word) (b0 : Bool) (p rH rW : Word) (it ctx : Word) :
    foldBitsEval (fun u => some (verifyTranscriptStepFn M V₁ V₀ x (fstWord (sndWord u)))) it ctx
      (pairWord [b0] (pairWord p (pairWord rH rW))) =
      some (pairWord [b0] (pairWord p (pairWord rH rW))) := by
  induction it with
  | nil => rfl
  | cons _ _ ih =>
    simp only [foldBitsEval, fstWord_pairWord, sndWord_pairWord]
    rw [verifyTranscriptStepFn_freeze M V₁ V₀ x b0 [] _ (by simp)]; exact ih

private theorem verifyTranscriptStepFn_run (M : OracleFnProg) (V₁ V₀ : NPVerifier)
    (x pref remH remW : Word) :
    verifyTranscriptStepFn M V₁ V₀ x (pairWord [] (pairWord pref (pairWord remH remW))) =
      match M.nextQuery.eval (pairWord x pref) with
      | none =>
        if remH = [] then pairWord [true] (pairWord pref (pairWord [] []))
        else pairWord [false] (pairWord [] (pairWord [] []))
      | some q =>
        match remH, remW with
        | b :: remH', true :: restW =>
          let v := fstWord restW; let remW' := sndWord restW
          let ok : Bool :=
            if b then decide (v.length ≤ polyBound V₁.cw V₁.dw q.length) &&
              decide (V₁.prog.eval (pairWord q v) = some [true])
            else decide (v.length ≤ polyBound V₀.cw V₀.dw q.length) &&
              decide (V₀.prog.eval (pairWord q v) = some [true])
          if ok then pairWord [] (pairWord (pref ++ [b]) (pairWord remH' remW'))
          else pairWord [false] (pairWord [] (pairWord [] []))
        | _, _ => pairWord [false] (pairWord [] (pairWord [] [])) := by
  unfold verifyTranscriptStepFn
  simp only [fstWord_pairWord, sndWord_pairWord, ↓reduceIte]

private theorem verifyTranscriptStepFn_len (M : OracleFnProg) (V₁ V₀ : NPVerifier) (x : Word)
    (pref remH remW : Word) (B : ℕ) (hB : 4 * (pref.length + remH.length) + remW.length + 12 ≤ B) :
    ∀ (iter ctx acc : Word),
      foldBitsEval (fun u => some (verifyTranscriptStepFn M V₁ V₀ x (fstWord (sndWord u)))) iter ctx
        (pairWord [] (pairWord pref (pairWord remH remW))) = some acc →
      acc.length ≤ B := by
  intro iter
  induction iter generalizing pref remH remW with
  | nil =>
    intro _ acc hfe; simp only [foldBitsEval, Option.some.injEq] at hfe; subst hfe
    simp only [pairWord_length, List.length_nil]; omega
  | cons _ it ih =>
    intro ctx acc hfe
    simp only [foldBitsEval, fstWord_pairWord, sndWord_pairWord] at hfe
    rw [verifyTranscriptStepFn_run] at hfe
    cases hq : M.nextQuery.eval (pairWord x pref) with
    | none =>
      rw [hq] at hfe
      by_cases hrem : remH = []
      · simp only [hrem, ↓reduceIte, verifyTranscriptStepFn_fold_freeze, Option.some.injEq] at hfe
        subst hfe; simp only [pairWord_length, List.length_singleton, List.length_nil]; omega
      · simp only [hrem, ↓reduceIte, verifyTranscriptStepFn_fold_freeze, Option.some.injEq] at hfe
        subst hfe; simp only [pairWord_length, List.length_singleton, List.length_nil]; omega
    | some q =>
      rw [hq] at hfe
      cases remH with
      | nil =>
        simp only [verifyTranscriptStepFn_fold_freeze, Option.some.injEq] at hfe; subst hfe
        simp only [pairWord_length, List.length_singleton, List.length_nil]; omega
      | cons b remH' =>
        cases remW with
        | nil =>
          simp only [verifyTranscriptStepFn_fold_freeze, Option.some.injEq] at hfe; subst hfe
          simp only [pairWord_length, List.length_singleton, List.length_nil]; omega
        | cons bw restW =>
          cases bw with
          | false =>
            simp only [verifyTranscriptStepFn_fold_freeze, Option.some.injEq] at hfe; subst hfe
            simp only [pairWord_length, List.length_singleton, List.length_nil]; omega
          | true =>
            dsimp only at hfe
            cases hok : (if b = true then
                decide ((fstWord restW).length ≤ polyBound V₁.cw V₁.dw q.length) &&
                  decide (V₁.prog.eval (pairWord q (fstWord restW)) = some [true])
              else
                decide ((fstWord restW).length ≤ polyBound V₀.cw V₀.dw q.length) &&
                  decide (V₀.prog.eval (pairWord q (fstWord restW)) = some [true])) with
            | true =>
              simp only [hok, ↓reduceIte] at hfe
              have hsnd := sndWord_length_le restW
              simp only [List.length_cons] at hB
              exact ih (pref ++ [b]) remH' (sndWord restW) (by simp; omega) ctx acc hfe
            | false =>
              simp only [hok, Bool.false_eq_true, ↓reduceIte, verifyTranscriptStepFn_fold_freeze,
                Option.some.injEq] at hfe
              subst hfe; simp only [pairWord_length, List.length_singleton, List.length_nil]; omega

/-- **Oracle Transcript Simulation (`PF^{NP ∩ co-NP} ⊆ NPSV`):**
if oracle `A` decides a language `L ∈ NP ∩ co-NP`, then every adaptive `PF^A` function lies in
`NPSV` (by guessing the unique valid query-answer transcript together with `NP` / `co-NP`
witnesses for every YES / NO oracle answer). -/
theorem inPForacle_subset_inNPSV_of_oracle_np_inter_conp
    {A : Oracle} {L : Lang} (hL : InNP L) (hCoNP : InCoNP L) (hA : IsOracleFor A L)
    {f : MVFn} (hf : InPForacle A f) : InNPSV f := by
  rcases hf with ⟨M, c, d, hM⟩
  rcases hL with ⟨V₁, hV₁⟩
  rcases hCoNP with ⟨V₀, hV₀⟩
  have hSV : IsSingleValued f := fun x y₁ y₂ h₁ h₂ => by
    rw [hM x y₁] at h₁; rw [hM x y₂] at h₂; rw [h₁] at h₂; exact Option.some.inj h₂
  -- Step program checking one adaptive query-answer-witness step.
  let step : PolyDetProg := mkVerifyTranscriptStep M V₁ V₀
  let initP : PolyDetProg :=
    PolyDetProg.pair (.const []) (PolyDetProg.pair (.const [])
      (PolyDetProg.pair (PolyDetProg.fst (PolyDetProg.snd .id))
        (PolyDetProg.snd (PolyDetProg.snd .id))))
  let loop : PolyDetProg :=
    PolyDetProg.guardedFoldBits initP step 16 1 (fun ctx acc₀ h => by
      simp only [initP, PolyDetProg.pair_eval, PolyDetProg.const_eval, PolyDetProg.fst_eval,
        PolyDetProg.snd_eval, PolyDetProg.id_eval, Option.map_some, Option.some.injEq] at h
      subst h
      have h1 := fstWord_length_le (sndWord ctx)
      have h2 := sndWord_length_le (sndWord ctx)
      have h3 := sndWord_length_le ctx
      simp only [pairWord_length, List.length_nil, polyBound, pow_one]; omega)
  let runLoop : PolyDetProg :=
    PolyDetProg.comp loop (PolyDetProg.pair (PolyDetProg.comp (PolyDetProg.polyUnary c d)
      (PolyDetProg.fst .id)) .id)
  let finMode : PolyDetProg := PolyDetProg.fst runLoop
  let finPref : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd runLoop)
  let finRemH : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd (PolyDetProg.snd runLoop))
  let isOk : PolyDetProg :=
    PolyDetProg.orBool (PolyDetProg.eq finMode (.const [true]))
      (PolyDetProg.andBool (PolyDetProg.eq finMode (.const [])) (PolyDetProg.eq finRemH (.const [])))
  let transProg : PolyDetProg :=
    PolyDetProg.cond isOk (PolyDetProg.comp M.finish (PolyDetProg.pair (PolyDetProg.fst .id) finPref)) .undef
  -- Compute polynomial bound on witness `pairWord hist (encodeWordList ws)`.
  let cIn := 4 + c; let dIn := max 1 d
  let cQ := (M.nextQuery.c + 1) * (2 * cIn + 1) ^ max M.nextQuery.d 1 + (M.nextQuery.c + 1)
  let dQ := max M.nextQuery.d 1 * dIn
  let cV0 := max V₁.cw V₀.cw; let dV0 := max V₁.dw V₀.dw
  let cV := cV0 * (2 * cQ + 1) ^ dV0 + cV0; let dV := dV0 * dQ
  let cwTot := 2 * c + 4 * c * (2 * cV + 3) + 2
  let dwTot := max d (d + dV)
  -- Soundness of verified transcript fold.
  have hSound : ∀ (rem : ℕ) (x ctx pref remH remW stFin : Word),
      foldBitsEval (fun u => some (verifyTranscriptStepFn M V₁ V₀ x (fstWord (sndWord u))))
        (unaryOfNat rem) ctx
        (pairWord [] (pairWord pref (pairWord remH remW))) = some stFin →
      (fstWord stFin = [true] ∨ (fstWord stFin = [] ∧ fstWord (sndWord (sndWord stFin)) = [])) →
      M.finish.eval (pairWord x (fstWord (sndWord stFin))) = runAdaptiveAux M A x pref rem := by
    intro rem
    induction rem with
    | zero =>
      intro x ctx pref remH remW stFin hfe _
      simp only [unaryOfNat, List.replicate_zero, foldBitsEval, Option.some.injEq] at hfe
      subst hfe; simp [runAdaptiveAux]
    | succ r ih =>
      intro x ctx pref remH remW stFin hfe hok
      have huSucc : unaryOfNat (r + 1) = true :: unaryOfNat r := by simp [unaryOfNat, List.replicate_succ]
      rw [huSucc] at hfe
      simp only [foldBitsEval, fstWord_pairWord, sndWord_pairWord] at hfe
      rw [verifyTranscriptStepFn_run] at hfe
      unfold runAdaptiveAux
      cases hq : M.nextQuery.eval (pairWord x pref) with
      | none =>
        rw [hq] at hfe
        by_cases hrem : remH = []
        · simp only [hrem, ↓reduceIte, verifyTranscriptStepFn_fold_freeze, Option.some.injEq] at hfe
          subst hfe; simp
        · simp only [hrem, ↓reduceIte, verifyTranscriptStepFn_fold_freeze, Option.some.injEq] at hfe
          subst hfe; simp at hok
      | some q =>
        rw [hq] at hfe
        cases remH with
        | nil =>
          simp only [verifyTranscriptStepFn_fold_freeze, Option.some.injEq] at hfe; subst hfe; simp at hok
        | cons b remH' =>
          cases remW with
          | nil =>
            simp only [verifyTranscriptStepFn_fold_freeze, Option.some.injEq] at hfe; subst hfe; simp at hok
          | cons bw restW =>
            cases bw with
            | false =>
              simp only [verifyTranscriptStepFn_fold_freeze, Option.some.injEq] at hfe; subst hfe; simp at hok
            | true =>
              dsimp only at hfe
              cases hchk : (if b = true then
                  decide ((fstWord restW).length ≤ polyBound V₁.cw V₁.dw q.length) &&
                    decide (V₁.prog.eval (pairWord q (fstWord restW)) = some [true])
                else
                  decide ((fstWord restW).length ≤ polyBound V₀.cw V₀.dw q.length) &&
                    decide (V₀.prog.eval (pairWord q (fstWord restW)) = some [true])) with
              | true =>
                simp only [hchk, ↓reduceIte] at hfe
                have hbEq : b = A q := by
                  cases b with
                  | true =>
                    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
                    exact ((hA q).mpr ((hV₁ q).mpr ⟨fstWord restW, hchk.1, hchk.2⟩)).symm
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
                    have hnotL : ¬L q := (hV₀ q).mpr ⟨fstWord restW, hchk.1, hchk.2⟩
                    cases hAq : A q with
                    | false => rfl
                    | true => exact absurd ((hA q).mp hAq) hnotL
                subst hbEq
                exact ih x ctx (pref ++ [A q]) remH' (sndWord restW) stFin hfe hok
              | false =>
                simp only [hchk, Bool.false_eq_true, ↓reduceIte, verifyTranscriptStepFn_fold_freeze,
                  Option.some.injEq] at hfe
                subst hfe; simp at hok
  -- Completeness: construct exact history + witness list for any adaptive run.
  have hComplete : ∀ (x : Word) (rem : ℕ) (pref : Word),
      pref.length + rem ≤ polyBound c d x.length →
      ∃ (hist : Word) (ws : List Word) (stFin : Word),
        hist.length ≤ rem ∧ (∀ v ∈ ws, v.length ≤ polyBound cV dV x.length) ∧
        ws.length = hist.length ∧
        foldBitsEval (fun u => some (verifyTranscriptStepFn M V₁ V₀ x (fstWord (sndWord u))))
          (unaryOfNat rem) (pairWord x (pairWord hist (encodeWordList ws)))
          (pairWord [] (pairWord pref (pairWord hist (encodeWordList ws)))) = some stFin ∧
        (fstWord stFin = [true] ∨ (fstWord stFin = [] ∧ fstWord (sndWord (sndWord stFin)) = [])) ∧
        M.finish.eval (pairWord x (fstWord (sndWord stFin))) = runAdaptiveAux M A x pref rem := by
    intro x rem
    induction rem with
    | zero =>
      intro pref _
      exact ⟨[], [], pairWord [] (pairWord pref (pairWord [] [])), le_rfl, by simp, rfl, rfl,
        Or.inr ⟨by simp, by simp⟩, by simp [runAdaptiveAux]⟩
    | succ r ih =>
      intro pref hle
      have hctxIrrel : ∀ (it ctx₁ ctx₂ st0 : Word),
          foldBitsEval (fun u => some (verifyTranscriptStepFn M V₁ V₀ x (fstWord (sndWord u))))
            it ctx₁ st0 =
          foldBitsEval (fun u => some (verifyTranscriptStepFn M V₁ V₀ x (fstWord (sndWord u))))
            it ctx₂ st0 := by
        intro it; induction it with
        | nil => intros; rfl
        | cons _ _ ihc =>
          intro c1 c2 s0; simp only [foldBitsEval, fstWord_pairWord, sndWord_pairWord]; exact ihc c1 c2 _
      have huSucc : unaryOfNat (r + 1) = true :: unaryOfNat r := by simp [unaryOfNat, List.replicate_succ]
      cases hq : M.nextQuery.eval (pairWord x pref) with
      | none =>
        refine ⟨[], [], pairWord [true] (pairWord pref (pairWord [] [])), Nat.zero_le _, by simp, rfl, ?_,
          Or.inl (by simp), by simp [runAdaptiveAux, hq]⟩
        rw [huSucc]; simp only [foldBitsEval, fstWord_pairWord, sndWord_pairWord]
        have hst0 : verifyTranscriptStepFn M V₁ V₀ x
            (pairWord [] (pairWord pref (pairWord [] (encodeWordList [])))) =
            pairWord [true] (pairWord pref (pairWord [] [])) := by
          unfold verifyTranscriptStepFn; simp [hq]
        rw [hst0, verifyTranscriptStepFn_fold_freeze]
      | some q =>
        have hqLen : q.length ≤ polyBound cQ dQ x.length := by
          have h1 := M.nextQuery.output_len_poly (pairWord x pref) q hq
          have hpair : (pairWord x pref).length ≤ polyBound cIn dIn x.length := by
            rw [pairWord_length]
            have hx : 2 * x.length + 2 ≤ polyBound 4 1 x.length := by
              have := linear_le_polyBound 2 2 x.length; simpa using this
            have hx' : polyBound 4 1 x.length ≤ polyBound 4 dIn x.length :=
              polyBound_mono le_rfl (le_max_left 1 d) le_rfl
            have hp' : polyBound c d x.length ≤ polyBound c dIn x.length :=
              polyBound_mono le_rfl (le_max_right 1 d) le_rfl
            have hsum : polyBound 4 dIn x.length + polyBound c dIn x.length = polyBound cIn dIn x.length := by
              unfold cIn polyBound; ring
            omega
          exact le_trans h1 (le_trans (polyBound_mono_n _ _ hpair)
            (polyBound_comp_le (M.nextQuery.c + 1) (max M.nextQuery.d 1) cIn dIn x.length))
        have hvEx : ∃ v : Word, v.length ≤ polyBound cV dV x.length ∧
            if A q then v.length ≤ polyBound V₁.cw V₁.dw q.length ∧ V₁.prog.eval (pairWord q v) = some [true]
            else v.length ≤ polyBound V₀.cw V₀.dw q.length ∧ V₀.prog.eval (pairWord q v) = some [true] := by
          cases hAq : A q with
          | true =>
            obtain ⟨v, hv, hacc⟩ := (hV₁ q).mp ((hA q).mp hAq)
            have hv0 : v.length ≤ polyBound cV0 dV0 q.length :=
              le_trans hv (polyBound_mono (le_max_left _ _) (le_max_left _ _) le_rfl)
            exact ⟨v, le_trans hv0 (le_trans (polyBound_mono_n _ _ hqLen)
              (polyBound_comp_le cV0 dV0 cQ dQ x.length)), hv, hacc⟩
          | false =>
            have hnotL : ¬L q := fun hLq => by
              have := (hA q).mpr hLq; rw [hAq] at this; cases this
            obtain ⟨v, hv, hacc⟩ := (hV₀ q).mp hnotL
            have hv0 : v.length ≤ polyBound cV0 dV0 q.length :=
              le_trans hv (polyBound_mono (le_max_right _ _) (le_max_right _ _) le_rfl)
            exact ⟨v, le_trans hv0 (le_trans (polyBound_mono_n _ _ hqLen)
              (polyBound_comp_le cV0 dV0 cQ dQ x.length)), hv, hacc⟩
        obtain ⟨v, hvBound, hvOk⟩ := hvEx
        obtain ⟨hist', ws', stFin, hlen', hws', hwslen', hfe', hok', hfin'⟩ :=
          ih (pref ++ [A q]) (by simp; omega)
        refine ⟨A q :: hist', v :: ws', stFin, by simp; omega, ?_, by simp [hwslen'], ?_, hok',
          by simp [runAdaptiveAux, hq, hfin']⟩
        · intro u hu; rcases List.mem_cons.mp hu with rfl | hrest
          · exact hvBound
          · exact hws' u hrest
        · rw [huSucc]; simp only [foldBitsEval, fstWord_pairWord, sndWord_pairWord]
          have hst1 : verifyTranscriptStepFn M V₁ V₀ x
              (pairWord [] (pairWord pref (pairWord (A q :: hist') (encodeWordList (v :: ws'))))) =
              pairWord [] (pairWord (pref ++ [A q]) (pairWord hist' (encodeWordList ws'))) := by
            unfold verifyTranscriptStepFn
            simp only [fstWord_pairWord, sndWord_pairWord, ↓reduceIte, hq, encodeWordList]
            cases hAq : A q with
            | true =>
              simp only [hAq, ↓reduceIte] at hvOk
              simp [hvOk.1, hvOk.2]
            | false =>
              simp only [hAq, Bool.false_eq_true, ↓reduceIte] at hvOk
              simp [hvOk.1, hvOk.2]
          rw [hst1, hctxIrrel (unaryOfNat r) _ (pairWord x (pairWord hist' (encodeWordList ws')))]
          exact hfe'
  refine ⟨⟨⟨transProg, cwTot, dwTot⟩, fun x y => ?_⟩, hSV⟩
  rw [hM x y]
  have hEvalLoop : ∀ w : Word,
      runLoop.eval (pairWord x w) =
        foldBitsEval (fun u => some (verifyTranscriptStepFn M V₁ V₀ x (fstWord (sndWord u))))
          (unaryOfNat (polyBound c d x.length)) (pairWord x w)
          (pairWord [] (pairWord [] (pairWord (fstWord w) (sndWord w)))) := fun w => by
    simp only [runLoop, PolyDetProg.comp_eval, PolyDetProg.pair_eval, PolyDetProg.polyUnary_eval,
      PolyDetProg.fst_eval, PolyDetProg.id_eval, Option.map_some, Option.bind_some, fstWord_pairWord]
    have hinit : initP.eval (pairWord x w) =
        some (pairWord [] (pairWord [] (pairWord (fstWord w) (sndWord w)))) := by simp [initP]
    rw [PolyDetProg.guardedFoldBits_eq initP step 16 1 _ (unaryOfNat (polyBound c d x.length))
      (pairWord x w) _ hinit]
    · have hstEq : ∀ u, step.eval u = some (verifyTranscriptStepFn M V₁ V₀ (fstWord (sndWord (sndWord u)))
          (fstWord (sndWord u))) := fun _ => rfl
      have hfoldEq : ∀ it st0,
          foldBitsEval step.eval it (pairWord x w) st0 =
          foldBitsEval (fun u => some (verifyTranscriptStepFn M V₁ V₀ x (fstWord (sndWord u))))
            it (pairWord x w) st0 := by
        intro it; induction it with
        | nil => intros; rfl
        | cons _ _ ihf =>
          intro st0; simp only [foldBitsEval, hstEq, fstWord_pairWord, sndWord_pairWord]; exact ihf _
      exact hfoldEq _ _
    · intro pref _ a _ hfe
      have hfoldEq : ∀ it st0,
          foldBitsEval step.eval it (pairWord x w) st0 =
          foldBitsEval (fun u => some (verifyTranscriptStepFn M V₁ V₀ x (fstWord (sndWord u))))
            it (pairWord x w) st0 := by
        intro it; induction it with
        | nil => intros; rfl
        | cons _ _ ihf =>
          intro st0; simp only [foldBitsEval, step, mkVerifyTranscriptStep, PolyDetProg.ofEq_eval,
            fstWord_pairWord, sndWord_pairWord]; exact ihf _
      rw [hfoldEq] at hfe
      apply verifyTranscriptStepFn_len M V₁ V₀ x [] (fstWord w) (sndWord w)
        (polyBound 16 1 (pairWord x w).length) _ pref (pairWord x w) a hfe
      have h1 := fstWord_length_le w; have h2 := sndWord_length_le w
      simp only [List.length_nil, Nat.zero_add, pairWord_length, polyBound, pow_one]; omega
  constructor
  · intro hrun
    obtain ⟨hist, ws, stFin, hlen, hws, hwslen, hfe, hok, hfin⟩ :=
      hComplete x (polyBound c d x.length) [] (by simp)
    refine ⟨pairWord hist (encodeWordList ws), ?_, ?_⟩
    · dsimp only; rw [pairWord_length]
      have henc := encodeWordList_length_le ws (polyBound cV dV x.length) hws
      have hmul1 : ws.length * (2 * polyBound cV dV x.length + 3) ≤
          polyBound c d x.length * polyBound (2 * cV + 3) dV x.length := by
        have h2 : 2 * polyBound cV dV x.length + 3 ≤ polyBound (2 * cV + 3) dV x.length := by
          have hpow : 1 ≤ (x.length + 1) ^ dV := Nat.one_le_pow _ _ (Nat.succ_pos _)
          unfold polyBound
          have : (2 * cV + 3) * (x.length + 1) ^ dV =
              2 * (cV * (x.length + 1) ^ dV) + 3 * (x.length + 1) ^ dV := by ring
          omega
        exact Nat.mul_le_mul (by omega) h2
      have hmul2 := le_trans hmul1 (polyBound_mul_le c d (2 * cV + 3) dV x.length)
      have hc1 : polyBound c d x.length ≤ polyBound c dwTot x.length :=
        polyBound_mono le_rfl (le_max_left _ _) le_rfl
      have hc2 : polyBound (4 * c * (2 * cV + 3)) (d + dV) x.length ≤
          polyBound (4 * c * (2 * cV + 3)) dwTot x.length :=
        polyBound_mono le_rfl (le_max_right _ _) le_rfl
      have hsum : 2 * polyBound c dwTot x.length + polyBound (4 * c * (2 * cV + 3)) dwTot x.length + 2 ≤
          polyBound cwTot dwTot x.length := by
        have hpow : 1 ≤ (x.length + 1) ^ dwTot := Nat.one_le_pow _ _ (Nat.succ_pos _)
        unfold cwTot polyBound
        have : (2 * c + 4 * c * (2 * cV + 3) + 2) * (x.length + 1) ^ dwTot =
            2 * (c * (x.length + 1) ^ dwTot) + (4 * c * (2 * cV + 3)) * (x.length + 1) ^ dwTot +
            2 * (x.length + 1) ^ dwTot := by ring
        omega
      omega
    · have hrl : runLoop.eval (pairWord x (pairWord hist (encodeWordList ws))) = some stFin := by
        rw [hEvalLoop]; simpa using hfe
      simp only [transProg, PolyDetProg.cond_eval, isOk, PolyDetProg.orBool_eval, PolyDetProg.andBool_eval,
        PolyDetProg.eq_eval, finMode, finPref, finRemH, PolyDetProg.comp_eval, PolyDetProg.pair_eval,
        PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval, PolyDetProg.const_eval,
        Option.map_some, Option.bind_some, fstWord_pairWord, hrl]
      rcases hok with ht | ⟨he1, he2⟩
      · simp only [ht, decide_true]; rw [hfin]; exact hrun
      · simp only [he1, he2, decide_true, reduceCtorEq, decide_false]
        rw [hfin]; exact hrun
  · rintro ⟨w, _, hte⟩
    have hrl := hEvalLoop w
    cases hst : runLoop.eval (pairWord x w) with
    | none =>
      simp only [transProg, PolyDetProg.cond_eval, isOk, PolyDetProg.orBool_eval,
        PolyDetProg.eq_eval, finMode, finPref, finRemH, PolyDetProg.fst_eval,
        hst, Option.map_none] at hte
      cases hte
    | some stFin =>
      rw [hst] at hrl
      simp only [transProg, PolyDetProg.cond_eval, isOk, PolyDetProg.orBool_eval, PolyDetProg.andBool_eval,
        PolyDetProg.eq_eval, finMode, finPref, finRemH, PolyDetProg.comp_eval, PolyDetProg.pair_eval,
        PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval, PolyDetProg.const_eval,
        PolyDetProg.undef_eval, Option.map_some, Option.bind_some, fstWord_pairWord, hst] at hte
      have hok : fstWord stFin = [true] ∨ (fstWord stFin = [] ∧ fstWord (sndWord (sndWord stFin)) = []) := by
        by_cases h1 : fstWord stFin = [true]
        · exact Or.inl h1
        · by_cases h2 : fstWord stFin = []
          · by_cases h3 : fstWord (sndWord (sndWord stFin)) = []
            · exact Or.inr ⟨h2, h3⟩
            · simp [h2, h3] at hte
          · simp [h1, h2] at hte
      have hfinEq : M.finish.eval (pairWord x (fstWord (sndWord stFin))) = some y := by
        rcases hok with ht | ⟨he1, he2⟩
        · simpa [ht] using hte
        · simpa [he1, he2] using hte
      have hS := hSound (polyBound c d x.length) x (pairWord x w) [] (fstWord w) (sndWord w) stFin hrl.symm hok
      unfold OracleFnProg.run; rw [← hS]; exact hfinEq

/-- Under `NP = co-NP`, every `PF^{NP}` function lies in `NPSV`. -/
theorem inPFNP_subset_inNPSV_of_np_eq_conp (hEq : ∀ L : Lang, InNP L ↔ InCoNP L)
    {f : MVFn} (hf : InPFNP f) : InNPSV f := by
  rcases hf with ⟨A, L, hL, hA, hPF⟩
  exact inPForacle_subset_inNPSV_of_oracle_np_inter_conp hL ((hEq L).mp hL) hA hPF

/-- **Flagship Theorem 1C (Part 1, Selman 1994):**
`PF^{NP} = NPSV` if and only if `NP = co-NP`. -/
theorem selman94_pfnp_eq_npsv_iff_np_eq_conp :
    (∀ f : MVFn, InPFNP f ↔ InNPSV f) ↔ (∀ L : Lang, InNP L ↔ InCoNP L) := by
  constructor
  · intro heq L
    have hCoToNP : ∀ K : Lang, InCoNP K → InNP K := fun K hK =>
      inNP_of_charFn_inNPMV ((heq (charFn K)).mp (charFn_inPFtNP_of_inCoNP hK).1).1
    refine ⟨fun hNP => ?_, hCoToNP L⟩
    have hCo : InCoNP (fun x => ¬L x) := by
      unfold InCoNP
      have hdn : (fun x => ¬¬L x) = L := funext fun x => propext Classical.not_not
      rw [hdn]; exact hNP
    exact hCoToNP (fun x => ¬L x) hCo
  · intro hEq f
    exact ⟨inPFNP_subset_inNPSV_of_np_eq_conp hEq, selman94_npsv_subset_pfnp⟩

/-- **Flagship Theorem 1C (Part 2, Selman 1994):**
`PF_t^{NP} = NPSV_t` if and only if `NP = co-NP`. -/
theorem selman94_pftnp_eq_npsvt_iff_np_eq_conp :
    (∀ f : MVFn, InPFtNP f ↔ InNPSVt f) ↔ (∀ L : Lang, InNP L ↔ InCoNP L) := by
  constructor
  · intro heq L
    have hCoToNP : ∀ K : Lang, InCoNP K → InNP K := fun K hK =>
      inNP_of_charFn_inNPMV ((heq (charFn K)).mp (charFn_inPFtNP_of_inCoNP hK)).1.1
    refine ⟨fun hNP => ?_, hCoToNP L⟩
    have hCo : InCoNP (fun x => ¬L x) := by
      unfold InCoNP
      have hdn : (fun x => ¬¬L x) = L := funext fun x => propext Classical.not_not
      rw [hdn]; exact hNP
    exact hCoToNP (fun x => ¬L x) hCo
  · intro hEq f
    exact ⟨fun ⟨hf, htot⟩ => ⟨inPFNP_subset_inNPSV_of_np_eq_conp hEq hf, htot⟩,
      selman94_npsvt_subset_pfnp⟩

/-! ## Section 5: Flagship Theorem 2 (Disjoint `co-NP` Separability) -/

/-- Every pair of disjoint `co-NP` languages admits an `NP ∩ co-NP` separator. -/
def DisjCoNP_NPInterCoNPSep : Prop :=
  ∀ A B : Lang, InCoNP A → InCoNP B → (∀ x : Word, ¬(A x ∧ B x)) →
    ∃ S : Lang, InNP S ∧ InCoNP S ∧ (∀ x : Word, A x → S x) ∧ (∀ x : Word, B x → ¬S x)

/-- Every pair of disjoint `co-NP` languages admits a `P` separator. -/
def DisjCoNP_PSep : Prop :=
  ∀ A B : Lang, InCoNP A → InCoNP B → (∀ x : Word, ¬(A x ∧ B x)) →
    ∃ S : Lang, InP S ∧ (∀ x : Word, A x → S x) ∧ (∀ x : Word, B x → ¬S x)

/-- Every pair of `co-NP` languages disjoint on an `NP` promise domain `Q` admits a total
`NP ∩ co-NP` separator on `Q`. -/
def PromiseDisjCoNP_NPInterCoNPSep : Prop :=
  ∀ Q A B : Lang, InNP Q → InCoNP A → InCoNP B → (∀ x : Word, Q x → ¬(A x ∧ B x)) →
    ∃ S : Lang, InNP S ∧ InCoNP S ∧
      (∀ x : Word, Q x → A x → S x) ∧ (∀ x : Word, Q x → B x → ¬S x)

/-- Every pair of `co-NP` languages disjoint on an `NP` promise domain `Q` admits a total
`P` separator on `Q`. -/
def PromiseDisjCoNP_PSep : Prop :=
  ∀ Q A B : Lang, InNP Q → InCoNP A → InCoNP B → (∀ x : Word, Q x → ¬(A x ∧ B x)) →
    ∃ S : Lang, InP S ∧ (∀ x : Word, Q x → A x → S x) ∧ (∀ x : Word, Q x → B x → ¬S x)

/-- Boolean-valued total multivalued `NP` functions `NPMV_{t,bool}`. -/
def InNPMVtBool (f : MVFn) : Prop :=
  InNPMVt f ∧ IsBoolValued f

/-- Constant-length total multivalued `NP` functions `NPMV_{t,len k}` (all outputs of length `k`). -/
def InNPMVtLen (k : ℕ) (f : MVFn) : Prop :=
  InNPMVt f ∧ ∀ x y : Word, f x y → y.length = k

/-- Canonical total Boolean-valued multivalued function associated with a pair of languages `(A, B)`:
outputs `[false]` when `¬A x` and `[true]` when `¬B x`. -/
def disjCoNP_pair_fn (A B : Lang) : MVFn :=
  fun x y => (¬A x ∧ y = [false]) ∨ (¬B x ∧ y = [true])

/-- For any disjoint `A, B ∈ co-NP`, `disjCoNP_pair_fn A B` lies in `NPMV_{t,bool}`. -/
theorem disjCoNP_pair_fn_inNPMVtBool {A B : Lang} (hA : InCoNP A) (hB : InCoNP B)
    (hdisj : ∀ x : Word, ¬(A x ∧ B x)) : InNPMVtBool (disjCoNP_pair_fn A B) := by
  rcases hA with ⟨VA, hVA⟩
  rcases hB with ⟨VB, hVB⟩
  let cw := max VA.cw VB.cw + 4
  let dw := max VA.dw VB.dw
  let xP : PolyDetProg := PolyDetProg.fst .id
  let wP : PolyDetProg := PolyDetProg.snd .id
  let bP : PolyDetProg := PolyDetProg.fst wP
  let vP : PolyDetProg := PolyDetProg.snd wP
  let chkA : PolyDetProg :=
    PolyDetProg.andBool (PolyDetProg.leLen vP (PolyDetProg.comp (PolyDetProg.polyUnary VA.cw VA.dw) xP))
      (PolyDetProg.tryElse (PolyDetProg.eq (PolyDetProg.comp VA.prog (PolyDetProg.pair xP vP)) (.const [true]))
        (.const [false]))
  let chkB : PolyDetProg :=
    PolyDetProg.andBool (PolyDetProg.leLen vP (PolyDetProg.comp (PolyDetProg.polyUnary VB.cw VB.dw) xP))
      (PolyDetProg.tryElse (PolyDetProg.eq (PolyDetProg.comp VB.prog (PolyDetProg.pair xP vP)) (.const [true]))
        (.const [false]))
  let prog : PolyDetProg :=
    PolyDetProg.cond bP (PolyDetProg.cond chkB (.const [true]) .undef)
      (PolyDetProg.cond chkA (.const [false]) .undef)
  have hchkA : ∀ x w, chkA.eval (pairWord x w) = some [decide (
      (sndWord w).length ≤ polyBound VA.cw VA.dw x.length ∧
      VA.prog.eval (pairWord x (sndWord w)) = some [true])] := fun x w => by
    simp only [chkA, PolyDetProg.andBool_eval, PolyDetProg.leLen_eval, PolyDetProg.comp_eval,
      PolyDetProg.polyUnary_eval, PolyDetProg.tryElse_eval, PolyDetProg.eq_eval, PolyDetProg.pair_eval,
      PolyDetProg.const_eval, xP, vP, wP, PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval,
      Option.map_some, Option.bind_some, fstWord_pairWord, sndWord_pairWord, unaryOfNat_length]
    cases VA.prog.eval (pairWord x (sndWord w)) with
    | none => by_cases hl : (sndWord w).length ≤ polyBound VA.cw VA.dw x.length <;> simp [hl]
    | some u =>
      by_cases hl : (sndWord w).length ≤ polyBound VA.cw VA.dw x.length <;>
        by_cases hu : u = [true] <;> simp [hl, hu]
  have hchkB : ∀ x w, chkB.eval (pairWord x w) = some [decide (
      (sndWord w).length ≤ polyBound VB.cw VB.dw x.length ∧
      VB.prog.eval (pairWord x (sndWord w)) = some [true])] := fun x w => by
    simp only [chkB, PolyDetProg.andBool_eval, PolyDetProg.leLen_eval, PolyDetProg.comp_eval,
      PolyDetProg.polyUnary_eval, PolyDetProg.tryElse_eval, PolyDetProg.eq_eval, PolyDetProg.pair_eval,
      PolyDetProg.const_eval, xP, vP, wP, PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval,
      Option.map_some, Option.bind_some, fstWord_pairWord, sndWord_pairWord, unaryOfNat_length]
    cases VB.prog.eval (pairWord x (sndWord w)) with
    | none => by_cases hl : (sndWord w).length ≤ polyBound VB.cw VB.dw x.length <;> simp [hl]
    | some u =>
      by_cases hl : (sndWord w).length ≤ polyBound VB.cw VB.dw x.length <;>
        by_cases hu : u = [true] <;> simp [hl, hu]
  have hNPMV : InNPMV (disjCoNP_pair_fn A B) := by
    refine ⟨⟨prog, cw, dw⟩, fun x y => ?_⟩
    have hbw : ∀ v n, v.length ≤ polyBound (max VA.cw VB.cw) dw n →
        (pairWord [false] v).length ≤ polyBound cw dw n ∧
        (pairWord [true] v).length ≤ polyBound cw dw n := fun v n hv => by
      have h4 := polyBound_add_const_le (max VA.cw VB.cw) dw 4 n
      simp only [pairWord_length, List.length_singleton]; unfold cw; omega
    constructor
    · rintro (⟨hnA, rfl⟩ | ⟨hnB, rfl⟩)
      · obtain ⟨v, hv, hacc⟩ := (hVA x).mp hnA
        have hv' : v.length ≤ polyBound (max VA.cw VB.cw) dw x.length :=
          le_trans hv (polyBound_mono (le_max_left _ _) (le_max_left _ _) le_rfl)
        refine ⟨pairWord [false] v, (hbw v x.length hv').1, ?_⟩
        simp only [prog, PolyDetProg.cond_eval, bP, wP, PolyDetProg.fst_eval, PolyDetProg.snd_eval,
          PolyDetProg.id_eval, Option.map_some, fstWord_pairWord, sndWord_pairWord, hchkA,
          PolyDetProg.const_eval, hv, hacc, and_self, decide_true]
      · obtain ⟨v, hv, hacc⟩ := (hVB x).mp hnB
        have hv' : v.length ≤ polyBound (max VA.cw VB.cw) dw x.length :=
          le_trans hv (polyBound_mono (le_max_right _ _) (le_max_right _ _) le_rfl)
        refine ⟨pairWord [true] v, (hbw v x.length hv').2, ?_⟩
        simp only [prog, PolyDetProg.cond_eval, bP, wP, PolyDetProg.fst_eval, PolyDetProg.snd_eval,
          PolyDetProg.id_eval, Option.map_some, fstWord_pairWord, sndWord_pairWord, hchkB,
          PolyDetProg.const_eval, hv, hacc, and_self, decide_true]
    · rintro ⟨w, _, hev⟩
      simp only [prog, PolyDetProg.cond_eval, bP, wP, PolyDetProg.fst_eval, PolyDetProg.snd_eval,
        PolyDetProg.id_eval, Option.map_some, sndWord_pairWord, hchkA, hchkB,
        PolyDetProg.const_eval, PolyDetProg.undef_eval] at hev
      cases hfw : fstWord w with
      | nil =>
        rw [hfw] at hev
        by_cases hc : (sndWord w).length ≤ polyBound VA.cw VA.dw x.length ∧
            VA.prog.eval (pairWord x (sndWord w)) = some [true]
        · rw [decide_eq_true hc] at hev; cases hev
          exact Or.inl ⟨(hVA x).mpr ⟨sndWord w, hc.1, hc.2⟩, rfl⟩
        · rw [decide_eq_false hc] at hev; cases hev
      | cons b _ =>
        rw [hfw] at hev
        cases b with
        | true =>
          by_cases hc : (sndWord w).length ≤ polyBound VB.cw VB.dw x.length ∧
              VB.prog.eval (pairWord x (sndWord w)) = some [true]
          · rw [decide_eq_true hc] at hev; cases hev
            exact Or.inr ⟨(hVB x).mpr ⟨sndWord w, hc.1, hc.2⟩, rfl⟩
          · rw [decide_eq_false hc] at hev; cases hev
        | false =>
          by_cases hc : (sndWord w).length ≤ polyBound VA.cw VA.dw x.length ∧
              VA.prog.eval (pairWord x (sndWord w)) = some [true]
          · rw [decide_eq_true hc] at hev; cases hev
            exact Or.inl ⟨(hVA x).mpr ⟨sndWord w, hc.1, hc.2⟩, rfl⟩
          · rw [decide_eq_false hc] at hev; cases hev
  refine ⟨⟨hNPMV, fun x => ?_⟩, fun _ _ h => by rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp⟩
  by_cases hAx : A x
  · exact ⟨[true], Or.inr ⟨fun hBx => hdisj x ⟨hAx, hBx⟩, rfl⟩⟩
  · exact ⟨[false], Or.inl ⟨hAx, rfl⟩⟩

private theorem sep_of_refines_pair_fn {A B : Lang} {g : MVFn}
    (hSV : IsSingleValued g) (hTot : IsTotal g) (href : Refines g (disjCoNP_pair_fn A B)) :
    (∀ x y, g x y ↔ charFn (fun z => g z [true]) x y) ∧
    (∀ x, A x → g x [true]) ∧ (∀ x, B x → ¬g x [true]) := by
  have hBool : ∀ x, g x [false] ∨ g x [true] := fun x => by
    obtain ⟨y, hgy⟩ := hTot x
    rcases href.2 x y hgy with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl hgy
    · exact Or.inr hgy
  refine ⟨fun x y => ?_, fun x hAx => ?_, fun x hBx hgt => ?_⟩
  · constructor
    · intro hgy
      rcases href.2 x y hgy with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · refine Or.inr ⟨fun hgt => ?_, rfl⟩
        have := hSV x [false] [true] hgy hgt; cases this
      · exact Or.inl ⟨hgy, rfl⟩
    · rintro (⟨hgt, rfl⟩ | ⟨hngt, rfl⟩)
      · exact hgt
      · rcases hBool x with hgf | hgt
        · exact hgf
        · exact absurd hgt hngt
  · rcases hBool x with hgf | hgt
    · rcases href.2 x [false] hgf with ⟨hnA, _⟩ | ⟨_, hne⟩
      · exact absurd hAx hnA
      · cases hne
    · exact hgt
  · rcases href.2 x [true] hgt with ⟨_, hne⟩ | ⟨hnB, _⟩
    · cases hne
    · exact hnB hBx

/-- **Flagship Theorem 2A (Selman 1994 — Boolean `NPMV_t` Refinement ↔ Disjoint `co-NP` Separability):**
`NPMV_{t,bool} ⊆_c NPSV_t` if and only if every disjoint `co-NP` pair has an `NP ∩ co-NP` separator. -/
theorem selman94_npmvtBool_refines_npsvt_iff_conp_sep :
    RefinesClass InNPMVtBool InNPSVt ↔ DisjCoNP_NPInterCoNPSep := by
  constructor
  · intro href A B hA hB hdisj
    obtain ⟨g, hg, hgf⟩ := href (disjCoNP_pair_fn A B) (disjCoNP_pair_fn_inNPMVtBool hA hB hdisj)
    obtain ⟨hchar, hsepA, hsepB⟩ := sep_of_refines_pair_fn hg.1.2 hg.2 hgf
    have hχ : InNPMV (charFn (fun z => g z [true])) := by
      rcases hg.1.1 with ⟨T, hT⟩
      exact ⟨T, fun x y => by rw [← hchar x y]; exact hT x y⟩
    exact ⟨fun z => g z [true], inNP_of_charFn_inNPMV hχ, inCoNP_of_charFn_inNPMV hχ, hsepA, hsepB⟩
  · intro hSep f ⟨⟨⟨T, hT⟩, hTot⟩, hBool⟩
    let A : Lang := fun x => ¬f x [false]
    let B : Lang := fun x => ¬f x [true]
    have hA : InCoNP A := by
      unfold InCoNP A
      let ver : PolyDetProg := PolyDetProg.tryElse (PolyDetProg.eq T.prog (.const [false])) (.const [false])
      refine ⟨⟨ver, T.cw, T.dw⟩, fun x => ?_⟩
      have hv : ∀ w, ver.eval (pairWord x w) = some [true] ↔ T.prog.eval (pairWord x w) = some [false] :=
        fun w => by
          simp only [ver, PolyDetProg.tryElse_eval, PolyDetProg.eq_eval, PolyDetProg.const_eval]
          cases T.prog.eval (pairWord x w) <;> simp
      change ¬¬f x [false] ↔ _
      rw [Classical.not_not, hT x [false]]
      exact ⟨fun ⟨w, hw, hev⟩ => ⟨w, hw, (hv w).mpr hev⟩, fun ⟨w, hw, hacc⟩ => ⟨w, hw, (hv w).mp hacc⟩⟩
    have hB : InCoNP B := by
      unfold InCoNP B
      let ver : PolyDetProg := PolyDetProg.tryElse (PolyDetProg.eq T.prog (.const [true])) (.const [false])
      refine ⟨⟨ver, T.cw, T.dw⟩, fun x => ?_⟩
      have hv : ∀ w, ver.eval (pairWord x w) = some [true] ↔ T.prog.eval (pairWord x w) = some [true] :=
        fun w => by
          simp only [ver, PolyDetProg.tryElse_eval, PolyDetProg.eq_eval, PolyDetProg.const_eval]
          cases T.prog.eval (pairWord x w) <;> simp
      change ¬¬f x [true] ↔ _
      rw [Classical.not_not, hT x [true]]
      exact ⟨fun ⟨w, hw, hev⟩ => ⟨w, hw, (hv w).mpr hev⟩, fun ⟨w, hw, hacc⟩ => ⟨w, hw, (hv w).mp hacc⟩⟩
    have hdisj : ∀ x, ¬(A x ∧ B x) := fun x ⟨hnf, hnt⟩ => by
      obtain ⟨y, hfy⟩ := hTot x
      rcases hBool x y hfy with rfl | rfl
      · exact hnf hfy
      · exact hnt hfy
    obtain ⟨S, hSNP, hSCoNP, hSA, hSB⟩ := hSep A B hA hB hdisj
    refine ⟨charFn S, charFn_inNPSVt_of_np_inter_conp hSNP hSCoNP,
      fun x => ⟨fun _ => hTot x, fun _ => charFn_isTotal S x⟩, fun x y hxy => ?_⟩
    rcases hxy with ⟨hSx, rfl⟩ | ⟨hnSx, rfl⟩
    · by_contra hnt; exact hSB x hnt hSx
    · by_contra hnf; exact hnSx (hSA x hnf)

/-- **Flagship Theorem 2B (Selman 1994 — Boolean `NPMV_t` Refinement into `PF_t` ↔ `P`-Separability):**
`NPMV_{t,bool} ⊆_c PF_t` if and only if every disjoint `co-NP` pair has a `P` separator. -/
theorem selman94_npmvtBool_refines_pft_iff_conp_psep :
    RefinesClass InNPMVtBool InPFt ↔ DisjCoNP_PSep := by
  constructor
  · intro href A B hA hB hdisj
    obtain ⟨g, hg, hgf⟩ := href (disjCoNP_pair_fn A B) (disjCoNP_pair_fn_inNPMVtBool hA hB hdisj)
    obtain ⟨hchar, hsepA, hsepB⟩ := sep_of_refines_pair_fn (inPF_singleValued hg.1) hg.2 hgf
    have hχ : InPFt (charFn (fun z => g z [true])) := by
      rcases hg.1 with ⟨P, hP⟩
      exact ⟨⟨P, fun x y => by rw [← hchar x y]; exact hP x y⟩, charFn_isTotal _⟩
    exact ⟨fun z => g z [true], (charFn_inPFt_iff _).mp hχ, hsepA, hsepB⟩
  · intro hPSep f hf
    have hSep : DisjCoNP_NPInterCoNPSep := fun A B hA hB hd => by
      obtain ⟨S, hSP, hSA, hSB⟩ := hPSep A B hA hB hd
      exact ⟨S, inP_subset_inNP hSP, inP_subset_inCoNP hSP, hSA, hSB⟩
    have hCol : ∀ L : Lang, InNP L ∧ InCoNP L → InP L := fun L ⟨hNP, hCoNP⟩ => by
      have hCoNot : InCoNP (fun x => ¬L x) := by
        unfold InCoNP; have hdn : (fun x => ¬¬L x) = L := funext fun x => propext Classical.not_not
        rw [hdn]; exact hNP
      obtain ⟨S, hSP, hSL, hSnL⟩ := hPSep L (fun x => ¬L x) hCoNP hCoNot (fun _ ⟨h1, h2⟩ => h2 h1)
      have hEq : S = L := funext fun x => propext ⟨fun hSx => Classical.byContradiction fun h => hSnL x h hSx, hSL x⟩
      rwa [← hEq]
    obtain ⟨g, hg, hgf⟩ := selman94_npmvtBool_refines_npsvt_iff_conp_sep.mpr hSep f hf
    exact ⟨g, (selman94_npsvt_eq_pft_iff_p_eq_np_inter_conp.mpr hCol g).mp hg, hgf⟩

/-- **Flagship Theorem 2C (Fixed-Length `NPMV_t` Extension):**
for every fixed bit-length `k`, `NPMV_{t,len k} ⊆_c NPSV_t` holds iff every disjoint `co-NP` pair
admits an `NP ∩ co-NP` separator. -/
theorem selman94_npmvtLen_refines_npsvt_iff_conp_sep :
    (∀ k : ℕ, RefinesClass (InNPMVtLen k) InNPSVt) ↔ DisjCoNP_NPInterCoNPSep := by
  constructor
  · intro hAll
    rw [← selman94_npmvtBool_refines_npsvt_iff_conp_sep]
    intro f ⟨hNPMVt, hBool⟩
    refine hAll 1 f ⟨hNPMVt, fun x y hfy => ?_⟩
    rcases hBool x y hfy with rfl | rfl <;> rfl
  · intro hSep k
    have hBoolRef := selman94_npmvtBool_refines_npsvt_iff_conp_sep.mpr hSep
    induction k with
    | zero =>
      intro f ⟨⟨_, hTot⟩, hLen⟩
      let g : MVFn := fun _ y => y = []
      refine ⟨g, inPFt_subset_inNPSVt ⟨⟨.const [], fun _ y => by simp [g, eq_comm]⟩, fun _ => ⟨[], rfl⟩⟩,
        fun x => ⟨fun _ => hTot x, fun _ => ⟨[], rfl⟩⟩, fun x y hgy => ?_⟩
      cases hgy
      obtain ⟨y0, hfy0⟩ := hTot x
      have hy0 : y0 = [] := List.eq_nil_of_length_eq_zero (hLen x y0 hfy0)
      subst hy0; exact hfy0
    | succ k ih =>
      intro f ⟨⟨⟨T, hT⟩, hTot⟩, hLen⟩
      -- Head-bit projection `fHead x [b] ↔ ∃ t, f x (b :: t)` lies in `InNPMVtBool`.
      let fHead : MVFn := fun x b => ∃ y, f x y ∧ b = headWord y
      have hfHead : InNPMVtBool fHead := by
        refine ⟨⟨⟨⟨PolyDetProg.head T.prog, T.cw, T.dw⟩, fun x b => ?_⟩, fun x => ?_⟩, fun x b hb => ?_⟩
        · constructor
          · rintro ⟨y, hfy, rfl⟩
            obtain ⟨w, hw, hev⟩ := (hT x y).mp hfy
            exact ⟨w, hw, by simp [hev]⟩
          · rintro ⟨w, hw, hev⟩
            simp only [PolyDetProg.head_eval] at hev
            cases htr : T.prog.eval (pairWord x w) with
            | none => rw [htr] at hev; cases hev
            | some y =>
              rw [htr] at hev; simp only [Option.map_some, Option.some.injEq] at hev
              exact ⟨y, (hT x y).mpr ⟨w, hw, htr⟩, hev.symm⟩
        · obtain ⟨y, hfy⟩ := hTot x; exact ⟨headWord y, y, hfy, rfl⟩
        · rcases hb with ⟨y, hfy, rfl⟩
          cases hy : y with
          | nil => have := hLen x y hfy; simp [hy] at this
          | cons b0 _ => cases b0 <;> simp [headWord]
      obtain ⟨gH, hgH, hrefH⟩ := hBoolRef fHead hfHead
      rcases hgH with ⟨⟨⟨TH, hTH⟩, hSVH⟩, hTotH⟩
      -- Tail sub-relation `fTail x t ↔ ∃ b, gH x [b] ∧ f x (b :: t)` lies in `InNPMVtLen k`.
      let fTail : MVFn := fun x t => ∃ b : Bool, gH x [b] ∧ f x (b :: t)
      have hfTail : InNPMVtLen k fTail := by
        let cw := 2 * TH.cw + T.cw + 2; let dw := max TH.dw T.dw
        let xP : PolyDetProg := PolyDetProg.fst .id
        let wP : PolyDetProg := PolyDetProg.snd .id
        let w1P : PolyDetProg := PolyDetProg.fst wP; let w2P : PolyDetProg := PolyDetProg.snd wP
        let runH : PolyDetProg := PolyDetProg.comp TH.prog (PolyDetProg.pair xP w1P)
        let runT : PolyDetProg := PolyDetProg.comp T.prog (PolyDetProg.pair xP w2P)
        let chkL : PolyDetProg :=
          PolyDetProg.andBool (PolyDetProg.leLen w1P (PolyDetProg.comp (PolyDetProg.polyUnary TH.cw TH.dw) xP))
            (PolyDetProg.leLen w2P (PolyDetProg.comp (PolyDetProg.polyUnary T.cw T.dw) xP))
        let chkEq : PolyDetProg :=
          PolyDetProg.tryElse (PolyDetProg.eq runH (PolyDetProg.head runT)) (.const [false])
        let chkNonEmpty : PolyDetProg :=
          PolyDetProg.tryElse (PolyDetProg.notBool (PolyDetProg.eq runT (.const []))) (.const [false])
        let progT : PolyDetProg :=
          PolyDetProg.cond (PolyDetProg.andBool chkL (PolyDetProg.andBool chkEq chkNonEmpty))
            (PolyDetProg.tail runT) .undef
        have hNPMV_tail : InNPMV fTail := by
          refine ⟨⟨progT, cw, dw⟩, fun x t => ?_⟩
          have hprog : ∀ w, progT.eval (pairWord x w) = some t ↔
              (fstWord w).length ≤ polyBound TH.cw TH.dw x.length ∧
              (sndWord w).length ≤ polyBound T.cw T.dw x.length ∧
              ∃ b : Bool, TH.prog.eval (pairWord x (fstWord w)) = some [b] ∧
                T.prog.eval (pairWord x (sndWord w)) = some (b :: t) := fun w => by
            classical
            have hce : chkEq.eval (pairWord x w) = some [decide (∃ u v,
                TH.prog.eval (pairWord x (fstWord w)) = some u ∧
                T.prog.eval (pairWord x (sndWord w)) = some v ∧ u = headWord v)] := by
              simp only [chkEq, runH, runT, xP, w1P, w2P, wP, PolyDetProg.tryElse_eval,
                PolyDetProg.eq_eval, PolyDetProg.head_eval, PolyDetProg.comp_eval, PolyDetProg.pair_eval,
                PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval, PolyDetProg.const_eval,
                Option.map_some, Option.bind_some, fstWord_pairWord, sndWord_pairWord]
              cases TH.prog.eval (pairWord x (fstWord w)) with
              | none => simp
              | some u =>
                cases T.prog.eval (pairWord x (sndWord w)) with
                | none => simp
                | some v => by_cases heq : u = headWord v <;> simp [heq]
            have hcne : chkNonEmpty.eval (pairWord x w) = some [decide (∃ v,
                T.prog.eval (pairWord x (sndWord w)) = some v ∧ v ≠ [])] := by
              simp only [chkNonEmpty, runT, xP, w2P, wP, PolyDetProg.tryElse_eval, PolyDetProg.notBool_eval,
                PolyDetProg.eq_eval, PolyDetProg.comp_eval, PolyDetProg.pair_eval, PolyDetProg.fst_eval,
                PolyDetProg.snd_eval, PolyDetProg.id_eval, PolyDetProg.const_eval, Option.map_some,
                Option.bind_some, fstWord_pairWord, sndWord_pairWord]
              cases T.prog.eval (pairWord x (sndWord w)) with
              | none => simp
              | some v => by_cases hnil : v = [] <;> simp [hnil]
            simp only [progT, PolyDetProg.cond_eval, PolyDetProg.andBool_eval, chkL, PolyDetProg.leLen_eval,
              PolyDetProg.comp_eval, PolyDetProg.polyUnary_eval, xP, w1P, w2P, wP, PolyDetProg.fst_eval,
              PolyDetProg.snd_eval, PolyDetProg.id_eval, Option.map_some, Option.bind_some,
              fstWord_pairWord, sndWord_pairWord, unaryOfNat_length, hce, hcne, PolyDetProg.tail_eval,
              PolyDetProg.undef_eval, runT, PolyDetProg.pair_eval]
            by_cases h1 : (fstWord w).length ≤ polyBound TH.cw TH.dw x.length
            · rw [decide_eq_true h1]
              by_cases h2 : (sndWord w).length ≤ polyBound T.cw T.dw x.length
              · rw [decide_eq_true h2]
                cases hTHw : TH.prog.eval (pairWord x (fstWord w)) with
                | none => simp [h1, h2]
                | some u =>
                  cases hTw : T.prog.eval (pairWord x (sndWord w)) with
                  | none => simp [h1, h2]
                  | some v =>
                    cases v with
                    | nil =>
                      have hne2 : ¬∃ v0, some ([] : Word) = some v0 ∧ v0 ≠ [] := by
                        rintro ⟨_, h, hn⟩; cases h; exact hn rfl
                      rw [decide_eq_false hne2]
                      by_cases hu : ∃ u0 v0, some u = some u0 ∧ some ([] : Word) = some v0 ∧ u0 = headWord v0
                      · rw [decide_eq_true hu]; simp [h1, h2]
                      · rw [decide_eq_false hu]; simp [h1, h2]
                    | cons b t' =>
                      by_cases hu : u = [b]
                      · subst hu
                        have he1 : ∃ u0 v0, some [b] = some u0 ∧ some (b :: t') = some v0 ∧ u0 = headWord v0 :=
                          ⟨[b], b :: t', rfl, rfl, rfl⟩
                        have he2 : ∃ v0, some (b :: t') = some v0 ∧ v0 ≠ [] := ⟨b :: t', rfl, by simp⟩
                        rw [decide_eq_true he1, decide_eq_true he2]
                        simp only [Option.map_some, Option.some.injEq, List.tail_cons, true_and, h1, h2]
                        constructor
                        · intro hte; subst hte; exact ⟨b, rfl, rfl⟩
                        · rintro ⟨b', hb', hcons⟩; cases hb'; cases hcons; rfl
                      · have hne1 : ¬∃ u0 v0, some u = some u0 ∧ some (b :: t') = some v0 ∧ u0 = headWord v0 := by
                          rintro ⟨u0, v0, h1', h2', h3'⟩; cases h1'; cases h2'; exact hu h3'
                        rw [decide_eq_false hne1]
                        simp only [reduceCtorEq, false_iff, not_and, not_exists]
                        intro _ _ b' hb' hcons; cases hb'; cases hcons; exact hu rfl
              · rw [decide_eq_false h2]; simp [h2]
            · rw [decide_eq_false h1]; simp [h1]
          constructor
          · rintro ⟨b, hgHb, hfbt⟩
            obtain ⟨w1, hw1, hev1⟩ := (hTH x [b]).mp hgHb
            obtain ⟨w2, hw2, hev2⟩ := (hT x (b :: t)).mp hfbt
            refine ⟨pairWord w1 w2, ?_, (hprog _).mpr ⟨by simpa using hw1, by simpa using hw2, b,
              by simpa using hev1, by simpa using hev2⟩⟩
            dsimp only; rw [pairWord_length]
            have h1' : polyBound TH.cw TH.dw x.length ≤ polyBound TH.cw dw x.length :=
              polyBound_mono le_rfl (le_max_left _ _) le_rfl
            have h2' : polyBound T.cw T.dw x.length ≤ polyBound T.cw dw x.length :=
              polyBound_mono le_rfl (le_max_right _ _) le_rfl
            have hpow : 1 ≤ (x.length + 1) ^ dw := Nat.one_le_pow _ _ (Nat.succ_pos _)
            unfold cw; unfold polyBound at hw1 hw2 h1' h2' ⊢
            have hdist : (2 * TH.cw + T.cw + 2) * (x.length + 1) ^ dw =
                2 * (TH.cw * (x.length + 1) ^ dw) + T.cw * (x.length + 1) ^ dw + 2 * (x.length + 1) ^ dw := by ring
            omega
          · rintro ⟨w, _, hev⟩
            rcases (hprog w).mp hev with ⟨hw1, hw2, b, hev1, hev2⟩
            exact ⟨b, (hTH x [b]).mpr ⟨fstWord w, hw1, hev1⟩, (hT x (b :: t)).mpr ⟨sndWord w, hw2, hev2⟩⟩
        refine ⟨⟨hNPMV_tail, fun x => ?_⟩, fun x t ⟨b, _, hfbt⟩ => by have := hLen x _ hfbt; simp at this; omega⟩
        obtain ⟨bh, hgbh⟩ := hTotH x
        rcases hrefH.2 x bh hgbh with ⟨y, hfy, rfl⟩
        cases y with
        | nil => have := hLen x [] hfy; simp at this
        | cons b t => exact ⟨t, b, by simpa [headWord] using hgbh, hfy⟩
      obtain ⟨gT, ⟨⟨⟨TT, hTT⟩, hSVT⟩, hTotT⟩, hrefT⟩ := ih fTail hfTail
      -- Combine `gH` and `gT` into `g x y ↔ ∃ b t, gH x [b] ∧ gT x t ∧ y = b :: t`.
      let g : MVFn := fun x y => ∃ b t, gH x [b] ∧ gT x t ∧ y = b :: t
      have hgNPMV : InNPMV g := by
        let cw := 2 * TH.cw + TT.cw + 2; let dw := max TH.dw TT.dw
        let xP : PolyDetProg := PolyDetProg.fst .id
        let wP : PolyDetProg := PolyDetProg.snd .id
        let w1P : PolyDetProg := PolyDetProg.fst wP; let w2P : PolyDetProg := PolyDetProg.snd wP
        let runH : PolyDetProg := PolyDetProg.comp TH.prog (PolyDetProg.pair xP w1P)
        let runT : PolyDetProg := PolyDetProg.comp TT.prog (PolyDetProg.pair xP w2P)
        let chkL : PolyDetProg :=
          PolyDetProg.andBool (PolyDetProg.leLen w1P (PolyDetProg.comp (PolyDetProg.polyUnary TH.cw TH.dw) xP))
            (PolyDetProg.leLen w2P (PolyDetProg.comp (PolyDetProg.polyUnary TT.cw TT.dw) xP))
        let chkLen1 : PolyDetProg := PolyDetProg.tryElse (PolyDetProg.eqLen runH (.const [true])) (.const [false])
        let progG : PolyDetProg :=
          PolyDetProg.cond (PolyDetProg.andBool chkL chkLen1) (PolyDetProg.append runH runT) .undef
        refine ⟨⟨progG, cw, dw⟩, fun x y => ?_⟩
        have hprog : ∀ w, progG.eval (pairWord x w) = some y ↔
            (fstWord w).length ≤ polyBound TH.cw TH.dw x.length ∧
            (sndWord w).length ≤ polyBound TT.cw TT.dw x.length ∧
            ∃ b t, TH.prog.eval (pairWord x (fstWord w)) = some [b] ∧
              TT.prog.eval (pairWord x (sndWord w)) = some t ∧ y = b :: t := fun w => by
          classical
          have hcl1 : chkLen1.eval (pairWord x w) =
              some [decide (∃ b, TH.prog.eval (pairWord x (fstWord w)) = some [b])] := by
            simp only [chkLen1, runH, xP, w1P, wP, PolyDetProg.tryElse_eval, PolyDetProg.eqLen_eval,
              PolyDetProg.comp_eval, PolyDetProg.pair_eval, PolyDetProg.fst_eval, PolyDetProg.snd_eval,
              PolyDetProg.id_eval, PolyDetProg.const_eval, Option.map_some, Option.bind_some,
              fstWord_pairWord, sndWord_pairWord]
            cases TH.prog.eval (pairWord x (fstWord w)) with
            | none => simp
            | some u =>
              cases u with
              | nil => simp
              | cons b rest => cases rest <;> simp
          simp only [progG, PolyDetProg.cond_eval, PolyDetProg.andBool_eval, chkL, PolyDetProg.leLen_eval,
            PolyDetProg.comp_eval, PolyDetProg.polyUnary_eval, PolyDetProg.append_eval, runH, runT,
            xP, w1P, w2P, wP, PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval,
            PolyDetProg.undef_eval, PolyDetProg.pair_eval, Option.map_some, Option.bind_some,
            fstWord_pairWord, sndWord_pairWord, unaryOfNat_length, hcl1]
          by_cases h1 : (fstWord w).length ≤ polyBound TH.cw TH.dw x.length
          · rw [decide_eq_true h1]
            by_cases h2 : (sndWord w).length ≤ polyBound TT.cw TT.dw x.length
            · rw [decide_eq_true h2]
              cases hH : TH.prog.eval (pairWord x (fstWord w)) with
              | none => simp [h1, h2]
              | some u =>
                cases u with
                | nil => simp [h1, h2]
                | cons b rest =>
                  cases rest with
                  | cons _ _ => simp [h1, h2]
                  | nil =>
                    have hex : ∃ b0, some [b] = some [b0] := ⟨b, rfl⟩
                    rw [decide_eq_true hex]
                    cases hTt : TT.prog.eval (pairWord x (sndWord w)) with
                    | none => simp [h1, h2]
                    | some t =>
                      simp only [Option.some.injEq, List.singleton_append, true_and, h1, h2]
                      constructor
                      · intro hy; subst hy; exact ⟨b, t, rfl, rfl, rfl⟩
                      · rintro ⟨b', t', hb', ht', rfl⟩; cases hb'; cases ht'; rfl
            · rw [decide_eq_false h2]; simp [h2]
          · rw [decide_eq_false h1]; simp [h1]
        constructor
        · rintro ⟨b, t, hgHb, hgTt, rfl⟩
          obtain ⟨w1, hw1, hev1⟩ := (hTH x [b]).mp hgHb
          obtain ⟨w2, hw2, hev2⟩ := (hTT x t).mp hgTt
          refine ⟨pairWord w1 w2, ?_, (hprog _).mpr ⟨by simpa using hw1, by simpa using hw2, b, t,
            by simpa using hev1, by simpa using hev2, rfl⟩⟩
          dsimp only; rw [pairWord_length]
          have h1' : polyBound TH.cw TH.dw x.length ≤ polyBound TH.cw dw x.length :=
            polyBound_mono le_rfl (le_max_left _ _) le_rfl
          have h2' : polyBound TT.cw TT.dw x.length ≤ polyBound TT.cw dw x.length :=
            polyBound_mono le_rfl (le_max_right _ _) le_rfl
          have hpow : 1 ≤ (x.length + 1) ^ dw := Nat.one_le_pow _ _ (Nat.succ_pos _)
          unfold cw; unfold polyBound at hw1 hw2 h1' h2' ⊢
          have hdist : (2 * TH.cw + TT.cw + 2) * (x.length + 1) ^ dw =
              2 * (TH.cw * (x.length + 1) ^ dw) + TT.cw * (x.length + 1) ^ dw + 2 * (x.length + 1) ^ dw := by ring
          omega
        · rintro ⟨w, _, hev⟩
          rcases (hprog w).mp hev with ⟨hw1, hw2, b, t, hev1, hev2, rfl⟩
          exact ⟨b, t, (hTH x [b]).mpr ⟨fstWord w, hw1, hev1⟩, (hTT x t).mpr ⟨sndWord w, hw2, hev2⟩, rfl⟩
      have hgSV : IsSingleValued g := fun x y₁ y₂ ⟨b₁, t₁, hH1, hT1, hy1⟩ ⟨b₂, t₂, hH2, hT2, hy2⟩ => by
        have hb : [b₁] = [b₂] := hSVH x [b₁] [b₂] hH1 hH2
        have ht : t₁ = t₂ := hSVT x t₁ t₂ hT1 hT2
        cases hb; subst ht; rw [hy1, hy2]
      have hgTot : IsTotal g := fun x => by
        obtain ⟨t, hgTt⟩ := hTotT x
        obtain ⟨b, hgHb, _⟩ := hrefT.2 x t hgTt
        exact ⟨b :: t, b, t, hgHb, hgTt, rfl⟩
      refine ⟨g, ⟨⟨hgNPMV, hgSV⟩, hgTot⟩, fun x => ⟨fun _ => hTot x, fun _ => hgTot x⟩, ?_⟩
      rintro x y ⟨b, t, hgHb, hgTt, rfl⟩
      obtain ⟨b', hgHb', hfb't⟩ := hrefT.2 x t hgTt
      have hb : [b] = [b'] := hSVH x [b] [b'] hgHb hgHb'
      cases hb; exact hfb't

/-- Full `NPMV_t ⊆_c NPSV_t` unconditionally implies global disjoint `co-NP` separability. -/
theorem selman94_npmvt_refines_npsvt_implies_conp_sep
    (href : RefinesClass InNPMVt InNPSVt) : DisjCoNP_NPInterCoNPSep :=
  selman94_npmvtBool_refines_npsvt_iff_conp_sep.mp (fun f hf => href f hf.1)

/-- Full `NPMV_t ⊆_c PF_t` unconditionally implies global disjoint `co-NP` `P`-separability. -/
theorem selman94_npmvt_refines_pft_implies_conp_psep
    (href : RefinesClass InNPMVt InPFt) : DisjCoNP_PSep :=
  selman94_npmvtBool_refines_pft_iff_conp_psep.mp (fun f hf => href f hf.1)

/-- Fixed-length injective padding of a word `y` (with `y.length ≤ L`) to exact length `2 * L + 2`. -/
def padWord (L : ℕ) (y : Word) : Word :=
  pairWord y (List.replicate (2 * (L - y.length)) false)

/-- Exact length of `padWord L y` when `y.length ≤ L`. -/
theorem padWord_length {L : ℕ} {y : Word} (hy : y.length ≤ L) :
    (padWord L y).length = 2 * L + 2 := by
  unfold padWord; simp [pairWord_length]; omega

/-- First projection recovers `y` from `padWord L y`. -/
@[simp] theorem fstWord_padWord (L : ℕ) (y : Word) : fstWord (padWord L y) = y := by
  simp [padWord]

private theorem foldBitsEval_cons_false (iter ctx acc : Word) :
    foldBitsEval (fun u => some (false :: fstWord (sndWord u))) iter ctx acc =
      some (List.replicate iter.length false ++ acc) := by
  induction iter generalizing acc with
  | nil => simp [foldBitsEval]
  | cons _ rest ih =>
    simp only [foldBitsEval, fstWord_pairWord, sndWord_pairWord, List.length_cons]
    rw [ih (false :: acc), List.replicate_succ', List.append_assoc]; rfl

private def mkPadWordProg (cy dy : ℕ) : PolyDetProg :=
  let zeroStep : PolyDetProg :=
    (PolyDetProg.cons false (PolyDetProg.fst (PolyDetProg.snd .id))).ofEq
      (fun u => some (false :: fstWord (sndWord u))) (fun _ => rfl)
  let zeroBody : PolyDetProg :=
    PolyDetProg.foldBits (.const []) zeroStep 1 1 (fun w pref _ _ acc hinit hsplit hfe => by
      simp only [PolyDetProg.const_eval, Option.some.injEq] at hinit; subst hinit
      have hfe' : foldBitsEval (fun u => some (false :: fstWord (sndWord u))) pref (sndWord w) [] = some acc := hfe
      rw [foldBitsEval_cons_false] at hfe'; cases hfe'
      have h1 : pref.length ≤ (fstWord w).length := by rw [hsplit]; simp
      have h2 := fstWord_length_le w
      have h3 : w.length ≤ polyBound 1 1 w.length := by have := linear_le_polyBound 1 0 w.length; simpa using this
      simp only [List.append_nil, List.length_replicate]; omega)
  let zerosOf : PolyDetProg :=
    (PolyDetProg.comp zeroBody (PolyDetProg.pair .id (.const []))).ofEq
      (fun u => some (List.replicate u.length false))
      (fun u => by
        simp only [PolyDetProg.comp_eval, PolyDetProg.pair_eval, PolyDetProg.id_eval,
          PolyDetProg.const_eval, Option.bind_some, zeroBody, PolyDetProg.foldBits_eval,
          sndWord_pairWord, fstWord_pairWord]
        change foldBitsEval (fun v => some (false :: fstWord (sndWord v))) u [] [] = _
        rw [foldBitsEval_cons_false]; simp)
  let tailStep : PolyDetProg :=
    (PolyDetProg.tail (PolyDetProg.fst (PolyDetProg.snd .id))).ofEq
      (fun u => some (fstWord (sndWord u)).tail) (fun _ => rfl)
  let dropBody : PolyDetProg :=
    PolyDetProg.foldBits .id tailStep 1 1 (fun w pref _ _ acc hinit _ hfe => by
      simp only [PolyDetProg.id_eval, Option.some.injEq] at hinit; subst hinit
      have hfe' : foldBitsEval (fun u => some (fstWord (sndWord u)).tail) pref (sndWord w) (sndWord w) = some acc := hfe
      rw [foldBitsEval_tail] at hfe'; cases hfe'
      have h1 : ((sndWord w).drop pref.length).length ≤ (sndWord w).length := by simp
      have h2 := sndWord_length_le w
      have h3 : w.length ≤ polyBound 1 1 w.length := by have := linear_le_polyBound 1 0 w.length; simpa using this
      omega)
  let xP : PolyDetProg := PolyDetProg.fst .id
  let yP : PolyDetProg := PolyDetProg.snd .id
  let zerosL : PolyDetProg := PolyDetProg.comp zerosOf (PolyDetProg.comp (PolyDetProg.polyUnary cy dy) xP)
  let halfPad : PolyDetProg := PolyDetProg.comp dropBody (PolyDetProg.pair yP zerosL)
  (PolyDetProg.pair yP (PolyDetProg.append halfPad halfPad)).ofEq
    (fun w => some (padWord (polyBound cy dy (fstWord w).length) (sndWord w)))
    (fun w => by
      simp only [PolyDetProg.pair_eval, PolyDetProg.append_eval, halfPad, zerosL, xP, yP,
        PolyDetProg.comp_eval, PolyDetProg.polyUnary_eval, PolyDetProg.fst_eval, PolyDetProg.snd_eval,
        PolyDetProg.id_eval, Option.map_some, Option.bind_some, zerosOf, PolyDetProg.ofEq_eval,
        unaryOfNat_length, dropBody, PolyDetProg.foldBits_eval, sndWord_pairWord, fstWord_pairWord]
      have hdrop : foldBitsEval tailStep.eval (sndWord w)
          (List.replicate (polyBound cy dy (fstWord w).length) false)
          (List.replicate (polyBound cy dy (fstWord w).length) false) =
          some (List.replicate (polyBound cy dy (fstWord w).length - (sndWord w).length) false) := by
        change foldBitsEval (fun u => some (fstWord (sndWord u)).tail) (sndWord w) _ _ = _
        rw [foldBitsEval_tail, List.drop_replicate]
      rw [hdrop]
      simp only [Option.some.injEq, padWord]
      congr 1; rw [← List.replicate_add]; congr 1; omega)

/-- **Flagship Theorem 2D (Full `NPMV_t ⊆_c NPSV_t` from `NP`-Promise-Disjoint `co-NP` Separation):**
if every pair of `co-NP` languages disjoint on an `NP` promise domain admits an `NP ∩ co-NP`
separator on the promise, then full polynomial-length `NPMV_t ⊆_c NPSV_t` holds via fixed-length
padded bit-by-bit prefix extension. -/
theorem selman94_npmvt_refines_npsvt_of_promise_conp_sep
    (hProm : PromiseDisjCoNP_NPInterCoNPSep) : RefinesClass InNPMVt InNPSVt := by
  intro f ⟨hf, hTot⟩
  obtain ⟨_, cy, dy, hLen⟩ := (inNPMV_iff_graph_inNP_and_polyLen f).mp hf
  rcases hf with ⟨T, hT⟩
  let L : Word → ℕ := fun x => polyBound cy dy x.length
  let fPad : MVFn := fun x z => ∃ y, f x y ∧ z = padWord (L x) y
  let padProg : PolyDetProg := mkPadWordProg cy dy
  -- Helper: `prefPadLang b` checks whether `∃ z, fPad x z ∧ (u ++ b) <+: z` is in `InNP`.
  have hPrefNP : ∀ (suf : Word),
      InNP (fun w => ∃ z, fPad (fstWord w) z ∧ sndWord w ++ suf <+: z) := by
    intro suf
    let xP : PolyDetProg := PolyDetProg.fst (PolyDetProg.fst .id)
    let uP : PolyDetProg := PolyDetProg.snd (PolyDetProg.fst .id)
    let vP : PolyDetProg := PolyDetProg.snd .id
    let runT : PolyDetProg := PolyDetProg.comp T.prog (PolyDetProg.pair xP vP)
    let zP : PolyDetProg := PolyDetProg.comp padProg (PolyDetProg.pair xP runT)
    let chkV : PolyDetProg := PolyDetProg.leLen vP (PolyDetProg.comp (PolyDetProg.polyUnary T.cw T.dw) xP)
    let chkP : PolyDetProg :=
      PolyDetProg.tryElse (PolyDetProg.isPrefix (PolyDetProg.append uP (.const suf)) zP) (.const [false])
    let ver : PolyDetProg := PolyDetProg.andBool chkV chkP
    refine ⟨⟨ver, T.cw, T.dw⟩, fun w => ?_⟩
    have hv : ∀ v, ver.eval (pairWord w v) = some [true] ↔
        v.length ≤ polyBound T.cw T.dw (fstWord w).length ∧
        ∃ y, T.prog.eval (pairWord (fstWord w) v) = some y ∧
          sndWord w ++ suf <+: padWord (L (fstWord w)) y := fun v => by
      have hcp : chkP.eval (pairWord w v) = some [decide (∃ y,
          T.prog.eval (pairWord (fstWord w) v) = some y ∧
          sndWord w ++ suf <+: padWord (L (fstWord w)) y)] := by
        simp only [chkP, zP, runT, xP, uP, vP, PolyDetProg.tryElse_eval, PolyDetProg.isPrefix_eval,
          PolyDetProg.append_eval, PolyDetProg.comp_eval, PolyDetProg.pair_eval, PolyDetProg.fst_eval,
          PolyDetProg.snd_eval, PolyDetProg.id_eval, PolyDetProg.const_eval, Option.map_some,
          Option.bind_some, fstWord_pairWord, sndWord_pairWord]
        cases T.prog.eval (pairWord (fstWord w) v) with
        | none => simp
        | some y =>
          have hpad : padProg.eval (pairWord (fstWord w) y) = some (padWord (L (fstWord w)) y) := by
            simp [padProg, mkPadWordProg, L]
          simp [hpad]
      simp only [ver, PolyDetProg.andBool_eval, chkV, PolyDetProg.leLen_eval, PolyDetProg.comp_eval,
        PolyDetProg.polyUnary_eval, xP, vP, PolyDetProg.fst_eval, PolyDetProg.snd_eval,
        PolyDetProg.id_eval, Option.map_some, Option.bind_some, fstWord_pairWord, sndWord_pairWord,
        unaryOfNat_length, hcp]
      by_cases hl : v.length ≤ polyBound T.cw T.dw (fstWord w).length
      · rw [decide_eq_true hl]
        by_cases hy : ∃ y, T.prog.eval (pairWord (fstWord w) v) = some y ∧
            sndWord w ++ suf <+: padWord (L (fstWord w)) y
        · rw [decide_eq_true hy]; exact ⟨fun _ => ⟨hl, hy⟩, fun _ => rfl⟩
        · rw [decide_eq_false hy]; simp [hy]
      · rw [decide_eq_false hl]; simp [hl]
    constructor
    · rintro ⟨_, ⟨y, hfy, rfl⟩, hpre⟩
      obtain ⟨v, hvLen, hev⟩ := (hT (fstWord w) y).mp hfy
      exact ⟨v, le_trans hvLen (polyBound_mono_n T.cw T.dw (fstWord_length_le w)),
        (hv v).mpr ⟨hvLen, y, hev, hpre⟩⟩
    · rintro ⟨v, _, hacc⟩
      rcases (hv v).mp hacc with ⟨hvLen, y, hev, hpre⟩
      exact ⟨padWord (L (fstWord w)) y, ⟨y, (hT (fstWord w) y).mpr ⟨v, hvLen, hev⟩, rfl⟩, hpre⟩
  -- Promise `Q`: valid proper prefix of some `z ∈ fPad x`.
  let Q : Lang := fun w =>
    (sndWord w).length < 2 * L (fstWord w) + 2 ∧ ∃ z, fPad (fstWord w) z ∧ sndWord w <+: z
  let A : Lang := fun w => ¬∃ z, fPad (fstWord w) z ∧ sndWord w ++ [false] <+: z
  let B : Lang := fun w => ¬∃ z, fPad (fstWord w) z ∧ sndWord w ++ [true] <+: z
  have hQ : InNP Q := by
    obtain ⟨Vpre, hVpre⟩ := hPrefNP []
    let xP : PolyDetProg := PolyDetProg.fst (PolyDetProg.fst .id)
    let uP : PolyDetProg := PolyDetProg.snd (PolyDetProg.fst .id)
    let boundP : PolyDetProg :=
      PolyDetProg.cons true (PolyDetProg.append
        (PolyDetProg.comp (PolyDetProg.polyUnary cy dy) xP)
        (PolyDetProg.comp (PolyDetProg.polyUnary cy dy) xP))
    let chkLt : PolyDetProg := PolyDetProg.leLen uP boundP
    let eqV : PolyDetProg := PolyDetProg.tryElse (PolyDetProg.eq Vpre.prog (.const [true])) (.const [false])
    let verQ : PolyDetProg := PolyDetProg.andBool chkLt eqV
    refine ⟨⟨verQ, Vpre.cw, Vpre.dw⟩, fun w => ?_⟩
    have hv2 : ∀ v, verQ.eval (pairWord w v) = some [true] ↔
        (sndWord w).length < 2 * L (fstWord w) + 2 ∧ Vpre.prog.eval (pairWord w v) = some [true] := fun v => by
      have heqV : eqV.eval (pairWord w v) = some [decide (Vpre.prog.eval (pairWord w v) = some [true])] := by
        simp only [eqV, PolyDetProg.tryElse_eval, PolyDetProg.eq_eval, PolyDetProg.const_eval]
        cases Vpre.prog.eval (pairWord w v) <;> simp
      simp only [verQ, PolyDetProg.andBool_eval, chkLt, boundP, PolyDetProg.leLen_eval,
        PolyDetProg.cons_eval, PolyDetProg.append_eval, PolyDetProg.comp_eval, PolyDetProg.polyUnary_eval,
        xP, uP, PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval, Option.map_some,
        Option.bind_some, fstWord_pairWord, List.length_cons, List.length_append,
        unaryOfNat_length, heqV]
      have hle : (sndWord w).length ≤ polyBound cy dy (fstWord w).length + polyBound cy dy (fstWord w).length + 1 ↔
          (sndWord w).length < 2 * L (fstWord w) + 2 := by dsimp only [L]; omega
      by_cases hl : (sndWord w).length ≤ polyBound cy dy (fstWord w).length + polyBound cy dy (fstWord w).length + 1
      · rw [decide_eq_true hl]
        by_cases hvp : Vpre.prog.eval (pairWord w v) = some [true]
        · rw [decide_eq_true hvp]; exact ⟨fun _ => ⟨hle.mp hl, hvp⟩, fun _ => rfl⟩
        · rw [decide_eq_false hvp]; simp [hvp]
      · rw [decide_eq_false hl]; simp [hle.not.mp hl]
    constructor
    · rintro ⟨hlt, hpre⟩
      obtain ⟨v, hvLen, hacc⟩ := (hVpre w).mp (by simpa using hpre)
      exact ⟨v, hvLen, (hv2 v).mpr ⟨hlt, hacc⟩⟩
    · rintro ⟨v, hvLen, hacc⟩
      rcases (hv2 v).mp hacc with ⟨hlt, hvp⟩
      exact ⟨hlt, by simpa using (hVpre w).mpr ⟨v, hvLen, hvp⟩⟩
  have hA : InCoNP A := by
    unfold InCoNP A
    have hdn : (fun w => ¬¬∃ z, fPad (fstWord w) z ∧ sndWord w ++ [false] <+: z) =
        (fun w => ∃ z, fPad (fstWord w) z ∧ sndWord w ++ [false] <+: z) :=
      funext fun _ => propext Classical.not_not
    rw [hdn]; exact hPrefNP [false]
  have hB : InCoNP B := by
    unfold InCoNP B
    have hdn : (fun w => ¬¬∃ z, fPad (fstWord w) z ∧ sndWord w ++ [true] <+: z) =
        (fun w => ∃ z, fPad (fstWord w) z ∧ sndWord w ++ [true] <+: z) :=
      funext fun _ => propext Classical.not_not
    rw [hdn]; exact hPrefNP [true]
  have hdisj : ∀ w, Q w → ¬(A w ∧ B w) := by
    rintro w ⟨hlt, z, ⟨y, hfy, rfl⟩, ⟨t, ht⟩⟩ ⟨hAw, hBw⟩
    have hzLen : (padWord (L (fstWord w)) y).length = 2 * L (fstWord w) + 2 :=
      padWord_length (hLen (fstWord w) y hfy)
    cases t with
    | nil => have := congrArg List.length ht; simp [hzLen] at this; omega
    | cons b t' =>
      cases b with
      | false => exact hAw ⟨padWord (L (fstWord w)) y, ⟨y, hfy, rfl⟩, t', by simpa [List.append_assoc] using ht⟩
      | true => exact hBw ⟨padWord (L (fstWord w)) y, ⟨y, hfy, rfl⟩, t', by simpa [List.append_assoc] using ht⟩
  obtain ⟨S, hSNP, hSCoNP, hSA, hSB⟩ := hProm Q A B hQ hA hB hdisj
  obtain ⟨OS, hOS⟩ := exists_oracle_for S
  -- Query `OS (pairWord x hist)` at each step for `2 * L x + 2` steps, then output `fstWord hist`!
  let nextQ : PolyDetProg :=
    PolyDetProg.cond
      (PolyDetProg.leLen (PolyDetProg.snd .id)
        (PolyDetProg.cons true (PolyDetProg.append
          (PolyDetProg.comp (PolyDetProg.polyUnary cy dy) (PolyDetProg.fst .id))
          (PolyDetProg.comp (PolyDetProg.polyUnary cy dy) (PolyDetProg.fst .id)))))
      .id .undef
  let finP : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd .id)
  let M : OracleFnProg := ⟨nextQ, finP⟩
  let qC := 2 * cy + 4
  let g : MVFn := fun x y => M.run OS x (polyBound qC dy x.length) = some y
  have hgOracle : InPForacle OS g := ⟨M, qC, dy, fun _ _ => Iff.rfl⟩
  have hgNPSV : InNPSV g := inPForacle_subset_inNPSV_of_oracle_np_inter_conp hSNP hSCoNP hOS hgOracle
  have hvalid : ∀ (x : Word) (rem : ℕ) (hist : Word),
      hist.length ≤ 2 * L x + 2 → (2 * L x + 2) - hist.length ≤ rem →
      (∃ z, fPad x z ∧ hist <+: z) →
      ∃ y, f x y ∧ runAdaptiveAux M OS x hist rem = some y := by
    intro x rem
    induction rem with
    | zero =>
      intro hist hle h0 ⟨z, ⟨y, hfy, hz⟩, ⟨t, ht⟩⟩
      subst hz
      have hzLen : (padWord (L x) y).length = 2 * L x + 2 := padWord_length (hLen x y hfy)
      have ht0 : t = [] :=
        List.eq_nil_of_length_eq_zero (by have := congrArg List.length ht; simp [hzLen] at this; omega)
      subst ht0; simp at ht; subst ht
      exact ⟨y, hfy, by simp [runAdaptiveAux, M, finP]⟩
    | succ r ih =>
      intro hist hle hrem hpre
      by_cases hfull : hist.length = 2 * L x + 2
      · obtain ⟨z, ⟨y, hfy, hz⟩, ⟨t, ht⟩⟩ := hpre
        subst hz
        have hzLen : (padWord (L x) y).length = 2 * L x + 2 := padWord_length (hLen x y hfy)
        have ht0 : t = [] :=
          List.eq_nil_of_length_eq_zero (by have := congrArg List.length ht; simp [hzLen] at this; omega)
        subst ht0; simp at ht; subst ht
        have hnq : M.nextQuery.eval (pairWord x (padWord (L x) y)) = none := by
          simp only [M, nextQ, PolyDetProg.cond_eval, PolyDetProg.leLen_eval, PolyDetProg.cons_eval,
            PolyDetProg.append_eval, PolyDetProg.comp_eval, PolyDetProg.polyUnary_eval,
            PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval, PolyDetProg.undef_eval,
            Option.map_some, Option.bind_some, fstWord_pairWord, sndWord_pairWord, List.length_cons,
            List.length_append, unaryOfNat_length, hzLen]
          have hnot : ¬(2 * L x + 2 ≤ polyBound cy dy x.length + polyBound cy dy x.length + 1) := by
            dsimp only [L]; omega
          rw [decide_eq_false hnot]
        exact ⟨y, hfy, by rw [runAdaptiveAux, hnq]; simp [M, finP]⟩
      · have hlt : hist.length < 2 * L x + 2 := by omega
        have hnq : M.nextQuery.eval (pairWord x hist) = some (pairWord x hist) := by
          simp only [M, nextQ, PolyDetProg.cond_eval, PolyDetProg.leLen_eval, PolyDetProg.cons_eval,
            PolyDetProg.append_eval, PolyDetProg.comp_eval, PolyDetProg.polyUnary_eval,
            PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval, Option.map_some,
            Option.bind_some, fstWord_pairWord, sndWord_pairWord, List.length_cons,
            List.length_append, unaryOfNat_length]
          have hok : hist.length ≤ polyBound cy dy x.length + polyBound cy dy x.length + 1 := by
            dsimp only [L] at hlt; omega
          rw [decide_eq_true hok]
        have hQw : Q (pairWord x hist) := ⟨by simpa using hlt, by simpa using hpre⟩
        have hnextPre : ∃ z, fPad x z ∧ hist ++ [OS (pairWord x hist)] <+: z := by
          cases hbit : OS (pairWord x hist) with
          | true =>
            have hS : S (pairWord x hist) := (hOS _).mp hbit
            by_contra hno
            exact hSB (pairWord x hist) hQw (by simpa [B] using hno) hS
          | false =>
            have hnS : ¬S (pairWord x hist) := fun hS => by have := (hOS _).mpr hS; rw [hbit] at this; cases this
            by_contra hno
            exact hnS (hSA (pairWord x hist) hQw (by simpa [A] using hno))
        obtain ⟨y, hfy, hrun⟩ := ih (hist ++ [OS (pairWord x hist)]) (by simp; omega) (by simp; omega) hnextPre
        exact ⟨y, hfy, by simp [runAdaptiveAux, hnq, hrun]⟩
  have hRefAll : ∀ x, ∃ y, f x y ∧ g x y := fun x => by
    obtain ⟨y0, hfy0⟩ := hTot x
    have hqge : 2 * L x + 2 ≤ polyBound qC dy x.length := by
      have hpow : 1 ≤ (x.length + 1) ^ dy := Nat.one_le_pow _ _ (Nat.succ_pos _)
      unfold L qC polyBound
      have : (2 * cy + 4) * (x.length + 1) ^ dy = 2 * (cy * (x.length + 1) ^ dy) + 4 * (x.length + 1) ^ dy := by ring
      omega
    exact hvalid x (polyBound qC dy x.length) [] (by simp) (by simp; omega)
      ⟨padWord (L x) y0, ⟨y0, hfy0, rfl⟩, List.nil_prefix⟩
  refine ⟨g, ⟨hgNPSV, fun x => let ⟨y, _, hgy⟩ := hRefAll x; ⟨y, hgy⟩⟩,
    fun x => ⟨fun _ => hTot x, fun _ => let ⟨y, _, hgy⟩ := hRefAll x; ⟨y, hgy⟩⟩, fun x y hgy => ?_⟩
  obtain ⟨yStar, hfyStar, hgyStar⟩ := hRefAll x
  rw [hgNPSV.2 x y yStar hgy hgyStar]; exact hfyStar

/-- **Flagship Theorem 2E (Full `NPMV_t ⊆_c PF_t` from `NP`-Promise-Disjoint `co-NP` `P`-Separation):**
if every pair of `co-NP` languages disjoint on an `NP` promise domain admits a `P` separator on the
promise, then full polynomial-length `NPMV_t ⊆_c PF_t` holds. -/
theorem selman94_npmvt_refines_pft_of_promise_conp_psep
    (hProm : PromiseDisjCoNP_PSep) : RefinesClass InNPMVt InPFt := by
  have hPromNP : PromiseDisjCoNP_NPInterCoNPSep := fun Q A B hQ hA hB hd => by
    obtain ⟨S, hSP, hSA, hSB⟩ := hProm Q A B hQ hA hB hd
    exact ⟨S, inP_subset_inNP hSP, inP_subset_inCoNP hSP, hSA, hSB⟩
  have hCol : ∀ L : Lang, InNP L ∧ InCoNP L → InP L := fun L ⟨hNP, hCoNP⟩ => by
    have hTrueNP : InNP (fun _ => True) :=
      ⟨⟨.const [true], 0, 0⟩, fun _ => ⟨fun _ => ⟨[], by simp [polyBound], rfl⟩, fun _ => trivial⟩⟩
    have hCoNot : InCoNP (fun x => ¬L x) := by
      unfold InCoNP; have hdn : (fun x => ¬¬L x) = L := funext fun x => propext Classical.not_not
      rw [hdn]; exact hNP
    obtain ⟨S, hSP, hSL, hSnL⟩ := hProm (fun _ => True) L (fun x => ¬L x) hTrueNP hCoNP hCoNot
      (fun _ _ ⟨h1, h2⟩ => h2 h1)
    have hEq : S = L := funext fun x =>
      propext ⟨fun hSx => Classical.byContradiction fun h => hSnL x trivial h hSx, hSL x trivial⟩
    rwa [← hEq]
  exact selman94_npmvt_refines_pft_iff.mpr
    ⟨selman94_npmvt_refines_npsvt_of_promise_conp_sep hPromNP, hCol⟩

end PNP.Selman94CollapseAndSeparabilityCore
