/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Sch82RecPresentableClassesCore

/-!
# Schöning (1982): Uniform Diagonalization, Ladner Corollaries, and Dense Intermediate Degrees

This module formalizes the central theorems of:

> Uwe Schöning,
> *"A uniform approach to obtain diagonal sets in complexity classes"*,
> *Theoretical Computer Science* **18**(1):95–103 (April 1982),
> `doi:10.1016/0304-3975(82)90114-1`.

This standalone clocked `WordProg` formalization complements `cslib-frontier`'s
`Classes/{RecursivelyPresentable,UniformDiagonalization,Ladner}.lean` by proving the entire
uniform diagonalization engine, countable effective unions, Ladner's theorem, `NP ≠ coNP`
separations, unconditional `EXP \ (P ∪ EXP-complete)` intermediate sets, and strict infinite
degree density chains inside the single concrete step-counted `WordProg` machine model.

## Main Contents

1. **Class Unions, Canonical Complete Languages, Unconditional `P ≠ EXP`, and `HardIn` (`Section 1`):**
   - `classUnion_recPresentable`, `countableUnion_recPresentable` (and finite-variation closure).
   - Canonical `NP`-complete `npCompleteLang` (`IsNPComplete npCompleteLang`), canonical
     `EXP`-complete `expCompleteLang` (`IsEXPComplete expCompleteLang`), and unconditional
     diagonal separation `expDiagLang ∈ InEXP \ InP` (`exp_ne_p`).
   - Schöning prefix-checking recursive presentability and finite-variation closure for
     `HardIn 𝒞 A := {L ∈ 𝒞 | A ≤_m^p L}` and `HardJoinIn 𝒞 B A := {L ∈ 𝒞 | B ≤_m^p L ⊕ A}`.
2. **Flagship Theorem 1 — Schöning's Uniform Diagonalization Theorem (`Section 2`):**
   - Exact stage-interval invariant for the self-clocked lookback indicator `sch82GapLang ∈ InP`
     showing every stage `s` occupies a nonempty interval `[stageStart s, stageStart (s + 1))`
     containing a witness string separating `D` from the `(s / 2)`-th language of `𝒞_{s % 2}`.
   - Proves `sch82_uniform_diagonalization`: `D ∉ 𝒞₁ ∪ 𝒞₂`, `D ≤_m^p A₁ ⊕ A₂`, and closure
     transfers (`InP A₁ → InNP A₂ → InNP D`, `InNP A₁ → InP A₂ → InNP D`, `InEXP` closure).
3. **Flagship Theorem 2 — Countable Effective Unions & Ladner / `EXP` Corollaries (`Section 3`):**
   - `sch82_countable_union_diagonalization` over effective sequences `{𝒞_{1,k}}, {𝒞_{2,k}}`.
   - `sch82_p_neq_np_intermediate`: `P ≠ NP → ∃ D ∈ InNP, D ∉ InP ∧ ¬ (npCompleteLang ≤_m^p D)`.
   - `sch82_np_neq_conp_separation`: `NP ≠ coNP → ∃ D ∈ InNP, D ∉ InP ∧ D ∉ InCoNP`.
   - `sch82_unconditional_exp_intermediate`: unconditional
     `∃ D ∈ InEXP, D ∉ InP ∧ ¬ (expCompleteLang ≤_m^p D)`.
4. **Flagship Theorem 3 — Ladner's Density Theorem & Infinite Strict Chains (`Section 4`):**
   - `sch82_density_step`: `A <_m^p B → ∃ D, A <_m^p D <_m^p B` preserving `InNP` and `InEXP`.
   - `sch82_dense_intermediate_degrees`: infinite strictly ascending degree chain inside
     `InNP \ (InP ∪ NPC)` (under `P ≠ NP`) and inside `InEXP \ (InP ∪ EXP-complete)`
     (unconditionally).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.Sch82

/-! ## Section 1: Class Unions, Canonical Complete Sets, `P ≠ EXP`, and `HardIn` Presentability -/

/-- Every effective countable union of recursively presentable classes is recursively presentable
via `WordTrans.reIndexPairT`. -/
theorem countableUnion_recPresentable {F : ℕ → LangClass} (hF : EffectiveRecPresentableSeq F) :
    RecPresentable (CountableUnion F) := by
  obtain ⟨u, enumSeq, htot, hmem, hsurj⟩ := hF
  let enum : ℕ → Lang := fun m => let (k, i) := Nat.unpair m; enumSeq k i
  refine ⟨.precompTrans .reIndexPairT u, enum, fun m x => ?_,
    fun m => ⟨(Nat.unpair m).1, hmem _ _⟩, fun L ⟨k, hk⟩ => ?_⟩
  · let k := (Nat.unpair m).1; let i := (Nat.unpair m).2
    obtain ⟨f, hf⟩ := htot k i x
    have hre : (evalTrans .reIndexPairT (pairWord (unary m) x)
        (2 * k + 2 * i + (pairWord (unary m) x).length + 5)).1 =
        some (pairWord (unary k) (pairWord (unary i) x)) := by
      rw [evalTrans_eq]; simp [evalTransStep, unpairWord_pairWord, unary_length, k, i]
    exact ⟨2 * k + 2 * i + (pairWord (unary m) x).length + 5 + f + 1,
      evalWP_precompTrans hre (by simpa [enum, k, i] using hf) (le_refl _)⟩
  · obtain ⟨i, hi⟩ := hsurj k L hk
    exact ⟨Nat.pair k i, fun x => by simp [enum, hi x]⟩

/-- Countable unions preserve closure under finite variations. -/
theorem countableUnion_closedUnderFiniteVar {F : ℕ → LangClass}
    (hF : ∀ k : ℕ, ClosedUnderFiniteVar (F k)) : ClosedUnderFiniteVar (CountableUnion F) := by
  intro L₁ L₂ hdiff
  exact ⟨fun ⟨k, hk⟩ => ⟨k, (hF k L₁ L₂ hdiff).mp hk⟩,
         fun ⟨k, hk⟩ => ⟨k, (hF k L₁ L₂ hdiff).mpr hk⟩⟩

/-- Binary union of two classes closed under finite variations is closed under finite variations. -/
theorem classUnion_closedUnderFiniteVar {𝒞₁ 𝒞₂ : LangClass}
    (h₁ : ClosedUnderFiniteVar 𝒞₁) (h₂ : ClosedUnderFiniteVar 𝒞₂) :
    ClosedUnderFiniteVar (ClassUnion 𝒞₁ 𝒞₂) := fun L₁ L₂ hdiff =>
  or_congr (h₁ L₁ L₂ hdiff) (h₂ L₁ L₂ hdiff)

/-- Binary union of two recursively presentable classes is recursively presentable. -/
theorem classUnion_recPresentable {𝒞₁ 𝒞₂ : LangClass}
    (h₁ : RecPresentable 𝒞₁) (h₂ : RecPresentable 𝒞₂) :
    RecPresentable (ClassUnion 𝒞₁ 𝒞₂) := by
  obtain ⟨u₁, e₁, ht₁, hm₁, hs₁⟩ := h₁
  obtain ⟨u₂, e₂, ht₂, hm₂, hs₂⟩ := h₂
  let isKZero : WordProg := .precompTrans .projLeftT isEmptyProg
  let uU : WordProg := .precompTrans .reIndexPairT
    (.iteP isKZero (.precompTrans .projRightT u₁) (.precompTrans .projRightT u₂))
  let enum : ℕ → Lang := fun m => let (k, i) := Nat.unpair m; if k = 0 then e₁ i else e₂ i
  refine ⟨uU, enum, fun m x => ?_, fun m => ?_, fun L hL => ?_⟩
  · let k := (Nat.unpair m).1; let i := (Nat.unpair m).2
    let wPair := pairWord (unary k) (pairWord (unary i) x)
    have hre : (evalTrans .reIndexPairT (pairWord (unary m) x)
        (2 * k + 2 * i + (pairWord (unary m) x).length + 5)).1 = some wPair := by
      rw [evalTrans_eq]; simp [evalTransStep, unpairWord_pairWord, unary_length, wPair, k, i]
    have hpl : (evalTrans .projLeftT wPair (wPair.length + 1)).1 = some (unary k) := by
      rw [evalTrans_eq]; simp [evalTransStep, wPair]
    have hcond := evalWP_precompTrans hpl (evalWP_isEmptyProg (unary k) (le_refl _)) (le_refl _)
    have hpr : (evalTrans .projRightT wPair (wPair.length + 1)).1 = some (pairWord (unary i) x) := by
      rw [evalTrans_eq]; simp [evalTransStep, wPair]
    by_cases hk0 : k = 0
    · obtain ⟨f, hf⟩ := ht₁ i x
      have hbr := evalWP_precompTrans hpr hf (le_refl _)
      have hite := evalWP_iteP (by simpa [hk0, unary] using hcond)
        (by simpa using hbr : (evalWP (if true then .precompTrans .projRightT u₁
          else .precompTrans .projRightT u₂) wPair _).1 = some (e₁ i x)) (le_refl _)
      exact ⟨_, evalWP_precompTrans hre (by simpa [enum, k, i, hk0] using hite) (le_refl _)⟩
    · obtain ⟨f, hf⟩ := ht₂ i x
      have hbr := evalWP_precompTrans hpr hf (le_refl _)
      have hne : unary k ≠ [] := by intro heq; have := congrArg List.length heq; simp at this; omega
      have hite := evalWP_iteP (by simpa [hne] using hcond)
        (by simpa using hbr : (evalWP (if false then .precompTrans .projRightT u₁
          else .precompTrans .projRightT u₂) wPair _).1 = some (e₂ i x)) (le_refl _)
      exact ⟨_, evalWP_precompTrans hre (by simpa [enum, k, i, hk0] using hite) (le_refl _)⟩
  · dsimp only [enum]; split_ifs
    · exact Or.inl (hm₁ _)
    · exact Or.inr (hm₂ _)
  · rcases hL with hL₁ | hL₂
    · obtain ⟨i, hi⟩ := hs₁ L hL₁; exact ⟨Nat.pair 0 i, fun x => by simp [enum, hi x]⟩
    · obtain ⟨i, hi⟩ := hs₂ L hL₂; exact ⟨Nat.pair 1 i, fun x => by simp [enum, hi x]⟩

/-- Canonical bounded-halting `NP`-complete language:
accepts `x = ⟨eW, ⟨u, mW⟩⟩` iff `∃ w, |w| ≤ |mW|` with `decodeProg |eW|` accepting `(u, w)` in `≤ |mW|` steps. -/
def npCompleteLang (x : Word) : Bool :=
  let (eW, rest) := unpairWord x
  let (u, mW) := unpairWord rest
  let m := mW.length
  (wordsUpTo m).any (fun w => (evalWP (decodeProg eW.length) (pairWord u w) m).1 == some true)

/-- `npCompleteLang` belongs to `InNP` via `WordProg.univNPVerifier`. -/
theorem npCompleteLang_inNP : InNP npCompleteLang := by
  refine ⟨.univNPVerifier, 6, 1, by omega, fun x => ?_⟩
  have hm_le : (unpairWord (unpairWord x).2).2.length ≤ x.length :=
    le_trans (unpairWord_snd_length_le _) (unpairWord_snd_length_le x)
  unfold npCompleteLang; dsimp only
  simp only [List.any_eq_true, beq_iff_eq, mem_wordsUpTo_iff]
  constructor
  · rintro ⟨w, hw, hvw⟩
    refine ⟨w, by simp; omega, ?_⟩
    rw [evalWP_eq]; dsimp only [evalWPStep]
    have hnot : ¬ 6 * (x.length + 1) ^ 1 < (unpairWord (unpairWord x).2).2.length + (pairWord x w).length + 2 := by
      simp only [pairWord_length, pow_one]; omega
    simp only [unpairWord_pairWord, hnot, ↓reduceDIte, hw, ↓reduceIte, hvw, beq_self_eq_true]
  · rintro ⟨w, _, hvw⟩
    have hbig : (evalWP .univNPVerifier (pairWord x w)
          ((unpairWord (unpairWord x).2).2.length + (pairWord x w).length + 2)).1 =
        some (if w.length ≤ (unpairWord (unpairWord x).2).2.length then
          (evalWP (decodeProg (unpairWord x).1.length) (pairWord (unpairWord (unpairWord x).2).1 w)
            (unpairWord (unpairWord x).2).2.length).1 == some true else false) := by
      rw [evalWP_eq]; dsimp only [evalWPStep]
      simp only [unpairWord_pairWord, Nat.lt_irrefl, ↓reduceDIte]
      by_cases hle : w.length ≤ (unpairWord (unpairWord x).2).2.length <;> simp [hle]
    have htrue := evalWP_det hvw hbig
    by_cases hle : w.length ≤ (unpairWord (unpairWord x).2).2.length
    · simp only [hle, ↓reduceIte] at htrue
      exact ⟨w, hle, by simpa [beq_iff_eq] using htrue.symm⟩
    · simp [hle] at htrue

/-- Every language in `InNP` reduces via `≤_m^p` to `npCompleteLang`. -/
theorem npCompleteLang_hard {L : Lang} (hL : InNP L) : PolyManyOneRed L npCompleteLang := by
  obtain ⟨v, c, k, hc, hv⟩ := hL
  let e := encodeProg v
  refine ⟨.padUniversalT e c k,
    fun x => pairWord (unary e) (pairWord x (unary (c * (x.length + 1) ^ k))),
    ⟨2 * e + c + 8, max k 1, by omega, fun x => ?_⟩, fun x => ?_⟩
  · rw [evalTrans_eq]; dsimp only [evalTransStep]
    have hmk : (x.length + 1) ^ k ≤ (x.length + 1) ^ max k 1 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have hm1 : x.length + 1 ≤ (x.length + 1) ^ max k 1 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos x.length) (le_max_right k 1)
    have h1 : 1 ≤ (x.length + 1) ^ max k 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hnot : ¬ (2 * e + c + 8) * (x.length + 1) ^ max k 1 <
        2 * e + 4 + x.length + c * (x.length + 1) ^ k + 1 := by nlinarith
    simp only [hnot, ↓reduceIte]
  · apply Bool.eq_iff_iff.mpr
    simp only [npCompleteLang, unpairWord_pairWord, unary_length, decodeProg_encodeProg,
      List.any_eq_true, beq_iff_eq, mem_wordsUpTo_iff, e]
    exact hv x

/-- `npCompleteLang` is `NP`-complete (`IsNPComplete npCompleteLang`). -/
theorem npCompleteLang_isNPComplete : IsNPComplete npCompleteLang :=
  ⟨npCompleteLang_inNP, fun _ hL => npCompleteLang_hard hL⟩

/-- `npCompleteLang` is infinite and co-infinite (hence nontrivial). -/
theorem npCompleteLang_infAndCoInf : InfAndCoInf npCompleteLang := by
  intro N
  let xt := pairWord (unary (encodeProg (.constB true))) (pairWord (unary N) (unary 2))
  let xf := pairWord (unary (encodeProg (.constB false))) (pairWord (unary N) (unary 2))
  refine ⟨⟨xt, by simp [xt]; omega, ?_⟩, ⟨xf, by simp [xf]; omega, ?_⟩⟩
  · simp only [npCompleteLang, xt, unpairWord_pairWord, unary_length, decodeProg_encodeProg,
      List.any_eq_true, beq_iff_eq, mem_wordsUpTo_iff]
    refine ⟨[], by decide, ?_⟩; rw [evalWP_eq]; simp [evalWPStep]
  · apply Bool.eq_false_iff.mpr; intro htrue
    simp only [npCompleteLang, xf, unpairWord_pairWord, unary_length, decodeProg_encodeProg,
      List.any_eq_true, beq_iff_eq, mem_wordsUpTo_iff] at htrue
    obtain ⟨w, _, hw⟩ := htrue
    rw [evalWP_eq] at hw; simp [evalWPStep] at hw

/-- Canonical bounded-halting `EXP`-complete language:
accepts `x = ⟨eW, ⟨u, mW⟩⟩` iff `decodeProg |eW|` accepts `u` within `2 ^ |mW|` steps. -/
def expCompleteLang (x : Word) : Bool :=
  let (eW, rest) := unpairWord x
  let (u, mW) := unpairWord rest
  (evalWP (decodeProg eW.length) u (2 ^ mW.length)).1.getD false

/-- `expCompleteLang` belongs to `InEXP` via `WordProg.univExpSim`. -/
theorem expCompleteLang_inEXP : InEXP expCompleteLang := by
  refine ⟨.univExpSim, 4, 1, by omega, fun x => ?_⟩
  have hm_le : (unpairWord (unpairWord x).2).2.length ≤ x.length :=
    le_trans (unpairWord_snd_length_le _) (unpairWord_snd_length_le x)
  rw [evalWP_eq]; dsimp only [evalWPStep, expCompleteLang]
  have h1 : 2 ^ (unpairWord (unpairWord x).2).2.length + (x.length + 2) ≤ 2 ^ (4 * (x.length + 1) ^ 1) := by
    have ha : x.length + 2 ≤ 2 ^ (x.length + 2) := nat_le_two_pow _
    have hsum := two_pow_add_le (a := (unpairWord (unpairWord x).2).2.length) (b := x.length + 2)
      (E := 4 * (x.length + 1) ^ 1) (by simp; omega) (by simp; omega)
    omega
  have hnot : ¬ 2 ^ (4 * (x.length + 1) ^ 1) < 2 ^ (unpairWord (unpairWord x).2).2.length + x.length + 2 := by
    omega
  simp only [hnot, ↓reduceDIte]

/-- Every language in `InEXP` reduces via `≤_m^p` to `expCompleteLang`. -/
theorem expCompleteLang_hard {L : Lang} (hL : InEXP L) : PolyManyOneRed L expCompleteLang := by
  obtain ⟨p, c, k, hc, hp⟩ := hL
  let e := encodeProg p
  refine ⟨.padUniversalT e c k,
    fun x => pairWord (unary e) (pairWord x (unary (c * (x.length + 1) ^ k))),
    ⟨2 * e + c + 8, max k 1, by omega, fun x => ?_⟩, fun x => ?_⟩
  · rw [evalTrans_eq]; dsimp only [evalTransStep]
    have hmk : (x.length + 1) ^ k ≤ (x.length + 1) ^ max k 1 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have hm1 : x.length + 1 ≤ (x.length + 1) ^ max k 1 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos x.length) (le_max_right k 1)
    have h1 : 1 ≤ (x.length + 1) ^ max k 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hnot : ¬ (2 * e + c + 8) * (x.length + 1) ^ max k 1 <
        2 * e + 4 + x.length + c * (x.length + 1) ^ k + 1 := by nlinarith
    simp only [hnot, ↓reduceIte]
  · simp only [expCompleteLang, unpairWord_pairWord, unary_length, decodeProg_encodeProg, e,
      hp x, Option.getD_some]

/-- `expCompleteLang` is `EXP`-complete (`IsEXPComplete expCompleteLang`). -/
theorem expCompleteLang_isEXPComplete : IsEXPComplete expCompleteLang :=
  ⟨expCompleteLang_inEXP, fun _ hL => expCompleteLang_hard hL⟩

/-- `expCompleteLang` is infinite and co-infinite (hence nontrivial). -/
theorem expCompleteLang_infAndCoInf : InfAndCoInf expCompleteLang := by
  intro N
  let xt := pairWord (unary (encodeProg (.constB true))) (pairWord (unary N) (unary 2))
  let xf := pairWord (unary (encodeProg (.constB false))) (pairWord (unary N) (unary 2))
  refine ⟨⟨xt, by simp [xt]; omega, ?_⟩, ⟨xf, by simp [xf]; omega, ?_⟩⟩
  · simp only [expCompleteLang, xt, unpairWord_pairWord, unary_length, decodeProg_encodeProg]
    rw [evalWP_eq]; simp [evalWPStep]
  · simp only [expCompleteLang, xf, unpairWord_pairWord, unary_length, decodeProg_encodeProg]
    rw [evalWP_eq]; simp [evalWPStep]

/-- Unconditional time-hierarchy diagonal language separating `EXP` from `P`:
inverts `decodeProg (leadingTrues x)` on `x` at step budget `2^|x|`. -/
def expDiagLang (x : Word) : Bool :=
  match (evalWP (decodeProg (leadingTrues x)) x (2 ^ x.length)).1 with
  | some b => !b
  | none => true

/-- `expDiagLang ∈ InEXP` via `WordProg.expDiagProg`. -/
theorem expDiagLang_inEXP : InEXP expDiagLang := by
  refine ⟨.expDiagProg, 4, 1, by omega, fun x => ?_⟩
  rw [evalWP_eq]; dsimp only [evalWPStep, expDiagLang]
  have h1 : 2 ^ x.length + (x.length + 2) ≤ 2 ^ (4 * (x.length + 1) ^ 1) := by
    have ha : x.length + 2 ≤ 2 ^ (x.length + 2) := nat_le_two_pow _
    have hsum := two_pow_add_le (a := x.length) (b := x.length + 2) (E := 4 * (x.length + 1) ^ 1)
      (by simp only [pow_one]; omega) (by simp only [pow_one]; omega)
    omega
  have hnot : ¬ 2 ^ (4 * (x.length + 1) ^ 1) < 2 ^ x.length + x.length + 2 := by omega
  simp only [hnot, ↓reduceDIte]
  rfl

/-- Unconditional separation: `expDiagLang ∉ InP`. -/
theorem expDiagLang_not_inP : ¬ InP expDiagLang := by
  rintro ⟨p, c, k, hc, hp⟩
  let e := encodeProg p
  obtain ⟨N, hNe, hdom⟩ := exists_two_pow_ge_poly (e + 1) c k
  let x := unary e ++ false :: List.replicate (N - (e + 1)) false
  have hxlen : x.length = N := by simp [x]; omega
  have hlead : leadingTrues x = e := leadingTrues_unary_false e _
  have hpx : (evalWP p x (2 ^ x.length)).1 = some (expDiagLang x) :=
    evalWP_mono_fst (by rw [hxlen]; exact hdom) (hp x)
  have hdiag : expDiagLang x = !(expDiagLang x) := by
    conv_lhs => unfold expDiagLang
    rw [hlead, decodeProg_encodeProg, hpx]
  cases h : expDiagLang x <;> simp [h] at hdiag

/-- Unconditional `P ≠ EXP` separation: `expCompleteLang ∉ InP`. -/
theorem expCompleteLang_not_inP : ¬ InP expCompleteLang := fun hP =>
  expDiagLang_not_inP (inP_of_polyManyOneRed (expCompleteLang_hard expDiagLang_inEXP) hP)

/-- Unconditional `P ≠ EXP` witness statement. -/
theorem exp_ne_p : ∃ L : Lang, InEXP L ∧ ¬ InP L :=
  ⟨expDiagLang, expDiagLang_inEXP, expDiagLang_not_inP⟩

/-- Upper cone inside a class `𝒞`: `HardIn 𝒞 A := {L ∈ 𝒞 | A ≤_m^p L}`. -/
def HardIn (𝒞 : LangClass) (A : Lang) : LangClass := fun L => 𝒞 L ∧ PolyManyOneRed A L

/-- Join-hardness class inside `𝒞`: `HardJoinIn 𝒞 B A := {L ∈ 𝒞 | B ≤_m^p L ⊕ A}`. -/
def HardJoinIn (𝒞 : LangClass) (B A : Lang) : LangClass :=
  fun L => 𝒞 L ∧ PolyManyOneRed B (disjointUnion L A)

/-- Class of `NP`-complete languages `HardIn InNP npCompleteLang`. -/
def NPCompleteClass : LangClass := HardIn InNP npCompleteLang

/-- Class of `EXP`-complete languages `HardIn InEXP expCompleteLang`. -/
def EXPCompleteClass : LangClass := HardIn InEXP expCompleteLang

/-- If `A ∉ InP` and `A ≤_m^p L₁` and `FiniteSymmDiff L₁ L₂`, then `A ≤_m^p L₂`. -/
theorem polyManyOneRed_of_finiteSymmDiff_right {A L₁ L₂ : Lang}
    (hA : ¬ InP A) (hred : PolyManyOneRed A L₁) (hdiff : FiniteSymmDiff L₁ L₂) :
    PolyManyOneRed A L₂ := by
  have hL₁_notP : ¬ InP L₁ := fun hP => hA (inP_of_polyManyOneRed hred hP)
  have hL₂_nt : Nontrivial L₂ :=
    infAndCoInf_nontrivial (infAndCoInf_of_finiteSymmDiff (not_inP_implies_infAndCoInf hL₁_notP) hdiff)
  obtain ⟨⟨yt, hyt⟩, ⟨yf, hyf⟩⟩ := hL₂_nt
  obtain ⟨N, hN⟩ := hdiff
  let tbl := buildWordTable (fun z => if L₁ z then yt else yf) (N + 1)
  have hL₁_to_L₂ : PolyManyOneRed L₁ L₂ := by
    refine ⟨.patchFiniteT (N + 1) tbl .idT,
      fun z => if z.length < N + 1 then (if L₁ z then yt else yf) else z,
      ⟨maxWordTableValLen tbl + 4, 1, by omega, fun z => ?_⟩, fun z => ?_⟩
    · have hev := evalTrans_patchFiniteT (co := N + 1) (tbl := tbl) (base := .idT) (x := z)
        (y := z) (fb := 1) (fuel := (maxWordTableValLen tbl + 4) * (z.length + 1) ^ 1)
        (by simp; nlinarith) (fun _ => by rw [evalTrans_eq]; simp [evalTransStep])
      rw [hev]; congr 1
      by_cases hlt : z.length < N + 1
      · simp only [hlt, ↓reduceIte]; exact lookupWordTable_buildWordTable _ (N + 1) hlt
      · simp only [hlt, ↓reduceIte]
    · by_cases hlt : z.length < N + 1
      · simp only [hlt, ↓reduceIte]; cases h1 : L₁ z <;> simp [hyt, hyf]
      · simp only [hlt, ↓reduceIte]; exact hN z (by omega)
  exact polyManyOneRed_trans hred hL₁_to_L₂

/-- If `𝒞` is closed under finite variations and `A ∉ InP`, then `HardIn 𝒞 A` is closed under
finite variations. -/
theorem hardIn_closedUnderFiniteVar {𝒞 : LangClass} {A : Lang}
    (h𝒞 : ClosedUnderFiniteVar 𝒞) (hA : ¬ InP A) : ClosedUnderFiniteVar (HardIn 𝒞 A) := by
  intro L₁ L₂ hdiff
  constructor
  · rintro ⟨hC, hR⟩
    exact ⟨(h𝒞 L₁ L₂ hdiff).mp hC, polyManyOneRed_of_finiteSymmDiff_right hA hR hdiff⟩
  · rintro ⟨hC, hR⟩
    exact ⟨(h𝒞 L₁ L₂ hdiff).mpr hC,
      polyManyOneRed_of_finiteSymmDiff_right hA hR (finiteSymmDiff_symm hdiff)⟩

/-- If `𝒞` is closed under finite variations and `B ∉ InP`, then `HardJoinIn 𝒞 B A` is closed
under finite variations. -/
theorem hardJoinIn_closedUnderFiniteVar {𝒞 : LangClass} {B A : Lang}
    (h𝒞 : ClosedUnderFiniteVar 𝒞) (hB : ¬ InP B) : ClosedUnderFiniteVar (HardJoinIn 𝒞 B A) := by
  intro L₁ L₂ hdiff
  have hjd := finiteSymmDiff_disjointUnion_left (A := A) hdiff
  constructor
  · rintro ⟨hC, hR⟩
    exact ⟨(h𝒞 L₁ L₂ hdiff).mp hC, polyManyOneRed_of_finiteSymmDiff_right hB hR hjd⟩
  · rintro ⟨hC, hR⟩
    exact ⟨(h𝒞 L₁ L₂ hdiff).mpr hC,
      polyManyOneRed_of_finiteSymmDiff_right hB hR (finiteSymmDiff_symm hjd)⟩

/-- Correctness and termination of `checkHardRedList` given total deciders `pA` and `uC`. -/
theorem checkHardRedList_spec {pA uC : WordProg} {A : Lang} {eC : ℕ → Lang}
    (hpA : TotalProg pA A)
    (huC : ∀ i x, ∃ f, (evalWP uC (pairWord (unary i) x) f).1 = some (eC i x))
    (i j c k : ℕ) (ys : List Word) :
    ∃ F : ℕ, ∀ bound rem (hb : rem < bound), F ≤ rem →
      ∃ st : ℕ, checkHardRedList (bound := bound)
          (fun q w f _ => evalWP q w f) (fun g w f _ => evalTrans g w f)
          pA uC i j c k ys rem hb =
        (some (ys.all fun y =>
          A y == eC i ((evalTrans (decodeTrans j) y ((c + 1) * (y.length + 1) ^ k)).1.getD [])), st) := by
  induction ys with
  | nil =>
    exact ⟨0, fun _ _ _ _ => ⟨0, rfl⟩⟩
  | cons y ys ih =>
    obtain ⟨Fys, hFys⟩ := ih
    let B := (c + 1) * (y.length + 1) ^ k
    let z := (evalTrans (decodeTrans j) y B).1.getD []
    obtain ⟨fa, hfa⟩ := hpA y
    obtain ⟨fu, hfu⟩ := huC i z
    refine ⟨B + 2 + fa + 1 + fu + 1 + Fys, fun bound rem hb hrem => ?_⟩
    unfold checkHardRedList; dsimp only
    have h1 : ¬ rem < (c + 1) * (y.length + 1) ^ k + 2 := by dsimp only [B] at hrem; omega
    simp only [h1, ↓reduceDIte]
    have hfam : (evalWP pA y (rem - ((c + 1) * (y.length + 1) ^ k + 2))).1 = some (A y) :=
      evalWP_mono_fst (by dsimp only [B] at hrem; omega) hfa
    have hfas : (evalWP pA y (rem - ((c + 1) * (y.length + 1) ^ k + 2))).2 ≤ fa := by
      rw [evalWP_mono (by dsimp only [B] at hrem; omega : fa ≤ rem - ((c + 1) * (y.length + 1) ^ k + 2))
        (Prod.ext hfa rfl)]
      exact evalWP_steps_le pA y fa
    cases hpa : evalWP pA y (rem - ((c + 1) * (y.length + 1) ^ k + 2)) with
    | mk ra sta =>
      rw [hpa] at hfam hfas; dsimp only at hfam hfas; subst hfam
      have h2 : ¬ rem - ((c + 1) * (y.length + 1) ^ k + 2) < sta + 1 := by
        dsimp only [B] at hrem; omega
      simp only [h2, ↓reduceDIte]
      have hstep : ∀ p : Option Bool × ℕ, p.1 = some (eC i z) → p.2 ≤ fu →
          ∃ st : ℕ,
            (match p.1 with
            | none => (none, rem)
            | some bu =>
              if h3 : rem - ((c + 1) * (y.length + 1) ^ k + 2) - (sta + 1) < p.2 + 1 then
                (none, rem)
              else if A y != bu then
                (some false, (c + 1) * (y.length + 1) ^ k + 2 + sta + 1 + p.2 + 1)
              else
                let rrest := checkHardRedList (bound := bound)
                  (fun q w f _ => evalWP q w f) (fun g w f _ => evalTrans g w f)
                  pA uC i j c k ys
                  (rem - ((c + 1) * (y.length + 1) ^ k + 2) - (sta + 1) - (p.2 + 1)) (by omega)
                match rrest.1 with
                | none => (none, rem)
                | some res =>
                  (some res, (c + 1) * (y.length + 1) ^ k + 2 + sta + 1 + p.2 + 1 + rrest.2)) =
            (some ((y :: ys).all fun y =>
              A y == eC i ((evalTrans (decodeTrans j) y ((c + 1) * (y.length + 1) ^ k)).1.getD [])), st) := by
        rintro ⟨ru, stu⟩ hru hstu; dsimp only at hru hstu; subst hru
        have h3 : ¬ rem - ((c + 1) * (y.length + 1) ^ k + 2) - (sta + 1) < stu + 1 := by
          dsimp only [B] at hrem; omega
        simp only [h3, ↓reduceDIte]
        by_cases heq : A y = eC i z
        · have hne : (A y != eC i z) = false := by simp [heq]
          have hzd : (evalTrans (decodeTrans j) y ((c + 1) * (y.length + 1) ^ k)).1.getD [] = z := rfl
          simp only [hne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.all_cons, hzd, heq,
            beq_self_eq_true, Bool.true_and]
          obtain ⟨str, hstr⟩ := hFys bound
            (rem - ((c + 1) * (y.length + 1) ^ k + 2) - (sta + 1) - (stu + 1))
            (by dsimp only [B] at hrem; omega) (by dsimp only [B] at hrem; omega)
          rw [hstr]; exact ⟨_, rfl⟩
        · have hne : (A y != eC i z) = true := by simp [heq]
          have hbeq : (A y == eC i z) = false := beq_false_of_ne heq
          have hzd : (evalTrans (decodeTrans j) y ((c + 1) * (y.length + 1) ^ k)).1.getD [] = z := rfl
          simp only [hne, ↓reduceIte, List.all_cons, hzd, hbeq, Bool.false_and]
          exact ⟨_, rfl⟩
      have hfum : (evalWP uC (pairWord (unary i) z)
            (rem - ((c + 1) * (y.length + 1) ^ k + 2) - (sta + 1))).1 = some (eC i z) :=
        evalWP_mono_fst (by dsimp only [B] at hrem; omega) hfu
      have hfus : (evalWP uC (pairWord (unary i) z)
            (rem - ((c + 1) * (y.length + 1) ^ k + 2) - (sta + 1))).2 ≤ fu := by
        rw [evalWP_mono (by dsimp only [B] at hrem; omega :
            fu ≤ rem - ((c + 1) * (y.length + 1) ^ k + 2) - (sta + 1)) (Prod.ext hfu rfl)]
        exact evalWP_steps_le uC _ fu
      cases htr : (evalTrans (decodeTrans j) y ((c + 1) * (y.length + 1) ^ k)).1 with
      | none =>
        have hzeq : ([] : Word) = z := by dsimp only [z, B]; rw [htr]; rfl
        exact hstep _ (by rw [hzeq]; exact hfum) (by rw [hzeq]; exact hfus)
      | some w =>
        have hzeq : w = z := by dsimp only [z, B]; rw [htr]; rfl
        exact hstep _ (by rw [hzeq]; exact hfum) (by rw [hzeq]; exact hfus)

/-- Correctness and termination of `checkHardJoinRedList` given total deciders `pB`, `pA`, `uC`. -/
theorem checkHardJoinRedList_spec {pB pA uC : WordProg} {B A : Lang} {eC : ℕ → Lang}
    (hpB : TotalProg pB B) (hpA : TotalProg pA A)
    (huC : ∀ i x, ∃ f, (evalWP uC (pairWord (unary i) x) f).1 = some (eC i x))
    (i j c k : ℕ) (ys : List Word) :
    ∃ F : ℕ, ∀ bound rem (hb : rem < bound), F ≤ rem →
      ∃ st : ℕ, checkHardJoinRedList (bound := bound)
          (fun q w f _ => evalWP q w f) (fun g w f _ => evalTrans g w f)
          pB pA uC i j c k ys rem hb =
        (some (ys.all fun y =>
          B y == disjointUnion (eC i) A
            ((evalTrans (decodeTrans j) y ((c + 1) * (y.length + 1) ^ k)).1.getD [])), st) := by
  induction ys with
  | nil => exact ⟨0, fun _ _ _ _ => ⟨0, rfl⟩⟩
  | cons y ys ih =>
    obtain ⟨Fys, hFys⟩ := ih
    let Bst := (c + 1) * (y.length + 1) ^ k
    let z := (evalTrans (decodeTrans j) y Bst).1.getD []
    obtain ⟨fb, hfb⟩ := hpB y
    have hjoin : ∃ fj : ℕ, ∀ bound' r (hr : r < bound'), fj ≤ r →
        ∃ stj ≤ fj, evalJoinWord (bound := bound') (fun q w f _ => evalWP q w f) pA uC i z r hr =
          (some (disjointUnion (eC i) A z), stj) := by
      cases z with
      | nil => exact ⟨0, fun _ _ _ _ => ⟨0, le_refl 0, rfl⟩⟩
      | cons bit z' =>
        cases bit
        · obtain ⟨fu, hfu⟩ := huC i z'
          refine ⟨fu, fun _ r _ hr => ⟨(evalWP uC (pairWord (unary i) z') fu).2,
            evalWP_steps_le _ _ _, evalWP_mono hr (Prod.ext hfu rfl)⟩⟩
        · obtain ⟨fa, hfa⟩ := hpA z'
          refine ⟨fa, fun _ r _ hr => ⟨(evalWP pA z' fa).2,
            evalWP_steps_le _ _ _, evalWP_mono hr (Prod.ext hfa rfl)⟩⟩
    obtain ⟨fj, hfj⟩ := hjoin
    refine ⟨Bst + 2 + fb + 1 + fj + 1 + Fys, fun bound rem hb hrem => ?_⟩
    unfold checkHardJoinRedList; dsimp only
    have h1 : ¬ rem < (c + 1) * (y.length + 1) ^ k + 2 := by dsimp only [Bst] at hrem; omega
    simp only [h1, ↓reduceDIte]
    have hfbm : (evalWP pB y (rem - ((c + 1) * (y.length + 1) ^ k + 2))).1 = some (B y) :=
      evalWP_mono_fst (by dsimp only [Bst] at hrem; omega) hfb
    have hfbs : (evalWP pB y (rem - ((c + 1) * (y.length + 1) ^ k + 2))).2 ≤ fb := by
      rw [evalWP_mono (by dsimp only [Bst] at hrem; omega :
          fb ≤ rem - ((c + 1) * (y.length + 1) ^ k + 2)) (Prod.ext hfb rfl)]
      exact evalWP_steps_le pB y fb
    cases hpb : evalWP pB y (rem - ((c + 1) * (y.length + 1) ^ k + 2)) with
    | mk rb stb =>
      rw [hpb] at hfbm hfbs; dsimp only at hfbm hfbs; subst hfbm
      have h2 : ¬ rem - ((c + 1) * (y.length + 1) ^ k + 2) < stb + 1 := by
        dsimp only [Bst] at hrem; omega
      simp only [h2, ↓reduceDIte]
      have hstep : ∀ p : Option Bool × ℕ, p.1 = some (disjointUnion (eC i) A z) → p.2 ≤ fj →
          ∃ st : ℕ,
            (match p.1 with
            | none => (none, rem)
            | some bu =>
              if h3 : rem - ((c + 1) * (y.length + 1) ^ k + 2) - (stb + 1) < p.2 + 1 then
                (none, rem)
              else if B y != bu then
                (some false, (c + 1) * (y.length + 1) ^ k + 2 + stb + 1 + p.2 + 1)
              else
                let rrest := checkHardJoinRedList (bound := bound)
                  (fun q w f _ => evalWP q w f) (fun g w f _ => evalTrans g w f)
                  pB pA uC i j c k ys
                  (rem - ((c + 1) * (y.length + 1) ^ k + 2) - (stb + 1) - (p.2 + 1)) (by omega)
                match rrest.1 with
                | none => (none, rem)
                | some res =>
                  (some res, (c + 1) * (y.length + 1) ^ k + 2 + stb + 1 + p.2 + 1 + rrest.2)) =
            (some ((y :: ys).all fun y =>
              B y == disjointUnion (eC i) A
                ((evalTrans (decodeTrans j) y ((c + 1) * (y.length + 1) ^ k)).1.getD [])), st) := by
        rintro ⟨rj, stj⟩ hrj hstj_le; dsimp only at hrj hstj_le; subst hrj
        have h3 : ¬ rem - ((c + 1) * (y.length + 1) ^ k + 2) - (stb + 1) < stj + 1 := by
          dsimp only [Bst] at hrem; omega
        simp only [h3, ↓reduceDIte]
        by_cases heq : B y = disjointUnion (eC i) A z
        · have hne : (B y != disjointUnion (eC i) A z) = false := by simp [heq]
          have hzd : (evalTrans (decodeTrans j) y ((c + 1) * (y.length + 1) ^ k)).1.getD [] = z := rfl
          simp only [hne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.all_cons, hzd, heq,
            beq_self_eq_true, Bool.true_and]
          obtain ⟨str, hstr⟩ := hFys bound
            (rem - ((c + 1) * (y.length + 1) ^ k + 2) - (stb + 1) - (stj + 1))
            (by dsimp only [Bst] at hrem; omega) (by dsimp only [Bst] at hrem; omega)
          rw [hstr]; exact ⟨_, rfl⟩
        · have hne : (B y != disjointUnion (eC i) A z) = true := by simp [heq]
          have hbeq : (B y == disjointUnion (eC i) A z) = false := beq_false_of_ne heq
          have hzd : (evalTrans (decodeTrans j) y ((c + 1) * (y.length + 1) ^ k)).1.getD [] = z := rfl
          simp only [hne, ↓reduceIte, List.all_cons, hzd, hbeq, Bool.false_and]
          exact ⟨_, rfl⟩
      obtain ⟨stj, hstj_le, hjev⟩ := hfj bound
        (rem - ((c + 1) * (y.length + 1) ^ k + 2) - (stb + 1))
        (by dsimp only [Bst] at hrem; omega) (by dsimp only [Bst] at hrem; omega)
      cases htr : (evalTrans (decodeTrans j) y ((c + 1) * (y.length + 1) ^ k)).1 with
      | none =>
        have hzeq : ([] : Word) = z := by dsimp only [z, Bst]; rw [htr]; rfl
        exact hstep (evalJoinWord (bound := bound) (fun q w f _ => evalWP q w f) pA uC i []
            (rem - ((c + 1) * (y.length + 1) ^ k + 2) - (stb + 1)) (by omega))
          (by rw [hzeq, hjev]) (by rw [hzeq, hjev]; exact hstj_le)
      | some w =>
        have hzeq : w = z := by dsimp only [z, Bst]; rw [htr]; rfl
        exact hstep (evalJoinWord (bound := bound) (fun q w f _ => evalWP q w f) pA uC i w
            (rem - ((c + 1) * (y.length + 1) ^ k + 2) - (stb + 1)) (by omega))
          (by rw [hzeq, hjev]) (by rw [hzeq, hjev]; exact hstj_le)

/-- **Schöning Prefix-Checking Recursive Presentability for `HardIn 𝒞 A`:**
If `𝒞` is recursively presentable and closed under finite variations, and `A ∈ 𝒞` is decidable
with `A ∉ InP`, then `HardIn 𝒞 A = {L ∈ 𝒞 | A ≤_m^p L}` is recursively presentable via
`WordProg.hardEnumProg`. -/
theorem hardIn_recPresentable {𝒞 : LangClass} {A : Lang}
    (h𝒞_rec : RecPresentable 𝒞) (h𝒞_fv : ClosedUnderFiniteVar 𝒞)
    (hA_dec : DecidableLang A) (hA_in : 𝒞 A) (hA_notP : ¬ InP A) :
    RecPresentable (HardIn 𝒞 A) := by
  obtain ⟨uC, eC, htotC, hmemC, hsurjC⟩ := h𝒞_rec
  obtain ⟨pA, hpA⟩ := hA_dec
  let enum : ℕ → Lang := fun m x =>
    let q := unpairQuad m
    if (wordsStrictlyShorter x.length).all (fun y =>
        A y == eC q.1 ((evalTrans (decodeTrans q.2.1) y
          ((q.2.2.1 + 1) * (y.length + 1) ^ q.2.2.2)).1.getD []))
    then eC q.1 x else A x
  refine ⟨.hardEnumProg pA uC, enum, fun m x => ?_, fun m => ?_, fun L ⟨hLC, hAL⟩ => ?_⟩
  · let q := unpairQuad m
    obtain ⟨Fchk, hFchk⟩ := checkHardRedList_spec hpA htotC q.1 q.2.1 q.2.2.1 q.2.2.2
      (wordsStrictlyShorter x.length)
    obtain ⟨fu, hfu⟩ := htotC q.1 x
    obtain ⟨fa, hfa⟩ := hpA x
    obtain ⟨st0, hst0⟩ := hFchk (Fchk + 1) Fchk (Nat.lt_succ_self _) (le_refl _)
    let F := Fchk + st0 + fu + fa + 4
    refine ⟨F, ?_⟩
    rw [evalWP_eq]; dsimp only [evalWPStep, enum, q]
    have h1 : ¬ F < 1 := by dsimp only [F]; omega
    simp only [h1, ↓reduceDIte, unpairWord_pairWord, unary_length]
    obtain ⟨st1, hst1⟩ := hFchk F (F - 1) (by dsimp only [F]; omega) (by dsimp only [F]; omega)
    have hst_eq : st1 = st0 := by
      have hm := checkHardRedList_mono (rem₁ := Fchk) (rem₂ := F - 1)
        (by dsimp only [F]; omega : Fchk + 1 ≤ F)
        (eP₁ := fun q w f _ => evalWP q w f) (eT₁ := fun g w f _ => evalTrans g w f)
        (eP₂ := fun q w f _ => evalWP q w f) (eT₂ := fun g w f _ => evalTrans g w f)
        (fun _ _ _ _ _ _ _ _ hle heq => evalWP_mono hle heq) (fun _ _ _ _ _ => rfl)
        pA uC q.1 q.2.1 q.2.2.1 q.2.2.2 (wordsStrictlyShorter x.length)
        (Nat.lt_succ_self _) (by dsimp only [F]; omega) (by dsimp only [F]; omega) hst0
      rw [hst1] at hm; exact (Prod.mk.inj hm).2
    subst hst_eq
    rw [hst1]; dsimp only
    have h2 : ¬ F - 1 < st1 := by dsimp only [F]; omega
    simp only [h2, ↓reduceIte]
    cases hok : (wordsStrictlyShorter x.length).all (fun y =>
        A y == eC q.1 ((evalTrans (decodeTrans q.2.1) y ((q.2.2.1 + 1) * (y.length + 1) ^ q.2.2.2)).1.getD []))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hfam := evalWP_mono_fst (by dsimp only [F]; omega : fa ≤ F - 1 - st1) hfa
      cases hrf : evalWP pA x (F - 1 - st1) with
      | mk rf stf => rw [hrf] at hfam; dsimp only at hfam; subst hfam; rfl
    · simp only [↓reduceIte]
      have hfum := evalWP_mono_fst (by dsimp only [F]; omega : fu ≤ F - 1 - st1) hfu
      cases hrf : evalWP uC (pairWord (unary q.1) x) (F - 1 - st1) with
      | mk rf stf => rw [hrf] at hfum; dsimp only at hfum; subst hfum; rfl
  · let q := unpairQuad m
    let g : Word → Word := fun y =>
      (evalTrans (decodeTrans q.2.1) y ((q.2.2.1 + 1) * (y.length + 1) ^ q.2.2.2)).1.getD []
    by_cases hall : ∀ y : Word, A y = eC q.1 (g y)
    · have heq : enum m = eC q.1 := by
        funext x; dsimp only [enum]
        have htrue : (wordsStrictlyShorter x.length).all (fun y => A y == eC q.1 (g y)) = true := by
          simp only [List.all_eq_true, beq_iff_eq]; intro y _; exact hall y
        dsimp only [q, g] at htrue
        simp only [htrue, ↓reduceIte]; rfl
      rw [heq]
      refine ⟨hmemC q.1, .clockedTrans q.2.1 (q.2.2.1 + 1) q.2.2.2, g,
        ⟨q.2.2.1 + 3, q.2.2.2, by omega, fun y => ?_⟩, hall⟩
      rw [evalTrans_eq]; dsimp only [evalTransStep, g]
      have h1 : 1 ≤ (y.length + 1) ^ q.2.2.2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hnot : ¬ (q.2.2.1 + 3) * (y.length + 1) ^ q.2.2.2 <
          (q.2.2.1 + 1) * (y.length + 1) ^ q.2.2.2 + 2 := by nlinarith
      simp only [hnot, ↓reduceDIte]
    · have hex : ∃ y₀ : Word, A y₀ ≠ eC q.1 (g y₀) := by
        by_contra hno; exact hall (fun y => by by_contra hne; exact hno ⟨y, hne⟩)
      obtain ⟨y₀, hy₀⟩ := hex
      have hdiff : FiniteSymmDiff A (enum m) := by
        refine ⟨y₀.length, fun x hx => ?_⟩
        dsimp only [enum]
        have hfalse : (wordsStrictlyShorter x.length).all (fun y => A y == eC q.1 (g y)) = false := by
          apply Bool.eq_false_iff.mpr; intro htrue
          simp only [List.all_eq_true, beq_iff_eq] at htrue
          exact hy₀ (htrue y₀ ((mem_wordsStrictlyShorter_iff x.length y₀).mpr hx))
        dsimp only [q, g] at hfalse
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      exact ⟨(h𝒞_fv A (enum m) hdiff).mp hA_in,
        polyManyOneRed_of_finiteSymmDiff_right hA_notP (polyManyOneRed_refl A) hdiff⟩
  · obtain ⟨i, hi⟩ := hsurjC L hLC
    obtain ⟨f, g, ⟨c, k, hc, hpf⟩, hAL'⟩ := hAL
    refine ⟨pairQuad i (encodeTrans f) (c - 1) k, fun x => ?_⟩
    have hcm : (c - 1) + 1 = c := by omega
    have hall : ∀ y : Word,
        A y = eC i ((evalTrans (decodeTrans (encodeTrans f)) y (c * (y.length + 1) ^ k)).1.getD []) := by
      intro y; rw [decodeTrans_encodeTrans, hpf y]; simp [hi (g y), hAL' y]
    dsimp only [enum]
    simp only [unpairQuad_pairQuad, hcm]
    have htrue : (wordsStrictlyShorter x.length).all (fun y =>
        A y == eC i ((evalTrans (decodeTrans (encodeTrans f)) y (c * (y.length + 1) ^ k)).1.getD [])) = true := by
      simp only [List.all_eq_true, beq_iff_eq]; intro y _; exact hall y
    simp only [htrue, ↓reduceIte, hi x]

/-- **Schöning Prefix-Checking Recursive Presentability for `HardJoinIn 𝒞 B A`:**
If `𝒞` is recursively presentable and closed under finite variations, `B ∈ 𝒞` and `A` are decidable,
and `B ∉ InP`, then `HardJoinIn 𝒞 B A = {L ∈ 𝒞 | B ≤_m^p L ⊕ A}` is recursively presentable via
`WordProg.hardJoinEnumProg`. -/
theorem hardJoinIn_recPresentable {𝒞 : LangClass} {B A : Lang}
    (h𝒞_rec : RecPresentable 𝒞) (h𝒞_fv : ClosedUnderFiniteVar 𝒞)
    (hB_dec : DecidableLang B) (hA_dec : DecidableLang A)
    (hB_in : 𝒞 B) (hB_notP : ¬ InP B) :
    RecPresentable (HardJoinIn 𝒞 B A) := by
  obtain ⟨uC, eC, htotC, hmemC, hsurjC⟩ := h𝒞_rec
  obtain ⟨pB, hpB⟩ := hB_dec; obtain ⟨pA, hpA⟩ := hA_dec
  let enum : ℕ → Lang := fun m x =>
    let q := unpairQuad m
    if (wordsStrictlyShorter x.length).all (fun y =>
        B y == disjointUnion (eC q.1) A
          ((evalTrans (decodeTrans q.2.1) y
            ((q.2.2.1 + 1) * (y.length + 1) ^ q.2.2.2)).1.getD []))
    then eC q.1 x else B x
  refine ⟨.hardJoinEnumProg pB pA uC, enum, fun m x => ?_, fun m => ?_, fun L ⟨hLC, hBL⟩ => ?_⟩
  · let q := unpairQuad m
    obtain ⟨Fchk, hFchk⟩ := checkHardJoinRedList_spec hpB hpA htotC q.1 q.2.1 q.2.2.1 q.2.2.2
      (wordsStrictlyShorter x.length)
    obtain ⟨fu, hfu⟩ := htotC q.1 x; obtain ⟨fb, hfb⟩ := hpB x
    obtain ⟨st0, hst0⟩ := hFchk (Fchk + 1) Fchk (Nat.lt_succ_self _) (le_refl _)
    let F := Fchk + st0 + fu + fb + 4
    refine ⟨F, ?_⟩
    rw [evalWP_eq]; dsimp only [evalWPStep, enum, q]
    have h1 : ¬ F < 1 := by dsimp only [F]; omega
    simp only [h1, ↓reduceDIte, unpairWord_pairWord, unary_length]
    obtain ⟨st1, hst1⟩ := hFchk F (F - 1) (by dsimp only [F]; omega) (by dsimp only [F]; omega)
    have hst_eq : st1 = st0 := by
      have hm := checkHardJoinRedList_mono (rem₁ := Fchk) (rem₂ := F - 1)
        (by dsimp only [F]; omega : Fchk + 1 ≤ F)
        (eP₁ := fun q w f _ => evalWP q w f) (eT₁ := fun g w f _ => evalTrans g w f)
        (eP₂ := fun q w f _ => evalWP q w f) (eT₂ := fun g w f _ => evalTrans g w f)
        (fun _ _ _ _ _ _ _ _ hle heq => evalWP_mono hle heq) (fun _ _ _ _ _ => rfl)
        pB pA uC q.1 q.2.1 q.2.2.1 q.2.2.2 (wordsStrictlyShorter x.length)
        (Nat.lt_succ_self _) (by dsimp only [F]; omega) (by dsimp only [F]; omega) hst0
      rw [hst1] at hm; exact (Prod.mk.inj hm).2
    subst hst_eq
    rw [hst1]; dsimp only
    have h2 : ¬ F - 1 < st1 := by dsimp only [F]; omega
    simp only [h2, ↓reduceIte]
    cases hok : (wordsStrictlyShorter x.length).all (fun y =>
        B y == disjointUnion (eC q.1) A
          ((evalTrans (decodeTrans q.2.1) y ((q.2.2.1 + 1) * (y.length + 1) ^ q.2.2.2)).1.getD []))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hfbm := evalWP_mono_fst (by dsimp only [F]; omega : fb ≤ F - 1 - st1) hfb
      cases hrf : evalWP pB x (F - 1 - st1) with
      | mk rf stf => rw [hrf] at hfbm; dsimp only at hfbm; subst hfbm; rfl
    · simp only [↓reduceIte]
      have hfum := evalWP_mono_fst (by dsimp only [F]; omega : fu ≤ F - 1 - st1) hfu
      cases hrf : evalWP uC (pairWord (unary q.1) x) (F - 1 - st1) with
      | mk rf stf => rw [hrf] at hfum; dsimp only at hfum; subst hfum; rfl
  · let q := unpairQuad m
    let g : Word → Word := fun y =>
      (evalTrans (decodeTrans q.2.1) y ((q.2.2.1 + 1) * (y.length + 1) ^ q.2.2.2)).1.getD []
    by_cases hall : ∀ y : Word, B y = disjointUnion (eC q.1) A (g y)
    · have heq : enum m = eC q.1 := by
        funext x; dsimp only [enum]
        have htrue : (wordsStrictlyShorter x.length).all (fun y =>
            B y == disjointUnion (eC q.1) A (g y)) = true := by
          simp only [List.all_eq_true, beq_iff_eq]; intro y _; exact hall y
        dsimp only [q, g] at htrue
        simp only [htrue, ↓reduceIte]; rfl
      rw [heq]
      refine ⟨hmemC q.1, .clockedTrans q.2.1 (q.2.2.1 + 1) q.2.2.2, g,
        ⟨q.2.2.1 + 3, q.2.2.2, by omega, fun y => ?_⟩, hall⟩
      rw [evalTrans_eq]; dsimp only [evalTransStep, g]
      have h1 : 1 ≤ (y.length + 1) ^ q.2.2.2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hnot : ¬ (q.2.2.1 + 3) * (y.length + 1) ^ q.2.2.2 <
          (q.2.2.1 + 1) * (y.length + 1) ^ q.2.2.2 + 2 := by nlinarith
      simp only [hnot, ↓reduceDIte]
    · have hex : ∃ y₀ : Word, B y₀ ≠ disjointUnion (eC q.1) A (g y₀) := by
        by_contra hno; exact hall (fun y => by by_contra hne; exact hno ⟨y, hne⟩)
      obtain ⟨y₀, hy₀⟩ := hex
      have hdiff : FiniteSymmDiff B (enum m) := by
        refine ⟨y₀.length, fun x hx => ?_⟩
        dsimp only [enum]
        have hfalse : (wordsStrictlyShorter x.length).all (fun y =>
            B y == disjointUnion (eC q.1) A (g y)) = false := by
          apply Bool.eq_false_iff.mpr; intro htrue
          simp only [List.all_eq_true, beq_iff_eq] at htrue
          exact hy₀ (htrue y₀ ((mem_wordsStrictlyShorter_iff x.length y₀).mpr hx))
        dsimp only [q, g] at hfalse
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      exact ⟨(h𝒞_fv B (enum m) hdiff).mp hB_in,
        polyManyOneRed_of_finiteSymmDiff_right hB_notP (disjointUnion_red_left B A)
          (finiteSymmDiff_disjointUnion_left hdiff)⟩
  · obtain ⟨i, hi⟩ := hsurjC L hLC
    obtain ⟨f, g, ⟨c, k, hc, hpf⟩, hBL'⟩ := hBL
    refine ⟨pairQuad i (encodeTrans f) (c - 1) k, fun x => ?_⟩
    have hcm : (c - 1) + 1 = c := by omega
    have hdu : ∀ z, disjointUnion (eC i) A z = disjointUnion L A z := by
      intro z; cases z with | nil => rfl | cons b zs => cases b <;> simp [disjointUnion, hi]
    have hall : ∀ y : Word, B y = disjointUnion (eC i) A
        ((evalTrans (decodeTrans (encodeTrans f)) y (c * (y.length + 1) ^ k)).1.getD []) := by
      intro y; rw [decodeTrans_encodeTrans, hpf y]; simp [hdu, hBL' y]
    dsimp only [enum]; simp only [unpairQuad_pairQuad, hcm]
    have htrue : (wordsStrictlyShorter x.length).all (fun y => B y == disjointUnion (eC i) A
        ((evalTrans (decodeTrans (encodeTrans f)) y (c * (y.length + 1) ^ k)).1.getD [])) = true := by
      simp only [List.all_eq_true, beq_iff_eq]; intro y _; exact hall y
    simp only [htrue, ↓reduceIte, hi x]

/-- Under `P ≠ NP` (`¬ InP npCompleteLang`), `NPCompleteClass` is recursively presentable and
closed under finite variations. -/
theorem npCompleteClass_recPresentable_and_finvar (hSep : ¬ InP npCompleteLang) :
    RecPresentable NPCompleteClass ∧ ClosedUnderFiniteVar NPCompleteClass :=
  ⟨hardIn_recPresentable inNP_recPresentable inNP_closedUnderFiniteVar
      (inNP_subset_decidable npCompleteLang_inNP) npCompleteLang_inNP hSep,
   hardIn_closedUnderFiniteVar inNP_closedUnderFiniteVar hSep⟩

/-- Unconditionally, `EXPCompleteClass` is recursively presentable and closed under finite variations. -/
theorem expCompleteClass_recPresentable_and_finvar :
    RecPresentable EXPCompleteClass ∧ ClosedUnderFiniteVar EXPCompleteClass :=
  ⟨hardIn_recPresentable inEXP_recPresentable inEXP_closedUnderFiniteVar
      (inEXP_subset_decidable expCompleteLang_inEXP) expCompleteLang_inEXP expCompleteLang_not_inP,
   hardIn_closedUnderFiniteVar inEXP_closedUnderFiniteVar expCompleteLang_not_inP⟩

/-! ## Section 2: Flagship Theorem 1 — Schöning (1982) Uniform Diagonalization Theorem -/

/-- The Schöning diagonal language `D := (A₁ ∩ G) ∪ (A₂ \ G)` built from base languages `A₁, A₂`
and gap indicator `G`. -/
def sch82DiagLang (A₁ A₂ G : Lang) : Lang := fun x => if G x then A₁ x else A₂ x

/-- Candidate-witness predicate tested at stage `(stage, stageStart)` of `evalGapLoop`. -/
def gapCandTriggers (pA₁ pA₂ pU₁ pU₂ : WordProg) (stage stageStart cand : ℕ) : Bool :=
  let (idx, B) := Nat.unpair cand
  let z := unrankWord idx
  let k := stage / 2
  let rA := (if stage % 2 = 0 then evalWP pA₁ z B else evalWP pA₂ z B).1
  let rU := (if stage % 2 = 0 then evalWP pU₁ (pairWord (unary k) z) B
    else evalWP pU₂ (pairWord (unary k) z) B).1
  match rA, rU with
  | some bA, some bU => decide (stageStart ≤ z.length ∧ bA ≠ bU)
  | _, _ => false

/-- Cumulative lookback step cost of scanning candidates `0, 1, ..., c - 1`. -/
def sumGapCandCost : ℕ → ℕ
  | 0 => 0
  | c + 1 => sumGapCandCost c + gapCandCost c

/-- Under Schöning's hypotheses (`A₁ ∉ 𝒞₁`, `A₂ ∉ 𝒞₂`, both closed under finite variations),
every stage `(stage, stageStart)` admits a triggering candidate witness `cand`. -/
theorem exists_gapCandTriggers {𝒞₁ 𝒞₂ : LangClass} {A₁ A₂ : Lang}
    {pA₁ pA₂ pU₁ pU₂ : WordProg} {e₁ e₂ : ℕ → Lang}
    (hfv₁ : ClosedUnderFiniteVar 𝒞₁) (hfv₂ : ClosedUnderFiniteVar 𝒞₂)
    (hp₁ : TotalProg pA₁ A₁) (hp₂ : TotalProg pA₂ A₂)
    (hu₁ : ∀ i x, ∃ f, (evalWP pU₁ (pairWord (unary i) x) f).1 = some (e₁ i x))
    (hu₂ : ∀ i x, ∃ f, (evalWP pU₂ (pairWord (unary i) x) f).1 = some (e₂ i x))
    (hm₁ : ∀ i, 𝒞₁ (e₁ i)) (hm₂ : ∀ i, 𝒞₂ (e₂ i))
    (hnot₁ : ¬ 𝒞₁ A₁) (hnot₂ : ¬ 𝒞₂ A₂)
    (stage stageStart : ℕ) :
    ∃ cand : ℕ, gapCandTriggers pA₁ pA₂ pU₁ pU₂ stage stageStart cand = true := by
  by_cases hev : stage % 2 = 0
  · have hex : ∃ z : Word, stageStart ≤ z.length ∧ A₁ z ≠ e₁ (stage / 2) z := by
      by_contra hno
      have hdiff : FiniteSymmDiff (e₁ (stage / 2)) A₁ := by
        refine ⟨stageStart, fun z hz => ?_⟩
        by_contra hne; exact hno ⟨z, by omega, Ne.symm hne⟩
      exact hnot₁ ((hfv₁ _ _ hdiff).mp (hm₁ (stage / 2)))
    obtain ⟨z, hzlen, hne⟩ := hex
    obtain ⟨fA, hfA⟩ := hp₁ z
    obtain ⟨fU, hfU⟩ := hu₁ (stage / 2) z
    let B := max fA fU
    refine ⟨Nat.pair (rankWord z) B, ?_⟩
    unfold gapCandTriggers
    simp only [Nat.unpair_pair, unrankWord_rankWord, hev, ↓reduceIte, B,
      evalWP_mono_fst (le_max_left fA fU) hfA, evalWP_mono_fst (le_max_right fA fU) hfU,
      hzlen, decide_eq_true_eq]
    exact ⟨trivial, hne⟩
  · have hex : ∃ z : Word, stageStart ≤ z.length ∧ A₂ z ≠ e₂ (stage / 2) z := by
      by_contra hno
      have hdiff : FiniteSymmDiff (e₂ (stage / 2)) A₂ := by
        refine ⟨stageStart, fun z hz => ?_⟩
        by_contra hne; exact hno ⟨z, by omega, Ne.symm hne⟩
      exact hnot₂ ((hfv₂ _ _ hdiff).mp (hm₂ (stage / 2)))
    obtain ⟨z, hzlen, hne⟩ := hex
    obtain ⟨fA, hfA⟩ := hp₂ z
    obtain ⟨fU, hfU⟩ := hu₂ (stage / 2) z
    let B := max fA fU
    refine ⟨Nat.pair (rankWord z) B, ?_⟩
    unfold gapCandTriggers
    simp only [Nat.unpair_pair, unrankWord_rankWord, hev, ↓reduceIte, B,
      evalWP_mono_fst (le_max_left fA fU) hfA, evalWP_mono_fst (le_max_right fA fU) hfU,
      hzlen, decide_eq_true_eq]
    exact ⟨trivial, hne⟩

/-- Next stage start computed from `(stage, stageStart)` using the least triggering candidate `c`. -/
noncomputable def sch82NextStart (pA₁ pA₂ pU₁ pU₂ : WordProg)
    (hex : ∀ s st, ∃ c, gapCandTriggers pA₁ pA₂ pU₁ pU₂ s st c = true)
    (stage stageStart : ℕ) : ℕ :=
  let c := Nat.find (hex stage stageStart)
  let spent' := stageStart + sumGapCandCost (c + 1)
  max spent' ((unrankWord (Nat.unpair c).1).length + 1)

/-- Recursive stage-start sequence `n_0 < n_1 < n_2 < ...` of Schöning's self-clocked lookback loop. -/
noncomputable def sch82StageStart (pA₁ pA₂ pU₁ pU₂ : WordProg)
    (hex : ∀ s st, ∃ c, gapCandTriggers pA₁ pA₂ pU₁ pU₂ s st c = true) : ℕ → ℕ
  | 0 => 0
  | s + 1 => sch82NextStart pA₁ pA₂ pU₁ pU₂ hex s (sch82StageStart pA₁ pA₂ pU₁ pU₂ hex s)

/-- `sch82StageStart` is strictly increasing. -/
theorem sch82StageStart_lt_succ (pA₁ pA₂ pU₁ pU₂ : WordProg)
    (hex : ∀ s st, ∃ c, gapCandTriggers pA₁ pA₂ pU₁ pU₂ s st c = true) (s : ℕ) :
    sch82StageStart pA₁ pA₂ pU₁ pU₂ hex s < sch82StageStart pA₁ pA₂ pU₁ pU₂ hex (s + 1) := by
  simp only [sch82StageStart, sch82NextStart, sumGapCandCost, gapCandCost]
  have h1 : sch82StageStart pA₁ pA₂ pU₁ pU₂ hex s <
      sch82StageStart pA₁ pA₂ pU₁ pU₂ hex s +
        (sumGapCandCost (Nat.find (hex s (sch82StageStart pA₁ pA₂ pU₁ pU₂ hex s))) +
          (2 * (Nat.unpair (Nat.find (hex s (sch82StageStart pA₁ pA₂ pU₁ pU₂ hex s)))).2 +
            (Nat.unpair (Nat.find (hex s (sch82StageStart pA₁ pA₂ pU₁ pU₂ hex s)))).1 + 2)) := by
    omega
  exact lt_of_lt_of_le h1 (le_max_left _ _)

/-- Monotonicity of `sch82StageStart`. -/
theorem sch82StageStart_mono (pA₁ pA₂ pU₁ pU₂ : WordProg)
    (hex : ∀ s st, ∃ c, gapCandTriggers pA₁ pA₂ pU₁ pU₂ s st c = true) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    sch82StageStart pA₁ pA₂ pU₁ pU₂ hex s₁ ≤ sch82StageStart pA₁ pA₂ pU₁ pU₂ hex s₂ := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (le_of_lt (sch82StageStart_lt_succ pA₁ pA₂ pU₁ pU₂ hex _))

/-- Stepping `evalGapLoop` from candidate `cand` through `c = Nat.find (hex stage st)` when
`st + sumGapCandCost cand` is the current `spent`:
- If `n < nextStart`, `evalGapLoop` halts inside this stage and returns `stage % 2 == 0`.
- If `nextStart ≤ n`, `evalGapLoop` advances cleanly to `(stage + 1, nextStart, 0, nextStart)`. -/
theorem evalGapLoop_stage_step (pA₁ pA₂ pU₁ pU₂ : WordProg)
    (hex : ∀ s st, ∃ c, gapCandTriggers pA₁ pA₂ pU₁ pU₂ s st c = true)
    (stage st n : ℕ) (hn : n < n + 1) :
    let c := Nat.find (hex stage st)
    let nextStart := sch82NextStart pA₁ pA₂ pU₁ pU₂ hex stage st
    ∀ cand : ℕ, cand ≤ c →
      evalGapLoop (bound := n + 1) (fun q w f _ => evalWP q w f) pA₁ pA₂ pU₁ pU₂ n hn
          stage st cand (st + sumGapCandCost cand) =
        if n < nextStart then (stage % 2 == 0)
        else evalGapLoop (bound := n + 1) (fun q w f _ => evalWP q w f) pA₁ pA₂ pU₁ pU₂ n hn
          (stage + 1) nextStart 0 nextStart := by
  intro c nextStart cand hcand
  induction hd : c - cand generalizing cand with
  | zero =>
    have heqc : cand = c := by omega
    subst heqc
    conv_lhs => rw [evalGapLoop]
    dsimp only
    have htrig : gapCandTriggers pA₁ pA₂ pU₁ pU₂ stage st c = true := Nat.find_spec (hex stage st)
    have hspent : st + sumGapCandCost c +
        (2 * (Nat.unpair c).2 + (Nat.unpair c).1 + 2) = st + sumGapCandCost (c + 1) := by
      simp [sumGapCandCost, gapCandCost]; omega
    by_cases hgt : n < st + sumGapCandCost c +
        (2 * (Nat.unpair c).2 + (Nat.unpair c).1 + 2)
    · have hlt_next : n < nextStart := by
        dsimp only [nextStart, sch82NextStart, c]
        dsimp only [c] at hgt hspent
        exact lt_of_lt_of_le (by omega) (le_max_left _ _)
      simp only [hgt, ↓reduceDIte, hlt_next, ↓reduceIte]
    · simp only [hgt, ↓reduceDIte]
      unfold gapCandTriggers at htrig; dsimp only at htrig
      cases hA : (if stage % 2 = 0 then evalWP pA₁ (unrankWord (Nat.unpair c).1) (Nat.unpair c).2
          else evalWP pA₂ (unrankWord (Nat.unpair c).1) (Nat.unpair c).2).1 with
      | none => simp [hA] at htrig
      | some bA =>
        cases hU : (if stage % 2 = 0 then evalWP pU₁ (pairWord (unary (stage / 2)) (unrankWord (Nat.unpair c).1))
              (Nat.unpair c).2
            else evalWP pU₂ (pairWord (unary (stage / 2)) (unrankWord (Nat.unpair c).1))
              (Nat.unpair c).2).1 with
        | none => simp [hA, hU] at htrig
        | some bU =>
          simp only [hA, hU] at htrig
          simp only [htrig, ↓reduceIte, hspent]
          rfl
  | succ d ih =>
    have hltc : cand < c := by omega
    have hnot : gapCandTriggers pA₁ pA₂ pU₁ pU₂ stage st cand = false :=
      Bool.eq_false_iff.mpr (Nat.find_min (hex stage st) hltc)
    conv_lhs => rw [evalGapLoop]
    dsimp only
    have hspent : st + sumGapCandCost cand +
        (2 * (Nat.unpair cand).2 + (Nat.unpair cand).1 + 2) = st + sumGapCandCost (cand + 1) := by
      simp [sumGapCandCost, gapCandCost]; omega
    by_cases hgt : n < st + sumGapCandCost cand +
        (2 * (Nat.unpair cand).2 + (Nat.unpair cand).1 + 2)
    · have hsum_le : sumGapCandCost (cand + 1) ≤ sumGapCandCost (c + 1) := by
        have hmono : ∀ a b, a ≤ b → sumGapCandCost a ≤ sumGapCandCost b := by
          intro a b hab; induction hab with
          | refl => exact le_refl _
          | step _ ih' => simp only [sumGapCandCost]; omega
        exact hmono (cand + 1) (c + 1) (by omega)
      have hlt_next : n < nextStart := by
        dsimp only [nextStart, sch82NextStart]
        dsimp only [c] at hsum_le
        exact lt_of_lt_of_le (by omega) (le_max_left _ _)
      simp only [hgt, ↓reduceDIte, hlt_next, ↓reduceIte]
    · simp only [hgt, ↓reduceDIte]
      unfold gapCandTriggers at hnot; dsimp only at hnot
      cases hA : (if stage % 2 = 0 then evalWP pA₁ (unrankWord (Nat.unpair cand).1) (Nat.unpair cand).2
          else evalWP pA₂ (unrankWord (Nat.unpair cand).1) (Nat.unpair cand).2).1 with
      | none =>
        simp only [Bool.false_eq_true, ↓reduceIte, hspent]
        exact ih (cand + 1) (by omega) (by omega)
      | some bA =>
        cases hU : (if stage % 2 = 0 then evalWP pU₁ (pairWord (unary (stage / 2)) (unrankWord (Nat.unpair cand).1))
              (Nat.unpair cand).2
            else evalWP pU₂ (pairWord (unary (stage / 2)) (unrankWord (Nat.unpair cand).1))
              (Nat.unpair cand).2).1 with
        | none =>
          simp only [Bool.false_eq_true, ↓reduceIte, hspent]
          exact ih (cand + 1) (by omega) (by omega)
        | some bU =>
          simp only [hA, hU] at hnot
          simp only [hnot, Bool.false_eq_true, ↓reduceIte, hspent]
          exact ih (cand + 1) (by omega) (by omega)

/-- Exact interval characterization of `sch82GapLang`:
for every stage `s` and every word `x` with `stageStart s ≤ |x| < stageStart (s + 1)`,
`sch82GapLang pA₁ pA₂ pU₁ pU₂ x = (s % 2 == 0)`. -/
theorem sch82GapLang_on_stage_interval (pA₁ pA₂ pU₁ pU₂ : WordProg)
    (hex : ∀ s st, ∃ c, gapCandTriggers pA₁ pA₂ pU₁ pU₂ s st c = true)
    (s : ℕ) {x : Word}
    (hlo : sch82StageStart pA₁ pA₂ pU₁ pU₂ hex s ≤ x.length)
    (hhi : x.length < sch82StageStart pA₁ pA₂ pU₁ pU₂ hex (s + 1)) :
    sch82GapLang pA₁ pA₂ pU₁ pU₂ x = (s % 2 == 0) := by
  have hreach : ∀ t : ℕ, t ≤ s →
      evalGapLoop (bound := x.length + 1) (fun q w f _ => evalWP q w f) pA₁ pA₂ pU₁ pU₂
        x.length (Nat.lt_succ_self _) 0 0 0 0 =
      evalGapLoop (bound := x.length + 1) (fun q w f _ => evalWP q w f) pA₁ pA₂ pU₁ pU₂
        x.length (Nat.lt_succ_self _) t
        (sch82StageStart pA₁ pA₂ pU₁ pU₂ hex t) 0 (sch82StageStart pA₁ pA₂ pU₁ pU₂ hex t) := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [ih (by omega)]
      have hstep := evalGapLoop_stage_step pA₁ pA₂ pU₁ pU₂ hex t
        (sch82StageStart pA₁ pA₂ pU₁ pU₂ hex t) x.length (Nat.lt_succ_self _) 0 (Nat.zero_le _)
      simp only [sumGapCandCost, Nat.add_zero] at hstep
      have hge : ¬ x.length < sch82StageStart pA₁ pA₂ pU₁ pU₂ hex (t + 1) := by
        have hm := sch82StageStart_mono pA₁ pA₂ pU₁ pU₂ hex ht
        omega
      rw [hstep]
      simp only [sch82StageStart] at hge ⊢
      simp only [hge, ↓reduceIte]
  unfold sch82GapLang
  rw [hreach s (le_refl s)]
  have hstep := evalGapLoop_stage_step pA₁ pA₂ pU₁ pU₂ hex s
    (sch82StageStart pA₁ pA₂ pU₁ pU₂ hex s) x.length (Nat.lt_succ_self _) 0 (Nat.zero_le _)
  simp only [sumGapCandCost, Nat.add_zero] at hstep
  rw [hstep]
  simp only [sch82StageStart] at hhi
  simp only [hhi, ↓reduceIte]

/-- **Flagship Theorem 1 (Schöning 1982, Main Uniform Diagonalization Theorem):**
Let `𝒞₁, 𝒞₂` be recursively presentable complexity classes closed under finite variations,
and let `A₁, A₂` be decidable languages with `A₁ ∉ 𝒞₁` and `A₂ ∉ 𝒞₂`.
Then there exists an explicitly constructed polynomial-time gap indicator `G ∈ InP` such that
`D := (A₁ ∩ G) ∪ (A₂ \ G)` satisfies:
1. `D ∉ 𝒞₁` and `D ∉ 𝒞₂` (`D ∉ 𝒞₁ ∪ 𝒞₂`),
2. `D ≤_m^p A₁ ⊕ A₂`,
3. `InP A₁ → InNP A₂ → InNP D` (and `InNP A₁ → InP A₂ → InNP D`),
4. `InEXP A₁ → InEXP A₂ → InEXP D`. -/
theorem sch82_uniform_diagonalization {𝒞₁ 𝒞₂ : LangClass} {A₁ A₂ : Lang}
    (hrec₁ : RecPresentable 𝒞₁) (hfv₁ : ClosedUnderFiniteVar 𝒞₁)
    (hrec₂ : RecPresentable 𝒞₂) (hfv₂ : ClosedUnderFiniteVar 𝒞₂)
    (hdec₁ : DecidableLang A₁) (hdec₂ : DecidableLang A₂)
    (hnot₁ : ¬ 𝒞₁ A₁) (hnot₂ : ¬ 𝒞₂ A₂) :
    ∃ G : Lang, InP G ∧
      let D := sch82DiagLang A₁ A₂ G
      (¬ 𝒞₁ D ∧ ¬ 𝒞₂ D) ∧
      PolyManyOneRed D (disjointUnion A₁ A₂) ∧
      (InP A₁ → InNP A₂ → InNP D) ∧
      (InNP A₁ → InP A₂ → InNP D) ∧
      (InEXP A₁ → InEXP A₂ → InEXP D) := by
  obtain ⟨pU₁, e₁, hu₁, hm₁, hs₁⟩ := hrec₁
  obtain ⟨pU₂, e₂, hu₂, hm₂, hs₂⟩ := hrec₂
  obtain ⟨pA₁, hp₁⟩ := hdec₁
  obtain ⟨pA₂, hp₂⟩ := hdec₂
  have hex := exists_gapCandTriggers hfv₁ hfv₂ hp₁ hp₂ hu₁ hu₂ hm₁ hm₂ hnot₁ hnot₂
  let G := sch82GapLang pA₁ pA₂ pU₁ pU₂
  have hGP : InP G := sch82GapLang_inP pA₁ pA₂ pU₁ pU₂
  refine ⟨G, hGP, ⟨?_, ?_⟩, ite_red_disjointUnion hGP A₁ A₂,
    fun h1 h2 => inNP_ite hGP (inP_subset_inNP h1) h2,
    fun h1 h2 => inNP_ite hGP h1 (inP_subset_inNP h2),
    fun h1 h2 => inEXP_ite hGP h1 h2⟩
  · intro hD₁
    obtain ⟨k, hk⟩ := hs₁ (sch82DiagLang A₁ A₂ G) hD₁
    let s := 2 * k
    let st := sch82StageStart pA₁ pA₂ pU₁ pU₂ hex s
    let c := Nat.find (hex s st)
    let z := unrankWord (Nat.unpair c).1
    have htrig : gapCandTriggers pA₁ pA₂ pU₁ pU₂ s st c = true := Nat.find_spec (hex s st)
    have hpar : s % 2 = 0 := by omega
    have hdiv : s / 2 = k := by omega
    unfold gapCandTriggers at htrig
    simp only [hpar, hdiv, ↓reduceIte] at htrig
    cases hA : (evalWP pA₁ z (Nat.unpair c).2).1 with
    | none => simp [z, hA] at htrig
    | some bA =>
      cases hU : (evalWP pU₁ (pairWord (unary k) z) (Nat.unpair c).2).1 with
      | none => simp [z, hA, hU] at htrig
      | some bU =>
        simp only [z, hA, hU, decide_eq_true_eq] at htrig
        obtain ⟨hzlo, hne⟩ := htrig
        obtain ⟨fA, hfA⟩ := hp₁ z; obtain ⟨fU, hfU⟩ := hu₁ k z
        have hbA : bA = A₁ z := evalWP_det hA hfA
        have hbU : bU = e₁ k z := evalWP_det hU hfU
        have hzhi : z.length < sch82StageStart pA₁ pA₂ pU₁ pU₂ hex (s + 1) := by
          simp only [sch82StageStart, sch82NextStart]
          exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
        have hGz : G z = true := by
          have hg := sch82GapLang_on_stage_interval pA₁ pA₂ pU₁ pU₂ hex s hzlo hzhi
          simpa [G, hpar] using hg
        have hDz : sch82DiagLang A₁ A₂ G z = A₁ z := by simp [sch82DiagLang, hGz]
        exact hne (by rw [hbA, hbU, hk z, hDz])
  · intro hD₂
    obtain ⟨k, hk⟩ := hs₂ (sch82DiagLang A₁ A₂ G) hD₂
    let s := 2 * k + 1
    let st := sch82StageStart pA₁ pA₂ pU₁ pU₂ hex s
    let c := Nat.find (hex s st)
    let z := unrankWord (Nat.unpair c).1
    have htrig : gapCandTriggers pA₁ pA₂ pU₁ pU₂ s st c = true := Nat.find_spec (hex s st)
    have hpar : s % 2 ≠ 0 := by omega
    have hdiv : s / 2 = k := by omega
    unfold gapCandTriggers at htrig
    simp only [hpar, hdiv, ↓reduceIte] at htrig
    cases hA : (evalWP pA₂ z (Nat.unpair c).2).1 with
    | none => simp [z, hA] at htrig
    | some bA =>
      cases hU : (evalWP pU₂ (pairWord (unary k) z) (Nat.unpair c).2).1 with
      | none => simp [z, hA, hU] at htrig
      | some bU =>
        simp only [z, hA, hU, decide_eq_true_eq] at htrig
        obtain ⟨hzlo, hne⟩ := htrig
        obtain ⟨fA, hfA⟩ := hp₂ z; obtain ⟨fU, hfU⟩ := hu₂ k z
        have hbA : bA = A₂ z := evalWP_det hA hfA
        have hbU : bU = e₂ k z := evalWP_det hU hfU
        have hzhi : z.length < sch82StageStart pA₁ pA₂ pU₁ pU₂ hex (s + 1) := by
          simp only [sch82StageStart, sch82NextStart]
          exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
        have hGz : G z = false := by
          have hg := sch82GapLang_on_stage_interval pA₁ pA₂ pU₁ pU₂ hex s hzlo hzhi
          have hmod1 : s % 2 = 1 := by omega
          simpa [G, hmod1] using hg
        have hDz : sch82DiagLang A₁ A₂ G z = A₂ z := by simp [sch82DiagLang, hGz]
        exact hne (by rw [hbA, hbU, hk z, hDz])

/-! ## Section 3: Flagship Theorem 2 — Countable Effective Unions & Ladner / `EXP` Corollaries -/

/-- **Countable Effective Union Uniform Diagonalization:**
For any two effective sequences `{F₁ k}` and `{F₂ k}` of recursively presentable classes closed
under finite variations, and decidable `A₁ ∉ ⋃_k F₁ k`, `A₂ ∉ ⋃_k F₂ k`, there exists `G ∈ InP`
such that `D := (A₁ ∩ G) ∪ (A₂ \ G)` escapes BOTH countable unions (`∀ k, D ∉ F₁ k ∧ D ∉ F₂ k`)
and satisfies `D ≤_m^p A₁ ⊕ A₂`. -/
theorem sch82_countable_union_diagonalization {F₁ F₂ : ℕ → LangClass} {A₁ A₂ : Lang}
    (hseq₁ : EffectiveRecPresentableSeq F₁) (hfv₁ : ∀ k, ClosedUnderFiniteVar (F₁ k))
    (hseq₂ : EffectiveRecPresentableSeq F₂) (hfv₂ : ∀ k, ClosedUnderFiniteVar (F₂ k))
    (hdec₁ : DecidableLang A₁) (hdec₂ : DecidableLang A₂)
    (hnot₁ : ∀ k, ¬ F₁ k A₁) (hnot₂ : ∀ k, ¬ F₂ k A₂) :
    ∃ G : Lang, InP G ∧
      let D := sch82DiagLang A₁ A₂ G
      (∀ k : ℕ, ¬ F₁ k D ∧ ¬ F₂ k D) ∧
      PolyManyOneRed D (disjointUnion A₁ A₂) := by
  obtain ⟨G, hGP, ⟨hnotU₁, hnotU₂⟩, hred, _, _, _⟩ :=
    sch82_uniform_diagonalization
      (countableUnion_recPresentable hseq₁) (countableUnion_closedUnderFiniteVar hfv₁)
      (countableUnion_recPresentable hseq₂) (countableUnion_closedUnderFiniteVar hfv₂)
      hdec₁ hdec₂ (fun ⟨k, hk⟩ => hnot₁ k hk) (fun ⟨k, hk⟩ => hnot₂ k hk)
  exact ⟨G, hGP, fun k => ⟨fun h => hnotU₁ ⟨k, h⟩, fun h => hnotU₂ ⟨k, h⟩⟩, hred⟩

/-- **Ladner's Theorem via Schöning (1982) (`sch82_p_neq_np_intermediate`):**
Assuming `P ≠ NP` (`∃ L, InNP L ∧ ¬ InP L`), taking `A₁ = npCompleteLang`, `A₂ = emptyLang`,
`𝒞₁ = InP`, and `𝒞₂ = NPCompleteClass` yields a polynomial-time gap set `G ∈ InP` such that
`D := npCompleteLang ∩ G ∈ InNP \ (InP ∪ NPCompleteClass)`. -/
theorem sch82_p_neq_np_intermediate (hPneNP : ∃ L : Lang, InNP L ∧ ¬ InP L) :
    ∃ G : Lang, InP G ∧
      let D := sch82DiagLang npCompleteLang emptyLang G
      InNP D ∧ ¬ InP D ∧ ¬ PolyManyOneRed npCompleteLang D := by
  have hSAT_notP : ¬ InP npCompleteLang := by
    intro hP
    obtain ⟨L, hLnp, hLnotP⟩ := hPneNP
    exact hLnotP (inP_of_polyManyOneRed (npCompleteLang_hard hLnp) hP)
  have hEmpty_notNPC : ¬ NPCompleteClass emptyLang := by
    rintro ⟨_, hred⟩
    exact hSAT_notP (inP_of_polyManyOneRed hred emptyLang_inP)
  obtain ⟨hNPC_rec, hNPC_fv⟩ := npCompleteClass_recPresentable_and_finvar hSAT_notP
  obtain ⟨G, hGP, ⟨hnotP, hnotNPC⟩, _, _, hNP, _⟩ :=
    sch82_uniform_diagonalization
      inP_recPresentable inP_closedUnderFiniteVar
      hNPC_rec hNPC_fv
      (inNP_subset_decidable npCompleteLang_inNP) (inP_subset_decidable emptyLang_inP)
      hSAT_notP hEmpty_notNPC
  have hD_NP : InNP (sch82DiagLang npCompleteLang emptyLang G) :=
    hNP npCompleteLang_inNP emptyLang_inP
  exact ⟨G, hGP, hD_NP, hnotP, fun hred => hnotNPC ⟨hD_NP, hred⟩⟩

/-- **`NP ≠ coNP` Separation via Schöning (1982) (`sch82_np_neq_conp_separation`):**
Assuming `NP ≠ coNP` (`∃ L, InNP L ∧ ¬ InCoNP L`), taking `𝒞₁ = InP ∪ InCoNP` and
`𝒞₂ = NPCompleteClass` yields `D ∈ InNP` with `D ∉ InP`, `D ∉ InCoNP`, and `D ∉ NPCompleteClass`. -/
theorem sch82_np_neq_conp_separation (hNPneCoNP : ∃ L : Lang, InNP L ∧ ¬ InCoNP L) :
    ∃ G : Lang, InP G ∧
      let D := sch82DiagLang npCompleteLang emptyLang G
      InNP D ∧ ¬ InP D ∧ ¬ InCoNP D ∧ ¬ PolyManyOneRed npCompleteLang D := by
  have hSAT_notCoNP : ¬ InCoNP npCompleteLang := by
    intro hC
    obtain ⟨L, hLnp, hLnotC⟩ := hNPneCoNP
    exact hLnotC (inCoNP_of_polyManyOneRed (npCompleteLang_hard hLnp) hC)
  have hSAT_notP : ¬ InP npCompleteLang := fun hP => hSAT_notCoNP (inP_subset_inCoNP hP)
  have hSAT_notU : ¬ ClassUnion InP InCoNP npCompleteLang := fun h => h.elim hSAT_notP hSAT_notCoNP
  have hEmpty_notNPC : ¬ NPCompleteClass emptyLang := by
    rintro ⟨_, hred⟩; exact hSAT_notP (inP_of_polyManyOneRed hred emptyLang_inP)
  obtain ⟨hNPC_rec, hNPC_fv⟩ := npCompleteClass_recPresentable_and_finvar hSAT_notP
  obtain ⟨G, hGP, ⟨hnotU, hnotNPC⟩, _, _, hNP, _⟩ :=
    sch82_uniform_diagonalization
      (classUnion_recPresentable inP_recPresentable inCoNP_recPresentable)
      (classUnion_closedUnderFiniteVar inP_closedUnderFiniteVar inCoNP_closedUnderFiniteVar)
      hNPC_rec hNPC_fv
      (inNP_subset_decidable npCompleteLang_inNP) (inP_subset_decidable emptyLang_inP)
      hSAT_notU hEmpty_notNPC
  have hD_NP : InNP (sch82DiagLang npCompleteLang emptyLang G) :=
    hNP npCompleteLang_inNP emptyLang_inP
  exact ⟨G, hGP, hD_NP, fun h => hnotU (Or.inl h), fun h => hnotU (Or.inr h),
    fun hred => hnotNPC ⟨hD_NP, hred⟩⟩

/-- **Unconditional `EXP`-Intermediate Set Theorem (`sch82_unconditional_exp_intermediate`):**
Without ANY unproved hypothesis (using our proved `exp_ne_p` time-hierarchy separation),
Schöning's uniform diagonalization produces `G ∈ InP` such that
`D := expCompleteLang ∩ G ∈ InEXP`, `D ∉ InP`, and `¬ (expCompleteLang ≤_m^p D)`. -/
theorem sch82_unconditional_exp_intermediate :
    ∃ G : Lang, InP G ∧
      let D := sch82DiagLang expCompleteLang emptyLang G
      InEXP D ∧ ¬ InP D ∧ ¬ PolyManyOneRed expCompleteLang D := by
  have hEmpty_notEXPC : ¬ EXPCompleteClass emptyLang := by
    rintro ⟨_, hred⟩; exact expCompleteLang_not_inP (inP_of_polyManyOneRed hred emptyLang_inP)
  obtain ⟨hEC_rec, hEC_fv⟩ := expCompleteClass_recPresentable_and_finvar
  obtain ⟨G, hGP, ⟨hnotP, hnotEC⟩, _, _, _, hEXP⟩ :=
    sch82_uniform_diagonalization
      inP_recPresentable inP_closedUnderFiniteVar
      hEC_rec hEC_fv
      (inEXP_subset_decidable expCompleteLang_inEXP) (inP_subset_decidable emptyLang_inP)
      expCompleteLang_not_inP hEmpty_notEXPC
  have hD_EXP : InEXP (sch82DiagLang expCompleteLang emptyLang G) :=
    hEXP expCompleteLang_inEXP (inP_subset_inEXP emptyLang_inP)
  exact ⟨G, hGP, hD_EXP, hnotP, fun hred => hnotEC ⟨hD_EXP, hred⟩⟩

/-- **Flagship Theorem 2 (`sch82_ladner_and_union_corollaries`):**
Bundles countable effective union diagonalization, Ladner's theorem (`P ≠ NP ⇒ NP \ (P ∪ NPC)`),
`NP ≠ coNP ⇒ NP \ (P ∪ coNP ∪ NPC)`, and unconditional `EXP \ (P ∪ EXP-complete)`. -/
theorem sch82_ladner_and_union_corollaries :
    (∀ {F₁ F₂ : ℕ → LangClass} {A₁ A₂ : Lang},
      EffectiveRecPresentableSeq F₁ → (∀ k, ClosedUnderFiniteVar (F₁ k)) →
      EffectiveRecPresentableSeq F₂ → (∀ k, ClosedUnderFiniteVar (F₂ k)) →
      DecidableLang A₁ → DecidableLang A₂ →
      (∀ k, ¬ F₁ k A₁) → (∀ k, ¬ F₂ k A₂) →
      ∃ G : Lang, InP G ∧
        (∀ k : ℕ, ¬ F₁ k (sch82DiagLang A₁ A₂ G) ∧ ¬ F₂ k (sch82DiagLang A₁ A₂ G)) ∧
        PolyManyOneRed (sch82DiagLang A₁ A₂ G) (disjointUnion A₁ A₂)) ∧
    ((∃ L : Lang, InNP L ∧ ¬ InP L) →
      ∃ D : Lang, InNP D ∧ ¬ InP D ∧ ¬ PolyManyOneRed npCompleteLang D) ∧
    ((∃ L : Lang, InNP L ∧ ¬ InCoNP L) →
      ∃ D : Lang, InNP D ∧ ¬ InP D ∧ ¬ InCoNP D ∧ ¬ PolyManyOneRed npCompleteLang D) ∧
    (∃ D : Lang, InEXP D ∧ ¬ InP D ∧ ¬ PolyManyOneRed expCompleteLang D) :=
  ⟨fun h1 hf1 h2 hf2 hd1 hd2 hn1 hn2 =>
      sch82_countable_union_diagonalization h1 hf1 h2 hf2 hd1 hd2 hn1 hn2,
   fun h => let ⟨_, _, h1, h2, h3⟩ := sch82_p_neq_np_intermediate h; ⟨_, h1, h2, h3⟩,
   fun h => let ⟨_, _, h1, h2, h3, h4⟩ := sch82_np_neq_conp_separation h; ⟨_, h1, h2, h3, h4⟩,
   let ⟨_, _, h1, h2, h3⟩ := sch82_unconditional_exp_intermediate; ⟨_, h1, h2, h3⟩⟩

/-! ## Section 4: Flagship Theorem 3 — Ladner's Density Theorem & Infinite Strict Chains -/

/-- Exact evaluation of `branchBitT fE fF fT` on any word `x`. -/
theorem evalTrans_branchBitT {fE fF fT : WordTrans} {x y : Word} {fb fuel : ℕ}
    (hb : match x with
      | [] => (evalTrans fE [] fb).1 = some y
      | false :: xs => (evalTrans fF xs fb).1 = some y
      | true :: xs => (evalTrans fT xs fb).1 = some y)
    (hfuel : 2 * x.length + fb + 8 ≤ fuel) :
    (evalTrans (branchBitT fE fF fT) x fuel).1 = some y := by
  unfold branchBitT
  have hE := evalWP_isEmptyProg x (le_refl (x.length + 1))
  cases x with
  | nil =>
    exact evalTrans_iteT (by simpa using hE) (by simpa using hb) (by omega)
  | cons bit xs =>
    have hT := evalWP_startsWithTrueProg (bit :: xs) (le_refl ((bit :: xs).length + 1))
    have htail : (evalTrans .tailT (bit :: xs) 1).1 = some xs := by
      rw [evalTrans_eq]; simp [evalTransStep]
    cases bit
    · have hcomp := evalTrans_compT htail hb (fuel := fb + 2) (by omega)
      have hinner := evalTrans_iteT (by simpa using hT)
        (by simpa using hcomp : (evalTrans (if false then .compT fT .tailT else .compT fF .tailT)
          (false :: xs) (fb + 2)).1 = some y)
        (fuel := (false :: xs).length + 1 + (fb + 2) + 1) (le_refl _)
      exact evalTrans_iteT (by simpa using hE) (by simpa using hinner)
        (by simp only [List.length_cons] at hfuel ⊢; omega)
    · have hcomp := evalTrans_compT htail hb (fuel := fb + 2) (by omega)
      have hinner := evalTrans_iteT (by simpa using hT)
        (by simpa using hcomp : (evalTrans (if true then .compT fT .tailT else .compT fF .tailT)
          (true :: xs) (fb + 2)).1 = some y)
        (fuel := (true :: xs).length + 1 + (fb + 2) + 1) (le_refl _)
      exact evalTrans_iteT (by simpa using hE) (by simpa using hinner)
        (by simp only [List.length_cons] at hfuel ⊢; omega)

/-- Join property of `disjointUnion`: if `A ≤_m^p C` and `B ≤_m^p C` and `C` has a rejecting string,
then `A ⊕ B ≤_m^p C`. -/
theorem disjointUnion_lub {A B C : Lang}
    (hA : PolyManyOneRed A C) (hB : PolyManyOneRed B C) {yf : Word} (hyf : C yf = false) :
    PolyManyOneRed (disjointUnion A B) C := by
  obtain ⟨fA, gA, ⟨cA, kA, _, hpfA⟩, hAC⟩ := hA
  obtain ⟨fB, gB, ⟨cB, kB, _, hpfB⟩, hBC⟩ := hB
  let K := max (max kA kB) 1
  refine ⟨branchBitT (.constT yf) fA fB,
    fun x => match x with | [] => yf | false :: xs => gA xs | true :: xs => gB xs,
    ⟨cA + cB + yf.length + 12, K, by omega, fun x => ?_⟩, fun x => ?_⟩
  · have h1 : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hm1 : x.length + 1 ≤ (x.length + 1) ^ K := by
      simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos x.length) (le_max_right _ 1)
    cases x with
    | nil =>
      refine evalTrans_branchBitT (fb := yf.length + 1)
        (by rw [evalTrans_eq]; simp [evalTransStep]) (by simp; nlinarith)
    | cons bit xs =>
      have hxs : xs.length + 1 ≤ (bit :: xs).length + 1 := by simp
      have hmkA : (xs.length + 1) ^ kA ≤ ((bit :: xs).length + 1) ^ K :=
        le_trans (Nat.pow_le_pow_left hxs kA)
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left _ _) (le_max_left _ _)))
      have hmkB : (xs.length + 1) ^ kB ≤ ((bit :: xs).length + 1) ^ K :=
        le_trans (Nat.pow_le_pow_left hxs kB)
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_right _ _) (le_max_left _ _)))
      cases bit
      · exact evalTrans_branchBitT (fb := cA * (xs.length + 1) ^ kA) (hpfA xs) (by nlinarith)
      · exact evalTrans_branchBitT (fb := cB * (xs.length + 1) ^ kB) (hpfB xs) (by nlinarith)
  · cases x with
    | nil => simp [disjointUnion, hyf]
    | cons bit xs => cases bit <;> simp [disjointUnion, hAC, hBC]

/-- `disjointUnion` preserves `InNP`. -/
theorem disjointUnion_inNP {A B : Lang} (hA : InNP A) (hB : InNP B) :
    InNP (disjointUnion A B) := by
  have h1 : PolyManyOneRed (disjointUnion A B) npCompleteLang :=
    disjointUnion_lub (npCompleteLang_hard hA) (npCompleteLang_hard hB)
      (infAndCoInf_nontrivial npCompleteLang_infAndCoInf).2.choose_spec
  exact inNP_of_polyManyOneRed h1 npCompleteLang_inNP

/-- `disjointUnion` preserves `InEXP`. -/
theorem disjointUnion_inEXP {A B : Lang} (hA : InEXP A) (hB : InEXP B) :
    InEXP (disjointUnion A B) := by
  have h1 : PolyManyOneRed (disjointUnion A B) expCompleteLang :=
    disjointUnion_lub (expCompleteLang_hard hA) (expCompleteLang_hard hB)
      (infAndCoInf_nontrivial expCompleteLang_infAndCoInf).2.choose_spec
  exact inEXP_of_polyManyOneRed h1 expCompleteLang_inEXP

/-- `disjointUnion` preserves `DecidableLang`. -/
theorem disjointUnion_decidable {A B : Lang} (hA : DecidableLang A) (hB : DecidableLang B) :
    DecidableLang (disjointUnion A B) := by
  obtain ⟨pA, hpA⟩ := hA; obtain ⟨pB, hpB⟩ := hB
  refine ⟨.iteP isEmptyProg (.constB false)
    (.iteP startsWithTrueProg (.precompTrans .tailT pB) (.precompTrans .tailT pA)), fun x => ?_⟩
  have hE := evalWP_isEmptyProg x (le_refl (x.length + 1))
  cases x with
  | nil =>
    exact ⟨_, evalWP_iteP (by simpa using hE)
      (by rw [evalWP_eq]; simp [evalWPStep] : (evalWP (if true then .constB false else _) [] 1).1 = some false)
      (le_refl _)⟩
  | cons bit xs =>
    have hT := evalWP_startsWithTrueProg (bit :: xs) (le_refl ((bit :: xs).length + 1))
    have htail : (evalTrans .tailT (bit :: xs) 1).1 = some xs := by
      rw [evalTrans_eq]; simp [evalTransStep]
    cases bit
    · obtain ⟨fA, hfA⟩ := hpA xs
      have hbr := evalWP_precompTrans htail hfA (le_refl _)
      have hinner := evalWP_iteP (by simpa using hT)
        (by simpa using hbr : (evalWP (if false then .precompTrans .tailT pB else .precompTrans .tailT pA)
          (false :: xs) _).1 = some (A xs)) (le_refl _)
      exact ⟨_, evalWP_iteP (by simpa using hE) (by simpa [disjointUnion] using hinner) (le_refl _)⟩
    · obtain ⟨fB, hfB⟩ := hpB xs
      have hbr := evalWP_precompTrans htail hfB (le_refl _)
      have hinner := evalWP_iteP (by simpa using hT)
        (by simpa using hbr : (evalWP (if true then .precompTrans .tailT pB else .precompTrans .tailT pA)
          (true :: xs) _).1 = some (B xs)) (le_refl _)
      exact ⟨_, evalWP_iteP (by simpa using hE) (by simpa [disjointUnion] using hinner) (le_refl _)⟩

/-- **Ladner's Density Theorem via Schöning (1982) (`sch82_density_step`):**
For any decidable languages `A, B` with `Nontrivial A`, `A ≤_m^p B`, and `¬ (B ≤_m^p A)`,
there exists a decidable language `D := (B ∩ G) ⊕ A` strictly between `A` and `B`
(`A <_m^p D <_m^p B`), preserving `InNP` and `InEXP`. -/
theorem sch82_density_step {A B : Lang}
    (hA_dec : DecidableLang A) (hB_dec : DecidableLang B)
    (hA_nt : Nontrivial A) (hAB : PolyManyOneRed A B) (hnotBA : ¬ PolyManyOneRed B A) :
    ∃ D : Lang, DecidableLang D ∧ Nontrivial D ∧
      PolyManyOneRed A D ∧ ¬ PolyManyOneRed D A ∧
      PolyManyOneRed D B ∧ ¬ PolyManyOneRed B D ∧
      (InNP A → InNP B → InNP D) ∧
      (InEXP A → InEXP B → InEXP D) := by
  have hB_notP : ¬ InP B := fun hBP => hnotBA (polyManyOneRed_of_inP hBP hA_nt)
  have hB_nt : Nontrivial B := infAndCoInf_nontrivial (not_inP_implies_infAndCoInf hB_notP)
  have hEmpty_notC2 : ¬ HardJoinIn (PReducibleTo B) B A emptyLang := by
    rintro ⟨_, hred⟩
    have hEA : PolyManyOneRed (disjointUnion emptyLang A) A :=
      disjointUnion_lub (polyManyOneRed_of_inP emptyLang_inP hA_nt) (polyManyOneRed_refl A) hA_nt.2.choose_spec
    exact hnotBA (polyManyOneRed_trans hred hEA)
  have hC1_rec := pReducibleTo_recPresentable hA_dec
  have hC1_fv := pReducibleTo_closedUnderFiniteVar hA_nt
  have hC2_rec := hardJoinIn_recPresentable (pReducibleTo_recPresentable hB_dec)
    (pReducibleTo_closedUnderFiniteVar hB_nt) hB_dec hA_dec (polyManyOneRed_refl B) hB_notP
  have hC2_fv := hardJoinIn_closedUnderFiniteVar (A := A) (pReducibleTo_closedUnderFiniteVar hB_nt) hB_notP
  obtain ⟨G, hGP, ⟨hE_notA, hE_notC2⟩, _, _, hE_NP, hE_EXP⟩ :=
    sch82_uniform_diagonalization hC1_rec hC1_fv hC2_rec hC2_fv
      hB_dec (inP_subset_decidable emptyLang_inP) hnotBA hEmpty_notC2
  let E := sch82DiagLang B emptyLang G
  let D := disjointUnion E A
  have hEB : PolyManyOneRed E B := and_gap_red_left hGP hB_nt.2.choose_spec
  have hE_dec : DecidableLang E := by
    obtain ⟨pG, cG, kG, _, hpG⟩ := hGP; obtain ⟨pB, hpB⟩ := hB_dec
    refine ⟨.iteP pG pB (.constB false), fun x => ?_⟩
    cases hgx : G x
    · have hbr : (evalWP (if false then pB else .constB false) x 1).1 = some false := by
        rw [evalWP_eq]; simp [evalWPStep]
      exact ⟨_, by simpa [E, sch82DiagLang, emptyLang, hgx] using
        evalWP_iteP (by simpa [hgx] using hpG x) hbr (le_refl _)⟩
    · obtain ⟨fB, hfB⟩ := hpB x
      have hbr : (evalWP (if true then pB else .constB false) x fB).1 = some (B x) := hfB
      exact ⟨_, by simpa [E, sch82DiagLang, emptyLang, hgx] using
        evalWP_iteP (by simpa [hgx] using hpG x) hbr (le_refl _)⟩
  have hD_notA : ¬ PolyManyOneRed D A := fun hDA =>
    hE_notA (polyManyOneRed_trans (disjointUnion_red_left E A) hDA)
  have hD_nt : Nontrivial D :=
    ⟨⟨true :: hA_nt.1.choose, hA_nt.1.choose_spec⟩, ⟨[], rfl⟩⟩
  refine ⟨D, disjointUnion_decidable hE_dec hA_dec, hD_nt,
    disjointUnion_red_right E A, hD_notA,
    disjointUnion_lub hEB hAB hB_nt.2.choose_spec,
    fun hBD => hE_notC2 ⟨hEB, hBD⟩,
    fun hAnp hBnp => disjointUnion_inNP (hE_NP hBnp emptyLang_inP) hAnp,
    fun hAexp hBexp => disjointUnion_inEXP (hE_EXP hBexp (inP_subset_inEXP emptyLang_inP)) hAexp⟩

/-- Helper: nontrivial `InP` language `headTrueLang` (`true :: _`) used as base of density chains. -/
def headTrueLang : Lang
  | true :: _ => true
  | _ => false

/-- `headTrueLang ∈ InP` via `startsWithTrueProg`. -/
theorem headTrueLang_inP : InP headTrueLang := by
  refine ⟨startsWithTrueProg, 1, 1, le_refl 1, fun x => ?_⟩
  have hev := evalWP_startsWithTrueProg x (fuel := 1 * (x.length + 1) ^ 1) (by simp)
  rw [hev]; cases x with
  | nil => rfl
  | cons b bs => cases b <;> rfl

/-- `headTrueLang` is nontrivial. -/
theorem headTrueLang_nontrivial : Nontrivial headTrueLang :=
  ⟨⟨[true], rfl⟩, ⟨[], rfl⟩⟩

/-- **Strict Infinite Ascending Degree Chain Theorem:**
Given any decidable language `B ∉ InP`, iterating `sch82_density_step` produces an infinite
sequence `chain : ℕ → Lang` strictly between `InP` and `B`:
`∀ n, chain n ∉ InP ∧ chain n <_m^p chain (n + 1) ∧ chain n <_m^p B`,
preserving `InNP` (when `B ∈ InNP`) and `InEXP` (when `B ∈ InEXP`). -/
theorem sch82_infinite_strict_chain {B : Lang}
    (hB_dec : DecidableLang B) (hB_notP : ¬ InP B) :
    ∃ chain : ℕ → Lang,
      (∀ n : ℕ, DecidableLang (chain n) ∧ ¬ InP (chain n) ∧
        PolyManyOneRed (chain n) B ∧ ¬ PolyManyOneRed B (chain n)) ∧
      (∀ n : ℕ, PolyManyOneRed (chain n) (chain (n + 1)) ∧
        ¬ PolyManyOneRed (chain (n + 1)) (chain n)) ∧
      (InNP B → ∀ n : ℕ, InNP (chain n)) ∧
      (InEXP B → ∀ n : ℕ, InEXP (chain n)) := by
  let State := { L : Lang // DecidableLang L ∧ Nontrivial L ∧
    PolyManyOneRed L B ∧ ¬ PolyManyOneRed B L ∧ (InNP B → InNP L) ∧ (InEXP B → InEXP L) }
  let hbase : State :=
    ⟨headTrueLang, inP_subset_decidable headTrueLang_inP, headTrueLang_nontrivial,
      polyManyOneRed_of_inP headTrueLang_inP (infAndCoInf_nontrivial (not_inP_implies_infAndCoInf hB_notP)),
      fun hred => hB_notP (inP_of_polyManyOneRed hred headTrueLang_inP),
      fun _ => inP_subset_inNP headTrueLang_inP,
      fun _ => inP_subset_inEXP headTrueLang_inP⟩
  let hstep : ∀ st : State, { next : State //
      PolyManyOneRed st.val next.val ∧ ¬ PolyManyOneRed next.val st.val } := fun st =>
    let hex := sch82_density_step st.property.1 hB_dec st.property.2.1 st.property.2.2.1 st.property.2.2.2.1
    let D := Classical.choose hex
    let hD := Classical.choose_spec hex
    ⟨⟨D, hD.1, hD.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2.1,
        fun hBnp => hD.2.2.2.2.2.2.1 (st.property.2.2.2.2.1 hBnp) hBnp,
        fun hBexp => hD.2.2.2.2.2.2.2 (st.property.2.2.2.2.2 hBexp) hBexp⟩,
      hD.2.2.1, hD.2.2.2.1⟩
  let seq : ℕ → State := Nat.rec hbase (fun _ st => (hstep st).val)
  -- Shift by +1 so `chain 0` is already strictly above `InP`!
  refine ⟨fun n => (seq (n + 1)).val, fun n => ?_, fun n => ?_,
    fun hBnp n => (seq (n + 1)).property.2.2.2.2.1 hBnp,
    fun hBexp n => (seq (n + 1)).property.2.2.2.2.2 hBexp⟩
  · have hprop := (seq (n + 1)).property
    have hnotP : ¬ InP (seq (n + 1)).val := by
      intro hP
      have h0le : ∀ m : ℕ, PolyManyOneRed (seq 1).val (seq (m + 1)).val := by
        intro m; induction m with
        | zero => exact polyManyOneRed_refl _
        | succ k ih => exact polyManyOneRed_trans ih (hstep (seq (k + 1))).property.1
      have h1inP : InP (seq 1).val := inP_of_polyManyOneRed (h0le n) hP
      have h1red0 : PolyManyOneRed (seq 1).val headTrueLang :=
        polyManyOneRed_of_inP h1inP headTrueLang_nontrivial
      exact (hstep hbase).property.2 h1red0
    exact ⟨hprop.1, hnotP, hprop.2.2.1, hprop.2.2.2.1⟩
  · exact (hstep (seq (n + 1))).property

/-- **Flagship Theorem 3 (`sch82_dense_intermediate_degrees`):**
Combines Ladner's density step (`A <_m^p B → ∃ D, A <_m^p D <_m^p B`), a strictly ascending
infinite chain inside `InNP \ (InP ∪ NPCompleteClass)` under `P ≠ NP`, and an **unconditional**
strictly ascending infinite chain inside `InEXP \ (InP ∪ EXPCompleteClass)`. -/
theorem sch82_dense_intermediate_degrees :
    -- (1) General Ladner Density Step:
    (∀ {A B : Lang}, DecidableLang A → DecidableLang B → Nontrivial A →
      PolyManyOneRed A B → ¬ PolyManyOneRed B A →
      ∃ D : Lang, DecidableLang D ∧
        PolyManyOneRed A D ∧ ¬ PolyManyOneRed D A ∧
        PolyManyOneRed D B ∧ ¬ PolyManyOneRed B D) ∧
    -- (2) Conditional Infinite Strict Chain inside `NP \ (P ∪ NPC)`:
    ((∃ L : Lang, InNP L ∧ ¬ InP L) →
      ∃ chain : ℕ → Lang,
        (∀ n : ℕ, InNP (chain n) ∧ ¬ InP (chain n) ∧ ¬ PolyManyOneRed npCompleteLang (chain n)) ∧
        (∀ n : ℕ, PolyManyOneRed (chain n) (chain (n + 1)) ∧
          ¬ PolyManyOneRed (chain (n + 1)) (chain n))) ∧
    -- (3) Unconditional Infinite Strict Chain inside `EXP \ (P ∪ EXP-complete)`:
    (∃ chain : ℕ → Lang,
      (∀ n : ℕ, InEXP (chain n) ∧ ¬ InP (chain n) ∧ ¬ PolyManyOneRed expCompleteLang (chain n)) ∧
      (∀ n : ℕ, PolyManyOneRed (chain n) (chain (n + 1)) ∧
        ¬ PolyManyOneRed (chain (n + 1)) (chain n))) := by
  refine ⟨fun hA hB hnt hAB hnot =>
      let ⟨D, hd, _, h1, h2, h3, h4, _, _⟩ := sch82_density_step hA hB hnt hAB hnot
      ⟨D, hd, h1, h2, h3, h4⟩, ?_, ?_⟩
  · intro hPneNP
    have hSAT_notP : ¬ InP npCompleteLang := by
      intro hP; obtain ⟨L, hLnp, hLnotP⟩ := hPneNP
      exact hLnotP (inP_of_polyManyOneRed (npCompleteLang_hard hLnp) hP)
    obtain ⟨chain, hprop, hstr, hnp, _⟩ :=
      sch82_infinite_strict_chain (inNP_subset_decidable npCompleteLang_inNP) hSAT_notP
    exact ⟨chain, fun n => ⟨hnp npCompleteLang_inNP n, (hprop n).2.1, (hprop n).2.2.2⟩, hstr⟩
  · obtain ⟨chain, hprop, hstr, _, hexp⟩ :=
      sch82_infinite_strict_chain (inEXP_subset_decidable expCompleteLang_inEXP) expCompleteLang_not_inP
    exact ⟨chain, fun n => ⟨hexp expCompleteLang_inEXP n, (hprop n).2.1, (hprop n).2.2.2⟩, hstr⟩

end PNP.Sch82
