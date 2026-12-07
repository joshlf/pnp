/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KristiansenNigglMuZeroSoundness
import PNP.KristiansenNigglMuZeroCompleteness
import PNP.ImplicitComplexityGrandAtlas
import PNP.BellantoniCookFPCharacterization
import PNP.SubstructuralICCGrandAtlas
import PNP.ElementaryLinearLogicEquiv

/-!
# Imperative Garland Measure `μ ≤ 1 ⊆ ELEMENTARY`, `μ = 0 ⊊ μ = 1`, and 11-Way `FP` ICC Atlas

Completes the mechanization of Kristiansen & Niggl (*Theoretical Computer Science* 318(1–2):139–161,
2004, `doi:10.1016/j.tcs.2003.10.016`) and connects it to the published implicit computational
complexity (ICC) hierarchy in `PNP`:

1. **Section 1 (`ElemDFWitness`, `muOne_elem_bound`):** Proves Theorem 5.2 of Kristiansen & Niggl
   (2004): every imperative stack program `P : StackStmt n` with garland measure `garlandMeasure P ≤ 1`
   has fixed-depth Kalmár elementary (`iterExp`) bounds on total stack length and total execution
   steps as a function of the initial `totalStackLen s`.
2. **Section 2 (`inStackMuOne_implies_bmElementaryFn`):** Compiles any `μ ≤ 1` stack program `P`
   via `Q := SProg.seq (stackToSProg P) (clearTailSProg n n)` and `bmElementaryFn_of_sprog_chain_bm`
   into a Kalmár elementary-time `BinaryMachine` transducer (`BMElementaryFn` and `ELLComputable`),
   establishing `μ ≤ 1 ⊆ ELEMENTARY`.
3. **Section 3 (`exp2StackProg`, `muZero_strict_subset_muOne`):** Constructs an explicit concrete
   imperative stack program `exp2StackProg : StackStmt 3` with `garlandMeasure exp2StackProg = 1`
   computing `w ↦ List.replicate (2 ^ w.length) true`, and combines it with
   `not_bmPolyTimeFn_expReplicate` and `inStackMuZero_implies_bmPolyTimeFn` to prove strict
   separation `μ = 0 ⊊ μ = 1`.
4. **Section 4 (`eleven_way_icc_fp_equiv`, `imperative_garland_icc_grand_atlas`):** Assembles the
   11-way `FP` ICC equivalence uniting Kristiansen–Niggl `μ = 0` (`InStackMuZero`) with all ten
   published `FP` characterizations (`BMPolyTimeFn`, Bellantoni–Cook `BC`, Cook `PV1`, Leivant
   predicative `k`-tier word recurrence, Bonfante–Marion–Moyen polynomial sup-interpretations,
   `BLL`, `SLL`, `LLL`, Hofmann `LFPL1`, and `DLAL`) alongside `μ = 0 ⊊ μ = 1 ⊆ ELEMENTARY`.
-/

set_option autoImplicit false

namespace PNP.ImperativeGarlandICCAtlas

open PNP.BinaryMachine
open PNP.BinaryBlock
open PNP.HeytingFPBinaryBridge
open PNP.ElementaryLinearLogic
open PNP.StatmanOrevkovNonelementarySpeedup
open PNP.ImperativeStackPrograms
open PNP.LeivantTieredWordRecCore
open PNP.BonfanteMarionSupInterpretations
open PNP.HofmannLFPLCharacterization
open PNP.KristiansenNigglSoundness
open PNP.KristiansenNigglCompleteness

/-! ## Section 1: Elementary (`iterExp`) Bounds for `garlandMeasure P ≤ 1` -/

private theorem two_mul_le_two_pow (a : Nat) : 2 * a ≤ 2 ^ a := by
  induction a with
  | zero => simp
  | succ k ih =>
      rcases k with _ | k'
      · simp
      · have h1 : 1 ≤ 2 ^ (k' + 1) := Nat.one_le_pow _ _ (by omega)
        have h2 : 2 ≤ 2 ^ (k' + 1) := by
          calc 2 = 2 ^ 1 := by simp
            _ ≤ 2 ^ (k' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.pow_succ]
        omega

private theorem le_two_pow_self (a : Nat) : a ≤ 2 ^ a :=
  Nat.le_trans (by omega : a ≤ 2 * a) (two_mul_le_two_pow a)

private theorem succ_le_two_pow_of_pos {a : Nat} (ha : 1 ≤ a) : a + 1 ≤ 2 ^ a := by
  rcases a with _ | k
  · omega
  · have := Nat.lt_two_pow_self (n := k + 1)
    omega

private theorem iterExp_mono_arg : ∀ {d a b : Nat}, a ≤ b → iterExp d a ≤ iterExp d b
  | 0, _, _, hab => hab
  | d + 1, a, b, hab => by
      simp only [iterExp, iterTower]
      exact Nat.pow_le_pow_right (by omega) (iterExp_mono_arg hab)

private theorem iterExp_le_succ (d x : Nat) : iterExp d x ≤ iterExp (d + 1) x := by
  induction d generalizing x with
  | zero => exact le_two_pow_self x
  | succ k ih =>
      simp only [iterExp, iterTower]
      exact Nat.pow_le_pow_right (by omega) (ih x)

private theorem iterExp_mono_depth : ∀ {d₁ d₂ a : Nat}, d₁ ≤ d₂ → iterExp d₁ a ≤ iterExp d₂ a
  | _, _, a, h => by
      induction h with
      | refl => exact le_rfl
      | step _ ih => exact Nat.le_trans ih (iterExp_le_succ _ a)

private theorem iterExp_pos : ∀ (d x : Nat), 1 ≤ d → 1 ≤ iterExp d x
  | 0, _, hd => by omega
  | d + 1, x, _ => by
      simp only [iterExp, iterTower]
      exact Nat.one_le_pow _ _ (by omega)

private theorem iterExp_add_shift : ∀ (d x c : Nat), iterExp d x + c ≤ iterExp d (x + c)
  | 0, x, c => by simp [iterExp, iterTower]
  | d + 1, x, c => by
      simp only [iterExp, iterTower]
      have h1 : 1 ≤ 2 ^ iterTower d x := Nat.one_le_pow _ _ (by omega)
      have hc : c + 1 ≤ 2 ^ c := by
        rcases c with _ | c'
        · simp
        · exact succ_le_two_pow_of_pos (by omega)
      have hmul : 2 ^ iterTower d x + c ≤ 2 ^ iterTower d x * 2 ^ c := by
        calc 2 ^ iterTower d x + c
            ≤ 2 ^ iterTower d x + 2 ^ iterTower d x * c :=
              Nat.add_le_add_left (Nat.le_mul_of_pos_left c h1) _
          _ = 2 ^ iterTower d x * (c + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
          _ ≤ 2 ^ iterTower d x * 2 ^ c := Nat.mul_le_mul_left _ hc
      calc 2 ^ iterTower d x + c
          ≤ 2 ^ iterTower d x * 2 ^ c := hmul
        _ = 2 ^ (iterTower d x + c) := (Nat.pow_add 2 (iterTower d x) c).symm
        _ ≤ 2 ^ iterTower d (x + c) := Nat.pow_le_pow_right (by omega) (iterExp_add_shift d x c)

private theorem iterExp_compose : ∀ (d₁ d₂ x : Nat), iterExp d₂ (iterExp d₁ x) = iterExp (d₁ + d₂) x
  | d₁, 0, x => by simp [iterExp, iterTower]
  | d₁, d₂ + 1, x => by
      have ih := iterExp_compose d₁ d₂ x
      change 2 ^ iterExp d₂ (iterExp d₁ x) = 2 ^ iterExp (d₁ + d₂) x
      rw [ih]

private theorem iterExp_two_mul_le (d x : Nat) : 2 * iterExp d x ≤ iterExp (d + 1) x :=
  two_mul_le_two_pow (iterExp d x)

private theorem iterExp_const_mul_le (k d x : Nat) : k * iterExp d x ≤ iterExp (d + 1) (x + k) := by
  have hk : k ≤ 2 ^ k := le_two_pow_self k
  have hy : iterExp d x ≤ 2 ^ iterExp d x := le_two_pow_self _
  calc k * iterExp d x
      ≤ 2 ^ k * 2 ^ iterExp d x := Nat.mul_le_mul hk hy
    _ = 2 ^ (iterExp d x + k) := by rw [← Nat.pow_add, Nat.add_comm]
    _ ≤ 2 ^ iterExp d (x + k) := Nat.pow_le_pow_right (by omega) (iterExp_add_shift d x k)
    _ = iterExp (d + 1) (x + k) := rfl

private theorem mul_le_iterExp_one (a b : Nat) : a * b ≤ iterExp 1 (a + b) := by
  calc a * b ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul (le_two_pow_self a) (le_two_pow_self b)
    _ = 2 ^ (a + b) := (Nat.pow_add 2 a b).symm
    _ = iterExp 1 (a + b) := rfl

private theorem poly_le_iterExp_two (c d x : Nat) :
    c * (x + 1) ^ d ≤ iterExp 2 (x + c + d + 2) := by
  have h1 : (x + 1) ^ d ≤ (2 ^ (x + 1)) ^ d := Nat.pow_le_pow_left (le_two_pow_self (x + 1)) d
  have h2 : (2 ^ (x + 1)) ^ d = 2 ^ ((x + 1) * d) := (Nat.pow_mul 2 (x + 1) d).symm
  have hmul_c : c * (x + 1) ^ d ≤ 2 ^ (c + (x + 1) * d) := by
    calc c * (x + 1) ^ d
        ≤ 2 ^ c * 2 ^ ((x + 1) * d) := Nat.mul_le_mul (le_two_pow_self c) (Nat.le_trans h1 (le_of_eq h2))
      _ = 2 ^ (c + (x + 1) * d) := (Nat.pow_add 2 c ((x + 1) * d)).symm
  have hexp : c + (x + 1) * d ≤ 2 ^ (x + c + d + 2) := by
    have hxd : (x + 1) * d ≤ 2 ^ (x + 1 + d) := mul_le_iterExp_one (x + 1) d
    have hc : c ≤ 2 ^ c := le_two_pow_self c
    have ha1 : 2 ^ c ≤ 2 ^ (x + c + d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have ha2 : 2 ^ (x + 1 + d) ≤ 2 ^ (x + c + d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    calc c + (x + 1) * d
        ≤ 2 ^ (x + c + d + 1) + 2 ^ (x + c + d + 1) := Nat.add_le_add (Nat.le_trans hc ha1) (Nat.le_trans hxd ha2)
      _ = 2 ^ (x + c + d + 2) := by
          rw [show x + c + d + 2 = (x + c + d + 1) + 1 by omega, Nat.pow_succ]; omega
  calc c * (x + 1) ^ d
      ≤ 2 ^ (c + (x + 1) * d) := hmul_c
    _ ≤ 2 ^ (2 ^ (x + c + d + 2)) := Nat.pow_le_pow_right (by omega) hexp
    _ = iterExp 2 (x + c + d + 2) := rfl

private theorem pow_pow_le_iterExp_four (a d t : Nat) :
    a ^ (d ^ t) ≤ iterExp 4 (a + d + t + 2) := by
  have ha : a ≤ 2 ^ a := le_two_pow_self a
  have hdt : d ^ t ≤ 2 ^ (d * t) := by
    calc d ^ t ≤ (2 ^ d) ^ t := Nat.pow_le_pow_left (le_two_pow_self d) t
      _ = 2 ^ (d * t) := (Nat.pow_mul 2 d t).symm
  have ha1 : a ^ (d ^ t) ≤ 2 ^ (a * d ^ t) := by
    calc a ^ (d ^ t) ≤ (2 ^ a) ^ (d ^ t) := Nat.pow_le_pow_left ha _
      _ = 2 ^ (a * d ^ t) := (Nat.pow_mul 2 a _).symm
  have hprod : a * d ^ t ≤ 2 ^ (a + 2 ^ (d * t)) := by
    calc a * d ^ t ≤ 2 ^ a * 2 ^ (2 ^ (d * t)) := Nat.mul_le_mul ha (Nat.le_trans hdt (le_two_pow_self _))
      _ = 2 ^ (a + 2 ^ (d * t)) := (Nat.pow_add 2 a _).symm
  have hdt_add : a + 2 ^ (d * t) ≤ 2 ^ (2 ^ (a + d + t + 2)) := by
    have hdt_in : d * t ≤ 2 ^ (d + t) := mul_le_iterExp_one d t
    have hpow2 : 2 ^ (d * t) ≤ 2 ^ (2 ^ (d + t)) := Nat.pow_le_pow_right (by omega) hdt_in
    have ha_in : a ≤ 2 ^ (2 ^ (a + d + t + 1)) :=
      Nat.le_trans (le_two_pow_self a) (Nat.pow_le_pow_right (by omega)
        (Nat.le_trans (le_two_pow_self _) (Nat.pow_le_pow_right (by omega) (by omega))))
    have hb_in : 2 ^ (2 ^ (d + t)) ≤ 2 ^ (2 ^ (a + d + t + 1)) :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
    calc a + 2 ^ (d * t)
        ≤ 2 ^ (2 ^ (a + d + t + 1)) + 2 ^ (2 ^ (a + d + t + 1)) :=
          Nat.add_le_add ha_in (Nat.le_trans hpow2 hb_in)
      _ = 2 ^ (2 ^ (a + d + t + 1) + 1) := by rw [Nat.pow_succ]; omega
      _ ≤ 2 ^ (2 ^ (a + d + t + 2)) := by
          apply Nat.pow_le_pow_right (by omega)
          have h1 : 1 ≤ 2 ^ (a + d + t + 1) := Nat.one_le_pow _ _ (by omega)
          rw [show a + d + t + 2 = (a + d + t + 1) + 1 by omega, Nat.pow_succ]
          omega
  calc a ^ (d ^ t)
      ≤ 2 ^ (a * d ^ t) := ha1
    _ ≤ 2 ^ (2 ^ (a + 2 ^ (d * t))) := Nat.pow_le_pow_right (by omega) hprod
    _ ≤ 2 ^ (2 ^ (2 ^ (2 ^ (a + d + t + 2)))) :=
        Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hdt_add)
    _ = iterExp 4 (a + d + t + 2) := rfl

/-- Elementary data-flow witness for `StackStmt n` (`garlandMeasure ≤ 1`): linear-or-`iterExp`
per-register size bound and uniform `iterExp` total-step bound. -/
structure ElemDFWitness {n : Nat} (P : StackStmt n) : Type where
  -- Tower height `depth` in `iterExp depth`.
  depth : Nat
  -- Additive padding `shift` inside `iterExp`.
  shift : Nat
  -- Register-by-register data-flow-indexed elementary bound.
  out_le : ∀ (s : StackState n) (j : Fin n),
    let df := dfAnalyze P
    (evalStackStmt P s j).length ≤
      linSum df.mat j s +
      (if polySum df.mat j s == 0 && !(df.constPush j) then 0
       else iterExp depth (polySum df.mat j s + shift))
  -- Uniform elementary step-count bound.
  step_le : ∀ s : StackState n,
    evalStackSteps P s ≤ iterExp depth (totalStackLen s + shift)

/-- Existence of an `ElemDFWitness` for `P`. -/
def ElemDFSpec {n : Nat} (P : StackStmt n) : Prop := Nonempty (ElemDFWitness P)

private theorem elemDF_totalStackLen_le {n : Nat} {P : StackStmt n} (w : ElemDFWitness P) :
    ∃ d sh : Nat, ∀ s : StackState n,
      totalStackLen (evalStackStmt P s) ≤ iterExp d (totalStackLen s + sh) := by
  refine ⟨w.depth + 2, w.shift + n + 2, fun s => ?_⟩
  unfold totalStackLen
  have hle : ∀ j : Fin n, (evalStackStmt P s j).length ≤
      iterExp (w.depth + 1) (totalStackLen s + w.shift + 1) := by
    intro j
    have hj := w.out_le s j
    dsimp only at hj
    have hL := linSum_le_total (dfAnalyze P).mat j s
    have hP := polySum_le_total (dfAnalyze P).mat j s
    have hif : (if polySum (dfAnalyze P).mat j s == 0 && !(dfAnalyze P).constPush j then 0
        else iterExp w.depth (polySum (dfAnalyze P).mat j s + w.shift)) ≤
        iterExp w.depth (totalStackLen s + w.shift) := by
      by_cases hc : (polySum (dfAnalyze P).mat j s == 0 && !(dfAnalyze P).constPush j) = true
      · simp [hc]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact iterExp_mono_arg (Nat.add_le_add_right hP w.shift)
    have hT : totalStackLen s ≤ iterExp w.depth (totalStackLen s + w.shift) :=
      Nat.le_trans (Nat.le_add_right _ w.shift) (iterExp_mono_depth (Nat.zero_le w.depth))
    calc (evalStackStmt P s j).length
        ≤ linSum (dfAnalyze P).mat j s +
            (if polySum (dfAnalyze P).mat j s == 0 && !(dfAnalyze P).constPush j then 0
             else iterExp w.depth (polySum (dfAnalyze P).mat j s + w.shift)) := hj
      _ ≤ iterExp w.depth (totalStackLen s + w.shift) +
            iterExp w.depth (totalStackLen s + w.shift) := Nat.add_le_add (Nat.le_trans hL hT) hif
      _ = 2 * iterExp w.depth (totalStackLen s + w.shift) := by omega
      _ ≤ iterExp (w.depth + 1) (totalStackLen s + w.shift) := iterExp_two_mul_le _ _
      _ ≤ iterExp (w.depth + 1) (totalStackLen s + w.shift + 1) := iterExp_mono_arg (by omega)
  calc ((List.finRange n).map fun j => (evalStackStmt P s j).length).sum
      ≤ ((List.finRange n).map fun _ =>
          iterExp (w.depth + 1) (totalStackLen s + w.shift + 1)).sum := sum_finRange_map_le _ _ hle
    _ = n * iterExp (w.depth + 1) (totalStackLen s + w.shift + 1) := by
        rw [sum_list_const_eq, List.length_finRange]
    _ ≤ iterExp (w.depth + 2) (totalStackLen s + w.shift + 1 + n) := iterExp_const_mul_le _ _ _
    _ ≤ iterExp (w.depth + 2) (totalStackLen s + (w.shift + n + 2)) := iterExp_mono_arg (by omega)

private theorem elemDF_of_polyDF {n : Nat} {P : StackStmt n} (h : PolyDFSpec P) :
    ElemDFSpec P := by
  rcases h with ⟨w⟩
  let sh := w.cOut + w.dOut + w.kConst + w.cStep + w.dStep + 5
  refine ⟨⟨2, sh, fun s j => ?_, fun s => ?_⟩⟩
  · have hj := w.out_le s j
    dsimp only at hj
    by_cases hcz : (polySum (dfAnalyze P).mat j s == 0 && !(dfAnalyze P).constPush j) = true
    · simp only [hcz, ↓reduceIte, Nat.add_zero]
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcz
      simpa [hcz.1, hcz.2] using hj
    · simp only [hcz, Bool.false_eq_true, ↓reduceIte]
      have hpoly_le : polySum (dfAnalyze P).mat j s *
            (w.cOut * (polySum (dfAnalyze P).mat j s + 1) ^ w.dOut) +
            (if (dfAnalyze P).constPush j then w.kConst else 0) ≤
          (w.cOut + w.kConst + 1) * (polySum (dfAnalyze P).mat j s + 1) ^ (w.dOut + 1) := by
        set Pm := polySum (dfAnalyze P).mat j s
        have h1 : Pm * (w.cOut * (Pm + 1) ^ w.dOut) ≤ w.cOut * (Pm + 1) ^ (w.dOut + 1) := by
          calc Pm * (w.cOut * (Pm + 1) ^ w.dOut)
              ≤ (Pm + 1) * (w.cOut * (Pm + 1) ^ w.dOut) := Nat.mul_le_mul_right _ (Nat.le_succ Pm)
            _ = w.cOut * ((Pm + 1) ^ w.dOut * (Pm + 1)) := by ac_rfl
            _ = w.cOut * (Pm + 1) ^ (w.dOut + 1) := by rw [Nat.pow_succ]
        have h2 : (if (dfAnalyze P).constPush j then w.kConst else 0) ≤
            w.kConst * (Pm + 1) ^ (w.dOut + 1) := by
          have hk : (if (dfAnalyze P).constPush j then w.kConst else 0) ≤ w.kConst := by
            by_cases hc : (dfAnalyze P).constPush j = true <;> simp [hc]
          exact Nat.le_trans hk (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _)))
        calc Pm * (w.cOut * (Pm + 1) ^ w.dOut) +
              (if (dfAnalyze P).constPush j then w.kConst else 0)
            ≤ w.cOut * (Pm + 1) ^ (w.dOut + 1) + w.kConst * (Pm + 1) ^ (w.dOut + 1) :=
              Nat.add_le_add h1 h2
          _ = (w.cOut + w.kConst) * (Pm + 1) ^ (w.dOut + 1) := (Nat.add_mul _ _ _).symm
          _ ≤ (w.cOut + w.kConst + 1) * (Pm + 1) ^ (w.dOut + 1) :=
              Nat.mul_le_mul_right _ (Nat.le_succ _)
      have hiter : (w.cOut + w.kConst + 1) * (polySum (dfAnalyze P).mat j s + 1) ^ (w.dOut + 1) ≤
          iterExp 2 (polySum (dfAnalyze P).mat j s + sh) := by
        refine Nat.le_trans (poly_le_iterExp_two (w.cOut + w.kConst + 1) (w.dOut + 1) _) ?_
        apply iterExp_mono_arg
        dsimp only [sh]
        omega
      omega
  · refine Nat.le_trans (w.step_le s) (Nat.le_trans (poly_le_iterExp_two w.cStep w.dStep _) ?_)
    apply iterExp_mono_arg
    dsimp only [sh]
    omega

private theorem elemDF_ifTop {n : Nat} (r : Fin n) {pE p₀ p₁ : StackStmt n}
    (hE : ElemDFSpec pE) (h₀ : ElemDFSpec p₀) (h₁ : ElemDFSpec p₁) :
    ElemDFSpec (.ifTop r pE p₀ p₁) := by
  rcases hE with ⟨wE⟩; rcases h₀ with ⟨w₀⟩; rcases h₁ with ⟨w₁⟩
  let d := max wE.depth (max w₀.depth w₁.depth) + 1
  let sh := max wE.shift (max w₀.shift w₁.shift) + 1
  refine ⟨⟨d, sh, fun s j => ?_, fun s => ?_⟩⟩
  · have liftBranch : ∀ {q : StackStmt n} (wq : ElemDFWitness q),
        dfMatLe (dfAnalyze q).mat (dfAnalyze (.ifTop r pE p₀ p₁)).mat →
        (∀ j, (dfAnalyze q).constPush j = true →
          (dfAnalyze (.ifTop r pE p₀ p₁)).constPush j = true) →
        wq.depth + 1 ≤ d → wq.shift ≤ sh →
        (evalStackStmt q s j).length ≤
          linSum (dfAnalyze (.ifTop r pE p₀ p₁)).mat j s +
          (if polySum (dfAnalyze (.ifTop r pE p₀ p₁)).mat j s == 0 &&
              !(dfAnalyze (.ifTop r pE p₀ p₁)).constPush j then 0
           else iterExp d (polySum (dfAnalyze (.ifTop r pE p₀ p₁)).mat j s + sh)) := by
      intro q wq hmat hcp hd hsh
      have hq := wq.out_le s j
      dsimp only at hq
      obtain ⟨hL, hP⟩ := linSum_mono_add_polySum hmat j s
      set Pb := polySum (dfAnalyze (.ifTop r pE p₀ p₁)).mat j s
      by_cases hcz : (Pb == 0 && !(dfAnalyze (.ifTop r pE p₀ p₁)).constPush j) = true
      · simp only [hcz, ↓reduceIte, Nat.add_zero]
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcz
        have hPb0 : Pb = 0 := hcz.1
        have hPq0 : polySum (dfAnalyze q).mat j s = 0 := by omega
        have hcq : (dfAnalyze q).constPush j = false := by
          by_contra hct
          exact absurd (hcp j (Bool.eq_true_of_not_eq_false hct)) (by simp [hcz.2])
        simp only [hPq0, hcq, beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte,
          Nat.add_zero] at hq
        omega
      · simp only [hcz, Bool.false_eq_true, ↓reduceIte]
        have hif : (if polySum (dfAnalyze q).mat j s == 0 && !(dfAnalyze q).constPush j then 0
            else iterExp wq.depth (polySum (dfAnalyze q).mat j s + wq.shift)) ≤
            iterExp wq.depth (Pb + sh) := by
          by_cases hc : (polySum (dfAnalyze q).mat j s == 0 && !(dfAnalyze q).constPush j) = true
          · simp [hc]
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            exact iterExp_mono_arg (Nat.add_le_add hP hsh)
        have hPb_le : Pb ≤ iterExp wq.depth (Pb + sh) :=
          Nat.le_trans (Nat.le_add_right Pb sh) (iterExp_mono_depth (Nat.zero_le wq.depth))
        have hsum : Pb + iterExp wq.depth (Pb + sh) ≤ iterExp d (Pb + sh) :=
          Nat.le_trans (by
            calc Pb + iterExp wq.depth (Pb + sh)
                ≤ iterExp wq.depth (Pb + sh) + iterExp wq.depth (Pb + sh) :=
                  Nat.add_le_add_right hPb_le _
              _ = 2 * iterExp wq.depth (Pb + sh) := by omega
              _ ≤ iterExp (wq.depth + 1) (Pb + sh) := iterExp_two_mul_le _ _)
            (iterExp_mono_depth hd)
        omega
    have hmE := dfMatLe_join_left (dfAnalyze pE).mat (matJoin (dfAnalyze p₀).mat (dfAnalyze p₁).mat)
    have hm₀ := dfMatLe_trans (dfMatLe_join_left (dfAnalyze p₀).mat (dfAnalyze p₁).mat)
      (dfMatLe_join_right (dfAnalyze pE).mat (matJoin (dfAnalyze p₀).mat (dfAnalyze p₁).mat))
    have hm₁ := dfMatLe_trans (dfMatLe_join_right (dfAnalyze p₀).mat (dfAnalyze p₁).mat)
      (dfMatLe_join_right (dfAnalyze pE).mat (matJoin (dfAnalyze p₀).mat (dfAnalyze p₁).mat))
    simp only [evalStackStmt]
    cases s r with
    | nil => exact liftBranch wE hmE (fun _ h => by simp [dfAnalyze, h]) (by omega) (by omega)
    | cons b _ =>
        cases b with
        | false => exact liftBranch w₀ hm₀ (fun _ h => by simp [dfAnalyze, h]) (by omega) (by omega)
        | true => exact liftBranch w₁ hm₁ (fun _ h => by simp [dfAnalyze, h]) (by omega) (by omega)
  · have stepBranch : ∀ {q : StackStmt n} (wq : ElemDFWitness q),
        wq.depth + 1 ≤ d → wq.shift + 1 ≤ sh →
        evalStackSteps q s + 1 ≤ iterExp d (totalStackLen s + sh) := by
      intro q wq hd hsh
      have h1 : 1 ≤ iterExp wq.depth (totalStackLen s + sh) := by
        cases hwd : wq.depth with
        | zero => simp only [iterExp, iterTower]; omega
        | succ _ => exact iterExp_pos _ _ (by omega)
      calc evalStackSteps q s + 1
          ≤ iterExp wq.depth (totalStackLen s + wq.shift) + 1 := Nat.add_le_add_right (wq.step_le s) 1
        _ ≤ iterExp wq.depth (totalStackLen s + sh) + iterExp wq.depth (totalStackLen s + sh) :=
            Nat.add_le_add (iterExp_mono_arg (by omega)) h1
        _ = 2 * iterExp wq.depth (totalStackLen s + sh) := by omega
        _ ≤ iterExp (wq.depth + 1) (totalStackLen s + sh) := iterExp_two_mul_le _ _
        _ ≤ iterExp d (totalStackLen s + sh) := iterExp_mono_depth hd
    unfold evalStackSteps
    simp only [evalStackWithSteps]
    cases s r with
    | nil => exact stepBranch wE (by omega) (by omega)
    | cons b _ =>
        cases b with
        | false => exact stepBranch w₀ (by omega) (by omega)
        | true => exact stepBranch w₁ (by omega) (by omega)

private theorem elemDF_seq {n : Nat} {p₁ p₂ : StackStmt n}
    (h₁ : ElemDFSpec p₁) (h₂ : ElemDFSpec p₂) :
    ElemDFSpec (.seq p₁ p₂) := by
  rcases h₁ with ⟨w₁⟩; rcases h₂ with ⟨w₂⟩
  obtain ⟨dT1, shT1, hLen1⟩ := elemDF_totalStackLen_le w₁
  let M₁ := (dfAnalyze p₁).mat
  let M₂ := (dfAnalyze p₂).mat
  let C₁ := (dfAnalyze p₁).constPush
  let C₂ := (dfAnalyze p₂).constPush
  let M := matMul M₁ M₂
  let C := (dfAnalyze (.seq p₁ p₂)).constPush
  let sh_in := w₁.shift + n + 2
  let d_poly := w₁.depth + 2
  let sh_out := sh_in + w₂.shift + 2
  let d_out := max (d_poly + w₂.depth + 2) (max (max dT1 w₁.depth + w₂.depth + 2) 1)
  refine ⟨⟨d_out, sh_out + shT1 + w₂.shift + 2, fun s j => ?_, fun s => ?_⟩⟩
  · let s₁ := evalStackStmt p₁ s
    have h2 : (evalStackStmt p₂ s₁ j).length ≤
        linSum M₂ j s₁ +
        (if polySum M₂ j s₁ == 0 && !(C₂ j) then 0
         else iterExp w₂.depth (polySum M₂ j s₁ + w₂.shift)) := w₂.out_le s₁ j
    have hC₁_to_C : ∀ m : Fin n, C₁ m = true → M₂ m j ≠ .zero → C j = true := by
      intro m hm hmat
      simp only [C, dfAnalyze, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
        bne_iff_ne, ne_eq, List.mem_finRange, true_and]
      exact Or.inr ⟨m, hm, hmat⟩
    have hC₂_to_C : C₂ j = true → C j = true := fun h => by simp [C, dfAnalyze, C₂, h]
    have h1 : linSum M₂ j s₁ ≤
        ((List.finRange n).map fun m =>
          (if M₂ m j == .one then linSum M₁ m s else 0) +
          (if M₂ m j == .one then
            (if polySum M₁ m s == 0 && !(C₁ m) then 0 else iterExp w₁.depth (polySum M₁ m s + w₁.shift))
           else 0)).sum := by
      unfold linSum
      apply sum_finRange_map_le
      intro m
      by_cases hm : (M₂ m j == .one) = true
      · simp only [hm, ↓reduceIte]
        exact w₁.out_le s m
      · simp [hm]
    rw [sum_list_map_add] at h1
    have hA_lin : ((List.finRange n).map fun m => if M₂ m j == .one then linSum M₁ m s else 0).sum ≤
        linSum M j s + n * polySum M j s := linSum_matMul_one_le M₁ M₂ j s
    have hpoly_mono_m : ∀ m : Fin n, M₂ m j ≠ .zero → polySum M₁ m s ≤ polySum M j s := by
      intro m hm
      unfold polySum
      apply sum_finRange_map_le
      intro i
      by_cases hi : M₁ i m = .inf
      · have hinf : M i j = .inf := matMul_eq_inf_of_inf_left M₁ M₂ hi hm
        simp [hi, hinf]
      · simp [hi]
    have hlin_poly_m : ∀ m : Fin n, M₂ m j = .inf → linSum M₁ m s + polySum M₁ m s ≤ polySum M j s := by
      intro m hm
      unfold linSum polySum
      rw [← sum_list_map_add]
      apply sum_finRange_map_le
      intro i
      by_cases hnz : M₁ i m = .zero
      · simp [hnz]
      · have hinf : M i j = .inf := matMul_eq_inf_of_inf_right M₁ M₂ hnz hm
        cases hi : M₁ i m <;> simp [hinf]
    set P := polySum M j s
    by_cases hcz : (P == 0 && !(C j)) = true
    · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcz
      have hP0 : P = 0 := hcz.1
      have hCj0 : C j = false := hcz.2
      have hA_if0 : ((List.finRange n).map fun m =>
          if M₂ m j == .one then
            (if polySum M₁ m s == 0 && !(C₁ m) then 0 else iterExp w₁.depth (polySum M₁ m s + w₁.shift))
          else 0).sum = 0 := by
        have hz : ∀ m : Fin n, (if M₂ m j == .one then
            (if polySum M₁ m s == 0 && !(C₁ m) then 0 else iterExp w₁.depth (polySum M₁ m s + w₁.shift))
            else 0) = 0 := by
          intro m
          by_cases hm : (M₂ m j == .one) = true
          · have hm_eq := beq_iff_eq.mp hm
            have hpm0 : polySum M₁ m s = 0 := by
              have := hpoly_mono_m m (by simp [hm_eq])
              change polySum M₁ m s ≤ P at this
              omega
            have hcm0 : C₁ m = false := by
              by_contra hct
              exact absurd (hC₁_to_C m (Bool.eq_true_of_not_eq_false hct) (by simp [hm_eq])) (by simp [hCj0])
            simp [hm, hpm0, hcm0]
          · simp [hm]
        calc _ = ((List.finRange n).map fun _ => 0).sum := by
                congr 1; exact List.map_congr_left fun m _ => hz m
          _ = 0 := by rw [sum_list_const_eq, Nat.mul_zero]
      have hpoly_s1_0 : polySum M₂ j s₁ = 0 := by
        unfold polySum
        have hz : ∀ m : Fin n, (if M₂ m j == .inf then (s₁ m).length else 0) = 0 := by
          intro m
          by_cases hm : (M₂ m j == .inf) = true
          · have hm_eq := beq_iff_eq.mp hm
            have hlp := hlin_poly_m m hm_eq
            change linSum M₁ m s + polySum M₁ m s ≤ P at hlp
            have hlm0 : linSum M₁ m s = 0 := by omega
            have hpm0 : polySum M₁ m s = 0 := by omega
            have hcm0 : C₁ m = false := by
              by_contra hct
              exact absurd (hC₁_to_C m (Bool.eq_true_of_not_eq_false hct) (by simp [hm_eq])) (by simp [hCj0])
            have hm1 : (evalStackStmt p₁ s m).length ≤
                linSum M₁ m s +
                (if polySum M₁ m s == 0 && !(C₁ m) then 0
                 else iterExp w₁.depth (polySum M₁ m s + w₁.shift)) := w₁.out_le s m
            simp only [hlm0, hpm0, hcm0, beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte,
              Nat.add_zero] at hm1
            have : (s₁ m).length = 0 := by change (evalStackStmt p₁ s m).length = 0; omega
            simp [hm, this]
          · simp [hm]
        calc _ = ((List.finRange n).map fun _ => 0).sum := by
                congr 1; exact List.map_congr_left fun m _ => hz m
          _ = 0 := by rw [sum_list_const_eq, Nat.mul_zero]
      have hC20 : C₂ j = false := by
        by_contra hct
        exact absurd (hC₂_to_C (Bool.eq_true_of_not_eq_false hct)) (by simp [hCj0])
      simp only [evalStackStmt, dfAnalyze]
      change (evalStackStmt p₂ s₁ j).length ≤ linSum M j s +
        (if P == 0 && !(C j) then 0 else _)
      simp only [hP0, hCj0, beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte, Nat.add_zero]
      have h1' : linSum M₂ j s₁ ≤ linSum M j s := by
        rw [hA_if0, Nat.add_zero] at h1
        rw [hP0, Nat.mul_zero, Nat.add_zero] at hA_lin
        exact Nat.le_trans h1 hA_lin
      dsimp only [M₂, C₂] at h1' h2 hpoly_s1_0 hC20
      simp only [hpoly_s1_0, hC20, beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte,
        Nat.add_zero] at h2
      omega
    · simp only [evalStackStmt, dfAnalyze]
      change (evalStackStmt p₂ s₁ j).length ≤ linSum M j s +
        (if P == 0 && !(C j) then 0 else iterExp d_out (P + (sh_out + shT1 + w₂.shift + 2)))
      simp only [hcz, Bool.false_eq_true, ↓reduceIte]
      have hA_if : ((List.finRange n).map fun m =>
          if M₂ m j == .one then
            (if polySum M₁ m s == 0 && !(C₁ m) then 0 else iterExp w₁.depth (polySum M₁ m s + w₁.shift))
          else 0).sum ≤ n * iterExp w₁.depth (P + w₁.shift) := by
        calc _ ≤ ((List.finRange n).map fun _ => iterExp w₁.depth (P + w₁.shift)).sum := by
              apply sum_finRange_map_le
              intro m
              by_cases hm : (M₂ m j == .one) = true
              · simp only [hm, ↓reduceIte]
                by_cases hzm : (polySum M₁ m s == 0 && !(C₁ m)) = true
                · simp [hzm]
                · simp only [hzm, Bool.false_eq_true, ↓reduceIte]
                  exact iterExp_mono_arg (Nat.add_le_add_right (hpoly_mono_m m (by simp [beq_iff_eq.mp hm])) _)
              · simp [hm]
          _ = n * iterExp w₁.depth (P + w₁.shift) := by rw [sum_list_const_eq, List.length_finRange]
      have hpoly_s1 : polySum M₂ j s₁ ≤ iterExp (w₁.depth + 2) (P + sh_in) := by
        have hm_le : ∀ m : Fin n, (if M₂ m j == .inf then (s₁ m).length else 0) ≤
            P + iterExp w₁.depth (P + w₁.shift) := by
          intro m
          by_cases hm : (M₂ m j == .inf) = true
          · simp only [hm, ↓reduceIte]
            have hm_eq := beq_iff_eq.mp hm
            have hlp := hlin_poly_m m hm_eq
            have hw1 : (s₁ m).length ≤
                linSum M₁ m s +
                (if polySum M₁ m s == 0 && !(C₁ m) then 0
                 else iterExp w₁.depth (polySum M₁ m s + w₁.shift)) := w₁.out_le s m
            have hL_le : linSum M₁ m s ≤ P := Nat.le_trans (Nat.le_add_right _ _) hlp
            have hP_le : polySum M₁ m s ≤ P := Nat.le_trans (Nat.le_add_left _ _) hlp
            have hif : (if polySum M₁ m s == 0 && !(C₁ m) then 0 else
                iterExp w₁.depth (polySum M₁ m s + w₁.shift)) ≤ iterExp w₁.depth (P + w₁.shift) := by
              by_cases hc : (polySum M₁ m s == 0 && !(C₁ m)) = true
              · simp [hc]
              · simp only [hc, Bool.false_eq_true, ↓reduceIte]
                exact iterExp_mono_arg (Nat.add_le_add_right hP_le _)
            omega
          · simp [hm]
        have hsum : polySum M₂ j s₁ ≤ n * (P + iterExp w₁.depth (P + w₁.shift)) := by
          unfold polySum
          calc _ ≤ ((List.finRange n).map fun _ => P + iterExp w₁.depth (P + w₁.shift)).sum :=
                sum_finRange_map_le _ _ hm_le
            _ = n * (P + iterExp w₁.depth (P + w₁.shift)) := by
                rw [sum_list_const_eq, List.length_finRange]
        have hP_le : P ≤ iterExp w₁.depth (P + w₁.shift) :=
          Nat.le_trans (Nat.le_add_right P w₁.shift) (iterExp_mono_depth (Nat.zero_le w₁.depth))
        calc polySum M₂ j s₁
            ≤ n * (2 * iterExp w₁.depth (P + w₁.shift)) := Nat.le_trans hsum (Nat.mul_le_mul_left n (by omega))
          _ ≤ n * iterExp (w₁.depth + 1) (P + w₁.shift) := Nat.mul_le_mul_left n (iterExp_two_mul_le _ _)
          _ ≤ iterExp (w₁.depth + 2) (P + w₁.shift + n) := iterExp_const_mul_le _ _ _
          _ ≤ iterExp (w₁.depth + 2) (P + sh_in) := iterExp_mono_arg (by dsimp only [sh_in]; omega)
      have hterm2 : (if polySum M₂ j s₁ == 0 && !(C₂ j) then 0
          else iterExp w₂.depth (polySum M₂ j s₁ + w₂.shift)) ≤
          iterExp (d_poly + w₂.depth) (P + sh_out) := by
        by_cases hc : (polySum M₂ j s₁ == 0 && !(C₂ j)) = true
        · simp [hc]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          calc iterExp w₂.depth (polySum M₂ j s₁ + w₂.shift)
              ≤ iterExp w₂.depth (iterExp d_poly (P + sh_in) + w₂.shift) :=
                  iterExp_mono_arg (Nat.add_le_add_right hpoly_s1 _)
            _ ≤ iterExp w₂.depth (iterExp d_poly (P + sh_in + w₂.shift)) :=
                  iterExp_mono_arg (iterExp_add_shift d_poly _ _)
            _ = iterExp (d_poly + w₂.depth) (P + sh_in + w₂.shift) := iterExp_compose _ _ _
            _ ≤ iterExp (d_poly + w₂.depth) (P + sh_out) := iterExp_mono_arg (by dsimp only [sh_out]; omega)
      have hP_n : n * P ≤ iterExp 1 (P + sh_out) :=
        Nat.le_trans (mul_le_iterExp_one n P) (iterExp_mono_arg (by dsimp only [sh_out, sh_in]; omega))
      have hA_if_le : n * iterExp w₁.depth (P + w₁.shift) ≤ iterExp (w₁.depth + 1) (P + sh_out) :=
        Nat.le_trans (iterExp_const_mul_le n w₁.depth (P + w₁.shift))
          (iterExp_mono_arg (by dsimp only [sh_out, sh_in]; omega))
      set big := iterExp (d_poly + w₂.depth) (P + sh_out)
      have h1_le : n * P ≤ big := Nat.le_trans hP_n (iterExp_mono_depth (by dsimp only [d_poly]; omega))
      have h2_le : n * iterExp w₁.depth (P + w₁.shift) ≤ big :=
        Nat.le_trans hA_if_le (iterExp_mono_depth (by dsimp only [d_poly]; omega))
      have hsum_big : n * P + n * iterExp w₁.depth (P + w₁.shift) + big ≤
          iterExp d_out (P + (sh_out + shT1 + w₂.shift + 2)) := by
        calc n * P + n * iterExp w₁.depth (P + w₁.shift) + big
            ≤ big + big + big := by omega
          _ ≤ 2 * (2 * big) := by omega
          _ ≤ 2 * iterExp (d_poly + w₂.depth + 1) (P + sh_out) :=
              Nat.mul_le_mul_left 2 (iterExp_two_mul_le _ _)
          _ ≤ iterExp (d_poly + w₂.depth + 2) (P + sh_out) := by
              -- wait: `d_out ≥ d_poly + w₂.depth + 1`? Make `d_out` use `+ 2`!
              exact iterExp_two_mul_le _ _
          _ ≤ iterExp d_out (P + (sh_out + shT1 + w₂.shift + 2)) := by
              exact Nat.le_trans (iterExp_mono_depth (by dsimp only [d_out]; omega))
                (iterExp_mono_arg (by omega))
      omega
  · rw [evalStackSteps_seq]
    have hs1 := w₁.step_le s
    have hs2 := w₂.step_le (evalStackStmt p₁ s)
    have hlen1 := hLen1 s
    have hbig : evalStackSteps p₂ (evalStackStmt p₁ s) ≤
        iterExp (dT1 + w₂.depth) (totalStackLen s + shT1 + w₂.shift) := by
      calc evalStackSteps p₂ (evalStackStmt p₁ s)
          ≤ iterExp w₂.depth (totalStackLen (evalStackStmt p₁ s) + w₂.shift) := hs2
        _ ≤ iterExp w₂.depth (iterExp dT1 (totalStackLen s + shT1) + w₂.shift) :=
            iterExp_mono_arg (Nat.add_le_add_right hlen1 _)
        _ ≤ iterExp w₂.depth (iterExp dT1 (totalStackLen s + shT1 + w₂.shift)) :=
            iterExp_mono_arg (iterExp_add_shift _ _ _)
        _ = iterExp (dT1 + w₂.depth) (totalStackLen s + shT1 + w₂.shift) := iterExp_compose _ _ _
    set D := max dT1 w₁.depth + w₂.depth
    set SH := sh_out + shT1 + w₂.shift + 2
    have h1 : evalStackSteps p₁ s ≤ iterExp D (totalStackLen s + SH) :=
      Nat.le_trans hs1 (Nat.le_trans (iterExp_mono_arg (by dsimp only [SH, sh_out, sh_in]; omega))
        (iterExp_mono_depth (by dsimp only [D]; omega)))
    have h2 : evalStackSteps p₂ (evalStackStmt p₁ s) ≤ iterExp D (totalStackLen s + SH) :=
      Nat.le_trans hbig (Nat.le_trans (iterExp_mono_arg (by dsimp only [SH]; omega))
        (iterExp_mono_depth (by dsimp only [D]; omega)))
    calc evalStackSteps p₁ s + evalStackSteps p₂ (evalStackStmt p₁ s)
        ≤ 2 * iterExp D (totalStackLen s + SH) := by omega
      _ ≤ iterExp (D + 1) (totalStackLen s + SH) := iterExp_two_mul_le _ _
      _ ≤ iterExp d_out (totalStackLen s + SH) := iterExp_mono_depth (by dsimp only [d_out, D]; omega)

private theorem elemDF_loop_branching {n : Nat} (r : Fin n) {body : StackStmt n}
    (hb : PolyDFSpec body) (hbc : hasBranchingCycle (dfAnalyze body).mat = true) :
    ElemDFSpec (.loop r body) := by
  rcases hb with ⟨wb⟩
  let df := dfAnalyze body
  let B := df.mat
  let C := df.constPush
  let df' := loopDFAnalysis r df
  let M' := df'.mat
  let cStepB := max wb.cOut 1 + wb.kConst + 1
  let dStepB := max wb.dOut 2 + 1
  let K := n * cStepB + 1
  -- Uniform polynomial single-step growth over any backward-closed set `S` (or all registers)
  have polyStepSet : ∀ (S : Fin n → Bool)
      (hclosed : ∀ u m : Fin n, S m = true → B u m ≠ .zero → S u = true)
      (u : StackState n),
      let sumS := fun st : StackState n => ((List.finRange n).map fun i => if S i then (st i).length else 0).sum
      K * (sumS (evalStackStmt body u) + 1) ≤ (K * (sumS u + 1)) ^ dStepB := by
    intro S hclosed u sumS
    have hm_le : ∀ m : Fin n, (if S m then (evalStackStmt body u m).length else 0) ≤
        cStepB * (sumS u + 1) ^ dStepB := by
      intro m
      by_cases hm : S m = true
      · simp only [hm, ↓reduceIte]
        have hout : (evalStackStmt body u m).length ≤
            linSum B m u + polySum B m u * (wb.cOut * (polySum B m u + 1) ^ wb.dOut) +
              (if C m then wb.kConst else 0) := wb.out_le u m
        have hLP : linSum B m u + polySum B m u ≤ sumS u := by
          unfold linSum polySum sumS
          rw [← sum_list_map_add]
          apply sum_finRange_map_le
          intro i
          by_cases hnz : B i m = .zero
          · simp [hnz]
          · have hSi := hclosed i m hm hnz
            cases hi : B i m <;> simp [hSi]
        have hL : linSum B m u ≤ 1 * (sumS u + 1) ^ dStepB := by
          rw [Nat.one_mul]
          exact Nat.le_trans (Nat.le_add_right _ _)
            (Nat.le_trans hLP (Nat.le_trans (Nat.le_succ _)
              (Nat.le_self_pow (by dsimp only [dStepB]; omega) _)))
        have hP : polySum B m u * (wb.cOut * (polySum B m u + 1) ^ wb.dOut) ≤
            wb.cOut * (sumS u + 1) ^ dStepB := by
          have hP_le : polySum B m u ≤ sumS u := Nat.le_trans (Nat.le_add_left _ _) hLP
          calc polySum B m u * (wb.cOut * (polySum B m u + 1) ^ wb.dOut)
              ≤ sumS u * (wb.cOut * (sumS u + 1) ^ wb.dOut) := poly_mono_eval hP_le
            _ ≤ (sumS u + 1) * (wb.cOut * (sumS u + 1) ^ wb.dOut) :=
                Nat.mul_le_mul_right _ (Nat.le_succ _)
            _ = wb.cOut * ((sumS u + 1) ^ wb.dOut * (sumS u + 1)) := by ac_rfl
            _ = wb.cOut * (sumS u + 1) ^ (wb.dOut + 1) := by rw [Nat.pow_succ]
            _ ≤ wb.cOut * (sumS u + 1) ^ dStepB :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [dStepB]; omega))
        have hK : (if C m then wb.kConst else 0) ≤ wb.kConst * (sumS u + 1) ^ dStepB := by
          have hk : (if C m then wb.kConst else 0) ≤ wb.kConst := by
            by_cases hc : C m = true <;> simp [hc]
          exact Nat.le_trans hk (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _)))
        have hsum_c : 1 + wb.cOut + wb.kConst ≤ cStepB := by dsimp only [cStepB]; omega
        calc (evalStackStmt body u m).length
            ≤ 1 * (sumS u + 1) ^ dStepB + wb.cOut * (sumS u + 1) ^ dStepB +
                wb.kConst * (sumS u + 1) ^ dStepB := by omega
          _ = (1 + wb.cOut + wb.kConst) * (sumS u + 1) ^ dStepB := by
              rw [Nat.add_mul, Nat.add_mul]
          _ ≤ cStepB * (sumS u + 1) ^ dStepB := Nat.mul_le_mul_right _ hsum_c
      · simp [hm]
    have hsum : sumS (evalStackStmt body u) ≤ n * cStepB * (sumS u + 1) ^ dStepB := by
      calc sumS (evalStackStmt body u)
          ≤ ((List.finRange n).map fun _ => cStepB * (sumS u + 1) ^ dStepB).sum :=
            sum_finRange_map_le _ _ hm_le
        _ = n * (cStepB * (sumS u + 1) ^ dStepB) := by rw [sum_list_const_eq, List.length_finRange]
        _ = n * cStepB * (sumS u + 1) ^ dStepB := by rw [Nat.mul_assoc]
    have h1pow : 1 ≤ (sumS u + 1) ^ dStepB := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hK_le : K * (sumS (evalStackStmt body u) + 1) ≤ K ^ 2 * (sumS u + 1) ^ dStepB := by
      have hsucc : sumS (evalStackStmt body u) + 1 ≤ K * (sumS u + 1) ^ dStepB := by
        dsimp only [K]
        calc sumS (evalStackStmt body u) + 1
            ≤ n * cStepB * (sumS u + 1) ^ dStepB + 1 * (sumS u + 1) ^ dStepB :=
              Nat.add_le_add hsum (by simpa using h1pow)
          _ = (n * cStepB + 1) * (sumS u + 1) ^ dStepB := (Nat.add_mul _ _ _).symm
      calc K * (sumS (evalStackStmt body u) + 1)
          ≤ K * (K * (sumS u + 1) ^ dStepB) := Nat.mul_le_mul_left K hsucc
        _ = K ^ 2 * (sumS u + 1) ^ dStepB := by rw [Nat.pow_two, Nat.mul_assoc]
    have hpowK : K ^ 2 ≤ K ^ dStepB :=
      Nat.pow_le_pow_right (by dsimp only [K]; omega) (by dsimp only [dStepB]; omega)
    calc K * (sumS (evalStackStmt body u) + 1)
        ≤ K ^ dStepB * (sumS u + 1) ^ dStepB := Nat.le_trans hK_le (Nat.mul_le_mul_right _ hpowK)
      _ = (K * (sumS u + 1)) ^ dStepB := (Nat.mul_pow K _ dStepB).symm
  have iterPhi : ∀ (S : Fin n → Bool)
      (hclosed : ∀ u m : Fin n, S m = true → B u m ≠ .zero → S u = true)
      (s : StackState n) (t : Nat),
      let sumS := fun st : StackState n => ((List.finRange n).map fun i => if S i then (st i).length else 0).sum
      K * (sumS (iterEval body t s) + 1) ≤ (K * (sumS s + 1)) ^ (dStepB ^ t) := by
    intro S hclosed s t sumS
    induction t with
    | zero => simp [iterEval]
    | succ t iht =>
        simp only [iterEval]
        have hstep := polyStepSet S hclosed (iterEval body t s)
        have hpow : (K * (sumS (iterEval body t s) + 1)) ^ dStepB ≤
            ((K * (sumS s + 1)) ^ (dStepB ^ t)) ^ dStepB := Nat.pow_le_pow_left iht dStepB
        calc K * (sumS (evalStackStmt body (iterEval body t s)) + 1)
            ≤ (K * (sumS (iterEval body t s) + 1)) ^ dStepB := hstep
          _ ≤ ((K * (sumS s + 1)) ^ (dStepB ^ t)) ^ dStepB := hpow
          _ = (K * (sumS s + 1)) ^ (dStepB ^ (t + 1)) := by rw [← Nat.pow_mul, Nat.pow_succ]
  let sh := K + dStepB + wb.cStep + wb.dStep + 8
  refine ⟨⟨11, sh, fun s j => ?_, fun s => ?_⟩⟩
  · have hMjj : M' j j = .inf := by
      dsimp only [M', df', loopDFAnalysis, df]
      simp [hbc]
    have hMrj : M' r j = .inf := by
      dsimp only [M', df', loopDFAnalysis, df]
      simp [hbc]
    have hsr_le : (s r).length ≤ polySum M' j s := by
      unfold polySum
      simpa [hMrj] using list_sum_le_of_mem_finRange r (fun i => if M' i j == .inf then (s i).length else 0)
    have hsj_le : (s j).length ≤ polySum M' j s := by
      unfold polySum
      simpa [hMjj] using list_sum_le_of_mem_finRange j (fun i => if M' i j == .inf then (s i).length else 0)
    by_cases hP0 : (polySum M' j s == 0 && !(df'.constPush j)) = true
    · dsimp only [M', df', df] at hP0 hsr_le hsj_le ⊢
      simp only [evalStackStmt_loop, dfAnalyze]
      simp only [hP0, ↓reduceIte, Nat.add_zero]
      simp only [Bool.and_eq_true, beq_iff_eq] at hP0
      have hsr0 : (s r).length = 0 := by omega
      have hsj0 : (s j).length = 0 := by omega
      simp [hsr0, iterEval, hsj0]
    · dsimp only [M', df', df] at hP0 hsr_le hsj_le ⊢
      simp only [evalStackStmt_loop, dfAnalyze]
      simp only [hP0, Bool.false_eq_true, ↓reduceIte]
      let S : Fin n → Bool := fun i => (i == j) || reachMat B i j
      have hclosed : ∀ u m : Fin n, S m = true → B u m ≠ .zero → S u = true := by
        intro u m hm hum
        simp only [S, Bool.or_eq_true, beq_iff_eq] at hm ⊢
        rcases hm with rfl | hmj
        · exact Or.inr (reachMat_of_ne_zero hum)
        · exact Or.inr (reachMat_step_left hum hmj)
      let sumS := fun st : StackState n => ((List.finRange n).map fun i => if S i then (st i).length else 0).sum
      have hsumS_le : sumS s ≤ polySum M' j s := by
        unfold sumS polySum
        apply sum_finRange_map_le
        intro i
        by_cases hi : S i = true
        · have hMi : M' i j = .inf := by
            dsimp only [M', df', loopDFAnalysis, df, B]
            simp only [S, Bool.or_eq_true, beq_iff_eq] at hi
            rcases hi with rfl | hij
            · simp [hbc]
            · dsimp only [df, B] at hij; simp [hbc, hij]
          simp [hi, hMi]
        · simp [hi]
      have hj_le_sum : (iterEval body (s r).length s j).length ≤ K * (sumS (iterEval body (s r).length s) + 1) := by
        have hj_mem : (iterEval body (s r).length s j).length ≤ sumS (iterEval body (s r).length s) := by
          unfold sumS
          have hSj : S j = true := by simp [S]
          simpa [hSj] using list_sum_le_of_mem_finRange j
            (fun i => if S i then (iterEval body (s r).length s i).length else 0)
        have hK1 : 1 ≤ K := by dsimp only [K]; omega
        calc (iterEval body (s r).length s j).length
            ≤ sumS (iterEval body (s r).length s) + 1 := Nat.le_succ_of_le hj_mem
          _ ≤ K * (sumS (iterEval body (s r).length s) + 1) := Nat.le_mul_of_pos_left _ hK1
      have hphi := iterPhi S hclosed s (s r).length
      change K * (sumS (iterEval body (s r).length s) + 1) ≤ (K * (sumS s + 1)) ^ (dStepB ^ (s r).length) at hphi
      have harg_le : K * (sumS s + 1) ≤ iterExp 1 (polySum M' j s + K + 1) :=
        Nat.le_trans (mul_le_iterExp_one K (sumS s + 1)) (iterExp_mono_arg (by omega))
      have hpow_b : (K * (sumS s + 1)) ^ (dStepB ^ (s r).length) ≤
          (iterExp 1 (polySum M' j s + K + 1)) ^ (dStepB ^ (polySum M' j s)) :=
        Nat.le_trans (Nat.pow_le_pow_left harg_le _)
          (Nat.pow_le_pow_right (iterExp_pos 1 _ (by omega))
            (Nat.pow_le_pow_right (by dsimp only [dStepB]; omega) hsr_le))
      have hfin := Nat.le_trans (Nat.le_trans hj_le_sum (Nat.le_trans hphi hpow_b))
        (pow_pow_le_iterExp_four (iterExp 1 (polySum M' j s + K + 1)) dStepB (polySum M' j s))
      have hcoll : iterExp 4 (iterExp 1 (polySum M' j s + K + 1) + dStepB + polySum M' j s + 2) ≤
          iterExp 11 (polySum M' j s + sh) := by
        have hstep1 : iterExp 1 (polySum M' j s + K + 1) + dStepB + polySum M' j s + 2 ≤
            iterExp 2 (polySum M' j s + sh) := by
          have hd : dStepB + polySum M' j s + 2 ≤ iterExp 1 (polySum M' j s + sh) :=
            Nat.le_trans (by change _ ≤ _ + (K + dStepB + wb.cStep + wb.dStep + 8); omega)
              (le_two_pow_self _)
          have ha := iterExp_mono_arg (d := 1)
            (by change _ ≤ _ + (K + dStepB + wb.cStep + wb.dStep + 8); omega :
              polySum M' j s + K + 1 ≤ polySum M' j s + sh)
          exact Nat.le_trans (by omega : iterExp 1 (polySum M' j s + K + 1) + dStepB + polySum M' j s + 2 ≤
              2 * iterExp 1 (polySum M' j s + sh)) (iterExp_two_mul_le 1 _)
        exact Nat.le_trans (iterExp_mono_arg hstep1)
          (Nat.le_trans (le_of_eq (iterExp_compose 2 4 _)) (iterExp_mono_depth (by omega)))
      exact Nat.le_trans hfin (Nat.le_trans hcoll (Nat.le_add_left _ _))
  · rw [evalStackSteps_loop]
    have hclosed_all : ∀ u m : Fin n, (fun _ : Fin n => true) m = true → B u m ≠ .zero → true = true :=
      fun _ _ _ _ => rfl
    have htot_eq : ∀ st : StackState n,
        ((List.finRange n).map fun i => if (fun _ : Fin n => true) i then (st i).length else 0).sum =
        totalStackLen st := fun _ => rfl
    have hlen_k : ∀ k : Nat, k ≤ (s r).length →
        totalStackLen (iterEval body k s) ≤ iterExp 6 (totalStackLen s + K + dStepB + 3) := by
      intro k hk
      have hphi : K * (totalStackLen (iterEval body k s) + 1) ≤
          (K * (totalStackLen s + 1)) ^ (dStepB ^ k) :=
        iterPhi (fun _ => true) hclosed_all s k
      have hK1 : 1 ≤ K := by dsimp only [K]; omega
      have hle : totalStackLen (iterEval body k s) ≤ K * (totalStackLen (iterEval body k s) + 1) :=
        Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ hK1)
      have hkr : k ≤ totalStackLen s := Nat.le_trans hk (len_le_totalStackLen s r)
      have harg : K * (totalStackLen s + 1) ≤ iterExp 1 (totalStackLen s + K + 1) :=
        Nat.le_trans (mul_le_iterExp_one K (totalStackLen s + 1)) (iterExp_mono_arg (by omega))
      have hpow_b : (K * (totalStackLen s + 1)) ^ (dStepB ^ k) ≤
          (iterExp 1 (totalStackLen s + K + 1)) ^ (dStepB ^ totalStackLen s) :=
        Nat.le_trans (Nat.pow_le_pow_left harg _)
          (Nat.pow_le_pow_right (iterExp_pos 1 _ (by omega))
            (Nat.pow_le_pow_right (by dsimp only [dStepB]; omega) hkr))
      have h4 := Nat.le_trans (Nat.le_trans hle (Nat.le_trans hphi hpow_b))
        (pow_pow_le_iterExp_four (iterExp 1 (totalStackLen s + K + 1)) dStepB (totalStackLen s))
      calc totalStackLen (iterEval body k s)
          ≤ iterExp 4 (iterExp 1 (totalStackLen s + K + 1) + dStepB + totalStackLen s + 2) := h4
        _ ≤ iterExp 4 (iterExp 2 (totalStackLen s + K + dStepB + 3)) := by
            apply iterExp_mono_arg
            have hd : dStepB + totalStackLen s + 2 ≤ iterExp 1 (totalStackLen s + K + dStepB + 3) :=
              Nat.le_trans (by omega : dStepB + totalStackLen s + 2 ≤ totalStackLen s + K + dStepB + 3)
                (le_two_pow_self _)
            have ha := iterExp_mono_arg (d := 1) (by omega : totalStackLen s + K + 1 ≤ totalStackLen s + K + dStepB + 3)
            exact Nat.le_trans (by omega : iterExp 1 (totalStackLen s + K + 1) + dStepB + totalStackLen s + 2 ≤
                2 * iterExp 1 (totalStackLen s + K + dStepB + 3)) (iterExp_two_mul_le 1 _)
        _ = iterExp 6 (totalStackLen s + K + dStepB + 3) := iterExp_compose 2 4 _
    have hiter_steps : ∀ k : Nat, k ≤ (s r).length →
        iterEvalSteps body k s ≤
          k * iterExp 8 (totalStackLen s + K + dStepB + wb.cStep + wb.dStep + 5) := by
      intro k hk
      induction k with
      | zero => simp [iterEvalSteps]
      | succ k ihk =>
          simp only [iterEvalSteps]
          have ihk' := ihk (Nat.le_trans (Nat.le_succ k) hk)
          have hlk := hlen_k k (Nat.le_trans (Nat.le_succ k) hk)
          have hstep : evalStackSteps body (iterEval body k s) ≤
              iterExp 8 (totalStackLen s + K + dStepB + wb.cStep + wb.dStep + 5) := by
            calc evalStackSteps body (iterEval body k s)
                ≤ wb.cStep * (totalStackLen (iterEval body k s) + 1) ^ wb.dStep := wb.step_le _
              _ ≤ iterExp 2 (totalStackLen (iterEval body k s) + wb.cStep + wb.dStep + 2) :=
                  poly_le_iterExp_two wb.cStep wb.dStep _
              _ ≤ iterExp 2 (iterExp 6 (totalStackLen s + K + dStepB + 3) + (wb.cStep + wb.dStep + 2)) :=
                  iterExp_mono_arg (by omega)
              _ ≤ iterExp 2 (iterExp 6 (totalStackLen s + K + dStepB + 3 + (wb.cStep + wb.dStep + 2))) :=
                  iterExp_mono_arg (iterExp_add_shift 6 _ _)
              _ ≤ iterExp 2 (iterExp 6 (totalStackLen s + K + dStepB + wb.cStep + wb.dStep + 5)) :=
                  iterExp_mono_arg (iterExp_mono_arg (by omega))
              _ = iterExp 8 (totalStackLen s + K + dStepB + wb.cStep + wb.dStep + 5) :=
                  iterExp_compose 6 2 _
          rw [Nat.succ_mul]
          omega
    have hsr : (s r).length ≤ iterExp 8 (totalStackLen s + sh) :=
      Nat.le_trans (len_le_totalStackLen s r)
        (Nat.le_trans (Nat.le_add_right _ sh) (iterExp_mono_depth (Nat.zero_le 8)))
    have hstep_b : iterExp 8 (totalStackLen s + K + dStepB + wb.cStep + wb.dStep + 5) ≤
        iterExp 8 (totalStackLen s + sh) := iterExp_mono_arg (by dsimp only [sh]; omega)
    have hprod : (s r).length * iterExp 8 (totalStackLen s + K + dStepB + wb.cStep + wb.dStep + 5) ≤
        iterExp 10 (totalStackLen s + sh) := by
      calc (s r).length * iterExp 8 (totalStackLen s + K + dStepB + wb.cStep + wb.dStep + 5)
          ≤ iterExp 8 (totalStackLen s + sh) * iterExp 8 (totalStackLen s + sh) :=
            Nat.mul_le_mul hsr hstep_b
        _ ≤ iterExp 1 (2 * iterExp 8 (totalStackLen s + sh)) := by
            simpa [Nat.two_mul] using mul_le_iterExp_one (iterExp 8 (totalStackLen s + sh))
              (iterExp 8 (totalStackLen s + sh))
        _ ≤ iterExp 1 (iterExp 9 (totalStackLen s + sh)) :=
            iterExp_mono_arg (iterExp_two_mul_le 8 _)
        _ = iterExp 10 (totalStackLen s + sh) := iterExp_compose 9 1 _
    have h1 : 1 ≤ iterExp 10 (totalStackLen s + sh) := iterExp_pos 10 _ (by omega)
    calc iterEvalSteps body (s r).length s + 1
        ≤ iterExp 10 (totalStackLen s + sh) + iterExp 10 (totalStackLen s + sh) :=
          Nat.add_le_add (Nat.le_trans (hiter_steps (s r).length le_rfl) hprod) h1
      _ = 2 * iterExp 10 (totalStackLen s + sh) := by omega
      _ ≤ iterExp 11 (totalStackLen s + sh) := iterExp_two_mul_le 10 _

private theorem elemDF_loop_acyclic {n : Nat} (r : Fin n) {body : StackStmt n}
    (hb : ElemDFSpec body) (hbc : hasBranchingCycle (dfAnalyze body).mat = false) :
    ElemDFSpec (.loop r body) := by
  rcases hb with ⟨wb⟩
  let df := dfAnalyze body
  let B := df.mat
  let C := df.constPush
  let df' := loopDFAnalysis r df
  let M' := df'.mat
  have hRank : ∀ rank : Nat, ∃ dR shR : Nat,
      ∀ (j : Fin n), reachEqCount B j ≤ rank → ∀ (s : StackState n) (t : Nat), t ≤ (s r).length →
        (iterEval body t s j).length ≤
          linSum M' j s + (if polySum M' j s == 0 then 0 else iterExp dR (polySum M' j s + shR)) := by
    intro rank
    induction rank with
    | zero =>
        refine ⟨0, 0, fun j hj => ?_⟩
        exfalso; have hpos := reachEqCount_pos B j; omega
    | succ rk ih =>
        obtain ⟨dPrev, shPrev, hPrev⟩ := ih
        let dStep := dPrev + wb.depth + 3
        let shStep := shPrev + n + wb.shift + 4
        let dNew := max dPrev (dStep + 4)
        let shNew := max shPrev (shStep + n + 4)
        refine ⟨dNew, shNew, fun j hj s t ht => ?_⟩
        by_cases hle_rk : reachEqCount B j ≤ rk
        · have hprev := hPrev j hle_rk s t ht
          by_cases hP0 : (polySum M' j s == 0) = true
          · simp only [hP0, ↓reduceIte] at hprev ⊢; exact hprev
          · simp only [hP0, Bool.false_eq_true, ↓reduceIte] at hprev ⊢
            have hsh_le : polySum M' j s + shPrev ≤ polySum M' j s + shNew := by
              change _ ≤ polySum M' j s + max shPrev (shStep + n + 4); omega
            have hd_le : dPrev ≤ dNew := by change dPrev ≤ max dPrev (dStep + 4); omega
            have hle := Nat.le_trans (iterExp_mono_arg hsh_le) (iterExp_mono_depth hd_le)
            omega
        · have earlierBound : ∀ (u : Fin n) (t' : Nat), t' ≤ (s r).length →
              reachMat B u j = true → reachMat B j u = false →
              (iterEval body t' s u).length ≤ iterExp (dPrev + 1) (polySum M' j s + shPrev) := by
            intro u t' ht' huj hju
            have hlt : reachEqCount B u ≤ rk := by
              have := reachEqCount_lt_of_strict B huj hju; omega
            have hu := hPrev u hlt s t' ht'
            have hsum_le : linSum M' u s + polySum M' u s ≤ polySum M' j s := by
              unfold linSum polySum; rw [← sum_list_map_add]
              apply sum_finRange_map_le; intro w
              by_cases hw : M' w u = .zero
              · simp [hw]
              · have hinf : M' w j = .inf := loopDFAnalysis_strict_lift r df hbc huj hju hw
                cases hwu : M' w u <;> simp [hinf]
            have hL : linSum M' u s ≤ iterExp dPrev (polySum M' j s + shPrev) :=
              Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hsum_le)
                (Nat.le_trans (Nat.le_add_right _ shPrev) (iterExp_mono_depth (Nat.zero_le dPrev)))
            have hP : (if polySum M' u s == 0 then 0 else iterExp dPrev (polySum M' u s + shPrev)) ≤
                iterExp dPrev (polySum M' j s + shPrev) := by
              by_cases hpu : (polySum M' u s == 0) = true
              · simp [hpu]
              · simp only [hpu, Bool.false_eq_true, ↓reduceIte]
                exact iterExp_mono_arg (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left _ _) hsum_le) _)
            calc (iterEval body t' s u).length
                ≤ 2 * iterExp dPrev (polySum M' j s + shPrev) := by omega
              _ ≤ iterExp (dPrev + 1) (polySum M' j s + shPrev) := iterExp_two_mul_le _ _
          have stepIncBound : ∀ (m : Fin n) (t' : Nat), t' ≤ (s r).length →
              ((m = j) ∨ (reachMat B m j = true ∧ reachMat B j m = true)) →
              linSum B m (iterEval body t' s) ≤
                (if isSingletonSCC B j then (iterEval body t' s m).length else
                  ((List.finRange n).map fun i =>
                    if ((i == j) || (reachMat B i j && reachMat B j i)) && (B i m == .one)
                    then (iterEval body t' s i).length else 0).sum) +
                iterExp (dPrev + 2) (polySum M' j s + shPrev + n) ∧
              polySum B m (iterEval body t' s) ≤
                iterExp (dPrev + 2) (polySum M' j s + shPrev + n) := by
            intro m t' ht' hm
            have hb := loop_scc_stepInc_bound hbc j (fun u huj hju => earlierBound u t' ht' huj hju) hm
            have hcm := iterExp_const_mul_le n (dPrev + 1) (polySum M' j s + shPrev)
            change _ ≤ iterExp (dPrev + 2) (polySum M' j s + shPrev + n) at hcm
            dsimp only [B] at hb ⊢
            exact ⟨Nat.le_trans hb.1 (Nat.add_le_add_left hcm _), Nat.le_trans hb.2 hcm⟩
          have mStepBound : ∀ (m : Fin n) (t' : Nat), t' < (s r).length →
              ((m = j) ∨ (reachMat B m j = true ∧ reachMat B j m = true)) →
              (iterEval body (t' + 1) s m).length ≤
                (if isSingletonSCC B j then (iterEval body t' s m).length else
                  ((List.finRange n).map fun i =>
                    if ((i == j) || (reachMat B i j && reachMat B j i)) && (B i m == .one)
                    then (iterEval body t' s i).length else 0).sum) +
                iterExp dStep (polySum M' j s + shStep) := by
            intro m t' ht' hm
            simp only [iterEval]
            have hout : (evalStackStmt body (iterEval body t' s) m).length ≤
                linSum B m (iterEval body t' s) +
                (if polySum B m (iterEval body t' s) == 0 && !(C m) then 0
                 else iterExp wb.depth (polySum B m (iterEval body t' s) + wb.shift)) :=
              wb.out_le (iterEval body t' s) m
            obtain ⟨hL, hP⟩ := stepIncBound m t' (Nat.le_of_lt ht') hm
            have hif : (if polySum B m (iterEval body t' s) == 0 && !(C m) then 0
                else iterExp wb.depth (polySum B m (iterEval body t' s) + wb.shift)) ≤
                iterExp (dPrev + 2 + wb.depth) (polySum M' j s + shPrev + n + wb.shift) := by
              by_cases hc : (polySum B m (iterEval body t' s) == 0 && !(C m)) = true
              · simp [hc]
              · simp only [hc, Bool.false_eq_true, ↓reduceIte]
                calc iterExp wb.depth (polySum B m (iterEval body t' s) + wb.shift)
                    ≤ iterExp wb.depth (iterExp (dPrev + 2) (polySum M' j s + shPrev + n) + wb.shift) :=
                        iterExp_mono_arg (Nat.add_le_add_right hP _)
                  _ ≤ iterExp wb.depth (iterExp (dPrev + 2) (polySum M' j s + shPrev + n + wb.shift)) :=
                        iterExp_mono_arg (iterExp_add_shift (dPrev + 2) _ _)
                  _ = iterExp (dPrev + 2 + wb.depth) (polySum M' j s + shPrev + n + wb.shift) :=
                        iterExp_compose _ _ _
            have h1 : iterExp (dPrev + 2) (polySum M' j s + shPrev + n) ≤
                iterExp (dPrev + wb.depth + 2) (polySum M' j s + shStep) :=
              Nat.le_trans (iterExp_mono_depth (by omega))
                (iterExp_mono_arg (by change _ ≤ polySum M' j s + (shPrev + n + wb.shift + 4); omega))
            have h2 : iterExp (dPrev + 2 + wb.depth) (polySum M' j s + shPrev + n + wb.shift) ≤
                iterExp (dPrev + wb.depth + 2) (polySum M' j s + shStep) :=
              Nat.le_trans (iterExp_mono_depth (by omega))
                (iterExp_mono_arg (by change _ ≤ polySum M' j s + (shPrev + n + wb.shift + 4); omega))
            have hadd : iterExp (dPrev + 2) (polySum M' j s + shPrev + n) +
                (if polySum B m (iterEval body t' s) == 0 && !(C m) then 0
                 else iterExp wb.depth (polySum B m (iterEval body t' s) + wb.shift)) ≤
                iterExp dStep (polySum M' j s + shStep) := by
              have h2mul := iterExp_two_mul_le (dPrev + wb.depth + 2) (polySum M' j s + shStep)
              change _ ≤ iterExp dStep (polySum M' j s + shStep) at h2mul
              omega
            omega
          by_cases hs : isSingletonSCC B j = true
          · by_cases hdep : hasDepOnEarlierOrConst B C j = true
            · have hr_inf : M' r j = .inf := by
                dsimp only [M', df', loopDFAnalysis, df, B, C] at hbc hs hdep ⊢
                simp only [hbc, Bool.false_eq_true, ↓reduceIte, hs, hdep]
                by_cases hrj : r = j
                · subst hrj; simp
                · have hne : (r == j) = false := beq_false_of_ne hrj
                  simp [hne]
              have hsr_le : (s r).length ≤ polySum M' j s := by
                unfold polySum
                simpa [hr_inf] using list_sum_le_of_mem_finRange r
                  (fun i => if M' i j == .inf then (s i).length else 0)
              have hiter_j : ∀ t' : Nat, t' ≤ (s r).length →
                  (iterEval body t' s j).length ≤
                    (s j).length + t' * iterExp dStep (polySum M' j s + shStep) := by
                intro t' ht'
                induction t' with
                | zero => simp [iterEval]
                | succ t' iht' =>
                    have hprev_t := iht' (Nat.le_trans (Nat.le_succ t') ht')
                    have hstep := mStepBound j t' ht' (Or.inl rfl)
                    simp only [hs, ↓reduceIte] at hstep
                    rw [Nat.succ_mul]; omega
              have ht_p' : t * iterExp dStep (polySum M' j s + shStep) ≤
                  iterExp (dStep + 2) (polySum M' j s + shStep) := by
                have hts : t ≤ polySum M' j s := Nat.le_trans ht hsr_le
                have ht_e : t ≤ iterExp dStep (polySum M' j s + shStep) :=
                  Nat.le_trans hts (Nat.le_trans (Nat.le_add_right _ shStep) (iterExp_mono_depth (Nat.zero_le _)))
                calc t * iterExp dStep (polySum M' j s + shStep)
                    ≤ iterExp dStep (polySum M' j s + shStep) * iterExp dStep (polySum M' j s + shStep) :=
                      Nat.mul_le_mul_right _ ht_e
                  _ ≤ iterExp 1 (2 * iterExp dStep (polySum M' j s + shStep)) := by
                      simpa [Nat.two_mul] using mul_le_iterExp_one (iterExp dStep (polySum M' j s + shStep))
                        (iterExp dStep (polySum M' j s + shStep))
                  _ ≤ iterExp 1 (iterExp (dStep + 1) (polySum M' j s + shStep)) :=
                      iterExp_mono_arg (iterExp_two_mul_le dStep _)
                  _ = iterExp (dStep + 2) (polySum M' j s + shStep) := iterExp_compose _ 1 _
              by_cases hjr : j = r
              · subst hjr
                by_cases hP0 : (polySum M' j s == 0) = true
                · have hP0' : polySum M' j s = 0 := beq_iff_eq.mp hP0
                  have ht0 : t = 0 := by omega
                  simp [ht0, iterEval, hP0', show (s j).length = 0 by omega]
                · simp only [hP0, Bool.false_eq_true, ↓reduceIte]
                  have h1 := hiter_j t ht
                  have hs_e : (s j).length ≤ iterExp (dStep + 2) (polySum M' j s + shStep) :=
                    Nat.le_trans hsr_le (Nat.le_trans (Nat.le_add_right _ shStep) (iterExp_mono_depth (Nat.zero_le _)))
                  have hcomb : (s j).length + t * iterExp dStep (polySum M' j s + shStep) ≤
                      iterExp dNew (polySum M' j s + shNew) := by
                    calc _ ≤ 2 * iterExp (dStep + 2) (polySum M' j s + shStep) := by omega
                      _ ≤ iterExp (dStep + 3) (polySum M' j s + shStep) := iterExp_two_mul_le _ _
                      _ ≤ iterExp dNew (polySum M' j s + shNew) :=
                          Nat.le_trans (iterExp_mono_arg (by dsimp only [shNew]; omega))
                            (iterExp_mono_depth (by dsimp only [dNew]; omega))
                  omega
              · have hs_lin : (s j).length ≤ linSum M' j s := by
                  unfold linSum
                  have hjj : M' j j = .one := by
                    dsimp only [M', df', loopDFAnalysis, df, B] at hbc hs ⊢
                    have hne : (j == r) = false := beq_false_of_ne hjr
                    simp [hbc, hs, hne]
                  simpa [hjj] using list_sum_le_of_mem_finRange j
                    (fun i => if M' i j == .one then (s i).length else 0)
                by_cases hP0 : (polySum M' j s == 0) = true
                · have hP0' : polySum M' j s = 0 := beq_iff_eq.mp hP0
                  have ht0 : t = 0 := by omega
                  simp [ht0, iterEval, hP0', hs_lin]
                · simp only [hP0, Bool.false_eq_true, ↓reduceIte]
                  have h1 := hiter_j t ht
                  have hfin : t * iterExp dStep (polySum M' j s + shStep) ≤
                      iterExp dNew (polySum M' j s + shNew) :=
                    Nat.le_trans ht_p' (Nat.le_trans (iterExp_mono_arg (by dsimp only [shNew]; omega))
                      (iterExp_mono_depth (by dsimp only [dNew]; omega)))
                  omega
            · have hconst_j : ∀ t' : Nat, (iterEval body t' s j).length ≤ (s j).length := by
                intro t'
                induction t' with
                | zero => exact le_rfl
                | succ t' iht' =>
                    simp only [iterEval]
                    obtain ⟨hcj, hpoly0, hlin_j⟩ :=
                      loop_singleton_noDep_step_aux hbc j (Bool.eq_false_iff.mpr hdep) (iterEval body t' s)
                    have hout : (evalStackStmt body (iterEval body t' s) j).length ≤
                        linSum B j (iterEval body t' s) +
                        (if polySum B j (iterEval body t' s) == 0 && !(C j) then 0 else
                          iterExp wb.depth (polySum B j (iterEval body t' s) + wb.shift)) :=
                      wb.out_le (iterEval body t' s) j
                    dsimp only [df, B, C] at hout
                    simp only [hcj, Bool.not_false, hpoly0, beq_self_eq_true, Bool.and_self, ↓reduceIte,
                      Nat.add_zero] at hout
                    exact Nat.le_trans hout (Nat.le_trans hlin_j iht')
              have hlin_sj : (s j).length ≤ linSum M' j s := by
                unfold linSum
                have hndep := Bool.eq_false_iff.mpr hdep
                have hjj : M' j j = .one := by
                  dsimp only [M', df', loopDFAnalysis, df, B, C] at hbc hs hndep ⊢
                  simp [hbc, hs, hndep]
                simpa [hjj] using list_sum_le_of_mem_finRange j
                  (fun i => if M' i j == .one then (s i).length else 0)
              exact Nat.le_trans (hconst_j t) (Nat.le_trans hlin_sj (Nat.le_add_right _ _))
          · let inSCC : Fin n → Bool := fun m => (m == j) || (reachMat B m j && reachMat B j m)
            let sccSum : StackState n → Nat := fun u =>
              ((List.finRange n).map fun m => if inSCC m then (u m).length else 0).sum
            have hscc_s_le : sccSum s ≤ polySum M' j s := by
              unfold sccSum polySum; apply sum_finRange_map_le; intro m
              by_cases hm : inSCC m = true
              · have hm_inf : M' m j = .inf := by
                  dsimp only [M', df', loopDFAnalysis, df, B] at hbc hs ⊢
                  simp only [hbc, Bool.false_eq_true, ↓reduceIte, hs]
                  simp only [inSCC, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
                  dsimp only [df, B] at hm
                  rcases hm with rfl | ⟨hmj, _⟩ <;> simp [*]
                simp [hm, hm_inf]
              · simp [hm]
            have hj_le_scc : ∀ u : StackState n, (u j).length ≤ sccSum u := fun u => by
              unfold sccSum; have hji : inSCC j = true := by simp [inSCC]
              simpa [hji] using list_sum_le_of_mem_finRange j (fun m => if inSCC m then (u m).length else 0)
            by_cases hscc_dep : sccHasDep B C j = true
            · have hr_inf : M' r j = .inf := by
                dsimp only [M', df', loopDFAnalysis, df, B, C] at hbc hs hscc_dep ⊢
                simp [hbc, hs, hscc_dep]
              have hsr_le : (s r).length ≤ polySum M' j s := by
                unfold polySum; simpa [hr_inf] using list_sum_le_of_mem_finRange r
                  (fun i => if M' i j == .inf then (s i).length else 0)
              have hscc_iter : ∀ t' : Nat, t' ≤ (s r).length →
                  sccSum (iterEval body t' s) ≤
                    sccSum s + t' * (n * iterExp dStep (polySum M' j s + shStep)) := by
                intro t' ht'
                induction t' with
                | zero => simp [iterEval]
                | succ t' iht' =>
                    have hprev_t := iht' (Nat.le_trans (Nat.le_succ t') ht')
                    have hstep_sum : sccSum (iterEval body (t' + 1) s) ≤
                        ((List.finRange n).map fun m =>
                          if inSCC m then
                            ((List.finRange n).map fun i =>
                              if inSCC i && (B i m == .one) then (iterEval body t' s i).length else 0).sum +
                              iterExp dStep (polySum M' j s + shStep)
                          else 0).sum := by
                      unfold sccSum; apply sum_finRange_map_le; intro m
                      by_cases hm : inSCC m = true
                      · simp only [hm, ↓reduceIte]
                        have hm' : m = j ∨ (reachMat B m j = true ∧ reachMat B j m = true) := by
                          simpa [inSCC] using hm
                        simpa [hs, inSCC] using mStepBound m t' ht' hm'
                      · simp [hm]
                    have hsplit_sum : ((List.finRange n).map fun m =>
                        if inSCC m then
                          ((List.finRange n).map fun i =>
                            if inSCC i && (B i m == .one) then (iterEval body t' s i).length else 0).sum +
                            iterExp dStep (polySum M' j s + shStep)
                        else 0).sum ≤
                        sccSum (iterEval body t' s) + n * iterExp dStep (polySum M' j s + shStep) := by
                      have hrew : ((List.finRange n).map fun m =>
                          if inSCC m then
                            ((List.finRange n).map fun i =>
                              if inSCC i && (B i m == .one) then (iterEval body t' s i).length else 0).sum +
                              iterExp dStep (polySum M' j s + shStep)
                          else 0).sum =
                          ((List.finRange n).map fun m =>
                            if inSCC m then ((List.finRange n).map fun i =>
                              if inSCC i && (B i m == .one) then (iterEval body t' s i).length else 0).sum else 0).sum +
                          ((List.finRange n).map fun m =>
                            if inSCC m then iterExp dStep (polySum M' j s + shStep) else 0).sum := by
                        rw [← sum_list_map_add]; congr 1
                        exact List.map_congr_left fun m _ => by by_cases hm : inSCC m = true <;> simp [hm]
                      rw [hrew]
                      exact Nat.add_le_add (polyDF_loop_scc_sum_exchange B hbc j (iterEval body t' s))
                        (sum_finRange_const_le _ _)
                    rw [Nat.succ_mul]; omega
              by_cases hP0 : (polySum M' j s == 0) = true
              · have hP0' : polySum M' j s = 0 := beq_iff_eq.mp hP0
                have ht0 : t = 0 := by omega
                have hs0 : sccSum s = 0 := by omega
                have hj0 : (s j).length = 0 := by have := hj_le_scc s; omega
                simp [ht0, iterEval, hP0', hj0]
              · simp only [hP0, Bool.false_eq_true, ↓reduceIte]
                have h1 := Nat.le_trans (hj_le_scc (iterEval body t s)) (hscc_iter t ht)
                have hs_e : sccSum s ≤ iterExp (dStep + 2) (polySum M' j s + shStep + n) :=
                  Nat.le_trans hscc_s_le (Nat.le_trans (by omega : polySum M' j s ≤ polySum M' j s + shStep + n)
                    (iterExp_mono_depth (Nat.zero_le _)))
                have hts : t ≤ iterExp (dStep + 1) (polySum M' j s + shStep + n) :=
                  Nat.le_trans (Nat.le_trans ht hsr_le)
                    (Nat.le_trans (by omega : polySum M' j s ≤ polySum M' j s + shStep + n)
                      (iterExp_mono_depth (Nat.zero_le _)))
                have hnd : n * iterExp dStep (polySum M' j s + shStep) ≤
                    iterExp (dStep + 1) (polySum M' j s + shStep + n) := iterExp_const_mul_le _ _ _
                have hprod : t * (n * iterExp dStep (polySum M' j s + shStep)) ≤
                    iterExp (dStep + 3) (polySum M' j s + shStep + n) := by
                  calc t * (n * iterExp dStep (polySum M' j s + shStep))
                      ≤ iterExp (dStep + 1) (polySum M' j s + shStep + n) *
                          iterExp (dStep + 1) (polySum M' j s + shStep + n) := Nat.mul_le_mul hts hnd
                    _ ≤ iterExp 1 (2 * iterExp (dStep + 1) (polySum M' j s + shStep + n)) := by
                        simpa [Nat.two_mul] using mul_le_iterExp_one
                          (iterExp (dStep + 1) (polySum M' j s + shStep + n))
                          (iterExp (dStep + 1) (polySum M' j s + shStep + n))
                    _ ≤ iterExp 1 (iterExp (dStep + 2) (polySum M' j s + shStep + n)) :=
                        iterExp_mono_arg (iterExp_two_mul_le _ _)
                    _ = iterExp (dStep + 3) (polySum M' j s + shStep + n) := iterExp_compose _ 1 _
                have hs_e3 : sccSum s ≤ iterExp (dStep + 3) (polySum M' j s + shStep + n) :=
                  Nat.le_trans hs_e (iterExp_mono_depth (by omega))
                have htot : sccSum s + t * (n * iterExp dStep (polySum M' j s + shStep)) ≤
                    iterExp (dStep + 4) (polySum M' j s + shStep + n) := by
                  calc _ ≤ 2 * iterExp (dStep + 3) (polySum M' j s + shStep + n) := by omega
                    _ ≤ iterExp (dStep + 4) (polySum M' j s + shStep + n) := iterExp_two_mul_le _ _
                exact Nat.le_trans h1 (Nat.le_trans htot (Nat.le_trans (iterExp_mono_arg (by dsimp only [shNew]; omega))
                  (Nat.le_trans (iterExp_mono_depth (by dsimp only [dNew]; omega)) (Nat.le_add_left _ _))))
            · have hscc_const : ∀ t' : Nat, sccSum (iterEval body t' s) ≤ sccSum s := by
                intro t'
                induction t' with
                | zero => exact le_rfl
                | succ t' iht' =>
                    have hnot_scc := Bool.eq_false_iff.mpr hscc_dep
                    have hstep_sum : sccSum (iterEval body (t' + 1) s) ≤
                        ((List.finRange n).map fun m =>
                          if inSCC m then ((List.finRange n).map fun i =>
                            if inSCC i && (B i m == .one) then (iterEval body t' s i).length else 0).sum
                          else 0).sum := by
                      unfold sccSum; apply sum_finRange_map_le; intro m
                      by_cases hm : inSCC m = true
                      · simp only [hm, ↓reduceIte, iterEval]
                        obtain ⟨hcm, hpoly0, hlin_m⟩ :=
                          loop_scc_noDep_step_aux hbc j m hnot_scc hm (iterEval body t' s)
                        have hout : (evalStackStmt body (iterEval body t' s) m).length ≤
                            linSum B m (iterEval body t' s) +
                            (if polySum B m (iterEval body t' s) == 0 && !(C m) then 0
                             else iterExp wb.depth (polySum B m (iterEval body t' s) + wb.shift)) :=
                          wb.out_le (iterEval body t' s) m
                        dsimp only [df, B, C] at hout
                        simp only [hcm, Bool.not_false, hpoly0, beq_self_eq_true, Bool.and_self, ↓reduceIte,
                          Nat.add_zero] at hout
                        exact Nat.le_trans hout hlin_m
                      · simp [hm]
                    exact Nat.le_trans hstep_sum
                      (Nat.le_trans (polyDF_loop_scc_sum_exchange B hbc j (iterEval body t' s)) iht')
              by_cases hP0 : (polySum M' j s == 0) = true
              · have hP0' : polySum M' j s = 0 := beq_iff_eq.mp hP0
                have hfin := Nat.le_trans (hj_le_scc (iterEval body t s))
                  (Nat.le_trans (hscc_const t) hscc_s_le)
                simp [hP0', show (iterEval body t s j).length = 0 by omega]
              · simp only [hP0, Bool.false_eq_true, ↓reduceIte]
                have hfin := Nat.le_trans (hj_le_scc (iterEval body t s))
                  (Nat.le_trans (hscc_const t) hscc_s_le)
                have hle := Nat.le_trans hfin
                  (Nat.le_trans (Nat.le_add_right _ shNew) (iterExp_mono_depth (Nat.zero_le dNew)))
                exact Nat.le_trans hle (Nat.le_add_left _ _)
  obtain ⟨dR, shR, hRankN⟩ := hRank n
  have hTotalIter : ∀ (s : StackState n) (t : Nat), t ≤ (s r).length →
      totalStackLen (iterEval body t s) ≤ iterExp (dR + 2) (totalStackLen s + shR + n + 1) := by
    intro s t ht
    unfold totalStackLen
    have hle : ∀ j : Fin n, (iterEval body t s j).length ≤
        iterExp (dR + 1) (totalStackLen s + shR + 1) := by
      intro j
      have hj := hRankN j (reachEqCount_le_n B j) s t ht
      have hL := linSum_le_total M' j s
      have hP := polySum_le_total M' j s
      have hif : (if polySum M' j s == 0 then 0 else iterExp dR (polySum M' j s + shR)) ≤
          iterExp dR (totalStackLen s + shR) := by
        by_cases hp : (polySum M' j s == 0) = true
        · simp [hp]
        · simp only [hp, Bool.false_eq_true, ↓reduceIte]
          exact iterExp_mono_arg (Nat.add_le_add_right hP shR)
      have hT : linSum M' j s ≤ iterExp dR (totalStackLen s + shR) :=
        Nat.le_trans (Nat.le_trans hL (Nat.le_add_right _ shR)) (iterExp_mono_depth (Nat.zero_le _))
      calc (iterEval body t s j).length
          ≤ 2 * iterExp dR (totalStackLen s + shR) := by omega
        _ ≤ iterExp (dR + 1) (totalStackLen s + shR) := iterExp_two_mul_le _ _
        _ ≤ iterExp (dR + 1) (totalStackLen s + shR + 1) := iterExp_mono_arg (by omega)
    calc ((List.finRange n).map fun j => (iterEval body t s j).length).sum
        ≤ ((List.finRange n).map fun _ => iterExp (dR + 1) (totalStackLen s + shR + 1)).sum :=
          sum_finRange_map_le _ _ hle
      _ = n * iterExp (dR + 1) (totalStackLen s + shR + 1) := by
          rw [sum_list_const_eq, List.length_finRange]
      _ ≤ iterExp (dR + 2) (totalStackLen s + shR + 1 + n) := iterExp_const_mul_le _ _ _
      _ = iterExp (dR + 2) (totalStackLen s + shR + n + 1) := by simp only [Nat.add_assoc, Nat.add_comm 1 n]
  let dOut := max dR (dR + 2 + wb.depth + 3)
  let shOut := shR + n + 1 + wb.shift + 1
  refine ⟨⟨dOut, shOut, fun s j => ?_, fun s => ?_⟩⟩
  · have hres := hRankN j (reachEqCount_le_n B j) s (s r).length le_rfl
    dsimp only [M', df', df] at hres
    simp only [evalStackStmt_loop, dfAnalyze]
    have hcp : (loopDFAnalysis r (dfAnalyze body)).constPush j = false := rfl
    simp only [hcp, Bool.not_false, Bool.and_true]
    by_cases hP0 : (polySum (loopDFAnalysis r (dfAnalyze body)).mat j s == 0) = true
    · simp only [hP0, ↓reduceIte, Nat.add_zero] at hres ⊢
      exact hres
    · simp only [hP0, Bool.false_eq_true, ↓reduceIte] at hres ⊢
      have hle1 : iterExp dR (polySum (loopDFAnalysis r (dfAnalyze body)).mat j s + shR) ≤
          iterExp dR (polySum (loopDFAnalysis r (dfAnalyze body)).mat j s + shOut) :=
        iterExp_mono_arg (by dsimp only [shOut]; omega)
      have hle2 : iterExp dR (polySum (loopDFAnalysis r (dfAnalyze body)).mat j s + shOut) ≤
          iterExp dOut (polySum (loopDFAnalysis r (dfAnalyze body)).mat j s + shOut) :=
        iterExp_mono_depth (by dsimp only [dOut]; omega)
      omega
  · rw [evalStackSteps_loop]
    have hiter : ∀ k : Nat, k ≤ (s r).length →
        iterEvalSteps body k s ≤ k * iterExp (dR + 2 + wb.depth) (totalStackLen s + shOut) := by
      intro k hk
      induction k with
      | zero => simp [iterEvalSteps]
      | succ k ihk =>
          simp only [iterEvalSteps]
          have ihk' := ihk (Nat.le_trans (Nat.le_succ k) hk)
          have hlk := hTotalIter s k (Nat.le_trans (Nat.le_succ k) hk)
          have hstep : evalStackSteps body (iterEval body k s) ≤
              iterExp (dR + 2 + wb.depth) (totalStackLen s + shOut) := by
            calc evalStackSteps body (iterEval body k s)
                ≤ iterExp wb.depth (totalStackLen (iterEval body k s) + wb.shift) := wb.step_le _
              _ ≤ iterExp wb.depth (iterExp (dR + 2) (totalStackLen s + shR + n + 1) + wb.shift) :=
                  iterExp_mono_arg (Nat.add_le_add_right hlk _)
              _ ≤ iterExp wb.depth (iterExp (dR + 2) (totalStackLen s + shR + n + 1 + wb.shift)) :=
                  iterExp_mono_arg (iterExp_add_shift (dR + 2) _ _)
              _ = iterExp (dR + 2 + wb.depth) (totalStackLen s + shR + n + 1 + wb.shift) :=
                  iterExp_compose _ _ _
              _ ≤ iterExp (dR + 2 + wb.depth) (totalStackLen s + shOut) :=
                  iterExp_mono_arg (by dsimp only [shOut]; omega)
          rw [Nat.succ_mul]
          omega
    have hsr : (s r).length ≤ iterExp (dR + 2 + wb.depth) (totalStackLen s + shOut) :=
      Nat.le_trans (len_le_totalStackLen s r)
        (Nat.le_trans (Nat.le_add_right _ shOut) (iterExp_mono_depth (Nat.zero_le _)))
    have hprod : (s r).length * iterExp (dR + 2 + wb.depth) (totalStackLen s + shOut) ≤
        iterExp (dR + 2 + wb.depth + 2) (totalStackLen s + shOut) := by
      calc _ ≤ iterExp (dR + 2 + wb.depth) (totalStackLen s + shOut) *
              iterExp (dR + 2 + wb.depth) (totalStackLen s + shOut) := Nat.mul_le_mul_right _ hsr
        _ ≤ iterExp 1 (2 * iterExp (dR + 2 + wb.depth) (totalStackLen s + shOut)) := by
            simpa [Nat.two_mul] using mul_le_iterExp_one
              (iterExp (dR + 2 + wb.depth) (totalStackLen s + shOut))
              (iterExp (dR + 2 + wb.depth) (totalStackLen s + shOut))
        _ ≤ iterExp 1 (iterExp (dR + 2 + wb.depth + 1) (totalStackLen s + shOut)) :=
            iterExp_mono_arg (iterExp_two_mul_le _ _)
        _ = iterExp (dR + 2 + wb.depth + 2) (totalStackLen s + shOut) := iterExp_compose _ 1 _
    have h1 : 1 ≤ iterExp (dR + 2 + wb.depth + 2) (totalStackLen s + shOut) :=
      iterExp_pos _ _ (by omega)
    calc iterEvalSteps body (s r).length s + 1
        ≤ 2 * iterExp (dR + 2 + wb.depth + 2) (totalStackLen s + shOut) := by
          have := hiter (s r).length le_rfl
          omega
      _ ≤ iterExp (dR + 2 + wb.depth + 3) (totalStackLen s + shOut) := iterExp_two_mul_le _ _
      _ ≤ iterExp dOut (totalStackLen s + shOut) := iterExp_mono_depth (by dsimp only [dOut]; omega)

/-- Every stack program with `garlandMeasure P ≤ 1` satisfies `ElemDFSpec P`. -/
theorem muOne_elemDFSpec {n : Nat} (P : StackStmt n) (hmu : garlandMeasure P ≤ 1) :
    ElemDFSpec P := by
  induction P with
  | nop => exact elemDF_of_polyDF polyDF_nop
  | nil r => exact elemDF_of_polyDF (polyDF_nil r)
  | push r b => exact elemDF_of_polyDF (polyDF_push r b)
  | pop r => exact elemDF_of_polyDF (polyDF_pop r)
  | seq p₁ p₂ ih₁ ih₂ =>
      simp only [garlandMeasure, Nat.max_le] at hmu
      exact elemDF_seq (ih₁ hmu.1) (ih₂ hmu.2)
  | ifTop r pE p₀ p₁ ihE ih₀ ih₁ =>
      simp only [garlandMeasure, Nat.max_le] at hmu
      exact elemDF_ifTop r (ihE hmu.1) (ih₀ hmu.2.1) (ih₁ hmu.2.2)
  | loop r body ih =>
      simp only [garlandMeasure] at hmu
      by_cases hbc : hasBranchingCycle (dfAnalyze body).mat = true
      · simp only [hbc, ↓reduceIte] at hmu
        exact elemDF_loop_branching r (muZero_polyDFSpec body (by omega)) hbc
      · have hbcf : hasBranchingCycle (dfAnalyze body).mat = false :=
          Bool.eq_false_iff.mpr hbc
        simp only [hbcf, Bool.false_eq_true, ↓reduceIte] at hmu
        exact elemDF_loop_acyclic r (ih hmu) hbcf

/-- Main Section 2 bound: every `μ ≤ 1` stack program has fixed-depth `iterExp` total stack
length and step-count bounds in the initial `totalStackLen s`. -/
theorem muOne_elem_bound {n : Nat} (P : StackStmt n) (hmu : garlandMeasure P ≤ 1) :
    ∃ d sh : Nat, ∀ s : StackState n,
      totalStackLen (evalStackStmt P s) ≤ iterExp d (totalStackLen s + sh) ∧
      evalStackSteps P s ≤ iterExp d (totalStackLen s + sh) := by
  obtain ⟨w⟩ := muOne_elemDFSpec P hmu
  obtain ⟨dL, shL, hL⟩ := elemDF_totalStackLen_le w
  refine ⟨max dL w.depth, max shL w.shift, fun s => ⟨?_, ?_⟩⟩
  · exact Nat.le_trans (hL s)
      (Nat.le_trans (iterExp_mono_arg (by omega)) (iterExp_mono_depth (le_max_left _ _)))
  · exact Nat.le_trans (w.step_le s)
      (Nat.le_trans (iterExp_mono_arg (by omega)) (iterExp_mono_depth (le_max_right _ _)))


/-! ## Section 2: Soundness of `μ ≤ 1` in `BMElementaryFn` and `ELLComputable` -/

private theorem totalStackLen_initStackState (n : Nat) (x : Word) :
    totalStackLen (initStackState n x) = x.length := by
  unfold totalStackLen initStackState
  rw [List.finRange_succ, List.map_cons, List.sum_cons]
  have hz : ((List.finRange n).map fun j => (if j.succ.val = 0 then x else []).length) =
      (List.finRange n).map fun _ => 0 :=
    List.map_congr_left fun j _ => by simp
  simp only [Fin.val_zero, ↓reduceIte, List.map_map, Function.comp_def] at hz ⊢
  rw [hz, sum_list_const_eq, Nat.mul_zero, Nat.add_zero]

private theorem embedState_initStackState (n : Nat) (x : Word) :
    embedState (n + 1) (initStackState n x) [] [] = initSState (n + 4) x := by
  funext i
  unfold initSState embedState initStackState
  by_cases hi : i.val < n + 1
  · by_cases h0 : i.val = 0 <;> simp [hi, h0]
  · have h0 : i.val ≠ 0 := by omega
    simp [hi, h0]

private theorem embedState_cleared_eq (n : Nat) (s : StackState (n + 1)) (y : Word) (hy : s 0 = y) :
    embedState (n + 1)
      (fun i => if i.val = 0 then s 0 else if i.val ≤ n then [] else s i) [] [] =
      initSState (n + 4) y := by
  funext i
  unfold initSState embedState
  by_cases hi : i.val < n + 1
  · by_cases h0 : i.val = 0
    · simp [h0, hy]
    · have hle : i.val ≤ n := by omega
      simp [hi, h0, hle]
  · have h0 : i.val ≠ 0 := by omega
    simp [hi, h0]

/-- Every imperative stack-program function with garland measure `μ ≤ 1` (`InStackMuOne f`) is
computable by a physical Kalmár elementary-time `BinaryMachine` transducer (`BMElementaryFn f`). -/
theorem inStackMuOne_implies_bmElementaryFn {f : Word → Word} (hf : InStackMuOne f) :
    BMElementaryFn f := by
  rcases hf with ⟨n, P, hmu, hspec⟩
  have wid : BMTransducerWitness (fun x : Word => x) := Classical.choice bmPolyTimeFn_id
  let Q : SProg ((n + 4) + 1) := SProg.seq (stackToSProg P) (clearTailSProg n n)
  have hQpos : 0 < (compileSProg Q).len := by
    simp only [Q, compileSProg, Block.seq_len]
    have hclr := clearTailSProg_len_pos n n
    omega
  obtain ⟨dE, shE, hE⟩ := muOne_elem_bound P hmu
  obtain ⟨cT, dT, cM, dM, hS⟩ := stackToSProg_runs_poly P
  let d0 := dE + 4
  let c0 := shE + cT + dT + cM + dM + n + 3
  refine bmElementaryFn_of_sprog_chain_bm (k := n + 4) (prep := f) Q hQpos wid d0 c0 (fun x => ?_)
  let s0 := initStackState n x
  have htot : totalStackLen s0 = x.length := totalStackLen_initStackState n x
  obtain ⟨hLenP, hStepP⟩ := hE s0
  rw [htot] at hLenP hStepP
  let E := totalStackLen s0 + evalStackSteps P s0 + 1
  have hE_bound : E ≤ iterExp (dE + 1) (x.length + shE + 1) := by
    have hx_le : x.length ≤ iterExp dE (x.length + shE) :=
      Nat.le_trans (Nat.le_add_right _ shE) (iterExp_mono_depth (Nat.zero_le dE))
    have hsum : E ≤ 2 * iterExp dE (x.length + shE) + 1 := by
      dsimp only [E]
      omega
    have h2 : 2 * iterExp dE (x.length + shE) ≤ iterExp (dE + 1) (x.length + shE) :=
      iterExp_two_mul_le dE (x.length + shE)
    have hsh : iterExp (dE + 1) (x.length + shE) + 1 ≤ iterExp (dE + 1) (x.length + shE + 1) :=
      iterExp_add_shift (dE + 1) (x.length + shE) 1
    omega
  have hpoly_bound : ∀ c d : Nat, c ≤ cT + cM → d ≤ dT + dM →
      c * E ^ d ≤ iterExp (dE + 3) (x.length + c0) := by
    intro c d hc hd
    have hp1 : c * E ^ d ≤ iterExp 2 (E + c + d + 2) :=
      Nat.le_trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.le_succ E) d))
        (poly_le_iterExp_two c d E)
    have harg : E + c + d + 2 ≤ iterExp (dE + 1) (x.length + c0) := by
      have h1 : E + (c + d + 2) ≤ iterExp (dE + 1) (x.length + shE + 1) + (c + d + 2) :=
        Nat.add_le_add_right hE_bound _
      have h2 : iterExp (dE + 1) (x.length + shE + 1) + (c + d + 2) ≤
          iterExp (dE + 1) (x.length + shE + 1 + (c + d + 2)) :=
        iterExp_add_shift (dE + 1) (x.length + shE + 1) (c + d + 2)
      have h3 : iterExp (dE + 1) (x.length + shE + 1 + (c + d + 2)) ≤
          iterExp (dE + 1) (x.length + c0) :=
        iterExp_mono_arg (by dsimp only [c0]; omega)
      omega
    calc c * E ^ d ≤ iterExp 2 (E + c + d + 2) := hp1
      _ ≤ iterExp 2 (iterExp (dE + 1) (x.length + c0)) := iterExp_mono_arg harg
      _ = iterExp (dE + 3) (x.length + c0) := iterExp_compose (dE + 1) 2 (x.length + c0)
  have hrun1 : sRun (stackToSProg P) (embedState (n + 1) s0 [] [])
      (embedState (n + 1) (evalStackStmt P s0) [] []) (cT * E ^ dT) (cM * E ^ dM) := by
    simpa [E] using hS s0 []
  have hrun2 : sRun (clearTailSProg n n) (embedState (n + 1) (evalStackStmt P s0) [] [])
      (embedState (n + 1)
        (fun i => if i.val = 0 then evalStackStmt P s0 0 else if i.val ≤ n then [] else evalStackStmt P s0 i)
        [] []) (totalStackLen (evalStackStmt P s0) + n + 1) (totalStackLen (evalStackStmt P s0)) :=
    clearTailSProg_run n n le_rfl (evalStackStmt P s0)
  have hseq := sRun_seq hrun1 hrun2
  rw [embedState_initStackState n x, embedState_cleared_eq n (evalStackStmt P s0) (f x) (hspec x)] at hseq
  obtain ⟨t, m, ht, hm, hruns⟩ := hseq
  have hlen_le3 : totalStackLen (evalStackStmt P s0) ≤ iterExp (dE + 3) (x.length + c0) := by
    calc totalStackLen (evalStackStmt P s0) ≤ iterExp dE (x.length + shE) := hLenP
      _ ≤ iterExp dE (x.length + c0) := iterExp_mono_arg (by dsimp only [c0]; omega)
      _ ≤ iterExp (dE + 3) (x.length + c0) := iterExp_mono_depth (by omega)
  have ht1_le : cT * E ^ dT ≤ iterExp (dE + 3) (x.length + c0) :=
    hpoly_bound cT dT (by omega) (by omega)
  have ht2_le : totalStackLen (evalStackStmt P s0) + n + 1 ≤ iterExp (dE + 3) (x.length + c0) := by
    calc totalStackLen (evalStackStmt P s0) + n + 1
        ≤ iterExp dE (x.length + shE) + (n + 1) := Nat.add_le_add_right hLenP (n + 1)
      _ ≤ iterExp dE (x.length + shE + (n + 1)) := iterExp_add_shift dE (x.length + shE) (n + 1)
      _ ≤ iterExp dE (x.length + c0) := iterExp_mono_arg (by dsimp only [c0]; omega)
      _ ≤ iterExp (dE + 3) (x.length + c0) := iterExp_mono_depth (by omega)
  have ht_bound : t ≤ iterExp d0 (x.length + c0) := by
    calc t ≤ cT * E ^ dT + (totalStackLen (evalStackStmt P s0) + n + 1) := ht
      _ ≤ 2 * iterExp (dE + 3) (x.length + c0) := by omega
      _ ≤ iterExp d0 (x.length + c0) := iterExp_two_mul_le (dE + 3) (x.length + c0)
  have hm1_le : cM * E ^ dM ≤ iterExp (dE + 3) (x.length + c0) :=
    hpoly_bound cM dM (by omega) (by omega)
  have hm_bound : m ≤ iterExp d0 (x.length + c0) := by
    have hm' : m ≤ iterExp (dE + 3) (x.length + c0) := Nat.le_trans hm (max_le hm1_le hlen_le3)
    exact Nat.le_trans hm' (iterExp_mono_depth (by dsimp only [d0]; omega))
  exact ⟨t, m, ht_bound, hm_bound, hruns, rfl⟩

/-- Every `μ ≤ 1` imperative stack-program function is computable in Elementary Linear Logic
(`ELLComputable f`). -/
theorem inStackMuOne_implies_ellComputable {f : Word → Word} (hf : InStackMuOne f) :
    ELLComputable f :=
  (ellComputable_iff_bmElementaryFn f).mpr (inStackMuOne_implies_bmElementaryFn hf)

/-! ## Section 3: Strict Separation `μ = 0 ⊊ μ = 1` via `2 ^ |w|` -/

/-- Unary move body: pop one bit from `src` and push `true` onto `dst`. -/
def exp2MoveBody (src dst : Fin 3) : StackStmt 3 :=
  .seq (.pop src) (.push dst true)

/-- Double register `0` via scratch register `2`: drain `0 → 2`, then push twice `2 → 0`. -/
def exp2StepStmt : StackStmt 3 :=
  .seq (.loop 0 (exp2MoveBody 0 2))
    (.loop 2 (.seq (.pop 2) (.seq (.push 0 true) (.push 0 true))))

/-- Concrete 3-register stack program with `garlandMeasure = 1` computing
`w ↦ List.replicate (2 ^ w.length) true`. -/
def exp2StackProg : StackStmt 3 :=
  .seq (.loop 0 (exp2MoveBody 0 1))
    (.seq (.push 0 true) (.loop 1 exp2StepStmt))

/-- The concrete exponential-length program `exp2StackProg` has garland measure `μ = 1`. -/
theorem exp2StackProg_garlandMeasure : garlandMeasure exp2StackProg = 1 := by
  decide

private theorem iterEval_succ_left_three (P : StackStmt 3) :
    ∀ (k : Nat) (s : StackState 3),
      iterEval P (k + 1) s = iterEval P k (evalStackStmt P s)
  | 0, _ => rfl
  | k + 1, s => by
      change evalStackStmt P (iterEval P (k + 1) s) = evalStackStmt P (iterEval P k (evalStackStmt P s))
      rw [iterEval_succ_left_three P k s]

private theorem iterEval_exp2MoveBody (src dst : Fin 3) (hne : src ≠ dst) :
    ∀ (k : Nat) (w : Word) (s : StackState 3),
      w.length = k → s src = w →
      let s' := iterEval (exp2MoveBody src dst) k s
      s' src = [] ∧ s' dst = List.replicate k true ++ s dst ∧
        (∀ i : Fin 3, i ≠ src → i ≠ dst → s' i = s i)
  | 0, [], s, _, hs => ⟨hs, rfl, fun _ _ _ => rfl⟩
  | 0, _ :: _, _, hk, _ => by simp at hk
  | k + 1, [], _, hk, _ => by simp at hk
  | k + 1, _ :: ws, s, hk, hs => by
      dsimp only
      let s1 := evalStackStmt (exp2MoveBody src dst) s
      have hs1_src : s1 src = ws := by
        simp [s1, exp2MoveBody, evalStackStmt, updateStack, hs, hne]
      have hs1_dst : s1 dst = true :: s dst := by
        simp [s1, exp2MoveBody, evalStackStmt, updateStack, hne.symm]
      have hs1_oth : ∀ i : Fin 3, i ≠ src → i ≠ dst → s1 i = s i := fun i hi1 hi2 => by
        simp [s1, exp2MoveBody, evalStackStmt, updateStack, hi1, hi2]
      have hih := iterEval_exp2MoveBody src dst hne k ws s1 (by simp at hk; omega) hs1_src
      rw [iterEval_succ_left_three]
      rcases hih with ⟨ha, hb, hc⟩
      refine ⟨ha, ?_, ?_⟩
      · rw [hb, hs1_dst, List.replicate_succ', List.append_assoc]; rfl
      · intro i hi1 hi2
        rw [hc i hi1 hi2, hs1_oth i hi1 hi2]

private theorem iterEval_exp2Double20 :
    ∀ (k : Nat) (w : Word) (s : StackState 3),
      w.length = k → s 2 = w →
      let s' := iterEval (.seq (.pop 2) (.seq (.push 0 true) (.push 0 true))) k s
      s' 2 = [] ∧ s' 0 = List.replicate (2 * k) true ++ s 0 ∧ s' 1 = s 1
  | 0, [], s, _, hs => ⟨hs, rfl, rfl⟩
  | 0, _ :: _, _, hk, _ => by simp at hk
  | k + 1, [], _, hk, _ => by simp at hk
  | k + 1, _ :: ws, s, hk, hs => by
      dsimp only
      let s1 := evalStackStmt (.seq (.pop 2) (.seq (.push 0 true) (.push 0 true))) s
      have h02 : (0 : Fin 3) ≠ 2 := by decide
      have h12 : (1 : Fin 3) ≠ 2 := by decide
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      have hs1_2 : s1 2 = ws := by simp [s1, evalStackStmt, updateStack, hs, h02]
      have hs1_0 : s1 0 = true :: true :: s 0 := by
        simp [s1, evalStackStmt, updateStack, h02]
      have hs1_1 : s1 1 = s 1 := by simp [s1, evalStackStmt, updateStack, h12, h10]
      have hih := iterEval_exp2Double20 k ws s1 (by simp at hk; omega) hs1_2
      rw [iterEval_succ_left_three]
      rcases hih with ⟨ha, hb, hc⟩
      refine ⟨ha, ?_, hc.trans hs1_1⟩
      · rw [hb, hs1_0, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
          List.replicate_succ', List.replicate_succ', List.append_assoc, List.append_assoc]
        rfl

private theorem exp2StepStmt_exec (m : Nat) (s : StackState 3)
    (h0 : s 0 = List.replicate m true) (h2 : s 2 = []) :
    let s' := evalStackStmt exp2StepStmt s
    s' 0 = List.replicate (2 * m) true ∧ s' 1 = s 1 ∧ s' 2 = [] := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hA := iterEval_exp2MoveBody 0 2 h02 m (List.replicate m true) s (List.length_replicate) h0
  set s1 := evalStackStmt (.loop 0 (exp2MoveBody 0 2)) s
  have hs1_def : s1 = iterEval (exp2MoveBody 0 2) m s := by
    change evalStackStmt (.loop 0 (exp2MoveBody 0 2)) s = _
    rw [evalStackStmt_loop, h0, List.length_replicate]
  rw [← hs1_def] at hA
  rcases hA with ⟨hs1_0, hs1_2, hs1_oth⟩
  rw [h2, List.append_nil] at hs1_2
  have hs1_1 : s1 1 = s 1 := hs1_oth 1 h10 h12
  have hB := iterEval_exp2Double20 m (List.replicate m true) s1 (List.length_replicate) hs1_2
  set s2 := evalStackStmt (.loop 2 (.seq (.pop 2) (.seq (.push 0 true) (.push 0 true)))) s1
  have hs2_def : s2 = iterEval (.seq (.pop 2) (.seq (.push 0 true) (.push 0 true))) m s1 := by
    change evalStackStmt (.loop 2 (.seq (.pop 2) (.seq (.push 0 true) (.push 0 true)))) s1 = _
    rw [evalStackStmt_loop, hs1_2, List.length_replicate]
  rw [← hs2_def] at hB
  rcases hB with ⟨hs2_2, hs2_0, hs2_1⟩
  rw [hs1_0, List.append_nil] at hs2_0
  exact ⟨hs2_0, hs2_1.trans hs1_1, hs2_2⟩

private theorem iterEval_exp2StepStmt :
    ∀ (k : Nat) (s : StackState 3),
      s 0 = List.replicate 1 true → s 2 = [] →
      (iterEval exp2StepStmt k s) 0 = List.replicate (2 ^ k) true ∧
        (iterEval exp2StepStmt k s) 2 = []
  | 0, s, h0, h2 => by simpa [iterEval, Nat.pow_zero] using ⟨h0, h2⟩
  | k + 1, s, h0, h2 => by
      have ih := iterEval_exp2StepStmt k s h0 h2
      have hstep := exp2StepStmt_exec (2 ^ k) (iterEval exp2StepStmt k s) ih.1 ih.2
      change evalStackStmt exp2StepStmt (iterEval exp2StepStmt k s) 0 = List.replicate (2 ^ (k + 1)) true ∧
        evalStackStmt exp2StepStmt (iterEval exp2StepStmt k s) 2 = []
      rw [Nat.pow_succ']
      exact ⟨hstep.1, hstep.2.2⟩

/-- `exp2StackProg` computes `w ↦ List.replicate (2 ^ w.length) true` on `initStackState 2 w`. -/
theorem exp2StackProg_exec (w : Word) :
    evalStackStmt exp2StackProg (initStackState 2 w) 0 = List.replicate (2 ^ w.length) true := by
  let s0 := initStackState 2 w
  have hs0_0 : s0 0 = w := by simp [s0]
  have hs0_1 : s0 1 = [] := by simp [s0, initStackState]
  have hs0_2 : s0 2 = [] := by simp [s0, initStackState]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hA := iterEval_exp2MoveBody 0 1 h01 w.length w s0 rfl hs0_0
  set s1 := evalStackStmt (.loop 0 (exp2MoveBody 0 1)) s0
  have hs1_def : s1 = iterEval (exp2MoveBody 0 1) w.length s0 := by
    change evalStackStmt (.loop 0 (exp2MoveBody 0 1)) s0 = _
    rw [evalStackStmt_loop, hs0_0]
  rw [← hs1_def] at hA
  rcases hA with ⟨hs1_0, hs1_1, hs1_oth⟩
  rw [hs0_1, List.append_nil] at hs1_1
  have hs1_2 : s1 2 = [] := (hs1_oth 2 h20 h21).trans hs0_2
  set s2 := updateStack s1 0 (true :: s1 0)
  have hs2_0 : s2 0 = List.replicate 1 true := by simp [s2, hs1_0]
  have hs2_1 : s2 1 = List.replicate w.length true := by simp [s2, h01.symm, hs1_1]
  have hs2_2 : s2 2 = [] := by simp [s2, h20, hs1_2]
  have hB := iterEval_exp2StepStmt w.length s2 hs2_0 hs2_2
  change evalStackStmt (.loop 1 exp2StepStmt) s2 0 = List.replicate (2 ^ w.length) true
  rw [evalStackStmt_loop, hs2_1, List.length_replicate]
  exact hB.1

/-- `w ↦ List.replicate (2 ^ w.length) true` is computable in `InStackMuOne`. -/
theorem expReplicate_inStackMuOne :
    InStackMuOne (fun w : Word => List.replicate (2 ^ w.length) true) :=
  ⟨2, exp2StackProg, le_of_eq exp2StackProg_garlandMeasure, exp2StackProg_exec⟩

/-- `w ↦ List.replicate (2 ^ w.length) true` is not computable in `InStackMuZero`. -/
theorem not_expReplicate_inStackMuZero :
    ¬ InStackMuZero (fun w : Word => List.replicate (2 ^ w.length) true) :=
  fun h => DualLightAffineLogic.not_bmPolyTimeFn_expReplicate (inStackMuZero_implies_bmPolyTimeFn h)

/-- **Strict Hierarchy (`μ = 0 ⊊ μ = 1`):** Every `μ = 0` stack-program function lies in `μ ≤ 1`,
and `w ↦ List.replicate (2 ^ w.length) true` witnesses strict containment `InStackMuZero ⊊ InStackMuOne`. -/
theorem muZero_strict_subset_muOne :
    (∀ f : Word → Word, InStackMuZero f → InStackMuOne f) ∧
    (∃ f : Word → Word, InStackMuOne f ∧ ¬ InStackMuZero f) :=
  ⟨fun _ ⟨n, P, hmu, hs⟩ => ⟨n, P, Nat.le_trans hmu (Nat.zero_le 1), hs⟩,
   ⟨fun w => List.replicate (2 ^ w.length) true,
     expReplicate_inStackMuOne, not_expReplicate_inStackMuZero⟩⟩

/-! ## Section 4: Eleven-Way `FP` ICC Equivalence & Garland Hierarchy Atlas -/

/-- **Eleven-Way Implicit Computational Complexity `FP` Equivalence (`eleven_way_icc_fp_equiv`):**
For every binary word function `F : Word → Word`, Kristiansen–Niggl garland-measure-`0` imperative
stack programs (`InStackMuZero F`) coincide with clocked `BinaryMachine` polynomial time
(`BMPolyTimeFn F`) and all nine additional machine-free/substructural characterizations in `PNP`:
1. Clocked `BinaryMachine` polynomial time (`BMPolyTimeFn F`);
2. Bellantoni–Cook safe recursion (`InBCFunc F`);
3. Cook polynomial-time arithmetic (`InPV1Func F`);
4. Leivant predicative `k`-tier word recurrence (`∀ k ≥ 1, InTieredWordComputable k F`);
5. Bonfante–Marion–Moyen polynomial sup-interpretations (`InSupInterpFOPComputable F`);
6. Girard–Scedrov–Scott Bounded Linear Logic (`InBLLComputable F`);
7. Lafont Soft Linear Logic (`InSLLComputable F`);
8. Girard / Asperti–Roversi Light Linear Logic (`InLLLComputable F`);
9. Hofmann `LFPL₁` with polynomial diamond supply (`LFPL1WithPolyDiamonds F`);
10. Baillot–Terui Dual Light Affine Logic (`InDLALComputable F`). -/
theorem eleven_way_icc_fp_equiv (F : Word → Word) :
    (InStackMuZero F ↔ BMPolyTimeFn F) ∧
    (InStackMuZero F ↔ BellantoniCookFPCharacterization.InBCFunc F) ∧
    (InStackMuZero F ↔ BellantoniCookFPCharacterization.InPV1Func F) ∧
    (InStackMuZero F ↔ ∀ k : Nat, 1 ≤ k → InTieredWordComputable k F) ∧
    (InStackMuZero F ↔ InSupInterpFOPComputable F) ∧
    (InStackMuZero F ↔ PNP.BoundedLinearLogic.InBLLComputable F) ∧
    (InStackMuZero F ↔ PNP.SoftLinearLogic.InSLLComputable F) ∧
    (InStackMuZero F ↔ PNP.LightLinearLogic.InLLLComputable F) ∧
    (InStackMuZero F ↔ LFPL1WithPolyDiamonds F) ∧
    (InStackMuZero F ↔ DualLightAffineLogic.InDLALComputable F) := by
  have hkn := kristiansen_niggl_muZero_iff_bmPolyTimeFn F
  have h7 := ImplicitComplexityGrandAtlas.implicit_complexity_seven_way_fp_equiv F
  have hbc := BellantoniCookFPCharacterization.bellantoni_cook_fp_equivalence F
  have hdl := DualLightAffineLogic.dlal_iff_bm_polytime F
  refine ⟨hkn, hkn.trans h7.1, hkn.trans hbc.2.1.symm, hkn.trans h7.2.1, hkn.trans h7.2.2.1,
    hkn.trans h7.2.2.2.1, hkn.trans h7.2.2.2.2.1, hkn.trans h7.2.2.2.2.2.1,
    hkn.trans h7.2.2.2.2.2.2.1, hkn.trans hdl.symm⟩

/-- **Imperative Garland ICC Grand Atlas (`doi:10.1016/j.tcs.2003.10.016`):**
Synthesizes the full Kristiansen–Niggl (2004) mechanization:
1. All eleven `FP` characterizations coincide (`eleven_way_icc_fp_equiv`);
2. Every `μ ≤ 1` stack program lies in Kalmár elementary time (`BMElementaryFn` and `ELLComputable`);
3. Strict containment `μ = 0 ⊊ μ = 1` witnessed by `w ↦ List.replicate (2 ^ w.length) true`. -/
theorem imperative_garland_icc_grand_atlas :
    (∀ F : Word → Word,
      (InStackMuZero F ↔ BMPolyTimeFn F) ∧
      (InStackMuZero F ↔ BellantoniCookFPCharacterization.InBCFunc F) ∧
      (InStackMuZero F ↔ BellantoniCookFPCharacterization.InPV1Func F) ∧
      (InStackMuZero F ↔ ∀ k : Nat, 1 ≤ k → InTieredWordComputable k F) ∧
      (InStackMuZero F ↔ InSupInterpFOPComputable F) ∧
      (InStackMuZero F ↔ PNP.BoundedLinearLogic.InBLLComputable F) ∧
      (InStackMuZero F ↔ PNP.SoftLinearLogic.InSLLComputable F) ∧
      (InStackMuZero F ↔ PNP.LightLinearLogic.InLLLComputable F) ∧
      (InStackMuZero F ↔ LFPL1WithPolyDiamonds F) ∧
      (InStackMuZero F ↔ DualLightAffineLogic.InDLALComputable F)) ∧
    (∀ F : Word → Word, InStackMuOne F → BMElementaryFn F ∧ ELLComputable F) ∧
    ((∀ F : Word → Word, InStackMuZero F → InStackMuOne F) ∧
     (∃ F : Word → Word, InStackMuOne F ∧ ¬ InStackMuZero F)) :=
  ⟨eleven_way_icc_fp_equiv,
   fun _ h => ⟨inStackMuOne_implies_bmElementaryFn h, inStackMuOne_implies_ellComputable h⟩,
   muZero_strict_subset_muOne⟩

end PNP.ImperativeGarlandICCAtlas
