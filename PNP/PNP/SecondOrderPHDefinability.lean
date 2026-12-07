/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license; see LICENSE-APACHE / LICENSE-MIT.
-/
import PNP.SecondOrderPHHierarchyCore
import PNP.SecondOrderBoundedArithHierarchy

/-!
# Exact Second-Order Bounded Arithmetic / Polynomial Hierarchy Definability (`Σ^B_i ↔ Σ^p_i`)

This module formalizes the exact descriptive-complexity correspondence between the arbitrary-level
second-order bounded formula hierarchy (`SOFormula`, `IsSigmaB i`, `IsPiB i`) from
`PNP.SecondOrderPHHierarchyCore` and the Polynomial Hierarchy (`Σ^p_i`, `Π^p_i`, `PH`) defined on
clocked `BinaryMachine`s (Wrathall 1976, Stockmeyer 1976, Buss 1986, Cook–Nguyen 2010 Ch. IV & IX):

1. **Clocked `BinaryMachine` Polynomial Hierarchy (`InBM_SigmaP`, `InBM_PiP`, `InBM_PH`):**
   Alternating polynomially bounded word quantification `altQuantSat` over `InBM_P` base predicates,
   with computable Boolean evaluator `altQuantSatBool` (`altQuantSatBool_iff`), complement duality
   (`inBM_SigmaP_compl_iff_inBM_PiP`), base-level equivalence (`inBM_SigmaP_zero_iff_inBM_P`),
   hierarchy monotonicity, polynomial-time precomposition, Boolean closure (`&&`, `||`), bounded
   number-quantifier Skolemization, and same-polarity string-quantifier merging.
2. **Public `CorePolyTimeFn` Formula & Word Combinators:**
   `core_numTerm_eval`, `core_sigmaB0_eval`, `core_take`, `core_drop`, `core_lenLe`, and
   `pairWordStrDef` (exact `Σ^B_0` definition of self-delimiting word pairing `pairWord`).
3. **Exact `Σ^B_i ↔ Σ^p_i`, `Π^B_i ↔ Π^p_i`, and `SOFormula ↔ PH` Equivalences:**
   - `sigmaB0_implies_inBM_P`: every `Σ^B_0`-definable language lies in `InBM_P`.
   - `sigmaBi_iff_inBM_SigmaP`: for every `i ≥ 1`, `SigmaBiDefinable i L ↔ InBM_SigmaP i L`.
   - `piBi_iff_inBM_PiP`: for every `i ≥ 1`, `PiBiDefinable i L ↔ InBM_PiP i L`.
   - `soDefinable_iff_inBM_PH`: `SODefinable L ↔ InBM_PH L`.
-/

set_option autoImplicit false

namespace PNP.SecondOrderPHHierarchy

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge

/-! ## Section 1: Clocked `BinaryMachine` Polynomial Hierarchy (`Σ^p_i`, `Π^p_i`, `PH`) -/

/-- Alternating polynomially bounded word quantifier satisfaction: `altQuantSat pol k degs R u`
evaluates a prefix of `k` alternating quantifiers starting with `∃` when `pol = true` and `∀`
when `pol = false`, where each witness `w` is bounded by `(|u| + 2) ^ (degs j)` and accumulated
into `pairWord u w`. -/
def altQuantSat : Bool → (k : Nat) → (Fin k → Nat) → (Word → Bool) → Word → Prop
  | _, 0, _, R, u => R u = true
  | true, k + 1, degs, R, u =>
      ∃ w : Word, w.length ≤ (u.length + 2) ^ (degs 0) ∧
        altQuantSat false k (fun j => degs j.succ) R (pairWord u w)
  | false, k + 1, degs, R, u =>
      ∀ w : Word, w.length ≤ (u.length + 2) ^ (degs 0) →
        altQuantSat true k (fun j => degs j.succ) R (pairWord u w)

/-- Choice-free computable Boolean evaluator for `altQuantSat` over all polynomially bounded words. -/
def altQuantSatBool : Bool → (k : Nat) → (Fin k → Nat) → (Word → Bool) → Word → Bool
  | _, 0, _, R, u => R u
  | true, k + 1, degs, R, u =>
      (List.range ((u.length + 2) ^ (degs 0) + 1)).any fun m =>
        (allWordsOfLen m).any fun w =>
          altQuantSatBool false k (fun j => degs j.succ) R (pairWord u w)
  | false, k + 1, degs, R, u =>
      (List.range ((u.length + 2) ^ (degs 0) + 1)).all fun m =>
        (allWordsOfLen m).all fun w =>
          altQuantSatBool true k (fun j => degs j.succ) R (pairWord u w)

/-- Exact correspondence between `altQuantSatBool` and `altQuantSat`. -/
theorem altQuantSatBool_iff :
    ∀ (pol : Bool) (k : Nat) (degs : Fin k → Nat) (R : Word → Bool) (u : Word),
      altQuantSatBool pol k degs R u = true ↔ altQuantSat pol k degs R u
  | _, 0, _, _, _ => Iff.rfl
  | true, k + 1, degs, R, u => by
      simp only [altQuantSatBool, altQuantSat, List.any_eq_true, List.mem_range,
        mem_allWordsOfLen_iff]
      constructor
      · rintro ⟨m, hm, w, hw, hsat⟩
        exact ⟨w, by omega, (altQuantSatBool_iff false k _ R _).mp hsat⟩
      · rintro ⟨w, hw, hsat⟩
        exact ⟨w.length, by omega, w, rfl, (altQuantSatBool_iff false k _ R _).mpr hsat⟩
  | false, k + 1, degs, R, u => by
      simp only [altQuantSatBool, altQuantSat, List.all_eq_true, List.mem_range,
        mem_allWordsOfLen_iff]
      constructor
      · intro h w hw
        exact (altQuantSatBool_iff true k _ R _).mp (h w.length (by omega) w rfl)
      · intro h m hm w hw
        exact (altQuantSatBool_iff true k _ R _).mpr (h w (by omega))

/-- Choice-free excluded middle for `altQuantSat`. -/
theorem altQuantSat_em (pol : Bool) (k : Nat) (degs : Fin k → Nat) (R : Word → Bool) (u : Word) :
    altQuantSat pol k degs R u ∨ ¬ altQuantSat pol k degs R u := by
  cases h : altQuantSatBool pol k degs R u with
  | true => exact Or.inl ((altQuantSatBool_iff pol k degs R u).mp h)
  | false =>
      refine Or.inr fun hs => ?_
      have ht := (altQuantSatBool_iff pol k degs R u).mpr hs
      rw [h] at ht
      cases ht

/-- Boolean negation flips polarity and negates the base predicate in `altQuantSatBool`. -/
theorem altQuantSatBool_neg :
    ∀ (pol : Bool) (k : Nat) (degs : Fin k → Nat) (R : Word → Bool) (u : Word),
      (!altQuantSatBool pol k degs R u) = altQuantSatBool (!pol) k degs (fun z => !R z) u
  | _, 0, _, _, _ => rfl
  | true, k + 1, degs, R, u => by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_true, Bool.not_eq_true', altQuantSatBool, List.any_eq_false,
        List.all_eq_true, Bool.not_eq_true, List.mem_range, mem_allWordsOfLen_iff]
      constructor
      · intro h m hm w hw
        have hne := h m hm w hw
        have hneg := altQuantSatBool_neg false k (fun j => degs j.succ) R (pairWord u w)
        rw [Bool.not_false] at hneg
        rw [← hneg, hne]; rfl
      · intro h m hm w hw
        have h1 := h m hm w hw
        have hneg := altQuantSatBool_neg false k (fun j => degs j.succ) R (pairWord u w)
        rw [Bool.not_false] at hneg
        rw [← hneg] at h1
        cases hb : altQuantSatBool false k (fun j => degs j.succ) R (pairWord u w) with
        | false => rfl
        | true => rw [hb] at h1; cases h1
  | false, k + 1, degs, R, u => by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_false, Bool.not_eq_true', altQuantSatBool, List.all_eq_false,
        Bool.not_eq_true, List.any_eq_true, List.mem_range, mem_allWordsOfLen_iff]
      constructor
      · rintro ⟨m, hm, w, hw, hne⟩
        refine ⟨m, hm, w, hw, ?_⟩
        have hneg := altQuantSatBool_neg true k (fun j => degs j.succ) R (pairWord u w)
        rw [Bool.not_true] at hneg
        rw [← hneg, hne]; rfl
      · rintro ⟨m, hm, w, hw, h1⟩
        refine ⟨m, hm, w, hw, ?_⟩
        have hneg := altQuantSatBool_neg true k (fun j => degs j.succ) R (pairWord u w)
        rw [Bool.not_true] at hneg
        rw [← hneg] at h1
        cases hb : altQuantSatBool true k (fun j => degs j.succ) R (pairWord u w) with
        | false => rfl
        | true => rw [hb] at h1; cases h1

/-- Complement duality for `altQuantSat`. -/
theorem altQuantSat_not_iff (pol : Bool) (k : Nat) (degs : Fin k → Nat) (R : Word → Bool)
    (u : Word) :
    ¬ altQuantSat pol k degs R u ↔ altQuantSat (!pol) k degs (fun z => !R z) u := by
  rw [← altQuantSatBool_iff, ← altQuantSatBool_iff, ← altQuantSatBool_neg]
  cases altQuantSatBool pol k degs R u <;> simp

/-- Pointwise extensionality of `altQuantSat` in the base predicate `R`. -/
theorem altQuantSat_congr :
    ∀ (pol : Bool) (k : Nat) (degs : Fin k → Nat) {R₁ R₂ : Word → Bool},
      (∀ z, R₁ z = R₂ z) → ∀ u, altQuantSat pol k degs R₁ u ↔ altQuantSat pol k degs R₂ u
  | _, 0, _, _, _, hR, u => by dsimp only [altQuantSat]; rw [hR u]
  | true, k + 1, degs, _, _, hR, u =>
      exists_congr fun w => and_congr_right fun _ =>
        altQuantSat_congr false k (fun j => degs j.succ) hR (pairWord u w)
  | false, k + 1, degs, _, _, hR, u =>
      forall_congr' fun w => imp_congr_right fun _ =>
        altQuantSat_congr true k (fun j => degs j.succ) hR (pairWord u w)

/-- Every quantifier domain in `altQuantSat` is nonempty (`[]` has length `0`), so the constant
`true` base predicate always holds. -/
theorem altQuantSat_const_true :
    ∀ (pol : Bool) (k : Nat) (degs : Fin k → Nat) (u : Word),
      altQuantSat pol k degs (fun _ => true) u
  | _, 0, _, _ => rfl
  | true, k + 1, degs, u =>
      ⟨[], Nat.zero_le _, altQuantSat_const_true false k (fun j => degs j.succ) (pairWord u [])⟩
  | false, k + 1, degs, u =>
      fun w _ => altQuantSat_const_true true k (fun j => degs j.succ) (pairWord u w)

/-- Because every quantifier domain is nonempty, the constant `false` base predicate never holds. -/
theorem altQuantSat_const_false :
    ∀ (pol : Bool) (k : Nat) (degs : Fin k → Nat) (u : Word),
      ¬ altQuantSat pol k degs (fun _ => false) u
  | _, 0, _, _ => Bool.false_ne_true
  | true, k + 1, degs, u => by
      rintro ⟨w, _, h⟩
      exact altQuantSat_const_false false k (fun j => degs j.succ) (pairWord u w) h
  | false, k + 1, degs, u => by
      intro h
      exact altQuantSat_const_false true k (fun j => degs j.succ) (pairWord u [])
        (h [] (Nat.zero_le _))

/-- Pulling a constant Boolean conjunct out of `altQuantSat`. -/
theorem altQuantSat_const_and (c : Bool) (pol : Bool) (k : Nat) (degs : Fin k → Nat)
    (R : Word → Bool) (u : Word) :
    altQuantSat pol k degs (fun z => c && R z) u ↔ (c = true ∧ altQuantSat pol k degs R u) := by
  cases c with
  | true =>
      simp only [Bool.true_and, true_and]
  | false =>
      constructor
      · intro h
        exact False.elim (altQuantSat_const_false pol k degs u
          ((altQuantSat_congr pol k degs (fun _ => rfl) u).mp h))
      · rintro ⟨hc, _⟩; cases hc

/-- Pulling a constant Boolean antecedent out of `altQuantSat`. -/
theorem altQuantSat_const_imp (c : Bool) (pol : Bool) (k : Nat) (degs : Fin k → Nat)
    (R : Word → Bool) (u : Word) :
    altQuantSat pol k degs (fun z => (!c) || R z) u ↔ (c = true → altQuantSat pol k degs R u) := by
  cases c with
  | true =>
      simp only [Bool.not_true, Bool.false_or, true_implies]
  | false =>
      constructor
      · intro _ hc; cases hc
      · intro _
        exact (altQuantSat_congr pol k degs (R₁ := fun _ => true)
          (R₂ := fun z => (!false) || R z) (fun _ => rfl) u).mp
          (altQuantSat_const_true pol k degs u)

/-- Unified alternating level-`i` polynomial hierarchy class `InBM_Alt pol i L`: `InBM_SigmaP i L`
when `pol = true` and `InBM_PiP i L` when `pol = false`. -/
def InBM_Alt (pol : Bool) (i : Nat) (L : Word → Bool) : Prop :=
  ∃ (degs : Fin i → Nat) (R : Word → Bool),
    InBM_P R ∧ ∀ x : Word, L x = true ↔ altQuantSat pol i degs R x

/-- Level `i` of the existential Polynomial Hierarchy `Σ^p_i` on clocked `BinaryMachine`s. -/
def InBM_SigmaP (i : Nat) (L : Word → Bool) : Prop :=
  InBM_Alt true i L

/-- Level `i` of the universal Polynomial Hierarchy `Π^p_i` on clocked `BinaryMachine`s. -/
def InBM_PiP (i : Nat) (L : Word → Bool) : Prop :=
  InBM_Alt false i L

/-- Full Polynomial Hierarchy `PH = ⋃_{i : Nat} Σ^p_i` on clocked `BinaryMachine`s. -/
def InBM_PH (L : Word → Bool) : Prop :=
  ∃ i : Nat, InBM_SigmaP i L

/-! ## Section 2: Public `CorePolyTimeFn` Combinators, `Σ^B_0` Evaluation, & Guarded Closure -/

/-- Exact bridge between clocked `BinaryMachine` `InBM_P L` and `CorePolyTimeFn (fun x => [L x])`. -/
theorem inBM_P_iff_corePolyTimeFn (L : Word → Bool) :
    InBM_P L ↔ CorePolyTimeFn (fun x => [L x]) :=
  (bmPolyTimeFn_singleton_iff_inBM_P L).symm.trans (corePolyTimeFn_iff_bmPolyTimeFn _).symm

/-- Convert a word to its unary length representation `List.replicate (f u).length true`. -/
theorem core_toUnary {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => List.replicate (f u).length true) :=
  (core_unaryLenMul hf (core_const [true])).of_eq fun u => by simp

/-- Extract the leading bit of `f u`, defaulting to `false` on `[]`. -/
theorem core_headBool {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => [(f u).headD false]) :=
  (core_ite (core_comp core_headBit hf) (core_const [true]) (core_const [false])).of_eq fun u => by
    cases f u with
    | nil => rfl
    | cons b _ => cases b <;> rfl

/-- Boolean negation in `CorePolyTimeFn`. -/
theorem core_notBool {p : Word → Bool} (hp : CorePolyTimeFn (fun u => [p u])) :
    CorePolyTimeFn (fun u => [!p u]) :=
  (core_iteBool hp (core_const [false]) (core_const [true])).of_eq fun u => by cases p u <;> rfl

/-- Boolean conjunction in `CorePolyTimeFn`. -/
theorem core_andBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun u => [p u])) (hq : CorePolyTimeFn (fun u => [q u])) :
    CorePolyTimeFn (fun u => [p u && q u]) :=
  (core_iteBool hp hq (core_const [false])).of_eq fun u => by cases p u <;> rfl

/-- Boolean disjunction in `CorePolyTimeFn`. -/
theorem core_orBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun u => [p u])) (hq : CorePolyTimeFn (fun u => [q u])) :
    CorePolyTimeFn (fun u => [p u || q u]) :=
  (core_iteBool hp (core_const [true]) hq).of_eq fun u => by cases p u <;> rfl

/-- Boolean implication in `CorePolyTimeFn`. -/
theorem core_impBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun u => [p u])) (hq : CorePolyTimeFn (fun u => [q u])) :
    CorePolyTimeFn (fun u => [!p u || q u]) :=
  core_orBool (core_notBool hp) hq

/-- Drop `(kFn u).length` leading bits from `wFn u` in `CorePolyTimeFn`. -/
theorem core_drop {wFn kFn : Word → Word}
    (hw : CorePolyTimeFn wFn) (hk : CorePolyTimeFn kFn) :
    CorePolyTimeFn (fun u => (wFn u).drop (kFn u).length) := by
  rcases hw with ⟨ww⟩
  let step : Bool → Word → Word → Word := fun _ acc _ => acc.tail
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_tailW_of (core_fst_of core_snd)
  have hloop := core_loopBits_bounded hk ⟨ww⟩ hstep
    (fun u acc => acc.length ≤ (wFn u).length) ww.coeff ww.deg
    (fun _ => Nat.le_refl _)
    (fun u _ acc hle => by
      refine ⟨Nat.le_trans hle (ww.len_le u), ?_⟩
      dsimp only [step]
      cases acc with
      | nil => exact Nat.zero_le _
      | cons _ tl => simp only [List.tail_cons]; simp only [List.length_cons] at hle; omega)
  have hfold : ∀ (ks w u : Word), ks.foldl (fun a b => step b a u) w = w.drop ks.length := by
    intro ks
    induction ks with
    | nil => intros; rfl
    | cons _ ks ih =>
        intro w u
        rw [List.foldl_cons, ih _ u, List.length_cons]
        cases w with
        | nil => simp [step]
        | cons _ tl => simp [step]
  exact hloop.of_eq fun u => hfold (kFn u) (wFn u) u

/-- Take `(kFn u).length` leading bits from `wFn u` in `CorePolyTimeFn`. -/
theorem core_take {wFn kFn : Word → Word}
    (hw : CorePolyTimeFn wFn) (hk : CorePolyTimeFn kFn) :
    CorePolyTimeFn (fun u => (wFn u).take (kFn u).length) := by
  rcases hw with ⟨ww⟩
  rcases hk with ⟨wk⟩
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let remK := fstWord (fstWord acc)
    let remW := sndWord (fstWord acc)
    let out := sndWord acc
    if remK.isEmpty || remW.isEmpty then acc
    else pairWord (pairWord remK.tail remW.tail) (remW.headD false :: out)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hremK := core_fst_of (core_fst_of hacc)
  have hremW := core_snd_of (core_fst_of hacc)
  have hout := core_snd_of hacc
  have hstop : CorePolyTimeFn (fun p => [(fstWord (fstWord (fstWord (sndWord p)))).isEmpty ||
      (sndWord (fstWord (fstWord (sndWord p)))).isEmpty]) :=
    core_orBool (core_isNil_of hremK) (core_isNil_of hremW)
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool hstop hacc
      (core_pair (core_pair (core_tailW_of hremK) (core_tailW_of hremW))
        (core_iteBool (core_headBool hremW) (core_consBit_of hout true)
          (core_consBit_of hout false)))).of_eq fun p => by
      dsimp only [step]
      cases fstWord (fstWord (fstWord (sndWord p))) with
      | nil => rfl
      | cons _ _ =>
          cases sndWord (fstWord (fstWord (sndWord p))) with
          | nil => rfl
          | cons b _ => cases b <;> rfl
  let D := max ww.deg wk.deg
  let C := 4 * ww.coeff + 5 * wk.coeff + 8
  have hloop := core_loopBits_bounded ⟨wk⟩
    (core_pair (core_pair ⟨wk⟩ ⟨ww⟩) (core_const [])) hstep
    (fun u acc => ∃ remK remW out, acc = pairWord (pairWord remK remW) out ∧
      remK.length ≤ (kFn u).length ∧ remW.length + out.length = (wFn u).length)
    C D
    (fun u => ⟨kFn u, wFn u, [], rfl, Nat.le_refl _, Nat.add_zero _⟩)
    (fun u _ acc ⟨remK, remW, out, heq, hkl, hsum⟩ => by
      subst heq
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have hw_le : (wFn u).length ≤ ww.coeff * (u.length + 1) ^ D :=
        Nat.le_trans (ww.len_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (Nat.le_max_left _ _)))
      have hk_le : (kFn u).length ≤ wk.coeff * (u.length + 1) ^ D :=
        Nat.le_trans (wk.len_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (Nat.le_max_right _ _)))
      have h1 : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos hn
      refine ⟨by
        rw [pairWord_length, pairWord_length]
        dsimp only [C]
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
        omega, ?_⟩
      cases remK with
      | nil => exact ⟨[], remW, out, by simp [step], hkl, hsum⟩
      | cons _ rks =>
          cases remW with
          | nil => exact ⟨_ :: rks, [], out, by simp [step], hkl, hsum⟩
          | cons b rws =>
              exact ⟨rks, rws, b :: out, by simp [step],
                by simp only [List.length_cons] at hkl; omega,
                by simp only [List.length_cons] at hsum ⊢; omega⟩)
  have hfold : ∀ (ks remK remW out u : Word), remK.length = ks.length →
      sndWord (ks.foldl (fun a b => step b a u) (pairWord (pairWord remK remW) out)) =
        (remW.take ks.length).reverse ++ out := by
    intro ks
    induction ks with
    | nil => intros; simp
    | cons b₀ ks ih =>
        intro remK remW out u hlen
        cases remK with
        | nil => simp at hlen
        | cons c rks =>
            rw [List.foldl_cons]
            cases remW with
            | nil =>
                have hst : step b₀ (pairWord (pairWord (c :: rks) []) out) u =
                    pairWord (pairWord (c :: rks) []) out := by simp [step]
                rw [hst]
                have hconst : ∀ (ls : Word),
                    ls.foldl (fun a b => step b a u) (pairWord (pairWord (c :: rks) []) out) =
                      pairWord (pairWord (c :: rks) []) out := by
                  intro ls; induction ls with
                  | nil => rfl
                  | cons b₁ ls ihs =>
                      rw [List.foldl_cons]
                      have h1 : step b₁ (pairWord (pairWord (c :: rks) []) out) u =
                          pairWord (pairWord (c :: rks) []) out := by simp [step]
                      rw [h1]; exact ihs
                rw [hconst ks]
                simp
            | cons d rws =>
                have hst : step b₀ (pairWord (pairWord (c :: rks) (d :: rws)) out) u =
                    pairWord (pairWord rks rws) (d :: out) := by simp [step]
                rw [hst, ih rks rws (d :: out) u (Nat.succ.inj hlen)]
                simp [List.take_succ_cons, List.reverse_cons, List.append_assoc]
  exact (core_comp core_rev (core_snd_of hloop)).of_eq fun u => by
    have hf := hfold (kFn u) (kFn u) (wFn u) [] u rfl
    rw [hf, List.append_nil, List.reverse_reverse]

private theorem list_drop_replicate_true : ∀ (a b : Nat),
    (List.replicate a true).drop b = List.replicate (a - b) true
  | _, 0 => by simp
  | 0, _ + 1 => by simp
  | _ + 1, _ + 1 => by simp

private theorem lookup_eq_headD_drop (w : Word) : ∀ i : Nat,
    OracleCircuit.lookup w i = (w.drop i).headD false
  | 0 => by cases w <;> rfl
  | i + 1 => by
      cases w with
      | nil => rfl
      | cons _ tl =>
          simp only [List.drop_succ_cons, OracleCircuit.lookup, List.getElem?_cons_succ]
          exact lookup_eq_headD_drop tl i

/-- Length comparison `(f u).length ≤ (g u).length` in `CorePolyTimeFn`. -/
theorem core_lenLe {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => [decide ((f u).length ≤ (g u).length)]) :=
  (core_isNil_of (core_drop (core_toUnary hf) (core_toUnary hg))).of_eq fun u => by
    rw [List.length_replicate, list_drop_replicate_true]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.isEmpty_iff, List.replicate_eq_nil_iff, decide_eq_true_iff]
    omega

/-- Strict length comparison `(f u).length < (g u).length` in `CorePolyTimeFn`. -/
theorem core_lenLt {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => [decide ((f u).length < (g u).length)]) :=
  (core_lenLe (core_consBit_of hf true) hg).of_eq fun _ => rfl

/-- Length equality `(f u).length = (g u).length` in `CorePolyTimeFn`. -/
theorem core_lenEq {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => [decide ((f u).length = (g u).length)]) :=
  (core_andBool (core_lenLe hf hg) (core_lenLe hg hf)).of_eq fun u => by
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_iff]
    omega

/-- Polynomial-bound unary generator `u ↦ List.replicate (((f u).length + 2) ^ d) true`. -/
theorem core_polyPlusTwoUnary {f : Word → Word} (hf : CorePolyTimeFn f) :
    ∀ d : Nat, CorePolyTimeFn (fun u => List.replicate (((f u).length + 2) ^ d) true)
  | 0 => (core_const [true]).of_eq fun _ => by simp
  | d + 1 =>
      (core_unaryLenMul (core_polyPlusTwoUnary hf d)
        (core_consBit_of (core_consBit_of hf true) true)).of_eq fun u => by
          simp only [List.length_replicate, List.length_cons, Nat.pow_succ]

/-- Every `NumTerm` evaluates in unary inside `CorePolyTimeFn` given `CorePolyTimeFn`
environments `ρFn` and `σFn`. -/
theorem core_numTerm_eval (t : NumTerm) :
    ∀ {ρFn : Word → Nat → Nat} {σFn : Word → Nat → Word},
      (∀ y, CorePolyTimeFn (fun u => List.replicate (ρFn u y) true)) →
      (∀ U, CorePolyTimeFn (fun u => σFn u U)) →
      CorePolyTimeFn (fun u => List.replicate (t.eval (ρFn u) (σFn u)) true) := by
  induction t with
  | zero => intro _ _ _ _; exact core_const []
  | one => intro _ _ _ _; exact core_const [true]
  | var y => intro _ _ hρ _; exact hρ y
  | len U => intro _ _ _ hσ; exact core_toUnary (hσ U)
  | add t₁ t₂ ih₁ ih₂ =>
      intro ρFn σFn hρ hσ
      exact (core_append (ih₁ hρ hσ) (ih₂ hρ hσ)).of_eq fun u => by
        dsimp only [NumTerm.eval, NumTerm.evalLen]
        exact (List.replicate_add (t₁.eval (ρFn u) (σFn u)) (t₂.eval (ρFn u) (σFn u)) true).symm
  | mul t₁ t₂ ih₁ ih₂ =>
      intro ρFn σFn hρ hσ
      exact (core_unaryLenMul (ih₁ hρ hσ) (ih₂ hρ hσ)).of_eq fun u => by
        simp only [List.length_replicate]; dsimp only [NumTerm.eval, NumTerm.evalLen]

/-- Bounded universal loop `(List.range (bFn u).length).all (fun m => P u m)` in `CorePolyTimeFn`. -/
theorem core_boundedAll {bFn : Word → Word} {P : Word → Nat → Bool}
    (hb : CorePolyTimeFn bFn)
    (hP : CorePolyTimeFn (fun p => [P (fstWord p) (sndWord p).length])) :
    CorePolyTimeFn (fun u => [(List.range (bFn u).length).all fun m => P u m]) := by
  rcases hb with ⟨wb⟩
  let step : Bool → Word → Word → Word := fun _ acc u =>
    let rem := fstWord (fstWord acc)
    let idx := sndWord (fstWord acc)
    let ok := (sndWord acc).headD false
    if rem.isEmpty then acc
    else pairWord (pairWord rem.tail (true :: idx)) [ok && P u idx.length]
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hu : CorePolyTimeFn (fun p : Word => sndWord (sndWord p)) := core_snd_of core_snd
  have hrem := core_fst_of (core_fst_of hacc)
  have hidx := core_snd_of (core_fst_of hacc)
  have hok := core_headBool (core_snd_of hacc)
  have hbit : CorePolyTimeFn (fun p =>
      [P (sndWord (sndWord p)) (sndWord (fstWord (fstWord (sndWord p)))).length]) :=
    (core_comp hP (core_pair hu hidx)).of_eq fun p => by simp
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_pair (core_tailW_of hrem) (core_consBit_of hidx true))
        (core_andBool hok hbit))).of_eq fun p => by
      dsimp only [step]
      cases fstWord (fstWord (fstWord (sndWord p))) <;> rfl
  have hloop := core_loopBits_bounded ⟨wb⟩
    (core_pair (core_pair ⟨wb⟩ (core_const [])) (core_const [true])) hstep
    (fun u acc => ∃ rem idx ok, acc = pairWord (pairWord rem idx) [ok] ∧
      rem.length + idx.length = (bFn u).length)
    (4 * wb.coeff + 9) wb.deg
    (fun u => ⟨bFn u, [], true, rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, idx, ok, heq, hsum⟩ => by
      subst heq
      have hbl := wb.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ wb.deg := Nat.pow_pos (Nat.succ_pos _)
      refine ⟨by
        rw [pairWord_length, pairWord_length, List.length_singleton]
        rw [Nat.add_mul, Nat.mul_assoc]
        omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], idx, ok, by simp [step], hsum⟩
      | cons _ rs =>
          exact ⟨rs, true :: idx, ok && P u idx.length, by simp [step],
            by simp only [List.length_cons] at hsum ⊢; omega⟩)
  have hfold : ∀ (ks rem idx : Word) (ok : Bool) (u : Word), rem.length = ks.length →
      sndWord (ks.foldl (fun a b => step b a u) (pairWord (pairWord rem idx) [ok])) =
        [ok && (List.range ks.length).all fun k => P u (idx.length + k)] := by
    intro ks
    induction ks with
    | nil => intros; simp
    | cons b₀ ks ih =>
        intro rem idx ok u hlen
        cases rem with
        | nil => simp at hlen
        | cons c rs =>
            rw [List.foldl_cons]
            have hst : step b₀ (pairWord (pairWord (c :: rs) idx) [ok]) u =
                pairWord (pairWord rs (true :: idx)) [ok && P u idx.length] := by simp [step]
            rw [hst, ih rs (true :: idx) (ok && P u idx.length) u (Nat.succ.inj hlen)]
            congr 1
            simp only [List.length_cons]
            rw [List.range_succ_eq_map, List.all_cons, List.all_map]
            simp only [Nat.add_zero, Bool.and_assoc]
            congr 2
            congr 1
            funext k
            dsimp only [Function.comp_def]
            rw [show idx.length + 1 + k = idx.length + (k + 1) by omega]
  exact (core_snd_of hloop).of_eq fun u => by
    rw [hfold (bFn u) (bFn u) [] true u rfl]
    simp

/-- Bounded existential loop `(List.range (bFn u).length).any (fun m => P u m)` in
`CorePolyTimeFn`. -/
theorem core_boundedAny {bFn : Word → Word} {P : Word → Nat → Bool}
    (hb : CorePolyTimeFn bFn)
    (hP : CorePolyTimeFn (fun p => [P (fstWord p) (sndWord p).length])) :
    CorePolyTimeFn (fun u => [(List.range (bFn u).length).any fun m => P u m]) := by
  have hall := core_boundedAll (P := fun u m => !P u m) hb (core_notBool hP)
  refine (core_notBool hall).of_eq fun u => ?_
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', List.all_eq_false, List.any_eq_true]
  constructor
  · rintro ⟨m, hm, h⟩
    refine ⟨m, hm, ?_⟩
    cases hb : P u m with
    | true => rfl
    | false => rw [hb] at h; cases h rfl
  · rintro ⟨m, hm, h⟩
    exact ⟨m, hm, by rw [h]; decide⟩

/-- Every `SigmaB0Form` evaluates in `CorePolyTimeFn` given `CorePolyTimeFn` environments. -/
theorem core_sigmaB0_eval (φ : SigmaB0Form) :
    ∀ {ρFn : Word → Nat → Nat} {σFn : Word → Nat → Word},
      (∀ y, CorePolyTimeFn (fun u => List.replicate (ρFn u y) true)) →
      (∀ U, CorePolyTimeFn (fun u => σFn u U)) →
      CorePolyTimeFn (fun u => [satSigmaB0 (ρFn u) (σFn u) φ]) := by
  induction φ with
  | const b => intro _ _ _ _; exact core_const [b]
  | eq t₁ t₂ =>
      intro ρFn σFn hρ hσ
      exact (core_lenEq (core_numTerm_eval t₁ hρ hσ) (core_numTerm_eval t₂ hρ hσ)).of_eq fun u => by
        simp only [satSigmaB0, List.length_replicate]
  | le t₁ t₂ =>
      intro ρFn σFn hρ hσ
      exact (core_lenLe (core_numTerm_eval t₁ hρ hσ) (core_numTerm_eval t₂ hρ hσ)).of_eq fun u => by
        simp only [satSigmaB0, List.length_replicate]
  | lt t₁ t₂ =>
      intro ρFn σFn hρ hσ
      exact (core_lenLt (core_numTerm_eval t₁ hρ hσ) (core_numTerm_eval t₂ hρ hσ)).of_eq fun u => by
        simp only [satSigmaB0, List.length_replicate]
  | mem t U =>
      intro ρFn σFn hρ hσ
      exact (core_headBool (core_drop (hσ U) (core_numTerm_eval t hρ hσ))).of_eq fun u => by
        dsimp only [satSigmaB0]
        rw [List.length_replicate, lookup_eq_headD_drop]
  | neg ψ ih => intro ρFn σFn hρ hσ; exact core_notBool (ih hρ hσ)
  | and ψ₁ ψ₂ ih₁ ih₂ => intro ρFn σFn hρ hσ; exact core_andBool (ih₁ hρ hσ) (ih₂ hρ hσ)
  | or ψ₁ ψ₂ ih₁ ih₂ => intro ρFn σFn hρ hσ; exact core_orBool (ih₁ hρ hσ) (ih₂ hρ hσ)
  | bAll x b ψ ih =>
      intro ρFn σFn hρ hσ
      have hψ : CorePolyTimeFn (fun p =>
          [satSigmaB0 (updateEnv (ρFn (fstWord p)) x (sndWord p).length) (σFn (fstWord p)) ψ]) := by
        apply ih
        · intro y
          by_cases hy : y = x
          · subst hy; exact (core_toUnary core_snd).of_eq fun p => by simp [updateEnv_same]
          · exact (core_comp (hρ y) core_fst).of_eq fun p => by simp [updateEnv_ne _ _ hy]
        · intro U; exact core_comp (hσ U) core_fst
      exact (core_boundedAll (P := fun u m => satSigmaB0 (updateEnv (ρFn u) x m) (σFn u) ψ)
        (core_numTerm_eval b hρ hσ) hψ).of_eq fun u => by
        simp only [satSigmaB0, List.length_replicate]
  | bEx x b ψ ih =>
      intro ρFn σFn hρ hσ
      have hψ : CorePolyTimeFn (fun p =>
          [satSigmaB0 (updateEnv (ρFn (fstWord p)) x (sndWord p).length) (σFn (fstWord p)) ψ]) := by
        apply ih
        · intro y
          by_cases hy : y = x
          · subst hy; exact (core_toUnary core_snd).of_eq fun p => by simp [updateEnv_same]
          · exact (core_comp (hρ y) core_fst).of_eq fun p => by simp [updateEnv_ne _ _ hy]
        · intro U; exact core_comp (hσ U) core_fst
      exact (core_boundedAny (P := fun u m => satSigmaB0 (updateEnv (ρFn u) x m) (σFn u) ψ)
        (core_numTerm_eval b hρ hσ) hψ).of_eq fun u => by
        simp only [satSigmaB0, List.length_replicate]

/-- Every `SigmaB0StrDef` evaluates in `CorePolyTimeFn` given `CorePolyTimeFn` environments. -/
theorem core_strDef_eval (F : SigmaB0StrDef) {ρFn : Word → Nat → Nat} {σFn : Word → Nat → Word}
    (hρ : ∀ y, CorePolyTimeFn (fun u => List.replicate (ρFn u y) true))
    (hσ : ∀ U, CorePolyTimeFn (fun u => σFn u U)) :
    CorePolyTimeFn (fun u => F.eval (ρFn u) (σFn u)) := by
  have hL := core_numTerm_eval F.lenTerm hρ hσ
  rcases hL with ⟨wL⟩
  have hbitF : CorePolyTimeFn (fun p =>
      [satSigmaB0 (updateEnv (ρFn (fstWord p)) F.bitVar (sndWord p).length)
        (σFn (fstWord p)) F.bitForm]) := by
    apply core_sigmaB0_eval
    · intro y
      by_cases hy : y = F.bitVar
      · subst hy; exact (core_toUnary core_snd).of_eq fun p => by simp [updateEnv_same]
      · exact (core_comp (hρ y) core_fst).of_eq fun p => by simp [updateEnv_ne _ _ hy]
    · intro U; exact core_comp (hσ U) core_fst
  let step : Bool → Word → Word → Word := fun _ acc u =>
    let rem := fstWord (fstWord acc)
    let idx := sndWord (fstWord acc)
    let out := sndWord acc
    if rem.isEmpty then acc
    else
      let bit := satSigmaB0 (updateEnv (ρFn u) F.bitVar idx.length) (σFn u) F.bitForm
      pairWord (pairWord rem.tail (true :: idx)) (bit :: out)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hu : CorePolyTimeFn (fun p : Word => sndWord (sndWord p)) := core_snd_of core_snd
  have hrem := core_fst_of (core_fst_of hacc)
  have hidx := core_snd_of (core_fst_of hacc)
  have hout := core_snd_of hacc
  have hbit : CorePolyTimeFn (fun p =>
      [satSigmaB0 (updateEnv (ρFn (sndWord (sndWord p))) F.bitVar
        (sndWord (fstWord (fstWord (sndWord p)))).length)
        (σFn (sndWord (sndWord p))) F.bitForm]) :=
    (core_comp hbitF (core_pair hu hidx)).of_eq fun p => by simp
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_pair (core_tailW_of hrem) (core_consBit_of hidx true))
        (core_iteBool hbit (core_consBit_of hout true)
          (core_consBit_of hout false)))).of_eq fun p => by
      dsimp only [step]
      cases fstWord (fstWord (fstWord (sndWord p))) with
      | nil => rfl
      | cons _ _ =>
          cases satSigmaB0 (updateEnv (ρFn (sndWord (sndWord p))) F.bitVar
            (sndWord (fstWord (fstWord (sndWord p)))).length)
            (σFn (sndWord (sndWord p))) F.bitForm <;> rfl
  have hloop := core_loopBits_bounded ⟨wL⟩
    (core_pair (core_pair ⟨wL⟩ (core_const [])) (core_const [])) hstep
    (fun u acc => ∃ rem idx out, acc = pairWord (pairWord rem idx) out ∧
      rem.length + idx.length = F.lenTerm.eval (ρFn u) (σFn u) ∧ out.length = idx.length)
    (5 * wL.coeff + 8) wL.deg
    (fun u => ⟨List.replicate (F.lenTerm.eval (ρFn u) (σFn u)) true, [], [], rfl, by simp, rfl⟩)
    (fun u _ acc ⟨rem, idx, out, heq, hsum, hol⟩ => by
      subst heq
      have hl_le : F.lenTerm.eval (ρFn u) (σFn u) ≤ wL.coeff * (u.length + 1) ^ wL.deg := by
        have := wL.len_le u; rwa [List.length_replicate] at this
      have h1 : 1 ≤ (u.length + 1) ^ wL.deg := Nat.pow_pos (Nat.succ_pos _)
      refine ⟨by
        rw [pairWord_length, pairWord_length]
        rw [Nat.add_mul, Nat.mul_assoc]
        omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], idx, out, by simp [step], hsum, hol⟩
      | cons _ rs =>
          exact ⟨rs, true :: idx,
            satSigmaB0 (updateEnv (ρFn u) F.bitVar idx.length) (σFn u) F.bitForm :: out,
            by simp [step],
            by simp only [List.length_cons] at hsum ⊢; omega,
            by simp only [List.length_cons, hol]⟩)
  have hfold : ∀ (ks rem idx out u : Word), rem.length = ks.length →
      sndWord (ks.foldl (fun a b => step b a u) (pairWord (pairWord rem idx) out)) =
        ((List.range ks.length).map fun k =>
          satSigmaB0 (updateEnv (ρFn u) F.bitVar (idx.length + k)) (σFn u) F.bitForm).reverse ++
          out := by
    intro ks
    induction ks with
    | nil => intros; simp
    | cons b₀ ks ih =>
        intro rem idx out u hlen
        cases rem with
        | nil => simp at hlen
        | cons c rs =>
            rw [List.foldl_cons]
            let bit := satSigmaB0 (updateEnv (ρFn u) F.bitVar idx.length) (σFn u) F.bitForm
            have hst : step b₀ (pairWord (pairWord (c :: rs) idx) out) u =
                pairWord (pairWord rs (true :: idx)) (bit :: out) := by simp [step, bit]
            rw [hst, ih rs (true :: idx) (bit :: out) u (Nat.succ.inj hlen)]
            simp only [List.length_cons]
            rw [List.range_succ_eq_map, List.map_cons, List.map_map,
              List.reverse_cons, List.append_assoc, List.singleton_append]
            simp only [Nat.add_zero]
            congr 2
            apply List.map_congr_left
            intro k _
            dsimp only [Function.comp_def]
            rw [show idx.length + 1 + k = idx.length + (k + 1) by omega]
  exact (core_comp core_rev (core_snd_of hloop)).of_eq fun u => by
    have hf := hfold (List.replicate (F.lenTerm.eval (ρFn u) (σFn u)) true)
      (List.replicate (F.lenTerm.eval (ρFn u) (σFn u)) true) [] [] u rfl
    rw [hf, List.append_nil, List.reverse_reverse, List.length_replicate]
    simp [SigmaB0StrDef.eval]

/-- `InBM_P` is closed under Boolean negation. -/
theorem inBM_P_not {L : Word → Bool} (hL : InBM_P L) : InBM_P (fun x => !L x) :=
  (inBM_P_iff_corePolyTimeFn _).mpr (core_notBool ((inBM_P_iff_corePolyTimeFn L).mp hL))

/-- `InBM_P` is closed under Boolean conjunction. -/
theorem inBM_P_and {L₁ L₂ : Word → Bool} (h₁ : InBM_P L₁) (h₂ : InBM_P L₂) :
    InBM_P (fun x => L₁ x && L₂ x) :=
  (inBM_P_iff_corePolyTimeFn _).mpr
    (core_andBool ((inBM_P_iff_corePolyTimeFn L₁).mp h₁) ((inBM_P_iff_corePolyTimeFn L₂).mp h₂))

/-- `InBM_P` is closed under Boolean disjunction. -/
theorem inBM_P_or {L₁ L₂ : Word → Bool} (h₁ : InBM_P L₁) (h₂ : InBM_P L₂) :
    InBM_P (fun x => L₁ x || L₂ x) :=
  (inBM_P_iff_corePolyTimeFn _).mpr
    (core_orBool ((inBM_P_iff_corePolyTimeFn L₁).mp h₁) ((inBM_P_iff_corePolyTimeFn L₂).mp h₂))

/-- `InBM_P` is closed under polynomial-time `InBM_FP` precomposition. -/
theorem inBM_P_precomp {L : Word → Bool} {f : Word → Word} (hL : InBM_P L) (hf : InBM_FP f) :
    InBM_P (fun x => L (f x)) :=
  (inBM_P_iff_corePolyTimeFn _).mpr
    (core_comp ((inBM_P_iff_corePolyTimeFn L).mp hL) ((corePolyTimeFn_iff_bmPolyTimeFn f).mpr hf))

/-- Strip `k` right-nested `pairWord` witnesses, recovering the prefix `u` from
`pairWord (... (pairWord u w_0) ...) w_{k-1}`. -/
def stripK : Nat → Word → Word
  | 0, z => z
  | k + 1, z => stripK k (fstWord z)

/-- `stripK k` recovers `u` after `k` steps of `pairWord`. -/
@[simp] theorem stripK_pairWord_succ (k : Nat) (u w : Word) :
    stripK (k + 1) (pairWord u w) = stripK k u := by
  simp only [stripK, fstWord_pairWord]

/-- `stripK k` is computable in `CorePolyTimeFn`. -/
theorem core_stripK : ∀ k : Nat, CorePolyTimeFn (stripK k)
  | 0 => core_id
  | k + 1 => (core_comp (core_stripK k) core_fst).of_eq fun _ => rfl

/-- Replace the base word `x` beneath `k` nested `pairWord` witnesses with `f x`. -/
def replaceBase (f : Word → Word) : Nat → Word → Word
  | 0, z => f z
  | k + 1, z => pairWord (replaceBase f k (fstWord z)) (sndWord z)

/-- `replaceBase f` commutes cleanly with `pairWord`. -/
@[simp] theorem replaceBase_pairWord (f : Word → Word) (k : Nat) (u w : Word) :
    replaceBase f (k + 1) (pairWord u w) = pairWord (replaceBase f k u) w := by
  simp only [replaceBase, fstWord_pairWord, sndWord_pairWord]

/-- `replaceBase f k` is computable in `CorePolyTimeFn` whenever `f` is. -/
theorem core_replaceBase {f : Word → Word} (hf : CorePolyTimeFn f) :
    ∀ k : Nat, CorePolyTimeFn (replaceBase f k)
  | 0 => hf
  | k + 1 => core_pair (core_comp (core_replaceBase hf k) core_fst) core_snd

/-- Guarded alternating satisfaction, inserting a Boolean guard `guards j (pairWord u_j w_j)` at
each quantifier level `0 ≤ j < k`. -/
def guardedAltSat : Bool → (k : Nat) → (Fin k → Nat) → (Fin k → Word → Bool) →
    (Word → Bool) → Word → Prop
  | _, 0, _, _, R, u => R u = true
  | true, k + 1, degs, guards, R, u =>
      ∃ w : Word, w.length ≤ (u.length + 2) ^ (degs 0) ∧
        guards 0 (pairWord u w) = true ∧
        guardedAltSat false k (fun j => degs j.succ) (fun j => guards j.succ) R (pairWord u w)
  | false, k + 1, degs, guards, R, u =>
      ∀ w : Word, w.length ≤ (u.length + 2) ^ (degs 0) →
        guards 0 (pairWord u w) = true →
        guardedAltSat true k (fun j => degs j.succ) (fun j => guards j.succ) R (pairWord u w)

/-- Fold all per-level guards into a single base predicate on the final packed word `z`. -/
def guardedAltPred : Bool → (k : Nat) → (Fin k → Word → Bool) → (Word → Bool) → Word → Bool
  | _, 0, _, R, z => R z
  | true, k + 1, guards, R, z =>
      guards 0 (stripK k z) &&
        guardedAltPred false k (fun j => guards j.succ) R z
  | false, k + 1, guards, R, z =>
      !(guards 0 (stripK k z)) ||
        guardedAltPred true k (fun j => guards j.succ) R z

private theorem stripK_fstWord_comm : ∀ (k : Nat) (z : Word),
    stripK k (fstWord z) = fstWord (stripK k z)
  | 0, _ => rfl
  | k + 1, z => stripK_fstWord_comm k (fstWord z)

private theorem stripK_iter_pairWord :
    ∀ (pol : Bool) (k : Nat) (degs : Fin k → Nat) (u : Word) (P : Word → Word → Bool),
      altQuantSat pol k degs (fun z => P (stripK k z) z) u ↔
        altQuantSat pol k degs (fun z => P u z) u
  | _, 0, _, _, _ => Iff.rfl
  | true, k + 1, degs, u, P =>
      exists_congr fun w => and_congr_right fun _ => by
        have h1 := stripK_iter_pairWord false k (fun j => degs j.succ) (pairWord u w)
          (fun v z => P (fstWord v) z)
        simpa only [stripK, stripK_fstWord_comm, fstWord_pairWord] using h1
  | false, k + 1, degs, u, P =>
      forall_congr' fun w => imp_congr_right fun _ => by
        have h1 := stripK_iter_pairWord true k (fun j => degs j.succ) (pairWord u w)
          (fun v z => P (fstWord v) z)
        simpa only [stripK, stripK_fstWord_comm, fstWord_pairWord] using h1

/-- Exact equivalence between `altQuantSat` with `guardedAltPred` and `guardedAltSat`. -/
theorem altQuantSat_guarded :
    ∀ (pol : Bool) (k : Nat) (degs : Fin k → Nat) (guards : Fin k → Word → Bool)
      (R : Word → Bool) (u : Word),
      altQuantSat pol k degs (guardedAltPred pol k guards R) u ↔
        guardedAltSat pol k degs guards R u
  | _, 0, _, _, _, _ => Iff.rfl
  | true, k + 1, degs, guards, R, u => by
      dsimp only [altQuantSat, guardedAltSat]
      refine exists_congr fun w => and_congr_right fun _ => ?_
      change altQuantSat false k (fun j => degs j.succ)
        (fun z => guards 0 (stripK k z) && guardedAltPred false k (fun j => guards j.succ) R z)
        (pairWord u w) ↔ _
      have hstrip := stripK_iter_pairWord false k (fun j => degs j.succ) (pairWord u w)
        (fun v z => guards 0 v && guardedAltPred false k (fun j => guards j.succ) R z)
      rw [hstrip, altQuantSat_const_and, altQuantSat_guarded false k]
  | false, k + 1, degs, guards, R, u => by
      dsimp only [altQuantSat, guardedAltSat]
      refine forall_congr' fun w => imp_congr_right fun _ => ?_
      change altQuantSat true k (fun j => degs j.succ)
        (fun z => !(guards 0 (stripK k z)) || guardedAltPred true k (fun j => guards j.succ) R z)
        (pairWord u w) ↔ _
      have hstrip := stripK_iter_pairWord true k (fun j => degs j.succ) (pairWord u w)
        (fun v z => !(guards 0 v) || guardedAltPred true k (fun j => guards j.succ) R z)
      rw [hstrip, altQuantSat_const_imp, altQuantSat_guarded true k]

/-- `guardedAltPred` preserves `InBM_P` whenever every level guard and base predicate lie in
`InBM_P`. -/
theorem inBM_P_guardedAltPred :
    ∀ (pol : Bool) (k : Nat) (guards : Fin k → Word → Bool) (R : Word → Bool),
      (∀ j, InBM_P (guards j)) → InBM_P R →
      InBM_P (guardedAltPred pol k guards R)
  | _, 0, _, _, _, hR => hR
  | true, k + 1, guards, R, hG, hR =>
      inBM_P_and
        ((inBM_P_iff_corePolyTimeFn _).mpr
          (core_comp ((inBM_P_iff_corePolyTimeFn _).mp (hG 0)) (core_stripK k)))
        (inBM_P_guardedAltPred false k (fun j => guards j.succ) R (fun j => hG j.succ) hR)
  | false, k + 1, guards, R, hG, hR =>
      inBM_P_or
        (inBM_P_not ((inBM_P_iff_corePolyTimeFn _).mpr
          (core_comp ((inBM_P_iff_corePolyTimeFn _).mp (hG 0)) (core_stripK k))))
        (inBM_P_guardedAltPred true k (fun j => guards j.succ) R (fun j => hG j.succ) hR)

/-- Elementary polynomial-domination inequality `c * (n + 1) ^ d ≤ (n + 2) ^ (c + d)`. -/
theorem coeff_poly_le_pow_plus_two (c d n : Nat) :
    c * (n + 1) ^ d ≤ (n + 2) ^ (c + d) := by
  have hc : c ≤ 2 ^ c := by
    induction c with
    | zero => exact Nat.zero_le _
    | succ k ih =>
        have h1 : 1 ≤ 2 ^ k := Nat.pow_pos (by omega)
        rw [Nat.pow_succ]; omega
  have h2 : 2 ^ c ≤ (n + 2) ^ c := Nat.pow_le_pow_left (by omega) c
  have hd : (n + 1) ^ d ≤ (n + 2) ^ d := Nat.pow_le_pow_left (by omega) d
  rw [Nat.pow_add]
  exact Nat.mul_le_mul (Nat.le_trans hc h2) hd

/-- Base level `Σ^p_0` coincides with clocked `BinaryMachine` `P` (`InBM_P`). -/
theorem inBM_SigmaP_zero_iff_inBM_P (L : Word → Bool) :
    InBM_SigmaP 0 L ↔ InBM_P L := by
  constructor
  · rintro ⟨_, R, hR, hspec⟩
    have heq : R = L := funext fun x => Bool.eq_iff_iff.mpr (hspec x).symm
    rwa [← heq]
  · intro hL
    exact ⟨Fin.elim0, L, hL, fun _ => Iff.rfl⟩

/-- Base level `Π^p_0` coincides with clocked `BinaryMachine` `P` (`InBM_P`). -/
theorem inBM_PiP_zero_iff_inBM_P (L : Word → Bool) :
    InBM_PiP 0 L ↔ InBM_P L := by
  constructor
  · rintro ⟨_, R, hR, hspec⟩
    have heq : R = L := funext fun x => Bool.eq_iff_iff.mpr (hspec x).symm
    rwa [← heq]
  · intro hL
    exact ⟨Fin.elim0, L, hL, fun _ => Iff.rfl⟩

/-- Exact complement duality `InBM_Alt pol i (fun x => !L x) ↔ InBM_Alt (!pol) i L`. -/
theorem inBM_Alt_compl_iff (pol : Bool) (i : Nat) (L : Word → Bool) :
    InBM_Alt pol i (fun x => !L x) ↔ InBM_Alt (!pol) i L := by
  constructor
  · rintro ⟨degs, R, hR, hspec⟩
    refine ⟨degs, fun z => !R z, inBM_P_not hR, fun x => ?_⟩
    rw [← altQuantSat_not_iff, ← hspec x]
    cases h : L x <;> simp [h]
  · rintro ⟨degs, R, hR, hspec⟩
    refine ⟨degs, fun z => !R z, inBM_P_not hR, fun x => ?_⟩
    have hneg := altQuantSat_not_iff (!pol) i degs R x
    rw [Bool.not_not] at hneg
    rw [← hneg, ← hspec x]
    cases h : L x <;> simp [h]

/-- Exact complement duality `InBM_SigmaP i (fun x => !L x) ↔ InBM_PiP i L`. -/
theorem inBM_SigmaP_compl_iff_inBM_PiP (i : Nat) (L : Word → Bool) :
    InBM_SigmaP i (fun x => !L x) ↔ InBM_PiP i L :=
  inBM_Alt_compl_iff true i L

/-- Exact complement duality `InBM_PiP i (fun x => !L x) ↔ InBM_SigmaP i L`. -/
theorem inBM_PiP_compl_iff_inBM_SigmaP (i : Nat) (L : Word → Bool) :
    InBM_PiP i (fun x => !L x) ↔ InBM_SigmaP i L :=
  inBM_Alt_compl_iff false i L

/-- Padding an `altQuantSat` prefix with one dummy innermost quantifier preserves truth. -/
private theorem altQuantSat_pad_end :
    ∀ (pol : Bool) (k : Nat) (degs : Fin k → Nat) (R : Word → Bool) (u : Word),
      altQuantSat pol (k + 1) (Fin.snoc degs 0) (fun z => R (fstWord z)) u ↔
        altQuantSat pol k degs R u
  | true, 0, _, R, u => by
      dsimp only [altQuantSat]
      constructor
      · rintro ⟨w, _, h⟩; simpa using h
      · intro h; exact ⟨[], Nat.zero_le _, by simpa using h⟩
  | false, 0, _, R, u => by
      dsimp only [altQuantSat]
      constructor
      · intro h; simpa using h [] (Nat.zero_le _)
      · intro h w _; simpa using h
  | true, k + 1, degs, R, u => by
      change (∃ w : Word, w.length ≤ (u.length + 2) ^ Fin.snoc (α := fun _ => Nat) degs 0 0 ∧
        altQuantSat false (k + 1) (fun j => Fin.snoc (α := fun _ => Nat) degs 0 j.succ)
          (fun z => R (fstWord z)) (pairWord u w)) ↔
        (∃ w : Word, w.length ≤ (u.length + 2) ^ degs 0 ∧
          altQuantSat false k (fun j => degs j.succ) R (pairWord u w))
      have h0 : Fin.snoc (α := fun _ => Nat) degs 0 (0 : Fin (k + 2)) = degs 0 := by
        simp [Fin.snoc]
      rw [h0]
      refine exists_congr fun w => and_congr_right fun _ => ?_
      have htail : (fun j : Fin (k + 1) => Fin.snoc (α := fun _ => Nat) degs 0 j.succ) =
          Fin.snoc (α := fun _ => Nat) (fun j : Fin k => degs j.succ) 0 := by
        funext j
        refine Fin.lastCases ?_ ?_ j
        · simp [Fin.snoc]
        · intro m; simp [Fin.snoc]; congr 1
      rw [htail]
      exact altQuantSat_pad_end false k (fun j => degs j.succ) R (pairWord u w)
  | false, k + 1, degs, R, u => by
      change (∀ w : Word, w.length ≤ (u.length + 2) ^ Fin.snoc (α := fun _ => Nat) degs 0 0 →
        altQuantSat true (k + 1) (fun j => Fin.snoc (α := fun _ => Nat) degs 0 j.succ)
          (fun z => R (fstWord z)) (pairWord u w)) ↔
        (∀ w : Word, w.length ≤ (u.length + 2) ^ degs 0 →
          altQuantSat true k (fun j => degs j.succ) R (pairWord u w))
      have h0 : Fin.snoc (α := fun _ => Nat) degs 0 (0 : Fin (k + 2)) = degs 0 := by
        simp [Fin.snoc]
      rw [h0]
      refine forall_congr' fun w => imp_congr_right fun _ => ?_
      have htail : (fun j : Fin (k + 1) => Fin.snoc (α := fun _ => Nat) degs 0 j.succ) =
          Fin.snoc (α := fun _ => Nat) (fun j : Fin k => degs j.succ) 0 := by
        funext j
        refine Fin.lastCases ?_ ?_ j
        · simp [Fin.snoc]
        · intro m; simp [Fin.snoc]; congr 1
      rw [htail]
      exact altQuantSat_pad_end true k (fun j => degs j.succ) R (pairWord u w)

/-- Single-step monotonicity `InBM_Alt pol i L → InBM_Alt pol (i + 1) L`. -/
theorem inBM_Alt_succ {pol : Bool} {i : Nat} {L : Word → Bool} (h : InBM_Alt pol i L) :
    InBM_Alt pol (i + 1) L := by
  rcases h with ⟨degs, R, hR, hspec⟩
  refine ⟨Fin.snoc degs 0, fun z => R (fstWord z),
    (inBM_P_iff_corePolyTimeFn _).mpr
      (core_comp ((inBM_P_iff_corePolyTimeFn R).mp hR) core_fst), fun x => ?_⟩
  rw [altQuantSat_pad_end, hspec x]

/-- Arbitrary-step monotonicity `InBM_Alt pol i L → InBM_Alt pol j L` for `i ≤ j`. -/
theorem inBM_Alt_mono {pol : Bool} {i j : Nat} (hij : i ≤ j) {L : Word → Bool}
    (h : InBM_Alt pol i L) : InBM_Alt pol j L := by
  induction hij with
  | refl => exact h
  | step _ ih => exact inBM_Alt_succ ih

/-- Single-step monotonicity `InBM_SigmaP i L → InBM_SigmaP (i + 1) L`. -/
theorem inBM_SigmaP_succ {i : Nat} {L : Word → Bool} (h : InBM_SigmaP i L) :
    InBM_SigmaP (i + 1) L :=
  inBM_Alt_succ h

/-- Single-step monotonicity `InBM_PiP i L → InBM_PiP (i + 1) L`. -/
theorem inBM_PiP_succ {i : Nat} {L : Word → Bool} (h : InBM_PiP i L) :
    InBM_PiP (i + 1) L :=
  inBM_Alt_succ h

/-- Arbitrary-step monotonicity `InBM_SigmaP i L → InBM_SigmaP j L` for `i ≤ j`. -/
theorem inBM_SigmaP_mono {i j : Nat} (hij : i ≤ j) {L : Word → Bool} (h : InBM_SigmaP i L) :
    InBM_SigmaP j L :=
  inBM_Alt_mono hij h

/-- Arbitrary-step monotonicity `InBM_PiP i L → InBM_PiP j L` for `i ≤ j`. -/
theorem inBM_PiP_mono {i j : Nat} (hij : i ≤ j) {L : Word → Bool} (h : InBM_PiP i L) :
    InBM_PiP j L :=
  inBM_Alt_mono hij h

private theorem parseUnary_rest_len_le :
    ∀ (u : Word) (n : Nat) (rest : Word),
      SATCertificate.parseUnary u = some (n, rest) → rest.length ≤ u.length
  | [], _, _, h => by simp [SATCertificate.parseUnary] at h
  | false :: xs, n, rest, h => by
      simp only [SATCertificate.parseUnary, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; simp
  | true :: xs, n, rest, h => by
      dsimp only [SATCertificate.parseUnary] at h
      cases h1 : SATCertificate.parseUnary xs with
      | none => rw [h1] at h; cases h
      | some p =>
          rw [h1] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          have ih := parseUnary_rest_len_le xs p.1 p.2 h1
          rw [← h.2]; simp only [List.length_cons]; omega

private theorem fstWord_length_le (u : Word) : (fstWord u).length ≤ u.length := by
  dsimp only [fstWord]
  cases hup : unpairWord u with
  | none => exact Nat.zero_le _
  | some p =>
      dsimp only [unpairWord] at hup
      cases hpu : SATCertificate.parseUnary u with
      | none => rw [hpu] at hup; cases hup
      | some q =>
          rw [hpu] at hup
          dsimp only at hup
          split_ifs at hup with hq
          · have hp := Option.some.inj hup
            have h1 : p.1 = q.2.take q.1 := by rw [← hp]
            dsimp only [Option.getD]
            rw [h1, List.length_take]
            have hle := parseUnary_rest_len_le u q.1 q.2 hpu
            omega

private theorem sndWord_length_le (u : Word) : (sndWord u).length ≤ u.length := by
  dsimp only [sndWord]
  cases hup : unpairWord u with
  | none => exact Nat.zero_le _
  | some p =>
      dsimp only [unpairWord] at hup
      cases hpu : SATCertificate.parseUnary u with
      | none => rw [hpu] at hup; cases hup
      | some q =>
          rw [hpu] at hup
          dsimp only at hup
          split_ifs at hup with hq
          · have hp := Option.some.inj hup
            have h2 : p.2 = q.2.drop q.1 := by rw [← hp]
            dsimp only [Option.getD]
            rw [h2, List.length_drop]
            have hle := parseUnary_rest_len_le u q.1 q.2 hpu
            omega

private theorem core_len_plus_two_bound {f : Word → Word} (hf : CorePolyTimeFn f) :
    ∃ E : Nat, 1 ≤ E ∧ ∀ u : Word, (f u).length + 2 ≤ (u.length + 2) ^ E := by
  rcases hf with ⟨wf⟩
  refine ⟨wf.coeff + wf.deg + 2, by omega, fun u => ?_⟩
  have h1 := Nat.le_trans (wf.len_le u) (coeff_poly_le_pow_plus_two wf.coeff wf.deg u.length)
  have hp : 1 ≤ (u.length + 2) ^ (wf.coeff + wf.deg) := Nat.pow_pos (by omega)
  have h2 : 2 ≤ u.length + 2 := by omega
  calc
    (f u).length + 2 ≤ (u.length + 2) ^ (wf.coeff + wf.deg) + 2 := Nat.add_le_add_right h1 2
    _ ≤ (u.length + 2) ^ (wf.coeff + wf.deg) * 2 + (u.length + 2) ^ (wf.coeff + wf.deg) * 2 := by
        omega
    _ = (u.length + 2) ^ (wf.coeff + wf.deg) * 4 := by omega
    _ ≤ (u.length + 2) ^ (wf.coeff + wf.deg) * ((u.length + 2) * (u.length + 2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h2)
    _ = (u.length + 2) ^ (wf.coeff + wf.deg + 2) := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]

private theorem replaceBase_len_plus_two_bound {f : Word → Word} {E : Nat} (hE : 1 ≤ E)
    (hf : ∀ u : Word, (f u).length + 2 ≤ (u.length + 2) ^ E) :
    ∀ (k : Nat) (u : Word), (replaceBase f k u).length + 2 ≤ (u.length + 2) ^ (E + 2 * k)
  | 0, u => hf u
  | k + 1, u => by
      dsimp only [replaceBase]
      rw [pairWord_length]
      have hfst := fstWord_length_le u
      have hsnd := sndWord_length_le u
      have ih := replaceBase_len_plus_two_bound hE hf k (fstWord u)
      have hmono : (fstWord u).length + 2 ≤ u.length + 2 := by omega
      have h1 : (replaceBase f k (fstWord u)).length + 2 ≤ (u.length + 2) ^ (E + 2 * k) :=
        Nat.le_trans ih (Nat.pow_le_pow_left hmono _)
      have hB : u.length + 2 ≤ (u.length + 2) ^ (E + 2 * k) :=
        Nat.le_self_pow (by omega) _
      have h2 : 2 ≤ u.length + 2 := by omega
      calc
        2 * (replaceBase f k (fstWord u)).length + (sndWord u).length + 1 + 2
            ≤ 2 * ((replaceBase f k (fstWord u)).length + 2) + ((sndWord u).length + 2) := by omega
        _ ≤ 2 * (u.length + 2) ^ (E + 2 * k) + (u.length + 2) := by omega
        _ ≤ 2 * (u.length + 2) ^ (E + 2 * k) + (u.length + 2) ^ (E + 2 * k) :=
            Nat.add_le_add_left hB _
        _ ≤ (u.length + 2) ^ (E + 2 * k) * 4 := by omega
        _ ≤ (u.length + 2) ^ (E + 2 * k) * ((u.length + 2) * (u.length + 2)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h2)
        _ = (u.length + 2) ^ (E + 2 * (k + 1)) := by
            rw [show E + 2 * (k + 1) = (E + 2 * k) + 2 by omega, Nat.pow_succ, Nat.pow_succ,
              Nat.mul_assoc]

/-- `InBM_Alt pol i` is closed under polynomial-time `CorePolyTimeFn` precomposition. -/
theorem inBM_Alt_precomp_core {pol : Bool} {i : Nat} {L : Word → Bool} {f : Word → Word}
    (hL : InBM_Alt pol i L) (hf : CorePolyTimeFn f) :
    InBM_Alt pol i (fun x => L (f x)) := by
  rcases hL with ⟨degs, R, hR, hspec⟩
  obtain ⟨E, hEpos, hfE⟩ := core_len_plus_two_bound hf
  have hrep := replaceBase_len_plus_two_bound hEpos hfE
  let degs' : Fin i → Nat := fun j => (E + 2 * j.val) * degs j
  let guards : Fin i → Word → Bool := fun j u1 =>
    decide ((sndWord u1).length ≤ ((replaceBase f j.val (fstWord u1)).length + 2) ^ degs j)
  have hguards : ∀ j : Fin i, InBM_P (guards j) := fun j =>
    (inBM_P_iff_corePolyTimeFn _).mpr <|
      (core_lenLe core_snd
        (core_polyPlusTwoUnary (core_comp (core_replaceBase hf j.val) core_fst) (degs j))).of_eq
        fun u1 => by simp only [guards, List.length_replicate]
  have hR' : InBM_P (fun z => R (replaceBase f i z)) :=
    (inBM_P_iff_corePolyTimeFn _).mpr
      (core_comp ((inBM_P_iff_corePolyTimeFn R).mp hR) (core_replaceBase hf i))
  have hmain : ∀ (k : Nat) (p : Bool) (off : Nat) (ds : Fin k → Nat) (u : Word),
      guardedAltSat p k
        (fun j => (E + 2 * (off + j.val)) * ds j)
        (fun j u1 => decide ((sndWord u1).length ≤
          ((replaceBase f (off + j.val) (fstWord u1)).length + 2) ^ ds j))
        (fun z => R (replaceBase f (off + k) z)) u ↔
      altQuantSat p k ds R (replaceBase f off u) := by
    intro k
    induction k with
    | zero =>
        intro p off ds u
        simp only [guardedAltSat, altQuantSat, Nat.add_zero]
    | succ k ih =>
        intro p off ds u
        have hdom : ((replaceBase f off u).length + 2) ^ ds 0 ≤
            (u.length + 2) ^ ((E + 2 * off) * ds 0) := by
          rw [Nat.pow_mul]
          exact Nat.pow_le_pow_left (hrep off u) (ds 0)
        have hsucc_eq : ∀ j : Fin k, off + j.succ.val = (off + 1) + j.val := fun j => by
          dsimp only [Fin.val_succ]; omega
        cases p with
        | true =>
            dsimp only [guardedAltSat, altQuantSat]
            refine exists_congr fun w => ?_
            simp only [fstWord_pairWord, sndWord_pairWord, decide_eq_true_eq]
            have hstep := ih false (off + 1) (fun j => ds j.succ) (pairWord u w)
            simp only [replaceBase_pairWord, show off + 1 + k = off + (k + 1) by omega] at hstep
            have hfun : (fun j : Fin k => (E + 2 * (off + j.succ.val)) * ds j.succ) =
                (fun j : Fin k => (E + 2 * (off + 1 + j.val)) * ds j.succ) := by
              funext j; rw [hsucc_eq j]
            have hgfun : (fun j : Fin k => fun u1 => decide ((sndWord u1).length ≤
                ((replaceBase f (off + j.succ.val) (fstWord u1)).length + 2) ^ ds j.succ)) =
                (fun j : Fin k => fun u1 => decide ((sndWord u1).length ≤
                ((replaceBase f (off + 1 + j.val) (fstWord u1)).length + 2) ^ ds j.succ)) := by
              funext j u1; rw [hsucc_eq j]
            rw [hfun, hgfun, hstep]
            exact ⟨fun ⟨_, hle, hs⟩ => ⟨hle, hs⟩, fun ⟨hle, hs⟩ => ⟨Nat.le_trans hle hdom, hle, hs⟩⟩
        | false =>
            dsimp only [guardedAltSat, altQuantSat]
            refine forall_congr' fun w => ?_
            simp only [fstWord_pairWord, sndWord_pairWord, decide_eq_true_eq]
            have hstep := ih true (off + 1) (fun j => ds j.succ) (pairWord u w)
            simp only [replaceBase_pairWord, show off + 1 + k = off + (k + 1) by omega] at hstep
            have hfun : (fun j : Fin k => (E + 2 * (off + j.succ.val)) * ds j.succ) =
                (fun j : Fin k => (E + 2 * (off + 1 + j.val)) * ds j.succ) := by
              funext j; rw [hsucc_eq j]
            have hgfun : (fun j : Fin k => fun u1 => decide ((sndWord u1).length ≤
                ((replaceBase f (off + j.succ.val) (fstWord u1)).length + 2) ^ ds j.succ)) =
                (fun j : Fin k => fun u1 => decide ((sndWord u1).length ≤
                ((replaceBase f (off + 1 + j.val) (fstWord u1)).length + 2) ^ ds j.succ)) := by
              funext j u1; rw [hsucc_eq j]
            rw [hfun, hgfun, hstep]
            exact ⟨fun h hle => h (Nat.le_trans hle hdom) hle, fun h _ hle => h hle⟩
  refine ⟨degs', guardedAltPred pol i guards (fun z => R (replaceBase f i z)),
    inBM_P_guardedAltPred pol i guards _ hguards hR', fun x => ?_⟩
  rw [altQuantSat_guarded]
  have h0 := hmain i pol 0 degs x
  simp only [Nat.zero_add, replaceBase] at h0
  rw [h0, ← hspec (f x)]

/-- `InBM_Alt pol i` is closed under clocked `BinaryMachine` `InBM_FP` precomposition. -/
theorem inBM_Alt_precomp {pol : Bool} {i : Nat} {L : Word → Bool} {f : Word → Word}
    (hL : InBM_Alt pol i L) (hf : InBM_FP f) :
    InBM_Alt pol i (fun x => L (f x)) :=
  inBM_Alt_precomp_core hL ((corePolyTimeFn_iff_bmPolyTimeFn f).mpr hf)

/-- Exact monotonicity across polarities: `InBM_Alt (!pol) i L → InBM_Alt pol (i + 1) L`. -/
theorem inBM_Alt_flip_succ {pol : Bool} {i : Nat} {L : Word → Bool} (h : InBM_Alt (!pol) i L) :
    InBM_Alt pol (i + 1) L := by
  have hfst : InBM_Alt (!pol) i (fun p => L (fstWord p)) := inBM_Alt_precomp_core h core_fst
  rcases hfst with ⟨degs, R, hR, hspec⟩
  refine ⟨Fin.cons 0 degs, R, hR, fun x => ?_⟩
  cases pol with
  | true =>
      dsimp only [altQuantSat]
      simp only [Fin.cons_zero, Fin.cons_succ]
      constructor
      · intro hx
        exact ⟨[], Nat.zero_le _, (hspec (pairWord x [])).mp (by simpa using hx)⟩
      · rintro ⟨w, _, hw⟩
        have h1 := (hspec (pairWord x w)).mpr hw
        simpa using h1
  | false =>
      dsimp only [altQuantSat]
      simp only [Fin.cons_zero, Fin.cons_succ]
      constructor
      · intro hx w _
        exact (hspec (pairWord x w)).mp (by simpa using hx)
      · intro h1
        have h2 := (hspec (pairWord x [])).mpr (h1 [] (Nat.zero_le _))
        simpa using h2

/-- `InBM_PiP i L → InBM_SigmaP (i + 1) L`. -/
theorem inBM_PiP_to_SigmaP_succ {i : Nat} {L : Word → Bool} (h : InBM_PiP i L) :
    InBM_SigmaP (i + 1) L :=
  inBM_Alt_flip_succ (pol := true) h

/-- `InBM_SigmaP i L → InBM_PiP (i + 1) L`. -/
theorem inBM_SigmaP_to_PiP_succ {i : Nat} {L : Word → Bool} (h : InBM_SigmaP i L) :
    InBM_PiP (i + 1) L :=
  inBM_Alt_flip_succ (pol := false) h

/-- Every `InBM_PiP i` language lies in `InBM_PH`. -/
theorem inBM_PiP_to_PH {i : Nat} {L : Word → Bool} (h : InBM_PiP i L) : InBM_PH L :=
  ⟨i + 1, inBM_PiP_to_SigmaP_succ h⟩

/-- Every `InBM_P` language lies in `InBM_Alt pol i` for every `pol` and `i`. -/
theorem inBM_P_to_alt (pol : Bool) (i : Nat) {L : Word → Bool} (hL : InBM_P L) :
    InBM_Alt pol i L := by
  have h0 : InBM_Alt pol 0 L := ⟨Fin.elim0, L, hL, fun _ => Iff.rfl⟩
  exact inBM_Alt_mono (Nat.zero_le i) h0

/-- Project left or right witness stream out of `k` paired alternating witnesses. -/
def projPairedAlt (side : Bool) : Nat → Word → Word
  | 0, z => z
  | k + 1, z =>
      pairWord (projPairedAlt side k (fstWord z)) (if side then fstWord (sndWord z) else sndWord (sndWord z))

@[simp] private theorem projPairedAlt_pairWord (side : Bool) (k : Nat) (u p : Word) :
    projPairedAlt side (k + 1) (pairWord u p) =
      pairWord (projPairedAlt side k u) (if side then fstWord p else sndWord p) := by
  simp only [projPairedAlt, fstWord_pairWord, sndWord_pairWord]

private theorem core_projPairedAlt (side : Bool) : ∀ k : Nat, CorePolyTimeFn (projPairedAlt side k)
  | 0 => core_id
  | k + 1 => by
      cases side with
      | true => exact core_pair (core_comp (core_projPairedAlt true k) core_fst) (core_fst_of core_snd)
      | false => exact core_pair (core_comp (core_projPairedAlt false k) core_fst) (core_snd_of core_snd)

private theorem projPairedAlt_len_plus_two_bound (side : Bool) :
    ∀ (k : Nat) (u : Word), (projPairedAlt side k u).length + 2 ≤ (u.length + 2) ^ (1 + 2 * k)
  | 0, u => by simp [projPairedAlt]
  | k + 1, u => by
      dsimp only [projPairedAlt]
      rw [pairWord_length]
      have hfst := fstWord_length_le u
      have hsnd := sndWord_length_le u
      have hside : (if side then fstWord (sndWord u) else sndWord (sndWord u)).length ≤ u.length := by
        cases side
        · exact Nat.le_trans (sndWord_length_le _) hsnd
        · exact Nat.le_trans (fstWord_length_le _) hsnd
      have ih := projPairedAlt_len_plus_two_bound side k (fstWord u)
      have h1 : (projPairedAlt side k (fstWord u)).length + 2 ≤ (u.length + 2) ^ (1 + 2 * k) :=
        Nat.le_trans ih (Nat.pow_le_pow_left (by omega) _)
      have hB : u.length + 2 ≤ (u.length + 2) ^ (1 + 2 * k) := Nat.le_self_pow (by omega) _
      have h2 : 2 ≤ u.length + 2 := by omega
      calc
        2 * (projPairedAlt side k (fstWord u)).length +
            (if side then fstWord (sndWord u) else sndWord (sndWord u)).length + 1 + 2
            ≤ 2 * ((projPairedAlt side k (fstWord u)).length + 2) + (u.length + 2) := by omega
        _ ≤ 2 * (u.length + 2) ^ (1 + 2 * k) + (u.length + 2) ^ (1 + 2 * k) := by omega
        _ ≤ (u.length + 2) ^ (1 + 2 * k) * 4 := by omega
        _ ≤ (u.length + 2) ^ (1 + 2 * k) * ((u.length + 2) * (u.length + 2)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h2)
        _ = (u.length + 2) ^ (1 + 2 * (k + 1)) := by
            rw [show 1 + 2 * (k + 1) = (1 + 2 * k) + 2 by omega, Nat.pow_succ, Nat.pow_succ,
              Nat.mul_assoc]

private theorem altQuantSat_binop_core (isAnd : Bool) :
    ∀ (k : Nat) (pol : Bool) (off : Nat) (d₁ d₂ : Fin k → Nat) (R₁ R₂ : Word → Bool) (u : Word),
      let degs' : Fin k → Nat := fun j => (1 + 2 * (off + j.val)) * (max (d₁ j) (d₂ j)) + 2
      let guards : Fin k → Word → Bool := fun j u1 =>
        decide ((fstWord (sndWord u1)).length ≤
          ((projPairedAlt true (off + j.val) (fstWord u1)).length + 2) ^ d₁ j) &&
        decide ((sndWord (sndWord u1)).length ≤
          ((projPairedAlt false (off + j.val) (fstWord u1)).length + 2) ^ d₂ j)
      let R' : Word → Bool := fun z =>
        if isAnd then
          R₁ (projPairedAlt true (off + k) z) && R₂ (projPairedAlt false (off + k) z)
        else
          R₁ (projPairedAlt true (off + k) z) || R₂ (projPairedAlt false (off + k) z)
      guardedAltSat pol k degs' guards R' u ↔
        (if isAnd then
          altQuantSat pol k d₁ R₁ (projPairedAlt true off u) ∧
          altQuantSat pol k d₂ R₂ (projPairedAlt false off u)
        else
          altQuantSat pol k d₁ R₁ (projPairedAlt true off u) ∨
          altQuantSat pol k d₂ R₂ (projPairedAlt false off u)) := by
  intro k
  induction k with
  | zero =>
      intro pol off d₁ d₂ R₁ R₂ u
      cases isAnd <;> simp [guardedAltSat, altQuantSat]
  | succ k ih =>
      intro pol off d₁ d₂ R₁ R₂ u
      have hsucc : ∀ j : Fin k, off + j.succ.val = (off + 1) + j.val := fun j => by
        dsimp only [Fin.val_succ]; omega
      have hdom : ∀ a b : Word,
          a.length ≤ ((projPairedAlt true off u).length + 2) ^ d₁ 0 →
          b.length ≤ ((projPairedAlt false off u).length + 2) ^ d₂ 0 →
          (pairWord a b).length ≤
            (u.length + 2) ^ ((1 + 2 * off) * max (d₁ 0) (d₂ 0) + 2) := by
        intro a b ha hb
        rw [pairWord_length]
        have h1 := projPairedAlt_len_plus_two_bound true off u
        have h2 := projPairedAlt_len_plus_two_bound false off u
        have hM : max (d₁ 0) (d₂ 0) ≥ d₁ 0 ∧ max (d₁ 0) (d₂ 0) ≥ d₂ 0 :=
          ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩
        have hpos : 1 ≤ (u.length + 2) ^ (1 + 2 * off) := Nat.pow_pos (by omega)
        have ha' : a.length ≤ (u.length + 2) ^ ((1 + 2 * off) * max (d₁ 0) (d₂ 0)) := by
          rw [Nat.pow_mul]
          exact Nat.le_trans ha (Nat.le_trans (Nat.pow_le_pow_left h1 _)
            (Nat.pow_le_pow_right hpos hM.1))
        have hb' : b.length ≤ (u.length + 2) ^ ((1 + 2 * off) * max (d₁ 0) (d₂ 0)) := by
          rw [Nat.pow_mul]
          exact Nat.le_trans hb (Nat.le_trans (Nat.pow_le_pow_left h2 _)
            (Nat.pow_le_pow_right hpos hM.2))
        have hge1 : 1 ≤ (u.length + 2) ^ ((1 + 2 * off) * max (d₁ 0) (d₂ 0)) :=
          Nat.pow_pos (by omega)
        have h2u : 2 ≤ u.length + 2 := by omega
        calc
          2 * a.length + b.length + 1
              ≤ (u.length + 2) ^ ((1 + 2 * off) * max (d₁ 0) (d₂ 0)) * 4 := by omega
          _ ≤ (u.length + 2) ^ ((1 + 2 * off) * max (d₁ 0) (d₂ 0)) *
                ((u.length + 2) * (u.length + 2)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul h2u h2u)
          _ = (u.length + 2) ^ ((1 + 2 * off) * max (d₁ 0) (d₂ 0) + 2) := by
              rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
      have htail_iff : ∀ p : Word,
          guardedAltSat (!pol) k
            (fun j => (1 + 2 * (off + j.succ.val)) * max (d₁ j.succ) (d₂ j.succ) + 2)
            (fun j u1 =>
              decide ((fstWord (sndWord u1)).length ≤
                ((projPairedAlt true (off + j.succ.val) (fstWord u1)).length + 2) ^ d₁ j.succ) &&
              decide ((sndWord (sndWord u1)).length ≤
                ((projPairedAlt false (off + j.succ.val) (fstWord u1)).length + 2) ^ d₂ j.succ))
            (fun z => if isAnd then
                R₁ (projPairedAlt true (off + (k + 1)) z) && R₂ (projPairedAlt false (off + (k + 1)) z)
              else
                R₁ (projPairedAlt true (off + (k + 1)) z) || R₂ (projPairedAlt false (off + (k + 1)) z))
            (pairWord u p) ↔
          (if isAnd then
            altQuantSat (!pol) k (fun j => d₁ j.succ) R₁ (pairWord (projPairedAlt true off u) (fstWord p)) ∧
            altQuantSat (!pol) k (fun j => d₂ j.succ) R₂ (pairWord (projPairedAlt false off u) (sndWord p))
          else
            altQuantSat (!pol) k (fun j => d₁ j.succ) R₁ (pairWord (projPairedAlt true off u) (fstWord p)) ∨
            altQuantSat (!pol) k (fun j => d₂ j.succ) R₂ (pairWord (projPairedAlt false off u) (sndWord p))) := by
        intro p
        have hstep := ih (!pol) (off + 1) (fun j => d₁ j.succ) (fun j => d₂ j.succ) R₁ R₂ (pairWord u p)
        simp only [projPairedAlt_pairWord, ↓reduceIte, Bool.false_eq_true,
          show off + 1 + k = off + (k + 1) by omega] at hstep
        have hd : (fun j : Fin k => (1 + 2 * (off + j.succ.val)) * max (d₁ j.succ) (d₂ j.succ) + 2) =
            (fun j : Fin k => (1 + 2 * (off + 1 + j.val)) * max (d₁ j.succ) (d₂ j.succ) + 2) := by
          funext j; rw [hsucc j]
        have hg : (fun j : Fin k => fun u1 =>
              decide ((fstWord (sndWord u1)).length ≤
                ((projPairedAlt true (off + j.succ.val) (fstWord u1)).length + 2) ^ d₁ j.succ) &&
              decide ((sndWord (sndWord u1)).length ≤
                ((projPairedAlt false (off + j.succ.val) (fstWord u1)).length + 2) ^ d₂ j.succ)) =
            (fun j : Fin k => fun u1 =>
              decide ((fstWord (sndWord u1)).length ≤
                ((projPairedAlt true (off + 1 + j.val) (fstWord u1)).length + 2) ^ d₁ j.succ) &&
              decide ((sndWord (sndWord u1)).length ≤
                ((projPairedAlt false (off + 1 + j.val) (fstWord u1)).length + 2) ^ d₂ j.succ)) := by
          funext j u1; rw [hsucc j]
        rw [hd, hg]
        exact hstep
      cases pol with
      | true =>
          dsimp only [guardedAltSat, altQuantSat]
          cases isAnd with
          | true =>
              simp only [↓reduceIte]
              constructor
              · rintro ⟨p, _, hg, hrest⟩
                simp only [fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
                  decide_eq_true_eq] at hg
                have ⟨h1, h2⟩ := (htail_iff p).mp hrest
                exact ⟨⟨fstWord p, hg.1, h1⟩, ⟨sndWord p, hg.2, h2⟩⟩
              · rintro ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩
                refine ⟨pairWord a b, hdom a b ha hb, ?_, (htail_iff (pairWord a b)).mpr ?_⟩
                · simp only [fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
                    decide_eq_true_eq]
                  exact ⟨ha, hb⟩
                · simp only [fstWord_pairWord, sndWord_pairWord, Bool.not_true, ↓reduceIte]
                  exact ⟨h1, h2⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              constructor
              · rintro ⟨p, _, hg, hrest⟩
                simp only [fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
                  decide_eq_true_eq] at hg
                rcases (htail_iff p).mp hrest with h1 | h2
                · exact Or.inl ⟨fstWord p, hg.1, h1⟩
                · exact Or.inr ⟨sndWord p, hg.2, h2⟩
              · rintro (⟨a, ha, h1⟩ | ⟨b, hb, h2⟩)
                · refine ⟨pairWord a [], hdom a [] ha (Nat.zero_le _), ?_,
                    (htail_iff (pairWord a [])).mpr ?_⟩
                  · simp only [fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
                      decide_eq_true_eq]
                    exact ⟨ha, Nat.zero_le _⟩
                  · simp only [fstWord_pairWord, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    exact Or.inl h1
                · refine ⟨pairWord [] b, hdom [] b (Nat.zero_le _) hb, ?_,
                    (htail_iff (pairWord [] b)).mpr ?_⟩
                  · simp only [fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
                      decide_eq_true_eq]
                    exact ⟨Nat.zero_le _, hb⟩
                  · simp only [sndWord_pairWord, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    exact Or.inr h2
      | false =>
          dsimp only [guardedAltSat, altQuantSat]
          cases isAnd with
          | true =>
              simp only [↓reduceIte]
              constructor
              · intro hall
                refine ⟨fun a ha => ?_, fun b hb => ?_⟩
                · have h1 := (htail_iff (pairWord a [])).mp
                    (hall (pairWord a []) (hdom a [] ha (Nat.zero_le _)) (by
                      simp only [fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
                        decide_eq_true_eq]
                      exact ⟨ha, Nat.zero_le _⟩))
                  simp only [fstWord_pairWord, Bool.not_false, ↓reduceIte] at h1
                  exact h1.1
                · have h2 := (htail_iff (pairWord [] b)).mp
                    (hall (pairWord [] b) (hdom [] b (Nat.zero_le _) hb) (by
                      simp only [fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
                        decide_eq_true_eq]
                      exact ⟨Nat.zero_le _, hb⟩))
                  simp only [sndWord_pairWord, Bool.not_false, ↓reduceIte] at h2
                  exact h2.2
              · rintro ⟨h1, h2⟩ p _ hg
                simp only [fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
                  decide_eq_true_eq] at hg
                exact (htail_iff p).mpr ⟨h1 (fstWord p) hg.1, h2 (sndWord p) hg.2⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              constructor
              · intro hall
                rcases altQuantSat_em false (k + 1) d₁ R₁ (projPairedAlt true off u) with h1 | hn1
                · exact Or.inl h1
                · refine Or.inr fun b hb => ?_
                  have hex : ∃ a : Word, a.length ≤ ((projPairedAlt true off u).length + 2) ^ d₁ 0 ∧
                      ¬ altQuantSat true k (fun j => d₁ j.succ) R₁
                        (pairWord (projPairedAlt true off u) a) := by
                    have hneg := (altQuantSat_not_iff false (k + 1) d₁ R₁ _).mp hn1
                    rcases hneg with ⟨a, ha, hna⟩
                    refine ⟨a, ha, fun hs => ?_⟩
                    have hfn := (altQuantSat_not_iff true k (fun j => d₁ j.succ) R₁ _).mpr hna
                    exact hfn hs
                  rcases hex with ⟨a, ha, hna⟩
                  have hdisj := (htail_iff (pairWord a b)).mp
                    (hall (pairWord a b) (hdom a b ha hb) (by
                      simp only [fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
                        decide_eq_true_eq]
                      exact ⟨ha, hb⟩))
                  simp only [fstWord_pairWord, sndWord_pairWord, Bool.not_false,
                    Bool.false_eq_true, ↓reduceIte] at hdisj
                  exact hdisj.resolve_left hna
              · intro hor p _ hg
                simp only [fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
                  decide_eq_true_eq] at hg
                refine (htail_iff p).mpr ?_
                rcases hor with h1 | h2
                · exact Or.inl (h1 (fstWord p) hg.1)
                · exact Or.inr (h2 (sndWord p) hg.2)

/-- `InBM_Alt pol i` is closed under Boolean conjunction `&&`. -/
theorem inBM_Alt_and {pol : Bool} {i : Nat} {L₁ L₂ : Word → Bool}
    (h₁ : InBM_Alt pol i L₁) (h₂ : InBM_Alt pol i L₂) :
    InBM_Alt pol i (fun x => L₁ x && L₂ x) := by
  rcases h₁ with ⟨d₁, R₁, hR₁, hspec₁⟩
  rcases h₂ with ⟨d₂, R₂, hR₂, hspec₂⟩
  let degs' : Fin i → Nat := fun j => (1 + 2 * j.val) * max (d₁ j) (d₂ j) + 2
  let guards : Fin i → Word → Bool := fun j u1 =>
    decide ((fstWord (sndWord u1)).length ≤
      ((projPairedAlt true j.val (fstWord u1)).length + 2) ^ d₁ j) &&
    decide ((sndWord (sndWord u1)).length ≤
      ((projPairedAlt false j.val (fstWord u1)).length + 2) ^ d₂ j)
  let R' : Word → Bool := fun z => R₁ (projPairedAlt true i z) && R₂ (projPairedAlt false i z)
  have hG : ∀ j : Fin i, InBM_P (guards j) := fun j =>
    inBM_P_and
      ((inBM_P_iff_corePolyTimeFn _).mpr <|
        (core_lenLe (core_fst_of core_snd)
          (core_polyPlusTwoUnary (core_comp (core_projPairedAlt true j.val) core_fst) (d₁ j))).of_eq
          fun u1 => by simp [List.length_replicate])
      ((inBM_P_iff_corePolyTimeFn _).mpr <|
        (core_lenLe (core_snd_of core_snd)
          (core_polyPlusTwoUnary (core_comp (core_projPairedAlt false j.val) core_fst) (d₂ j))).of_eq
          fun u1 => by simp [List.length_replicate])
  have hR' : InBM_P R' :=
    inBM_P_and
      ((inBM_P_iff_corePolyTimeFn _).mpr
        (core_comp ((inBM_P_iff_corePolyTimeFn R₁).mp hR₁) (core_projPairedAlt true i)))
      ((inBM_P_iff_corePolyTimeFn _).mpr
        (core_comp ((inBM_P_iff_corePolyTimeFn R₂).mp hR₂) (core_projPairedAlt false i)))
  refine ⟨degs', guardedAltPred pol i guards R',
    inBM_P_guardedAltPred pol i guards R' hG hR', fun x => ?_⟩
  rw [altQuantSat_guarded]
  have h0 := altQuantSat_binop_core true i pol 0 d₁ d₂ R₁ R₂ x
  simp only [Nat.zero_add, projPairedAlt, ↓reduceIte] at h0
  rw [h0, Bool.and_eq_true, hspec₁ x, hspec₂ x]

/-- `InBM_Alt pol i` is closed under Boolean disjunction `||`. -/
theorem inBM_Alt_or {pol : Bool} {i : Nat} {L₁ L₂ : Word → Bool}
    (h₁ : InBM_Alt pol i L₁) (h₂ : InBM_Alt pol i L₂) :
    InBM_Alt pol i (fun x => L₁ x || L₂ x) := by
  rcases h₁ with ⟨d₁, R₁, hR₁, hspec₁⟩
  rcases h₂ with ⟨d₂, R₂, hR₂, hspec₂⟩
  let degs' : Fin i → Nat := fun j => (1 + 2 * j.val) * max (d₁ j) (d₂ j) + 2
  let guards : Fin i → Word → Bool := fun j u1 =>
    decide ((fstWord (sndWord u1)).length ≤
      ((projPairedAlt true j.val (fstWord u1)).length + 2) ^ d₁ j) &&
    decide ((sndWord (sndWord u1)).length ≤
      ((projPairedAlt false j.val (fstWord u1)).length + 2) ^ d₂ j)
  let R' : Word → Bool := fun z => R₁ (projPairedAlt true i z) || R₂ (projPairedAlt false i z)
  have hG : ∀ j : Fin i, InBM_P (guards j) := fun j =>
    inBM_P_and
      ((inBM_P_iff_corePolyTimeFn _).mpr <|
        (core_lenLe (core_fst_of core_snd)
          (core_polyPlusTwoUnary (core_comp (core_projPairedAlt true j.val) core_fst) (d₁ j))).of_eq
          fun u1 => by simp [List.length_replicate])
      ((inBM_P_iff_corePolyTimeFn _).mpr <|
        (core_lenLe (core_snd_of core_snd)
          (core_polyPlusTwoUnary (core_comp (core_projPairedAlt false j.val) core_fst) (d₂ j))).of_eq
          fun u1 => by simp [List.length_replicate])
  have hR' : InBM_P R' :=
    inBM_P_or
      ((inBM_P_iff_corePolyTimeFn _).mpr
        (core_comp ((inBM_P_iff_corePolyTimeFn R₁).mp hR₁) (core_projPairedAlt true i)))
      ((inBM_P_iff_corePolyTimeFn _).mpr
        (core_comp ((inBM_P_iff_corePolyTimeFn R₂).mp hR₂) (core_projPairedAlt false i)))
  refine ⟨degs', guardedAltPred pol i guards R',
    inBM_P_guardedAltPred pol i guards R' hG hR', fun x => ?_⟩
  rw [altQuantSat_guarded]
  have h0 := altQuantSat_binop_core false i pol 0 d₁ d₂ R₁ R₂ x
  simp only [Nat.zero_add, projPairedAlt, Bool.false_eq_true, ↓reduceIte] at h0
  rw [h0, Bool.or_eq_true, hspec₁ x, hspec₂ x]

/-- Guarded single existential prefix: prepending a guarded `∃ w (|w| ≤ (|u|+2)^D)` onto a `Π^p_k`
predicate yields a `Σ^p_{k+1}` predicate. -/
theorem inBM_SigmaP_prepend_guarded {k : Nat} (D : Nat) {G Q : Word → Bool}
    (hG : InBM_P G) (hQ : InBM_PiP k Q) :
    InBM_SigmaP (k + 1) (fun u =>
      (List.range ((u.length + 2) ^ D + 1)).any fun m =>
        (allWordsOfLen m).any fun w => G (pairWord u w) && Q (pairWord u w)) := by
  rcases hQ with ⟨degs, R, hR, hspec⟩
  let degs' : Fin (k + 1) → Nat := Fin.cons D degs
  let R' : Word → Bool := fun z => G (stripK k z) && R z
  have hR' : InBM_P R' :=
    inBM_P_and
      ((inBM_P_iff_corePolyTimeFn _).mpr
        (core_comp ((inBM_P_iff_corePolyTimeFn G).mp hG) (core_stripK k)))
      hR
  refine ⟨degs', R', hR', fun u => ?_⟩
  simp only [List.any_eq_true, List.mem_range, mem_allWordsOfLen_iff, Bool.and_eq_true]
  dsimp only [degs', altQuantSat]
  simp only [Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨m, hm, w, hw, hg, hq⟩
    refine ⟨w, by omega, ?_⟩
    have hstrip := stripK_iter_pairWord false k degs (pairWord u w) (fun v z => G v && R z)
    rw [hstrip, altQuantSat_const_and]
    exact ⟨hg, (hspec (pairWord u w)).mp hq⟩
  · rintro ⟨w, hw, hsat⟩
    have hstrip := stripK_iter_pairWord false k degs (pairWord u w) (fun v z => G v && R z)
    rw [hstrip, altQuantSat_const_and] at hsat
    exact ⟨w.length, by omega, w, rfl, hsat.1, (hspec (pairWord u w)).mpr hsat.2⟩

/-- Guarded single universal prefix: prepending a guarded `∀ w (|w| ≤ (|u|+2)^D)` onto a `Σ^p_k`
predicate yields a `Π^p_{k+1}` predicate. -/
theorem inBM_PiP_prepend_guarded {k : Nat} (D : Nat) {G Q : Word → Bool}
    (hG : InBM_P G) (hQ : InBM_SigmaP k Q) :
    InBM_PiP (k + 1) (fun u =>
      (List.range ((u.length + 2) ^ D + 1)).all fun m =>
        (allWordsOfLen m).all fun w => !(G (pairWord u w)) || Q (pairWord u w)) := by
  have h1 := inBM_SigmaP_prepend_guarded D hG
    ((inBM_PiP_compl_iff_inBM_SigmaP k Q).mpr hQ)
  rw [← inBM_SigmaP_compl_iff_inBM_PiP]
  rcases h1 with ⟨degs, R, hR, hspec⟩
  refine ⟨degs, R, hR, fun u => ?_⟩
  rw [← hspec u]
  simp only [Bool.not_eq_true', List.all_eq_false, List.any_eq_true, List.mem_range,
    mem_allWordsOfLen_iff, Bool.and_eq_true, Bool.not_eq_true]
  constructor
  · rintro ⟨m, hm, w, hw, h⟩
    refine ⟨m, hm, w, hw, ?_⟩
    cases hg : G (pairWord u w) <;> cases hq : Q (pairWord u w) <;> simp_all
  · rintro ⟨m, hm, w, hw, hg, hq⟩
    exact ⟨m, hm, w, hw, by simp [hg, hq]⟩

/-- Fixed-stride variable-length slot extraction from a concatenated witness array `W`. -/
def slotDecode (W : Word) (stride idx : Nat) : Word :=
  decodeVarWord ((W.drop (idx * stride)).take stride)

private theorem flatMap_fixed_len_drop_take (stride : Nat) :
    ∀ (ws : List Word), (∀ w ∈ ws, w.length = stride) →
      ∀ (j : Nat) (hj : j < ws.length),
        ((ws.flatMap id).drop (j * stride)).take stride = ws[j]
  | [], _, _, hj => absurd hj (Nat.not_lt_zero _)
  | w :: rest, hlen, 0, _ => by
      have hw : w.length = stride := hlen w List.mem_cons_self
      simp only [Nat.zero_mul, List.drop_zero, List.flatMap_cons, id, List.getElem_cons_zero]
      rw [← hw, List.take_left]
  | w :: rest, hlen, j + 1, hj => by
      have hw : w.length = stride := hlen w List.mem_cons_self
      simp only [List.flatMap_cons, id, List.getElem_cons_succ]
      rw [show (j + 1) * stride = stride + j * stride by rw [Nat.succ_mul, Nat.add_comm],
        ← List.drop_drop, ← hw, List.drop_left, hw]
      exact flatMap_fixed_len_drop_take stride rest
        (fun u hu => hlen u (List.mem_cons_of_mem _ hu)) j (Nat.lt_of_succ_lt_succ hj)

private theorem flatMap_fixed_len_length (stride : Nat) :
    ∀ (ws : List Word), (∀ w ∈ ws, w.length = stride) →
      (ws.flatMap id).length = ws.length * stride
  | [], _ => by simp
  | w :: rest, hlen => by
      have hw : w.length = stride := hlen w List.mem_cons_self
      simp only [List.flatMap_cons, id, List.length_append, List.length_cons, hw, Nat.succ_mul,
        Nat.add_comm]
      rw [flatMap_fixed_len_length stride rest (fun u hu => hlen u (List.mem_cons_of_mem _ hu))]

/-- Choice-free Skolemization of `∀ m < b, ∃ w, |w| ≤ B ∧ P m w` into a single fixed-stride array. -/
private theorem skolemize_bounded_exists (b B : Nat) (P : Nat → Word → Bool)
    (h : ∀ m < b, ∃ w : Word, w.length ≤ B ∧ P m w = true) :
    ∃ W : Word, W.length = b * (B + 1) ∧
      ∀ m < b, (slotDecode W (B + 1) m).length ≤ B ∧ P m (slotDecode W (B + 1) m) = true := by
  let pick : Nat → Word := fun m =>
    let cands := (List.range (B + 1)).flatMap fun len => allWordsOfLen len
    (cands.find? fun w => P m w).getD []
  have hpick : ∀ m < b, (pick m).length ≤ B ∧ P m (pick m) = true := by
    intro m hm
    obtain ⟨w₀, hw₀, hP₀⟩ := h m hm
    let cands := (List.range (B + 1)).flatMap fun len => allWordsOfLen len
    have hmem : w₀ ∈ cands := List.mem_flatMap.mpr
      ⟨w₀.length, List.mem_range.mpr (by omega), (mem_allWordsOfLen_iff w₀.length w₀).mpr rfl⟩
    cases hf : cands.find? (fun w => P m w) with
    | none =>
        have hfalse := List.find?_eq_none.mp hf w₀ hmem
        exact absurd hP₀ hfalse
    | some w =>
        have hPw := List.find?_some hf
        have hmw := List.mem_of_find?_eq_some hf
        rcases List.mem_flatMap.mp hmw with ⟨len, hlen, hwl⟩
        have hle : w.length ≤ B := by
          have hl := (mem_allWordsOfLen_iff len w).mp hwl
          have hr := List.mem_range.mp hlen
          omega
        exact ⟨by simpa only [pick, cands, hf, Option.getD_some] using hle,
          by simpa only [pick, cands, hf, Option.getD_some] using hPw⟩
  let slots : List Word := (List.range b).map fun m => encodeVarWord (pick m) (B + 1)
  have hslots_len : ∀ s ∈ slots, s.length = B + 1 := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨m, hm, rfl⟩
    exact encodeVarWord_length (pick m) (Nat.lt_succ_of_le (hpick m (List.mem_range.mp hm)).1)
  refine ⟨slots.flatMap id, ?_, fun m hm => ?_⟩
  · rw [flatMap_fixed_len_length (B + 1) slots hslots_len, List.length_map, List.length_range]
  · have hdt := flatMap_fixed_len_drop_take (B + 1) slots hslots_len m (by simp [slots, hm])
    dsimp only [slotDecode]
    rw [hdt]
    simp only [slots, List.getElem_map, List.getElem_range]
    rw [decodeVarWord_encodeVarWord (pick m) (Nat.lt_succ_of_le (hpick m hm).1)]
    exact hpick m hm

/-- `Σ^p_{k+1}` is closed under bounded existential number quantification `∃ m < B(u)`. -/
theorem inBM_SigmaP_bEx {k : Nat} {bFn : Word → Word} {L : Word → Bool}
    (hb : CorePolyTimeFn bFn) (hL : InBM_SigmaP (k + 1) L) :
    InBM_SigmaP (k + 1) (fun u =>
      (List.range (bFn u).length).any fun m => L (pairWord u (List.replicate m true))) := by
  obtain ⟨Eb, hEbpos, hbE⟩ := core_len_plus_two_bound hb
  rcases hL with ⟨degs, R, hR, hspec⟩
  let Q : Word → Bool := fun p => altQuantSatBool false k (fun j => degs j.succ) R p
  have hQ : InBM_PiP k Q := ⟨fun j => degs j.succ, R, hR, fun p => altQuantSatBool_iff _ _ _ _ _⟩
  let unpack : Word → Word := fun p =>
    pairWord (pairWord (fstWord p) (List.replicate (fstWord (sndWord p)).length true))
      (sndWord (sndWord p))
  have hunpack : CorePolyTimeFn unpack :=
    core_pair (core_pair core_fst (core_toUnary (core_fst_of core_snd))) (core_snd_of core_snd)
  have hQ' : InBM_PiP k (fun p => Q (unpack p)) := inBM_Alt_precomp_core hQ hunpack
  let D₀ : Nat := (Eb + 2) * degs 0
  let D : Nat := max Eb D₀ + 2
  let G : Word → Bool := fun p =>
    let u := fstWord p
    let q := sndWord p
    let m := (fstWord q).length
    let w := sndWord q
    decide (m < (bFn u).length) &&
    decide (w.length ≤ ((pairWord u (List.replicate m true)).length + 2) ^ degs 0)
  have hG : InBM_P G :=
    inBM_P_and
      ((inBM_P_iff_corePolyTimeFn _).mpr <|
        (core_lenLt (core_fst_of core_snd) (core_comp hb core_fst)).of_eq fun p => by rfl)
      ((inBM_P_iff_corePolyTimeFn _).mpr <|
        (core_lenLe (core_snd_of core_snd)
          (core_polyPlusTwoUnary
            (core_pair core_fst (core_toUnary (core_fst_of core_snd))) (degs 0))).of_eq
          fun p => by simp [List.length_replicate])
  have hprep := inBM_SigmaP_prepend_guarded D hG hQ'
  rcases hprep with ⟨degs', R', hR', hspec'⟩
  refine ⟨degs', R', hR', fun u => ?_⟩
  rw [← hspec' u]
  simp only [List.any_eq_true, List.mem_range, mem_allWordsOfLen_iff, Bool.and_eq_true]
  constructor
  · rintro ⟨m, hm, hLm⟩
    have hsat := (hspec (pairWord u (List.replicate m true))).mp hLm
    dsimp only [altQuantSat] at hsat
    rcases hsat with ⟨w, hw, htail⟩
    have hm_le : m ≤ (u.length + 2) ^ Eb := by
      have := hbE u; omega
    have hpw_le : (pairWord u (List.replicate m true)).length + 2 ≤ (u.length + 2) ^ (Eb + 2) := by
      rw [pairWord_length, List.length_replicate]
      have hB : u.length + 2 ≤ (u.length + 2) ^ Eb := Nat.le_self_pow (by omega) _
      have h2 : 2 ≤ u.length + 2 := by omega
      calc
        2 * u.length + m + 1 + 2 ≤ 2 * (u.length + 2) + (u.length + 2) ^ Eb := by omega
        _ ≤ (u.length + 2) ^ Eb * 4 := by omega
        _ ≤ (u.length + 2) ^ Eb * ((u.length + 2) * (u.length + 2)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h2)
        _ = (u.length + 2) ^ (Eb + 2) := by rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
    have hw_le : w.length ≤ (u.length + 2) ^ D₀ := by
      dsimp only [D₀]; rw [Nat.pow_mul]
      exact Nat.le_trans hw (Nat.pow_le_pow_left hpw_le _)
    let q := pairWord (List.replicate m true) w
    have hq_le : q.length ≤ (u.length + 2) ^ D := by
      dsimp only [q, D]; rw [pairWord_length, List.length_replicate]
      have hpos : 1 ≤ u.length + 2 := by omega
      have h1 : m ≤ (u.length + 2) ^ max Eb D₀ :=
        Nat.le_trans hm_le (Nat.pow_le_pow_right hpos (Nat.le_max_left _ _))
      have h2 : w.length ≤ (u.length + 2) ^ max Eb D₀ :=
        Nat.le_trans hw_le (Nat.pow_le_pow_right hpos (Nat.le_max_right _ _))
      have hge1 : 1 ≤ (u.length + 2) ^ max Eb D₀ := Nat.pow_pos hpos
      have h2u : 2 ≤ u.length + 2 := by omega
      calc
        2 * m + w.length + 1 ≤ (u.length + 2) ^ max Eb D₀ * 4 := by omega
        _ ≤ (u.length + 2) ^ max Eb D₀ * ((u.length + 2) * (u.length + 2)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h2u h2u)
        _ = (u.length + 2) ^ (max Eb D₀ + 2) := by rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
    refine ⟨q.length, by omega, q, rfl, ?_, ?_⟩
    · simp only [G, q, fstWord_pairWord, sndWord_pairWord, List.length_replicate, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨hm, hw⟩
    · simp only [unpack, q, fstWord_pairWord, sndWord_pairWord, List.length_replicate]
      exact (altQuantSatBool_iff _ _ _ _ _).mpr htail
  · rintro ⟨_, _, q, _, hGq, hQq⟩
    simp only [G, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq] at hGq
    simp only [unpack, fstWord_pairWord, sndWord_pairWord] at hQq
    refine ⟨(fstWord q).length, hGq.1, (hspec _).mpr ?_⟩
    exact ⟨sndWord q, hGq.2, (altQuantSatBool_iff _ _ _ _ _).mp hQq⟩

/-- `Σ^p_{k+1}` is closed under bounded universal number quantification `∀ m < B(u)` via
choice-free Skolemization into a fixed-stride witness array. -/
theorem inBM_SigmaP_bAll {k : Nat} {bFn : Word → Word} {L : Word → Bool}
    (hb : CorePolyTimeFn bFn) (hL : InBM_SigmaP (k + 1) L) :
    InBM_SigmaP (k + 1) (fun u =>
      (List.range (bFn u).length).all fun m => L (pairWord u (List.replicate m true))) := by
  obtain ⟨Eb, hEbpos, hbE⟩ := core_len_plus_two_bound hb
  rcases hL with ⟨degs, R, hR, hspec⟩
  let D₀ : Nat := (Eb + 2) * degs 0
  let S : Word → Nat := fun u => (u.length + 2) ^ D₀ + 1
  let Dw : Nat := Eb + D₀ + 2
  have hS_core : CorePolyTimeFn (fun u => List.replicate (S u) true) :=
    (core_consBit_of (core_polyPlusTwoUnary core_id D₀) true).of_eq fun u => by
      simp only [S, List.replicate_succ]
  have hbound_pw : ∀ (u : Word) (m : Nat), m < (bFn u).length →
      ((pairWord u (List.replicate m true)).length + 2) ^ degs 0 ≤ (u.length + 2) ^ D₀ := by
    intro u m hm
    have hm_le : m ≤ (u.length + 2) ^ Eb := by have := hbE u; omega
    have hpw : (pairWord u (List.replicate m true)).length + 2 ≤ (u.length + 2) ^ (Eb + 2) := by
      rw [pairWord_length, List.length_replicate]
      have hB : u.length + 2 ≤ (u.length + 2) ^ Eb := Nat.le_self_pow (by omega) _
      have h2 : 2 ≤ u.length + 2 := by omega
      calc
        2 * u.length + m + 1 + 2 ≤ 2 * (u.length + 2) + (u.length + 2) ^ Eb := by omega
        _ ≤ (u.length + 2) ^ Eb * 4 := by omega
        _ ≤ (u.length + 2) ^ Eb * ((u.length + 2) * (u.length + 2)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h2)
        _ = (u.length + 2) ^ (Eb + 2) := by rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
    dsimp only [D₀]; rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left hpw _
  have hW_len_bound : ∀ u : Word, (bFn u).length * S u ≤ (u.length + 2) ^ Dw := fun u => by
    have hb1 : (bFn u).length ≤ (u.length + 2) ^ Eb := by have := hbE u; omega
    have hS1 : S u ≤ (u.length + 2) ^ (D₀ + 1) := by
      dsimp only [S]
      have h1 : 1 ≤ (u.length + 2) ^ D₀ := Nat.pow_pos (by omega)
      have h2 : 2 ≤ u.length + 2 := by omega
      rw [Nat.pow_succ]; nlinarith
    have h1 := Nat.mul_le_mul hb1 hS1
    rw [← Nat.pow_add] at h1
    exact Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) (by dsimp only [Dw]; omega))
  cases k with
  | zero =>
      let checkOne : Word → Nat → Bool := fun p m =>
        let u := fstWord p
        let W := sndWord p
        let w := slotDecode W (S u) m
        decide (w.length ≤ ((pairWord u (List.replicate m true)).length + 2) ^ degs 0) &&
        R (pairWord (pairWord u (List.replicate m true)) w)
      have hslot : CorePolyTimeFn (fun q =>
          slotDecode (sndWord (fstWord q)) (S (fstWord (fstWord q))) (sndWord q).length) := by
        have hS' := core_comp hS_core (core_fst_of core_fst)
        have hoff := core_unaryLenMul core_snd hS'
        exact (core_comp core_decodeVarWord
          (core_take (core_drop (core_snd_of core_fst) hoff) hS')).of_eq fun q => by
            simp only [slotDecode, List.length_replicate]
      have hcheckOne : CorePolyTimeFn (fun q => [checkOne (fstWord q) (sndWord q).length]) :=
        core_andBool
          ((core_lenLe hslot
            (core_polyPlusTwoUnary
              (core_pair (core_fst_of core_fst) (core_toUnary core_snd)) (degs 0))).of_eq
            fun q => by simp [List.length_replicate])
          ((core_comp ((inBM_P_iff_corePolyTimeFn R).mp hR)
            (core_pair (core_pair (core_fst_of core_fst) (core_toUnary core_snd)) hslot)).of_eq
            fun _ => rfl)
      have hAllP : InBM_P (fun p => (List.range (bFn (fstWord p)).length).all fun m => checkOne p m) :=
        (inBM_P_iff_corePolyTimeFn _).mpr (core_boundedAll (core_comp hb core_fst) hcheckOne)
      refine ⟨fun _ => Dw, fun p => (List.range (bFn (fstWord p)).length).all fun m => checkOne p m,
        hAllP, fun u => ?_⟩
      simp only [List.all_eq_true, List.mem_range, altQuantSat, fstWord_pairWord, sndWord_pairWord,
        checkOne, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro hall
        have hsk := skolemize_bounded_exists (bFn u).length ((u.length + 2) ^ D₀)
          (fun m w => decide (w.length ≤ ((pairWord u (List.replicate m true)).length + 2) ^ degs 0) &&
            R (pairWord (pairWord u (List.replicate m true)) w))
          (fun m hm => by
            rcases (hspec _).mp (hall m hm) with ⟨w, hw, hRw⟩
            exact ⟨w, Nat.le_trans hw (hbound_pw u m hm),
              by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hw, hRw⟩⟩)
        rcases hsk with ⟨W, hWlen, hWok⟩
        refine ⟨W, hWlen ▸ hW_len_bound u, fun m hm => ?_⟩
        have h1 := (hWok m hm).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        exact h1
      · rintro ⟨W, _, hWok⟩ m hm
        have ⟨hw, hRw⟩ := hWok m hm
        exact (hspec _).mpr ⟨slotDecode W (S u) m, hw, hRw⟩
  | succ k' =>
      let Q2 : Word → Bool := fun z =>
        altQuantSatBool true k' (fun j => degs j.succ.succ) R z
      have hQ2 : InBM_SigmaP k' Q2 :=
        ⟨fun j => degs j.succ.succ, R, hR, fun z => altQuantSatBool_iff _ _ _ _ _⟩
      let slotOf : Word → Word := fun p =>
        let u := fstWord (fstWord p)
        let W := sndWord (fstWord p)
        let m := (fstWord (sndWord p)).length
        slotDecode W (S u) m
      have hslotOf : CorePolyTimeFn slotOf := by
        have hS' := core_comp hS_core (core_fst_of core_fst)
        have hoff := core_unaryLenMul (core_fst_of core_snd) hS'
        exact (core_comp core_decodeVarWord
          (core_take (core_drop (core_snd_of core_fst) hoff) hS')).of_eq fun p => by
            simp only [slotOf, slotDecode, List.length_replicate]
      let baseArg : Word → Word := fun p =>
        let u := fstWord (fstWord p)
        let m := (fstWord (sndWord p)).length
        pairWord (pairWord u (List.replicate m true)) (slotOf p)
      have hbaseArg : CorePolyTimeFn baseArg :=
        core_pair (core_pair (core_fst_of core_fst) (core_toUnary (core_fst_of core_snd))) hslotOf
      let unpack2 : Word → Word := fun p => pairWord (baseArg p) (sndWord (sndWord p))
      have hunpack2 : CorePolyTimeFn unpack2 := core_pair hbaseArg (core_snd_of core_snd)
      let okSlot : Word → Bool := fun p =>
        let u := fstWord (fstWord p)
        let m := (fstWord (sndWord p)).length
        decide ((slotOf p).length ≤ ((pairWord u (List.replicate m true)).length + 2) ^ degs 0)
      have hokSlot : InBM_P okSlot :=
        (inBM_P_iff_corePolyTimeFn _).mpr <|
          (core_lenLe hslotOf
            (core_polyPlusTwoUnary
              (core_pair (core_fst_of core_fst) (core_toUnary (core_fst_of core_snd)))
              (degs 0))).of_eq fun p => by simp [okSlot, List.length_replicate]
      have hQ2' : InBM_SigmaP k' (fun p => okSlot p && Q2 (unpack2 p)) :=
        inBM_Alt_and (inBM_P_to_alt true k' hokSlot) (inBM_Alt_precomp_core hQ2 hunpack2)
      let D₁ : Nat := (Eb + D₀ + 3) * degs 1
      let Dp₁ : Nat := max Eb D₁ + 2
      let G₁ : Word → Bool := fun p =>
        let u := fstWord (fstWord p)
        let q := sndWord p
        let m := (fstWord q).length
        let w₁ := sndWord q
        decide (m < (bFn u).length) &&
        decide (w₁.length ≤ ((baseArg p).length + 2) ^ degs 1)
      have hG₁ : InBM_P G₁ :=
        inBM_P_and
          ((inBM_P_iff_corePolyTimeFn _).mpr <|
            (core_lenLt (core_fst_of core_snd) (core_comp hb (core_fst_of core_fst))).of_eq
              fun _ => rfl)
          ((inBM_P_iff_corePolyTimeFn _).mpr <|
            (core_lenLe (core_snd_of core_snd)
              (core_polyPlusTwoUnary hbaseArg (degs 1))).of_eq
              fun p => by simp [List.length_replicate])
      have hInner := inBM_PiP_prepend_guarded Dp₁ hG₁ hQ2'
      have hInnerFull := inBM_SigmaP_prepend_guarded Dw
        ((inBM_P_iff_corePolyTimeFn _).mpr (core_const [true])) hInner
      rcases hInnerFull with ⟨degsF, RF, hRF, hspecF⟩
      refine ⟨degsF, RF, hRF, fun u => ?_⟩
      rw [← hspecF u]
      simp only [List.any_eq_true, List.all_eq_true, List.mem_range, mem_allWordsOfLen_iff,
        Bool.true_and, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true]
      have hdom1 : ∀ (W : Word) (m : Nat) (w₁ : Word),
          m < (bFn u).length →
          (slotDecode W (S u) m).length ≤ (u.length + 2) ^ D₀ →
          w₁.length ≤ ((pairWord (pairWord u (List.replicate m true))
            (slotDecode W (S u) m)).length + 2) ^ degs 1 →
          (pairWord (List.replicate m true) w₁).length ≤
            ((pairWord u W).length + 2) ^ Dp₁ := by
        intro W m w₁ hm hwm hw₁
        have hup : u.length ≤ (pairWord u W).length := by rw [pairWord_length]; omega
        have hm_le : m ≤ ((pairWord u W).length + 2) ^ Eb := by
          have := hbE u
          exact Nat.le_trans (by omega : m ≤ (u.length + 2) ^ Eb)
            (Nat.pow_le_pow_left (by omega) _)
        have hbase_le : (pairWord (pairWord u (List.replicate m true))
            (slotDecode W (S u) m)).length + 2 ≤
            ((pairWord u W).length + 2) ^ (Eb + D₀ + 3) := by
          rw [pairWord_length, pairWord_length, List.length_replicate]
          have hP := (pairWord u W).length + 2
          have h1 : u.length + 2 ≤ ((pairWord u W).length + 2) ^ (Eb + D₀) :=
            Nat.le_trans (by omega : u.length + 2 ≤ (pairWord u W).length + 2)
              (Nat.le_self_pow (by omega) _)
          have h2 : m ≤ ((pairWord u W).length + 2) ^ (Eb + D₀) :=
            Nat.le_trans hm_le (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))
          have h3 : (slotDecode W (S u) m).length ≤ ((pairWord u W).length + 2) ^ (Eb + D₀) :=
            Nat.le_trans hwm (Nat.le_trans (Nat.pow_le_pow_left (by omega) _)
              (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)))
          have hge2 : 2 ≤ (pairWord u W).length + 2 := by omega
          have h8 : 8 ≤ ((pairWord u W).length + 2) * ((pairWord u W).length + 2) *
              ((pairWord u W).length + 2) := by nlinarith
          calc
            2 * (2 * u.length + m + 1) + (slotDecode W (S u) m).length + 1 + 2
                ≤ 4 * (u.length + 2) + 2 * m + (slotDecode W (S u) m).length := by omega
            _ ≤ ((pairWord u W).length + 2) ^ (Eb + D₀) * 8 := by omega
            _ ≤ ((pairWord u W).length + 2) ^ (Eb + D₀) *
                  (((pairWord u W).length + 2) * ((pairWord u W).length + 2) *
                    ((pairWord u W).length + 2)) := Nat.mul_le_mul_left _ h8
            _ = ((pairWord u W).length + 2) ^ (Eb + D₀ + 3) := by
                rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; ac_rfl
        have hw1_le : w₁.length ≤ ((pairWord u W).length + 2) ^ D₁ := by
          dsimp only [D₁]; rw [Nat.pow_mul]
          exact Nat.le_trans hw₁ (Nat.pow_le_pow_left hbase_le _)
        rw [pairWord_length, List.length_replicate]
        have hpos : 1 ≤ (pairWord u W).length + 2 := by omega
        have h1 : m ≤ ((pairWord u W).length + 2) ^ max Eb D₁ :=
          Nat.le_trans hm_le (Nat.pow_le_pow_right hpos (Nat.le_max_left _ _))
        have h2 : w₁.length ≤ ((pairWord u W).length + 2) ^ max Eb D₁ :=
          Nat.le_trans hw1_le (Nat.pow_le_pow_right hpos (Nat.le_max_right _ _))
        have hge1 : 1 ≤ ((pairWord u W).length + 2) ^ max Eb D₁ := Nat.pow_pos hpos
        have h2p : 2 ≤ (pairWord u W).length + 2 := by omega
        calc
          2 * m + w₁.length + 1 ≤ ((pairWord u W).length + 2) ^ max Eb D₁ * 4 := by omega
          _ ≤ ((pairWord u W).length + 2) ^ max Eb D₁ *
                (((pairWord u W).length + 2) * ((pairWord u W).length + 2)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul h2p h2p)
          _ = ((pairWord u W).length + 2) ^ Dp₁ := by
              dsimp only [Dp₁]; rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
      constructor
      · intro hall
        have hsk := skolemize_bounded_exists (bFn u).length ((u.length + 2) ^ D₀)
          (fun m w =>
            decide (w.length ≤ ((pairWord u (List.replicate m true)).length + 2) ^ degs 0) &&
            altQuantSatBool false (k' + 1) (fun j => degs j.succ) R
              (pairWord (pairWord u (List.replicate m true)) w))
          (fun m hm => by
            rcases (hspec _).mp (hall m hm) with ⟨w, hw, htail⟩
            exact ⟨w, Nat.le_trans hw (hbound_pw u m hm),
              by simp only [Bool.and_eq_true, decide_eq_true_eq]
                 exact ⟨hw, (altQuantSatBool_iff _ _ _ _ _).mpr htail⟩⟩)
        rcases hsk with ⟨W, hWlen, hWok⟩
        refine ⟨W.length, Nat.lt_succ_of_le (hWlen ▸ hW_len_bound u), W, rfl, fun _ _ q _ => ?_⟩
        cases hg : G₁ (pairWord (pairWord u W) q) with
        | false => exact Or.inl rfl
        | true =>
            refine Or.inr ?_
            simp only [G₁, baseArg, slotOf, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
              decide_eq_true_eq] at hg
            have hWm := (hWok (fstWord q).length hg.1).2
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hWm
            have htail := (altQuantSatBool_iff _ _ _ _ _).mp hWm.2
            dsimp only [altQuantSat] at htail
            have hq2 := htail (sndWord q) hg.2
            refine ⟨?_, ?_⟩
            · simp only [okSlot, slotOf, fstWord_pairWord, sndWord_pairWord, decide_eq_true_eq]
              exact hWm.1
            · simp only [Q2, unpack2, baseArg, slotOf, fstWord_pairWord, sndWord_pairWord]
              exact (altQuantSatBool_iff _ _ _ _ _).mpr hq2
      · rintro ⟨_, _, W, _, hWall⟩ m hm
        have hslot0 : (slotDecode W (S u) m).length ≤
            ((pairWord u (List.replicate m true)).length + 2) ^ degs 0 := by
          let q0 := pairWord (List.replicate m true) []
          have hq0_le : q0.length ≤ ((pairWord u W).length + 2) ^ Dp₁ := by
            dsimp only [q0]
            rw [pairWord_length, List.length_replicate, List.length_nil]
            have hm_le : m ≤ ((pairWord u W).length + 2) ^ Eb := by
              have := hbE u
              have hup : u.length ≤ (pairWord u W).length := by rw [pairWord_length]; omega
              exact Nat.le_trans (by omega : m ≤ (u.length + 2) ^ Eb)
                (Nat.pow_le_pow_left (by omega) _)
            have h1 : m ≤ ((pairWord u W).length + 2) ^ max Eb D₁ :=
              Nat.le_trans hm_le (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
            have hge1 : 1 ≤ ((pairWord u W).length + 2) ^ max Eb D₁ := Nat.pow_pos (by omega)
            have h2p : 2 ≤ (pairWord u W).length + 2 := by omega
            calc
              2 * m + 0 + 1 ≤ ((pairWord u W).length + 2) ^ max Eb D₁ * 4 := by omega
              _ ≤ ((pairWord u W).length + 2) ^ max Eb D₁ *
                    (((pairWord u W).length + 2) * ((pairWord u W).length + 2)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul h2p h2p)
              _ = ((pairWord u W).length + 2) ^ Dp₁ := by
                  dsimp only [Dp₁]; rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
          have h0 := hWall q0.length (Nat.lt_succ_of_le hq0_le) q0 rfl
          have hg0 : G₁ (pairWord (pairWord u W) q0) = true := by
            simp only [G₁, q0, fstWord_pairWord, sndWord_pairWord, List.length_replicate,
              List.length_nil, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hm, Nat.zero_le _⟩
          rcases h0 with hfalse | ⟨hok, _⟩
          · rw [hg0] at hfalse; cases hfalse
          · simpa only [okSlot, slotOf, q0, fstWord_pairWord, sndWord_pairWord,
              List.length_replicate, decide_eq_true_eq] using hok
        refine (hspec _).mpr ⟨slotDecode W (S u) m, hslot0, fun w₁ hw₁ => ?_⟩
        let q := pairWord (List.replicate m true) w₁
        have hq_le := hdom1 W m w₁ hm (Nat.le_trans hslot0 (hbound_pw u m hm)) hw₁
        have hq_res := hWall q.length (Nat.lt_succ_of_le hq_le) q rfl
        have hgq : G₁ (pairWord (pairWord u W) q) = true := by
          simp only [G₁, baseArg, slotOf, q, fstWord_pairWord, sndWord_pairWord,
            List.length_replicate, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hm, hw₁⟩
        rcases hq_res with hfalse | ⟨_, hq2⟩
        · rw [hgq] at hfalse; cases hfalse
        · simp only [Q2, unpack2, baseArg, slotOf, q, fstWord_pairWord, sndWord_pairWord,
            List.length_replicate] at hq2
          exact (altQuantSatBool_iff _ _ _ _ _).mp hq2

/-- `InBM_Alt pol (k + 1)` is closed under bounded universal number quantification `∀ m < B(u)`. -/
theorem inBM_Alt_bAll {pol : Bool} {k : Nat} {bFn : Word → Word} {L : Word → Bool}
    (hb : CorePolyTimeFn bFn) (hL : InBM_Alt pol (k + 1) L) :
    InBM_Alt pol (k + 1) (fun u =>
      (List.range (bFn u).length).all fun m => L (pairWord u (List.replicate m true))) := by
  cases pol with
  | true => exact inBM_SigmaP_bAll hb hL
  | false =>
      have hneg : InBM_SigmaP (k + 1) (fun p => !L p) :=
        (inBM_SigmaP_compl_iff_inBM_PiP (k + 1) L).mpr hL
      have hex := inBM_SigmaP_bEx hb hneg
      change InBM_PiP (k + 1) _
      rw [← inBM_SigmaP_compl_iff_inBM_PiP]
      rcases hex with ⟨degs, R, hR, hspec⟩
      refine ⟨degs, R, hR, fun u => ?_⟩
      rw [← hspec u]
      simp only [Bool.not_eq_true', List.all_eq_false, List.any_eq_true, List.mem_range,
        Bool.not_eq_true]

/-- `InBM_Alt pol (k + 1)` is closed under bounded existential number quantification `∃ m < B(u)`. -/
theorem inBM_Alt_bEx {pol : Bool} {k : Nat} {bFn : Word → Word} {L : Word → Bool}
    (hb : CorePolyTimeFn bFn) (hL : InBM_Alt pol (k + 1) L) :
    InBM_Alt pol (k + 1) (fun u =>
      (List.range (bFn u).length).any fun m => L (pairWord u (List.replicate m true))) := by
  cases pol with
  | true => exact inBM_SigmaP_bEx hb hL
  | false =>
      have hneg : InBM_SigmaP (k + 1) (fun p => !L p) :=
        (inBM_SigmaP_compl_iff_inBM_PiP (k + 1) L).mpr hL
      have hall := inBM_SigmaP_bAll hb hneg
      change InBM_PiP (k + 1) _
      rw [← inBM_SigmaP_compl_iff_inBM_PiP]
      rcases hall with ⟨degs, R, hR, hspec⟩
      refine ⟨degs, R, hR, fun u => ?_⟩
      rw [← hspec u]
      simp only [Bool.not_eq_true', List.any_eq_false, List.all_eq_true, List.mem_range,
        Bool.not_eq_true]

/-- Merging an exact-length existential string quantifier `∃ w (|w| = |tFn u|)` into `Σ^p_{k+1}`. -/
theorem inBM_SigmaP_exStr {k : Nat} {tFn : Word → Word} {L : Word → Bool}
    (ht : CorePolyTimeFn tFn) (hL : InBM_SigmaP (k + 1) L) :
    InBM_SigmaP (k + 1) (fun u =>
      (allWordsOfLen (tFn u).length).any fun w => L (pairWord u w)) := by
  obtain ⟨Et, hEtpos, htE⟩ := core_len_plus_two_bound ht
  rcases hL with ⟨degs, R, hR, hspec⟩
  let Q : Word → Bool := fun p => altQuantSatBool false k (fun j => degs j.succ) R p
  have hQ : InBM_PiP k Q := ⟨fun j => degs j.succ, R, hR, fun p => altQuantSatBool_iff _ _ _ _ _⟩
  let unpack : Word → Word := fun p =>
    pairWord (pairWord (fstWord p) (fstWord (sndWord p))) (sndWord (sndWord p))
  have hunpack : CorePolyTimeFn unpack :=
    core_pair (core_pair core_fst (core_fst_of core_snd)) (core_snd_of core_snd)
  have hQ' : InBM_PiP k (fun p => Q (unpack p)) := inBM_Alt_precomp_core hQ hunpack
  let D₀ : Nat := (Et + 2) * degs 0
  let D : Nat := max Et D₀ + 2
  let G : Word → Bool := fun p =>
    let u := fstWord p
    let q := sndWord p
    let w := fstWord q
    let w0 := sndWord q
    decide (w.length = (tFn u).length) &&
    decide (w0.length ≤ ((pairWord u w).length + 2) ^ degs 0)
  have hG : InBM_P G :=
    inBM_P_and
      ((inBM_P_iff_corePolyTimeFn _).mpr <|
        (core_lenEq (core_fst_of core_snd) (core_comp ht core_fst)).of_eq fun _ => rfl)
      ((inBM_P_iff_corePolyTimeFn _).mpr <|
        (core_lenLe (core_snd_of core_snd)
          (core_polyPlusTwoUnary (core_pair core_fst (core_fst_of core_snd)) (degs 0))).of_eq
          fun _ => by simp [List.length_replicate])
  have hprep := inBM_SigmaP_prepend_guarded D hG hQ'
  rcases hprep with ⟨degs', R', hR', hspec'⟩
  refine ⟨degs', R', hR', fun u => ?_⟩
  rw [← hspec' u]
  simp only [List.any_eq_true, List.mem_range, mem_allWordsOfLen_iff, Bool.and_eq_true]
  constructor
  · rintro ⟨w, hwlen, hLw⟩
    rcases (hspec (pairWord u w)).mp hLw with ⟨w0, hw0, htail⟩
    have hw_le : w.length ≤ (u.length + 2) ^ Et := by have := htE u; omega
    have hpw_le : (pairWord u w).length + 2 ≤ (u.length + 2) ^ (Et + 2) := by
      rw [pairWord_length]
      have hB : u.length + 2 ≤ (u.length + 2) ^ Et := Nat.le_self_pow (by omega) _
      have h2 : 2 ≤ u.length + 2 := by omega
      calc
        2 * u.length + w.length + 1 + 2 ≤ 2 * (u.length + 2) + (u.length + 2) ^ Et := by omega
        _ ≤ (u.length + 2) ^ Et * 4 := by omega
        _ ≤ (u.length + 2) ^ Et * ((u.length + 2) * (u.length + 2)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h2)
        _ = (u.length + 2) ^ (Et + 2) := by rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
    have hw0_le : w0.length ≤ (u.length + 2) ^ D₀ := by
      dsimp only [D₀]; rw [Nat.pow_mul]
      exact Nat.le_trans hw0 (Nat.pow_le_pow_left hpw_le _)
    let q := pairWord w w0
    have hq_le : q.length ≤ (u.length + 2) ^ D := by
      dsimp only [q, D]; rw [pairWord_length]
      have hpos : 1 ≤ u.length + 2 := by omega
      have h1 : w.length ≤ (u.length + 2) ^ max Et D₀ :=
        Nat.le_trans hw_le (Nat.pow_le_pow_right hpos (Nat.le_max_left _ _))
      have h2 : w0.length ≤ (u.length + 2) ^ max Et D₀ :=
        Nat.le_trans hw0_le (Nat.pow_le_pow_right hpos (Nat.le_max_right _ _))
      have hge1 : 1 ≤ (u.length + 2) ^ max Et D₀ := Nat.pow_pos hpos
      have h2u : 2 ≤ u.length + 2 := by omega
      calc
        2 * w.length + w0.length + 1 ≤ (u.length + 2) ^ max Et D₀ * 4 := by omega
        _ ≤ (u.length + 2) ^ max Et D₀ * ((u.length + 2) * (u.length + 2)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h2u h2u)
        _ = (u.length + 2) ^ (max Et D₀ + 2) := by rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
    refine ⟨q.length, by omega, q, rfl, ?_, ?_⟩
    · simp only [G, q, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hwlen, hw0⟩
    · simp only [unpack, q, fstWord_pairWord, sndWord_pairWord]
      exact (altQuantSatBool_iff _ _ _ _ _).mpr htail
  · rintro ⟨_, _, q, _, hGq, hQq⟩
    simp only [G, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq] at hGq
    simp only [unpack, fstWord_pairWord, sndWord_pairWord] at hQq
    exact ⟨fstWord q, hGq.1, (hspec _).mpr ⟨sndWord q, hGq.2, (altQuantSatBool_iff _ _ _ _ _).mp hQq⟩⟩

/-- Merging an exact-length universal string quantifier `∀ w (|w| = |tFn u|)` into `Π^p_{k+1}`. -/
theorem inBM_PiP_allStr {k : Nat} {tFn : Word → Word} {L : Word → Bool}
    (ht : CorePolyTimeFn tFn) (hL : InBM_PiP (k + 1) L) :
    InBM_PiP (k + 1) (fun u =>
      (allWordsOfLen (tFn u).length).all fun w => L (pairWord u w)) := by
  have hneg : InBM_SigmaP (k + 1) (fun p => !L p) :=
    (inBM_SigmaP_compl_iff_inBM_PiP (k + 1) L).mpr hL
  have hex := inBM_SigmaP_exStr ht hneg
  rw [← inBM_SigmaP_compl_iff_inBM_PiP]
  rcases hex with ⟨degs, R, hR, hspec⟩
  refine ⟨degs, R, hR, fun u => ?_⟩
  rw [← hspec u]
  simp only [Bool.not_eq_true', List.all_eq_false, List.any_eq_true, mem_allWordsOfLen_iff,
    Bool.not_eq_true]

/-! ## Section 3: Forward Direction (`Σ^B_i → Σ^p_i` and `Π^B_i → Π^p_i`) -/

/-- A Boolean language `L : Word → Bool` is `Σ^B_i`-definable if an `SOFormula` with `IsSigmaB i`
decides `L` in the standard model on input string variable `0`. -/
def SigmaBiDefinable (i : Nat) (L : Word → Bool) : Prop :=
  ∃ φ : SOFormula, IsSigmaB i φ = true ∧
    ∀ x : Word, L x = true ↔ satSO (fun _ => 0) (singleStr x) φ

/-- A Boolean language `L : Word → Bool` is `Π^B_i`-definable if an `SOFormula` with `IsPiB i`
decides `L` in the standard model on input string variable `0`. -/
def PiBiDefinable (i : Nat) (L : Word → Bool) : Prop :=
  ∃ φ : SOFormula, IsPiB i φ = true ∧
    ∀ x : Word, L x = true ↔ satSO (fun _ => 0) (singleStr x) φ

/-- A Boolean language `L : Word → Bool` is definable by an arbitrary bounded second-order
formula (`SOFormula`). -/
def SODefinable (L : Word → Bool) : Prop :=
  ∃ φ : SOFormula, ∀ x : Word, L x = true ↔ satSO (fun _ => 0) (singleStr x) φ

/-- Every string-quantifier-free (`Σ^B_0`) `SOFormula` evaluates in `CorePolyTimeFn`. -/
theorem core_soFormula_zero_eval :
    ∀ (φ : SOFormula), IsSigmaB 0 φ = true →
      ∀ {ρFn : Word → Nat → Nat} {σFn : Word → Nat → Word},
        (∀ y, CorePolyTimeFn (fun u => List.replicate (ρFn u y) true)) →
        (∀ U, CorePolyTimeFn (fun u => σFn u U)) →
        CorePolyTimeFn (fun u => [evalSOBool (ρFn u) (σFn u) φ])
  | .s0 φ₀, _, _, _, hρ, hσ => core_sigmaB0_eval φ₀ hρ hσ
  | .neg ψ, h, _, _, hρ, hσ => core_notBool (core_soFormula_zero_eval ψ h hρ hσ)
  | .and ψ₁ ψ₂, h, _, _, hρ, hσ => by
      simp only [isSigmaB_zero, hasNoStrQuant, Bool.and_eq_true] at h
      exact core_andBool (core_soFormula_zero_eval ψ₁ h.1 hρ hσ)
        (core_soFormula_zero_eval ψ₂ h.2 hρ hσ)
  | .or ψ₁ ψ₂, h, _, _, hρ, hσ => by
      simp only [isSigmaB_zero, hasNoStrQuant, Bool.and_eq_true] at h
      exact core_orBool (core_soFormula_zero_eval ψ₁ h.1 hρ hσ)
        (core_soFormula_zero_eval ψ₂ h.2 hρ hσ)
  | .imp ψ₁ ψ₂, h, _, _, hρ, hσ => by
      simp only [isSigmaB_zero, hasNoStrQuant, Bool.and_eq_true] at h
      exact core_impBool (core_soFormula_zero_eval ψ₁ h.1 hρ hσ)
        (core_soFormula_zero_eval ψ₂ h.2 hρ hσ)
  | .bAll x b ψ, h, ρFn, σFn, hρ, hσ => by
      have hψ : CorePolyTimeFn (fun p =>
          [evalSOBool (updateEnv (ρFn (fstWord p)) x (sndWord p).length) (σFn (fstWord p)) ψ]) := by
        apply core_soFormula_zero_eval ψ h
        · intro y
          by_cases hy : y = x
          · subst hy; exact (core_toUnary core_snd).of_eq fun p => by simp [updateEnv_same]
          · exact (core_comp (hρ y) core_fst).of_eq fun p => by simp [updateEnv_ne _ _ hy]
        · intro U; exact core_comp (hσ U) core_fst
      exact (core_boundedAll (P := fun u m => evalSOBool (updateEnv (ρFn u) x m) (σFn u) ψ)
        (core_numTerm_eval b hρ hσ) hψ).of_eq fun u => by
        simp only [evalSOBool, List.length_replicate]
  | .bEx x b ψ, h, ρFn, σFn, hρ, hσ => by
      have hψ : CorePolyTimeFn (fun p =>
          [evalSOBool (updateEnv (ρFn (fstWord p)) x (sndWord p).length) (σFn (fstWord p)) ψ]) := by
        apply core_soFormula_zero_eval ψ h
        · intro y
          by_cases hy : y = x
          · subst hy; exact (core_toUnary core_snd).of_eq fun p => by simp [updateEnv_same]
          · exact (core_comp (hρ y) core_fst).of_eq fun p => by simp [updateEnv_ne _ _ hy]
        · intro U; exact core_comp (hσ U) core_fst
      exact (core_boundedAny (P := fun u m => evalSOBool (updateEnv (ρFn u) x m) (σFn u) ψ)
        (core_numTerm_eval b hρ hσ) hψ).of_eq fun u => by
        simp only [evalSOBool, List.length_replicate]
  | .exStr _ _ _, h, _, _, _, _ => by cases h
  | .allStr _ _ _, h, _, _, _, _ => by cases h

/-- Every `Σ^B_0`-definable language is decidable in clocked `BinaryMachine` `P`. -/
theorem sigmaB0_implies_inBM_P {L : Word → Bool} (h : SigmaBiDefinable 0 L) : InBM_P L := by
  rcases h with ⟨φ, hφ, hspec⟩
  have hev : CorePolyTimeFn (fun x => [evalSOBool (fun _ => 0) (singleStr x) φ]) := by
    apply core_soFormula_zero_eval φ hφ
    · intro _; exact core_const []
    · intro U
      by_cases hU : U = 0
      · subst hU; exact core_id.of_eq fun x => by simp [singleStr]
      · exact (core_const []).of_eq fun x => by simp [singleStr, hU]
  refine (inBM_P_iff_corePolyTimeFn L).mpr (hev.of_eq fun x => ?_)
  congr 1
  exact Bool.eq_iff_iff.mpr ((evalSOBool_iff_satSO φ (fun _ => 0) (singleStr x)).trans (hspec x).symm)

/-- Parametric forward definability theorem: for every `i : Nat` and `SOFormula φ`,
`IsSigmaB i φ = true` implies `evalSOBool (ρFn u) (σFn u) φ ∈ Σ^p_i` and `IsPiB i φ = true`
implies `evalSOBool (ρFn u) (σFn u) φ ∈ Π^p_i`. -/
theorem soFormula_eval_inBM_Alt :
    ∀ (i : Nat) (φ : SOFormula) {ρFn : Word → Nat → Nat} {σFn : Word → Nat → Word},
      (∀ y, CorePolyTimeFn (fun u => List.replicate (ρFn u y) true)) →
      (∀ U, CorePolyTimeFn (fun u => σFn u U)) →
      (IsSigmaB i φ = true → InBM_SigmaP i (fun u => evalSOBool (ρFn u) (σFn u) φ)) ∧
      (IsPiB i φ = true → InBM_PiP i (fun u => evalSOBool (ρFn u) (σFn u) φ)) := by
  intro i
  induction i with
  | zero =>
      intro φ ρFn σFn hρ hσ
      refine ⟨fun h => (inBM_SigmaP_zero_iff_inBM_P _).mpr
        ((inBM_P_iff_corePolyTimeFn _).mpr (core_soFormula_zero_eval φ h hρ hσ)),
        fun h => (inBM_PiP_zero_iff_inBM_P _).mpr
        ((inBM_P_iff_corePolyTimeFn _).mpr (core_soFormula_zero_eval φ h hρ hσ))⟩
  | succ k ih_k =>
      intro φ
      induction φ with
      | s0 φ₀ =>
          intro ρFn σFn hρ hσ
          have hP : InBM_P (fun u => satSigmaB0 (ρFn u) (σFn u) φ₀) :=
            (inBM_P_iff_corePolyTimeFn _).mpr (core_sigmaB0_eval φ₀ hρ hσ)
          exact ⟨fun _ => inBM_P_to_alt true (k + 1) hP, fun _ => inBM_P_to_alt false (k + 1) hP⟩
      | neg ψ ih =>
          intro ρFn σFn hρ hσ
          have hψ := ih hρ hσ
          refine ⟨fun h => (inBM_SigmaP_compl_iff_inBM_PiP (k + 1) _).mpr (hψ.2 h),
            fun h => (inBM_PiP_compl_iff_inBM_SigmaP (k + 1) _).mpr (hψ.1 h)⟩
      | and ψ₁ ψ₂ ih₁ ih₂ =>
          intro ρFn σFn hρ hσ
          have h1 := ih₁ hρ hσ
          have h2 := ih₂ hρ hσ
          refine ⟨fun h => by
              simp only [isSigmaB_succ_and, Bool.and_eq_true] at h
              exact inBM_Alt_and (h1.1 h.1) (h2.1 h.2),
            fun h => by
              simp only [isPiB_succ_and, Bool.and_eq_true] at h
              exact inBM_Alt_and (h1.2 h.1) (h2.2 h.2)⟩
      | or ψ₁ ψ₂ ih₁ ih₂ =>
          intro ρFn σFn hρ hσ
          have h1 := ih₁ hρ hσ
          have h2 := ih₂ hρ hσ
          refine ⟨fun h => by
              simp only [isSigmaB_succ_or, Bool.and_eq_true] at h
              exact inBM_Alt_or (h1.1 h.1) (h2.1 h.2),
            fun h => by
              simp only [isPiB_succ_or, Bool.and_eq_true] at h
              exact inBM_Alt_or (h1.2 h.1) (h2.2 h.2)⟩
      | imp ψ₁ ψ₂ ih₁ ih₂ =>
          intro ρFn σFn hρ hσ
          have h1 := ih₁ hρ hσ
          have h2 := ih₂ hρ hσ
          refine ⟨fun h => by
              simp only [isSigmaB_succ_imp, Bool.and_eq_true] at h
              exact inBM_Alt_or ((inBM_SigmaP_compl_iff_inBM_PiP (k + 1) _).mpr (h1.2 h.1))
                (h2.1 h.2),
            fun h => by
              simp only [isPiB_succ_imp, Bool.and_eq_true] at h
              exact inBM_Alt_or ((inBM_PiP_compl_iff_inBM_SigmaP (k + 1) _).mpr (h1.1 h.1))
                (h2.2 h.2)⟩
      | bAll x b ψ ih =>
          intro ρFn σFn hρ hσ
          have hρ' : ∀ y, CorePolyTimeFn (fun p =>
              List.replicate (updateEnv (ρFn (fstWord p)) x (sndWord p).length y) true) := by
            intro y
            by_cases hy : y = x
            · subst hy; exact (core_toUnary core_snd).of_eq fun p => by simp [updateEnv_same]
            · exact (core_comp (hρ y) core_fst).of_eq fun p => by simp [updateEnv_ne _ _ hy]
          have hσ' : ∀ U, CorePolyTimeFn (fun p => σFn (fstWord p) U) :=
            fun U => core_comp (hσ U) core_fst
          have hψ := ih hρ' hσ'
          have hb := core_numTerm_eval b hρ hσ
          refine ⟨fun h => by
              have hres := inBM_Alt_bAll hb (hψ.1 h)
              change InBM_Alt true (k + 1) _
              simpa only [evalSOBool, fstWord_pairWord, sndWord_pairWord, List.length_replicate]
                using hres,
            fun h => by
              have hres := inBM_Alt_bAll hb (hψ.2 h)
              change InBM_Alt false (k + 1) _
              simpa only [evalSOBool, fstWord_pairWord, sndWord_pairWord, List.length_replicate]
                using hres⟩
      | bEx x b ψ ih =>
          intro ρFn σFn hρ hσ
          have hρ' : ∀ y, CorePolyTimeFn (fun p =>
              List.replicate (updateEnv (ρFn (fstWord p)) x (sndWord p).length y) true) := by
            intro y
            by_cases hy : y = x
            · subst hy; exact (core_toUnary core_snd).of_eq fun p => by simp [updateEnv_same]
            · exact (core_comp (hρ y) core_fst).of_eq fun p => by simp [updateEnv_ne _ _ hy]
          have hσ' : ∀ U, CorePolyTimeFn (fun p => σFn (fstWord p) U) :=
            fun U => core_comp (hσ U) core_fst
          have hψ := ih hρ' hσ'
          have hb := core_numTerm_eval b hρ hσ
          refine ⟨fun h => by
              have hres := inBM_Alt_bEx hb (hψ.1 h)
              change InBM_Alt true (k + 1) _
              simpa only [evalSOBool, fstWord_pairWord, sndWord_pairWord, List.length_replicate]
                using hres,
            fun h => by
              have hres := inBM_Alt_bEx hb (hψ.2 h)
              change InBM_Alt false (k + 1) _
              simpa only [evalSOBool, fstWord_pairWord, sndWord_pairWord, List.length_replicate]
                using hres⟩
      | exStr X t ψ ih =>
          intro ρFn σFn hρ hσ
          have hρ' : ∀ y, CorePolyTimeFn (fun p => List.replicate (ρFn (fstWord p) y) true) :=
            fun y => core_comp (hρ y) core_fst
          have hσ' : ∀ U, CorePolyTimeFn (fun p => updateEnv (σFn (fstWord p)) X (sndWord p) U) := by
            intro U
            by_cases hUX : U = X
            · subst hUX; exact core_snd.of_eq fun p => by simp [updateEnv_same]
            · exact (core_comp (hσ U) core_fst).of_eq fun p => by simp [updateEnv_ne _ _ hUX]
          have hψ := ih hρ' hσ'
          have ht := core_numTerm_eval t hρ hσ
          refine ⟨fun h => by
              have hres := inBM_SigmaP_exStr ht (hψ.1 h)
              simpa only [evalSOBool, fstWord_pairWord, sndWord_pairWord, List.length_replicate]
                using hres,
            fun h => by
              rw [isPiB_succ_exStr] at h
              exact inBM_SigmaP_to_PiP_succ ((ih_k (.exStr X t ψ) hρ hσ).1 h)⟩
      | allStr X t ψ ih =>
          intro ρFn σFn hρ hσ
          have hρ' : ∀ y, CorePolyTimeFn (fun p => List.replicate (ρFn (fstWord p) y) true) :=
            fun y => core_comp (hρ y) core_fst
          have hσ' : ∀ U, CorePolyTimeFn (fun p => updateEnv (σFn (fstWord p)) X (sndWord p) U) := by
            intro U
            by_cases hUX : U = X
            · subst hUX; exact core_snd.of_eq fun p => by simp [updateEnv_same]
            · exact (core_comp (hσ U) core_fst).of_eq fun p => by simp [updateEnv_ne _ _ hUX]
          have hψ := ih hρ' hσ'
          have ht := core_numTerm_eval t hρ hσ
          refine ⟨fun h => by
              rw [isSigmaB_succ_allStr] at h
              exact inBM_PiP_to_SigmaP_succ ((ih_k (.allStr X t ψ) hρ hσ).2 h),
            fun h => by
              have hres := inBM_PiP_allStr ht (hψ.2 h)
              simpa only [evalSOBool, fstWord_pairWord, sndWord_pairWord, List.length_replicate]
                using hres⟩

/-! ## Section 4: Converse Direction (`Σ^p_i → Σ^B_i` & `Π^p_i → Π^B_i`) and Main Equivalences -/

/-- `Σ^B_0`-definable string function computing the self-delimiting pair `pairWord (σ U) (σ W)`
of exact length `2 * |σ U| + |σ W| + 1`. -/
def pairWordStrDef (U W : Nat) : SigmaB0StrDef where
  lenTerm := .add (.add (.add (.len U) (.len U)) (.len W)) .one
  bitVar := 0
  bitForm :=
    let k := NumTerm.var 0
    let lu := NumTerm.len U
    let lu1 := NumTerm.add lu .one
    let lu21 := NumTerm.add (.add lu lu) .one
    .or (.lt k lu)
      (.or
        (.bEx 1 lu (.and (.eq k (.add lu1 (.var 1))) (.mem (.var 1) U)))
        (.bEx 1 (.len W) (.and (.eq k (.add lu21 (.var 1))) (.mem (.var 1) W))))

/-- Exact evaluation theorem for `pairWordStrDef`: `(pairWordStrDef U W).eval ρ σ = pairWord (σ U) (σ W)`. -/
theorem pairWordStrDef_eval (U W : Nat) (ρ : Nat → Nat) (σ : Nat → Word) :
    (pairWordStrDef U W).eval ρ σ = pairWord (σ U) (σ W) := by
  apply List.ext_getElem
  · rw [SigmaB0StrDef.eval_length, pairWord_length]
    dsimp only [pairWordStrDef, NumTerm.eval, NumTerm.evalLen]
    omega
  · intro k hk1 hk2
    rw [SigmaB0StrDef.eval_length] at hk1
    dsimp only [pairWordStrDef, NumTerm.eval, NumTerm.evalLen] at hk1
    have hlookup : OracleCircuit.lookup ((pairWordStrDef U W).eval ρ σ) k =
        OracleCircuit.lookup (pairWord (σ U) (σ W)) k := by
      have hklt : k < (pairWordStrDef U W).lenTerm.eval ρ σ := by
        dsimp only [pairWordStrDef, NumTerm.eval, NumTerm.evalLen]; omega
      dsimp only [SigmaB0StrDef.eval, OracleCircuit.lookup]
      rw [List.getElem?_map, List.getElem?_range hklt, Option.map_some, Option.getD_some]
      dsimp only [pairWordStrDef, satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv]
      simp only [↓reduceIte, Nat.zero_ne_one, pairWord, SATCertificate.unary, List.append_assoc,
        List.singleton_append]
      by_cases h1 : k < (σ U).length
      · simp only [h1, decide_true, Bool.true_or]
        rw [List.getElem?_append_left (by simp [h1]), List.getElem?_replicate]
        simp [h1]
      · simp only [h1, decide_false, Bool.false_or]
        by_cases h2 : k = (σ U).length
        · subst h2
          have hl : (List.replicate (σ U).length true).length = (σ U).length := by simp
          rw [List.getElem?_append_right (Nat.le_of_eq hl), hl, Nat.sub_self]
          change _ = false
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
            decide_eq_true_eq, Bool.false_eq_true, iff_false, not_or, not_exists, not_and]
          exact ⟨fun j _ h => by omega, fun j _ h => by omega⟩
        · by_cases h3 : k < (σ U).length + 1 + (σ U).length
          · let j := k - ((σ U).length + 1)
            have hj : j < (σ U).length := by omega
            let rhs := List.replicate (σ U).length true ++ false :: (σ U ++ σ W)
            have hleft : rhs[k]?.getD false = OracleCircuit.lookup (σ U) j := by
              dsimp only [rhs]
              rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
                show k - (σ U).length = j + 1 by omega, List.getElem?_cons_succ,
                List.getElem?_append_left hj]
              rfl
            change _ = rhs[k]?.getD false
            rw [hleft]
            apply Bool.eq_iff_iff.mpr
            simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
              decide_eq_true_eq]
            constructor
            · rintro (⟨j', hj', heq, hmem⟩ | ⟨j', _, heq, _⟩)
              · have hjj : j' = j := by omega
                rwa [← hjj]
              · omega
            · intro hmem
              exact Or.inl ⟨j, hj, by omega, hmem⟩
          · let j := k - ((σ U).length + (σ U).length + 1)
            have hj : j < (σ W).length := by omega
            let rhs := List.replicate (σ U).length true ++ false :: (σ U ++ σ W)
            have hright : rhs[k]?.getD false = OracleCircuit.lookup (σ W) j := by
              dsimp only [rhs]
              rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
                show k - (σ U).length = ((σ U).length + j) + 1 by omega, List.getElem?_cons_succ,
                List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
              rfl
            change _ = rhs[k]?.getD false
            rw [hright]
            apply Bool.eq_iff_iff.mpr
            simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
              decide_eq_true_eq]
            constructor
            · rintro (⟨j', hj', heq, _⟩ | ⟨j', hj', heq, hmem⟩)
              · omega
              · have hjj : j' = j := by omega
                rwa [← hjj]
            · intro hmem
              exact Or.inr ⟨j, hj, by omega, hmem⟩
    dsimp only [OracleCircuit.lookup] at hlookup
    rw [List.getElem?_eq_getElem (by rw [SigmaB0StrDef.eval_length]; dsimp only [pairWordStrDef,
      NumTerm.eval, NumTerm.evalLen]; exact hk1),
      List.getElem?_eq_getElem hk2, Option.getD_some, Option.getD_some] at hlookup
    exact hlookup

/-- Constant empty-word `Σ^B_0` string definition. -/
def emptyStrDef : SigmaB0StrDef where
  lenTerm := .zero
  bitVar := 0
  bitForm := .const false

@[simp] private theorem emptyStrDef_eval (ρ : Nat → Nat) (σ : Nat → Word) :
    emptyStrDef.eval ρ σ = [] := rfl

private def zeroAllNumVars : Nat → SigmaB0Form → SigmaB0Form
  | 0, φ => φ.substNum 0 .zero
  | n + 1, φ => (zeroAllNumVars n φ).substNum (n + 1) .zero

private theorem satSigmaB0_zeroAllNumVars :
    ∀ (n : Nat) (φ : SigmaB0Form) (ρ : Nat → Nat) (σ : Nat → Word),
      satSigmaB0 ρ σ (zeroAllNumVars n φ) =
        satSigmaB0 (fun y => if y ≤ n then 0 else ρ y) σ φ
  | 0, φ, ρ, σ => by
      dsimp only [zeroAllNumVars]
      rw [satSigmaB0_substNum]
      congr 1; funext y
      dsimp only [updateEnv, NumTerm.eval, NumTerm.evalLen]
      by_cases hy : y = 0 <;> simp [hy]
  | n + 1, φ, ρ, σ => by
      dsimp only [zeroAllNumVars]
      rw [satSigmaB0_substNum, satSigmaB0_zeroAllNumVars n φ]
      congr 1; funext y
      dsimp only [updateEnv, NumTerm.eval, NumTerm.evalLen]
      by_cases h1 : y = n + 1
      · subst h1; simp
      · by_cases h2 : y ≤ n
        · have h3 : y ≤ n + 1 := by omega
          simp [h2, h3]
        · have h3 : ¬ y ≤ n + 1 := by omega
          simp [h1, h2, h3]

private def clearHighStrVars : Nat → SigmaB0Form → SigmaB0Form
  | 0, φ => φ
  | 1, φ => φ
  | n + 2, φ => (clearHighStrVars (n + 1) φ).substStr (n + 2) emptyStrDef

private theorem satSigmaB0_clearHighStrVars :
    ∀ (n : Nat) (φ : SigmaB0Form) (ρ : Nat → Nat) (σ : Nat → Word),
      satSigmaB0 ρ σ (clearHighStrVars n φ) =
        satSigmaB0 ρ (fun U => if 2 ≤ U ∧ U ≤ n then [] else σ U) φ
  | 0, φ, ρ, σ => by
      dsimp only [clearHighStrVars]; congr 1; funext U
      have h : ¬ (2 ≤ U ∧ U ≤ 0) := by omega
      simp only [h, ↓reduceIte]
  | 1, φ, ρ, σ => by
      dsimp only [clearHighStrVars]; congr 1; funext U
      have h : ¬ (2 ≤ U ∧ U ≤ 1) := by omega
      simp only [h, ↓reduceIte]
  | n + 2, φ, ρ, σ => by
      dsimp only [clearHighStrVars]
      rw [satSigmaB0_substStr, satSigmaB0_clearHighStrVars (n + 1) φ]
      congr 1; funext U
      dsimp only [updateEnv, emptyStrDef_eval]
      by_cases h1 : U = n + 2
      · subst h1; simp
      · by_cases h2 : 2 ≤ U ∧ U ≤ n + 1
        · have h3 : 2 ≤ U ∧ U ≤ n + 2 := ⟨h2.1, by omega⟩
          simp [h2, h3]
        · have h3 : ¬ (2 ≤ U ∧ U ≤ n + 2) := by omega
          simp [h1, h2, h3]

/-- Close all number variables and string variables `≥ 2` in a `SigmaB0Form`, freezing them to `0`
and `[]` so satisfaction depends solely on `σ 0` and `σ 1`. -/
def closeSigmaB0To01 (φ : SigmaB0Form) : SigmaB0Form :=
  clearHighStrVars (sigmaB0MaxStrVar (zeroAllNumVars φ.maxVar φ)) (zeroAllNumVars φ.maxVar φ)

private theorem numTerm_evalLen_congr_var (ρ₁ ρ₂ L : Nat → Nat) :
    ∀ (t : NumTerm), (∀ y ≤ t.maxVar, ρ₁ y = ρ₂ y) →
      NumTerm.evalLen ρ₁ L t = NumTerm.evalLen ρ₂ L t
  | .var y, h => h y (Nat.le_refl y)
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add t₁ t₂, h => by
      dsimp only [NumTerm.evalLen]
      rw [numTerm_evalLen_congr_var ρ₁ ρ₂ L t₁ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
          numTerm_evalLen_congr_var ρ₁ ρ₂ L t₂ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))]
  | .mul t₁ t₂, h => by
      dsimp only [NumTerm.evalLen]
      rw [numTerm_evalLen_congr_var ρ₁ ρ₂ L t₁ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
          numTerm_evalLen_congr_var ρ₁ ρ₂ L t₂ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))]

private theorem satSigmaB0_congr_num_maxVar :
    ∀ (φ : SigmaB0Form) (ρ₁ ρ₂ : Nat → Nat) (σ : Nat → Word),
      (∀ y ≤ φ.maxVar, ρ₁ y = ρ₂ y) → satSigmaB0 ρ₁ σ φ = satSigmaB0 ρ₂ σ φ
  | .eq t₁ t₂, ρ₁, ρ₂, σ, h => by
      have h1 := numTerm_evalLen_congr_var ρ₁ ρ₂ (fun X => (σ X).length) t₁
        (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _)))
      have h2 := numTerm_evalLen_congr_var ρ₁ ρ₂ (fun X => (σ X).length) t₂
        (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))
      simp only [satSigmaB0, NumTerm.eval, h1, h2]
      exact congrArg (@decide _) (Subsingleton.elim _ _)
  | .le t₁ t₂, ρ₁, ρ₂, σ, h => by
      have h1 := numTerm_evalLen_congr_var ρ₁ ρ₂ (fun X => (σ X).length) t₁
        (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _)))
      have h2 := numTerm_evalLen_congr_var ρ₁ ρ₂ (fun X => (σ X).length) t₂
        (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))
      simp only [satSigmaB0, NumTerm.eval, h1, h2]
      exact congrArg (@decide _) (Subsingleton.elim _ _)
  | .lt t₁ t₂, ρ₁, ρ₂, σ, h => by
      have h1 := numTerm_evalLen_congr_var ρ₁ ρ₂ (fun X => (σ X).length) t₁
        (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _)))
      have h2 := numTerm_evalLen_congr_var ρ₁ ρ₂ (fun X => (σ X).length) t₂
        (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))
      simp only [satSigmaB0, NumTerm.eval, h1, h2]
      exact congrArg (@decide _) (Subsingleton.elim _ _)
  | .mem t X, ρ₁, ρ₂, σ, h => by
      dsimp only [satSigmaB0, NumTerm.eval]
      rw [numTerm_evalLen_congr_var ρ₁ ρ₂ _ t h]
  | .const _, _, _, _, _ => rfl
  | .neg ψ, ρ₁, ρ₂, σ, h => congrArg (!·) (satSigmaB0_congr_num_maxVar ψ ρ₁ ρ₂ σ h)
  | .and ψ₁ ψ₂, ρ₁, ρ₂, σ, h => by
      dsimp only [satSigmaB0]
      rw [satSigmaB0_congr_num_maxVar ψ₁ ρ₁ ρ₂ σ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
          satSigmaB0_congr_num_maxVar ψ₂ ρ₁ ρ₂ σ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))]
  | .or ψ₁ ψ₂, ρ₁, ρ₂, σ, h => by
      dsimp only [satSigmaB0]
      rw [satSigmaB0_congr_num_maxVar ψ₁ ρ₁ ρ₂ σ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
          satSigmaB0_congr_num_maxVar ψ₂ ρ₁ ρ₂ σ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))]
  | .bAll x b ψ, ρ₁, ρ₂, σ, h => by
      dsimp only [satSigmaB0, NumTerm.eval]
      rw [numTerm_evalLen_congr_var ρ₁ ρ₂ _ b
        (fun y hy => h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))]
      congr 1; funext k
      refine satSigmaB0_congr_num_maxVar ψ _ _ σ fun y hy => ?_
      by_cases hyx : y = x
      · subst hyx; simp [updateEnv]
      · simp only [updateEnv, hyx, ↓reduceIte]
        exact h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  | .bEx x b ψ, ρ₁, ρ₂, σ, h => by
      dsimp only [satSigmaB0, NumTerm.eval]
      rw [numTerm_evalLen_congr_var ρ₁ ρ₂ _ b
        (fun y hy => h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))]
      congr 1; funext k
      refine satSigmaB0_congr_num_maxVar ψ _ _ σ fun y hy => ?_
      by_cases hyx : y = x
      · subst hyx; simp [updateEnv]
      · simp only [updateEnv, hyx, ↓reduceIte]
        exact h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))

private theorem satSigmaB0_closeSigmaB0To01 (φ : SigmaB0Form) (ρ : Nat → Nat)
    (σ : Nat → Word) (y : Word) :
    satSigmaB0 ρ (updateEnv σ 1 y) (closeSigmaB0To01 φ) =
      satSigmaB0 (fun _ => 0) (updateEnv (singleStr (σ 0)) 1 y) φ := by
  dsimp only [closeSigmaB0To01]
  rw [satSigmaB0_clearHighStrVars]
  have hstr : satSigmaB0 ρ (fun U => if 2 ≤ U ∧ U ≤ sigmaB0MaxStrVar (zeroAllNumVars φ.maxVar φ)
      then [] else updateEnv σ 1 y U) (zeroAllNumVars φ.maxVar φ) =
      satSigmaB0 ρ (updateEnv (singleStr (σ 0)) 1 y) (zeroAllNumVars φ.maxVar φ) := by
    have hmap := satSigmaB0_mapStr id (updateEnv (singleStr (σ 0)) 1 y)
      (fun U => if 2 ≤ U ∧ U ≤ sigmaB0MaxStrVar (zeroAllNumVars φ.maxVar φ)
        then [] else updateEnv σ 1 y U)
      (zeroAllNumVars φ.maxVar φ) ρ (fun U hU => by
        dsimp only [id, updateEnv, singleStr]
        by_cases h1 : U = 1
        · subst h1; simp
        · by_cases h0 : U = 0
          · subst h0; simp
          · have h2 : 2 ≤ U := by omega
            simp [h1, h0, h2, hU])
    have hid : ∀ ψ : SigmaB0Form, sigmaB0MapStr id ψ = ψ := by
      intro ψ; induction ψ with
      | const _ => rfl
      | eq t₁ t₂ | le t₁ t₂ | lt t₁ t₂ =>
          have hnt : ∀ t : NumTerm, numTermMapStr id t = t := by
            intro t; induction t with
            | var _ | zero | one | len _ => rfl
            | add _ _ ih1 ih2 | mul _ _ ih1 ih2 => dsimp only [numTermMapStr]; rw [ih1, ih2]
          dsimp only [sigmaB0MapStr]; rw [hnt, hnt]
      | mem t _ =>
          have hnt : ∀ t : NumTerm, numTermMapStr id t = t := by
            intro t; induction t with
            | var _ | zero | one | len _ => rfl
            | add _ _ ih1 ih2 | mul _ _ ih1 ih2 => dsimp only [numTermMapStr]; rw [ih1, ih2]
          dsimp only [sigmaB0MapStr]; rw [hnt]; rfl
      | neg _ ih => dsimp only [sigmaB0MapStr]; rw [ih]
      | and _ _ ih1 ih2 | or _ _ ih1 ih2 => dsimp only [sigmaB0MapStr]; rw [ih1, ih2]
      | bAll _ b _ ih | bEx _ b _ ih =>
          have hnt : ∀ t : NumTerm, numTermMapStr id t = t := by
            intro t; induction t with
            | var _ | zero | one | len _ => rfl
            | add _ _ ih1 ih2 | mul _ _ ih1 ih2 => dsimp only [numTermMapStr]; rw [ih1, ih2]
          dsimp only [sigmaB0MapStr]; rw [hnt, ih]
    rwa [hid] at hmap
  rw [hstr, satSigmaB0_zeroAllNumVars]
  exact satSigmaB0_congr_num_maxVar φ _ _ _ (fun u hu => by simp [hu])

private theorem numTerm_evalLen_only0 (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (t : NumTerm), (∀ U, U ≠ 0 → t.hasStrVar U = false) →
      NumTerm.evalLen ρ (fun X => (σ X).length) t =
        NumTerm.evalLen ρ (fun X => (singleStr (σ 0) X).length) t
  | .var _, _ | .zero, _ | .one, _ => rfl
  | .len U, htS => by
      dsimp only [NumTerm.evalLen, singleStr]
      by_cases hU : U = 0
      · subst hU; simp
      · have hf := htS U hU; simp [NumTerm.hasStrVar] at hf
  | .add t₁ t₂, htS => by
      dsimp only [NumTerm.evalLen]
      rw [numTerm_evalLen_only0 ρ σ t₁ (fun U hU => by
            have := htS U hU; simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at this; exact this.1),
          numTerm_evalLen_only0 ρ σ t₂ (fun U hU => by
            have := htS U hU; simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at this; exact this.2)]
  | .mul t₁ t₂, htS => by
      dsimp only [NumTerm.evalLen]
      rw [numTerm_evalLen_only0 ρ σ t₁ (fun U hU => by
            have := htS U hU; simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at this; exact this.1),
          numTerm_evalLen_only0 ρ σ t₂ (fun U hU => by
            have := htS U hU; simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at this; exact this.2)]

private theorem numTerm_eval_zero_only0 (t : NumTerm) (ht0 : t.maxVar = 0)
    (htS : ∀ U, U ≠ 0 → t.hasStrVar U = false) (ρ : Nat → Nat) (σ : Nat → Word) :
    (t.substNum 0 .zero).eval ρ σ = t.eval (fun _ => 0) (singleStr (σ 0)) := by
  dsimp only [NumTerm.eval]
  rw [NumTerm.evalLen_substNum]
  have h1 : NumTerm.evalLen (updateEnv ρ 0 (NumTerm.evalLen ρ (fun X => (σ X).length) .zero))
      (fun X => (σ X).length) t =
      NumTerm.evalLen (fun _ => 0) (fun X => (σ X).length) t :=
    numTerm_evalLen_congr_var _ _ _ t (fun y hy => by
      have hy0 : y = 0 := by omega
      subst hy0; simp [updateEnv, NumTerm.evalLen])
  rw [h1]
  exact numTerm_evalLen_only0 (fun _ => 0) σ t htS

/-- Every `InBM_P` language is definable by BOTH a `Σ^B_1` formula and a `Π^B_1` formula whose
truth depends solely on `σ 0` (independent of `ρ` and all `σ U` for `U ≥ 1`). -/
theorem inBM_P_to_sigmaB1_and_piB1 {R : Word → Bool} (hR : InBM_P R) :
    (∃ φS : SOFormula, IsSigmaB 1 φS = true ∧
      ∀ (ρ : Nat → Nat) (σ : Nat → Word), satSO ρ σ φS ↔ R (σ 0) = true) ∧
    (∃ φP : SOFormula, IsPiB 1 φP = true ∧
      ∀ (ρ : Nat → Nat) (σ : Nat → Word), satSO ρ σ φP ↔ R (σ 0) = true) := by
  obtain ⟨lenT, outT, φ, hLm, hLs, hOm, hOs, ⟨π⟩, hspec⟩ := bm_decider_definable_in_v1 hR
  let lenT0 := lenT.substNum 0 .zero
  let outT0 := outT.substNum 0 .zero
  let φ0 := closeSigmaB0To01 φ
  have hex : ∀ x : Word, ∃ y : Word, y.length = lenT.eval (fun _ => 0) (singleStr x) ∧
      satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 y) φ = true := by
    intro x
    have hs := secondOrderProof_sound π (fun _ => 0) (singleStr x)
      (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
    rcases hs with ⟨δ, hδ, hsat⟩
    rcases List.mem_singleton.mp hδ with rfl
    exact hsat
  refine ⟨⟨.exStr 1 lenT0 (.s0 (.and φ0 (.mem outT0 1))), rfl, fun ρ σ => ?_⟩,
    ⟨.allStr 1 lenT0 (.imp (.s0 φ0) (.s0 (.mem outT0 1))), rfl, fun ρ σ => ?_⟩⟩
  · dsimp only [satSO, satSigmaB0, lenT0, outT0, φ0]
    simp only [Bool.and_eq_true, numTerm_eval_zero_only0 lenT hLm hLs,
      numTerm_eval_zero_only0 outT hOm hOs, satSigmaB0_closeSigmaB0To01]
    constructor
    · rintro ⟨y, hylen, hφy, hmem⟩
      rw [updateEnv_same, updateEnv_ne _ _ (by omega : (0 : Nat) ≠ 1)] at hmem
      have hout := hspec (σ 0) y hylen hφy
      rwa [← hout]
    · intro hRx
      obtain ⟨y, hylen, hφy⟩ := hex (σ 0)
      refine ⟨y, hylen, hφy, ?_⟩
      rw [updateEnv_same, updateEnv_ne _ _ (by omega : (0 : Nat) ≠ 1), hspec (σ 0) y hylen hφy]
      exact hRx
  · dsimp only [satSO, satSigmaB0, lenT0, outT0, φ0]
    simp only [numTerm_eval_zero_only0 lenT hLm hLs, numTerm_eval_zero_only0 outT hOm hOs,
      satSigmaB0_closeSigmaB0To01]
    constructor
    · intro hall
      obtain ⟨y, hylen, hφy⟩ := hex (σ 0)
      have hmem := hall y hylen hφy
      rw [updateEnv_same, updateEnv_ne _ _ (by omega : (0 : Nat) ≠ 1)] at hmem
      rwa [← hspec (σ 0) y hylen hφy]
    · intro hRx y hylen hφy
      rw [updateEnv_same, updateEnv_ne _ _ (by omega : (0 : Nat) ≠ 1), hspec (σ 0) y hylen hφy]
      exact hRx

/-- Polynomial length bound term `(|0| + 2) ^ d` in `NumTerm`. -/
def numPowPlusTwo0 : Nat → NumTerm
  | 0 => .one
  | d + 1 => .mul (numPowPlusTwo0 d) (.add (.len 0) (.add .one .one))

@[simp] private theorem numPowPlusTwo0_eval (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ d : Nat, (numPowPlusTwo0 d).eval ρ σ = ((σ 0).length + 2) ^ d
  | 0 => rfl
  | d + 1 => by
      dsimp only [numPowPlusTwo0, NumTerm.eval, NumTerm.evalLen]
      rw [show NumTerm.evalLen ρ (fun X => (σ X).length) (numPowPlusTwo0 d) =
            ((σ 0).length + 2) ^ d from numPowPlusTwo0_eval ρ σ d, Nat.pow_succ]

private theorem altQuantSat_to_soFormula :
    ∀ (k : Nat) (pol : Bool) (degs : Fin (k + 1) → Nat) {R : Word → Bool},
      InBM_P R →
      ∃ φ : SOFormula,
        (if pol then IsSigmaB (k + 1) φ = true else IsPiB (k + 1) φ = true) ∧
        ∀ (ρ : Nat → Nat) (σ : Nat → Word), satSO ρ σ φ ↔ altQuantSat pol (k + 1) degs R (σ 0)
  | 0, pol, degs, R, hR => by
      obtain ⟨⟨φS, hφS, hspecS⟩, ⟨φP, hφP, hspecP⟩⟩ := inBM_P_to_sigmaB1_and_piB1 hR
      cases pol with
      | true =>
          let ψ : SOFormula :=
            .bEx 0 (.add (numPowPlusTwo0 (degs 0)) .one)
              (.exStr 1 (.var 0) (φS.substStr 0 (pairWordStrDef 0 1)))
          refine ⟨ψ, ?_, fun ρ σ => ?_⟩
          · dsimp only [ψ]
            simp only [↓reduceIte, isSigmaB_succ_bEx, isSigmaB_succ_exStr, isSigmaB_substStr, hφS]
          · dsimp only [ψ, satSO, altQuantSat]
            simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
            have hpow := numPowPlusTwo0_eval ρ σ (degs 0)
            dsimp only [NumTerm.eval] at hpow
            rw [hpow]
            constructor
            · rintro ⟨m, hm, w, hw, hsat⟩
              rw [satSO_substStr, pairWordStrDef_eval, updateEnv_ne _ _ (by omega : (0 : Nat) ≠ 1),
                updateEnv_same] at hsat
              have hRw := (hspecS _ _).mp hsat
              rw [updateEnv_same] at hRw
              exact ⟨w, by omega, hRw⟩
            · rintro ⟨w, hw, hRw⟩
              refine ⟨w.length, by omega, w, rfl, ?_⟩
              rw [satSO_substStr, pairWordStrDef_eval, updateEnv_ne _ _ (by omega : (0 : Nat) ≠ 1),
                updateEnv_same, hspecS, updateEnv_same]
              exact hRw
      | false =>
          let ψ : SOFormula :=
            .bAll 0 (.add (numPowPlusTwo0 (degs 0)) .one)
              (.allStr 1 (.var 0) (φP.substStr 0 (pairWordStrDef 0 1)))
          refine ⟨ψ, ?_, fun ρ σ => ?_⟩
          · dsimp only [ψ]
            simp only [Bool.false_eq_true, ↓reduceIte, isPiB_succ_bAll, isPiB_succ_allStr,
              isPiB_substStr, hφP]
          · dsimp only [ψ, satSO, altQuantSat]
            simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
            have hpow := numPowPlusTwo0_eval ρ σ (degs 0)
            dsimp only [NumTerm.eval] at hpow
            rw [hpow]
            constructor
            · intro hall w hw
              have hsat := hall w.length (by omega) w rfl
              rw [satSO_substStr, pairWordStrDef_eval, updateEnv_ne _ _ (by omega : (0 : Nat) ≠ 1),
                updateEnv_same, hspecP, updateEnv_same] at hsat
              exact hsat
            · intro hall m hm w hw
              rw [satSO_substStr, pairWordStrDef_eval, updateEnv_ne _ _ (by omega : (0 : Nat) ≠ 1),
                updateEnv_same, hspecP, updateEnv_same]
              exact hall w (by omega)
  | k + 1, pol, degs, R, hR => by
      obtain ⟨φ, hrank, hspec⟩ := altQuantSat_to_soFormula k (!pol) (fun j => degs j.succ) hR
      cases pol with
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrank
          let ψ : SOFormula :=
            .bEx 0 (.add (numPowPlusTwo0 (degs 0)) .one)
              (.exStr 1 (.var 0) (φ.substStr 0 (pairWordStrDef 0 1)))
          refine ⟨ψ, ?_, fun ρ σ => ?_⟩
          · simp only [↓reduceIte, ψ, isSigmaB_succ_bEx, isSigmaB_succ_exStr, isSigmaB_substStr]
            exact isPiB_to_isSigmaB_succ hrank
          · dsimp only [ψ, satSO, altQuantSat]
            simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
            have hpow := numPowPlusTwo0_eval ρ σ (degs 0)
            dsimp only [NumTerm.eval] at hpow
            rw [hpow]
            constructor
            · rintro ⟨m, hm, w, hw, hsat⟩
              rw [satSO_substStr, pairWordStrDef_eval, updateEnv_ne _ _ (by omega : (0 : Nat) ≠ 1),
                updateEnv_same, hspec, updateEnv_same] at hsat
              exact ⟨w, by omega, hsat⟩
            · rintro ⟨w, hw, hsat⟩
              refine ⟨w.length, by omega, w, rfl, ?_⟩
              rw [satSO_substStr, pairWordStrDef_eval, updateEnv_ne _ _ (by omega : (0 : Nat) ≠ 1),
                updateEnv_same, hspec, updateEnv_same]
              exact hsat
      | false =>
          simp only [Bool.not_false, ↓reduceIte] at hrank
          let ψ : SOFormula :=
            .bAll 0 (.add (numPowPlusTwo0 (degs 0)) .one)
              (.allStr 1 (.var 0) (φ.substStr 0 (pairWordStrDef 0 1)))
          refine ⟨ψ, ?_, fun ρ σ => ?_⟩
          · simp only [Bool.false_eq_true, ↓reduceIte, ψ, isPiB_succ_bAll, isPiB_succ_allStr,
              isPiB_substStr]
            exact isSigmaB_to_isPiB_succ hrank
          · dsimp only [ψ, satSO, altQuantSat]
            simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
            have hpow := numPowPlusTwo0_eval ρ σ (degs 0)
            dsimp only [NumTerm.eval] at hpow
            rw [hpow]
            constructor
            · intro hall w hw
              have hsat := hall w.length (by omega) w rfl
              rw [satSO_substStr, pairWordStrDef_eval, updateEnv_ne _ _ (by omega : (0 : Nat) ≠ 1),
                updateEnv_same, hspec, updateEnv_same] at hsat
              exact hsat
            · intro hall m hm w hw
              rw [satSO_substStr, pairWordStrDef_eval, updateEnv_ne _ _ (by omega : (0 : Nat) ≠ 1),
                updateEnv_same, hspec, updateEnv_same]
              exact hall w (by omega)

/-- **Exact `Σ^B_i ↔ Σ^p_i` Definability (`sigmaBi_iff_inBM_SigmaP`, `i ≥ 1`):**
For every `i ≥ 1`, a binary language `L : Word → Bool` is `Σ^B_i`-definable in second-order bounded
arithmetic if and only if `L` lies in `Σ^p_i` on clocked `BinaryMachine`s (Stockmeyer 1976,
Wrathall 1976, Buss 1986, Cook–Nguyen 2010 Ch. IV & IX). -/
theorem sigmaBi_iff_inBM_SigmaP {i : Nat} (hi : 1 ≤ i) (L : Word → Bool) :
    SigmaBiDefinable i L ↔ InBM_SigmaP i L := by
  constructor
  · rintro ⟨φ, hφ, hspec⟩
    have hρ : ∀ y, CorePolyTimeFn (fun _ : Word => List.replicate ((fun _ : Nat => 0) y) true) :=
      fun _ => core_const []
    have hσ : ∀ U, CorePolyTimeFn (fun x : Word => singleStr x U) := fun U => by
      by_cases hU : U = 0
      · subst hU; exact core_id.of_eq fun x => by simp [singleStr]
      · exact (core_const []).of_eq fun x => by simp [singleStr, hU]
    have hS := (soFormula_eval_inBM_Alt i φ hρ hσ).1 hφ
    have heq : (fun x => evalSOBool (fun _ => 0) (singleStr x) φ) = L :=
      funext fun x => Bool.eq_iff_iff.mpr
        ((evalSOBool_iff_satSO φ (fun _ => 0) (singleStr x)).trans (hspec x).symm)
    rwa [heq] at hS
  · intro hS
    cases i with
    | zero => omega
    | succ k =>
        rcases hS with ⟨degs, R, hR, hspec⟩
        obtain ⟨φ, hφ, hsat⟩ := altQuantSat_to_soFormula k true degs hR
        refine ⟨φ, hφ, fun x => ?_⟩
        rw [hsat (fun _ => 0) (singleStr x), singleStr]
        simpa using hspec x

/-- **Exact `Π^B_i ↔ Π^p_i` Definability (`piBi_iff_inBM_PiP`, `i ≥ 1`):**
For every `i ≥ 1`, a binary language `L : Word → Bool` is `Π^B_i`-definable in second-order bounded
arithmetic if and only if `L` lies in `Π^p_i` on clocked `BinaryMachine`s. -/
theorem piBi_iff_inBM_PiP {i : Nat} (hi : 1 ≤ i) (L : Word → Bool) :
    PiBiDefinable i L ↔ InBM_PiP i L := by
  constructor
  · rintro ⟨φ, hφ, hspec⟩
    have hρ : ∀ y, CorePolyTimeFn (fun _ : Word => List.replicate ((fun _ : Nat => 0) y) true) :=
      fun _ => core_const []
    have hσ : ∀ U, CorePolyTimeFn (fun x : Word => singleStr x U) := fun U => by
      by_cases hU : U = 0
      · subst hU; exact core_id.of_eq fun x => by simp [singleStr]
      · exact (core_const []).of_eq fun x => by simp [singleStr, hU]
    have hP := (soFormula_eval_inBM_Alt i φ hρ hσ).2 hφ
    have heq : (fun x => evalSOBool (fun _ => 0) (singleStr x) φ) = L :=
      funext fun x => Bool.eq_iff_iff.mpr
        ((evalSOBool_iff_satSO φ (fun _ => 0) (singleStr x)).trans (hspec x).symm)
    rwa [heq] at hP
  · intro hP
    cases i with
    | zero => omega
    | succ k =>
        rcases hP with ⟨degs, R, hR, hspec⟩
        obtain ⟨φ, hφ, hsat⟩ := altQuantSat_to_soFormula k false degs hR
        refine ⟨φ, hφ, fun x => ?_⟩
        rw [hsat (fun _ => 0) (singleStr x), singleStr]
        simpa using hspec x

/-- **Exact `SOFormula ↔ PH` Characterization (`soDefinable_iff_inBM_PH`):**
A binary language `L : Word → Bool` is definable by a bounded second-order formula (`SOFormula`) if
and only if `L` lies in the Polynomial Hierarchy `PH = ⋃_i Σ^p_i` on clocked `BinaryMachine`s. -/
theorem soDefinable_iff_inBM_PH (L : Word → Bool) :
    SODefinable L ↔ InBM_PH L := by
  constructor
  · rintro ⟨φ, hspec⟩
    let k := max 1 φ.maxRank
    have hφ : IsSigmaB k φ = true := isSigmaB_mono (Nat.le_max_right 1 φ.maxRank) φ (isSigmaB_maxRank φ)
    exact ⟨k, (sigmaBi_iff_inBM_SigmaP (Nat.le_max_left 1 φ.maxRank) L).mp ⟨φ, hφ, hspec⟩⟩
  · rintro ⟨i, hS⟩
    have hS1 : InBM_SigmaP (max 1 i) L := inBM_SigmaP_mono (Nat.le_max_right 1 i) hS
    obtain ⟨φ, _, hspec⟩ := (sigmaBi_iff_inBM_SigmaP (Nat.le_max_left 1 i) L).mpr hS1
    exact ⟨φ, hspec⟩

end PNP.SecondOrderPHHierarchy

