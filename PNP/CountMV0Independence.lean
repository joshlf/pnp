/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AC0ModPFregeCountingCore

/-!
# Two-Sorted `V⁰` Encoding of `Count_m` & Unconditional Independence `V⁰ ⊬ Count_m`

This module formalizes the two-sorted bounded-arithmetic independence theorem for the Modular
Counting Principles `Count_m` (`m ≥ 2`, Paris–Wilkie 1985; Ajtai 1994; Beame–Impagliazzo–
Krajíček–Pitassi–Pudlák *FOCS* 1994 / *Proc. LMS* 1996):

1. **Closed Two-Sorted `Σ^B_0` Encoding (`countSigmaB0Form m`):**
   - Encodes base-`(m * k + 1)` sorted `m`-hyperedges in binary word `X₀` via injective polynomial
     tuple codes `tupleCodeTerm` (`< (m * k + 1)^m`) and proves that `countSigmaB0Form m` holds in
     every finite model (`countSigmaB0Form_true_standard`).
2. **Unconditional Independence `V⁰ ⊬ Count_m` (`v0_cannot_prove_count_m`):**
   - Compiles any putative `V⁰Proof [] [countSigmaB0Form m]` via Paris–Wilkie translation,
     substitutes `countCodeSubst m B` into empty-CNF derivations, constructs polynomial-size
     `AC⁰`-Frege derivations of the coverage and disjointness clauses over `countCompleteCNF m B`,
     and derives a contradiction against `countCompleteCNF_ac0Frege_superpoly_lower_bound`.

## Attribution

Constructively builds on published modules `PNP.AC0ModPFregeCountingCore`,
`PNP.ParisWilkieAC0FregeIndependence`, `PNP.AC0FregeTseitinCore`, and
`PNP.ModularCountingPrinciplesCore`.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CountMV0Independence

open scoped BigOperators
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (cnfSize cnfSize_le PSimulates)
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.AC0FregeTseitinCore
open PNP.AC0FregePHPLowerBound (natRoot natRoot_ge_of_pow_le natRoot_pow_le)
open PNP.ParisWilkieAC0FregeIndependence
open PNP.ModularBoundedArith
open PNP.ModularFregeCore
open PNP.ModularFregeRefutations
open PNP.ModularFregeHierarchy
open PNP.AlgebraicProofCore
open PNP.ModularCountingPrinciplesCore
open PNP.BIKPPNullstellensatzDesignCore
open PNP.BIKPPNullstellensatzDesignLB
open PNP.AC0ModPFregeCountingCore

/-! ### Part 2B: Two-Sorted `V⁰` Encoding `countSigmaB0Form m` & Unconditional Independence `V⁰ ⊬ Count_m` -/

private def countBoundTerm (m : Nat) : NumTerm :=
  .add (.mul (.var 0) (numConst m)) .one

private theorem countBoundTerm_evalLen (m k : Nat) (L : Nat → Nat) :
    (countBoundTerm m).evalLen (updateEnv (fun _ => 0) 0 k) L = k * m + 1 := by
  simp [countBoundTerm, NumTerm.evalLen, numConst_evalLen]

private def tupleCodeTerm (B : NumTerm) : List NumTerm → NumTerm
  | [] => .zero
  | t :: ts => .add t (.mul B (tupleCodeTerm B ts))

private def evalTupleCode (B : Nat) : List Nat → Nat
  | [] => 0
  | v :: vs => v + B * evalTupleCode B vs

private theorem tupleCodeTerm_evalLen (B : NumTerm) (ts : List NumTerm) (ρ L : Nat → Nat) :
    (tupleCodeTerm B ts).evalLen ρ L = evalTupleCode (B.evalLen ρ L) (ts.map (NumTerm.evalLen ρ L)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [tupleCodeTerm, evalTupleCode, NumTerm.evalLen, ih]

private theorem evalTupleCode_lt (B : Nat) :
    ∀ ls : List Nat, (∀ v ∈ ls, v < B) → evalTupleCode B ls < B ^ ls.length
  | [], _ => by simp [evalTupleCode]
  | v :: vs, hv => by
      have hv0 := hv v List.mem_cons_self
      have hvs := evalTupleCode_lt B vs (fun u hu => hv u (List.mem_cons_of_mem _ hu))
      dsimp only [evalTupleCode, List.length_cons]
      rw [Nat.pow_succ']
      have : v + B * evalTupleCode B vs + 1 ≤ B + B * evalTupleCode B vs := by omega
      nlinarith

private theorem evalTupleCode_inj (B : Nat) :
    ∀ {l₁ l₂ : List Nat}, l₁.length = l₂.length →
      (∀ v ∈ l₁, v < B) → (∀ v ∈ l₂, v < B) →
      evalTupleCode B l₁ = evalTupleCode B l₂ → l₁ = l₂
  | [], [], _, _, _, _ => rfl
  | v₁ :: t₁, v₂ :: t₂, hlen, h1, h2, heq => by
      simp only [evalTupleCode] at heq
      have hv1 := h1 v₁ List.mem_cons_self
      have hv2 := h2 v₂ List.mem_cons_self
      have hv_eq : v₁ = v₂ := by
        have hmod : (v₁ + B * evalTupleCode B t₁) % B = (v₂ + B * evalTupleCode B t₂) % B :=
          congrArg (· % B) heq
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hv1, Nat.mod_eq_of_lt hv2] at hmod
        exact hmod
      subst hv_eq
      have ht_eq : evalTupleCode B t₁ = evalTupleCode B t₂ := by
        have hBpos : 0 < B := by omega
        have hmul : B * evalTupleCode B t₁ = B * evalTupleCode B t₂ := by omega
        exact Nat.eq_of_mul_eq_mul_left hBpos hmul
      congr 1
      exact evalTupleCode_inj B (by simpa using hlen)
        (fun u hu => h1 u (List.mem_cons_of_mem _ hu))
        (fun u hu => h2 u (List.mem_cons_of_mem _ hu)) ht_eq

private def isSortedForm : List NumTerm → SigmaB0Form
  | [] => .const true
  | [_] => .const true
  | a :: b :: ts => .and (.lt a b) (isSortedForm (b :: ts))

private theorem satSigmaB0_isSortedForm (ts : List NumTerm) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ (isSortedForm ts) = decide ((ts.map (NumTerm.eval ρ σ)).Pairwise (· < ·)) := by
  induction ts with
  | nil => simp [isSortedForm, satSigmaB0]
  | cons a ts ih =>
      cases ts with
      | nil => simp [isSortedForm, satSigmaB0]
      | cons b rest =>
          dsimp only [isSortedForm, satSigmaB0, List.map_cons]
          rw [ih, ← Bool.decide_and]
          congr 1; apply propext
          rw [List.map_cons, List.map_cons]
          constructor
          · rintro ⟨hlt, hpw⟩
            refine List.pairwise_cons.mpr ⟨?_, hpw⟩
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hlt
            · exact lt_trans hlt ((List.pairwise_cons.mp hpw).1 x hx)
          · intro h
            rcases List.pairwise_cons.mp h with ⟨hall, hpw⟩
            exact ⟨hall _ List.mem_cons_self, hpw⟩

private def tupleContainsForm (v : NumTerm) : List NumTerm → SigmaB0Form
  | [] => .const false
  | u :: us => .or (.eq v u) (tupleContainsForm v us)

private theorem satSigmaB0_tupleContainsForm (v : NumTerm) (us : List NumTerm)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ (tupleContainsForm v us) =
      decide (v.eval ρ σ ∈ us.map (NumTerm.eval ρ σ)) := by
  induction us with
  | nil => simp [tupleContainsForm, satSigmaB0]
  | cons u us ih =>
      dsimp only [tupleContainsForm, satSigmaB0, List.map_cons]
      rw [ih]
      by_cases h : v.eval ρ σ = u.eval ρ σ <;> simp [h]

private def tuplesShareForm : List NumTerm → List NumTerm → SigmaB0Form
  | [], _ => .const false
  | u :: us, ws => .or (tupleContainsForm u ws) (tuplesShareForm us ws)

private theorem satSigmaB0_tuplesShareForm (us ws : List NumTerm) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ (tuplesShareForm us ws) =
      decide (∃ x ∈ us.map (NumTerm.eval ρ σ), x ∈ ws.map (NumTerm.eval ρ σ)) := by
  induction us with
  | nil => simp [tuplesShareForm, satSigmaB0]
  | cons u us ih =>
      dsimp only [tuplesShareForm, satSigmaB0, List.map_cons]
      rw [satSigmaB0_tupleContainsForm, ih, ← Bool.decide_or]
      congr 1; apply propext
      constructor
      · rintro (h | ⟨x, hx, hw⟩)
        · exact ⟨u.eval ρ σ, List.mem_cons_self, h⟩
        · exact ⟨x, List.mem_cons_of_mem _ hx, hw⟩
      · rintro ⟨x, hx, hw⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl hw
        · exact Or.inr ⟨x, hx, hw⟩

private def tuplesNeqForm : List NumTerm → List NumTerm → SigmaB0Form
  | [], _ | _, [] => .const false
  | u :: us, w :: ws => .or (.neg (.eq u w)) (tuplesNeqForm us ws)

private theorem satSigmaB0_tuplesNeqForm :
    ∀ (us ws : List NumTerm) (ρ : Nat → Nat) (σ : Nat → Word),
      us.length = ws.length →
      satSigmaB0 ρ σ (tuplesNeqForm us ws) =
        decide (us.map (NumTerm.eval ρ σ) ≠ ws.map (NumTerm.eval ρ σ))
  | [], [], _, _, _ => by simp [tuplesNeqForm, satSigmaB0]
  | u :: us, w :: ws, ρ, σ, hlen => by
      dsimp only [tuplesNeqForm, satSigmaB0, List.map_cons]
      rw [satSigmaB0_tuplesNeqForm us ws ρ σ (by simpa using hlen)]
      by_cases h : u.eval ρ σ = w.eval ρ σ <;> simp [h]

private def bAllVars (xs : List Nat) (b : NumTerm) (φ : SigmaB0Form) : SigmaB0Form :=
  xs.foldr (fun x acc => .bAll x b acc) φ

private def bExVars (xs : List Nat) (b : NumTerm) (φ : SigmaB0Form) : SigmaB0Form :=
  xs.foldr (fun x acc => .bEx x b acc) φ

private def assignList (ρ : Nat → Nat) : List (Nat × Nat) → Nat → Nat
  | [] => ρ
  | (x, v) :: rest => assignList (updateEnv ρ x v) rest

private theorem satSigmaB0_bAllVars (xs : List Nat) (b : NumTerm) (φ : SigmaB0Form)
    (hb : ∀ x ∈ xs, b.maxVar < x) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ (bAllVars xs b φ) = true ↔
      ∀ vs : List Nat, vs.length = xs.length → (∀ v ∈ vs, v < b.eval ρ σ) →
        satSigmaB0 (assignList ρ (xs.zip vs)) σ φ = true := by
  induction xs generalizing ρ with
  | nil =>
      simp only [bAllVars, List.foldr_nil, List.length_nil, List.length_eq_zero_iff]
      constructor
      · intro h vs hvs _; subst hvs; simpa [assignList] using h
      · intro h; exact h [] rfl (fun _ h0 => by cases h0)
  | cons x xs ih =>
      dsimp only [bAllVars, List.foldr_cons, satSigmaB0]
      rw [List.all_eq_true]
      constructor
      · intro hall vs hlen hbd
        cases vs with
        | nil => simp at hlen
        | cons v vs' =>
            have hv := hbd v List.mem_cons_self
            have h1 := hall v (List.mem_range.mpr hv)
            have ih' := (ih (fun y hy => hb y (List.mem_cons_of_mem _ hy)) (updateEnv ρ x v)).mp h1
            have hb_eq : b.eval (updateEnv ρ x v) σ = b.eval ρ σ := by
              dsimp only [NumTerm.eval]
              exact evalLen_update_above b ρ _ x v (hb x List.mem_cons_self)
            have hres := ih' vs' (by simpa using hlen)
              (fun u hu => by rw [hb_eq]; exact hbd u (List.mem_cons_of_mem _ hu))
            simpa [assignList] using hres
      · intro hall v hv
        have hv_lt := List.mem_range.mp hv
        refine (ih (fun y hy => hb y (List.mem_cons_of_mem _ hy)) (updateEnv ρ x v)).mpr ?_
        intro vs hlen hbd
        have hb_eq : b.eval (updateEnv ρ x v) σ = b.eval ρ σ := by
          dsimp only [NumTerm.eval]
          exact evalLen_update_above b ρ _ x v (hb x List.mem_cons_self)
        have hres := hall (v :: vs) (by simp [hlen]) (fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hv_lt
          · rw [← hb_eq]; exact hbd u hu')
        simpa [assignList] using hres

private theorem satSigmaB0_bExVars (xs : List Nat) (b : NumTerm) (φ : SigmaB0Form)
    (hb : ∀ x ∈ xs, b.maxVar < x) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ (bExVars xs b φ) = true ↔
      ∃ vs : List Nat, vs.length = xs.length ∧ (∀ v ∈ vs, v < b.eval ρ σ) ∧
        satSigmaB0 (assignList ρ (xs.zip vs)) σ φ = true := by
  induction xs generalizing ρ with
  | nil =>
      simp only [bExVars, List.foldr_nil, List.length_nil, List.length_eq_zero_iff]
      constructor
      · intro h; exact ⟨[], rfl, (fun _ h0 => by cases h0), h⟩
      · rintro ⟨vs, hvs, _, h⟩; subst hvs; simpa [assignList] using h
  | cons x xs ih =>
      dsimp only [bExVars, List.foldr_cons, satSigmaB0]
      rw [List.any_eq_true]
      constructor
      · rintro ⟨v, hv, h1⟩
        have hv_lt := List.mem_range.mp hv
        have hb_eq : b.eval (updateEnv ρ x v) σ = b.eval ρ σ := by
          dsimp only [NumTerm.eval]
          exact evalLen_update_above b ρ _ x v (hb x List.mem_cons_self)
        obtain ⟨vs, hlen, hbd, hsat⟩ :=
          (ih (fun y hy => hb y (List.mem_cons_of_mem _ hy)) (updateEnv ρ x v)).mp h1
        refine ⟨v :: vs, by simp [hlen], ?_, by simpa [assignList] using hsat⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hv_lt
        · rw [← hb_eq]; exact hbd u hu'
      · rintro ⟨vs, hlen, hbd, hsat⟩
        cases vs with
        | nil => simp at hlen
        | cons v vs' =>
            have hv := hbd v List.mem_cons_self
            refine ⟨v, List.mem_range.mpr hv, ?_⟩
            have hb_eq : b.eval (updateEnv ρ x v) σ = b.eval ρ σ := by
              dsimp only [NumTerm.eval]
              exact evalLen_update_above b ρ _ x v (hb x List.mem_cons_self)
            refine (ih (fun y hy => hb y (List.mem_cons_of_mem _ hy)) (updateEnv ρ x v)).mpr ?_
            exact ⟨vs', by simpa using hlen,
              (fun u hu => by rw [hb_eq]; exact hbd u (List.mem_cons_of_mem _ hu)),
              by simpa [assignList] using hsat⟩

private def uVars (m : Nat) : List Nat := (List.range m).map (· + 1)
private def wVars (m : Nat) : List Nat := (List.range m).map (· + m + 1)

private def countCovMatrix (m : Nat) : SigmaB0Form :=
  let B := countBoundTerm m
  let us := (uVars m).map .var
  .and (isSortedForm us) (.and (tupleContainsForm (.var (2 * m + 1)) us) (.mem (tupleCodeTerm B us) 0))

private def countCovForm (m : Nat) : SigmaB0Form :=
  .bAll (2 * m + 1) (countBoundTerm m) (bExVars (uVars m) (countBoundTerm m) (countCovMatrix m))

private def countDisjMatrix (m : Nat) : SigmaB0Form :=
  let B := countBoundTerm m
  let us := (uVars m).map .var
  let ws := (wVars m).map .var
  .or (.neg (isSortedForm us))
    (.or (.neg (isSortedForm ws))
      (.or (.neg (tuplesShareForm us ws))
        (.or (.neg (tuplesNeqForm us ws))
          (.or (.neg (.mem (tupleCodeTerm B us) 0))
            (.neg (.mem (tupleCodeTerm B ws) 0))))))

private def countDisjForm (m : Nat) : SigmaB0Form :=
  bAllVars (uVars m) (countBoundTerm m) (bAllVars (wVars m) (countBoundTerm m) (countDisjMatrix m))

/-- Closed two-sorted `Σ^B_0` sentence encoding the modular counting principle `Count_m`
(`countSigmaB0Form m`): for every `k < |X₀|`, `X₀` cannot encode a `Count_m^{m*k+1}` solution
over base-`(m*k+1)` sorted `m`-hyperedges. -/
def countSigmaB0Form (m : Nat) : SigmaB0Form :=
  .bAll 0 (.len 0) (.neg (.and (countCovForm m) (countDisjForm m)))

private theorem assignList_eval_var_left {ρ : Nat → Nat} {xs vs : List Nat}
    (hnd : xs.Nodup) (hlen : xs.length = vs.length) (x : Nat) (hx : x ∉ xs) :
    assignList ρ (xs.zip vs) x = ρ x := by
  induction xs generalizing ρ vs with
  | nil => simp [assignList]
  | cons a as ih =>
      cases vs with
      | nil => simp at hlen
      | cons v vs' =>
          rw [List.nodup_cons] at hnd
          simp only [List.mem_cons, not_or] at hx
          dsimp only [List.zip_cons_cons, assignList]
          rw [ih hnd.2 (by simpa using hlen) hx.2, updateEnv_ne _ _ hx.1]

private theorem assignList_map_var (ρ : Nat → Nat) :
    ∀ {xs vs : List Nat}, xs.Nodup → xs.length = vs.length →
      (xs.map fun x => assignList ρ (xs.zip vs) x) = vs
  | [], [], _, _ => rfl
  | x :: xs, v :: vs, hnd, hlen => by
      rw [List.nodup_cons] at hnd
      simp only [List.zip_cons_cons, assignList, List.map_cons]
      congr 1
      · rw [assignList_eval_var_left hnd.2 (by simpa using hlen) x hnd.1, updateEnv_same]
      · exact assignList_map_var (updateEnv ρ x v) hnd.2 (by simpa using hlen)

private theorem uVars_nodup (m : Nat) : (uVars m).Nodup := by
  dsimp only [uVars]
  exact List.nodup_range.map (fun a b h => by omega)

private theorem wVars_nodup (m : Nat) : (wVars m).Nodup := by
  dsimp only [wVars]
  exact List.nodup_range.map (fun a b h => by omega)

private theorem uVars_len (m : Nat) : (uVars m).length = m := by simp [uVars]
private theorem wVars_len (m : Nat) : (wVars m).length = m := by simp [wVars]

private theorem uVars_gt0 (m : Nat) : ∀ x ∈ uVars m, (countBoundTerm m).maxVar < x := by
  intro x hx; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  have hm : (countBoundTerm m).maxVar = 0 := by
    simp [countBoundTerm, NumTerm.maxVar, numConst_maxVar]
  omega

private theorem wVars_gt0 (m : Nat) : ∀ x ∈ wVars m, (countBoundTerm m).maxVar < x := by
  intro x hx; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  have hm : (countBoundTerm m).maxVar = 0 := by
    simp [countBoundTerm, NumTerm.maxVar, numConst_maxVar]
  omega

private theorem mem_uVars_lt (m x : Nat) (hx : x ∈ uVars m) : 1 ≤ x ∧ x ≤ m := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; rw [List.mem_range] at hi; omega

private theorem mem_wVars_gt (m x : Nat) (hx : x ∈ wVars m) : m + 1 ≤ x ∧ x ≤ 2 * m := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; rw [List.mem_range] at hi; omega

private def edgeCode (m B : Nat) (e : Fin (combLists m B).length) : Fin (B ^ m) :=
  ⟨evalTupleCode B ((combLists m B).get e |>.map Fin.val), by
    have hmem := List.get_mem (combLists m B) e
    have hlen : (((combLists m B).get e).map Fin.val).length = m := by
      rw [List.length_map, combLists_elem_length hmem]
    have hlt := evalTupleCode_lt B (((combLists m B).get e).map Fin.val) (fun v hv => by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv; exact u.isLt)
    rwa [hlen] at hlt⟩

private theorem edgeCode_inj (m B : Nat) : Function.Injective (edgeCode m B) := by
  intro e₁ e₂ h
  have hval := congrArg Fin.val h
  dsimp only [edgeCode] at hval
  have hm1 := List.get_mem (combLists m B) e₁
  have hm2 := List.get_mem (combLists m B) e₂
  have hl1 : (((combLists m B).get e₁).map Fin.val).length = m := by
    rw [List.length_map, combLists_elem_length hm1]
  have hl2 : (((combLists m B).get e₂).map Fin.val).length = m := by
    rw [List.length_map, combLists_elem_length hm2]
  have hlist := evalTupleCode_inj B (hl1.trans hl2.symm)
    (fun v hv => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv; exact u.isLt)
    (fun v hv => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv; exact u.isLt) hval
  have hfin : (combLists m B).get e₁ = (combLists m B).get e₂ :=
    List.map_injective_iff.mpr Fin.val_injective hlist
  exact (List.Nodup.get_inj_iff (combLists_nodup m B)).mp hfin

private theorem pairwise_lt_fin_eq_of_toFinset_eq {B : Nat} :
    ∀ {l₁ l₂ : List (Fin B)}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      l₁.toFinset = l₂.toFinset → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hset => by
      have : b ∈ ([] : List (Fin B)).toFinset := hset ▸ List.mem_toFinset.mpr List.mem_cons_self
      simp at this
  | a :: _, [], _, _, hset => by
      have : a ∈ ([] : List (Fin B)).toFinset := hset.symm ▸ List.mem_toFinset.mpr List.mem_cons_self
      simp at this
  | a :: l₁, b :: l₂, h1, h2, hset => by
      rw [List.pairwise_cons] at h1 h2
      have hle1 : a ≤ b := by
        have hb : b ∈ (a :: l₁).toFinset := hset ▸ List.mem_toFinset.mpr List.mem_cons_self
        rcases List.mem_cons.mp (List.mem_toFinset.mp hb) with rfl | hb1
        · exact le_rfl
        · exact le_of_lt (h1.1 b hb1)
      have hle2 : b ≤ a := by
        have ha : a ∈ (b :: l₂).toFinset := hset.symm ▸ List.mem_toFinset.mpr List.mem_cons_self
        rcases List.mem_cons.mp (List.mem_toFinset.mp ha) with rfl | ha2
        · exact le_rfl
        · exact le_of_lt (h2.1 a ha2)
      have hab : a = b := le_antisymm hle1 hle2
      subst hab
      have ha1 : a ∉ l₁ := fun ha => lt_irrefl a (h1.1 a ha)
      have ha2 : a ∉ l₂ := fun ha => lt_irrefl a (h2.1 a ha)
      have hl_set : l₁.toFinset = l₂.toFinset := by
        ext x
        simp only [List.mem_toFinset]
        have hmem := Finset.ext_iff.mp hset x
        simp only [List.mem_toFinset, List.mem_cons] at hmem
        constructor
        · intro hx
          have hne : x ≠ a := fun heq => ha1 (heq ▸ hx)
          rcases hmem.mp (Or.inr hx) with rfl | hx2
          · exact absurd rfl hne
          · exact hx2
        · intro hx
          have hne : x ≠ a := fun heq => ha2 (heq ▸ hx)
          rcases hmem.mpr (Or.inr hx) with rfl | hx1
          · exact absurd rfl hne
          · exact hx1
      congr 1
      exact pairwise_lt_fin_eq_of_toFinset_eq h1.2 h2.2 hl_set

private theorem exists_edge_of_sorted_tuple {m B : Nat} (ls : List Nat)
    (hlen : ls.length = m) (hsort : ls.Pairwise (· < ·)) (hbd : ∀ v ∈ ls, v < B) :
    ∃ e : Fin (combLists m B).length, ((combLists m B).get e).map Fin.val = ls := by
  let fins : List (Fin B) := ls.pmap (fun v hv => ⟨v, hv⟩) hbd
  have hfins_len : fins.length = m := by dsimp only [fins]; rw [List.length_pmap]; exact hlen
  have hfins_sort : fins.Pairwise (· < ·) := by
    have hp : (fins.map Fin.val).Pairwise (· < ·) := by
      have hm : fins.map Fin.val = ls := by
        dsimp only [fins]; simp [List.map_pmap]
      rwa [hm]
    exact (List.pairwise_map.mp hp).imp (fun h => h)
  have hfins_nd : fins.Nodup := hfins_sort.imp (fun h => ne_of_lt h)
  have hcard : fins.toFinset.card = m := by
    rw [List.toFinset_card_of_nodup hfins_nd, hfins_len]
  obtain ⟨e, he, _⟩ := existsUnique_combEdgeSet m B fins.toFinset hcard
  refine ⟨e, ?_⟩
  have hmem := List.get_mem (combLists m B) e
  have hset : ((combLists m B).get e).toFinset = fins.toFinset := he
  have hlist : (combLists m B).get e = fins :=
    pairwise_lt_fin_eq_of_toFinset_eq (combLists_elem_sorted hmem) hfins_sort hset
  rw [hlist]
  dsimp only [fins]; simp [List.map_pmap]

private theorem mem_edge_list_iff_mem_combEdgeSet {m B : Nat} (e : Fin (combLists m B).length) (v : Fin B) :
    v.val ∈ ((combLists m B).get e).map Fin.val ↔ v ∈ combEdgeSet m B e := by
  dsimp only [combEdgeSet]
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨u, hu, huv⟩
    have : u = v := Fin.ext huv
    subst this; exact hu
  · intro hv; exact ⟨v, hv, rfl⟩

/-- **Standard-Model Truth of `countSigmaB0Form m`:**
for every `m ≥ 2` and every binary input word `w : Word`, `countSigmaB0Form m` holds in the
standard model `(fun _ => 0, singleStr w)`. -/
theorem countSigmaB0Form_true_standard (m : Nat) (hm : 2 ≤ m) (w : Word) :
    satSigmaB0 (fun _ => 0) (singleStr w) (countSigmaB0Form m) = true := by
  dsimp only [countSigmaB0Form, satSigmaB0, NumTerm.eval, NumTerm.evalLen, singleStr]
  rw [List.all_eq_true]
  intro k _
  rw [Bool.not_eq_true']
  cases hand : (satSigmaB0 (updateEnv (fun _ => 0) 0 k) (singleStr w) (countCovForm m) &&
      satSigmaB0 (updateEnv (fun _ => 0) 0 k) (singleStr w) (countDisjForm m)) with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨hcov, hdisj⟩ := Bool.and_eq_true _ _ |>.mp hand
      let B := k * m + 1
      let ρ₀ := updateEnv (fun _ => 0) 0 k
      let α : Fin (combLists m B).length → Bool := fun e =>
        OracleCircuit.lookup w (edgeCode m B e).val
      have hndiv : ¬ (m ∣ B) := by
        intro hdvd; have h1 : m ∣ 1 := (Nat.dvd_add_right ⟨k, Nat.mul_comm k m⟩).mp hdvd
        exact absurd (Nat.le_of_dvd Nat.one_pos h1) (by omega)
      have hB_eq : (countBoundTerm m).eval ρ₀ (singleStr w) = B := by
        dsimp only [NumTerm.eval]; rw [countBoundTerm_evalLen]
      have hcov_all : ∀ v : Fin B, ∃ e ∈ completeInc m B v, α e = true := by
        intro v
        dsimp only [countCovForm, satSigmaB0] at hcov
        rw [List.all_eq_true, hB_eq] at hcov
        have hv := hcov v.val (List.mem_range.mpr v.isLt)
        let ρv := updateEnv ρ₀ (2 * m + 1) v.val
        have hBv : (countBoundTerm m).eval ρv (singleStr w) = B := by
          dsimp only [NumTerm.eval]
          rw [evalLen_update_above _ _ _ _ _ (by simp [countBoundTerm, NumTerm.maxVar, numConst_maxVar])]
          exact hB_eq
        obtain ⟨ls, hls_len, hls_bd, hsat⟩ :=
          (satSigmaB0_bExVars (uVars m) (countBoundTerm m) (countCovMatrix m) (uVars_gt0 m) ρv (singleStr w)).mp hv
        rw [hBv] at hls_bd
        let ρls := assignList ρv ((uVars m).zip ls)
        have hlen_uz : (uVars m).length = ls.length := hls_len.symm
        have hmap_u : ((uVars m).map NumTerm.var).map (NumTerm.eval ρls (singleStr w)) = ls := by
          rw [List.map_map]
          have h1 : (NumTerm.eval ρls (singleStr w) ∘ NumTerm.var) = fun x => ρls x := rfl
          rw [h1]
          exact assignList_map_var ρv (uVars_nodup m) hlen_uz
        have h0_ls : ρls 0 = k := by
          dsimp only [ρls]
          rw [assignList_eval_var_left (uVars_nodup m) hlen_uz 0 (fun h0 => by have := (mem_uVars_lt m 0 h0).1; omega)]
          dsimp only [ρv, ρ₀]
          rw [updateEnv_ne _ _ (by omega), updateEnv_same]
        have hBv_ls : (countBoundTerm m).eval ρls (singleStr w) = B := by
          simp only [NumTerm.eval, countBoundTerm, NumTerm.evalLen, h0_ls, numConst_evalLen, B]
        have hv_ls : ρls (2 * m + 1) = v.val := by
          dsimp only [ρls]
          rw [assignList_eval_var_left (uVars_nodup m) hlen_uz (2 * m + 1)
            (fun h => by have := (mem_uVars_lt m (2 * m + 1) h).2; omega)]
          dsimp only [ρv]; rw [updateEnv_same]
        dsimp only [countCovMatrix, satSigmaB0] at hsat
        simp only [Bool.and_eq_true] at hsat
        rw [satSigmaB0_isSortedForm, hmap_u, decide_eq_true_eq] at hsat
        rw [satSigmaB0_tupleContainsForm, hmap_u, decide_eq_true_eq] at hsat
        dsimp only [NumTerm.eval, NumTerm.evalLen] at hsat
        dsimp only [ρls] at hv_ls
        rw [hv_ls] at hsat
        obtain ⟨e, he_eq⟩ := exists_edge_of_sorted_tuple ls (hls_len.trans (uVars_len m)) hsat.1 hls_bd
        refine ⟨e, (mem_completeInc_iff m B v e).mpr
          ((mem_edge_list_iff_mem_combEdgeSet e v).mp (he_eq ▸ hsat.2.1)), ?_⟩
        have hcode : (tupleCodeTerm (countBoundTerm m) ((uVars m).map .var)).eval ρls (singleStr w) =
            (edgeCode m B e).val := by
          dsimp only [NumTerm.eval, edgeCode]
          rw [tupleCodeTerm_evalLen]
          have hB_ev : (countBoundTerm m).evalLen ρls (fun X => (singleStr w X).length) = B := hBv_ls
          rw [hB_ev, List.map_map]
          have h1 : (NumTerm.evalLen ρls (fun X => (singleStr w X).length) ∘ NumTerm.var) =
              fun x => ρls x := rfl
          rw [h1, assignList_map_var ρv (uVars_nodup m) hlen_uz, ← he_eq]
        dsimp only [α]
        rw [← hcode]
        simpa [NumTerm.eval, singleStr] using hsat.2.2
      have hdisj_all : ∀ (v : Fin B) (e₁ e₂ : Fin (combLists m B).length),
          e₁ ≠ e₂ → v ∈ combEdgeSet m B e₁ → v ∈ combEdgeSet m B e₂ →
          ¬ (α e₁ = true ∧ α e₂ = true) := by
        intro v e₁ e₂ hne hv1 hv2 ⟨ha1, ha2⟩
        let ls₁ := ((combLists m B).get e₁).map Fin.val
        let ls₂ := ((combLists m B).get e₂).map Fin.val
        have hls1_len : ls₁.length = (uVars m).length := by
          rw [uVars_len, List.length_map, combLists_elem_length (List.get_mem _ e₁)]
        have hls2_len : ls₂.length = (wVars m).length := by
          rw [wVars_len, List.length_map, combLists_elem_length (List.get_mem _ e₂)]
        have hls1_bd : ∀ x ∈ ls₁, x < (countBoundTerm m).eval ρ₀ (singleStr w) := by
          intro x hx; rw [hB_eq]; obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; exact u.isLt
        have h1 := (satSigmaB0_bAllVars (uVars m) (countBoundTerm m) _ (uVars_gt0 m) ρ₀ (singleStr w)).mp
          hdisj ls₁ hls1_len hls1_bd
        let ρ₁ := assignList ρ₀ ((uVars m).zip ls₁)
        have h0_1 : ρ₁ 0 = k := by
          dsimp only [ρ₁]
          rw [assignList_eval_var_left (uVars_nodup m) hls1_len.symm 0
            (fun h => by have := (mem_uVars_lt m 0 h).1; omega)]
          simp [ρ₀]
        have hB1 : (countBoundTerm m).eval ρ₁ (singleStr w) = B := by
          simp only [NumTerm.eval, countBoundTerm, NumTerm.evalLen, h0_1, numConst_evalLen, B]
        have hls2_bd : ∀ x ∈ ls₂, x < (countBoundTerm m).eval ρ₁ (singleStr w) := by
          intro x hx; rw [hB1]; obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; exact u.isLt
        have h2 := (satSigmaB0_bAllVars (wVars m) (countBoundTerm m) _ (wVars_gt0 m) ρ₁ (singleStr w)).mp
          h1 ls₂ hls2_len hls2_bd
        let ρ₂ := assignList ρ₁ ((wVars m).zip ls₂)
        have hmap_u : ((uVars m).map NumTerm.var).map (NumTerm.eval ρ₂ (singleStr w)) = ls₁ := by
          rw [List.map_map]
          have hfu : (uVars m).map (fun x => ρ₂ x) = (uVars m).map (fun x => ρ₁ x) := by
            refine List.map_congr_left fun x hx => ?_
            exact assignList_eval_var_left (wVars_nodup m) hls2_len.symm x (fun hw => by
              have hu := (mem_uVars_lt m x hx).2; have hww := (mem_wVars_gt m x hw).1; omega)
          change (uVars m).map (fun x => ρ₂ x) = ls₁
          rw [hfu]
          exact assignList_map_var ρ₀ (uVars_nodup m) hls1_len.symm
        have hmap_w : ((wVars m).map NumTerm.var).map (NumTerm.eval ρ₂ (singleStr w)) = ls₂ := by
          rw [List.map_map]; change (wVars m).map (fun x => ρ₂ x) = ls₂
          exact assignList_map_var ρ₁ (wVars_nodup m) hls2_len.symm
        have h0_2 : ρ₂ 0 = k := by
          dsimp only [ρ₂]
          rw [assignList_eval_var_left (wVars_nodup m) hls2_len.symm 0
            (fun h => by have := (mem_wVars_gt m 0 h).1; omega)]
          exact h0_1
        have hB2 : (countBoundTerm m).evalLen ρ₂ (fun X => (singleStr w X).length) = B := by
          simp only [countBoundTerm, NumTerm.evalLen, h0_2, numConst_evalLen, B]
        have hs1 : ((uVars m).map NumTerm.var).map (NumTerm.eval ρ₂ (singleStr w)) |>.Pairwise (· < ·) := by
          rw [hmap_u]
          exact List.pairwise_map.mpr ((combLists_elem_sorted (List.get_mem _ e₁)).imp (fun h => h))
        have hs2 : ((wVars m).map NumTerm.var).map (NumTerm.eval ρ₂ (singleStr w)) |>.Pairwise (· < ·) := by
          rw [hmap_w]
          exact List.pairwise_map.mpr ((combLists_elem_sorted (List.get_mem _ e₂)).imp (fun h => h))
        have hsh : ∃ x ∈ ((uVars m).map NumTerm.var).map (NumTerm.eval ρ₂ (singleStr w)),
            x ∈ ((wVars m).map NumTerm.var).map (NumTerm.eval ρ₂ (singleStr w)) := by
          rw [hmap_u, hmap_w]
          exact ⟨v.val, (mem_edge_list_iff_mem_combEdgeSet e₁ v).mpr hv1,
            (mem_edge_list_iff_mem_combEdgeSet e₂ v).mpr hv2⟩
        have hneq_ls : ((uVars m).map NumTerm.var).map (NumTerm.eval ρ₂ (singleStr w)) ≠
            ((wVars m).map NumTerm.var).map (NumTerm.eval ρ₂ (singleStr w)) := by
          rw [hmap_u, hmap_w]
          intro heq
          apply hne
          exact (List.Nodup.get_inj_iff (combLists_nodup m B)).mp
            (List.map_injective_iff.mpr Fin.val_injective heq)
        have hm1 : satSigmaB0 ρ₂ (singleStr w) (.mem (tupleCodeTerm (countBoundTerm m) ((uVars m).map .var)) 0) =
            true := by
          dsimp only [satSigmaB0, NumTerm.eval]
          rw [tupleCodeTerm_evalLen, hB2]
          have : (List.map (NumTerm.evalLen ρ₂ _) ((uVars m).map NumTerm.var)) = ls₁ := hmap_u
          rw [this]
          dsimp only [singleStr]
          exact ha1
        have hm2 : satSigmaB0 ρ₂ (singleStr w) (.mem (tupleCodeTerm (countBoundTerm m) ((wVars m).map .var)) 0) =
            true := by
          dsimp only [satSigmaB0, NumTerm.eval]
          rw [tupleCodeTerm_evalLen, hB2]
          have : (List.map (NumTerm.evalLen ρ₂ _) ((wVars m).map NumTerm.var)) = ls₂ := hmap_w
          rw [this]
          dsimp only [singleStr]
          exact ha2
        dsimp only [countDisjMatrix] at h2
        change (!(satSigmaB0 ρ₂ (singleStr w) (isSortedForm _)) ||
          (!(satSigmaB0 ρ₂ (singleStr w) (isSortedForm _)) ||
            (!(satSigmaB0 ρ₂ (singleStr w) (tuplesShareForm _ _)) ||
              (!(satSigmaB0 ρ₂ (singleStr w) (tuplesNeqForm _ _)) ||
                (!(satSigmaB0 ρ₂ (singleStr w) (.mem _ 0)) ||
                  !(satSigmaB0 ρ₂ (singleStr w) (.mem _ 0))))))) = true at h2
        rw [satSigmaB0_isSortedForm, decide_eq_true hs1,
            satSigmaB0_isSortedForm, decide_eq_true hs2,
            satSigmaB0_tuplesShareForm, decide_eq_true hsh,
            satSigmaB0_tuplesNeqForm _ _ _ _ (by simp [uVars_len, wVars_len]), decide_eq_true hneq_ls,
            hm1, hm2] at h2
        simp at h2
      have hsat_cnf : (countCompleteCNF m B).eval α = true := by
        dsimp only [countCompleteCNF, countCNF, modPPartitionCNF, UniformCountSpec.toModPPartitionSpec,
          completeCountSpec, CNF.eval]
        rw [List.all_eq_true]
        intro c hc
        obtain ⟨v, _, hcv⟩ := List.mem_flatMap.mp hc
        dsimp only [modPExactlyOneClauses] at hcv
        rcases List.mem_cons.mp hcv with rfl | hpairs
        · obtain ⟨e, he_inc, ha_e⟩ := hcov_all v
          rw [Clause.eval_eq_true_iff]
          exact ⟨⟨e, true⟩, List.mem_map_of_mem he_inc, by simp [Lit.eval, ha_e]⟩
        · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hpairs
          obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hi
          by_cases hlt : i.val < j.val
          · simp only [hlt, ↓reduceIte, Option.some.injEq] at hj
            subst hj
            let e₁ := (completeInc m B v).get i
            let e₂ := (completeInc m B v).get j
            have hne_e : e₁ ≠ e₂ := by
              intro heq; have := ((List.nodup_finRange _).filter _ |>.get_inj_iff).mp heq; omega
            have hv1 := (mem_completeInc_iff m B v e₁).mp (List.get_mem _ i)
            have hv2 := (mem_completeInc_iff m B v e₂).mp (List.get_mem _ j)
            rw [Clause.eval_eq_true_iff]
            by_cases ha1 : α e₁ = true
            · have ha2 : α e₂ = false := Bool.eq_false_iff.mpr fun h => hdisj_all v e₁ e₂ hne_e hv1 hv2 ⟨ha1, h⟩
              exact ⟨⟨e₂, false⟩, List.mem_cons_of_mem _ List.mem_cons_self, by simp [Lit.eval, ha2]⟩
            · exact ⟨⟨e₁, false⟩, List.mem_cons_self, by simp [Lit.eval, Bool.eq_false_iff.mpr ha1]⟩
          · simp [hlt] at hj
      have hunsat := countCompleteCNF_unsat hndiv α
      rw [hsat_cnf] at hunsat; cases hunsat

mutual
  private def isConstAC02 {n : Nat} : AC02Formula n → Bool
    | .const _ => true
    | .neg φ => isConstAC02 φ
    | .andList fs | .orList fs => isConstAC02List fs
    | .var _ | .xorList _ => false

  private def isConstAC02List {n : Nat} : List (AC02Formula n) → Bool
    | [] => true
    | f :: fs => isConstAC02 f && isConstAC02List fs
end

private theorem isConstAC02List_eq_all {n : Nat} :
    ∀ fs : List (AC02Formula n), isConstAC02List fs = fs.all isConstAC02
  | [] => rfl
  | f :: fs => by dsimp only [isConstAC02List, List.all_cons]; rw [isConstAC02List_eq_all fs]

@[simp]
private theorem isConstAC02_andList {n : Nat} (fs : List (AC02Formula n)) :
    isConstAC02 (.andList fs) = fs.all isConstAC02 := isConstAC02List_eq_all fs

@[simp]
private theorem isConstAC02_orList {n : Nat} (fs : List (AC02Formula n)) :
    isConstAC02 (.orList fs) = fs.all isConstAC02 := isConstAC02List_eq_all fs

mutual
  private theorem isConstAC02_hasNoXor {n : Nat} :
      ∀ (φ : AC02Formula n), isConstAC02 φ = true → φ.hasNoXor = true
    | .const _, _ => rfl
    | .neg φ, h => isConstAC02_hasNoXor φ h
    | .andList fs, h | .orList fs, h => isConstAC02List_hasNoXor fs h
    | .var _, h | .xorList _, h => by cases h

  private theorem isConstAC02List_hasNoXor {n : Nat} :
      ∀ (fs : List (AC02Formula n)), isConstAC02List fs = true →
        AC02Formula.hasNoXor.allNoXor fs = true
    | [], _ => rfl
    | f :: rest, h => by
        simp only [isConstAC02List, Bool.and_eq_true] at h
        simp only [AC02Formula.hasNoXor.allNoXor, Bool.and_eq_true]
        exact ⟨isConstAC02_hasNoXor f h.1, isConstAC02List_hasNoXor rest h.2⟩
end

private theorem depth_le_maxDepth_mem {n : Nat} {f : AC02Formula n} :
    ∀ {fs : List (AC02Formula n)}, f ∈ fs → f.depth ≤ AC02Formula.depth.maxDepth fs
  | [], h => by cases h
  | x :: xs, h => by
      dsimp only [AC02Formula.depth.maxDepth]
      rcases List.mem_cons.mp h with rfl | hrest
      · exact Nat.le_max_left _ _
      · exact le_trans (depth_le_maxDepth_mem hrest) (Nat.le_max_right _ _)

private theorem size_le_sumSize_mem {n : Nat} {f : AC02Formula n} :
    ∀ {fs : List (AC02Formula n)}, f ∈ fs → f.size ≤ AC02Formula.size.sumSize fs
  | [], h => by cases h
  | x :: xs, h => by
      dsimp only [AC02Formula.size.sumSize]
      rcases List.mem_cons.mp h with rfl | hrest
      · omega
      · have := size_le_sumSize_mem hrest; omega

private structure ConstRes {n d maxSz : Nat} {cnf : CNF n}
    (b : AC0FregeBuilder cnf d maxSz) (φ : AC02Formula n) where
  builder : AC0FregeBuilder cnf d maxSz
  idx : Nat
  mono : ∀ k S, ac0FregeGet (ac0FregeRun [] b.steps) k = some S →
    ac0FregeGet (ac0FregeRun [] builder.steps) k = some S
  len_le : builder.steps.length ≤ b.steps.length + φ.size
  get_eq : ac0FregeGet (ac0FregeRun [] builder.steps) idx =
    some (if φ.eval (fun _ => false) then ⟨[], [φ]⟩ else ⟨[φ], []⟩)

private theorem ConstRes.get_true {n d maxSz : Nat} {cnf : CNF n}
    {b : AC0FregeBuilder cnf d maxSz} {φ : AC02Formula n}
    (r : ConstRes b φ) (h : φ.eval (fun _ => false) = true) :
    ac0FregeGet (ac0FregeRun [] r.builder.steps) r.idx = some ⟨[], [φ]⟩ := by
  have hg := r.get_eq
  rw [h] at hg
  simpa using hg

private theorem ConstRes.get_false {n d maxSz : Nat} {cnf : CNF n}
    {b : AC0FregeBuilder cnf d maxSz} {φ : AC02Formula n}
    (r : ConstRes b φ) (h : φ.eval (fun _ => false) = false) :
    ac0FregeGet (ac0FregeRun [] r.builder.steps) r.idx = some ⟨[φ], []⟩ := by
  have hg := r.get_eq
  rw [h] at hg
  simpa using hg

private structure VarRes {n d maxSz : Nat} {cnf : CNF n}
    (b : AC0FregeBuilder cnf d maxSz) (S : AC0Sequent n) (bound : Nat) where
  builder : AC0FregeBuilder cnf d maxSz
  idx : Nat
  mono : ∀ k T, ac0FregeGet (ac0FregeRun [] b.steps) k = some T →
    ac0FregeGet (ac0FregeRun [] builder.steps) k = some T
  get_eq : ac0FregeGet (ac0FregeRun [] builder.steps) idx = some S
  len_le : builder.steps.length ≤ b.steps.length + bound

private structure ConstListRes {n d maxSz : Nat} {cnf : CNF n}
    (b : AC0FregeBuilder cnf d maxSz) (fs : List (AC02Formula n)) where
  builder : AC0FregeBuilder cnf d maxSz
  idxs : List Nat
  mono : ∀ k S, ac0FregeGet (ac0FregeRun [] b.steps) k = some S →
    ac0FregeGet (ac0FregeRun [] builder.steps) k = some S
  len_eq : idxs.length = fs.length
  steps_le : builder.steps.length ≤ b.steps.length + AC02Formula.size.sumSize fs
  get_all : ∀ j (hj : j < fs.length),
    ac0FregeGet (ac0FregeRun [] builder.steps) (idxs.getD j 0) =
      some (if fs[j].eval (fun _ => false) then ⟨[], [fs[j]]⟩ else ⟨[fs[j]], []⟩)

mutual
  private noncomputable def emitConstAC02 {n d maxSz : Nat} {cnf : CNF n}
      (b : AC0FregeBuilder cnf d maxSz) (φ : AC02Formula n)
      (hc : isConstAC02 φ = true) (hd : φ.depth ≤ d) (hs : φ.size + 4 ≤ maxSz) :
      ConstRes b φ :=
    match φ with
    | .const true =>
        let r := pushSt b .constTrueR rfl (Nat.zero_le d)
          (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
                AC02Formula.size] at *; omega)
        { builder := r.builder, idx := r.idx, mono := r.mono
          len_le := by rw [r.len_eq]; exact Nat.le_refl _
          get_eq := r.get_eq }
    | .const false =>
        let r := pushSt b .constFalseL rfl (Nat.zero_le d)
          (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
                AC02Formula.size] at *; omega)
        { builder := r.builder, idx := r.idx, mono := r.mono
          len_le := by rw [r.len_eq]; exact Nat.le_refl _
          get_eq := r.get_eq }
    | .neg ψ =>
        let rψ := emitConstAC02 b ψ hc hd (by dsimp only [AC02Formula.size] at hs; omega)
        match hev : ψ.eval (fun _ => false) with
        | true =>
            have hget : ac0FregeGet (ac0FregeRun [] rψ.builder.steps) rψ.idx = some ⟨[], [ψ]⟩ := by
              have hg := rψ.get_eq; simp only [hev, ↓reduceIte] at hg; exact hg
            let r := pushNegL rψ.builder rψ.idx ψ [] [] hget
              (by change ψ.depth ≤ d at hd
                  dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
                  rw [Nat.max_zero, Nat.max_zero]; exact hd)
              (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
                    AC02Formula.size] at hs ⊢; omega)
            { builder := r.builder, idx := r.idx
              mono := fun k S hk => r.mono k S (rψ.mono k S hk)
              len_le := by rw [r.len_eq]; have := rψ.len_le; dsimp only [AC02Formula.size]; omega
              get_eq := by
                have hneg : (AC02Formula.neg ψ).eval (fun _ => false) = false := by
                  dsimp only [AC02Formula.eval]; rw [hev]; rfl
                simp only [hneg, Bool.false_eq_true, ↓reduceIte]; exact r.get_eq }
        | false =>
            have hget : ac0FregeGet (ac0FregeRun [] rψ.builder.steps) rψ.idx = some ⟨[ψ], []⟩ := by
              have hg := rψ.get_eq; simp only [hev, Bool.false_eq_true, ↓reduceIte] at hg; exact hg
            let r := pushNegR rψ.builder rψ.idx ψ [] [] hget
              (by change ψ.depth ≤ d at hd
                  dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
                  rw [Nat.max_zero, Nat.zero_max]; exact hd)
              (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
                    AC02Formula.size] at hs ⊢; omega)
            { builder := r.builder, idx := r.idx
              mono := fun k S hk => r.mono k S (rψ.mono k S hk)
              len_le := by rw [r.len_eq]; have := rψ.len_le; dsimp only [AC02Formula.size]; omega
              get_eq := by
                have hneg : (AC02Formula.neg ψ).eval (fun _ => false) = true := by
                  dsimp only [AC02Formula.eval]; rw [hev]; rfl
                simp only [hneg, ↓reduceIte]; exact r.get_eq }
    | .andList fs =>
        have hc_all : ∀ f ∈ fs, isConstAC02 f = true :=
          List.all_eq_true.mp ((isConstAC02List_eq_all fs).symm.trans hc)
        have hfs_nx : fs.all AC02Formula.hasNoXor = true := by
          rw [List.all_eq_true]; intro f hf; exact isConstAC02_hasNoXor f (hc_all f hf)
        let rL : ConstListRes b fs := emitConstList b fs hc_all
          (fun f hf => le_trans (depth_le_maxDepth_mem hf) (by dsimp only [AC02Formula.depth] at hd; omega))
          (fun f hf => have := size_le_sumSize_mem hf; by dsimp only [AC02Formula.size] at hs; omega)
        let φ_and := AC02Formula.andList fs
        have hev_eq : φ_and.eval (fun _ => false) = fs.all (fun f => f.eval (fun _ => false)) := by
          have hall_fn : ∀ l : List (AC02Formula n),
              AC02Formula.eval.evalAnd (fun _ => false) l = l.all (fun f => f.eval (fun _ => false)) := by
            intro l; induction l with
            | nil => rfl
            | cons f rest ih => simp [AC02Formula.eval.evalAnd, ih]
          exact hall_fn fs
        match hall : fs.all (fun f => f.eval (fun _ => false)) with
        | true =>
            have hall' := List.all_eq_true.mp hall
            have hv : (AC0FregeStep.andR rL.idxs fs [] []).isValid cnf (ac0FregeRun [] rL.builder.steps) = true := by
              dsimp only [AC0FregeStep.isValid]
              rw [decide_eq_true rL.len_eq]; simp only [List.all_nil, Bool.true_and, List.all_eq_true]
              intro q hq
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
              rw [List.length_zip, rL.len_eq, min_self] at hj
              simp only [List.getElem_zip]
              have hg := rL.get_all j hj
              simp only [hall' fs[j] (List.getElem_mem hj), ↓reduceIte] at hg
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [rL.len_eq]; exact hj),
                Option.getD_some] at hg
              dsimp only [ac0FregeGet] at hg; rw [hg]; exact decide_eq_true rfl
            let r := pushSt rL.builder (.andR rL.idxs fs [] []) hv
              (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
                  exact Nat.max_le.mpr ⟨Nat.zero_le _, Nat.max_le.mpr ⟨hd, Nat.zero_le _⟩⟩)
              (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
                  omega)
            { builder := r.builder, idx := r.idx
              mono := fun k S hk => r.mono k S (rL.mono k S hk)
              len_le := by rw [r.len_eq]; have := rL.steps_le; dsimp only [AC02Formula.size]; omega
              get_eq := by change ac0FregeGet _ _ = some (if φ_and.eval _ then _ else _)
                           simp only [hev_eq, hall, ↓reduceIte]; exact r.get_eq }
        | false =>
            have hex : ∃ f ∈ fs, f.eval (fun _ => false) = false := by
              by_contra hno
              push Not at hno
              have ht : fs.all (fun f => f.eval (fun _ => false)) = true :=
                List.all_eq_true.mpr fun f hf => Bool.eq_true_of_not_eq_false (hno f hf)
              rw [ht] at hall; cases hall
            let f₀ := hex.choose
            have hf₀_mem : f₀ ∈ fs := hex.choose_spec.1
            have hf₀_ev : f₀.eval (fun _ => false) = false := hex.choose_spec.2
            have hex_idx : ∃ j : Nat, ∃ hj : j < fs.length, fs[j] = f₀ := List.mem_iff_getElem.mp hf₀_mem
            let k : Nat := hex_idx.choose
            have hk_lt : k < fs.length := hex_idx.choose_spec.1
            have hk_eval : fs[k].eval (fun _ => false) = false :=
              hex_idx.choose_spec.2 ▸ hf₀_ev
            have hget_k : ac0FregeGet (ac0FregeRun [] rL.builder.steps) (rL.idxs.getD k 0) =
                some ⟨[fs.getD k (.const false)], []⟩ := by
              have hg := rL.get_all k hk_lt
              simp only [hk_eval, Bool.false_eq_true, ↓reduceIte] at hg
              rw [List.getD_eq_getElem?_getD (l := fs), List.getElem?_eq_getElem hk_lt, Option.getD_some]
              exact hg
            have hv : (AC0FregeStep.andL (rL.idxs.getD k 0) k fs [] []).isValid cnf
                (ac0FregeRun [] rL.builder.steps) = true := by
              dsimp only [AC0FregeStep.isValid]
              rw [decide_eq_true hk_lt, hfs_nx]
              dsimp only [ac0FregeGet] at hget_k; rw [hget_k]; simp
            let r := pushSt rL.builder (.andL (rL.idxs.getD k 0) k fs [] []) hv
              (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
                  exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hd, Nat.zero_le _⟩, Nat.zero_le _⟩)
              (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
                  omega)
            { builder := r.builder, idx := r.idx
              mono := fun j S hj => r.mono j S (rL.mono j S hj)
              len_le := by rw [r.len_eq]; have := rL.steps_le; dsimp only [AC02Formula.size]; omega
              get_eq := by change ac0FregeGet _ _ = some (if φ_and.eval _ then _ else _)
                           simp only [hev_eq, hall, Bool.false_eq_true, ↓reduceIte]; exact r.get_eq }
    | .orList fs =>
        have hc_all : ∀ f ∈ fs, isConstAC02 f = true :=
          List.all_eq_true.mp ((isConstAC02List_eq_all fs).symm.trans hc)
        have hfs_nx : fs.all AC02Formula.hasNoXor = true := by
          rw [List.all_eq_true]; intro f hf; exact isConstAC02_hasNoXor f (hc_all f hf)
        let rL : ConstListRes b fs := emitConstList b fs hc_all
          (fun f hf => le_trans (depth_le_maxDepth_mem hf) (by dsimp only [AC02Formula.depth] at hd; omega))
          (fun f hf => have := size_le_sumSize_mem hf; by dsimp only [AC02Formula.size] at hs; omega)
        let φ_or := AC02Formula.orList fs
        have hev_eq : φ_or.eval (fun _ => false) = fs.any (fun f => f.eval (fun _ => false)) := by
          have hany_fn : ∀ l : List (AC02Formula n),
              AC02Formula.eval.evalOr (fun _ => false) l = l.any (fun f => f.eval (fun _ => false)) := by
            intro l; induction l with
            | nil => rfl
            | cons f rest ih => simp [AC02Formula.eval.evalOr, ih]
          exact hany_fn fs
        match hany : fs.any (fun f => f.eval (fun _ => false)) with
        | false =>
            have hnone : ∀ f ∈ fs, f.eval (fun _ => false) = false := fun f hf =>
              Bool.eq_false_iff.mpr fun h => by
                have := List.any_eq_true.mpr ⟨f, hf, h⟩; rw [this] at hany; cases hany
            have hv : (AC0FregeStep.orL rL.idxs fs [] []).isValid cnf (ac0FregeRun [] rL.builder.steps) = true := by
              dsimp only [AC0FregeStep.isValid]
              rw [decide_eq_true rL.len_eq]; simp only [List.all_nil, Bool.true_and, List.all_eq_true]
              intro q hq
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
              rw [List.length_zip, rL.len_eq, min_self] at hj
              simp only [List.getElem_zip]
              have hg := rL.get_all j hj
              simp only [hnone fs[j] (List.getElem_mem hj), Bool.false_eq_true, ↓reduceIte] at hg
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [rL.len_eq]; exact hj),
                Option.getD_some] at hg
              dsimp only [ac0FregeGet] at hg; rw [hg]; exact decide_eq_true rfl
            let r := pushSt rL.builder (.orL rL.idxs fs [] []) hv
              (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
                  exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hd, Nat.zero_le _⟩, Nat.zero_le _⟩)
              (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
                  omega)
            { builder := r.builder, idx := r.idx
              mono := fun k S hk => r.mono k S (rL.mono k S hk)
              len_le := by rw [r.len_eq]; have := rL.steps_le; dsimp only [AC02Formula.size]; omega
              get_eq := by change ac0FregeGet _ _ = some (if φ_or.eval _ then _ else _)
                           simp only [hev_eq, hany, Bool.false_eq_true, ↓reduceIte]; exact r.get_eq }
        | true =>
            have hex : ∃ f ∈ fs, f.eval (fun _ => false) = true := List.any_eq_true.mp hany
            let f₀ := hex.choose
            have hf₀_mem : f₀ ∈ fs := hex.choose_spec.1
            have hf₀_ev : f₀.eval (fun _ => false) = true := hex.choose_spec.2
            have hex_idx : ∃ j : Nat, ∃ hj : j < fs.length, fs[j] = f₀ := List.mem_iff_getElem.mp hf₀_mem
            let k : Nat := hex_idx.choose
            have hk_lt : k < fs.length := hex_idx.choose_spec.1
            have hk_eval : fs[k].eval (fun _ => false) = true :=
              hex_idx.choose_spec.2 ▸ hf₀_ev
            have hget_k : ac0FregeGet (ac0FregeRun [] rL.builder.steps) (rL.idxs.getD k 0) =
                some ⟨[], [fs.getD k (.const false)]⟩ := by
              have hg := rL.get_all k hk_lt
              simp only [hk_eval, ↓reduceIte] at hg
              rw [List.getD_eq_getElem?_getD (l := fs), List.getElem?_eq_getElem hk_lt, Option.getD_some]
              exact hg
            have hv : (AC0FregeStep.orR (rL.idxs.getD k 0) k fs [] []).isValid cnf
                (ac0FregeRun [] rL.builder.steps) = true := by
              dsimp only [AC0FregeStep.isValid]
              rw [decide_eq_true hk_lt, hfs_nx]
              dsimp only [ac0FregeGet] at hget_k; rw [hget_k]; simp
            let r := pushSt rL.builder (.orR (rL.idxs.getD k 0) k fs [] []) hv
              (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
                  exact Nat.max_le.mpr ⟨Nat.zero_le _, Nat.max_le.mpr ⟨hd, Nat.zero_le _⟩⟩)
              (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
                  omega)
            { builder := r.builder, idx := r.idx
              mono := fun j S hj => r.mono j S (rL.mono j S hj)
              len_le := by rw [r.len_eq]; have := rL.steps_le; dsimp only [AC02Formula.size]; omega
              get_eq := by change ac0FregeGet _ _ = some (if φ_or.eval _ then _ else _)
                           simp only [hev_eq, hany, ↓reduceIte]; exact r.get_eq }
    | .var _ | .xorList _ => False.elim (Bool.false_ne_true hc)
  termination_by sizeOf φ
  decreasing_by all_goals decreasing_tactic

  private noncomputable def emitConstList {n d maxSz : Nat} {cnf : CNF n}
      (b : AC0FregeBuilder cnf d maxSz) : (fs : List (AC02Formula n)) →
      (∀ f ∈ fs, isConstAC02 f = true) → (∀ f ∈ fs, f.depth ≤ d) →
      (∀ f ∈ fs, f.size + 4 ≤ maxSz) → ConstListRes b fs
    | [], _, _, _ =>
        { builder := b, idxs := [], mono := fun _ _ h => h, len_eq := rfl
          steps_le := Nat.le_refl _, get_all := fun _ hj => by cases hj }
    | f :: rest, hfc, hfd, hfs =>
        let r1 := emitConstAC02 b f (hfc f List.mem_cons_self) (hfd f List.mem_cons_self)
          (hfs f List.mem_cons_self)
        let r2 := emitConstList r1.builder rest
          (fun g hg => hfc g (List.mem_cons_of_mem _ hg))
          (fun g hg => hfd g (List.mem_cons_of_mem _ hg))
          (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
        { builder := r2.builder
          idxs := r1.idx :: r2.idxs
          mono := fun k S hk => r2.mono k S (r1.mono k S hk)
          len_eq := by simp [r2.len_eq]
          steps_le := by
            dsimp only [AC02Formula.size.sumSize]
            have := r1.len_le; have := r2.steps_le; omega
          get_all := fun j hj => by
            cases j with
            | zero =>
                simp only [List.getD_cons_zero, List.getElem_cons_zero]
                exact r2.mono _ _ r1.get_eq
            | succ j' =>
                simp only [List.getD_cons_succ, List.getElem_cons_succ]
                exact r2.get_all j' (Nat.lt_of_succ_lt_succ hj) }
  termination_by fs => sizeOf fs
  decreasing_by all_goals decreasing_tactic
end

mutual
  private def castConstAC02 {n₁ n₂ : Nat} : AC02Formula n₁ → AC02Formula n₂
    | .const b => .const b
    | .neg ψ => .neg (castConstAC02 ψ)
    | .andList fs => .andList (castConstAC02List fs)
    | .orList fs => .orList (castConstAC02List fs)
    | .var _ | .xorList _ => .const false

  private def castConstAC02List {n₁ n₂ : Nat} : List (AC02Formula n₁) → List (AC02Formula n₂)
    | [] => []
    | f :: fs => castConstAC02 f :: castConstAC02List fs
end

mutual
  private theorem castConstAC02_isConst {n₁ n₂ : Nat} :
      ∀ φ : AC02Formula n₁, isConstAC02 φ = true → isConstAC02 (castConstAC02 (n₂ := n₂) φ) = true
    | .const _, h => h
    | .neg ψ, h => castConstAC02_isConst ψ h
    | .andList fs, h => by
        dsimp only [castConstAC02]
        rw [isConstAC02_andList, List.all_eq_true]
        exact castConstAC02List_isConst fs (List.all_eq_true.mp ((isConstAC02List_eq_all fs).symm.trans h))
    | .orList fs, h => by
        dsimp only [castConstAC02]
        rw [isConstAC02_orList, List.all_eq_true]
        exact castConstAC02List_isConst fs (List.all_eq_true.mp ((isConstAC02List_eq_all fs).symm.trans h))
    | .var _, h | .xorList _, h => by cases h

  private theorem castConstAC02List_isConst {n₁ n₂ : Nat} :
      ∀ fs : List (AC02Formula n₁), (∀ f ∈ fs, isConstAC02 f = true) →
        ∀ g ∈ castConstAC02List (n₂ := n₂) fs, isConstAC02 g = true
    | [], _, _, hg => by cases hg
    | f :: fs, h, g, hg => by
        rcases List.mem_cons.mp hg with rfl | hg
        · exact castConstAC02_isConst f (h f List.mem_cons_self)
        · exact castConstAC02List_isConst fs (fun x hx => h x (List.mem_cons_of_mem _ hx)) g hg
end

mutual
  private theorem castConstAC02_depth {n₁ n₂ : Nat} :
      ∀ φ : AC02Formula n₁, (castConstAC02 (n₂ := n₂) φ).depth ≤ φ.depth
    | .const _ => le_rfl
    | .var _ | .xorList _ => Nat.zero_le _
    | .neg ψ => castConstAC02_depth ψ
    | .andList fs | .orList fs => Nat.add_le_add_left (castConstAC02List_depth fs) 1

  private theorem castConstAC02List_depth {n₁ n₂ : Nat} :
      ∀ fs : List (AC02Formula n₁),
        AC02Formula.depth.maxDepth (castConstAC02List (n₂ := n₂) fs) ≤ AC02Formula.depth.maxDepth fs
    | [] => le_rfl
    | f :: fs =>
        Nat.max_le.mpr
          ⟨le_trans (castConstAC02_depth f) (Nat.le_max_left _ _),
           le_trans (castConstAC02List_depth fs) (Nat.le_max_right _ _)⟩
end

mutual
  private theorem castConstAC02_size {n₁ n₂ : Nat} :
      ∀ φ : AC02Formula n₁, (castConstAC02 (n₂ := n₂) φ).size ≤ φ.size
    | .const _ => le_rfl
    | .var _ => le_rfl
    | .xorList _ => Nat.le_add_right 1 _
    | .neg ψ => Nat.add_le_add_left (castConstAC02_size ψ) 1
    | .andList fs | .orList fs => Nat.add_le_add_left (castConstAC02List_size fs) 1

  private theorem castConstAC02List_size {n₁ n₂ : Nat} :
      ∀ fs : List (AC02Formula n₁),
        AC02Formula.size.sumSize (castConstAC02List (n₂ := n₂) fs) ≤ AC02Formula.size.sumSize fs
    | [] => le_rfl
    | f :: fs => Nat.add_le_add (castConstAC02_size f) (castConstAC02List_size fs)
end

mutual
  private theorem castConstAC02_eval {n₁ n₂ : Nat} (a₁ : Fin n₁ → Bool) (a₂ : Fin n₂ → Bool) :
      ∀ φ : AC02Formula n₁, isConstAC02 φ = true → (castConstAC02 (n₂ := n₂) φ).eval a₂ = φ.eval a₁
    | .const _, _ => rfl
    | .neg ψ, h => by
        dsimp only [castConstAC02, AC02Formula.eval]
        rw [castConstAC02_eval a₁ a₂ ψ h]
    | .andList fs, h => by
        dsimp only [castConstAC02, AC02Formula.eval]
        exact castConstAC02List_evalAnd a₁ a₂ fs
          (List.all_eq_true.mp ((isConstAC02List_eq_all fs).symm.trans h))
    | .orList fs, h => by
        dsimp only [castConstAC02, AC02Formula.eval]
        exact castConstAC02List_evalOr a₁ a₂ fs
          (List.all_eq_true.mp ((isConstAC02List_eq_all fs).symm.trans h))
    | .var _, h | .xorList _, h => by cases h

  private theorem castConstAC02List_evalAnd {n₁ n₂ : Nat} (a₁ : Fin n₁ → Bool) (a₂ : Fin n₂ → Bool) :
      ∀ fs : List (AC02Formula n₁), (∀ f ∈ fs, isConstAC02 f = true) →
        AC02Formula.eval.evalAnd a₂ (castConstAC02List (n₂ := n₂) fs) = AC02Formula.eval.evalAnd a₁ fs
    | [], _ => rfl
    | f :: fs, h => by
        dsimp only [castConstAC02List, AC02Formula.eval.evalAnd]
        rw [castConstAC02_eval a₁ a₂ f (h f List.mem_cons_self),
          castConstAC02List_evalAnd a₁ a₂ fs (fun g hg => h g (List.mem_cons_of_mem _ hg))]

  private theorem castConstAC02List_evalOr {n₁ n₂ : Nat} (a₁ : Fin n₁ → Bool) (a₂ : Fin n₂ → Bool) :
      ∀ fs : List (AC02Formula n₁), (∀ f ∈ fs, isConstAC02 f = true) →
        AC02Formula.eval.evalOr a₂ (castConstAC02List (n₂ := n₂) fs) = AC02Formula.eval.evalOr a₁ fs
    | [], _ => rfl
    | f :: fs, h => by
        dsimp only [castConstAC02List, AC02Formula.eval.evalOr]
        rw [castConstAC02_eval a₁ a₂ f (h f List.mem_cons_self),
          castConstAC02List_evalOr a₁ a₂ fs (fun g hg => h g (List.mem_cons_of_mem _ hg))]
end

mutual
  private theorem substAC02_const_preserved {n₁ n₂ : Nat} (σ : Fin n₁ → AC02Formula n₂) :
      ∀ φ : AC02Formula n₁, isConstAC02 φ = true → substAC02 σ φ = castConstAC02 φ
    | .const _, _ => rfl
    | .neg ψ, h => by dsimp only [substAC02, castConstAC02]; rw [substAC02_const_preserved σ ψ h]
    | .andList fs, h => by
        dsimp only [substAC02, castConstAC02]; congr 1
        exact substAC02_const_list_preserved σ fs
          (List.all_eq_true.mp ((isConstAC02List_eq_all fs).symm.trans h))
    | .orList fs, h => by
        dsimp only [substAC02, castConstAC02]; congr 1
        exact substAC02_const_list_preserved σ fs
          (List.all_eq_true.mp ((isConstAC02List_eq_all fs).symm.trans h))
    | .var _, h | .xorList _, h => by cases h

  private theorem substAC02_const_list_preserved {n₁ n₂ : Nat} (σ : Fin n₁ → AC02Formula n₂) :
      ∀ fs : List (AC02Formula n₁), (∀ f ∈ fs, isConstAC02 f = true) →
        substAC02.substList σ fs = castConstAC02List fs
    | [], _ => rfl
    | f :: fs, h => by
        dsimp only [substAC02.substList, castConstAC02List]
        rw [substAC02_const_preserved σ f (h f List.mem_cons_self),
          substAC02_const_list_preserved σ fs (fun g hg => h g (List.mem_cons_of_mem _ hg))]
end

private theorem pwTranslate_isSorted_isConst {n : Nat} :
    ∀ (ts : List NumTerm) (ρ : Nat → Nat), isConstAC02 (pwTranslate n ρ (isSortedForm ts)) = true
  | [], _ | [_], _ => rfl
  | _ :: b :: ts, ρ => by
      simp only [isSortedForm, pwTranslate, isConstAC02, isConstAC02List, Bool.and_true, Bool.true_and]
      exact pwTranslate_isSorted_isConst (b :: ts) ρ

private theorem pwTranslate_tupleContains_isConst {n : Nat} (v : NumTerm) :
    ∀ (ts : List NumTerm) (ρ : Nat → Nat),
      isConstAC02 (pwTranslate n ρ (tupleContainsForm v ts)) = true
  | [], _ => rfl
  | _ :: ts, ρ => by
      simp only [tupleContainsForm, pwTranslate, isConstAC02, isConstAC02List, Bool.and_true, Bool.true_and]
      exact pwTranslate_tupleContains_isConst v ts ρ

private theorem pwTranslate_tuplesShare_isConst {n : Nat} :
    ∀ (us ws : List NumTerm) (ρ : Nat → Nat),
      isConstAC02 (pwTranslate n ρ (tuplesShareForm us ws)) = true
  | [], _, _ => rfl
  | u :: us, ws, ρ => by
      simp only [tuplesShareForm, pwTranslate, isConstAC02, isConstAC02List, Bool.and_true, Bool.and_eq_true]
      exact ⟨pwTranslate_tupleContains_isConst u ws ρ, pwTranslate_tuplesShare_isConst us ws ρ⟩

private theorem pwTranslate_tuplesNeq_isConst {n : Nat} :
    ∀ (us ws : List NumTerm) (ρ : Nat → Nat),
      isConstAC02 (pwTranslate n ρ (tuplesNeqForm us ws)) = true
  | [], _, _ | _ :: _, [], _ => rfl
  | _ :: us, _ :: ws, ρ => by
      simp only [tuplesNeqForm, pwTranslate, isConstAC02, isConstAC02List, Bool.and_true, Bool.true_and]
      exact pwTranslate_tuplesNeq_isConst us ws ρ

private noncomputable def edgeOfCode (m B : Nat) (c : Fin (B ^ m)) :
    Option (Fin (combLists m B).length) :=
  if h : ∃ e : Fin (combLists m B).length, edgeCode m B e = c then some h.choose else none

private theorem edgeOfCode_edgeCode (m B : Nat) (e : Fin (combLists m B).length) :
    edgeOfCode m B (edgeCode m B e) = some e := by
  dsimp only [edgeOfCode]
  have hex : ∃ e', edgeCode m B e' = edgeCode m B e := ⟨e, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact congrArg some (edgeCode_inj m B hex.choose_spec)

private noncomputable def countCodeSubst (m B : Nat) (c : Fin (B ^ m)) :
    AC02Formula (combLists m B).length :=
  match edgeOfCode m B c with
  | none => .const false
  | some e => .var e

private theorem countCodeSubst_noXor (m B : Nat) (c : Fin (B ^ m)) :
    (countCodeSubst m B c).hasNoXor = true := by
  dsimp only [countCodeSubst]; cases edgeOfCode m B c <;> rfl

private theorem countCodeSubst_depth (m B : Nat) (c : Fin (B ^ m)) :
    (countCodeSubst m B c).depth ≤ 0 := by
  dsimp only [countCodeSubst]; cases edgeOfCode m B c <;> rfl

private theorem countCodeSubst_size (m B : Nat) (c : Fin (B ^ m)) :
    (countCodeSubst m B c).size ≤ 1 := by
  dsimp only [countCodeSubst]; cases edgeOfCode m B c <;> rfl

private theorem substAC02_andList_eq {n₁ n₂ : Nat} (σ : Fin n₁ → AC02Formula n₂)
    (fs : List (AC02Formula n₁)) :
    substAC02 σ (.andList fs) = .andList (fs.map (substAC02 σ)) := by
  have h : ∀ l : List (AC02Formula n₁), substAC02.substList σ l = l.map (substAC02 σ) := by
    intro l
    induction l with
    | nil => rfl
    | cons f rest ih => dsimp only [substAC02.substList]; rw [ih]; rfl
  dsimp only [substAC02]
  rw [h fs]

private theorem substAC02_orList_eq {n₁ n₂ : Nat} (σ : Fin n₁ → AC02Formula n₂)
    (fs : List (AC02Formula n₁)) :
    substAC02 σ (.orList fs) = .orList (fs.map (substAC02 σ)) := by
  have h : ∀ l : List (AC02Formula n₁), substAC02.substList σ l = l.map (substAC02 σ) := by
    intro l
    induction l with
    | nil => rfl
    | cons f rest ih => dsimp only [substAC02.substList]; rw [ih]; rfl
  dsimp only [substAC02]
  rw [h fs]

mutual
  private theorem eval_constAC02_eq {n : Nat} (a b : Fin n → Bool) :
      ∀ φ : AC02Formula n, isConstAC02 φ = true → φ.eval a = φ.eval b
    | .const _, _ => rfl
    | .neg ψ, h => by dsimp only [AC02Formula.eval]; rw [eval_constAC02_eq a b ψ h]
    | .andList fs, h => by
        dsimp only [AC02Formula.eval]
        exact eval_constAC02_evalAnd a b fs
          (List.all_eq_true.mp ((isConstAC02List_eq_all fs).symm.trans h))
    | .orList fs, h => by
        dsimp only [AC02Formula.eval]
        exact eval_constAC02_evalOr a b fs
          (List.all_eq_true.mp ((isConstAC02List_eq_all fs).symm.trans h))
    | .var _, h | .xorList _, h => by cases h

  private theorem eval_constAC02_evalAnd {n : Nat} (a b : Fin n → Bool) :
      ∀ fs : List (AC02Formula n), (∀ f ∈ fs, isConstAC02 f = true) →
        AC02Formula.eval.evalAnd a fs = AC02Formula.eval.evalAnd b fs
    | [], _ => rfl
    | f :: rest, hall => by
        dsimp only [AC02Formula.eval.evalAnd]
        rw [eval_constAC02_eq a b f (hall f List.mem_cons_self),
          eval_constAC02_evalAnd a b rest (fun g hg => hall g (List.mem_cons_of_mem _ hg))]

  private theorem eval_constAC02_evalOr {n : Nat} (a b : Fin n → Bool) :
      ∀ fs : List (AC02Formula n), (∀ f ∈ fs, isConstAC02 f = true) →
        AC02Formula.eval.evalOr a fs = AC02Formula.eval.evalOr b fs
    | [], _ => rfl
    | f :: rest, hall => by
        dsimp only [AC02Formula.eval.evalOr]
        rw [eval_constAC02_eq a b f (hall f List.mem_cons_self),
          eval_constAC02_evalOr a b rest (fun g hg => hall g (List.mem_cons_of_mem _ hg))]
end

private noncomputable def emitListAndR {n d maxSz : Nat} {cnf : CNF n}
    (stepBound : Nat) (b : AC0FregeBuilder cnf d maxSz) (fs : List (AC02Formula n))
    (emitItem : ∀ (k : Nat), (hk : k < fs.length) → (b' : AC0FregeBuilder cnf d maxSz) →
      { _r : VarRes b' ⟨[], [fs[k]'hk]⟩ stepBound // True })
    (_hnx : fs.all AC02Formula.hasNoXor = true)
    (hd : (⟨[], [.andList fs]⟩ : AC0Sequent n).depth ≤ d)
    (hs : (⟨[], [.andList fs]⟩ : AC0Sequent n).size ≤ maxSz) :
    { p : AC0FregeBuilder cnf d maxSz × Nat //
      (∀ i S, ac0FregeGet (ac0FregeRun [] b.steps) i = some S →
        ac0FregeGet (ac0FregeRun [] p.1.steps) i = some S) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some ⟨[], [.andList fs]⟩ ∧
      p.1.steps.length ≤ b.steps.length + fs.length * stepBound + 1 } := by
  have hloop : ∀ (k : Nat) (hk : k ≤ fs.length),
      { q : AC0FregeBuilder cnf d maxSz × List Nat //
        (∀ i S, ac0FregeGet (ac0FregeRun [] b.steps) i = some S →
          ac0FregeGet (ac0FregeRun [] q.1.steps) i = some S) ∧
        q.2.length = k ∧
        (∀ j : Nat, (hj : j < k) →
          ac0FregeGet (ac0FregeRun [] q.1.steps) (q.2.getD j 0) =
            some ⟨[], [fs[j]'(Nat.lt_of_lt_of_le hj hk)]⟩) ∧
        q.1.steps.length ≤ b.steps.length + k * stepBound } := by
    intro k
    induction k with
    | zero =>
        intro _; exact ⟨(b, []), fun _ _ h => h, rfl, (fun _ hj => by cases hj), Nat.le_add_right _ _⟩
    | succ k ih =>
        intro hk
        let r1 := ih (Nat.le_of_succ_le hk)
        let r2 := (emitItem k hk r1.1.1).1
        refine ⟨(r2.builder, r1.1.2 ++ [r2.idx]), ?_, ?_, ?_, ?_⟩
        · intro i S hi; exact r2.mono i S (r1.2.1 i S hi)
        · rw [List.length_append, List.length_singleton, r1.2.2.1]
        · intro j hj
          by_cases hjk : j < k
          · have hg : (r1.1.2 ++ [r2.idx]).getD j 0 = r1.1.2.getD j 0 := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by rw [r1.2.2.1]; exact hjk)]
            rw [hg]; exact r2.mono _ _ (r1.2.2.2.1 j hjk)
          · have hjeq : j = k := by omega
            subst j
            have hg : (r1.1.2 ++ [r2.idx]).getD k 0 = r2.idx := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [r1.2.2.1]),
                r1.2.2.1, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            rw [hg]; exact r2.get_eq
        · dsimp only
          have h1 := r1.2.2.2.2
          have h2 : r2.builder.steps.length ≤ r1.1.1.steps.length + stepBound := r2.len_le
          rw [Nat.add_mul, Nat.one_mul]; omega
  let rAll := hloop fs.length (Nat.le_refl _)
  have hv : (AC0FregeStep.andR rAll.1.2 fs [] []).isValid cnf (ac0FregeRun [] rAll.1.1.steps) = true := by
    dsimp only [AC0FregeStep.isValid]
    rw [decide_eq_true rAll.2.2.1]; simp only [List.all_nil, Bool.true_and, List.all_eq_true]
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    rw [List.length_zip, rAll.2.2.1, min_self] at hj
    simp only [List.getElem_zip]
    have hg := rAll.2.2.2.1 j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [rAll.2.2.1]; exact hj),
      Option.getD_some] at hg
    dsimp only [ac0FregeGet] at hg; rw [hg]; exact decide_eq_true rfl
  let rFin := pushSt rAll.1.1 (.andR rAll.1.2 fs [] []) hv hd hs
  exact ⟨(rFin.builder, rFin.idx), fun i S hi => rFin.mono i S (rAll.2.1 i S hi),
    rFin.get_eq, by rw [rFin.len_eq]; have := rAll.2.2.2.2; omega⟩

private theorem pwTranslate_isSorted_size {n : Nat} :
    ∀ (ts : List NumTerm) (ρ : Nat → Nat),
      (pwTranslate n ρ (isSortedForm ts)).size ≤ 2 * ts.length + 1
  | [], _ | [_], _ => by simp [isSortedForm, pwTranslate, AC02Formula.size]
  | _ :: b :: ts, ρ => by
      have ih := pwTranslate_isSorted_size (n := n) (b :: ts) ρ
      simp only [isSortedForm, pwTranslate, AC02Formula.size, AC02Formula.size.sumSize,
        List.length_cons] at ih ⊢
      omega

private theorem pwTranslate_tupleContains_size {n : Nat} (v : NumTerm) :
    ∀ (ts : List NumTerm) (ρ : Nat → Nat),
      (pwTranslate n ρ (tupleContainsForm v ts)).size ≤ 2 * ts.length + 1
  | [], _ => by simp [tupleContainsForm, pwTranslate, AC02Formula.size]
  | _ :: ts, ρ => by
      have ih := pwTranslate_tupleContains_size (n := n) v ts ρ
      simp only [tupleContainsForm, pwTranslate, AC02Formula.size, AC02Formula.size.sumSize,
        List.length_cons] at ih ⊢
      omega

private theorem pwTranslate_tuplesShare_size {n : Nat} :
    ∀ (us ws : List NumTerm) (ρ : Nat → Nat),
      (pwTranslate n ρ (tuplesShareForm us ws)).size ≤ us.length * (2 * ws.length + 3) + 1
  | [], _, _ => by simp [tuplesShareForm, pwTranslate, AC02Formula.size]
  | u :: us, ws, ρ => by
      have ih := pwTranslate_tuplesShare_size (n := n) us ws ρ
      have hc := pwTranslate_tupleContains_size (n := n) u ws ρ
      simp only [tuplesShareForm, pwTranslate, AC02Formula.size, AC02Formula.size.sumSize,
        List.length_cons] at ih hc ⊢
      rw [Nat.add_mul, Nat.one_mul]
      omega

private theorem pwTranslate_tuplesNeq_size {n : Nat} :
    ∀ (us ws : List NumTerm) (ρ : Nat → Nat),
      (pwTranslate n ρ (tuplesNeqForm us ws)).size ≤ 3 * us.length + 1
  | [], _, _ | _ :: _, [], _ => by
      simp [tuplesNeqForm, pwTranslate, AC02Formula.size]
  | _ :: us, _ :: ws, ρ => by
      have ih := pwTranslate_tuplesNeq_size (n := n) us ws ρ
      simp only [tuplesNeqForm, pwTranslate, AC02Formula.size, AC02Formula.size.sumSize,
        List.length_cons] at ih ⊢
      omega

private theorem foldl_sum_seqSize_lb {n : Nat} :
    ∀ (l : List (AC0Sequent n)) (acc : Nat),
      acc + l.length ≤ l.foldl (fun a S => a + S.size) acc
  | [], acc => by simp
  | S :: ss, acc => by
      have ih := foldl_sum_seqSize_lb ss (acc + S.size)
      have hS : 1 ≤ S.size := by dsimp only [AC0Sequent.size]; omega
      simp only [List.foldl_cons, List.length_cons] at ih ⊢
      omega

private theorem foldl_sum_seqSize_mem {n : Nat} :
    ∀ (l : List (AC0Sequent n)) (acc : Nat) {S : AC0Sequent n},
      S ∈ l → S.size ≤ l.foldl (fun a X => a + X.size) acc
  | [], _, _, h => by cases h
  | T :: ts, acc, S, h => by
      have hmono : ∀ (xs : List (AC0Sequent n)) (k : Nat),
          k ≤ xs.foldl (fun a X => a + X.size) k := fun xs => by
        induction xs with
        | nil => intro k; exact Nat.le_refl k
        | cons x xs ihx =>
            intro k; dsimp only [List.foldl_cons]
            exact le_trans (by omega) (ihx _)
      rcases List.mem_cons.mp h with rfl | hrest
      · exact le_trans (by omega : S.size ≤ acc + S.size) (hmono ts (acc + S.size))
      · exact foldl_sum_seqSize_mem ts (acc + T.size) hrest

private def substSeqCount {n₁ n₂ : Nat} (σ : Fin n₁ → AC02Formula n₂)
    (S : AC0Sequent n₁) : AC0Sequent n₂ :=
  ⟨S.lhs.map (substAC02 σ), S.rhs.map (substAC02 σ)⟩

private def substStepCount {n₁ n₂ : Nat} (σ : Fin n₁ → AC02Formula n₂) :
    AC0FregeStep n₁ → AC0FregeStep n₂
  | .ax φ => .ax (substAC02 σ φ)
  | .hyp _ => .ax (.const false)
  | .constFalseL => .constFalseL
  | .constTrueR => .constTrueR
  | .struct i Γ' Δ' => .struct i (Γ'.map (substAC02 σ)) (Δ'.map (substAC02 σ))
  | .cut i j φ Γ Δ =>
      .cut i j (substAC02 σ φ) (Γ.map (substAC02 σ)) (Δ.map (substAC02 σ))
  | .negL i φ Γ Δ =>
      .negL i (substAC02 σ φ) (Γ.map (substAC02 σ)) (Δ.map (substAC02 σ))
  | .negR i φ Γ Δ =>
      .negR i (substAC02 σ φ) (Γ.map (substAC02 σ)) (Δ.map (substAC02 σ))
  | .andL i k fs Γ Δ =>
      .andL i k (fs.map (substAC02 σ)) (Γ.map (substAC02 σ)) (Δ.map (substAC02 σ))
  | .andR idxs fs Γ Δ =>
      .andR idxs (fs.map (substAC02 σ)) (Γ.map (substAC02 σ)) (Δ.map (substAC02 σ))
  | .orL idxs fs Γ Δ =>
      .orL idxs (fs.map (substAC02 σ)) (Γ.map (substAC02 σ)) (Δ.map (substAC02 σ))
  | .orR i k fs Γ Δ =>
      .orR i k (fs.map (substAC02 σ)) (Γ.map (substAC02 σ)) (Δ.map (substAC02 σ))

private theorem substStepCount_sequent {n₁ n₂ : Nat} (σ : Fin n₁ → AC02Formula n₂)
    {s : AC0FregeStep n₁} (hnh : ∀ c, s ≠ .hyp c) :
    (substStepCount σ s).sequent = substSeqCount σ s.sequent := by
  cases s with
  | hyp c => exact False.elim (hnh c rfl)
  | ax _ | constFalseL | constTrueR | struct _ _ _ | cut _ _ _ _ _ | negL _ _ _ _
  | negR _ _ _ _ => rfl
  | andL i k fs Γ Δ =>
      dsimp only [substStepCount, substSeqCount, AC0FregeStep.sequent]
      rw [List.map_cons, substAC02_andList_eq]
  | andR idxs fs Γ Δ =>
      dsimp only [substStepCount, substSeqCount, AC0FregeStep.sequent]
      rw [List.map_cons, substAC02_andList_eq]
  | orL idxs fs Γ Δ =>
      dsimp only [substStepCount, substSeqCount, AC0FregeStep.sequent]
      rw [List.map_cons, substAC02_orList_eq]
  | orR i k fs Γ Δ =>
      dsimp only [substStepCount, substSeqCount, AC0FregeStep.sequent]
      rw [List.map_cons, substAC02_orList_eq]

private theorem substStepCount_run {n₁ n₂ : Nat} (σ : Fin n₁ → AC02Formula n₂) :
    ∀ (ss : List (AC0FregeStep n₁)) (prev : List (AC0Sequent n₁)),
      (∀ s ∈ ss, ∀ c, s ≠ .hyp c) →
      ac0FregeRun (prev.map (substSeqCount σ)) (ss.map (substStepCount σ)) =
        (ac0FregeRun prev ss).map (substSeqCount σ)
  | [], _, _ => rfl
  | s :: ss, prev, hnh => by
      rw [List.map_cons, ac0FregeRun, substStepCount_sequent σ (hnh s List.mem_cons_self),
        ← List.map_singleton, ← List.map_append]
      exact substStepCount_run σ ss (prev ++ [s.sequent])
        (fun t ht => hnh t (List.mem_cons_of_mem _ ht))

private theorem all_noXor_map_count {n₁ n₂ : Nat} (σ : Fin n₁ → AC02Formula n₂)
    (hσ : ∀ v, (σ v).hasNoXor = true) :
    ∀ fs : List (AC02Formula n₁), fs.all AC02Formula.hasNoXor = true →
      (fs.map (substAC02 σ)).all AC02Formula.hasNoXor = true
  | [], _ => rfl
  | f :: fs, h => by
      simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at h ⊢
      exact ⟨substAC02_hasNoXor σ hσ f h.1, all_noXor_map_count σ hσ fs h.2⟩

private theorem substStepCount_isValid {n₁ n₂ : Nat} {cnf' : CNF n₂}
    (σ : Fin n₁ → AC02Formula n₂) (hσ : ∀ v, (σ v).hasNoXor = true)
    (prev : List (AC0Sequent n₁)) {s : AC0FregeStep n₁}
    (hv : s.isValid ([] : CNF n₁) prev = true) :
    (substStepCount σ s).isValid cnf' (prev.map (substSeqCount σ)) = true := by
  cases s with
  | hyp c => simp [AC0FregeStep.isValid] at hv
  | ax φ =>
      dsimp only [substStepCount, AC0FregeStep.isValid] at hv ⊢
      exact substAC02_hasNoXor σ hσ φ hv
  | constFalseL | constTrueR => rfl
  | struct i Γ' Δ' =>
      dsimp only [substStepCount, AC0FregeStep.isValid] at hv ⊢
      cases hi : prev[i]? with
      | none => rw [hi] at hv; cases hv
      | some S =>
          rw [hi] at hv
          simp only [Bool.and_eq_true] at hv
          rw [List.getElem?_map, hi]
          simp only [Option.map_some, substSeqCount, Bool.and_eq_true, listSubsetBool_ac0_eq_true_iff] at hv ⊢
          refine ⟨⟨⟨?_, ?_⟩, all_noXor_map_count σ hσ Γ' hv.1.2⟩,
            all_noXor_map_count σ hσ Δ' hv.2⟩
          · intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
            exact List.mem_map_of_mem (hv.1.1.1 x hx)
          · intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
            exact List.mem_map_of_mem (hv.1.1.2 x hx)
  | cut i j φ Γ Δ =>
      dsimp only [substStepCount, AC0FregeStep.isValid] at hv ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.getElem?_map] at hv ⊢
      exact ⟨by rw [hv.1]; rfl, by rw [hv.2]; rfl⟩
  | negL i φ Γ Δ | negR i φ Γ Δ =>
      dsimp only [substStepCount, AC0FregeStep.isValid] at hv ⊢
      simp only [decide_eq_true_eq, List.getElem?_map] at hv ⊢
      rw [hv]; rfl
  | andL i k fs Γ Δ =>
      dsimp only [substStepCount, AC0FregeStep.isValid] at hv ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.getElem?_map] at hv ⊢
      have hk : k < fs.length := hv.1.1
      refine ⟨⟨by rw [List.length_map]; exact hk, all_noXor_map_count σ hσ fs hv.1.2⟩, ?_⟩
      rw [hv.2]
      simp only [substSeqCount, Option.map_some, Option.some.injEq, AC0Sequent.mk.injEq,
        List.cons.injEq, and_true, true_and]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk,
        Option.map_some, Option.getD_some, List.map_cons]
  | orR i k fs Γ Δ =>
      dsimp only [substStepCount, AC0FregeStep.isValid] at hv ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.getElem?_map] at hv ⊢
      have hk : k < fs.length := hv.1.1
      refine ⟨⟨by rw [List.length_map]; exact hk, all_noXor_map_count σ hσ fs hv.1.2⟩, ?_⟩
      rw [hv.2]
      simp only [substSeqCount, Option.map_some, Option.some.injEq, AC0Sequent.mk.injEq,
        List.cons.injEq, and_true, true_and]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk,
        Option.map_some, Option.getD_some, List.map_cons]
  | andR idxs fs Γ Δ =>
      dsimp only [substStepCount, AC0FregeStep.isValid] at hv ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
      refine ⟨⟨⟨by simpa using hv.1.1.1,
        all_noXor_map_count σ hσ Γ hv.1.1.2⟩, all_noXor_map_count σ hσ Δ hv.1.2⟩, ?_⟩
      have hzip := hv.2
      clear hv
      induction idxs generalizing fs with
      | nil => rfl
      | cons ix rest ih =>
          cases fs with
          | nil => rfl
          | cons f fs' =>
              simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
                decide_eq_true_eq, List.getElem?_map] at hzip ⊢
              exact ⟨by rw [hzip.1]; rfl, by simpa only [List.getElem?_map] using ih fs' hzip.2⟩
  | orL idxs fs Γ Δ =>
      dsimp only [substStepCount, AC0FregeStep.isValid] at hv ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
      refine ⟨⟨⟨by simpa using hv.1.1.1,
        all_noXor_map_count σ hσ Γ hv.1.1.2⟩, all_noXor_map_count σ hσ Δ hv.1.2⟩, ?_⟩
      have hzip := hv.2
      clear hv
      induction idxs generalizing fs with
      | nil => rfl
      | cons ix rest ih =>
          cases fs with
          | nil => rfl
          | cons f fs' =>
              simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
                decide_eq_true_eq, List.getElem?_map] at hzip ⊢
              exact ⟨by rw [hzip.1]; rfl, by simpa only [List.getElem?_map] using ih fs' hzip.2⟩

private noncomputable def substEmptyDeriv {n₁ n₂ d : Nat} {target : AC0Sequent n₁}
    (σ : Fin n₁ → AC02Formula n₂) (hσ_nx : ∀ v, (σ v).hasNoXor = true)
    (hσ_d : ∀ v, (σ v).depth ≤ 0) (hσ_s : ∀ v, (σ v).size ≤ 1)
    (cnf' : CNF n₂) (D : AC0FregeDerivation ([] : CNF n₁) d target) :
    { D' : AC0FregeDerivation cnf' d (substSeqCount σ target) //
      D'.steps.length = D.steps.length ∧ D'.symbolSize ≤ D.symbolSize } := by
  have hsteps_valid_nohyp : ∀ (ss : List (AC0FregeStep n₁)) (prev : List (AC0Sequent n₁)),
      ac0FregeStepsValid ([] : CNF n₁) prev ss = true →
      (∀ s ∈ ss, ∀ c, s ≠ .hyp c) ∧
      ac0FregeStepsValid cnf' (prev.map (substSeqCount σ)) (ss.map (substStepCount σ)) = true := by
    intro ss
    induction ss with
    | nil => intro prev _; exact ⟨(fun _ h => by cases h), rfl⟩
    | cons s ss ih =>
        intro prev hv
        dsimp only [ac0FregeStepsValid] at hv
        rw [Bool.and_eq_true] at hv
        have hs_nh : ∀ c, s ≠ .hyp c := fun c h => by
          subst h; simp [AC0FregeStep.isValid] at hv
        obtain ⟨hrest_nh, hrest_v⟩ := ih (prev ++ [s.sequent]) hv.2
        refine ⟨fun t ht => ?_, ?_⟩
        · rcases List.mem_cons.mp ht with rfl | h
          · exact hs_nh
          · exact hrest_nh t h
        · rw [List.map_cons, ac0FregeStepsValid, Bool.and_eq_true]
          refine ⟨substStepCount_isValid σ hσ_nx prev hv.1, ?_⟩
          rw [substStepCount_sequent σ hs_nh, ← List.map_singleton, ← List.map_append]
          exact hrest_v
  obtain ⟨hnh, hv'⟩ := hsteps_valid_nohyp D.steps [] D.valid
  have hrun : ac0FregeRun [] (D.steps.map (substStepCount σ)) =
      (ac0FregeRun [] D.steps).map (substSeqCount σ) :=
    substStepCount_run σ D.steps [] hnh
  have hseq_d : ∀ S : AC0Sequent n₁, (substSeqCount σ S).depth ≤ S.depth := fun S => by
    have hmax : ∀ (l : List (AC02Formula n₁)),
        AC02Formula.depth.maxDepth (l.map (substAC02 σ)) ≤ AC02Formula.depth.maxDepth l := by
      intro l; induction l with
      | nil => exact Nat.le_refl _
      | cons f fs ih =>
          have hf := substAC02_depth_le σ 0 hσ_d f
          dsimp only [List.map_cons, AC02Formula.depth.maxDepth]
          exact Nat.max_le.mpr ⟨le_trans hf (Nat.le_max_left _ _), le_trans ih (Nat.le_max_right _ _)⟩
    exact Nat.max_le.mpr ⟨le_trans (hmax S.lhs) (Nat.le_max_left _ _),
      le_trans (hmax S.rhs) (Nat.le_max_right _ _)⟩
  have hseq_s : ∀ S : AC0Sequent n₁, (substSeqCount σ S).size ≤ S.size := fun S => by
    have hsum : ∀ (l : List (AC02Formula n₁)),
        AC02Formula.size.sumSize (l.map (substAC02 σ)) ≤ AC02Formula.size.sumSize l := by
      intro l; induction l with
      | nil => exact Nat.le_refl _
      | cons f fs ih =>
          have hf := substAC02_size_le σ 1 (Nat.le_refl 1) hσ_s f
          rw [Nat.mul_one] at hf
          dsimp only [List.map_cons, AC02Formula.size.sumSize]
          exact Nat.add_le_add hf ih
    dsimp only [substSeqCount, AC0Sequent.size]
    exact Nat.succ_le_succ (Nat.add_le_add (hsum S.lhs) (hsum S.rhs))
  have hfold_d : ∀ (l : List (AC0Sequent n₁)) {a b : Nat}, a ≤ b →
      (l.map (substSeqCount σ)).foldl (fun acc S => max acc S.depth) a ≤
        l.foldl (fun acc S => max acc S.depth) b := by
    intro l; induction l with
    | nil => intro _ _ h; exact h
    | cons S ss ih =>
        intro a b h
        dsimp only [List.map_cons, List.foldl_cons]
        have hS := hseq_d S
        exact ih (Nat.max_le.mpr ⟨le_trans h (Nat.le_max_left _ _),
          le_trans hS (Nat.le_max_right _ _)⟩)
  have hfold_s : ∀ (l : List (AC0Sequent n₁)) {a b : Nat}, a ≤ b →
      (l.map (substSeqCount σ)).foldl (fun acc S => acc + S.size) a ≤
        l.foldl (fun acc S => acc + S.size) b := by
    intro l; induction l with
    | nil => intro _ _ h; exact h
    | cons S ss ih =>
        intro a b h
        dsimp only [List.map_cons, List.foldl_cons]
        have hS := hseq_s S
        exact ih (Nat.add_le_add h hS)
  have hne' : D.steps.map (substStepCount σ) ≠ [] := by
    intro h; rw [List.map_eq_nil_iff] at h; exact D.nonempty h
  have hlast' : (ac0FregeRun [] (D.steps.map (substStepCount σ))).getD
      ((D.steps.map (substStepCount σ)).length - 1) ⟨[], []⟩ = substSeqCount σ target := by
    have hlt : D.steps.length - 1 < (ac0FregeRun [] D.steps).length := by
      rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]
      exact Nat.sub_lt (List.length_pos_of_ne_nil D.nonempty) Nat.one_pos
    rw [hrun, List.length_map, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
    have hl := D.last_eq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hl
    rw [hl]
  refine ⟨{
    steps := D.steps.map (substStepCount σ)
    valid := hv'
    nonempty := hne'
    last_eq := hlast'
    depth_le := by rw [hrun]; exact le_trans (hfold_d _ (Nat.le_refl 0)) D.depth_le
    no_xor := by
      rw [hrun, List.all_eq_true]
      intro T hT
      obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hT
      exact substSeq_hasNoXor σ hσ_nx (List.all_eq_true.mp D.no_xor S hS)
  }, List.length_map _, ?_⟩
  dsimp only [AC0FregeDerivation.symbolSize]
  rw [hrun]
  exact Nat.succ_le_succ (hfold_s _ (Nat.le_refl 0))

private theorem mem_completeInc_exists {m B : Nat} {v : Fin B} {e : Fin (combLists m B).length}
    (he : e ∈ completeInc m B v) :
    ∃ idx : Fin (completeInc m B v).length, (completeInc m B v).get idx = e := by
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp he
  exact ⟨⟨k, hk⟩, hget⟩

private theorem assignList_append (ρ : Nat → Nat) :
    ∀ (l₁ l₂ : List (Nat × Nat)),
      assignList ρ (l₁ ++ l₂) = assignList (assignList ρ l₁) l₂
  | [], _ => rfl
  | (x, v) :: rest, l₂ => assignList_append (updateEnv ρ x v) rest l₂

private noncomputable def emitBAllVars {N E d maxSz : Nat} {cnf : CNF E}
    (σ : Fin N → AC02Formula E) (hσ_nx : ∀ v, (σ v).hasNoXor = true)
    (hσ_d : ∀ v, (σ v).depth ≤ 0) (hσ_s : ∀ v, (σ v).size ≤ 1)
    (B E_exp : Nat) (bTerm : NumTerm) (φ : SigmaB0Form) (leafBound : Nat) (hlpos : 1 ≤ leafBound)
    (hBN : B ≤ N + 2) (hmaxSz : (N + 2) ^ E_exp + 4 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz) :
    (xs : List Nat) → (ρ : Nat → Nat) →
    (hb_gt : ∀ x ∈ xs, bTerm.maxVar < x) →
    (hb_ev : bTerm.evalLen ρ (singleLen N) = B) →
    (hq : (bAllVars xs bTerm φ).qdepth ≤ d) →
    (hsz : (bAllVars xs bTerm φ).sizeExp ≤ E_exp) →
    (hρ : ∀ y, ρ y ≤ N + 2) →
    (emitLeaf : ∀ (vs : List Nat), vs.length = xs.length → (∀ u ∈ vs, u < B) →
      (b' : AC0FregeBuilder cnf d maxSz) →
      { _r : VarRes b' ⟨[], [substAC02 σ (pwTranslate N (assignList ρ (xs.zip vs)) φ)]⟩
          leafBound // True }) →
    { p : AC0FregeBuilder cnf d maxSz × Nat //
      (∀ i S, ac0FregeGet (ac0FregeRun [] b.steps) i = some S →
        ac0FregeGet (ac0FregeRun [] p.1.steps) i = some S) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
        some ⟨[], [substAC02 σ (pwTranslate N ρ (bAllVars xs bTerm φ))]⟩ ∧
      p.1.steps.length ≤ b.steps.length + (B + 1) ^ xs.length * leafBound }
  | [], ρ, _, _, _, _, _, emitLeaf => by
      let r := (emitLeaf [] rfl (fun _ h => by cases h) b).1
      exact ⟨(r.builder, r.idx), r.mono, r.get_eq,
        by dsimp only; rw [List.length_nil, Nat.pow_zero, Nat.one_mul]; exact r.len_le⟩
  | x :: xs', ρ, hb_gt, hb_ev, hq, hsz, hρ, emitLeaf => by
      let fs := (List.range B).map fun v =>
        substAC02 σ (pwTranslate N (updateEnv ρ x v) (bAllVars xs' bTerm φ))
      have hform : substAC02 σ (pwTranslate N ρ (bAllVars (x :: xs') bTerm φ)) = .andList fs := by
        dsimp only [bAllVars, List.foldr_cons, pwTranslate]
        rw [hb_ev, substAC02_andList_eq, List.map_map]
        rfl
      have hfs_nx : fs.all AC02Formula.hasNoXor = true := by
        rw [List.all_eq_true]; intro f hf
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
        exact substAC02_hasNoXor σ hσ_nx _ (pwTranslate_hasNoXor N _ _)
      have hq' : (bAllVars xs' bTerm φ).qdepth ≤ d := by
        dsimp only [bAllVars, List.foldr_cons, SigmaB0Form.qdepth] at hq ⊢; omega
      have hsz' : (bAllVars xs' bTerm φ).sizeExp ≤ E_exp := by
        dsimp only [bAllVars, List.foldr_cons, SigmaB0Form.sizeExp] at hsz ⊢
        have hp := bTerm.polyExp_pos
        have h1 : (List.foldr (fun x acc => SigmaB0Form.bAll x bTerm acc) φ xs').sizeExp + 1 ≤
            bTerm.polyExp * ((List.foldr (fun x acc => SigmaB0Form.bAll x bTerm acc) φ xs').sizeExp + 1) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hfs_len : fs.length = B := by simp [fs]
      have hd_and : (⟨[], [.andList fs]⟩ : AC0Sequent E).depth ≤ d := by
        rw [← hform]
        dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]
        have h1 := substAC02_depth_le σ 0 hσ_d (pwTranslate N ρ (bAllVars (x :: xs') bTerm φ))
        have h2 := pwTranslate_depth_le N (bAllVars (x :: xs') bTerm φ) ρ
        rw [Nat.zero_max]
        omega
      have hs_and : (⟨[], [.andList fs]⟩ : AC0Sequent E).size ≤ maxSz := by
        rw [← hform]
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
        have h1 := substAC02_size_le σ 1 (Nat.le_refl 1) hσ_s
          (pwTranslate N ρ (bAllVars (x :: xs') bTerm φ))
        have h2 := pwTranslate_size_le_pow N (bAllVars (x :: xs') bTerm φ) (N + 2) (le_refl _) ρ hρ
        have h3 : (N + 2) ^ (bAllVars (x :: xs') bTerm φ).sizeExp ≤ (N + 2) ^ E_exp :=
          Nat.pow_le_pow_right (by omega) hsz
        omega
      have hlpos_rec : 1 ≤ (B + 1) ^ xs'.length * leafBound :=
        Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) hlpos
      let rL := emitListAndR ((B + 1) ^ xs'.length * leafBound) b fs (fun k hk b' => by
        have hkB : k < B := by simpa [fs] using hk
        have hget : fs[k]'hk =
            substAC02 σ (pwTranslate N (updateEnv ρ x k) (bAllVars xs' bTerm φ)) := by
          dsimp only [fs]; simp [hkB]
        let rsub := emitBAllVars σ hσ_nx hσ_d hσ_s B E_exp bTerm φ leafBound hlpos hBN hmaxSz
          b' xs' (updateEnv ρ x k) (fun y hy => hb_gt y (List.mem_cons_of_mem _ hy))
          (by rw [evalLen_update_above _ _ _ _ _ (hb_gt x List.mem_cons_self)]; exact hb_ev)
          hq' hsz' (fun y => by
            dsimp only [updateEnv]; split_ifs; exact le_trans (by omega) hBN; exact hρ y)
          (fun vs hlen hbd b'' => by
            have hres := emitLeaf (k :: vs) (by simp [hlen]) (fun u hu => by
              rcases List.mem_cons.mp hu with rfl | hu'; exact hkB; exact hbd u hu') b''
            exact ⟨by simpa [assignList] using hres.1, trivial⟩)
        exact ⟨{
          builder := rsub.1.1
          idx := rsub.1.2
          mono := rsub.2.1
          get_eq := by rw [hget]; exact rsub.2.2.1
          len_le := rsub.2.2.2
        }, trivial⟩) hfs_nx hd_and hs_and
      refine ⟨rL.1, rL.2.1, by rw [hform]; exact rL.2.2.1, ?_⟩
      have hlen : rL.1.1.steps.length ≤
          b.steps.length + B * ((B + 1) ^ xs'.length * leafBound) + 1 := by
        calc rL.1.1.steps.length
            ≤ b.steps.length + fs.length * ((B + 1) ^ xs'.length * leafBound) + 1 := rL.2.2.2
          _ = b.steps.length + B * ((B + 1) ^ xs'.length * leafBound) + 1 := by rw [hfs_len]
      have hpow : (B + 1) ^ (x :: xs').length * leafBound =
          (B + 1) * ((B + 1) ^ xs'.length * leafBound) := by
        dsimp only [List.length_cons]
        rw [Nat.pow_succ', Nat.mul_assoc]
      rw [hpow, Nat.add_mul, Nat.one_mul]
      omega

private noncomputable def emitBExVarsOne {N E d maxSz : Nat} {cnf : CNF E}
    (σ : Fin N → AC02Formula E) (hσ_nx : ∀ v, (σ v).hasNoXor = true)
    (hσ_d : ∀ v, (σ v).depth ≤ 0) (hσ_s : ∀ v, (σ v).size ≤ 1)
    (B E_exp : Nat) (bTerm : NumTerm) (φ : SigmaB0Form)
    (Γ : List (AC02Formula E)) (hΓ_d : AC02Formula.depth.maxDepth Γ ≤ d)
    (hΓ_sz : AC02Formula.size.sumSize Γ + (N + 2) ^ E_exp + 4 ≤ maxSz)
    (hBN : B ≤ N + 2)
    (b : AC0FregeBuilder cnf d maxSz) :
    (xs : List Nat) → (vs : List Nat) → (ρ : Nat → Nat) →
    (idx0 : Nat) →
    (hlen : vs.length = xs.length) →
    (hvs : ∀ u ∈ vs, u < B) →
    (hb_gt : ∀ x ∈ xs, bTerm.maxVar < x) →
    (hb_ev : bTerm.evalLen ρ (singleLen N) = B) →
    (hq : (bExVars xs bTerm φ).qdepth ≤ d) →
    (hsz : (bExVars xs bTerm φ).sizeExp ≤ E_exp) →
    (hρ : ∀ y, ρ y ≤ N + 2) →
    (hi0 : ac0FregeGet (ac0FregeRun [] b.steps) idx0 =
      some ⟨Γ, [substAC02 σ (pwTranslate N (assignList ρ (xs.zip vs)) φ)]⟩) →
    { _r : VarRes b ⟨Γ, [substAC02 σ (pwTranslate N ρ (bExVars xs bTerm φ))]⟩ xs.length // True }
  | [], vs, ρ, idx0, hlen, _, _, _, _, _, _, hi0 => by
      cases vs with
      | nil =>
          exact ⟨{
            builder := b
            idx := idx0
            mono := fun _ _ h => h
            get_eq := by simpa [assignList, bExVars] using hi0
            len_le := Nat.le_refl _
          }, trivial⟩
      | cons _ _ => simp at hlen
  | x :: xs', vs, ρ, idx0, hlen, hvs, hb_gt, hb_ev, hq, hsz, hρ, hi0 => by
      cases vs with
      | nil => simp at hlen
      | cons v vs' =>
          have hvB : v < B := hvs v List.mem_cons_self
          have hq' : (bExVars xs' bTerm φ).qdepth ≤ d := by
            dsimp only [bExVars, List.foldr_cons, SigmaB0Form.qdepth] at hq ⊢; omega
          have hsz' : (bExVars xs' bTerm φ).sizeExp ≤ E_exp := by
            dsimp only [bExVars, List.foldr_cons, SigmaB0Form.sizeExp] at hsz ⊢
            have hp := bTerm.polyExp_pos
            have h1 : (List.foldr (fun x acc => SigmaB0Form.bEx x bTerm acc) φ xs').sizeExp + 1 ≤
                bTerm.polyExp * ((List.foldr (fun x acc => SigmaB0Form.bEx x bTerm acc) φ xs').sizeExp + 1) :=
              Nat.le_mul_of_pos_left _ (by omega)
            omega
          let r1 := (emitBExVarsOne σ hσ_nx hσ_d hσ_s B E_exp bTerm φ Γ hΓ_d hΓ_sz hBN
            b xs' vs' (updateEnv ρ x v) idx0 (by simpa using hlen)
            (fun u hu => hvs u (List.mem_cons_of_mem _ hu))
            (fun y hy => hb_gt y (List.mem_cons_of_mem _ hy))
            (by rw [evalLen_update_above _ _ _ _ _ (hb_gt x List.mem_cons_self)]; exact hb_ev)
            hq' hsz' (fun y => by
              dsimp only [updateEnv]; split_ifs; exact le_trans (by omega) hBN; exact hρ y)
            (by simpa [assignList] using hi0)).1
          let fs := (List.range B).map fun u =>
            substAC02 σ (pwTranslate N (updateEnv ρ x u) (bExVars xs' bTerm φ))
          have hform : substAC02 σ (pwTranslate N ρ (bExVars (x :: xs') bTerm φ)) = .orList fs := by
            dsimp only [bExVars, List.foldr_cons, pwTranslate]
            rw [hb_ev, substAC02_orList_eq, List.map_map]
            rfl
          have hv_len : v < fs.length := by simp [fs, hvB]
          have hfs_nx : fs.all AC02Formula.hasNoXor = true := by
            rw [List.all_eq_true]; intro f hf
            obtain ⟨u, _, rfl⟩ := List.mem_map.mp hf
            exact substAC02_hasNoXor σ hσ_nx _ (pwTranslate_hasNoXor N _ _)
          have hgetv : fs.getD v (.const false) =
              substAC02 σ (pwTranslate N (updateEnv ρ x v) (bExVars xs' bTerm φ)) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv_len, Option.getD_some]
            dsimp only [fs]; simp [hvB]
          have hd_or : (⟨Γ, .orList fs :: []⟩ : AC0Sequent E).depth ≤ d := by
            rw [← hform]
            dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]
            have h1 := substAC02_depth_le σ 0 hσ_d (pwTranslate N ρ (bExVars (x :: xs') bTerm φ))
            have h2 := pwTranslate_depth_le N (bExVars (x :: xs') bTerm φ) ρ
            rw [Nat.max_zero]
            exact Nat.max_le.mpr ⟨hΓ_d, by omega⟩
          have hs_or : (⟨Γ, .orList fs :: []⟩ : AC0Sequent E).size ≤ maxSz := by
            rw [← hform]
            dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
            have h1 := substAC02_size_le σ 1 (Nat.le_refl 1) hσ_s
              (pwTranslate N ρ (bExVars (x :: xs') bTerm φ))
            have h2 := pwTranslate_size_le_pow N (bExVars (x :: xs') bTerm φ) (N + 2) (le_refl _) ρ hρ
            have h3 : (N + 2) ^ (bExVars (x :: xs') bTerm φ).sizeExp ≤ (N + 2) ^ E_exp :=
              Nat.pow_le_pow_right (by omega) hsz
            omega
          let r2 := pushOrR r1.builder r1.idx v fs Γ [] hv_len hfs_nx
            (by rw [hgetv]; exact r1.get_eq) hd_or hs_or
          exact ⟨{
            builder := r2.builder
            idx := r2.idx
            mono := fun k S hk => r2.mono k S (r1.mono k S hk)
            get_eq := by rw [hform]; exact r2.get_eq
            len_le := by rw [r2.len_eq]; have := r1.len_le; dsimp only [List.length_cons]; omega
          }, trivial⟩

private theorem singleStr_lengthFun (w : Word) {N : Nat} (hw : w.length = N) :
    (fun X => (singleStr w X).length) = singleLen N :=
  funext fun X => by by_cases hX : X = 0 <;> simp [singleStr, singleLen, hX, hw]

private theorem numTerm_eval_singleStr_eq (w : Word) {N : Nat} (hw : w.length = N) (ρ : Nat → Nat) :
    NumTerm.eval ρ (singleStr w) = NumTerm.evalLen ρ (singleLen N) :=
  funext fun t => by
    dsimp only [NumTerm.eval]
    rw [singleStr_lengthFun w hw]

private theorem eval_pw_isSorted {N : Nat} (ρ : Nat → Nat) (ts : List NumTerm) :
    (pwTranslate N ρ (isSortedForm ts)).eval (fun _ => false) =
      decide ((ts.map (NumTerm.evalLen ρ (singleLen N))).Pairwise (· < ·)) := by
  let w := List.replicate N false
  have hw : w.length = N := List.length_replicate
  have h1 := eval_constAC02_eq (fun _ => false) (ConstructiveKarpLipton.wordAssignment w)
    (pwTranslate N ρ (isSortedForm ts)) (pwTranslate_isSorted_isConst ts ρ)
  rw [h1, eval_pwTranslate_word hw]
  have hs := satSigmaB0_isSortedForm ts ρ (singleStr w)
  rw [numTerm_eval_singleStr_eq w hw ρ] at hs
  exact hs

private theorem eval_pw_tupleContains {N : Nat} (ρ : Nat → Nat) (v : NumTerm) (ts : List NumTerm) :
    (pwTranslate N ρ (tupleContainsForm v ts)).eval (fun _ => false) =
      decide (v.evalLen ρ (singleLen N) ∈ ts.map (NumTerm.evalLen ρ (singleLen N))) := by
  let w := List.replicate N false
  have hw : w.length = N := List.length_replicate
  have h1 := eval_constAC02_eq (fun _ => false) (ConstructiveKarpLipton.wordAssignment w)
    (pwTranslate N ρ (tupleContainsForm v ts)) (pwTranslate_tupleContains_isConst v ts ρ)
  rw [h1, eval_pwTranslate_word hw]
  have hs := satSigmaB0_tupleContainsForm v ts ρ (singleStr w)
  rw [numTerm_eval_singleStr_eq w hw ρ] at hs
  exact hs

private theorem eval_pw_tuplesShare {N : Nat} (ρ : Nat → Nat) (us ws : List NumTerm) :
    (pwTranslate N ρ (tuplesShareForm us ws)).eval (fun _ => false) =
      decide (∃ x ∈ us.map (NumTerm.evalLen ρ (singleLen N)),
        x ∈ ws.map (NumTerm.evalLen ρ (singleLen N))) := by
  let w := List.replicate N false
  have hw : w.length = N := List.length_replicate
  have h1 := eval_constAC02_eq (fun _ => false) (ConstructiveKarpLipton.wordAssignment w)
    (pwTranslate N ρ (tuplesShareForm us ws)) (pwTranslate_tuplesShare_isConst us ws ρ)
  rw [h1, eval_pwTranslate_word hw]
  have hs := satSigmaB0_tuplesShareForm us ws ρ (singleStr w)
  rw [numTerm_eval_singleStr_eq w hw ρ] at hs
  exact hs

private theorem eval_pw_tuplesNeq {N : Nat} (ρ : Nat → Nat) (us ws : List NumTerm)
    (hlen : us.length = ws.length) :
    (pwTranslate N ρ (tuplesNeqForm us ws)).eval (fun _ => false) =
      decide (us.map (NumTerm.evalLen ρ (singleLen N)) ≠ ws.map (NumTerm.evalLen ρ (singleLen N))) := by
  let w := List.replicate N false
  have hw : w.length = N := List.length_replicate
  have h1 := eval_constAC02_eq (fun _ => false) (ConstructiveKarpLipton.wordAssignment w)
    (pwTranslate N ρ (tuplesNeqForm us ws)) (pwTranslate_tuplesNeq_isConst us ws ρ)
  rw [h1, eval_pwTranslate_word hw]
  have hs := satSigmaB0_tuplesNeqForm us ws ρ (singleStr w) hlen
  rw [numTerm_eval_singleStr_eq w hw ρ] at hs
  exact hs

/-- **Unconditional Independence `V⁰ ⊬ Count_m` (`∀ m ≥ 2`):**
the closed `Σ^B_0` counting sentence `countSigmaB0Form m` holds in every standard finite model
(`countSigmaB0Form_true_standard`), yet is unconditionally unprovable in `V⁰`
(`IsEmpty (V0Proof [] [countSigmaB0Form m])`). -/
theorem v0_cannot_prove_count_m (m : Nat) (hm : 2 ≤ m) :
    IsEmpty (V0Proof [] [countSigmaB0Form m]) := by
  refine ⟨fun π => ?_⟩
  obtain ⟨d, k_pw, hD⟩ := paris_wilkie_v0_proof_to_ac0_frege π
  let S_exp := (countSigmaB0Form m).sizeExp + 8
  let E_max := max k_pw S_exp + 1
  let d' := max d ((countSigmaB0Form m).qdepth + 6)
  let D_tot := 2 * m * E_max + 2 * m + 4
  let C_tot := (2 ^ E_max + 2 ^ (2 * m) * (8 * m * m + 16 * m + 150)) * 8 * 2 ^ E_max + 10
  obtain ⟨n, hn1, hlb⟩ := countCompleteCNF_ac0Frege_superpoly_lower_bound m d' D_tot C_tot hm
  let B := m * n + 1
  let N := B ^ m
  let E := (combLists m B).length
  let cnf := countCompleteCNF m B
  let σ := countCodeSubst m B
  have hB3 : 3 ≤ B := by dsimp only [B]; nlinarith
  have hm_ne : m ≠ 0 := by omega
  have hn_lt_B : n < B := by dsimp only [B]; nlinarith
  have hB_le_N : B ≤ N := Nat.le_self_pow hm_ne B
  have hn_lt_N : n < N := lt_of_lt_of_le hn_lt_B hB_le_N
  have hBN : B ≤ N + 2 := le_trans hB_le_N (Nat.le_add_right _ 2)
  have hEN : E ≤ N := by
    dsimp only [E, N]; rw [combLists_length]; exact choose_le_pow_self B m
  let maxSz := (N + 2) ^ k_pw + 4 * (N + 2) ^ S_exp + 100
  have hS_maxSz : (N + 2) ^ (countSigmaB0Form m).sizeExp + 2 * E + 20 ≤ maxSz := by
    have hpow1 : (N + 2) ^ (countSigmaB0Form m).sizeExp ≤ (N + 2) ^ S_exp :=
      Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ 8)
    have hpow2 : (N + 2) ^ 8 ≤ (N + 2) ^ S_exp :=
      Nat.pow_le_pow_right (by omega) (Nat.le_add_left 8 _)
    have h256 : 256 ≤ (N + 2) ^ 8 :=
      Nat.le_trans (by decide : 256 ≤ 5 ^ 8) (Nat.pow_le_pow_left (by omega : 5 ≤ N + 2) 8)
    have hEN2 : E ≤ (N + 2) ^ S_exp :=
      le_trans hEN (le_trans (Nat.le_self_pow (by omega : S_exp ≠ 0) (N + 2) |>.trans' (by omega)) (le_refl _))
    dsimp only [maxSz]; omega
  obtain ⟨D, hD_sz⟩ := hD N
  have hD_sub := substEmptyDeriv σ (countCodeSubst_noXor m B) (countCodeSubst_depth m B)
    (countCodeSubst_size m B) cnf D
  let D' := hD_sub.1
  have hD'_sz_le : D'.symbolSize ≤ (N + 2) ^ k_pw := le_trans hD_sub.2.2 hD_sz
  have hD'_len_le : D'.steps.length ≤ (N + 2) ^ k_pw := by
    have hlen := foldl_sum_seqSize_lb (ac0FregeRun [] D'.steps) 0
    rw [ac0FregeRun_length, List.length_nil, Nat.zero_add, Nat.zero_add] at hlen
    dsimp only [AC0FregeDerivation.symbolSize] at hD'_sz_le
    omega
  let b0 : AC0FregeBuilder cnf d' maxSz :=
    { steps := D'.steps
      valid := D'.valid
      depth_le := fun S hS => by
        have hfold_elem : ∀ (xs : List (AC0Sequent E)) (acc : Nat),
            xs.foldl (fun a X => max a X.depth) acc ≤ d → S ∈ xs → S.depth ≤ d := by
          intro xs
          induction xs with
          | nil => intro _ _ h; cases h
          | cons T ts ih =>
              intro acc hle hmem
              dsimp only [List.foldl_cons] at hle
              have hm : ∀ (ys : List (AC0Sequent E)) (k : Nat),
                  k ≤ ys.foldl (fun a X => max a X.depth) k := by
                intro ys
                induction ys with
                | nil => intro k; exact Nat.le_refl k
                | cons y ys ihy =>
                    intro k; dsimp only [List.foldl_cons]
                    exact Nat.le_trans (Nat.le_max_left k y.depth) (ihy _)
              rcases List.mem_cons.mp hmem with rfl | hrest
              · have := hm ts (max acc S.depth); omega
              · exact ih (max acc T.depth) hle hrest
        exact le_trans (hfold_elem _ 0 D'.depth_le hS) (Nat.le_max_left _ _)
      size_le := fun S hS => by
        have h1 : S.size ≤ (ac0FregeRun [] D'.steps).foldl (fun a X => a + X.size) 0 :=
          foldl_sum_seqSize_mem _ 0 hS
        have h2 : S.size ≤ D'.symbolSize := by
          dsimp only [AC0FregeDerivation.symbolSize]; omega
        exact le_trans (le_trans h2 hD'_sz_le) (by dsimp only [maxSz]; omega) }
  have hD'_idx : D'.steps.length - 1 < (ac0FregeRun [] b0.steps).length := by
    dsimp only [b0]; rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt (List.length_pos_of_ne_nil D'.nonempty) Nat.one_pos
  have hD'_last : ac0FregeGet (ac0FregeRun [] b0.steps) (D'.steps.length - 1) =
      some (substSeqCount σ ⟨[], [pwTranslate N (fun _ => 0) (countSigmaB0Form m)]⟩) := by
    dsimp only [b0, ac0FregeGet]
    rw [List.getElem?_eq_getElem hD'_idx]
    have hl := D'.last_eq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hD'_idx, Option.getD_some] at hl
    exact congrArg some hl
  let ρn := updateEnv (fun _ => 0) 0 n
  have hρn_le : ∀ y, ρn y ≤ N + 2 := fun y => by
    dsimp only [ρn, updateEnv]; split_ifs; exact le_of_lt (lt_of_lt_of_le hn_lt_N (Nat.le_add_right _ 2)); omega
  have hBn_ev : (countBoundTerm m).evalLen ρn (singleLen N) = B := by
    simpa [ρn, B, Nat.mul_comm] using countBoundTerm_evalLen m n (singleLen N)
  have hmaxSz_cov : (N + 2) ^ (countSigmaB0Form m).sizeExp + 4 ≤ maxSz := by omega
  have hcov_q : (countCovForm m).qdepth ≤ d' := by
    refine le_trans ?_ (Nat.le_max_right d ((countSigmaB0Form m).qdepth + 6))
    have hqm : (countCovForm m).qdepth ≤
        max (countCovForm m).qdepth (countDisjForm m).qdepth := Nat.le_max_left _ _
    dsimp only [countSigmaB0Form, SigmaB0Form.qdepth]
    omega
  have hcov_s : (countCovForm m).sizeExp ≤ (countSigmaB0Form m).sizeExp := by
    dsimp only [countSigmaB0Form, SigmaB0Form.sizeExp]
    have hmax : (countCovForm m).sizeExp ≤
        max (countCovForm m).sizeExp (countDisjForm m).sizeExp := Nat.le_max_left _ _
    have hp := NumTerm.polyExp_pos (.len 0)
    have hm1 : 1 * ((max (countCovForm m).sizeExp (countDisjForm m).sizeExp + 2 + 1) + 1) ≤
        (.len 0 : NumTerm).polyExp *
          ((max (countCovForm m).sizeExp (countDisjForm m).sizeExp + 2 + 1) + 1) :=
      Nat.mul_le_mul_right _ hp
    rw [Nat.one_mul] at hm1
    omega
  have hdisj_q : (countDisjForm m).qdepth ≤ d' := by
    refine le_trans ?_ (Nat.le_max_right d ((countSigmaB0Form m).qdepth + 6))
    have hqm : (countDisjForm m).qdepth ≤
        max (countCovForm m).qdepth (countDisjForm m).qdepth := Nat.le_max_right _ _
    dsimp only [countSigmaB0Form, SigmaB0Form.qdepth]
    omega
  have hdisj_s : (countDisjForm m).sizeExp ≤ (countSigmaB0Form m).sizeExp := by
    dsimp only [countSigmaB0Form, SigmaB0Form.sizeExp]
    have hmax : (countDisjForm m).sizeExp ≤
        max (countCovForm m).sizeExp (countDisjForm m).sizeExp := Nat.le_max_right _ _
    have hp := NumTerm.polyExp_pos (.len 0)
    have hm1 : 1 * ((max (countCovForm m).sizeExp (countDisjForm m).sizeExp + 2 + 1) + 1) ≤
        (.len 0 : NumTerm).polyExp *
          ((max (countCovForm m).sizeExp (countDisjForm m).sizeExp + 2 + 1) + 1) :=
      Nat.mul_le_mul_right _ hp
    rw [Nat.one_mul] at hm1
    omega
  -- Derive `A_cov := substAC02 σ (pwTranslate N ρn (countCovForm m))` via `emitBAllVars` on `[2*m+1]`:
  let covLeafStepBound := E * (8 * m + 25) + 4
  have hcov_leaf_pos : 1 ≤ covLeafStepBound := by dsimp only [covLeafStepBound]; omega
  let covTarget := substAC02 σ (pwTranslate N ρn (countCovForm m))
  let rCov := emitBAllVars σ (countCodeSubst_noXor m B) (countCodeSubst_depth m B)
    (countCodeSubst_size m B) B (countSigmaB0Form m).sizeExp (countBoundTerm m)
    (bExVars (uVars m) (countBoundTerm m) (countCovMatrix m)) covLeafStepBound hcov_leaf_pos
    hBN hmaxSz_cov b0 [2 * m + 1] ρn
    (fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx
      dsimp only [countBoundTerm, NumTerm.maxVar]; rw [numConst_maxVar]; omega)
    hBn_ev (by simpa [countCovForm, bAllVars] using hcov_q)
    (by simpa [countCovForm, bAllVars] using hcov_s) hρn_le
    (fun vs hlen hvs b₁ => by
      cases vs with
      | nil => simp at hlen
      | cons v_nat rest =>
          cases rest with
          | cons _ _ => simp at hlen
          | nil =>
              have hv_lt : v_nat < B := hvs v_nat List.mem_cons_self
              let v : Fin B := ⟨v_nat, hv_lt⟩
              let ρv := updateEnv ρn (2 * m + 1) v_nat
              have hρv_le : ∀ y, ρv y ≤ N + 2 := fun y => by
                dsimp only [ρv, updateEnv]; split_ifs
                exact le_trans (le_of_lt hv_lt) hBN; exact hρn_le y
              have hBv_ev : (countBoundTerm m).evalLen ρv (singleLen N) = B := by
                rw [evalLen_update_above _ _ _ _ _ (by simp [countBoundTerm, NumTerm.maxVar, numConst_maxVar])]
                exact hBn_ev
              let es := completeInc m B v
              let φ_ex := substAC02 σ (pwTranslate N ρv (bExVars (uVars m) (countBoundTerm m) (countCovMatrix m)))
              have hφ_ex_d : φ_ex.depth ≤ d' := by
                have h1 := substAC02_depth_le σ 0 (countCodeSubst_depth m B)
                  (pwTranslate N ρv (bExVars (uVars m) (countBoundTerm m) (countCovMatrix m)))
                have h2 := pwTranslate_depth_le N (bExVars (uVars m) (countBoundTerm m) (countCovMatrix m)) ρv
                have h3 : (bExVars (uVars m) (countBoundTerm m) (countCovMatrix m)).qdepth ≤
                    (countCovForm m).qdepth := by
                  dsimp only [countCovForm, SigmaB0Form.qdepth]; omega
                change φ_ex.depth ≤ _ at h1
                exact le_trans (by omega : φ_ex.depth ≤
                  (bExVars (uVars m) (countBoundTerm m) (countCovMatrix m)).qdepth) (le_trans h3 hcov_q)
              have hφ_ex_s : φ_ex.size ≤ (N + 2) ^ (countSigmaB0Form m).sizeExp := by
                have h1 := substAC02_size_le σ 1 (Nat.le_refl 1) (countCodeSubst_size m B)
                  (pwTranslate N ρv (bExVars (uVars m) (countBoundTerm m) (countCovMatrix m)))
                have h2 := pwTranslate_size_le_pow N
                  (bExVars (uVars m) (countBoundTerm m) (countCovMatrix m)) (N + 2) (le_refl _) ρv hρv_le
                have h3 : (bExVars (uVars m) (countBoundTerm m) (countCovMatrix m)).sizeExp ≤
                    (countSigmaB0Form m).sizeExp := by
                  refine le_trans ?_ hcov_s
                  dsimp only [countCovForm, SigmaB0Form.sizeExp]
                  have hp := (countBoundTerm m).polyExp_pos
                  have hmul : 1 * ((bExVars (uVars m) (countBoundTerm m) (countCovMatrix m)).sizeExp + 1) ≤
                      (countBoundTerm m).polyExp *
                        ((bExVars (uVars m) (countBoundTerm m) (countCovMatrix m)).sizeExp + 1) :=
                    Nat.mul_le_mul_right _ hp
                  rw [Nat.one_mul] at hmul
                  omega
                exact le_trans (by simpa [φ_ex] using h1)
                  (le_trans h2 (Nat.pow_le_pow_right (by omega) h3))
              let coverC : Clause E := es.map fun e => ⟨e, true⟩
              have hcover_mem : coverC ∈ cnf := by
                dsimp only [cnf, countCompleteCNF, countCNF, modPPartitionCNF,
                  UniformCountSpec.toModPPartitionSpec, completeCountSpec]
                exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_cons_self⟩
              have hhyp_v : (AC0FregeStep.hyp coverC).isValid cnf (ac0FregeRun [] b₁.steps) = true :=
                decide_eq_true hcover_mem
              have hcl_eq : clauseToAC02 coverC = .orList (es.map fun e => .var e) := by
                dsimp only [clauseToAC02, coverC]; rw [List.map_map]; rfl
              have hcl_sz : (⟨[], [clauseToAC02 coverC]⟩ : AC0Sequent E).size ≤ maxSz := by
                rw [hcl_eq]
                have hes_len : es.length ≤ E := by
                  dsimp only [es, completeInc, E]
                  calc ((List.finRange (combLists m B).length).filter _).length
                      ≤ (List.finRange (combLists m B).length).length := List.length_filter_le _ _
                    _ = (combLists m B).length := List.length_finRange
                have hsum : AC02Formula.size.sumSize (es.map fun e : Fin E => (AC02Formula.var e : AC02Formula E)) =
                    es.length := by
                  clear * -
                  induction es with
                  | nil => rfl
                  | cons e rest ih => simp [AC02Formula.size.sumSize, AC02Formula.size, ih]; omega
                dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]
                omega
              let rHyp := pushSt b₁ (.hyp coverC) hhyp_v
                (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
                    rw [clauseToAC02_depth]
                    omega)
                hcl_sz
              -- Loop over `k < es.length` building `⟨[.var es[k]], [φ_ex]⟩`:
              let perEdgeBound := 8 * m + 25
              have hloop_e : ∀ (k : Nat) (hk : k ≤ es.length),
                  { q : AC0FregeBuilder cnf d' maxSz × List Nat //
                    (∀ i S, ac0FregeGet (ac0FregeRun [] rHyp.builder.steps) i = some S →
                      ac0FregeGet (ac0FregeRun [] q.1.steps) i = some S) ∧
                    q.2.length = k ∧
                    (∀ j : Nat, (hj : j < k) →
                      ac0FregeGet (ac0FregeRun [] q.1.steps) (q.2.getD j 0) =
                        some ⟨[.var (es[j]'(Nat.lt_of_lt_of_le hj hk))], [φ_ex]⟩) ∧
                    q.1.steps.length ≤ rHyp.builder.steps.length + k * perEdgeBound } := by
                intro k; induction k with
                | zero =>
                    intro _
                    exact ⟨(rHyp.builder, []), fun _ _ h => h, rfl, (fun _ hj => by cases hj),
                      Nat.le_add_right _ (0 * perEdgeBound)⟩
                | succ k ih =>
                    intro hk
                    let q1 := ih (Nat.le_of_succ_le hk)
                    let e := es[k]'hk
                    let ls := ((combLists m B).get e).map Fin.val
                    have hls_len : ls.length = m := by
                      dsimp only [ls]; rw [List.length_map, combLists_elem_length (List.get_mem _ e)]
                    have hls_u : ls.length = (uVars m).length := by rw [hls_len, uVars_len]
                    have hls_lt : ∀ u ∈ ls, u < B := fun u hu => by
                      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hu; exact x.isLt
                    have hls_sort : ls.Pairwise (· < ·) :=
                      List.pairwise_map.mpr ((combLists_elem_sorted (List.get_mem _ e)).imp fun h => h)
                    have he_inc : e ∈ completeInc m B v := List.getElem_mem hk
                    have hv_mem : v.val ∈ ls :=
                      (mem_edge_list_iff_mem_combEdgeSet e v).mpr ((mem_completeInc_iff m B v e).mp he_inc)
                    let ρ_e := assignList ρv ((uVars m).zip ls)
                    have hρ_e_le : ∀ y, ρ_e y ≤ N + 2 := by
                      have hass : ∀ (ps : List (Nat × Nat)) (ρ0 : Nat → Nat),
                          (∀ p ∈ ps, p.2 ≤ N + 2) → (∀ z, ρ0 z ≤ N + 2) →
                          ∀ z, assignList ρ0 ps z ≤ N + 2 := by
                        intro ps; induction ps with
                        | nil => intro ρ0 _ h0 z; exact h0 z
                        | cons p rest ihp =>
                            intro ρ0 hp h0 z
                            refine ihp _ (fun q hq => hp q (List.mem_cons_of_mem _ hq)) (fun w => ?_) z
                            dsimp only [updateEnv]; split_ifs
                            · exact hp p List.mem_cons_self
                            · exact h0 w
                      exact hass ((uVars m).zip ls) ρv (fun p hp => by
                        have hu := (List.of_mem_zip hp).2; exact le_trans (le_of_lt (hls_lt _ hu)) hBN) hρv_le
                    have hmap_u : ((uVars m).map NumTerm.var).map (NumTerm.evalLen ρ_e (singleLen N)) = ls := by
                      rw [List.map_map]
                      have hfn : (NumTerm.evalLen ρ_e (singleLen N) ∘ NumTerm.var) = fun y => ρ_e y := rfl
                      rw [hfn]
                      exact assignList_map_var ρv (uVars_nodup m) hls_u.symm
                    have h0_e : ρ_e 0 = n := by
                      dsimp only [ρ_e]
                      rw [assignList_eval_var_left (uVars_nodup m) hls_u.symm 0
                        (fun h0 => by have := (mem_uVars_lt m 0 h0).1; omega)]
                      dsimp only [ρv]
                      rw [updateEnv_ne _ _ (by omega)]; simp [ρn]
                    have hv_e : ρ_e (2 * m + 1) = v_nat := by
                      dsimp only [ρ_e]
                      rw [assignList_eval_var_left (uVars_nodup m) hls_u.symm (2 * m + 1)
                        (fun h => by have := (mem_uVars_lt m (2 * m + 1) h).2; omega)]
                      simp [ρv]
                    have hBe_ev : (countBoundTerm m).evalLen ρ_e (singleLen N) = B := by
                      dsimp only [countBoundTerm, NumTerm.evalLen, B]
                      rw [h0_e, numConst_evalLen]; ring
                    let us := (uVars m).map NumTerm.var
                    let fSort0 := pwTranslate N ρ_e (isSortedForm us)
                    let fCont0 := pwTranslate N ρ_e (tupleContainsForm (.var (2 * m + 1)) us)
                    let fSort : AC02Formula E := castConstAC02 fSort0
                    let fCont : AC02Formula E := castConstAC02 fCont0
                    have hfSort0_const : isConstAC02 fSort0 = true := pwTranslate_isSorted_isConst us ρ_e
                    have hfCont0_const : isConstAC02 fCont0 = true :=
                      pwTranslate_tupleContains_isConst (.var (2 * m + 1)) us ρ_e
                    have hfSort_const : isConstAC02 fSort = true :=
                      castConstAC02_isConst fSort0 hfSort0_const
                    have hfCont_const : isConstAC02 fCont = true :=
                      castConstAC02_isConst fCont0 hfCont0_const
                    have hfSort_sub : substAC02 σ fSort0 = fSort :=
                      substAC02_const_preserved σ fSort0 hfSort0_const
                    have hfCont_sub : substAC02 σ fCont0 = fCont :=
                      substAC02_const_preserved σ fCont0 hfCont0_const
                    have hfSort_ev : fSort.eval (fun _ => false) = true := by
                      dsimp only [fSort]
                      rw [castConstAC02_eval (fun _ => false) (fun _ => false) fSort0 hfSort0_const]
                      dsimp only [fSort0]; rw [eval_pw_isSorted, hmap_u, decide_eq_true_iff]; exact hls_sort
                    have hfCont_ev : fCont.eval (fun _ => false) = true := by
                      dsimp only [fCont]
                      rw [castConstAC02_eval (fun _ => false) (fun _ => false) fCont0 hfCont0_const]
                      dsimp only [fCont0]; rw [eval_pw_tupleContains, hmap_u]
                      simp only [NumTerm.evalLen, hv_e, decide_eq_true_iff]; exact hv_mem
                    have hsubExp_cov : (countCovMatrix m).sizeExp ≤ (countSigmaB0Form m).sizeExp := by
                      have hm1 : (countCovMatrix m).sizeExp ≤
                          (bExVars (uVars m) (countBoundTerm m) (countCovMatrix m)).sizeExp := by
                        have hgen : ∀ (xs : List Nat) (ψ : SigmaB0Form),
                            ψ.sizeExp ≤ (bExVars xs (countBoundTerm m) ψ).sizeExp := by
                          intro xs ψ; induction xs with
                          | nil => exact Nat.le_refl _
                          | cons x xs' ihx =>
                              dsimp only [bExVars, List.foldr_cons, SigmaB0Form.sizeExp] at ihx ⊢
                              have hp := (countBoundTerm m).polyExp_pos
                              have h1 : (List.foldr (fun x acc =>
                                    SigmaB0Form.bEx x (countBoundTerm m) acc) ψ xs').sizeExp + 1 ≤
                                  (countBoundTerm m).polyExp * ((List.foldr (fun x acc =>
                                    SigmaB0Form.bEx x (countBoundTerm m) acc) ψ xs').sizeExp + 1) :=
                                Nat.le_mul_of_pos_left _ hp
                              omega
                        exact hgen (uVars m) (countCovMatrix m)
                      refine le_trans hm1 (le_trans ?_ hcov_s)
                      dsimp only [countCovForm, SigmaB0Form.sizeExp]
                      have hp := (countBoundTerm m).polyExp_pos
                      have h1 : (bExVars (uVars m) (countBoundTerm m) (countCovMatrix m)).sizeExp + 1 ≤
                          (countBoundTerm m).polyExp *
                            ((bExVars (uVars m) (countBoundTerm m) (countCovMatrix m)).sizeExp + 1) :=
                        Nat.le_mul_of_pos_left _ hp
                      omega
                    have hmat_q : (countCovMatrix m).qdepth ≤ d' := by
                      have h1 : (countCovMatrix m).qdepth ≤
                          (bExVars (uVars m) (countBoundTerm m) (countCovMatrix m)).qdepth := by
                        have hgen : ∀ (xs : List Nat) (ψ : SigmaB0Form),
                            ψ.qdepth ≤ (bExVars xs (countBoundTerm m) ψ).qdepth := by
                          intro xs ψ; induction xs with
                          | nil => exact Nat.le_refl _
                          | cons _ xs' ihx =>
                              dsimp only [bExVars, List.foldr_cons, SigmaB0Form.qdepth] at ihx ⊢; omega
                        exact hgen (uVars m) (countCovMatrix m)
                      refine le_trans h1 (le_trans ?_ hcov_q)
                      dsimp only [countCovForm, SigmaB0Form.qdepth]; omega
                    have hfSort_d : fSort.depth ≤ d' := by
                      refine le_trans (castConstAC02_depth _)
                        (le_trans (pwTranslate_depth_le N (isSortedForm us) ρ_e) (le_trans ?_ hmat_q))
                      dsimp only [countCovMatrix, SigmaB0Form.qdepth, us]
                      exact le_trans (Nat.le_max_left _ _) (Nat.le_add_left _ 1)
                    have hfCont_d1 : fCont.depth + 1 ≤ d' := by
                      have h1 := castConstAC02_depth (n₂ := E) fCont0
                      have h2 := pwTranslate_depth_le N (tupleContainsForm (.var (2 * m + 1)) us) ρ_e
                      have hq1 : (tupleContainsForm (.var (2 * m + 1)) us).qdepth + 2 ≤
                          (countCovMatrix m).qdepth := by
                        dsimp only [countCovMatrix, SigmaB0Form.qdepth, us]
                        have hm1 := Nat.le_max_left
                          (tupleContainsForm (NumTerm.var (2 * m + 1)) (List.map NumTerm.var (uVars m))).qdepth 0
                        have hm2 := Nat.le_max_right (isSortedForm (List.map NumTerm.var (uVars m))).qdepth
                          (1 + max (tupleContainsForm (NumTerm.var (2 * m + 1))
                            (List.map NumTerm.var (uVars m))).qdepth 0)
                        omega
                      dsimp only [fCont]
                      dsimp only [fCont0] at h1 ⊢
                      omega
                    have hfCont_d : fCont.depth ≤ d' := by omega
                    have hfSort_s : fSort.size + 4 ≤ maxSz := by
                      have h0 := castConstAC02_size (n₂ := E) fSort0
                      have h1 := pwTranslate_size_le_pow N (isSortedForm us) (N + 2) (le_refl _) ρ_e hρ_e_le
                      have hexp : (isSortedForm us).sizeExp ≤ (countSigmaB0Form m).sizeExp := by
                        refine le_trans ?_ hsubExp_cov
                        dsimp only [countCovMatrix, SigmaB0Form.sizeExp, us]; omega
                      have h2 := Nat.pow_le_pow_right (by omega : 1 ≤ N + 2) hexp
                      dsimp only [fSort, fSort0] at h0 ⊢
                      omega
                    have hfCont_s : fCont.size + 4 ≤ maxSz := by
                      have h0 := castConstAC02_size (n₂ := E) fCont0
                      have h1 := pwTranslate_size_le_pow N (tupleContainsForm (.var (2 * m + 1)) us)
                        (N + 2) (le_refl _) ρ_e hρ_e_le
                      have hexp : (tupleContainsForm (.var (2 * m + 1)) us).sizeExp ≤
                          (countSigmaB0Form m).sizeExp := by
                        refine le_trans ?_ hsubExp_cov
                        dsimp only [countCovMatrix, SigmaB0Form.sizeExp, us]; omega
                      have h2 := Nat.pow_le_pow_right (by omega : 1 ≤ N + 2) hexp
                      dsimp only [fCont, fCont0] at h0 ⊢
                      omega
                    have hfMem_eq : substAC02 σ (pwTranslate N ρ_e
                        (.mem (tupleCodeTerm (countBoundTerm m) us) 0)) = .var e := by
                      have hcode : (tupleCodeTerm (countBoundTerm m) us).evalLen ρ_e (singleLen N) =
                          (edgeCode m B e).val := by
                        rw [tupleCodeTerm_evalLen, hBe_ev]
                        dsimp only [us]
                        rw [hmap_u]; rfl
                      have hlt := (edgeCode m B e).isLt
                      dsimp only [pwTranslate]
                      rw [hcode]
                      split_ifs
                      · dsimp only [substAC02, σ, countCodeSubst]
                        rw [Fin.eta, edgeOfCode_edgeCode]
                      all_goals omega
                    let rSort0 := emitConstAC02 q1.1.1 fSort hfSort_const hfSort_d hfSort_s
                    have hrSort0_get : ac0FregeGet (ac0FregeRun [] rSort0.builder.steps) rSort0.idx =
                        some ⟨[], [fSort]⟩ :=
                      rSort0.get_true hfSort_ev
                    let rSort := pushStruct rSort0.builder rSort0.idx [] [fSort] [.var e] [fSort]
                      hrSort0_get (fun _ h => by cases h) (fun x hx => hx)
                      (by simp [AC02Formula.hasNoXor])
                      (by simp [isConstAC02_hasNoXor fSort hfSort_const])
                      (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]
                          rw [Nat.max_zero, Nat.max_zero]; exact hfSort_d)
                      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
                    let rCont0 := emitConstAC02 rSort.builder fCont hfCont_const hfCont_d hfCont_s
                    have hrCont0_get : ac0FregeGet (ac0FregeRun [] rCont0.builder.steps) rCont0.idx =
                        some ⟨[], [fCont]⟩ :=
                      rCont0.get_true hfCont_ev
                    let rCont := pushStruct rCont0.builder rCont0.idx [] [fCont] [.var e] [fCont]
                      hrCont0_get (fun _ h => by cases h) (fun x hx => hx)
                      (by simp [AC02Formula.hasNoXor])
                      (by simp [isConstAC02_hasNoXor fCont hfCont_const])
                      (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]
                          rw [Nat.max_zero, Nat.max_zero]; exact hfCont_d)
                      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
                    let rAx := pushSt rCont.builder (.ax (.var e)) rfl
                      (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth,
                            AC02Formula.depth]; omega)
                      (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
                            AC02Formula.size]; omega)
                    let fAnd1 : AC02Formula E := .andList [fCont, .var e]
                    have hrCont_at_ax : ac0FregeGet (ac0FregeRun [] rAx.builder.steps) rCont.idx =
                        some ⟨[.var e], [fCont]⟩ := rAx.mono _ _ rCont.get_eq
                    have hvAnd1 : (AC0FregeStep.andR [rCont.idx, rAx.idx] [fCont, .var e] [.var e] []).isValid
                        cnf (ac0FregeRun [] rAx.builder.steps) = true := by
                      dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hrCont_at_ax ⊢
                      have hax_get := rAx.get_eq
                      dsimp only [ac0FregeGet, AC0FregeStep.sequent] at hax_get
                      simp only [List.length_cons, List.length_nil, List.all_cons, List.all_nil,
                        AC02Formula.hasNoXor, Bool.and_true, List.zip_cons_cons, List.zip_nil_right,
                        decide_true, Bool.true_and, hrCont_at_ax, hax_get]
                    let rAnd1 := pushSt rAx.builder (.andR [rCont.idx, rAx.idx] [fCont, .var e] [.var e] [])
                      hvAnd1
                      (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth,
                            AC02Formula.depth]
                          rw [Nat.max_zero, Nat.max_zero, Nat.max_zero]; omega)
                      (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
                            AC02Formula.size]; omega)
                    let fMat : AC02Formula E := .andList [fSort, fAnd1]
                    have hfMat_eq : substAC02 σ (pwTranslate N ρ_e (countCovMatrix m)) = fMat := by
                      have hfMem_eq' := hfMem_eq
                      dsimp only [pwTranslate] at hfMem_eq'
                      dsimp only [countCovMatrix, pwTranslate]
                      rw [substAC02_andList_eq, List.map_cons, List.map_cons, List.map_nil,
                        substAC02_andList_eq, List.map_cons, List.map_cons, List.map_nil,
                        hfSort_sub, hfCont_sub, hfMem_eq']
                    have hrSort_at_and1 : ac0FregeGet (ac0FregeRun [] rAnd1.builder.steps) rSort.idx =
                        some ⟨[.var e], [fSort]⟩ :=
                      rAnd1.mono _ _ (rAx.mono _ _ (rCont.mono _ _ (rCont0.mono _ _ rSort.get_eq)))
                    have hvMat : (AC0FregeStep.andR [rSort.idx, rAnd1.idx] [fSort, fAnd1] [.var e] []).isValid
                        cnf (ac0FregeRun [] rAnd1.builder.steps) = true := by
                      dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hrSort_at_and1 ⊢
                      have hand1_get := rAnd1.get_eq
                      dsimp only [ac0FregeGet, AC0FregeStep.sequent] at hand1_get
                      simp only [List.length_cons, List.length_nil, List.all_cons, List.all_nil,
                        AC02Formula.hasNoXor, Bool.and_true, List.zip_cons_cons, List.zip_nil_right,
                        decide_true, Bool.true_and, fAnd1, hrSort_at_and1, hand1_get]
                    have hmat_d : (⟨[.var e], [fMat]⟩ : AC0Sequent E).depth ≤ d' := by
                      dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]
                      simp only [Nat.max_zero, Nat.zero_max]
                      rw [← hfMat_eq]
                      have h1 := substAC02_depth_le σ 0 (countCodeSubst_depth m B)
                        (pwTranslate N ρ_e (countCovMatrix m))
                      have h2 := pwTranslate_depth_le N (countCovMatrix m) ρ_e
                      omega
                    have hmat_s : (⟨[.var e], [fMat]⟩ : AC0Sequent E).size ≤ maxSz := by
                      rw [← hfMat_eq]
                      have h1 := substAC02_size_le σ 1 (Nat.le_refl 1) (countCodeSubst_size m B)
                        (pwTranslate N ρ_e (countCovMatrix m))
                      have h2 := pwTranslate_size_le_pow N (countCovMatrix m) (N + 2) (le_refl _) ρ_e hρ_e_le
                      have h3 := Nat.pow_le_pow_right (by omega : 1 ≤ N + 2) hsubExp_cov
                      dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size] at *
                      omega
                    let rMat := pushSt rAnd1.builder (.andR [rSort.idx, rAnd1.idx] [fSort, fAnd1] [.var e] [])
                      hvMat hmat_d hmat_s
                    have hmax_ex_cov : AC02Formula.size.sumSize [.var e] +
                        (N + 2) ^ (countSigmaB0Form m).sizeExp + 4 ≤ maxSz := by
                      dsimp only [AC02Formula.size.sumSize, AC02Formula.size]; omega
                    let rEx := (emitBExVarsOne σ (countCodeSubst_noXor m B) (countCodeSubst_depth m B)
                      (countCodeSubst_size m B) B (countSigmaB0Form m).sizeExp (countBoundTerm m)
                      (countCovMatrix m) [.var e]
                      (by dsimp only [AC02Formula.depth.maxDepth, AC02Formula.depth]; omega)
                      hmax_ex_cov hBN
                      rMat.builder (uVars m) ls ρv rMat.idx hls_u hls_lt
                      (fun y hy => uVars_gt0 m y hy) hBv_ev
                      (by refine le_trans ?_ hcov_q; dsimp only [countCovForm, SigmaB0Form.qdepth]; omega)
                      (by refine le_trans ?_ hcov_s
                          dsimp only [countCovForm, SigmaB0Form.sizeExp]
                          have hp := (countBoundTerm m).polyExp_pos
                          have hmul : 1 * ((bExVars (uVars m) (countBoundTerm m) (countCovMatrix m)).sizeExp + 1) ≤
                              (countBoundTerm m).polyExp *
                                ((bExVars (uVars m) (countBoundTerm m) (countCovMatrix m)).sizeExp + 1) :=
                            Nat.mul_le_mul_right _ hp
                          rw [Nat.one_mul] at hmul
                          omega)
                      hρv_le (by rw [hfMat_eq]; exact rMat.get_eq)).1
                    have hmono_all : ∀ i S, ac0FregeGet (ac0FregeRun [] rHyp.builder.steps) i = some S →
                        ac0FregeGet (ac0FregeRun [] rEx.builder.steps) i = some S :=
                      fun i S hi => rEx.mono _ _ (rMat.mono _ _ (rAnd1.mono _ _ (rAx.mono _ _
                        (rCont.mono _ _ (rCont0.mono _ _ (rSort.mono _ _ (rSort0.mono _ _
                          (q1.2.1 i S hi))))))))
                    have hstep_b : rEx.builder.steps.length ≤
                        rHyp.builder.steps.length + (k + 1) * perEdgeBound := by
                      have hls_sz1 : fSort.size ≤ 2 * m + 1 :=
                        le_trans (castConstAC02_size fSort0)
                          (by simpa [us, uVars_len] using pwTranslate_isSorted_size (n := N) us ρ_e)
                      have hls_sz2 : fCont.size ≤ 2 * m + 1 :=
                        le_trans (castConstAC02_size fCont0)
                          (by simpa [us, uVars_len] using
                            pwTranslate_tupleContains_size (n := N) (.var (2 * m + 1)) us ρ_e)
                      have h1 := rSort0.len_le; have h2 := rSort.len_eq
                      have h3 := rCont0.len_le; have h4 := rCont.len_eq
                      have h5 := rAx.len_eq; have h6 := rAnd1.len_eq
                      have h7 := rMat.len_eq
                      have h8 : rEx.builder.steps.length ≤ rMat.builder.steps.length + m :=
                        le_trans rEx.len_le (by rw [uVars_len])
                      have hq1 := q1.2.2.2.2
                      dsimp only [perEdgeBound] at hq1 ⊢; rw [Nat.add_mul, Nat.one_mul]; omega
                    refine ⟨(rEx.builder, q1.1.2 ++ [rEx.idx]), hmono_all,
                      by simp [q1.2.2.1], ?_, hstep_b⟩
                    intro j hj
                    by_cases hjk : j < k
                    · have hg : (q1.1.2 ++ [rEx.idx]).getD j 0 = q1.1.2.getD j 0 := by
                        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                          List.getElem?_append_left (by rw [q1.2.2.1]; exact hjk)]
                      rw [hg]
                      exact rEx.mono _ _ (rMat.mono _ _ (rAnd1.mono _ _ (rAx.mono _ _
                        (rCont.mono _ _ (rCont0.mono _ _ (rSort.mono _ _ (rSort0.mono _ _
                          (q1.2.2.2.1 j hjk))))))))
                    · have hjeq : j = k := by omega
                      subst hjeq
                      have hg : (q1.1.2 ++ [rEx.idx]).getD j 0 = rEx.idx := by
                        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [q1.2.2.1]),
                          q1.2.2.1, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
                      rw [hg]; exact rEx.get_eq
              let qAll := hloop_e es.length (Nat.le_refl _)
              let varFs := es.map fun e => (AC02Formula.var e : AC02Formula E)
              have hvar_nx : varFs.all AC02Formula.hasNoXor = true := by
                rw [List.all_eq_true]; intro f hf
                obtain ⟨e, _, rfl⟩ := List.mem_map.mp hf; rfl
              have hOrL_d : (⟨.orList varFs :: [], [φ_ex]⟩ : AC0Sequent E).depth ≤ d' := by
                have hvd : AC02Formula.depth.maxDepth varFs ≤ 0 := by
                  clear * -; dsimp only [varFs]; induction es with
                  | nil => exact Nat.zero_le _
                  | cons _ _ ih => simp [AC02Formula.depth.maxDepth, AC02Formula.depth, ih]
                dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]
                rw [Nat.max_zero, Nat.max_zero]; exact Nat.max_le.mpr ⟨by omega, hφ_ex_d⟩
              have hOrL_s : (⟨.orList varFs :: [], [φ_ex]⟩ : AC0Sequent E).size ≤ maxSz := by
                have hsum : AC02Formula.size.sumSize varFs = es.length := by
                  clear * -; dsimp only [varFs]; induction es with
                  | nil => rfl
                  | cons _ _ ih => simp [AC02Formula.size.sumSize, AC02Formula.size, ih]; omega
                have hes_len : es.length ≤ E := by
                  dsimp only [es, completeInc, E]
                  calc ((List.finRange (combLists m B).length).filter _).length
                      ≤ (List.finRange (combLists m B).length).length := List.length_filter_le _ _
                    _ = (combLists m B).length := List.length_finRange
                dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]
                omega
              have hφ_ex_nx : φ_ex.hasNoXor = true :=
                substAC02_hasNoXor σ (countCodeSubst_noXor m B) _ (pwTranslate_hasNoXor N _ _)
              have hor_var_nx : (AC02Formula.orList varFs).hasNoXor = true := by
                dsimp only [AC02Formula.hasNoXor]
                have hconv : ∀ l : List (AC02Formula E),
                    l.all AC02Formula.hasNoXor = true → AC02Formula.hasNoXor.allNoXor l = true := by
                  intro l hl; induction l with
                  | nil => rfl
                  | cons x xs ih =>
                      simp only [List.all_cons, Bool.and_eq_true] at hl
                      dsimp only [AC02Formula.hasNoXor.allNoXor]; rw [hl.1, ih hl.2]; rfl
                exact hconv varFs hvar_nx
              let rOrL := pushOrL qAll.1.1 qAll.1.2 varFs [] [φ_ex] (by simp [varFs, qAll.2.2.1])
                rfl (by simp [AC02Formula.hasNoXor, hφ_ex_nx])
                (fun q hq => by
                  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
                  rw [List.length_zip, qAll.2.2.1, List.length_map, min_self] at hj
                  simp only [List.getElem_zip, varFs, List.getElem_map]
                  have hget := qAll.2.2.2.1 j hj
                  rwa [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (by rw [qAll.2.2.1]; exact hj), Option.getD_some] at hget)
                hOrL_d hOrL_s
              have hrHyp_at_OrL : ac0FregeGet (ac0FregeRun [] rOrL.builder.steps) rHyp.idx =
                  some ⟨[], [.orList varFs]⟩ := by
                refine (rOrL.mono _ _ (qAll.2.1 _ _ rHyp.get_eq)).trans ?_
                dsimp only [AC0FregeStep.sequent]; rw [hcl_eq]
              let rHypW := pushStruct rOrL.builder rHyp.idx [] [.orList varFs] [] [.orList varFs, φ_ex]
                hrHyp_at_OrL (fun _ h => by cases h)
                (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
                rfl (by simp [hor_var_nx, hφ_ex_nx])
                (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]
                    have hvd : AC02Formula.depth.maxDepth varFs ≤ 0 := by
                      clear * -; dsimp only [varFs]; induction es with
                      | nil => exact Nat.zero_le _
                      | cons _ _ ih => simp [AC02Formula.depth.maxDepth, AC02Formula.depth, ih]
                    simp only [Nat.max_zero, Nat.zero_max]; exact Nat.max_le.mpr ⟨by omega, hφ_ex_d⟩)
                (by have hsum : AC02Formula.size.sumSize varFs = es.length := by
                      clear * -; dsimp only [varFs]; induction es with
                      | nil => rfl
                      | cons _ _ ih => simp [AC02Formula.size.sumSize, AC02Formula.size, ih]; omega
                    have hes_len : es.length ≤ E := by
                      dsimp only [es, completeInc, E]
                      calc ((List.finRange (combLists m B).length).filter _).length
                          ≤ (List.finRange (combLists m B).length).length := List.length_filter_le _ _
                        _ = (combLists m B).length := List.length_finRange
                    dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
              let rCut := pushCut rHypW.builder rHypW.idx rOrL.idx (.orList varFs) [] [φ_ex]
                rHypW.get_eq (rHypW.mono _ _ rOrL.get_eq)
                (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]
                    rw [Nat.max_zero]
                    exact Nat.max_le.mpr ⟨Nat.zero_le _, hφ_ex_d⟩)
                (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
              have hlen_cov_leaf : rCut.builder.steps.length ≤ b₁.steps.length + covLeafStepBound := by
                have hes_len : es.length ≤ E := by
                  dsimp only [es, completeInc, E]
                  calc ((List.finRange (combLists m B).length).filter _).length
                      ≤ (List.finRange (combLists m B).length).length := List.length_filter_le _ _
                    _ = (combLists m B).length := List.length_finRange
                have hmul_le : es.length * perEdgeBound ≤ E * perEdgeBound :=
                  Nat.mul_le_mul_right perEdgeBound hes_len
                have h1 := rHyp.len_eq; have h2 := qAll.2.2.2.2
                have h3 := rOrL.len_eq; have hw := rHypW.len_eq; have h4 := rCut.len_eq
                dsimp only [covLeafStepBound, perEdgeBound] at *
                omega
              exact ⟨{
                builder := rCut.builder
                idx := rCut.idx
                mono := fun i S hi =>
                  rCut.mono i S (rHypW.mono i S (rOrL.mono i S (qAll.2.1 i S (rHyp.mono i S hi))))
                get_eq := by
                  have hτ : substAC02 σ (pwTranslate N (assignList ρn ([2 * m + 1].zip [v_nat]))
                      (bExVars (uVars m) (countBoundTerm m) (countCovMatrix m))) = φ_ex := rfl
                  rw [hτ]; exact rCut.get_eq
                len_le := hlen_cov_leaf
              }, trivial⟩)
  -- Derive `A_disj := substAC02 σ (pwTranslate N ρn (countDisjForm m))` via `emitBAllVars` on `uVars m ++ wVars m`:
  let disjLeafBound := 2 * m * m + 6 * m + 30
  have hdisj_leaf_pos : 1 ≤ disjLeafBound := by dsimp only [disjLeafBound]; omega
  have hdisj_form_eq : countDisjForm m =
      bAllVars (uVars m ++ wVars m) (countBoundTerm m) (countDisjMatrix m) := by
    dsimp only [countDisjForm, bAllVars]; rw [List.foldr_append]
  let rDisj := emitBAllVars σ (countCodeSubst_noXor m B) (countCodeSubst_depth m B)
    (countCodeSubst_size m B) B (countSigmaB0Form m).sizeExp (countBoundTerm m)
    (countDisjMatrix m) disjLeafBound hdisj_leaf_pos hBN hmaxSz_cov rCov.1.1
    (uVars m ++ wVars m) ρn
    (fun x hx => by
      rcases List.mem_append.mp hx with hu | hw
      · exact uVars_gt0 m x hu
      · exact wVars_gt0 m x hw)
    hBn_ev (hdisj_form_eq ▸ hdisj_q) (hdisj_form_eq ▸ hdisj_s) hρn_le
    (fun vs hlen hvs b₁ => by
      have hlen2 : vs.length = m + m := by
        simpa only [List.length_append, uVars_len, wVars_len, ← Nat.two_mul] using hlen
      let ls₁ := vs.take m
      let ls₂ := vs.drop m
      have hls1_len : ls₁.length = m := by dsimp only [ls₁]; rw [List.length_take]; omega
      have hls2_len : ls₂.length = m := by dsimp only [ls₂]; rw [List.length_drop]; omega
      have hvs_eq : vs = ls₁ ++ ls₂ := (List.take_append_drop m vs).symm
      have hls1_u : ls₁.length = (uVars m).length := by rw [hls1_len, uVars_len]
      have hls2_w : ls₂.length = (wVars m).length := by rw [hls2_len, wVars_len]
      have hzip_eq : (uVars m ++ wVars m).zip vs = (uVars m).zip ls₁ ++ (wVars m).zip ls₂ := by
        rw [hvs_eq]; exact List.zip_append hls1_u.symm
      let ρ1 := assignList ρn ((uVars m).zip ls₁)
      let ρ_uw := assignList ρ1 ((wVars m).zip ls₂)
      have hρ_uw_eq : assignList ρn ((uVars m ++ wVars m).zip vs) = ρ_uw := by
        rw [hzip_eq, assignList_append]
      have hρ_uw_le : ∀ y, ρ_uw y ≤ N + 2 := by
        have hass : ∀ (ps : List (Nat × Nat)) (ρ0 : Nat → Nat),
            (∀ p ∈ ps, p.2 ≤ N + 2) → (∀ z, ρ0 z ≤ N + 2) →
            ∀ z, assignList ρ0 ps z ≤ N + 2 := by
          intro ps; induction ps with
          | nil => intro ρ0 _ h0 z; exact h0 z
          | cons p rest ihp =>
              intro ρ0 hp h0 z
              refine ihp _ (fun q hq => hp q (List.mem_cons_of_mem _ hq)) (fun w => ?_) z
              dsimp only [updateEnv]; split_ifs
              · exact hp p List.mem_cons_self
              · exact h0 w
        have hls1_le : ∀ p ∈ (uVars m).zip ls₁, p.2 ≤ N + 2 := fun p hp =>
          le_trans (le_of_lt (hvs _ (hvs_eq ▸ List.mem_append_left _ (List.of_mem_zip hp).2))) hBN
        have hls2_le : ∀ p ∈ (wVars m).zip ls₂, p.2 ≤ N + 2 := fun p hp =>
          le_trans (le_of_lt (hvs _ (hvs_eq ▸ List.mem_append_right _ (List.of_mem_zip hp).2))) hBN
        exact hass _ _ hls2_le (hass _ _ hls1_le hρn_le)
      have hmap_u : ((uVars m).map NumTerm.var).map (NumTerm.evalLen ρ_uw (singleLen N)) = ls₁ := by
        rw [List.map_map]
        have hfn : (NumTerm.evalLen ρ_uw (singleLen N) ∘ NumTerm.var) = fun y => ρ_uw y := rfl
        rw [hfn]
        have hu1 : (uVars m).map ρ_uw = (uVars m).map ρ1 := by
          refine List.map_congr_left fun y hy => ?_
          exact assignList_eval_var_left (wVars_nodup m) hls2_w.symm y
            (fun hw => by have h1 := (mem_uVars_lt m y hy).2; have h2 := (mem_wVars_gt m y hw).1; omega)
        rw [hu1]
        exact assignList_map_var ρn (uVars_nodup m) hls1_u.symm
      have hmap_w : ((wVars m).map NumTerm.var).map (NumTerm.evalLen ρ_uw (singleLen N)) = ls₂ := by
        rw [List.map_map]
        have hfn : (NumTerm.evalLen ρ_uw (singleLen N) ∘ NumTerm.var) = fun y => ρ_uw y := rfl
        rw [hfn]
        exact assignList_map_var ρ1 (wVars_nodup m) hls2_w.symm
      have h0_uw : ρ_uw 0 = n := by
        dsimp only [ρ_uw]
        rw [assignList_eval_var_left (wVars_nodup m) hls2_w.symm 0
          (fun hw => by have := (mem_wVars_gt m 0 hw).1; omega)]
        dsimp only [ρ1]
        rw [assignList_eval_var_left (uVars_nodup m) hls1_u.symm 0
          (fun hu => by have := (mem_uVars_lt m 0 hu).1; omega)]
        simp [ρn]
      have hB_uw : (countBoundTerm m).evalLen ρ_uw (singleLen N) = B := by
        dsimp only [countBoundTerm, NumTerm.evalLen, B]
        rw [h0_uw, numConst_evalLen]; ring
      let us := (uVars m).map NumTerm.var
      let ws := (wVars m).map NumTerm.var
      let fSU0 := pwTranslate N ρ_uw (isSortedForm us)
      let fSW0 := pwTranslate N ρ_uw (isSortedForm ws)
      let fSh0 := pwTranslate N ρ_uw (tuplesShareForm us ws)
      let fNq0 := pwTranslate N ρ_uw (tuplesNeqForm us ws)
      let fSU : AC02Formula E := castConstAC02 fSU0
      let fSW : AC02Formula E := castConstAC02 fSW0
      let fSh : AC02Formula E := castConstAC02 fSh0
      let fNq : AC02Formula E := castConstAC02 fNq0
      let fMU := substAC02 σ (pwTranslate N ρ_uw (.mem (tupleCodeTerm (countBoundTerm m) us) 0))
      let fMW := substAC02 σ (pwTranslate N ρ_uw (.mem (tupleCodeTerm (countBoundTerm m) ws) 0))
      have hcSU0 : isConstAC02 fSU0 = true := pwTranslate_isSorted_isConst us ρ_uw
      have hcSW0 : isConstAC02 fSW0 = true := pwTranslate_isSorted_isConst ws ρ_uw
      have hcSh0 : isConstAC02 fSh0 = true := pwTranslate_tuplesShare_isConst us ws ρ_uw
      have hcNq0 : isConstAC02 fNq0 = true := pwTranslate_tuplesNeq_isConst us ws ρ_uw
      have hcSU : isConstAC02 fSU = true := castConstAC02_isConst fSU0 hcSU0
      have hcSW : isConstAC02 fSW = true := castConstAC02_isConst fSW0 hcSW0
      have hcSh : isConstAC02 fSh = true := castConstAC02_isConst fSh0 hcSh0
      have hcNq : isConstAC02 fNq = true := castConstAC02_isConst fNq0 hcNq0
      have hsubExp_disj : (countDisjMatrix m).sizeExp ≤ (countSigmaB0Form m).sizeExp := by
        have hgen : ∀ (xs : List Nat) (ψ : SigmaB0Form),
            ψ.sizeExp ≤ (bAllVars xs (countBoundTerm m) ψ).sizeExp := by
          intro xs ψ; induction xs with
          | nil => exact Nat.le_refl _
          | cons _ xs' ihx =>
              dsimp only [bAllVars, List.foldr_cons, SigmaB0Form.sizeExp] at ihx ⊢
              have hp := (countBoundTerm m).polyExp_pos
              have h1 : (List.foldr (fun x acc =>
                    SigmaB0Form.bAll x (countBoundTerm m) acc) ψ xs').sizeExp + 1 ≤
                  (countBoundTerm m).polyExp * ((List.foldr (fun x acc =>
                    SigmaB0Form.bAll x (countBoundTerm m) acc) ψ xs').sizeExp + 1) :=
                Nat.le_mul_of_pos_left _ hp
              omega
        exact le_trans (hgen (uVars m ++ wVars m) (countDisjMatrix m)) (hdisj_form_eq ▸ hdisj_s)
      have hq_disj_mat : (countDisjMatrix m).qdepth ≤ d' := by
        have hgen : ∀ (xs : List Nat) (ψ : SigmaB0Form),
            ψ.qdepth ≤ (bAllVars xs (countBoundTerm m) ψ).qdepth := by
          intro xs ψ; induction xs with
          | nil => exact Nat.le_refl _
          | cons _ xs' ihx => dsimp only [bAllVars, List.foldr_cons, SigmaB0Form.qdepth] at ihx ⊢; omega
        exact le_trans (hgen (uVars m ++ wVars m) (countDisjMatrix m)) (hdisj_form_eq ▸ hdisj_q)
      have hsub_disj_mat : substAC02 σ (pwTranslate N ρ_uw (countDisjMatrix m)) =
          .orList [.neg fSU, .orList [.neg fSW, .orList [.neg fSh, .orList [.neg fNq,
            .orList [.neg fMU, .neg fMW]]]]] := by
        dsimp only [countDisjMatrix, pwTranslate]
        simp only [substAC02_orList_eq, List.map_cons, List.map_nil]
        dsimp only [substAC02]
        rw [substAC02_const_preserved σ _ hcSU0, substAC02_const_preserved σ _ hcSW0,
          substAC02_const_preserved σ _ hcSh0, substAC02_const_preserved σ _ hcNq0]
        dsimp only [fMU, fMW, pwTranslate]
        repeat (first | rfl | apply congrArg AC02Formula.orList | apply congrArg₂ List.cons)
      have hsub_d : ∀ (ψ : SigmaB0Form), ψ.qdepth ≤ (countDisjMatrix m).qdepth →
          (substAC02 σ (pwTranslate N ρ_uw ψ)).depth ≤ d' := fun ψ hq => by
        have h1 := substAC02_depth_le σ 0 (countCodeSubst_depth m B) (pwTranslate N ρ_uw ψ)
        have h2 := pwTranslate_depth_le N ψ ρ_uw
        omega
      have hsub_s : ∀ (ψ : SigmaB0Form), ψ.sizeExp ≤ (countSigmaB0Form m).sizeExp →
          (substAC02 σ (pwTranslate N ρ_uw ψ)).size + 4 ≤ maxSz := fun ψ hs => by
        have h1 := substAC02_size_le σ 1 (Nat.le_refl 1) (countCodeSubst_size m B) (pwTranslate N ρ_uw ψ)
        have h2 := pwTranslate_size_le_pow N ψ (N + 2) (le_refl _) ρ_uw hρ_uw_le
        have h3 := Nat.pow_le_pow_right (by omega : 1 ≤ N + 2) hs
        omega
      have hwrap_orR : ∀ (ψ₁ ψ₂ : AC02Formula E) (b_in : AC0FregeBuilder cnf d' maxSz)
          (idx : Nat) (h1nx : ψ₁.hasNoXor = true) (h2nx : ψ₂.hasNoXor = true)
          (hd : (⟨[], [.orList [ψ₁, ψ₂]]⟩ : AC0Sequent E).depth ≤ d')
          (hs : (⟨[], [.orList [ψ₁, ψ₂]]⟩ : AC0Sequent E).size ≤ maxSz),
          ac0FregeGet (ac0FregeRun [] b_in.steps) idx = some ⟨[], [ψ₂]⟩ →
          StRes b_in ⟨[], [.orList [ψ₁, ψ₂]]⟩ 1 := fun ψ₁ ψ₂ b_in idx h1nx h2nx hd hs hget =>
        pushOrR b_in idx 1 [ψ₁, ψ₂] [] [] (by simp)
          (by simp [AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor, h1nx, h2nx]) hget hd hs
      let F5 : AC02Formula E := .orList [.neg fMU, .neg fMW]
      let F4 : AC02Formula E := .orList [.neg fNq, F5]
      let F3 : AC02Formula E := .orList [.neg fSh, F4]
      let F2 : AC02Formula E := .orList [.neg fSW, F3]
      let F1 : AC02Formula E := .orList [.neg fSU, F2]
      have hnxSU : fSU.hasNoXor = true := isConstAC02_hasNoXor _ hcSU
      have hnxSW : fSW.hasNoXor = true := isConstAC02_hasNoXor _ hcSW
      have hnxSh : fSh.hasNoXor = true := isConstAC02_hasNoXor _ hcSh
      have hnxNq : fNq.hasNoXor = true := isConstAC02_hasNoXor _ hcNq
      have hnxMU : fMU.hasNoXor = true :=
        substAC02_hasNoXor σ (countCodeSubst_noXor m B) _ (pwTranslate_hasNoXor N _ _)
      have hnxMW : fMW.hasNoXor = true :=
        substAC02_hasNoXor σ (countCodeSubst_noXor m B) _ (pwTranslate_hasNoXor N _ _)
      have hdF1 : (⟨[], [F1]⟩ : AC0Sequent E).depth ≤ d' := by
        have h := hsub_d (countDisjMatrix m) (le_refl _)
        rw [hsub_disj_mat] at h; dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]
        rw [Nat.max_zero]; exact Nat.max_le.mpr ⟨Nat.zero_le _, by simpa [F1, F2, F3, F4, F5] using h⟩
      have hdF2 : (⟨[], [F2]⟩ : AC0Sequent E).depth ≤ d' := by
        dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, F1, AC02Formula.depth] at hdF1 ⊢
        rw [Nat.max_zero] at hdF1 ⊢; exact Nat.max_le.mpr ⟨Nat.zero_le _, by omega⟩
      have hdF3 : (⟨[], [F3]⟩ : AC0Sequent E).depth ≤ d' := by
        dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, F2, AC02Formula.depth] at hdF2 ⊢
        rw [Nat.max_zero] at hdF2 ⊢; exact Nat.max_le.mpr ⟨Nat.zero_le _, by omega⟩
      have hdF4 : (⟨[], [F4]⟩ : AC0Sequent E).depth ≤ d' := by
        dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, F3, AC02Formula.depth] at hdF3 ⊢
        rw [Nat.max_zero] at hdF3 ⊢; exact Nat.max_le.mpr ⟨Nat.zero_le _, by omega⟩
      have hsF1 : (⟨[], [F1]⟩ : AC0Sequent E).size ≤ maxSz := by
        have h := hsub_s (countDisjMatrix m) hsubExp_disj
        rw [hsub_disj_mat] at h
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, F1, F2, F3, F4, F5] at *
        omega
      have hsF2 : (⟨[], [F2]⟩ : AC0Sequent E).size ≤ maxSz := by
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, F1, AC02Formula.size] at hsF1 ⊢; omega
      have hsF3 : (⟨[], [F3]⟩ : AC0Sequent E).size ≤ maxSz := by
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, F2, AC02Formula.size] at hsF2 ⊢; omega
      have hsF4 : (⟨[], [F4]⟩ : AC0Sequent E).size ≤ maxSz := by
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, F3, AC02Formula.size] at hsF3 ⊢; omega
      have hf1_eq : substAC02 σ (pwTranslate N (assignList ρn ((uVars m ++ wVars m).zip vs))
          (countDisjMatrix m)) = F1 := by rw [hρ_uw_eq]; exact hsub_disj_mat
      rw [hf1_eq]
      by_cases hs1 : ls₁.Pairwise (· < ·)
      · by_cases hs2 : ls₂.Pairwise (· < ·)
        · by_cases hsh : ∃ x ∈ ls₁, x ∈ ls₂
          · by_cases hneq : ls₁ ≠ ls₂
            · have hls1_lt : ∀ u ∈ ls₁, u < B := fun u hu =>
                hvs u (hvs_eq ▸ List.mem_append_left _ hu)
              have hls2_lt : ∀ u ∈ ls₂, u < B := fun u hu =>
                hvs u (hvs_eq ▸ List.mem_append_right _ hu)
              let ex_e1 := exists_edge_of_sorted_tuple ls₁ hls1_len hs1 hls1_lt
              let e₁ := ex_e1.choose
              have he1_eq := ex_e1.choose_spec
              let ex_e2 := exists_edge_of_sorted_tuple ls₂ hls2_len hs2 hls2_lt
              let e₂ := ex_e2.choose
              have he2_eq := ex_e2.choose_spec
              have hne_e : e₁ ≠ e₂ := fun heq => by
                dsimp only [e₁, e₂] at heq
                exact hneq (by rw [← he1_eq, ← he2_eq, heq])
              let v_nat := hsh.choose
              have hv_in1 := hsh.choose_spec.1
              have hv_in2 := hsh.choose_spec.2
              have hv_lt : v_nat < B := hls1_lt v_nat hv_in1
              let v : Fin B := ⟨v_nat, hv_lt⟩
              have he1_inc : e₁ ∈ completeInc m B v :=
                (mem_completeInc_iff m B v e₁).mpr ((mem_edge_list_iff_mem_combEdgeSet e₁ v).mp (he1_eq ▸ hv_in1))
              have he2_inc : e₂ ∈ completeInc m B v :=
                (mem_completeInc_iff m B v e₂).mpr ((mem_edge_list_iff_mem_combEdgeSet e₂ v).mp (he2_eq ▸ hv_in2))
              let ex_i1 := mem_completeInc_exists he1_inc
              let i₁ := ex_i1.choose
              have hi1_eq := ex_i1.choose_spec
              let ex_i2 := mem_completeInc_exists he2_inc
              let i₂ := ex_i2.choose
              have hi2_eq := ex_i2.choose_spec
              have hi_ne : i₁.val ≠ i₂.val := fun heq => by
                have hfin : i₁ = i₂ := Fin.ext heq
                dsimp only [i₁, i₂] at hfin
                exact hne_e (by rw [← hi1_eq, ← hi2_eq, hfin])
              have hMU_eq : fMU = .var e₁ := by
                have hcode : (tupleCodeTerm (countBoundTerm m) us).evalLen ρ_uw (singleLen N) =
                    (edgeCode m B e₁).val := by
                  rw [tupleCodeTerm_evalLen, hB_uw]; dsimp only [us]; rw [hmap_u, ← he1_eq]; rfl
                have hlt := (edgeCode m B e₁).isLt
                dsimp only [fMU, pwTranslate]
                rw [hcode]
                split_ifs
                · dsimp only [substAC02, σ, countCodeSubst]; rw [Fin.eta, edgeOfCode_edgeCode]
                all_goals omega
              have hMW_eq : fMW = .var e₂ := by
                have hcode : (tupleCodeTerm (countBoundTerm m) ws).evalLen ρ_uw (singleLen N) =
                    (edgeCode m B e₂).val := by
                  rw [tupleCodeTerm_evalLen, hB_uw]; dsimp only [ws]; rw [hmap_w, ← he2_eq]; rfl
                have hlt := (edgeCode m B e₂).isLt
                dsimp only [fMW, pwTranslate]
                rw [hcode]
                split_ifs
                · dsimp only [substAC02, σ, countCodeSubst]; rw [Fin.eta, edgeOfCode_edgeCode]
                all_goals omega
              have hF5_eq : F5 = .orList [.neg (.var e₁), .neg (.var e₂)] := by
                dsimp only [F5]; rw [hMU_eq, hMW_eq]
              have hdF5 : (⟨[], [F5]⟩ : AC0Sequent E).depth ≤ d' := by
                rw [hF5_eq]; dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]
                omega
              have hsF5 : (⟨[], [F5]⟩ : AC0Sequent E).size ≤ maxSz := by
                rw [hF5_eq]; dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]
                omega
              have hF5_res : { r : VarRes b₁ ⟨[], [F5]⟩ 8 // True } := by
                let incV := completeInc m B v
                have hi1_get : incV[i₁.val]'i₁.isLt = e₁ := by
                  simpa [incV, i₁, List.get_eq_getElem] using hi1_eq
                have hi2_get : incV[i₂.val]'i₂.isLt = e₂ := by
                  simpa [incV, i₂, List.get_eq_getElem] using hi2_eq
                if hlt : i₁.val < i₂.val then
                  let c_ov : Clause E := [⟨e₁, false⟩, ⟨e₂, false⟩]
                  have hc_mem : c_ov ∈ cnf := by
                    dsimp only [cnf, countCompleteCNF, countCNF, modPPartitionCNF,
                      UniformCountSpec.toModPPartitionSpec, completeCountSpec]
                    exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_cons_of_mem _
                      (List.mem_flatMap.mpr ⟨i₁, List.mem_finRange i₁, List.mem_filterMap.mpr
                        ⟨i₂, List.mem_finRange i₂, by
                          change (if i₁.val < i₂.val then some [⟨incV[i₁.val]'i₁.isLt, false⟩,
                            ⟨incV[i₂.val]'i₂.isLt, false⟩] else none) = some c_ov
                          simp [hlt, hi1_get, hi2_get, c_ov]⟩⟩)⟩
                  have hcl_eq : clauseToAC02 c_ov = F5 := by
                    rw [hF5_eq]; rfl
                  let rH := pushSt b₁ (.hyp c_ov) (decide_eq_true hc_mem)
                    (by rw [AC0FregeStep.sequent, hcl_eq]; exact hdF5)
                    (by rw [AC0FregeStep.sequent, hcl_eq]; exact hsF5)
                  exact ⟨{
                    builder := rH.builder, idx := rH.idx, mono := rH.mono,
                    get_eq := by rw [← hcl_eq]; exact rH.get_eq,
                    len_le := by rw [rH.len_eq]; omega
                  }, trivial⟩
                else
                  have hlt : i₂.val < i₁.val :=
                    Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hi_ne.symm
                  let c_ov : Clause E := [⟨e₂, false⟩, ⟨e₁, false⟩]
                  have hc_mem : c_ov ∈ cnf := by
                    dsimp only [cnf, countCompleteCNF, countCNF, modPPartitionCNF,
                      UniformCountSpec.toModPPartitionSpec, completeCountSpec]
                    exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_cons_of_mem _
                      (List.mem_flatMap.mpr ⟨i₂, List.mem_finRange i₂, List.mem_filterMap.mpr
                        ⟨i₁, List.mem_finRange i₁, by
                          change (if i₂.val < i₁.val then some [⟨incV[i₂.val]'i₂.isLt, false⟩,
                            ⟨incV[i₁.val]'i₁.isLt, false⟩] else none) = some c_ov
                          simp [hlt, hi1_get, hi2_get, c_ov]⟩⟩)⟩
                  let F5' : AC02Formula E := .orList [.neg (.var e₂), .neg (.var e₁)]
                  have hcl_eq : clauseToAC02 c_ov = F5' := rfl
                  let rH := pushSt b₁ (.hyp c_ov) (decide_eq_true hc_mem)
                    (by rw [AC0FregeStep.sequent, hcl_eq]
                        dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth, F5']; omega)
                    (by rw [AC0FregeStep.sequent, hcl_eq]
                        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, F5']; omega)
                  let rA2 := pushSt rH.builder (.ax (.neg (.var e₂))) rfl
                    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth,
                          AC02Formula.depth]; omega)
                    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
                          AC02Formula.size]; omega)
                  let rO2 := pushOrR rA2.builder rA2.idx 1 [.neg (.var e₁), .neg (.var e₂)] [.neg (.var e₂)] []
                    (by simp) (by simp [AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor]) rA2.get_eq
                    (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]; omega)
                    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
                  let rA1 := pushSt rO2.builder (.ax (.neg (.var e₁))) rfl
                    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth,
                          AC02Formula.depth]; omega)
                    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
                          AC02Formula.size]; omega)
                  let rO1 := pushOrR rA1.builder rA1.idx 0 [.neg (.var e₁), .neg (.var e₂)] [.neg (.var e₁)] []
                    (by simp) (by simp [AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor]) rA1.get_eq
                    (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]; omega)
                    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
                  let rOL := pushOrL rO1.builder [rO2.idx, rO1.idx] [.neg (.var e₂), .neg (.var e₁)] []
                    [.orList [.neg (.var e₁), .neg (.var e₂)]] rfl (by simp)
                    (by simp [AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor])
                    (fun q hq => by
                      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
                        List.not_mem_nil, or_false] at hq
                      rcases hq with rfl | rfl
                      · exact rO1.mono _ _ (rA1.mono _ _ rO2.get_eq)
                      · exact rO1.get_eq)
                    (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]; omega)
                    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
                  let rHW := pushStruct rOL.builder rH.idx [] [F5'] []
                    [F5', .orList [.neg (.var e₁), .neg (.var e₂)]]
                    (by refine (rOL.mono _ _ (rO1.mono _ _ (rA1.mono _ _
                          (rO2.mono _ _ (rA2.mono _ _ rH.get_eq))))).trans ?_
                        dsimp only [AC0FregeStep.sequent]; rw [hcl_eq])
                    (fun _ h => by cases h)
                    (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
                    rfl (by simp [F5', AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor])
                    (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth, F5']
                        omega)
                    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, F5']
                        omega)
                  let rC := pushCut rHW.builder rHW.idx rOL.idx F5' [] [.orList [.neg (.var e₁), .neg (.var e₂)]]
                    rHW.get_eq (rHW.mono _ _ rOL.get_eq)
                    (by rw [← hF5_eq]; exact hdF5) (by rw [← hF5_eq]; exact hsF5)
                  exact ⟨{
                    builder := rC.builder, idx := rC.idx,
                    mono := fun i S hi => rC.mono i S (rHW.mono i S (rOL.mono i S (rO1.mono i S
                      (rA1.mono i S (rO2.mono i S (rA2.mono i S (rH.mono i S hi))))))),
                    get_eq := by rw [hF5_eq]; exact rC.get_eq,
                    len_le := by
                      have h1 := rH.len_eq; have h2 := rA2.len_eq; have h3 := rO2.len_eq
                      have h4 := rA1.len_eq; have h5 := rO1.len_eq; have h6 := rOL.len_eq
                      have hw := rHW.len_eq; have h7 := rC.len_eq; omega
                  }, trivial⟩
              let r5 := hF5_res.1
              let r4 := hwrap_orR (.neg fNq) F5 r5.builder r5.idx hnxNq
                (by simp [F5, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor, hnxMU, hnxMW]) hdF4 hsF4 r5.get_eq
              let r3 := hwrap_orR (.neg fSh) F4 r4.builder r4.idx hnxSh
                (by simp [F4, F5, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor, hnxNq, hnxMU, hnxMW])
                hdF3 hsF3 r4.get_eq
              let r2 := hwrap_orR (.neg fSW) F3 r3.builder r3.idx hnxSW
                (by simp [F3, F4, F5, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor, hnxSh, hnxNq, hnxMU, hnxMW])
                hdF2 hsF2 r3.get_eq
              let r1 := hwrap_orR (.neg fSU) F2 r2.builder r2.idx hnxSU
                (by simp [F2, F3, F4, F5, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor,
                  hnxSW, hnxSh, hnxNq, hnxMU, hnxMW]) hdF1 hsF1 r2.get_eq
              exact ⟨{
                builder := r1.builder, idx := r1.idx,
                mono := fun i S hi => r1.mono i S (r2.mono i S (r3.mono i S (r4.mono i S (r5.mono i S hi)))),
                get_eq := r1.get_eq,
                len_le := by
                  have a1 := r5.len_le; have a2 := r4.len_eq; have a3 := r3.len_eq
                  have a4 := r2.len_eq; have a5 := r1.len_eq; dsimp only [disjLeafBound]; omega
              }, trivial⟩
            · -- `ls₁ = ls₂`: emit `fNq = false`, negate to `.neg fNq`, wrap 4 `orR`s!
              have hfNq_ev : fNq.eval (fun _ => false) = false := by
                dsimp only [fNq]
                rw [castConstAC02_eval (fun _ => false) (fun _ => false) fNq0 hcNq0]
                dsimp only [fNq0]; rw [eval_pw_tuplesNeq _ _ _ (by simp [us, ws, uVars_len, wVars_len]),
                  hmap_u, hmap_w, decide_eq_false_iff_not]; exact hneq
              have hfNq_d : fNq.depth ≤ d' := by
                refine le_trans (castConstAC02_depth _)
                  (le_trans (pwTranslate_depth_le N (tuplesNeqForm us ws) ρ_uw) (le_trans ?_ hq_disj_mat))
                dsimp only [countDisjMatrix, SigmaB0Form.qdepth, us, ws]
                refine le_trans ?_ (Nat.le_add_left _ 1)
                refine le_trans ?_ (Nat.le_max_right _ _)
                refine le_trans ?_ (Nat.le_add_left _ 1)
                refine le_trans ?_ (Nat.le_max_right _ _)
                refine le_trans ?_ (Nat.le_add_left _ 1)
                refine le_trans ?_ (Nat.le_max_right _ _)
                refine le_trans ?_ (Nat.le_add_left _ 1)
                exact Nat.le_max_left _ _
              have hfNq_s : fNq.size + 4 ≤ maxSz := by
                have h1 := hsub_s (tuplesNeqForm us ws) (le_trans (by
                  dsimp only [countDisjMatrix, SigmaB0Form.sizeExp, us, ws]
                  refine le_trans ?_ (Nat.le_add_right _ 2)
                  refine le_trans ?_ (Nat.le_max_right _ _)
                  refine le_trans ?_ (Nat.le_add_right _ 2)
                  refine le_trans ?_ (Nat.le_max_right _ _)
                  refine le_trans ?_ (Nat.le_add_right _ 2)
                  refine le_trans ?_ (Nat.le_max_right _ _)
                  refine le_trans ?_ (Nat.le_add_right _ 2)
                  refine le_trans ?_ (Nat.le_max_left _ _)
                  exact Nat.le_add_right _ 1) hsubExp_disj)
                change (substAC02 σ fNq0).size + 4 ≤ maxSz at h1
                rwa [substAC02_const_preserved σ _ hcNq0] at h1
              let rC := emitConstAC02 b₁ fNq hcNq hfNq_d hfNq_s
              let rN := pushNegR rC.builder rC.idx fNq [] []
                (rC.get_false hfNq_ev)
                (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]
                    rw [Nat.max_zero]; exact hfNq_d)
                (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
              let r4 := pushOrR rN.builder rN.idx 0 [.neg fNq, F5] [] [] (by simp)
                (by simp [F5, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor, hnxNq, hnxMU, hnxMW])
                rN.get_eq hdF4 hsF4
              let r3 := hwrap_orR (.neg fSh) F4 r4.builder r4.idx hnxSh
                (by simp [F4, F5, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor, hnxNq, hnxMU, hnxMW])
                hdF3 hsF3 r4.get_eq
              let r2 := hwrap_orR (.neg fSW) F3 r3.builder r3.idx hnxSW
                (by simp [F3, F4, F5, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor,
                  hnxSh, hnxNq, hnxMU, hnxMW]) hdF2 hsF2 r3.get_eq
              let r1 := hwrap_orR (.neg fSU) F2 r2.builder r2.idx hnxSU
                (by simp [F2, F3, F4, F5, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor,
                  hnxSW, hnxSh, hnxNq, hnxMU, hnxMW]) hdF1 hsF1 r2.get_eq
              exact ⟨{
                builder := r1.builder, idx := r1.idx,
                mono := fun i S hi =>
                  r1.mono i S (r2.mono i S (r3.mono i S (r4.mono i S (rN.mono i S (rC.mono i S hi))))),
                get_eq := r1.get_eq,
                len_le := by
                  have hcs : fNq.size ≤ 3 * m + 1 :=
                    le_trans (castConstAC02_size (n₂ := E) fNq0)
                      (by simpa [us, uVars_len] using pwTranslate_tuplesNeq_size (n := N) us ws ρ_uw)
                  have a0 := rC.len_le; have a1 := rN.len_eq; have a2 := r4.len_eq
                  have a3 := r3.len_eq; have a4 := r2.len_eq; have a5 := r1.len_eq
                  dsimp only [disjLeafBound]; omega
              }, trivial⟩
          · -- `¬ ∃ x ∈ ls₁, x ∈ ls₂`: emit `fSh = false`, wrap!
            have hfSh_ev : fSh.eval (fun _ => false) = false := by
              dsimp only [fSh]
              rw [castConstAC02_eval (fun _ => false) (fun _ => false) fSh0 hcSh0]
              dsimp only [fSh0]; rw [eval_pw_tuplesShare, hmap_u, hmap_w, decide_eq_false_iff_not]; exact hsh
            have hfSh_d : fSh.depth ≤ d' := by
              refine le_trans (castConstAC02_depth _)
                (le_trans (pwTranslate_depth_le N (tuplesShareForm us ws) ρ_uw) (le_trans ?_ hq_disj_mat))
              dsimp only [countDisjMatrix, SigmaB0Form.qdepth, us, ws]
              refine le_trans ?_ (Nat.le_add_left _ 1)
              refine le_trans ?_ (Nat.le_max_right _ _)
              refine le_trans ?_ (Nat.le_add_left _ 1)
              refine le_trans ?_ (Nat.le_max_right _ _)
              refine le_trans ?_ (Nat.le_add_left _ 1)
              exact Nat.le_max_left _ _
            have hfSh_s : fSh.size + 4 ≤ maxSz := by
              have h1 := hsub_s (tuplesShareForm us ws) (le_trans (by
                dsimp only [countDisjMatrix, SigmaB0Form.sizeExp, us, ws]
                refine le_trans ?_ (Nat.le_add_right _ 2)
                refine le_trans ?_ (Nat.le_max_right _ _)
                refine le_trans ?_ (Nat.le_add_right _ 2)
                refine le_trans ?_ (Nat.le_max_right _ _)
                refine le_trans ?_ (Nat.le_add_right _ 2)
                refine le_trans ?_ (Nat.le_max_left _ _)
                exact Nat.le_add_right _ 1) hsubExp_disj)
              change (substAC02 σ fSh0).size + 4 ≤ maxSz at h1
              rwa [substAC02_const_preserved σ _ hcSh0] at h1
            let rC := emitConstAC02 b₁ fSh hcSh hfSh_d hfSh_s
            let rN := pushNegR rC.builder rC.idx fSh [] []
              (rC.get_false hfSh_ev)
              (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]
                  rw [Nat.max_zero]; exact hfSh_d)
              (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
            let r3 := pushOrR rN.builder rN.idx 0 [.neg fSh, F4] [] [] (by simp)
              (by simp [F4, F5, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor, hnxSh, hnxNq, hnxMU, hnxMW])
              rN.get_eq hdF3 hsF3
            let r2 := hwrap_orR (.neg fSW) F3 r3.builder r3.idx hnxSW
              (by simp [F3, F4, F5, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor,
                hnxSh, hnxNq, hnxMU, hnxMW]) hdF2 hsF2 r3.get_eq
            let r1 := hwrap_orR (.neg fSU) F2 r2.builder r2.idx hnxSU
              (by simp [F2, F3, F4, F5, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor,
                hnxSW, hnxSh, hnxNq, hnxMU, hnxMW]) hdF1 hsF1 r2.get_eq
            exact ⟨{
              builder := r1.builder, idx := r1.idx,
              mono := fun i S hi => r1.mono i S (r2.mono i S (r3.mono i S (rN.mono i S (rC.mono i S hi)))),
              get_eq := r1.get_eq,
              len_le := by
                have hcs : fSh.size ≤ m * (2 * m + 3) + 1 :=
                  le_trans (castConstAC02_size (n₂ := E) fSh0)
                    (by simpa [us, ws, uVars_len, wVars_len] using
                      pwTranslate_tuplesShare_size (n := N) us ws ρ_uw)
                have a0 := rC.len_le; have a1 := rN.len_eq; have a2 := r3.len_eq
                have a3 := r2.len_eq; have a4 := r1.len_eq
                have hm1 : m * (2 * m + 3) = 2 * m * m + 3 * m := by ring
                dsimp only [disjLeafBound]; omega
            }, trivial⟩
        · -- `¬ ls₂.Pairwise`: emit `fSW = false`, wrap!
          have hfSW_ev : fSW.eval (fun _ => false) = false := by
            dsimp only [fSW]
            rw [castConstAC02_eval (fun _ => false) (fun _ => false) fSW0 hcSW0]
            dsimp only [fSW0]; rw [eval_pw_isSorted, hmap_w, decide_eq_false_iff_not]; exact hs2
          have hfSW_d : fSW.depth ≤ d' := by
            refine le_trans (castConstAC02_depth _)
              (le_trans (pwTranslate_depth_le N (isSortedForm ws) ρ_uw) (le_trans ?_ hq_disj_mat))
            dsimp only [countDisjMatrix, SigmaB0Form.qdepth, ws]
            refine le_trans ?_ (Nat.le_add_left _ 1)
            refine le_trans ?_ (Nat.le_max_right _ _)
            refine le_trans ?_ (Nat.le_add_left _ 1)
            exact Nat.le_max_left _ _
          have hfSW_s : fSW.size + 4 ≤ maxSz := by
            have h1 := hsub_s (isSortedForm ws) (le_trans (by
              dsimp only [countDisjMatrix, SigmaB0Form.sizeExp, ws]
              refine le_trans ?_ (Nat.le_add_right _ 2)
              refine le_trans ?_ (Nat.le_max_right _ _)
              refine le_trans ?_ (Nat.le_add_right _ 2)
              refine le_trans ?_ (Nat.le_max_left _ _)
              exact Nat.le_add_right _ 1) hsubExp_disj)
            change (substAC02 σ fSW0).size + 4 ≤ maxSz at h1
            rwa [substAC02_const_preserved σ _ hcSW0] at h1
          let rC := emitConstAC02 b₁ fSW hcSW hfSW_d hfSW_s
          let rN := pushNegR rC.builder rC.idx fSW [] []
            (rC.get_false hfSW_ev)
            (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]
                rw [Nat.max_zero]; exact hfSW_d)
            (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
          let r2 := pushOrR rN.builder rN.idx 0 [.neg fSW, F3] [] [] (by simp)
            (by simp [F3, F4, F5, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor,
              hnxSW, hnxSh, hnxNq, hnxMU, hnxMW])
            rN.get_eq hdF2 hsF2
          let r1 := hwrap_orR (.neg fSU) F2 r2.builder r2.idx hnxSU
            (by simp [F2, F3, F4, F5, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor,
              hnxSW, hnxSh, hnxNq, hnxMU, hnxMW]) hdF1 hsF1 r2.get_eq
          exact ⟨{
            builder := r1.builder, idx := r1.idx,
            mono := fun i S hi => r1.mono i S (r2.mono i S (rN.mono i S (rC.mono i S hi))),
            get_eq := r1.get_eq,
            len_le := by
              have hcs : fSW.size ≤ 2 * m + 1 :=
                le_trans (castConstAC02_size (n₂ := E) fSW0)
                  (by simpa [ws, wVars_len] using pwTranslate_isSorted_size (n := N) ws ρ_uw)
              have a0 := rC.len_le; have a1 := rN.len_eq; have a2 := r2.len_eq; have a3 := r1.len_eq
              dsimp only [disjLeafBound]; omega
          }, trivial⟩
      · -- `¬ ls₁.Pairwise`: emit `fSU = false`, wrap!
        have hfSU_ev : fSU.eval (fun _ => false) = false := by
          dsimp only [fSU]
          rw [castConstAC02_eval (fun _ => false) (fun _ => false) fSU0 hcSU0]
          dsimp only [fSU0]; rw [eval_pw_isSorted, hmap_u, decide_eq_false_iff_not]; exact hs1
        have hfSU_d : fSU.depth ≤ d' := by
          refine le_trans (castConstAC02_depth _)
            (le_trans (pwTranslate_depth_le N (isSortedForm us) ρ_uw) (le_trans ?_ hq_disj_mat))
          dsimp only [countDisjMatrix, SigmaB0Form.qdepth, us]
          refine le_trans ?_ (Nat.le_add_left _ 1)
          exact Nat.le_max_left _ _
        have hfSU_s : fSU.size + 4 ≤ maxSz := by
          have h1 := hsub_s (isSortedForm us) (le_trans (by
            dsimp only [countDisjMatrix, SigmaB0Form.sizeExp, us]
            refine le_trans ?_ (Nat.le_add_right _ 2)
            refine le_trans ?_ (Nat.le_max_left _ _)
            exact Nat.le_add_right _ 1) hsubExp_disj)
          change (substAC02 σ fSU0).size + 4 ≤ maxSz at h1
          rwa [substAC02_const_preserved σ _ hcSU0] at h1
        let rC := emitConstAC02 b₁ fSU hcSU hfSU_d hfSU_s
        let rN := pushNegR rC.builder rC.idx fSU [] []
          (rC.get_false hfSU_ev)
          (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]
              rw [Nat.max_zero]; exact hfSU_d)
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
        let r1 := pushOrR rN.builder rN.idx 0 [.neg fSU, F2] [] [] (by simp)
          (by simp [F2, F3, F4, F5, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor,
            hnxSU, hnxSW, hnxSh, hnxNq, hnxMU, hnxMW]) rN.get_eq hdF1 hsF1
        exact ⟨{
          builder := r1.builder, idx := r1.idx,
          mono := fun i S hi => r1.mono i S (rN.mono i S (rC.mono i S hi)),
          get_eq := r1.get_eq,
          len_le := by
            have hcs : fSU.size ≤ 2 * m + 1 :=
              le_trans (castConstAC02_size (n₂ := E) fSU0)
                (by simpa [us, uVars_len] using pwTranslate_isSorted_size (n := N) us ρ_uw)
            have a0 := rC.len_le; have a1 := rN.len_eq; have a2 := r1.len_eq
            dsimp only [disjLeafBound]; omega
        }, trivial⟩)
  -- Assemble `[A_cov, A_disj]`, negate, extract `n`-th conjunct of `allFs`, cut with `D'`, and bound size:
  let disjTarget := substAC02 σ (pwTranslate N ρn (countDisjForm m))
  let φ_pair : AC02Formula E := .andList [covTarget, disjTarget]
  have hcov_at_disj : ac0FregeGet (ac0FregeRun [] rDisj.1.1.steps) rCov.1.2 = some ⟨[], [covTarget]⟩ :=
    rDisj.2.1 _ _ rCov.2.2.1
  have hdisj_at_disj : ac0FregeGet (ac0FregeRun [] rDisj.1.1.steps) rDisj.1.2 = some ⟨[], [disjTarget]⟩ := by
    refine rDisj.2.2.1.trans ?_
    dsimp only [disjTarget]; rw [hdisj_form_eq]
  have hvPair : (AC0FregeStep.andR [rCov.1.2, rDisj.1.2] [covTarget, disjTarget] [] []).isValid
      cnf (ac0FregeRun [] rDisj.1.1.steps) = true := by
    dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hcov_at_disj hdisj_at_disj ⊢
    simp only [List.length_cons, List.length_nil, List.all_nil, Bool.true_and, List.zip_cons_cons,
      List.zip_nil_right, List.all_cons, decide_true, hcov_at_disj, hdisj_at_disj]
  have hd_pair : (⟨[], [φ_pair]⟩ : AC0Sequent E).depth ≤ d' := by
    refine le_trans ?_ (Nat.le_max_right d ((countSigmaB0Form m).qdepth + 6))
    have h1 := substAC02_depth_le σ 0 (countCodeSubst_depth m B)
      (pwTranslate N ρn (.and (countCovForm m) (countDisjForm m)))
    have h2 := pwTranslate_depth_le N (.and (countCovForm m) (countDisjForm m)) ρn
    have heq : substAC02 σ (pwTranslate N ρn (.and (countCovForm m) (countDisjForm m))) = φ_pair := by
      dsimp only [pwTranslate]; rw [substAC02_andList_eq]; rfl
    have hq_and : (SigmaB0Form.and (countCovForm m) (countDisjForm m)).qdepth ≤
        (countSigmaB0Form m).qdepth := by
      dsimp only [countSigmaB0Form]; dsimp only [SigmaB0Form.qdepth]; omega
    rw [heq] at h1
    dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]
    simp only [Nat.max_zero, Nat.zero_max]
    omega
  have hs_pair4 : (⟨[], [φ_pair]⟩ : AC0Sequent E).size + 4 ≤ maxSz := by
    have h1 := substAC02_size_le σ 1 (Nat.le_refl 1) (countCodeSubst_size m B)
      (pwTranslate N ρn (.and (countCovForm m) (countDisjForm m)))
    have h2 := pwTranslate_size_le_pow N (.and (countCovForm m) (countDisjForm m)) (N + 2) (le_refl _) ρn hρn_le
    have heq : substAC02 σ (pwTranslate N ρn (.and (countCovForm m) (countDisjForm m))) = φ_pair := by
      dsimp only [pwTranslate]; rw [substAC02_andList_eq]; rfl
    rw [heq] at h1
    have hexp : (SigmaB0Form.and (countCovForm m) (countDisjForm m)).sizeExp ≤
        (countSigmaB0Form m).sizeExp := by
      dsimp only [countSigmaB0Form, SigmaB0Form.sizeExp]
      have hp := NumTerm.polyExp_pos (.len 0)
      have hmul : 1 * ((max (countCovForm m).sizeExp (countDisjForm m).sizeExp + 2 + 1) + 1) ≤
          (.len 0 : NumTerm).polyExp *
            ((max (countCovForm m).sizeExp (countDisjForm m).sizeExp + 2 + 1) + 1) :=
        Nat.mul_le_mul_right _ hp
      rw [Nat.one_mul] at hmul
      omega
    have h3 := Nat.pow_le_pow_right (by omega : 1 ≤ N + 2) hexp
    dsimp only [AC0Sequent.size, AC02Formula.size.sumSize] at *; omega
  have hs_pair : (⟨[], [φ_pair]⟩ : AC0Sequent E).size ≤ maxSz := by omega
  let rPair := pushSt rDisj.1.1 (.andR [rCov.1.2, rDisj.1.2] [covTarget, disjTarget] [] [])
    hvPair hd_pair hs_pair
  have hd_neg : (⟨[.neg φ_pair], []⟩ : AC0Sequent E).depth ≤ d' := by
    simpa [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth] using hd_pair
  have hs_neg : (⟨[.neg φ_pair], []⟩ : AC0Sequent E).size ≤ maxSz := by
    dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size] at hs_pair4 ⊢; omega
  let rNeg := pushNegL rPair.builder rPair.idx φ_pair [] [] rPair.get_eq hd_neg hs_neg
  let allFs := (List.range N).map fun k =>
    substAC02 σ (pwTranslate N (updateEnv (fun _ => 0) 0 k)
      (.neg (.and (countCovForm m) (countDisjForm m))))
  have hall_eq : substAC02 σ (pwTranslate N (fun _ => 0) (countSigmaB0Form m)) = .andList allFs := by
    dsimp only [countSigmaB0Form, pwTranslate, NumTerm.evalLen, singleLen]
    split_ifs
    · rw [substAC02_andList_eq, List.map_map]; rfl
    · omega
  have hall_nx : allFs.all AC02Formula.hasNoXor = true := by
    rw [List.all_eq_true]; intro f hf; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hf
    exact substAC02_hasNoXor σ (countCodeSubst_noXor m B) _ (pwTranslate_hasNoXor N _ _)
  have hall_len : n < allFs.length := by simp [allFs, hn_lt_N]
  have hall_n : allFs.getD n (.const false) = .neg φ_pair := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hall_len, Option.getD_some]
    dsimp only [allFs]; simp only [List.getElem_map, List.getElem_range]
    change AC02Formula.neg (substAC02 σ (.andList
      [pwTranslate N ρn (countCovForm m), pwTranslate N ρn (countDisjForm m)])) = .neg φ_pair
    rw [substAC02_andList_eq]; rfl
  have hvAll : (AC0FregeStep.andL rNeg.idx n allFs [] []).isValid cnf (ac0FregeRun [] rNeg.builder.steps) =
      true := by
    dsimp only [AC0FregeStep.isValid]
    rw [decide_eq_true hall_len, hall_nx, hall_n]
    have hg := rNeg.get_eq; dsimp only [ac0FregeGet] at hg; rw [hg]; simp
  have hd_all : (⟨[.andList allFs], []⟩ : AC0Sequent E).depth ≤ d' := by
    rw [← hall_eq]
    have h1 := substAC02_depth_le σ 0 (countCodeSubst_depth m B)
      (pwTranslate N (fun _ => 0) (countSigmaB0Form m))
    have h2 := pwTranslate_depth_le N (countSigmaB0Form m) (fun _ => 0)
    dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth] at *; rw [Nat.max_zero]; omega
  have hs_all : (⟨[.andList allFs], []⟩ : AC0Sequent E).size ≤ maxSz := by
    rw [← hall_eq]
    have h1 := substAC02_size_le σ 1 (Nat.le_refl 1) (countCodeSubst_size m B)
      (pwTranslate N (fun _ => 0) (countSigmaB0Form m))
    have h2 := pwTranslate_size_le_pow N (countSigmaB0Form m) (N + 2) (le_refl _) (fun _ => 0) (fun _ => Nat.zero_le _)
    dsimp only [AC0Sequent.size, AC02Formula.size.sumSize] at *; omega
  let rAll := pushSt rNeg.builder (.andL rNeg.idx n allFs [] []) hvAll hd_all hs_all
  have hD'_at_All : ac0FregeGet (ac0FregeRun [] rAll.builder.steps) (D'.steps.length - 1) =
      some ⟨[], [.andList allFs]⟩ := by
    have hg := rAll.mono _ _ (rNeg.mono _ _ (rPair.mono _ _ (rDisj.2.1 _ _ (rCov.2.1 _ _ hD'_last))))
    simpa [substSeqCount, hall_eq] using hg
  let rCut := pushCut rAll.builder (D'.steps.length - 1) rAll.idx (.andList allFs) [] []
    hD'_at_All rAll.get_eq (Nat.zero_le _) (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, maxSz]; omega)
  have hne_R : rCut.builder.steps ≠ [] := by
    have hl := rCut.len_eq; exact List.ne_nil_of_length_pos (by omega)
  have hlast_R : ac0FregeGet (ac0FregeRun [] rCut.builder.steps) (rCut.builder.steps.length - 1) =
      some ⟨[], []⟩ := by
    have heq : rCut.builder.steps.length - 1 = rCut.idx := by rw [rCut.idx_eq, rCut.len_eq]
    rw [heq]; exact rCut.get_eq
  let R : AC0FregeRefutation cnf d' := rCut.builder.toDerivation hne_R hlast_R
  have hR_sz := rCut.builder.toDerivation_symbolSize_le hne_R hlast_R
  -- Polynomial upper bound on `R.symbolSize` against `U := E + cnfSize cnf + m * n + 10`:
  let U := E + cnfSize cnf + m * n + 10
  have hU10 : 10 ≤ U := by dsimp only [U]; omega
  have hBU : B ≤ U := by dsimp only [B, U]; omega
  have hEU : E ≤ U := by dsimp only [U]; omega
  have hN_le : N ≤ U ^ m := Nat.pow_le_pow_left hBU m
  have h2Um : 1 ≤ U ^ m := Nat.pow_pos (by omega)
  have hN2_le : N + 2 ≤ 2 * U ^ m := by
    have hU2 : 2 ≤ U ^ m := le_trans (by omega : 2 ≤ U) (Nat.le_self_pow hm_ne U)
    omega
  have hpow_E : ∀ a : Nat, a ≤ E_max → (N + 2) ^ a ≤ (N + 2) ^ E_max := fun a ha =>
    Nat.pow_le_pow_right (by omega) ha
  have hNE_le : (N + 2) ^ E_max ≤ 2 ^ E_max * U ^ (m * E_max) := by
    calc (N + 2) ^ E_max
        ≤ (2 * U ^ m) ^ E_max := Nat.pow_le_pow_left hN2_le E_max
      _ = 2 ^ E_max * (U ^ m) ^ E_max := Nat.mul_pow 2 (U ^ m) E_max
      _ = 2 ^ E_max * U ^ (m * E_max) := by rw [← Nat.pow_mul]
  have hmax_le : maxSz ≤ 6 * 2 ^ E_max * U ^ (m * E_max) := by
    have hk := hpow_E k_pw (by dsimp only [E_max]; omega)
    have hs := hpow_E S_exp (by dsimp only [E_max]; omega)
    have h100 : 100 ≤ (N + 2) ^ E_max :=
      le_trans (le_trans (by decide : 100 ≤ 2 ^ 8) (Nat.pow_le_pow_left (by omega : 2 ≤ N + 2) 8))
        (hpow_E 8 (by dsimp only [E_max, S_exp]; omega))
    have h6 : maxSz ≤ 6 * (N + 2) ^ E_max := by dsimp only [maxSz]; omega
    have h6' := Nat.mul_le_mul_left 6 hNE_le
    rw [← Nat.mul_assoc] at h6'
    exact le_trans h6 h6'
  have hlen_cov : rCov.1.1.steps.length ≤ b0.steps.length + U ^ 2 * (16 * m + 60) := by
    have h1 := rCov.2.2.2
    simp only [List.length_singleton, Nat.pow_one] at h1
    have hB1 : B + 1 ≤ 2 * U := by omega
    have hcl : covLeafStepBound ≤ U * (8 * m + 30) := by
      dsimp only [covLeafStepBound]
      have hmul_eu := Nat.mul_le_mul_right (8 * m + 25) hEU
      have h5 : 4 ≤ U * 5 := by omega
      calc E * (8 * m + 25) + 4
          ≤ U * (8 * m + 25) + U * 5 := Nat.add_le_add hmul_eu h5
        _ = U * (8 * m + 30) := by ring
    have hmul : (B + 1) * covLeafStepBound ≤ (2 * U) * (U * (8 * m + 30)) :=
      Nat.mul_le_mul hB1 hcl
    have hre : 2 * U * (U * (8 * m + 30)) = U ^ 2 * (16 * m + 60) := by ring
    omega
  have hlen_disj : rDisj.1.1.steps.length ≤
      rCov.1.1.steps.length + 2 ^ (2 * m) * (2 * m * m + 6 * m + 30) * U ^ (2 * m) := by
    have h_len2 : (uVars m ++ wVars m).length = 2 * m := by
      rw [List.length_append, uVars_len, wVars_len, ← Nat.two_mul]
    have h1 : rDisj.1.1.steps.length ≤ rCov.1.1.steps.length + (B + 1) ^ (2 * m) * disjLeafBound := by
      simpa [h_len2] using rDisj.2.2.2
    have hB1 : B + 1 ≤ 2 * U := by omega
    have hpow : (B + 1) ^ (2 * m) ≤ 2 ^ (2 * m) * U ^ (2 * m) := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hB1 (2 * m)
    have hmul := Nat.mul_le_mul_right disjLeafBound hpow
    have hre : 2 ^ (2 * m) * U ^ (2 * m) * disjLeafBound =
        2 ^ (2 * m) * (2 * m * m + 6 * m + 30) * U ^ (2 * m) := by
      dsimp only [disjLeafBound]; ring
    omega
  have hU_ge1 : 1 ≤ U := by omega
  have hUm_ge1 : 1 ≤ U ^ (m * E_max) := Nat.pow_pos (by omega)
  have hU2m_ge1 : 1 ≤ U ^ (2 * m) := Nat.pow_pos (by omega)
  have hU2_le : U ^ 2 ≤ U ^ (2 * m) := Nat.pow_le_pow_right hU_ge1 (by omega)
  have hUb_le : U ^ (m * E_max) ≤ U ^ (m * E_max + 2 * m) :=
    Nat.pow_le_pow_right hU_ge1 (by omega)
  have hU2m_le : U ^ (2 * m) ≤ U ^ (m * E_max + 2 * m) :=
    Nat.pow_le_pow_right hU_ge1 (by omega)
  have hb0_le : b0.steps.length ≤ 2 ^ E_max * U ^ (m * E_max + 2 * m) := by
    have h1 : b0.steps.length ≤ (N + 2) ^ E_max :=
      le_trans hD'_len_le (hpow_E k_pw (by dsimp only [E_max]; omega))
    exact le_trans (le_trans h1 hNE_le) (Nat.mul_le_mul_left _ hUb_le)
  have hsteps_tot : rCut.builder.steps.length ≤
      (2 ^ E_max + 2 ^ (2 * m) * (8 * m * m + 16 * m + 150)) * U ^ (m * E_max + 2 * m) := by
    have ha : rCut.builder.steps.length = rDisj.1.1.steps.length + 4 := by
      have s1 := rPair.len_eq; have s2 := rNeg.len_eq; have s3 := rAll.len_eq; have s4 := rCut.len_eq
      omega
    have hcov_u : U ^ 2 * (16 * m + 60) ≤ U ^ (m * E_max + 2 * m) * (16 * m + 60) :=
      Nat.mul_le_mul_right _ (le_trans hU2_le hU2m_le)
    have hdisj_u : 2 ^ (2 * m) * (2 * m * m + 6 * m + 30) * U ^ (2 * m) ≤
        2 ^ (2 * m) * (2 * m * m + 6 * m + 30) * U ^ (m * E_max + 2 * m) :=
      Nat.mul_le_mul_left _ hU2m_le
    have h2m_ge : 1 ≤ 2 ^ (2 * m) := Nat.pow_pos (by omega)
    have h4_le : 4 ≤ 2 ^ (2 * m) * 4 * U ^ (m * E_max + 2 * m) := by
      have hpos : 1 ≤ 2 ^ (2 * m) * U ^ (m * E_max + 2 * m) :=
        Nat.mul_pos h2m_ge (Nat.pow_pos (by omega))
      calc 4 = 4 * 1 := by ring
        _ ≤ 4 * (2 ^ (2 * m) * U ^ (m * E_max + 2 * m)) := Nat.mul_le_mul_left 4 hpos
        _ = 2 ^ (2 * m) * 4 * U ^ (m * E_max + 2 * m) := by ring
    have hcov_2m : (16 * m + 60) ≤ 2 ^ (2 * m) * (16 * m + 60) :=
      Nat.le_mul_of_pos_left _ h2m_ge
    have hcomb : rCut.builder.steps.length ≤
        2 ^ E_max * U ^ (m * E_max + 2 * m) +
        (2 ^ (2 * m) * (2 * m * m + 22 * m + 94)) * U ^ (m * E_max + 2 * m) := by
      have hcov_2 : U ^ 2 * (16 * m + 60) ≤ (2 ^ (2 * m) * (16 * m + 60)) * U ^ (m * E_max + 2 * m) := by
        calc U ^ 2 * (16 * m + 60) ≤ U ^ (m * E_max + 2 * m) * (16 * m + 60) := hcov_u
          _ = (16 * m + 60) * U ^ (m * E_max + 2 * m) := by ring
          _ ≤ (2 ^ (2 * m) * (16 * m + 60)) * U ^ (m * E_max + 2 * m) :=
              Nat.mul_le_mul_right _ hcov_2m
      calc rCut.builder.steps.length
          = rDisj.1.1.steps.length + 4 := ha
        _ ≤ rCov.1.1.steps.length + 2 ^ (2 * m) * (2 * m * m + 6 * m + 30) * U ^ (2 * m) + 4 :=
            Nat.add_le_add_right hlen_disj 4
        _ ≤ b0.steps.length + U ^ 2 * (16 * m + 60) +
              2 ^ (2 * m) * (2 * m * m + 6 * m + 30) * U ^ (2 * m) + 4 :=
            Nat.add_le_add_right (Nat.add_le_add_right hlen_cov _) 4
        _ ≤ 2 ^ E_max * U ^ (m * E_max + 2 * m) +
              (2 ^ (2 * m) * (16 * m + 60)) * U ^ (m * E_max + 2 * m) +
              2 ^ (2 * m) * (2 * m * m + 6 * m + 30) * U ^ (m * E_max + 2 * m) +
              2 ^ (2 * m) * 4 * U ^ (m * E_max + 2 * m) :=
            Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hb0_le hcov_2) hdisj_u) h4_le
        _ = 2 ^ E_max * U ^ (m * E_max + 2 * m) +
              (2 ^ (2 * m) * (2 * m * m + 22 * m + 94)) * U ^ (m * E_max + 2 * m) := by ring
    have hcoef : 2 ^ (2 * m) * (2 * m * m + 22 * m + 94) ≤
        2 ^ (2 * m) * (8 * m * m + 16 * m + 150) := by
      refine Nat.mul_le_mul_left _ ?_
      have h6m : 6 * m ≤ 6 * m * m := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 6 (Nat.le_mul_of_pos_right m (by omega))
      calc 2 * m * m + 22 * m + 94
          ≤ 2 * m * m + 16 * m + 6 * m + 150 := by omega
        _ ≤ 2 * m * m + 16 * m + 6 * m * m + 150 :=
            Nat.add_le_add_right (Nat.add_le_add_left h6m _) 150
        _ = 8 * m * m + 16 * m + 150 := by ring
    have hcoef2 := Nat.mul_le_mul_right (U ^ (m * E_max + 2 * m)) hcoef
    calc rCut.builder.steps.length
        ≤ 2 ^ E_max * U ^ (m * E_max + 2 * m) +
            (2 ^ (2 * m) * (2 * m * m + 22 * m + 94)) * U ^ (m * E_max + 2 * m) := hcomb
      _ ≤ 2 ^ E_max * U ^ (m * E_max + 2 * m) +
            (2 ^ (2 * m) * (8 * m * m + 16 * m + 150)) * U ^ (m * E_max + 2 * m) :=
          Nat.add_le_add_left hcoef2 _
      _ = (2 ^ E_max + 2 ^ (2 * m) * (8 * m * m + 16 * m + 150)) * U ^ (m * E_max + 2 * m) := by ring
  have hprod : R.symbolSize ≤ C_tot * U ^ D_tot := by
    have hmul := Nat.mul_le_mul hsteps_tot hmax_le
    have hpow_exp : U ^ (m * E_max + 2 * m) * U ^ (m * E_max) = U ^ (2 * m * E_max + 2 * m) := by
      rw [← Nat.pow_add]; congr 1; ring
    have hpow_tot : U ^ (2 * m * E_max + 2 * m) ≤ U ^ D_tot :=
      Nat.pow_le_pow_right hU_ge1 (by dsimp only [D_tot]; omega)
    have h1_le : 1 ≤ U ^ D_tot := Nat.pow_pos (by omega)
    calc R.symbolSize
        ≤ rCut.builder.steps.length * maxSz + 1 := hR_sz
      _ ≤ ((2 ^ E_max + 2 ^ (2 * m) * (8 * m * m + 16 * m + 150)) * U ^ (m * E_max + 2 * m)) *
            (6 * 2 ^ E_max * U ^ (m * E_max)) + 1 := Nat.add_le_add_right hmul 1
      _ = ((2 ^ E_max + 2 ^ (2 * m) * (8 * m * m + 16 * m + 150)) * 6 * 2 ^ E_max) *
            U ^ (2 * m * E_max + 2 * m) + 1 := by
            rw [← hpow_exp]; ring
      _ ≤ ((2 ^ E_max + 2 ^ (2 * m) * (8 * m * m + 16 * m + 150)) * 8 * 2 ^ E_max) *
            U ^ D_tot + 10 * U ^ D_tot := by
            refine Nat.add_le_add ?_ (by omega)
            refine Nat.mul_le_mul ?_ hpow_tot
            have h68 : 6 ≤ 8 := by decide
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h68)
      _ = C_tot * U ^ D_tot := by dsimp only [C_tot]; ring
  exact Nat.not_lt_of_ge hprod (hlb R)



end PNP.CountMV0Independence
