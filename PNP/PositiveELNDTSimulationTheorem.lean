/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PositiveNegNormalFormCore
import PNP.PositiveThresholdCountingAndPHP
import PNP.PositiveThreshDecCore

/-!
# Das–Delkos (2025) `§6.4–§6.5`: `eLNDT+` Polynomially Simulates `eLNDT` (`Theorem 6.1`)

This module completes the proof of Theorem 6.1 of Anupam Das and Avgerinos Delkos,
*Proof complexity of positive branching programs*, *Logical Methods in Computer Science*
**21(1):23** (published `2025-03-11`, `https://doi.org/10.46298/lmcs-21(1:23)2025`), building on
the generalised threshold decisions of `PNP.PositiveThreshDecCore` (`§6.3`) and the positive-negative
normal form of `PNP.PositiveNegNormalFormCore` (`§6.2`):

1. **Section 1 — Threshold Substitution `·^k`, `eLNDT+_k(P)`, & `Lemma 6.12` (`§6.4`):**
   - Variable collection `formVars`/`proofVars`, `pHat`, `simThreshLists`, deterministic memoized
     two-pass topological compiler `compileProofK` (`Remarks 6.7 & 6.10`) with `|A^k| ≤ |A|`,
     intermediate system `PosELNDTKStep`/`PosELNDTKProof` (`Definition 6.11`), and
     `posELNDTK_lemma612` (`Lemma 6.12`, expanding `t^{p̂_v}_k ⊢ t^{p̂_v}_k` via `Proposition 3.20`).
2. **Section 2 — `Proposition 6.13`, `Lemma 6.14`, & `Theorem 6.1` (`§6.5`):**
   - `posBuf_prop613` (Eqs. (6.12)–(6.13)), `posBuf_lemma614` (`t^p_k, Γ ⊢ Δ, t^p_{k+1}`), and
     **`posELNDT_thm61_p_simulates_eLNDT`** (`Theorem 6.1`: `eLNDT+ ≤_p eLNDT` over positive
     extension-free sequents directly from live `BDK20ExtendedBPCore.ELNDTProof`, looping strictly
     over `0 ≤ k ≤ m` with `m + 2` cuts).

## Literature Reference

- A. Das & A. Delkos, *Proof complexity of positive branching programs*, *Logical Methods in
  Computer Science* **21(1):23** (2025), `https://doi.org/10.46298/lmcs-21(1:23)2025`.
-/

set_option autoImplicit false

namespace PNP.PositiveELNDTSimulationTheorem

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BDK20DecisionTreeSequentCore
open PNP.BDK20ExtendedBPCore
open PNP.PositiveBranchingSequentCore
open PNP.PositiveThresholdCountingCore
open PNP.PositiveThresholdCountingAndPHP
open PNP.PositiveNegNormalFormCore
open PNP.PositiveThreshDecCore

/-! ## Section 1: Threshold Substitution `·^k`, `eLNDT+_k(P)`, & `Lemma 6.12` (`§6.4`) -/

/-- Collect all propositional variables occurring in an `ENDTForm n`. -/
def formVars {n : Nat} : ENDTForm n → List (Fin n)
  | .const _ => []
  | .atom l => [l.var]
  | .ext _ => []
  | .or A B => formVars A ++ formVars B
  | .ite A l B => l.var :: (formVars A ++ formVars B)

/-- Length of `formVars A` is bounded by `A.size`. -/
theorem length_formVars_le {n : Nat} : ∀ A : ENDTForm n, (formVars A).length ≤ A.size
  | .const _ => by simp [formVars, ENDTForm.size]
  | .atom _ => by simp [formVars, ENDTForm.size]
  | .ext _ => by simp [formVars, ENDTForm.size]
  | .or A B => by
      have h1 := length_formVars_le A; have h2 := length_formVars_le B
      simp only [formVars, List.length_append, ENDTForm.size]; omega
  | .ite A _ B => by
      have h1 := length_formVars_le A; have h2 := length_formVars_le B
      simp only [formVars, List.length_cons, List.length_append, ENDTForm.size]; omega

/-- Collect all propositional variables occurring in a sequent `S`. -/
def seqVars {n : Nat} (S : BDKSeq (ENDTForm n)) : List (Fin n) :=
  S.ant.flatMap formVars ++ S.suc.flatMap formVars

/-- Length of `seqVars S` is bounded by `S.size ENDTForm.size`. -/
theorem length_seqVars_le {n : Nat} (S : BDKSeq (ENDTForm n)) :
    (seqVars S).length ≤ S.size ENDTForm.size := by
  have hfm : ∀ xs : List (ENDTForm n),
      (xs.flatMap formVars).length ≤ (xs.map ENDTForm.size).sum := by
    intro xs; induction xs with
    | nil => simp
    | cons A rest ih =>
        have hA := length_formVars_le A
        simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]; omega
  dsimp only [seqVars, BDKSeq.size]
  rw [List.length_append]
  have h1 := hfm S.ant; have h2 := hfm S.suc; omega

/-- Collect all propositional variables occurring in `P.env` and `P.steps`. -/
def proofVars {n : Nat} {goal : BDKSeq (ENDTForm n)} (P : PosNegELNDTProof goal) : List (Fin n) :=
  P.env.env.defs.flatMap formVars ++ (P.steps.map PosNegELNDTStep.sequent).flatMap seqVars

/-- Length of `proofVars P` is bounded by `P.size`. -/
theorem length_proofVars_le {n : Nat} {goal : BDKSeq (ENDTForm n)} (P : PosNegELNDTProof goal) :
    (proofVars P).length ≤ P.size := by
  have h1 : (P.env.env.defs.flatMap formVars).length ≤ P.env.size := by
    dsimp only [PosNegENDTExtEnv.size, ENDTExtEnv.size]
    induction P.env.env.defs with
    | nil => simp
    | cons A rest ih =>
        have hA := length_formVars_le A
        simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]; omega
  have h2 : ((P.steps.map PosNegELNDTStep.sequent).flatMap seqVars).length ≤
      (P.steps.map (fun s => s.sequent.size ENDTForm.size)).sum := by
    induction P.steps with
    | nil => simp
    | cons s rest ih =>
        have hS := length_seqVars_le s.sequent
        simp only [List.map_cons, List.flatMap_cons, List.length_append, List.sum_cons]; omega
  dsimp only [proofVars, PosNegELNDTProof.size]
  rw [List.length_append]; omega

/-- Deleting one occurrence of `v` from `p` via `splitAtElem` (`p̂_v`, `§6.4`). -/
def pHat {n : Nat} (p : List (Fin n)) (v : Fin n) : List (Fin n) :=
  match splitAtElem v p with
  | some (pre, suf) => pre ++ suf
  | none => p

/-- Length of `pHat p v` is at most `p.length`. -/
theorem length_pHat_le {n : Nat} (p : List (Fin n)) (v : Fin n) : (pHat p v).length ≤ p.length := by
  dsimp only [pHat]
  by_cases hv : v ∈ p
  · obtain ⟨pre, suf, hsp, heq⟩ := splitAtElem_spec v p hv
    rw [hsp, heq]; simp only [List.length_append, List.length_cons]; omega
  · cases hsp : splitAtElem v p with
    | none => exact Nat.le_refl _
    | some ps =>
        -- If `splitAtElem` returned `some`, `v ∈ p`, contradicting `hv`.
        have hmem : ∀ xs : List (Fin n), ∀ a b, splitAtElem v xs = some (a, b) → v ∈ xs := by
          intro xs; induction xs with
          | nil => intro _ _ h; simp [splitAtElem] at h
          | cons x rest ih =>
              intro a b h; dsimp only [splitAtElem] at h
              by_cases hxv : x = v
              · subst hxv; exact List.mem_cons_self
              · simp only [hxv, ↓reduceIte] at h
                cases hr : splitAtElem v rest with
                | none => rw [hr] at h; cases h
                | some ab => exact List.mem_cons_of_mem _ (ih ab.1 ab.2 hr)
        exact absurd (hmem p ps.1 ps.2 hsp) hv

/-- Variable-list family needed for `stBase` across all `v ∈ p` (`Proposition 6.13` and `§6.4–§6.5`):
`p`, `[v]`, `p̂_v`, `v :: p̂_v`, and `pullLists v suf pre` for each `p = pre ++ v :: suf`. -/
def simThreshLists {n : Nat} (p : List (Fin n)) : List (List (Fin n)) :=
  p :: p.flatMap (fun v =>
    match splitAtElem v p with
    | some (pre, suf) => [[v], pre ++ suf, v :: (pre ++ suf)] ++ pullLists v suf pre
    | none => [])

/-- Specification and size bounds for `simThreshLists p`. -/
theorem simThreshLists_spec {n : Nat} (p : List (Fin n)) :
    p ∈ simThreshLists p ∧
    (∀ l ∈ simThreshLists p, l.length ≤ p.length) ∧
    (simThreshLists p).length ≤ 5 * (p.length + 1) ^ 2 ∧
    (∀ v ∈ p, ∃ pre suf, splitAtElem v p = some (pre, suf) ∧ p = pre ++ v :: suf ∧
      pHat p v = pre ++ suf ∧ [v] ∈ simThreshLists p ∧ (pre ++ suf) ∈ simThreshLists p ∧
      (v :: (pre ++ suf)) ∈ simThreshLists p ∧
      ∀ l ∈ pullLists v suf pre, l ∈ simThreshLists p) := by
  have hflat : ∀ vs : List (Fin n), (∀ v ∈ vs, v ∈ p) →
      (∀ l ∈ vs.flatMap (fun v =>
          match splitAtElem v p with
          | some (pre, suf) => [[v], pre ++ suf, v :: (pre ++ suf)] ++ pullLists v suf pre
          | none => []), l.length ≤ p.length) ∧
      (vs.flatMap (fun v =>
          match splitAtElem v p with
          | some (pre, suf) => [[v], pre ++ suf, v :: (pre ++ suf)] ++ pullLists v suf pre
          | none => [])).length ≤ vs.length * (3 * p.length + 4) := by
    intro vs hvs
    induction vs with
    | nil => exact ⟨(fun _ h => nomatch h), by simp⟩
    | cons v rest ih =>
        have hv : v ∈ p := hvs v List.mem_cons_self
        obtain ⟨pre, suf, hsp, heq⟩ := splitAtElem_spec v p hv
        have hp_len : p.length = pre.length + suf.length + 1 := by rw [heq]; simp; omega
        have hpull := pullLists_spec v suf pre
        obtain ⟨ihMax, ihLen⟩ := ih (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
        refine ⟨fun l hl => ?_, ?_⟩
        · simp only [List.flatMap_cons, hsp, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false] at hl
          rcases hl with ((rfl | rfl | rfl) | hl1) | hl2
          · simp; omega
          · simp; omega
          · simp; omega
          · have := hpull.2.1 l hl1; omega
          · exact ihMax l hl2
        · simp only [List.flatMap_cons, hsp, List.length_append, List.length_cons,
            List.length_nil, hpull.1]
          have hpre_le : pre.length ≤ p.length := by omega
          have hmul : (rest.length + 1) * (3 * p.length + 4) =
              rest.length * (3 * p.length + 4) + (3 * p.length + 4) := by ring
          omega
  obtain ⟨hmaxF, hlenF⟩ := hflat p (fun _ h => h)
  refine ⟨List.mem_cons_self, fun l hl => ?_, ?_, fun v hv => ?_⟩
  · rcases List.mem_cons.mp hl with rfl | hl'
    · exact Nat.le_refl _
    · exact hmaxF l hl'
  · simp only [simThreshLists, List.length_cons]
    have hq : 5 * (p.length + 1) ^ 2 = 5 * p.length ^ 2 + 10 * p.length + 5 := by ring
    nlinarith only [hlenF, hq]
  · obtain ⟨pre, suf, hsp, heq⟩ := splitAtElem_spec v p hv
    refine ⟨pre, suf, hsp, heq, by simp [pHat, hsp], ?_, ?_, ?_, fun l hl => ?_⟩
    · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨v, hv, by simp [hsp]⟩)
    · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨v, hv, by simp [hsp]⟩)
    · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨v, hv, by simp [hsp]⟩)
    · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨v, hv, by simp [hsp, hl]⟩)

/-- **Definition 6.9 (Das–Delkos 2025 — Pure `·^k` Formula Translation):**
Given compiled extension-variable index map `extMap`, negative-literal threshold map `tHat`, and
memoized threshold-decision root table `tdRoot`, translates any `eLNDT+_-` formula `A` into a
positive `eLNDT+` formula `A^k`. -/
def transFormK {n : Nat} (extMap : Nat → Nat) (tHat : Fin n → Nat)
    (tdRoot : ENDTForm n → Fin n → ENDTForm n → Option Nat) : ENDTForm n → ENDTForm n
  | .const b => .const b
  | .atom ⟨v, true⟩ => .atom (posLit v)
  | .atom ⟨v, false⟩ => .ext (tHat v)
  | .ext i => .ext (extMap i)
  | .or A B => .or (transFormK extMap tHat tdRoot A) (transFormK extMap tHat tdRoot B)
  | .ite A l (.or _ B) =>
      match l.sign with
      | true =>
          pdecForm (transFormK extMap tHat tdRoot A) l.var (transFormK extMap tHat tdRoot B)
      | false =>
          match tdRoot (transFormK extMap tHat tdRoot A) l.var (transFormK extMap tHat tdRoot B) with
          | some i => .ext i
          | none => .const false
  | .ite _ _ _ => .const false

/-- Every `transFormK`-translated formula is positive (`isPosENDT = true`). -/
theorem isPosENDT_transFormK {n : Nat} (extMap : Nat → Nat) (tHat : Fin n → Nat)
    (tdRoot : ENDTForm n → Fin n → ENDTForm n → Option Nat) :
    ∀ A : ENDTForm n, isPosENDT (transFormK extMap tHat tdRoot A) = true
  | .const _ => rfl
  | .atom ⟨_, true⟩ => rfl
  | .atom ⟨_, false⟩ => rfl
  | .ext _ => rfl
  | .or A B => by
      simp [transFormK, isPosENDT, isPosENDT_transFormK extMap tHat tdRoot A,
        isPosENDT_transFormK extMap tHat tdRoot B]
  | .ite A ⟨v, true⟩ (.or _ B) =>
      isPosENDT_pdecForm v (isPosENDT_transFormK extMap tHat tdRoot A)
        (isPosENDT_transFormK extMap tHat tdRoot B)
  | .ite A ⟨v, false⟩ (.or _ B) => by
      dsimp only [transFormK]; split <;> rfl
  | .ite _ _ (.const _) | .ite _ _ (.atom _) | .ite _ _ (.ext _) | .ite _ _ (.ite _ _ _) => rfl

/-- Non-expansion property of `Definition 6.9`: `|A^k| ≤ |A|` for every `isPosNegENDT` formula `A`
(each negative decision collapses to a single depth-1 extension variable `.ext i` of size `1`). -/
theorem size_transFormK_le {n : Nat} (extMap : Nat → Nat) (tHat : Fin n → Nat)
    (tdRoot : ENDTForm n → Fin n → ENDTForm n → Option Nat) :
    ∀ A : ENDTForm n, isPosNegENDT A = true → (transFormK extMap tHat tdRoot A).size ≤ A.size
  | .const _, _ => Nat.le_refl 1
  | .atom ⟨_, true⟩, _ => Nat.le_refl 1
  | .atom ⟨_, false⟩, _ => Nat.le_refl 1
  | .ext _, _ => Nat.le_refl 1
  | .or A B, h => by
      simp only [isPosNegENDT, Bool.and_eq_true] at h
      have h1 := size_transFormK_le extMap tHat tdRoot A h.1
      have h2 := size_transFormK_le extMap tHat tdRoot B h.2
      simp only [transFormK, ENDTForm.size]; omega
  | .ite A ⟨v, true⟩ (.or A' B), h => by
      simp only [isPosNegENDT, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, hA⟩, hB⟩ := h
      have h1 := size_transFormK_le extMap tHat tdRoot A hA
      have h2 := size_transFormK_le extMap tHat tdRoot B hB
      simp only [transFormK, pdecForm, ENDTForm.size]; omega
  | .ite A ⟨v, false⟩ (.or _ B), _ => by
      dsimp only [transFormK]
      split <;> (simp only [ENDTForm.size]; omega)
  | .ite _ _ (.const _), h | .ite _ _ (.atom _), h
  | .ite _ _ (.ext _), h | .ite _ _ (.ite _ _ _), h => by cases h

/-- `transFormK` acts as the identity on positive extension-free formulas. -/
theorem transFormK_eq_self_of_posFree {n : Nat} (extMap : Nat → Nat) (tHat : Fin n → Nat)
    (tdRoot : ENDTForm n → Fin n → ENDTForm n → Option Nat) :
    ∀ A : ENDTForm n, isPosENDT A = true → A.extVarsLt 0 = true →
      transFormK extMap tHat tdRoot A = A
  | .const _, _, _ => rfl
  | .atom ⟨_, true⟩, _, _ => rfl
  | .atom ⟨_, false⟩, hp, _ => by cases hp
  | .ext _, _, he => by simp [ENDTForm.extVarsLt] at he
  | .or A B, hp, he => by
      simp only [isPosENDT, ENDTForm.extVarsLt, Bool.and_eq_true] at hp he
      simp [transFormK, transFormK_eq_self_of_posFree extMap tHat tdRoot A hp.1 he.1,
        transFormK_eq_self_of_posFree extMap tHat tdRoot B hp.2 he.2]
  | .ite A ⟨v, true⟩ (.or A' B), hp, he => by
      simp only [isPosENDT, ENDTForm.extVarsLt, Bool.and_eq_true, decide_eq_true_eq] at hp he
      obtain ⟨⟨⟨_, rfl⟩, hAp⟩, hBp⟩ := hp
      simp [transFormK, pdecForm, posLit,
        transFormK_eq_self_of_posFree extMap tHat tdRoot A hAp he.1,
        transFormK_eq_self_of_posFree extMap tHat tdRoot B hBp he.2.2]
  | .ite _ ⟨_, false⟩ (.or _ _), hp, _ => by simp [isPosENDT] at hp
  | .ite _ _ (.const _), hp, _ | .ite _ _ (.atom _), hp, _
  | .ite _ _ (.ext _), hp, _ | .ite _ _ (.ite _ _ _), hp, _ => by cases hp

/-- Pointwise `transFormK` on sequents. -/
def seqTransK {n : Nat} (extMap : Nat → Nat) (tHat : Fin n → Nat)
    (tdRoot : ENDTForm n → Fin n → ENDTForm n → Option Nat)
    (S : BDKSeq (ENDTForm n)) : BDKSeq (ENDTForm n) :=
  ⟨S.ant.map (transFormK extMap tHat tdRoot), S.suc.map (transFormK extMap tHat tdRoot)⟩

/-- Predicate stating that every extension variable, negative literal, and negative decision
subformula of `A` is compiled in `(extMap, tHat, tdRoot)`. -/
def CompiledForm {n : Nat} (p : List (Fin n)) (extBound : Nat) (extMap : Nat → Nat)
    (tHat : Fin n → Nat) (tdRoot : ENDTForm n → Fin n → ENDTForm n → Option Nat) :
    ENDTForm n → Prop
  | .const _ => True
  | .atom ⟨_, true⟩ => True
  | .atom ⟨v, false⟩ => v ∈ p
  | .ext i => i < extBound
  | .or A B =>
      CompiledForm p extBound extMap tHat tdRoot A ∧ CompiledForm p extBound extMap tHat tdRoot B
  | .ite A l (.or A' B) =>
      match l.sign with
      | true =>
          A = A' ∧ CompiledForm p extBound extMap tHat tdRoot A ∧
          CompiledForm p extBound extMap tHat tdRoot B
      | false =>
          A = A' ∧ l.var ∈ p ∧ CompiledForm p extBound extMap tHat tdRoot A ∧
          CompiledForm p extBound extMap tHat tdRoot B ∧
          ∃ i, tdRoot (transFormK extMap tHat tdRoot A) l.var (transFormK extMap tHat tdRoot B) = some i
  | .ite _ _ _ => False

/-- Stability of `transFormK` and `CompiledForm` when `extMap` is extended above `extBound` and
`tdRoot` is extended only on previously `none` entries. -/
theorem transFormK_congr_of_compiled {n : Nat} {p : List (Fin n)} {extBound extBound' : Nat}
    {extMap extMap' : Nat → Nat} {tHat : Fin n → Nat}
    {tdRoot tdRoot' : ENDTForm n → Fin n → ENDTForm n → Option Nat}
    (hb : extBound ≤ extBound')
    (hext : ∀ i < extBound, extMap' i = extMap i)
    (htd : ∀ X v Y i, tdRoot X v Y = some i → tdRoot' X v Y = some i) :
    ∀ A : ENDTForm n, CompiledForm p extBound extMap tHat tdRoot A →
      transFormK extMap' tHat tdRoot' A = transFormK extMap tHat tdRoot A ∧
      CompiledForm p extBound' extMap' tHat tdRoot' A
  | .const _, _ => ⟨rfl, trivial⟩
  | .atom ⟨_, true⟩, _ => ⟨rfl, trivial⟩
  | .atom ⟨_, false⟩, h => ⟨rfl, h⟩
  | .ext i, h => ⟨by simp [transFormK, hext i h], Nat.lt_of_lt_of_le h hb⟩
  | .or A B, ⟨hA, hB⟩ => by
      obtain ⟨eA, cA⟩ := transFormK_congr_of_compiled hb hext htd A hA
      obtain ⟨eB, cB⟩ := transFormK_congr_of_compiled hb hext htd B hB
      exact ⟨by simp [transFormK, eA, eB], ⟨cA, cB⟩⟩
  | .ite A ⟨v, true⟩ (.or A' B), h => by
      obtain ⟨rfl, hA, hB⟩ := h
      obtain ⟨eA, cA⟩ := transFormK_congr_of_compiled hb hext htd A hA
      obtain ⟨eB, cB⟩ := transFormK_congr_of_compiled hb hext htd B hB
      exact ⟨by simp [transFormK, eA, eB], ⟨rfl, cA, cB⟩⟩
  | .ite A ⟨v, false⟩ (.or A' B), h => by
      obtain ⟨rfl, hv, hA, hB, i, hi⟩ := h
      obtain ⟨eA, cA⟩ := transFormK_congr_of_compiled hb hext htd A hA
      obtain ⟨eB, cB⟩ := transFormK_congr_of_compiled hb hext htd B hB
      have hi' := htd _ _ _ _ hi
      refine ⟨by dsimp only [transFormK]; rw [eA, eB, hi, hi'],
        ⟨rfl, hv, cA, cB, i, by rw [eA, eB]; exact hi'⟩⟩
  | .ite _ _ (.const _), h | .ite _ _ (.atom _), h
  | .ite _ _ (.ext _), h | .ite _ _ (.ite _ _ _), h => False.elim h

/-- Well-scopedness (`extVarsLt`) of `transFormK` on any compiled formula. -/
theorem extVarsLt_transFormK_of_compiled {n : Nat} {env : PosENDTExtEnv n} {p : List (Fin n)}
    {extBound : Nat} {extMap : Nat → Nat} {tHat : Fin n → Nat}
    {tdRoot : ENDTForm n → Fin n → ENDTForm n → Option Nat}
    (hextLt : ∀ i < extBound, extMap i < env.env.defs.length)
    (htHatLt : ∀ v ∈ p, tHat v < env.env.defs.length)
    (htdLt : ∀ X v Y i, tdRoot X v Y = some i → i < env.env.defs.length) :
    ∀ A : ENDTForm n, CompiledForm p extBound extMap tHat tdRoot A →
      (transFormK extMap tHat tdRoot A).extVarsLt env.env.defs.length = true
  | .const _, _ => rfl
  | .atom ⟨_, true⟩, _ => rfl
  | .atom ⟨v, false⟩, hv => by simp [transFormK, ENDTForm.extVarsLt, htHatLt v hv]
  | .ext i, hi => by simp [transFormK, ENDTForm.extVarsLt, hextLt i hi]
  | .or A B, ⟨hA, hB⟩ => by
      simp [transFormK, ENDTForm.extVarsLt,
        extVarsLt_transFormK_of_compiled hextLt htHatLt htdLt A hA,
        extVarsLt_transFormK_of_compiled hextLt htHatLt htdLt B hB]
  | .ite A ⟨v, true⟩ (.or _ B), ⟨rfl, hA, hB⟩ =>
      extVarsLt_pdecForm v (extVarsLt_transFormK_of_compiled hextLt htHatLt htdLt A hA)
        (extVarsLt_transFormK_of_compiled hextLt htHatLt htdLt B hB)
  | .ite A ⟨v, false⟩ (.or _ B), ⟨rfl, _, _, _, i, hi⟩ => by
      dsimp only [transFormK]; rw [hi]; simp [ENDTForm.extVarsLt, htdLt _ _ _ _ hi]
  | .ite _ _ (.const _), h | .ite _ _ (.atom _), h
  | .ite _ _ (.ext _), h | .ite _ _ (.ite _ _ _), h => False.elim h

/-- Invariant pairing a memoized `tdRoot` lookup table with live `HasThreshDec` witnesses inside
`env` for every compiled triple `(X, v, Y)`. -/
def TDInv {n : Nat} (env : PosENDTExtEnv n) (p : List (Fin n)) (k : Nat)
    (tdRoot : ENDTForm n → Fin n → ENDTForm n → Option Nat) : Prop :=
  ∀ X v Y i, tdRoot X v Y = some i →
    ∃ htd : HasThreshDec n env X Y, htd.idx (pHat p v) (k : Int) = some i

/-- Lifting `TDInv` across `PosENDTExtEnv.Extends`. -/
theorem TDInv.lift {n : Nat} {e₁ e₂ : PosENDTExtEnv n} {p : List (Fin n)} {k : Nat}
    {tdRoot : ENDTForm n → Fin n → ENDTForm n → Option Nat}
    (he : e₁.Extends e₂) (h : TDInv e₁ p k tdRoot) : TDInv e₂ p k tdRoot := by
  intro X v Y i hi
  obtain ⟨htd, hidx⟩ := h X v Y i hi
  exact ⟨htd.lift he, hidx⟩

/-- Every index stored in `tdRoot` under `TDInv` is `< env.env.defs.length`. -/
theorem TDInv.idx_lt {n : Nat} {env : PosENDTExtEnv n} {p : List (Fin n)} {k : Nat}
    {tdRoot : ENDTForm n → Fin n → ENDTForm n → Option Nat}
    (h : TDInv env p k tdRoot) {X Y : ENDTForm n} {v : Fin n} {i : Nat}
    (hi : tdRoot X v Y = some i) : i < env.env.defs.length := by
  obtain ⟨htd, hidx⟩ := h X v Y i hi
  exact htd.idx_lt hidx

/-- Deterministic memoized formula compiler for `Definition 6.9`: allocates missing threshold
decisions `[X^k t^{p̂_v}_k (X^k ∨ Y^k)]` bottom-up onto `env` without duplicating existing triples,
growing `env` by at most `A.size * (3 * maxSz + 6 * (p.length + 1) ^ 2)` symbols. -/
private theorem compileFormK {n : Nat} (p : List (Fin n)) (k : Nat)
    (extBound : Nat) (extMap : Nat → Nat) (tHat : Fin n → Nat) (maxSz : Nat) :
    ∀ (A : ENDTForm n) (env : PosENDTExtEnv n)
      (tdRoot : ENDTForm n → Fin n → ENDTForm n → Option Nat),
      A.size ≤ maxSz →
      isPosNegENDT A = true → A.extVarsLt extBound = true →
      (∀ v ∈ formVars A, v ∈ p) →
      (∀ i < extBound, extMap i < env.env.defs.length) →
      (∀ v ∈ p, tHat v < env.env.defs.length) →
      TDInv env p k tdRoot →
      ∃ (env' : PosENDTExtEnv n) (tdRoot' : ENDTForm n → Fin n → ENDTForm n → Option Nat),
        env.Extends env' ∧
        (∀ X v Y i, tdRoot X v Y = some i → tdRoot' X v Y = some i) ∧
        TDInv env' p k tdRoot' ∧
        CompiledForm p extBound extMap tHat tdRoot' A ∧
        env'.size ≤ env.size + A.size * (3 * maxSz + 6 * (p.length + 1) ^ 2) := by
  intro A
  induction A with
  | const _ =>
      intro env tdRoot _ _ _ _ _ _ hInv
      exact ⟨env, tdRoot, PosENDTExtEnv.Extends.refl env, (fun _ _ _ _ h => h), hInv, trivial,
        by omega⟩
  | atom l =>
      intro env tdRoot _ _ _ hvars _ _ hInv
      rcases l with ⟨v, (_ | _)⟩
      · exact ⟨env, tdRoot, PosENDTExtEnv.Extends.refl env, (fun _ _ _ _ h => h), hInv,
          hvars v List.mem_cons_self, by omega⟩
      · exact ⟨env, tdRoot, PosENDTExtEnv.Extends.refl env, (fun _ _ _ _ h => h), hInv, trivial,
          by omega⟩
  | ext i =>
      intro env tdRoot _ _ hlt _ _ _ hInv
      exact ⟨env, tdRoot, PosENDTExtEnv.Extends.refl env, (fun _ _ _ _ h => h), hInv,
        (of_decide_eq_true hlt : i < extBound), by omega⟩
  | or A B ihA ihB =>
      intro env tdRoot hsz hp hlt hvars hextLt htHatLt hInv
      simp only [isPosNegENDT, ENDTForm.extVarsLt, Bool.and_eq_true] at hp hlt
      have hAsz : A.size ≤ maxSz := by simp only [ENDTForm.size] at hsz; omega
      have hBsz : B.size ≤ maxSz := by simp only [ENDTForm.size] at hsz; omega
      obtain ⟨env1, td1, h1e, h1td, h1Inv, h1C, h1z⟩ := ihA env tdRoot hAsz hp.1 hlt.1
        (fun v hv => hvars v (List.mem_append_left _ hv)) hextLt htHatLt hInv
      obtain ⟨env2, td2, h2e, h2td, h2Inv, h2C, h2z⟩ := ihB env1 td1 hBsz hp.2 hlt.2
        (fun v hv => hvars v (List.mem_append_right _ hv))
        (fun i hi => Nat.lt_of_lt_of_le (hextLt i hi) h1e.length_le)
        (fun v hv => Nat.lt_of_lt_of_le (htHatLt v hv) h1e.length_le) h1Inv
      have h1C' := (transFormK_congr_of_compiled (Nat.le_refl extBound) (fun _ _ => rfl) h2td A h1C).2
      refine ⟨env2, td2, h1e.trans h2e, (fun X v Y i hi => h2td X v Y i (h1td X v Y i hi)),
        h2Inv, ⟨h1C', h2C⟩, ?_⟩
      simp only [ENDTForm.size]
      set C := 3 * maxSz + 6 * (p.length + 1) ^ 2
      have hmul : (A.size + B.size + 1) * C = A.size * C + B.size * C + C := by ring
      omega
  | ite A l hi ihA ihHi =>
      intro env tdRoot hsz hp hlt hvars hextLt htHatLt hInv
      cases hi with
      | const _ | atom _ | ext _ | ite _ _ _ => simp [isPosNegENDT] at hp
      | or A' B =>
          simp only [isPosNegENDT, ENDTForm.extVarsLt, Bool.and_eq_true, decide_eq_true_eq] at hp hlt
          obtain ⟨⟨rfl, hAp⟩, hBp⟩ := hp
          have hAsz : A.size ≤ maxSz := by simp only [ENDTForm.size] at hsz; omega
          have hABsz : (ENDTForm.or A B).size ≤ maxSz := by
            simp only [ENDTForm.size] at hsz ⊢; omega
          have hBsz : B.size ≤ maxSz := by simp only [ENDTForm.size] at hsz; omega
          have hvMem : l.var ∈ p := hvars l.var List.mem_cons_self
          have hAv : ∀ w ∈ formVars A, w ∈ p := fun w hw =>
            hvars w (List.mem_cons_of_mem _ (List.mem_append_left _ hw))
          have hBv : ∀ w ∈ formVars B, w ∈ p := fun w hw =>
            hvars w (List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_append_right _ hw)))
          -- Compile `A` and then `B` via `ihA` and `ihHi` (wait: `ihHi` compiles `A ∨ B`, which
          -- compiles both `A` and `B` in one shot with size `A.size + B.size + 1`!).
          obtain ⟨env1, td1, h1e, h1td, h1Inv, h1C, h1z⟩ := ihHi env tdRoot hABsz
            (by simp [isPosNegENDT, hAp, hBp]) (by simp [ENDTForm.extVarsLt, hlt.1, hlt.2.2])
            (fun w hw => hvars w (List.mem_cons_of_mem _ (List.mem_append_right _ hw)))
            hextLt htHatLt hInv
          obtain ⟨hAC, hBC⟩ := h1C
          rcases l with ⟨v, (_ | _)⟩
          · -- Negative decision `pdecLitForm A (negVarLit v) B`: allocate `[A^k t^{p̂_v}_k (A^k ∨ B^k)]`.
            let Ak := transFormK extMap tHat td1 A
            let Bk := transFormK extMap tHat td1 B
            cases hcur : td1 Ak v Bk with
            | some iRoot =>
                refine ⟨env1, td1, h1e, h1td, h1Inv, ⟨rfl, hvMem, hAC, hBC, iRoot, hcur⟩, ?_⟩
                simp only [ENDTForm.size] at h1z ⊢
                set C := 3 * maxSz + 6 * (p.length + 1) ^ 2
                have hle : A.size + B.size + 1 ≤ A.size + (A.size + B.size + 1) + 1 := by omega
                have hmul := Nat.mul_le_mul_right C hle
                omega
            | none =>
                have hext1 : ∀ i < extBound, extMap i < env1.env.defs.length :=
                  fun i hi => Nat.lt_of_lt_of_le (hextLt i hi) h1e.length_le
                have htHat1 : ∀ w ∈ p, tHat w < env1.env.defs.length :=
                  fun w hw => Nat.lt_of_lt_of_le (htHatLt w hw) h1e.length_le
                have hAke := extVarsLt_transFormK_of_compiled hext1 htHat1
                  (fun _ _ _ _ hi => h1Inv.idx_lt hi) A hAC
                have hBke := extVarsLt_transFormK_of_compiled hext1 htHat1
                  (fun _ _ _ _ hi => h1Inv.idx_lt hi) B hBC
                obtain ⟨env2, htdNew, iRoot, h2e, hiRoot, h2z⟩ := allocThreshDec env1 Ak Bk
                  (isPosENDT_transFormK _ _ _ A) (isPosENDT_transFormK _ _ _ B) hAke hBke
                  (pHat p v) (k : Int)
                let td2 : ENDTForm n → Fin n → ENDTForm n → Option Nat :=
                  fun X w Y => if X = Ak ∧ w = v ∧ Y = Bk then some iRoot else td1 X w Y
                have h12td : ∀ X w Y i, td1 X w Y = some i → td2 X w Y = some i := by
                  intro X w Y i hi
                  dsimp only [td2]
                  split
                  · rename_i heq; obtain ⟨rfl, rfl, rfl⟩ := heq; rw [hcur] at hi; cases hi
                  · exact hi
                have h2Inv : TDInv env2 p k td2 := by
                  intro X w Y i hi
                  dsimp only [td2] at hi
                  split at hi
                  · rename_i heq; obtain ⟨rfl, rfl, rfl⟩ := heq; cases hi; exact ⟨htdNew, hiRoot⟩
                  · exact (h1Inv.lift h2e) X w Y i hi
                have hAC' := transFormK_congr_of_compiled (Nat.le_refl extBound)
                  (fun _ _ => rfl) h12td A hAC
                have hBC' := transFormK_congr_of_compiled (Nat.le_refl extBound)
                  (fun _ _ => rfl) h12td B hBC
                refine ⟨env2, td2, h1e.trans h2e,
                  (fun X w Y i hi => h12td X w Y i (h1td X w Y i hi)), h2Inv,
                  ⟨rfl, hvMem, hAC'.2, hBC'.2, iRoot, by rw [hAC'.1, hBC'.1]; simp [td2, Ak, Bk]⟩,
                  ?_⟩
                have hAksz := size_transFormK_le extMap tHat td1 A hAp
                have hBksz := size_transFormK_le extMap tHat td1 B hBp
                have hphat := length_pHat_le p v
                have hAsz_pos := A.size_pos
                have hsq : (pHat p v).length + 1 ≤ p.length + 1 := by omega
                have hsq2 : ((pHat p v).length + 1) ^ 2 ≤ (p.length + 1) ^ 2 :=
                  Nat.pow_le_pow_left hsq 2
                have halloc : 2 * Ak.size + Bk.size + 3 + 6 * ((pHat p v).length + 1) ^ 2 ≤
                    3 * maxSz + 6 * (p.length + 1) ^ 2 := by
                  dsimp only [Ak, Bk]
                  simp only [ENDTForm.size] at hsz; omega
                simp only [ENDTForm.size] at h1z ⊢
                set C := 3 * maxSz + 6 * (p.length + 1) ^ 2
                have hle : (A.size + B.size + 1) + 1 ≤ A.size + (A.size + B.size + 1) + 1 := by omega
                have hmul1 : ((A.size + B.size + 1) + 1) * C = (A.size + B.size + 1) * C + C := by
                  ring
                have hmul2 := Nat.mul_le_mul_right C hle
                omega
          · -- Positive decision `pdecForm A v B`: already compiled by `ihHi`!
            refine ⟨env1, td1, h1e, h1td, h1Inv, ⟨rfl, hAC, hBC⟩, ?_⟩
            simp only [ENDTForm.size] at h1z ⊢
            set C := 3 * maxSz + 6 * (p.length + 1) ^ 2
            have hle : A.size + B.size + 1 ≤ A.size + (A.size + B.size + 1) + 1 := by omega
            have hmul := Nat.mul_le_mul_right C hle
            omega

/-- Two-pass deterministic topological compiler for stage `k` of `P` (`Remarks 6.7 & 6.10`):
- **Pass 1** compiles `P.env.env.defs[0..r-1]` in strict acyclic topological order `0, ..., r - 1`
  into flat-`Nat` indices `extMap i` in `envOut`;
- **Pass 2** compiles every formula in `P.steps.map PosNegELNDTStep.sequent` into `tdRoot`.
Total environment growth is `≤ 25 * (P.size + 1) ^ 3`. -/
theorem compileProofK {n : Nat} {goal : BDKSeq (ENDTForm n)} (P : PosNegELNDTProof goal)
    (envIn : PosENDTExtEnv n) (k : Nat) (tHat : Fin n → Nat)
    (htHatLt : ∀ v ∈ proofVars P, tHat v < envIn.env.defs.length) :
    let p := proofVars P
    ∃ (envOut : PosENDTExtEnv n) (extMap : Nat → Nat)
      (tdRoot : ENDTForm n → Fin n → ENDTForm n → Option Nat),
      envIn.Extends envOut ∧
      TDInv envOut p k tdRoot ∧
      (∀ i < P.env.env.defs.length, extMap i < envOut.env.defs.length) ∧
      (∀ i D, P.env.env.defs[i]? = some D →
        envOut.env.defs[extMap i]? = some (transFormK extMap tHat tdRoot D)) ∧
      (∀ s ∈ P.steps,
        (∀ A ∈ s.sequent.ant, CompiledForm p P.env.env.defs.length extMap tHat tdRoot A) ∧
        (∀ B ∈ s.sequent.suc, CompiledForm p P.env.env.defs.length extMap tHat tdRoot B)) ∧
      envOut.size ≤ envIn.size + 25 * (P.size + 1) ^ 3 := by
  intro p
  let C := 3 * P.size + 6 * (p.length + 1) ^ 2
  -- Helper compiling a list of formulas in `env`.
  have hcompList : ∀ (extBound : Nat) (extMap : Nat → Nat) (xs : List (ENDTForm n))
      (env : PosENDTExtEnv n) (tdRoot : ENDTForm n → Fin n → ENDTForm n → Option Nat),
      (∀ A ∈ xs, A.size ≤ P.size ∧ isPosNegENDT A = true ∧ A.extVarsLt extBound = true ∧
        ∀ v ∈ formVars A, v ∈ p) →
      (∀ i < extBound, extMap i < env.env.defs.length) →
      (∀ v ∈ p, tHat v < env.env.defs.length) →
      TDInv env p k tdRoot →
      ∃ (env' : PosENDTExtEnv n) (tdRoot' : ENDTForm n → Fin n → ENDTForm n → Option Nat),
        env.Extends env' ∧
        (∀ X v Y i, tdRoot X v Y = some i → tdRoot' X v Y = some i) ∧
        TDInv env' p k tdRoot' ∧
        (∀ A ∈ xs, CompiledForm p extBound extMap tHat tdRoot' A) ∧
        env'.size ≤ env.size + (xs.map ENDTForm.size).sum * C := by
    intro extBound extMap xs
    induction xs with
    | nil =>
        intro env tdRoot _ _ _ hInv
        exact ⟨env, tdRoot, PosENDTExtEnv.Extends.refl env, (fun _ _ _ _ h => h), hInv,
          (fun _ h => by cases h), by simp⟩
    | cons A rest ih =>
        intro env tdRoot hxs hextLt htLt hInv
        have hA := hxs A List.mem_cons_self
        obtain ⟨env1, td1, h1e, h1td, h1Inv, h1C, h1z⟩ := compileFormK p k extBound extMap tHat
          P.size A env tdRoot hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 hextLt htLt hInv
        obtain ⟨env2, td2, h2e, h2td, h2Inv, h2C, h2z⟩ := ih env1 td1
          (fun B hB => hxs B (List.mem_cons_of_mem _ hB))
          (fun i hi => Nat.lt_of_lt_of_le (hextLt i hi) h1e.length_le)
          (fun v hv => Nat.lt_of_lt_of_le (htLt v hv) h1e.length_le) h1Inv
        refine ⟨env2, td2, h1e.trans h2e, (fun X v Y i hi => h2td X v Y i (h1td X v Y i hi)),
          h2Inv, fun B hB => ?_, ?_⟩
        · rcases List.mem_cons.mp hB with rfl | hB'
          · exact (transFormK_congr_of_compiled (Nat.le_refl extBound) (fun _ _ => rfl) h2td B h1C).2
          · exact h2C B hB'
        · simp only [List.map_cons, List.sum_cons]
          change env1.size ≤ env.size + A.size * C at h1z
          have hmul : (A.size + (rest.map ENDTForm.size).sum) * C =
              A.size * C + (rest.map ENDTForm.size).sum * C := by ring
          omega
  -- Pass 1: Topological compilation of `P.env.env.defs[0..bound-1]`.
  have hpass1 : ∀ bound : Nat, bound ≤ P.env.env.defs.length →
      ∃ (env1 : PosENDTExtEnv n) (extMap : Nat → Nat)
        (td1 : ENDTForm n → Fin n → ENDTForm n → Option Nat),
        envIn.Extends env1 ∧
        TDInv env1 p k td1 ∧
        (∀ i < bound, extMap i < env1.env.defs.length) ∧
        (∀ i < bound, ∀ D, P.env.env.defs[i]? = some D →
          CompiledForm p i extMap tHat td1 D ∧
          env1.env.defs[extMap i]? = some (transFormK extMap tHat td1 D)) ∧
        env1.size ≤ envIn.size +
          ((P.env.env.defs.take bound).map (fun D => D.size + 1)).sum * (C + 1) := by
    intro bound
    induction bound with
    | zero =>
        intro _
        exact ⟨envIn, (fun _ => 0), (fun _ _ _ => none), PosENDTExtEnv.Extends.refl envIn,
          (fun _ _ _ _ h => by cases h), (fun _ h => by omega), (fun _ h => by omega), by simp⟩
    | succ r ih =>
        intro hr
        obtain ⟨env0, ext0, td0, h0e, h0Inv, h0Lt, h0Def, h0z⟩ := ih (Nat.le_of_succ_le hr)
        have hdefR : P.env.env.defs[r]? = some P.env.env.defs[r] := List.getElem?_eq_getElem hr
        set D := P.env.env.defs[r]
        have hDmem : D ∈ P.env.env.defs := List.mem_of_getElem? hdefR
        have hDsz : D.size ≤ P.size := by
          have h1 : D.size + 1 ≤ P.env.size := by
            have := List.mem_map_of_mem (f := fun A : ENDTForm n => A.size + 1) hDmem
            exact List.le_sum_of_mem this
          dsimp only [PosNegELNDTProof.size]; omega
        have hDp : isPosNegENDT D = true := P.env.def_isPosNegENDT hdefR
        have hDlt : D.extVarsLt r = true :=
          (acyclicENDTDefs_iff P.env.env.defs).mp P.env.env.acyclic r D hdefR
        have hDvars : ∀ v ∈ formVars D, v ∈ p := fun v hv =>
          List.mem_append_left _ (List.mem_flatMap.mpr ⟨D, hDmem, hv⟩)
        obtain ⟨env1, td1, h1e, h1td, h1Inv, h1C, h1z⟩ := compileFormK p k r ext0 tHat P.size D
          env0 td0 hDsz hDp hDlt hDvars h0Lt
          (fun v hv => Nat.lt_of_lt_of_le (htHatLt v hv) h0e.length_le) h0Inv
        let Dk := transFormK ext0 tHat td1 D
        have hDkp := isPosENDT_transFormK ext0 tHat td1 D
        have hDke := extVarsLt_transFormK_of_compiled
          (fun i hi => Nat.lt_of_lt_of_le (h0Lt i hi) h1e.length_le)
          (fun v hv => Nat.lt_of_lt_of_le (htHatLt v hv) (h0e.trans h1e).length_le)
          (fun _ _ _ _ hi => h1Inv.idx_lt hi) D h1C
        let newIdx := env1.env.defs.length
        let env2 := env1.push Dk hDkp hDke
        have he12 : env1.Extends env2 := env1.push_extends Dk hDkp hDke
        let ext1 : Nat → Nat := fun j => if j = r then newIdx else ext0 j
        have hextEq : ∀ i < r, ext1 i = ext0 i := fun i hi => by
          dsimp only [ext1]; simp [Nat.ne_of_lt hi]
        refine ⟨env2, ext1, td1, h0e.trans (h1e.trans he12), h1Inv.lift he12, ?_, ?_, ?_⟩
        · intro i hi
          by_cases hir : i = r
          · subst hir; simp [ext1, newIdx, env2, PosENDTExtEnv.push]
          · simp only [ext1, hir, ↓reduceIte]
            exact Nat.lt_of_lt_of_le (h0Lt i (by omega)) (h1e.trans he12).length_le
        · intro i hi D' hD'
          by_cases hir : i = r
          · subst hir; rw [hdefR, Option.some.injEq] at hD'; subst D'
            have hcongr := transFormK_congr_of_compiled (Nat.le_refl i) hextEq
              (fun _ _ _ _ h => h) D h1C
            refine ⟨hcongr.2, ?_⟩
            rw [hcongr.1]
            simp [ext1, newIdx, env2, Dk, PosENDTExtEnv.push]
          · obtain ⟨hCi, hDi⟩ := h0Def i (by omega) D' hD'
            have hcongr := transFormK_congr_of_compiled (Nat.le_refl i)
              (fun j hj => hextEq j (by omega)) h1td D' hCi
            refine ⟨hcongr.2, ?_⟩
            simp only [ext1, hir, ↓reduceIte]
            rw [hcongr.1]
            exact (h1e.trans he12).getElem?_eq hDi
        · have htake : P.env.env.defs.take (r + 1) = P.env.env.defs.take r ++ [D] := by
            rw [List.take_add_one, hdefR]; simp [D]
          rw [htake, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, Nat.add_zero]
          have h2sz : env2.size = env1.size + Dk.size + 1 := env1.push_size Dk hDkp hDke
          have hDksz := size_transFormK_le ext0 tHat td1 D hDp
          set S0 := ((P.env.env.defs.take r).map (fun X => X.size + 1)).sum
          change env1.size ≤ env0.size + D.size * C at h1z
          have hmul : (S0 + (D.size + 1)) * (C + 1) = S0 * (C + 1) + D.size * C + C + D.size + 1 := by
            ring
          dsimp only [Dk] at h2sz; omega
  obtain ⟨env1, extMap, td1, h01e, h1Inv, h1ExtLt, h1Def, h1z⟩ :=
    hpass1 P.env.env.defs.length (Nat.le_refl _)
  rw [List.take_length] at h1z
  -- Helper extracting `posNegSeqWF` for every step of `P`.
  have hallWF : ∀ (prev : List (BDKSeq (ENDTForm n))) (ss : List (PosNegELNDTStep n)),
      posNegELNDTStepsValid P.env prev ss = true → ∀ s ∈ ss, posNegSeqWF P.env s.sequent = true := by
    intro prev ss
    induction ss generalizing prev with
    | nil => intro _ _ h; cases h
    | cons hd tl ih =>
        intro hv s hs
        simp only [posNegELNDTStepsValid, Bool.and_eq_true] at hv
        rcases List.mem_cons.mp hs with rfl | htl
        · exact (Bool.and_eq_true _ _ |>.mp hv.1).1
        · exact ih (prev ++ [hd.sequent]) hv.2 s htl
  have hPwf : ∀ s ∈ P.steps, posNegSeqWF P.env s.sequent = true := hallWF [] P.steps P.valid
  -- Pass 2: Compile every formula in `P.steps`.
  let allStepForms : List (ENDTForm n) :=
    P.steps.flatMap (fun s => s.sequent.ant ++ s.sequent.suc)
  have hStepSum : (allStepForms.map ENDTForm.size).sum ≤
      (P.steps.map (fun s => s.sequent.size ENDTForm.size)).sum := by
    dsimp only [allStepForms]
    induction P.steps with
    | nil => simp
    | cons s rest ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, BDKSeq.size] at ih ⊢; omega
  have hAllSpec : ∀ A ∈ allStepForms,
      A.size ≤ P.size ∧ isPosNegENDT A = true ∧ A.extVarsLt P.env.env.defs.length = true ∧
      ∀ v ∈ formVars A, v ∈ p := by
    intro A hA
    obtain ⟨s, hs, hAs⟩ := List.mem_flatMap.mp hA
    have hwf := hPwf s hs
    simp only [posNegSeqWF, BDKSeq.allForm, Bool.and_eq_true, List.all_eq_true] at hwf
    have hSz1 : A.size ≤ s.sequent.size ENDTForm.size := by
      rcases List.mem_append.mp hAs with ha | hb
      · have := List.le_sum_of_mem (List.mem_map_of_mem (f := ENDTForm.size) ha)
        dsimp only [BDKSeq.size]; omega
      · have := List.le_sum_of_mem (List.mem_map_of_mem (f := ENDTForm.size) hb)
        dsimp only [BDKSeq.size]; omega
    have hSz2 : s.sequent.size ENDTForm.size ≤ P.size := by
      have := List.le_sum_of_mem
        (List.mem_map_of_mem (f := fun t : PosNegELNDTStep n => t.sequent.size ENDTForm.size) hs)
      dsimp only [PosNegELNDTProof.size]; omega
    rcases List.mem_append.mp hAs with ha | hb
    · refine ⟨by omega, hwf.1.1 A ha, hwf.2.1 A ha, fun v hv => ?_⟩
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨s.sequent, List.mem_map_of_mem hs, List.mem_append_left _ (List.mem_flatMap.mpr ⟨A, ha, hv⟩)⟩)
    · refine ⟨by omega, hwf.1.2 A hb, hwf.2.2 A hb, fun v hv => ?_⟩
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨s.sequent, List.mem_map_of_mem hs, List.mem_append_right _ (List.mem_flatMap.mpr ⟨A, hb, hv⟩)⟩)
  obtain ⟨envOut, tdOut, h12e, h12td, h2Inv, h2C, h2z⟩ := hcompList P.env.env.defs.length extMap
    allStepForms env1 td1 hAllSpec h1ExtLt
    (fun v hv => Nat.lt_of_lt_of_le (htHatLt v hv) h01e.length_le) h1Inv
  refine ⟨envOut, extMap, tdOut, h01e.trans h12e, h2Inv,
    (fun i hi => Nat.lt_of_lt_of_le (h1ExtLt i hi) h12e.length_le), ?_, ?_, ?_⟩
  · intro i D hD
    have hilt : i < P.env.env.defs.length := (List.getElem?_eq_some_iff.mp hD).1
    obtain ⟨hCi, hDi⟩ := h1Def i hilt D hD
    have hcongr := transFormK_congr_of_compiled (Nat.le_refl i) (fun _ _ => rfl) h12td D hCi
    rw [hcongr.1]; exact h12e.getElem?_eq hDi
  · intro s hs
    exact ⟨fun A hA => h2C A (List.mem_flatMap.mpr ⟨s, hs, List.mem_append_left _ hA⟩),
      fun B hB => h2C B (List.mem_flatMap.mpr ⟨s, hs, List.mem_append_right _ hB⟩)⟩
  · have hplen : p.length ≤ P.size := length_proofVars_le P
    have hCbd : C + 1 ≤ 10 * (P.size + 1) ^ 2 := by
      have hsq : (p.length + 1) ^ 2 ≤ (P.size + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hlin : P.size ≤ (P.size + 1) ^ 2 := by
        have hr : (P.size + 1) ^ 2 = P.size ^ 2 + 2 * P.size + 1 := by ring
        omega
      dsimp only [C]; nlinarith only [hsq, hlin]
    have hPdef : P.size = P.env.size +
        (P.steps.map (fun s => s.sequent.size ENDTForm.size)).sum := rfl
    have hmul1 : (allStepForms.map ENDTForm.size).sum * C ≤
        (P.steps.map (fun s => s.sequent.size ENDTForm.size)).sum * (C + 1) :=
      Nat.mul_le_mul hStepSum (Nat.le_succ C)
    have hmul2 : P.env.size * (C + 1) +
        (P.steps.map (fun s => s.sequent.size ENDTForm.size)).sum * (C + 1) =
        P.size * (C + 1) := by rw [hPdef]; ring
    have hmul3 : P.size * (C + 1) ≤ (P.size + 1) * (10 * (P.size + 1) ^ 2) :=
      Nat.mul_le_mul (Nat.le_succ _) hCbd
    have hcub : (P.size + 1) * (10 * (P.size + 1) ^ 2) = 10 * (P.size + 1) ^ 3 := by ring
    change env1.size ≤ envIn.size + P.env.size * (C + 1) at h1z
    omega

/-! ### Definition 6.11 (`eLNDT+_k(P)`) & Lemma 6.12 -/

/-- **Definition 6.11 (Das–Delkos 2025 — Intermediate System `eLNDT+_k(P)`):**
Single inference step extending `PosELNDTStep` with the two threshold-negation axioms:
- `tL v S`: `p_v, t^{p̂_v}_k ⊢` (`v ∈ p`),
- `tR v S`: `⊢ p_v, t^{p̂_v}_k` (`v ∈ p`). -/
inductive PosELNDTKStep (n : Nat) where
  | base (s : PosELNDTStep n)
  | tL (v : Fin n) (S : BDKSeq (ENDTForm n))
  | tR (v : Fin n) (S : BDKSeq (ENDTForm n))
  deriving DecidableEq, Repr

/-- Conclusion sequent of a `PosELNDTKStep`. -/
def PosELNDTKStep.sequent {n : Nat} : PosELNDTKStep n → BDKSeq (ENDTForm n)
  | .base s => s.sequent
  | .tL _ S | .tR _ S => S

/-- Local validity checker for `PosELNDTKStep` over `env`, variable list `p`, and map `tHat`. -/
def PosELNDTKStep.isValid {n : Nat} (env : PosENDTExtEnv n) (p : List (Fin n)) (tHat : Fin n → Nat)
    (prev : List (BDKSeq (ENDTForm n))) : PosELNDTKStep n → Bool
  | .base s => s.isValid env prev
  | .tL v S =>
      posSeqWF env S && decide (v ∈ p) && decide (.atom (posLit v) ∈ S.ant) &&
      decide (.ext (tHat v) ∈ S.ant)
  | .tR v S =>
      posSeqWF env S && decide (v ∈ p) && decide (.atom (posLit v) ∈ S.suc) &&
      decide (.ext (tHat v) ∈ S.suc)

/-- Sequential validity checker for a list of `PosELNDTKStep`s. -/
def posELNDTKStepsValid {n : Nat} (env : PosENDTExtEnv n) (p : List (Fin n)) (tHat : Fin n → Nat) :
    List (BDKSeq (ENDTForm n)) → List (PosELNDTKStep n) → Bool
  | _, [] => true
  | prev, s :: ss =>
      s.isValid env p tHat prev && posELNDTKStepsValid env p tHat (prev ++ [s.sequent]) ss

/-- Appending two `PosELNDTKStep` lists distributes `posELNDTKStepsValid`. -/
theorem posELNDTKStepsValid_append {n : Nat} (env : PosENDTExtEnv n) (p : List (Fin n))
    (tHat : Fin n → Nat) (prev : List (BDKSeq (ENDTForm n)))
    (s₁ s₂ : List (PosELNDTKStep n)) :
    posELNDTKStepsValid env p tHat prev (s₁ ++ s₂) =
      (posELNDTKStepsValid env p tHat prev s₁ &&
        posELNDTKStepsValid env p tHat (prev ++ s₁.map PosELNDTKStep.sequent) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [posELNDTKStepsValid]
  | cons hd tl ih =>
      simp only [List.cons_append, posELNDTKStepsValid, List.map_cons, ih, Bool.and_assoc]
      rw [List.append_assoc, List.singleton_append]

/-- Valid DAG-like `eLNDT+_k(P)` proof of `goal` (`Definition 6.11`). -/
structure PosELNDTKProof {n : Nat} (p : List (Fin n)) (tHat : Fin n → Nat)
    (goal : BDKSeq (ENDTForm n)) where
  env : PosENDTExtEnv n
  steps : List (PosELNDTKStep n)
  valid : posELNDTKStepsValid env p tHat [] steps = true
  nonempty : steps ≠ []
  last_eq : (steps.getLast nonempty).sequent = goal

/-- Total step-sequent symbol size of a `PosELNDTKProof`. -/
def PosELNDTKProof.stepsSize {n : Nat} {p : List (Fin n)} {tHat : Fin n → Nat}
    {goal : BDKSeq (ENDTForm n)} (π : PosELNDTKProof p tHat goal) : Nat :=
  (π.steps.map (fun s => s.sequent.size ENDTForm.size)).sum

/-- Append-only valid DAG `eLNDT+_k(P)` proof buffer. -/
structure PosELNDTKBuf (n : Nat) (env : PosENDTExtEnv n) (p : List (Fin n)) (tHat : Fin n → Nat) where
  steps : List (PosELNDTKStep n)
  valid : posELNDTKStepsValid env p tHat [] steps = true

/-- Sequent at line `i` in a `PosELNDTKBuf`. -/
def PosELNDTKBuf.seqAt {n : Nat} {env : PosENDTExtEnv n} {p : List (Fin n)} {tHat : Fin n → Nat}
    (kb : PosELNDTKBuf n env p tHat) (i : Nat) : Option (BDKSeq (ENDTForm n)) :=
  getElem? (kb.steps.map PosELNDTKStep.sequent) i

/-- Total symbol size of lines in a `PosELNDTKBuf`. -/
def PosELNDTKBuf.size {n : Nat} {env : PosENDTExtEnv n} {p : List (Fin n)} {tHat : Fin n → Nat}
    (kb : PosELNDTKBuf n env p tHat) : Nat :=
  (kb.steps.map (fun s => s.sequent.size ENDTForm.size)).sum

/-- Extension preorder on `PosELNDTKBuf`. -/
def PosELNDTKBuf.Extends {n : Nat} {env : PosENDTExtEnv n} {p : List (Fin n)} {tHat : Fin n → Nat}
    (kb₁ kb₂ : PosELNDTKBuf n env p tHat) : Prop :=
  ∀ i S, kb₁.seqAt i = some S → kb₂.seqAt i = some S

/-- Reflexivity of `PosELNDTKBuf.Extends`. -/
theorem PosELNDTKBuf.Extends.refl {n : Nat} {env : PosENDTExtEnv n} {p : List (Fin n)}
    {tHat : Fin n → Nat} (kb : PosELNDTKBuf n env p tHat) : kb.Extends kb := fun _ _ h => h

/-- Transitivity of `PosELNDTKBuf.Extends`. -/
theorem PosELNDTKBuf.Extends.trans {n : Nat} {env : PosENDTExtEnv n} {p : List (Fin n)}
    {tHat : Fin n → Nat} {kb₁ kb₂ kb₃ : PosELNDTKBuf n env p tHat}
    (h1 : kb₁.Extends kb₂) (h2 : kb₂.Extends kb₃) : kb₁.Extends kb₃ :=
  fun i S h => h2 i S (h1 i S h)

/-- Append one valid `PosELNDTKStep` to a `PosELNDTKBuf`. -/
def PosELNDTKBuf.push {n : Nat} {env : PosENDTExtEnv n} {p : List (Fin n)} {tHat : Fin n → Nat}
    (kb : PosELNDTKBuf n env p tHat) (s : PosELNDTKStep n)
    (hs : s.isValid env p tHat (kb.steps.map PosELNDTKStep.sequent) = true) :
    PosELNDTKBuf n env p tHat where
  steps := kb.steps ++ [s]
  valid := by rw [posELNDTKStepsValid_append]; simp [kb.valid, posELNDTKStepsValid, hs]

/-- `PosELNDTKBuf.push` extends the original buffer. -/
theorem PosELNDTKBuf.push_extends {n : Nat} {env : PosENDTExtEnv n} {p : List (Fin n)}
    {tHat : Fin n → Nat} (kb : PosELNDTKBuf n env p tHat) (s : PosELNDTKStep n) (hs) :
    kb.Extends (kb.push s hs) := by
  intro i S hi
  dsimp only [PosELNDTKBuf.seqAt, PosELNDTKBuf.push] at hi ⊢
  rw [List.map_append]; exact getElem?_append_left_some hi

/-- Newly pushed step sits at index `kb.steps.length`. -/
theorem PosELNDTKBuf.push_new {n : Nat} {env : PosENDTExtEnv n} {p : List (Fin n)}
    {tHat : Fin n → Nat} (kb : PosELNDTKBuf n env p tHat) (s : PosELNDTKStep n) (hs) :
    (kb.push s hs).seqAt kb.steps.length = some s.sequent := by
  dsimp only [PosELNDTKBuf.seqAt, PosELNDTKBuf.push]; rw [List.map_append]
  have hlen : (kb.steps.map PosELNDTKStep.sequent).length = kb.steps.length := List.length_map _
  rw [← hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

/-- Size update for `PosELNDTKBuf.push`. -/
theorem PosELNDTKBuf.push_size {n : Nat} {env : PosENDTExtEnv n} {p : List (Fin n)}
    {tHat : Fin n → Nat} (kb : PosELNDTKBuf n env p tHat) (s : PosELNDTKStep n) (hs) :
    (kb.push s hs).size = kb.size + s.sequent.size ENDTForm.size := by
  simp [PosELNDTKBuf.size, PosELNDTKBuf.push]

/-- Embed a pure `PosELNDTBuf n env` into `PosELNDTKBuf n env p tHat` at offset `0` with identical
indices and symbol size. -/
def posKBuf_of_posBuf {n : Nat} {env : PosENDTExtEnv n} (p : List (Fin n)) (tHat : Fin n → Nat)
    (b : PosELNDTBuf n env) : PosELNDTKBuf n env p tHat where
  steps := b.steps.map PosELNDTKStep.base
  valid := by
    have hwalk : ∀ (prev : List (BDKSeq (ENDTForm n))) (ss : List (PosELNDTStep n)),
        posELNDTStepsValid env prev ss = true →
        posELNDTKStepsValid env p tHat prev (ss.map PosELNDTKStep.base) = true := by
      intro prev ss
      induction ss generalizing prev with
      | nil => intro _; rfl
      | cons s rest ih =>
          intro hv
          simp only [posELNDTStepsValid, Bool.and_eq_true] at hv
          simp only [List.map_cons, posELNDTKStepsValid, PosELNDTKStep.isValid,
            PosELNDTKStep.sequent, hv.1, Bool.true_and]
          exact ih (prev ++ [s.sequent]) hv.2
    exact hwalk [] b.steps b.valid

/-- `posKBuf_of_posBuf` preserves every derived line at the exact same index. -/
theorem posKBuf_of_posBuf_seqAt {n : Nat} {env : PosENDTExtEnv n} (p : List (Fin n))
    (tHat : Fin n → Nat) (b : PosELNDTBuf n env) (i : Nat) :
    (posKBuf_of_posBuf p tHat b).seqAt i = b.seqAt i := by
  simp [posKBuf_of_posBuf, PosELNDTKBuf.seqAt, PosELNDTBuf.seqAt, List.map_map,
    Function.comp_def, PosELNDTKStep.sequent]

/-- `posKBuf_of_posBuf` preserves buffer symbol size identically. -/
theorem posKBuf_of_posBuf_size {n : Nat} {env : PosENDTExtEnv n} (p : List (Fin n))
    (tHat : Fin n → Nat) (b : PosELNDTBuf n env) :
    (posKBuf_of_posBuf p tHat b).size = b.size := by
  simp [posKBuf_of_posBuf, PosELNDTKBuf.size, PosELNDTBuf.size, List.map_map,
    Function.comp_def, PosELNDTKStep.sequent]

/-- Extract a `PosELNDTKProof` from a `PosELNDTKBuf` line. -/
def PosELNDTKBuf.toProof {n : Nat} {env : PosENDTExtEnv n} {p : List (Fin n)} {tHat : Fin n → Nat}
    (kb : PosELNDTKBuf n env p tHat) {idx : Nat} {goal : BDKSeq (ENDTForm n)}
    (hidx : kb.seqAt idx = some goal) (hwf : posSeqWF env goal = true) :
    PosELNDTKProof p tHat goal :=
  have hv : (PosELNDTKStep.base (.struct idx goal)).isValid env p tHat
      (kb.steps.map PosELNDTKStep.sequent) = true := by
    dsimp only [PosELNDTKBuf.seqAt] at hidx
    simp only [PosELNDTKStep.isValid, PosELNDTStep.isValid, PosELNDTStep.sequent, hwf, hidx,
      Bool.and_eq_true, listSubBool_eq_true_iff]
    exact ⟨trivial, fun _ h => h, fun _ h => h⟩
  let kb' := kb.push (.base (.struct idx goal)) hv
  { env := env
    steps := kb'.steps
    valid := kb'.valid
    nonempty := by simp [kb', PosELNDTKBuf.push]
    last_eq := by simp [kb', PosELNDTKBuf.push, PosELNDTKStep.sequent, PosELNDTStep.sequent] }

/-- Step-size of `PosELNDTKBuf.toProof`. -/
theorem PosELNDTKBuf.toProof_stepsSize {n : Nat} {env : PosENDTExtEnv n} {p : List (Fin n)}
    {tHat : Fin n → Nat} (kb : PosELNDTKBuf n env p tHat) {idx : Nat}
    {goal : BDKSeq (ENDTForm n)} (hidx : kb.seqAt idx = some goal)
    (hwf : posSeqWF env goal = true) :
    (kb.toProof hidx hwf).stepsSize = kb.size + goal.size ENDTForm.size := by
  simp [PosELNDTKBuf.toProof, PosELNDTKProof.stepsSize, PosELNDTKBuf.push,
    PosELNDTKBuf.size, PosELNDTKStep.sequent, PosELNDTStep.sequent]

/-- Helper pushing a valid `PosELNDTStep` directly into a `PosELNDTKBuf`. -/
private theorem posKBuf_push_base {n : Nat} {env : PosENDTExtEnv n} {p : List (Fin n)}
    {tHat : Fin n → Nat} (kb : PosELNDTKBuf n env p tHat) (s : PosELNDTStep n)
    (hs : s.isValid env (kb.steps.map PosELNDTKStep.sequent) = true) :
    ∃ (kb' : PosELNDTKBuf n env p tHat) (idx : Nat),
      kb.Extends kb' ∧ kb'.seqAt idx = some s.sequent ∧
      kb'.size = kb.size + s.sequent.size ENDTForm.size :=
  ⟨kb.push (.base s) hs, kb.steps.length, kb.push_extends (.base s) hs,
    kb.push_new (.base s) hs, kb.push_size (.base s) hs⟩

/-- Helper simulating one negative `pdecL` step in `PosELNDTKBuf` using precomputed
`Proposition 6.8(1)` and `(2)` via 3 cuts (`Lemma 6.12`, p. 23:31). -/
private theorem posKBuf_sim_neg_pdecL {n : Nat} {env : PosENDTExtEnv n} {p : List (Fin n)}
    {tHat : Fin n → Nat} (kb : PosELNDTKBuf n env p tHat)
    {j₁ j₂ jp1 jp2 : Nat} {S₁' S₂' S' : BDKSeq (ENDTForm n)}
    (Ak Bk : ENDTForm n) (v : Fin n) (iD : Nat)
    (h1 : kb.seqAt j₁ = some S₁') (h2 : kb.seqAt j₂ = some S₂')
    (hp1 : kb.seqAt jp1 = some ⟨[.ext iD], [Ak, .ext (tHat v)]⟩)
    (hp2 : kb.seqAt jp2 = some ⟨[.ext iD], [Ak, Bk]⟩)
    (hAkp : isPosENDT Ak = true) (hBkp : isPosENDT Bk = true)
    (hAke : Ak.extVarsLt env.env.defs.length = true)
    (hBke : Bk.extVarsLt env.env.defs.length = true)
    (htvLt : tHat v < env.env.defs.length)
    (hwfS' : posSeqWF env S' = true) (hmem : .ext iD ∈ S'.ant)
    (h1a : ∀ X ∈ S₁'.ant, X ∈ Ak :: S'.ant) (h1s : ∀ Y ∈ S₁'.suc, Y ∈ S'.suc)
    (h2a : ∀ X ∈ S₂'.ant, X ∈ .ext (tHat v) :: Bk :: S'.ant) (h2s : ∀ Y ∈ S₂'.suc, Y ∈ S'.suc) :
    ∃ (kb' : PosELNDTKBuf n env p tHat) (idx : Nat),
      kb.Extends kb' ∧ kb'.seqAt idx = some S' ∧
      kb'.size ≤ kb.size + 3 * S'.size ENDTForm.size + 2 * Ak.size + 1 := by
  have hwfM1 : posSeqWF env ⟨.ext (tHat v) :: S'.ant, Ak :: S'.suc⟩ = true := by
    simp only [posSeqWF, BDKSeq.allForm, Bool.and_eq_true, List.all_cons, isPosENDT,
      ENDTForm.extVarsLt, decide_eq_true_eq] at hwfS' ⊢
    exact ⟨⟨⟨trivial, hwfS'.1.1⟩, ⟨hAkp, hwfS'.1.2⟩⟩, ⟨⟨htvLt, hwfS'.2.1⟩, ⟨hAke, hwfS'.2.2⟩⟩⟩
  have hwfM2 : posSeqWF env ⟨S'.ant, Ak :: S'.suc⟩ = true := by
    simp only [posSeqWF, BDKSeq.allForm, Bool.and_eq_true, List.all_cons] at hwfS' ⊢
    exact ⟨⟨hwfS'.1.1, ⟨hAkp, hwfS'.1.2⟩⟩, ⟨hwfS'.2.1, ⟨hAke, hwfS'.2.2⟩⟩⟩
  have hv1 : (PosELNDTStep.cut jp2 j₂ Bk ⟨.ext (tHat v) :: S'.ant, Ak :: S'.suc⟩).isValid env
      (kb.steps.map PosELNDTKStep.sequent) = true := by
    dsimp only [PosELNDTKBuf.seqAt] at hp2 h2
    simp only [PosELNDTStep.isValid, PosELNDTStep.sequent, hwfM1, hBkp, hBke, hp2, h2,
      Bool.and_eq_true, listSubBool_eq_true_iff]
    refine ⟨trivial, ⟨trivial, trivial⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
    · intro X hX; obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_of_mem _ hmem
    · intro Y hY
      rcases List.mem_cons.mp hY with rfl | hY'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hY'; exact List.mem_cons_self
    · intro X hX
      rcases List.mem_cons.mp (h2a X hX) with rfl | hX'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp hX' with rfl | hXa
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hXa)
    · intro Y hY; exact List.mem_cons_of_mem _ (h2s Y hY)
  obtain ⟨kb1, iM1, h1e, hM1, h1z⟩ := posKBuf_push_base kb _ hv1
  have hv2 : (PosELNDTStep.cut jp1 iM1 (.ext (tHat v)) ⟨S'.ant, Ak :: S'.suc⟩).isValid env
      (kb1.steps.map PosELNDTKStep.sequent) = true := by
    have hp1' := h1e _ _ hp1
    dsimp only [PosELNDTKBuf.seqAt] at hp1' hM1
    simp only [PosELNDTStep.isValid, PosELNDTStep.sequent, hwfM2, isPosENDT, ENDTForm.extVarsLt,
      decide_eq_true_eq, hp1', hM1, Bool.and_eq_true, listSubBool_eq_true_iff]
    refine ⟨trivial, ⟨trivial, htvLt⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
    · intro X hX; obtain rfl := List.mem_singleton.mp hX; exact hmem
    · intro Y hY
      rcases List.mem_cons.mp hY with rfl | hY'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hY'; exact List.mem_cons_self
    · intro _ h; exact h
    · intro _ h; exact h
  obtain ⟨kb2, iM2, h2e, hM2, h2z⟩ := posKBuf_push_base kb1 _ hv2
  have hv3 : (PosELNDTStep.cut iM2 j₁ Ak S').isValid env
      (kb2.steps.map PosELNDTKStep.sequent) = true := by
    have h1' := (h1e.trans h2e) _ _ h1
    dsimp only [PosELNDTKBuf.seqAt] at hM2 h1'
    simp only [PosELNDTStep.isValid, PosELNDTStep.sequent, hwfS', hAkp, hAke, hM2, h1',
      Bool.and_eq_true, listSubBool_eq_true_iff]
    exact ⟨trivial, ⟨trivial, trivial⟩, ⟨⟨⟨fun _ h => h, fun _ h => h⟩, h1a⟩, h1s⟩⟩
  obtain ⟨kb3, iF, h3e, hF, h3z⟩ := posKBuf_push_base kb2 _ hv3
  refine ⟨kb3, iF, h1e.trans (h2e.trans h3e), hF, ?_⟩
  simp only [PosELNDTStep.sequent, BDKSeq.size, List.map_cons, List.sum_cons,
    ENDTForm.size] at h1z h2z h3z ⊢
  omega

/-- Helper simulating one negative `pdecR` step in `PosELNDTKBuf` using precomputed
`Proposition 6.8(3)` and `(4)` via 3 cuts (`Lemma 6.12`, p. 23:31). -/
private theorem posKBuf_sim_neg_pdecR {n : Nat} {env : PosENDTExtEnv n} {p : List (Fin n)}
    {tHat : Fin n → Nat} (kb : PosELNDTKBuf n env p tHat)
    {j₁ j₂ jp3 jp4 : Nat} {S₁' S₂' S' : BDKSeq (ENDTForm n)}
    (Ak Bk : ENDTForm n) (v : Fin n) (iD : Nat)
    (h1 : kb.seqAt j₁ = some S₁') (h2 : kb.seqAt j₂ = some S₂')
    (hp3 : kb.seqAt jp3 = some ⟨[Ak], [.ext iD]⟩)
    (hp4 : kb.seqAt jp4 = some ⟨[.ext (tHat v), Bk], [.ext iD]⟩)
    (hAkp : isPosENDT Ak = true) (hBkp : isPosENDT Bk = true)
    (hAke : Ak.extVarsLt env.env.defs.length = true)
    (hBke : Bk.extVarsLt env.env.defs.length = true)
    (htvLt : tHat v < env.env.defs.length)
    (hwfS' : posSeqWF env S' = true) (hmem : .ext iD ∈ S'.suc)
    (h1a : ∀ X ∈ S₁'.ant, X ∈ S'.ant) (h1s : ∀ Y ∈ S₁'.suc, Y ∈ Ak :: .ext (tHat v) :: S'.suc)
    (h2a : ∀ X ∈ S₂'.ant, X ∈ S'.ant) (h2s : ∀ Y ∈ S₂'.suc, Y ∈ Ak :: Bk :: S'.suc) :
    ∃ (kb' : PosELNDTKBuf n env p tHat) (idx : Nat),
      kb.Extends kb' ∧ kb'.seqAt idx = some S' ∧
      kb'.size ≤ kb.size + 3 * S'.size ENDTForm.size + 2 * Ak.size + 1 := by
  have hwfM1 : posSeqWF env ⟨.ext (tHat v) :: S'.ant, Ak :: S'.suc⟩ = true := by
    simp only [posSeqWF, BDKSeq.allForm, Bool.and_eq_true, List.all_cons, isPosENDT,
      ENDTForm.extVarsLt, decide_eq_true_eq] at hwfS' ⊢
    exact ⟨⟨⟨trivial, hwfS'.1.1⟩, ⟨hAkp, hwfS'.1.2⟩⟩, ⟨⟨htvLt, hwfS'.2.1⟩, ⟨hAke, hwfS'.2.2⟩⟩⟩
  have hwfM2 : posSeqWF env ⟨S'.ant, Ak :: S'.suc⟩ = true := by
    simp only [posSeqWF, BDKSeq.allForm, Bool.and_eq_true, List.all_cons] at hwfS' ⊢
    exact ⟨⟨hwfS'.1.1, ⟨hAkp, hwfS'.1.2⟩⟩, ⟨hwfS'.2.1, ⟨hAke, hwfS'.2.2⟩⟩⟩
  have hv1 : (PosELNDTStep.cut j₂ jp4 Bk ⟨.ext (tHat v) :: S'.ant, Ak :: S'.suc⟩).isValid env
      (kb.steps.map PosELNDTKStep.sequent) = true := by
    dsimp only [PosELNDTKBuf.seqAt] at h2 hp4
    simp only [PosELNDTStep.isValid, PosELNDTStep.sequent, hwfM1, hBkp, hBke, h2, hp4,
      Bool.and_eq_true, listSubBool_eq_true_iff]
    refine ⟨trivial, ⟨trivial, trivial⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
    · intro X hX; exact List.mem_cons_of_mem _ (h2a X hX)
    · intro Y hY
      rcases List.mem_cons.mp (h2s Y hY) with rfl | hY'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp hY' with rfl | hYs
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hYs)
    · intro X hX
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hX'; exact List.mem_cons_self
    · intro Y hY; obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_of_mem _ hmem
  obtain ⟨kb1, iM1, h1e, hM1, h1z⟩ := posKBuf_push_base kb _ hv1
  have hv2 : (PosELNDTStep.cut j₁ iM1 (.ext (tHat v)) ⟨S'.ant, Ak :: S'.suc⟩).isValid env
      (kb1.steps.map PosELNDTKStep.sequent) = true := by
    have h1' := h1e _ _ h1
    dsimp only [PosELNDTKBuf.seqAt] at h1' hM1
    simp only [PosELNDTStep.isValid, PosELNDTStep.sequent, hwfM2, isPosENDT, ENDTForm.extVarsLt,
      decide_eq_true_eq, h1', hM1, Bool.and_eq_true, listSubBool_eq_true_iff]
    refine ⟨trivial, ⟨trivial, htvLt⟩, ⟨⟨⟨h1a, ?_⟩, fun _ h => h⟩, fun _ h => h⟩⟩
    intro Y hY
    rcases List.mem_cons.mp (h1s Y hY) with rfl | hY'
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp hY' with rfl | hYs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hYs)
  obtain ⟨kb2, iM2, h2e, hM2, h2z⟩ := posKBuf_push_base kb1 _ hv2
  have hv3 : (PosELNDTStep.cut iM2 jp3 Ak S').isValid env
      (kb2.steps.map PosELNDTKStep.sequent) = true := by
    have hp3' := (h1e.trans h2e) _ _ hp3
    dsimp only [PosELNDTKBuf.seqAt] at hM2 hp3'
    simp only [PosELNDTStep.isValid, PosELNDTStep.sequent, hwfS', hAkp, hAke, hM2, hp3',
      Bool.and_eq_true, listSubBool_eq_true_iff]
    refine ⟨trivial, ⟨trivial, trivial⟩, ⟨⟨⟨fun _ h => h, fun _ h => h⟩, ?_⟩, ?_⟩⟩
    · intro X hX; obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self
    · intro Y hY; obtain rfl := List.mem_singleton.mp hY; exact hmem
  obtain ⟨kb3, iF, h3e, hF, h3z⟩ := posKBuf_push_base kb2 _ hv3
  refine ⟨kb3, iF, h1e.trans (h2e.trans h3e), hF, ?_⟩
  simp only [PosELNDTStep.sequent, BDKSeq.size, List.map_cons, List.sum_cons,
    ENDTForm.size] at h1z h2z h3z ⊢
  omega

/-- **Lemma 6.12 (Das–Delkos 2025 — Simulation in `eLNDT+_k(P)`):**
Given a compiled stage-`k` environment `env` (extending the threshold store with `ht` and `TDInv`),
every `PosNegELNDTProof goal` of a positive extension-free `goal` compiles into a
`PosELNDTKProof (proofVars P) tHat goal` over `env` of polynomial step size
`≤ 20 * env.size ^ 2 + 250 * (P.size + 1) ^ 3`, explicitly expanding `axId (negVarLit v)`
(`t^{p̂_v}_k ⊢ t^{p̂_v}_k`) via `Proposition 3.20` (`posBuf_allExtId`). -/
theorem posELNDTK_lemma612 {n : Nat} {goal : BDKSeq (ENDTForm n)} (P : PosNegELNDTProof goal)
    (env : PosENDTExtEnv n) (ht : HasThresh n env) (k : Nat) (tHat : Fin n → Nat)
    (extMap : Nat → Nat) (tdRoot : ENDTForm n → Fin n → ENDTForm n → Option Nat)
    (hpos : goal.allForm isPosENDT = true) (hfree : goal.allForm (ENDTForm.extVarsLt 0) = true)
    (htHat : ∀ v ∈ proofVars P, ht.idx (pHat (proofVars P) v) (k : Int) = some (tHat v))
    (hTD : TDInv env (proofVars P) k tdRoot)
    (hextLt : ∀ i < P.env.env.defs.length, extMap i < env.env.defs.length)
    (hDefs : ∀ i D, P.env.env.defs[i]? = some D →
      env.env.defs[extMap i]? = some (transFormK extMap tHat tdRoot D))
    (hStepsC : ∀ s ∈ P.steps,
      (∀ A ∈ s.sequent.ant, CompiledForm (proofVars P) P.env.env.defs.length extMap tHat tdRoot A) ∧
      (∀ B ∈ s.sequent.suc, CompiledForm (proofVars P) P.env.env.defs.length extMap tHat tdRoot B)) :
    ∃ πk : PosELNDTKProof (proofVars P) tHat goal,
      πk.env = env ∧ πk.stepsSize ≤ 20 * env.size ^ 2 + 250 * (P.size + 1) ^ 3 := by
  let p := proofVars P
  let tr := transFormK extMap tHat tdRoot
  let trS := seqTransK extMap tHat tdRoot
  have htHatLt : ∀ v ∈ p, tHat v < env.env.defs.length := fun v hv => ht.idx_lt (htHat v hv)
  have hwf_trS : ∀ s ∈ P.steps, posSeqWF env (trS s.sequent) = true := by
    intro s hs
    obtain ⟨hA, hB⟩ := hStepsC s hs
    apply posSeqWF_mk
    · intro X hX; obtain ⟨U, _, rfl⟩ := List.mem_map.mp hX; exact isPosENDT_transFormK _ _ _ U
    · intro Y hY; obtain ⟨V, _, rfl⟩ := List.mem_map.mp hY; exact isPosENDT_transFormK _ _ _ V
    · intro X hX; obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX
      exact extVarsLt_transFormK_of_compiled hextLt htHatLt (fun _ _ _ _ hi => hTD.idx_lt hi) U
        (hA U hU)
    · intro Y hY; obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hY
      exact extVarsLt_transFormK_of_compiled hextLt htHatLt (fun _ _ _ _ hi => hTD.idx_lt hi) V
        (hB V hV)
  -- Phase 1: Pure `PosELNDTBuf` prepass: `posBuf_allExtId` + `Proposition 6.8` for every negative
  -- decision step occurring in `P.steps`.
  obtain ⟨b0, hExt0, hsz0⟩ := posBuf_allExtId env
  have hPre68 : ∀ ss : List (PosNegELNDTStep n), (∀ s ∈ ss, s ∈ P.steps) →
      ∃ b1 : PosELNDTBuf n env, b0.Extends b1 ∧
        (∀ s ∈ ss, ∀ i₁ i₂ A B v S,
          (s = .pdecL i₁ i₂ A B (negVarLit v) S ∧ pdecLitForm A (negVarLit v) B ∈ S.ant ∨
           s = .pdecR i₁ i₂ A B (negVarLit v) S ∧ pdecLitForm A (negVarLit v) B ∈ S.suc) →
          ∃ iD j1 j2 j3 j4,
            tdRoot (tr A) v (tr B) = some iD ∧
            b1.seqAt j1 = some ⟨[.ext iD], [tr A, .ext (tHat v)]⟩ ∧
            b1.seqAt j2 = some ⟨[.ext iD], [tr A, tr B]⟩ ∧
            b1.seqAt j3 = some ⟨[tr A], [.ext iD]⟩ ∧
            b1.seqAt j4 = some ⟨[.ext (tHat v), tr B], [.ext iD]⟩) ∧
        b1.size ≤ b0.size +
          210 * (P.size + 1) ^ 2 * (ss.map (fun s => s.sequent.size ENDTForm.size)).sum := by
    intro ss
    induction ss with
    | nil =>
        intro _
        exact ⟨b0, PosELNDTBuf.Extends.refl b0, (fun _ h => by cases h), by simp⟩
    | cons s rest ih =>
        intro hss
        obtain ⟨b1, h1e, h1c, h1z⟩ := ih (fun t ht => hss t (List.mem_cons_of_mem _ ht))
        have hsP : s ∈ P.steps := hss s List.mem_cons_self
        have htr_one : ∀ (A B : ENDTForm n) (v : Fin n) (S : BDKSeq (ENDTForm n)),
            (pdecLitForm A (negVarLit v) B ∈ S.ant ∨ pdecLitForm A (negVarLit v) B ∈ S.suc) →
            s.sequent = S →
            ∃ (b2 : PosELNDTBuf n env) (iD j1 j2 j3 j4 : Nat),
              b1.Extends b2 ∧
              tdRoot (tr A) v (tr B) = some iD ∧
              b2.seqAt j1 = some ⟨[.ext iD], [tr A, .ext (tHat v)]⟩ ∧
              b2.seqAt j2 = some ⟨[.ext iD], [tr A, tr B]⟩ ∧
              b2.seqAt j3 = some ⟨[tr A], [.ext iD]⟩ ∧
              b2.seqAt j4 = some ⟨[.ext (tHat v), tr B], [.ext iD]⟩ ∧
              b2.size ≤ b1.size + 210 * (P.size + 1) ^ 2 * S.size ENDTForm.size := by
          intro A B v S hmem hSeq
          have hComp : CompiledForm p P.env.env.defs.length extMap tHat tdRoot
              (pdecLitForm A (negVarLit v) B) := by
            obtain ⟨hAc, hBc⟩ := hStepsC s hsP
            rw [hSeq] at hAc hBc
            exact hmem.elim (hAc _) (hBc _)
          obtain ⟨_, hv, hAc, hBc, iD, hiD⟩ := hComp
          obtain ⟨htd, hDidx⟩ := hTD (tr A) v (tr B) iD hiD
          have hAkp := isPosENDT_transFormK extMap tHat tdRoot A
          have hBkp := isPosENDT_transFormK extMap tHat tdRoot B
          have hAke := extVarsLt_transFormK_of_compiled hextLt htHatLt
            (fun _ _ _ _ hi => hTD.idx_lt hi) A hAc
          have hBke := extVarsLt_transFormK_of_compiled hextLt htHatLt
            (fun _ _ _ _ hi => hTD.idx_lt hi) B hBc
          have hExt1 : HasAllExtIds b1 := fun i hi =>
            let ⟨idx, hidx⟩ := hExt0 i hi; ⟨idx, h1e _ _ hidx⟩
          obtain ⟨b2, iA, h2e, h2s, h2z⟩ := posBuf_genId_of_extIds env.env.defs.length
            (Nat.le_refl _) (tr A).size (tr A) b1 (Nat.le_refl _) hExt1 hAkp hAke
          obtain ⟨b3, iB, h3e, h3s, h3z⟩ := posBuf_genId_of_extIds env.env.defs.length
            (Nat.le_refl _) (tr B).size (tr B) b2 (Nat.le_refl _) (hExt1.of_extends h2e) hBkp hBke
          obtain ⟨b4, j1, j2, j3, j4, h4e, hs1, hs2, hs3, hs4, h4z⟩ := posBuf_prop68 ht htd b3
            (hExt1.of_extends (h2e.trans h3e)) (h3e _ _ h2s) h3s hAkp hBkp hAke hBke
            (pHat p v) (k : Int) (htHat v hv) hDidx
          refine ⟨b4, iD, j1, j2, j3, j4, h2e.trans (h3e.trans h4e), hiD, hs1, hs2, hs3, hs4, ?_⟩
          have hFsz : (pdecLitForm A (negVarLit v) B).size ≤ S.size ENDTForm.size := by
            rcases hmem with ha | hb
            · have := List.le_sum_of_mem (List.mem_map_of_mem (f := ENDTForm.size) ha)
              dsimp only [BDKSeq.size]; omega
            · have := List.le_sum_of_mem (List.mem_map_of_mem (f := ENDTForm.size) hb)
              dsimp only [BDKSeq.size]; omega
          have hPWF : isPosNegENDT (pdecLitForm A (negVarLit v) B) = true := by
            have hall : ∀ (prev : List (BDKSeq (ENDTForm n))) (ts : List (PosNegELNDTStep n)),
                posNegELNDTStepsValid P.env prev ts = true →
                ∀ t ∈ ts, posNegSeqWF P.env t.sequent = true := by
              intro prev ts; induction ts generalizing prev with
              | nil => intro _ _ h; cases h
              | cons hd tl iht =>
                  intro hv' t ht'
                  simp only [posNegELNDTStepsValid, Bool.and_eq_true] at hv'
                  rcases List.mem_cons.mp ht' with rfl | htl
                  · exact (Bool.and_eq_true _ _ |>.mp hv'.1).1
                  · exact iht (prev ++ [hd.sequent]) hv'.2 t htl
            have hwf := hall [] P.steps P.valid s hsP
            rw [hSeq] at hwf
            simp only [posNegSeqWF, BDKSeq.allForm, Bool.and_eq_true, List.all_eq_true] at hwf
            exact hmem.elim (hwf.1.1 _) (hwf.1.2 _)
          simp only [pdecLitForm, isPosNegENDT, Bool.and_eq_true] at hPWF
          have hAksz := size_transFormK_le extMap tHat tdRoot A hPWF.1.2
          have hBksz := size_transFormK_le extMap tHat tdRoot B hPWF.2
          have hABle : (tr A).size + (tr B).size + 1 ≤ S.size ENDTForm.size := by
            dsimp only [tr]
            simp only [pdecLitForm, ENDTForm.size] at hFsz; omega
          have hSltP : S.size ENDTForm.size ≤ P.size := by
            have := List.le_sum_of_mem
              (List.mem_map_of_mem (f := fun t : PosNegELNDTStep n => t.sequent.size ENDTForm.size)
                hsP)
            rw [hSeq] at this; dsimp only [PosNegELNDTProof.size]; omega
          have hphat : (pHat p v).length ≤ P.size :=
            Nat.le_trans (length_pHat_le p v) (length_proofVars_le P)
          have hphat2 : ((pHat p v).length + 1) ^ 2 ≤ (P.size + 1) ^ 2 :=
            Nat.pow_le_pow_left (by omega) 2
          have hS2 : S.size ENDTForm.size ≤ (P.size + 1) ^ 2 := by
            have hr : (P.size + 1) ^ 2 = P.size ^ 2 + 2 * P.size + 1 := by ring
            omega
          nlinarith only [h2z, h3z, h4z, hABle, hSltP, hphat2, hS2]
        -- Case split on whether `s` is a negative `pdecL` or `pdecR`.
        cases s with
        | pdecL i₁ i₂ A B l S =>
            rcases l with ⟨v, (_ | _)⟩
            · by_cases hmem : pdecLitForm A (negVarLit v) B ∈ S.ant
              · obtain ⟨b2, iD, j1, j2, j3, j4, h2e, hiD, hs1, hs2, hs3, hs4, h2z⟩ :=
                  htr_one A B v S (Or.inl hmem) rfl
                refine ⟨b2, h1e.trans h2e, fun t ht i1' i2' A' B' v' S' hcase => ?_, ?_⟩
                · rcases List.mem_cons.mp ht with rfl | ht'
                  · rcases hcase with ⟨hL, _⟩ | ⟨hR, _⟩
                    · cases hL
                      exact ⟨iD, j1, j2, j3, j4, hiD, hs1, hs2, hs3, hs4⟩
                    · cases hR
                  · obtain ⟨iD', a1, a2, a3, a4, hD', ha1, ha2, ha3, ha4⟩ :=
                      h1c t ht' i1' i2' A' B' v' S' hcase
                    exact ⟨iD', a1, a2, a3, a4, hD', h2e _ _ ha1, h2e _ _ ha2,
                      h2e _ _ ha3, h2e _ _ ha4⟩
                · simp only [List.map_cons, List.sum_cons]
                  rw [Nat.mul_add]
                  change b2.size ≤ b0.size + (210 * (P.size + 1) ^ 2 * S.size ENDTForm.size +
                    210 * (P.size + 1) ^ 2 *
                      (rest.map (fun t => t.sequent.size ENDTForm.size)).sum)
                  omega
              · refine ⟨b1, h1e, fun t ht i1' i2' A' B' v' S' hcase => ?_, ?_⟩
                · rcases List.mem_cons.mp ht with rfl | ht'
                  · rcases hcase with ⟨hL, hm⟩ | ⟨hR, _⟩
                    · cases hL; exact absurd hm hmem
                    · cases hR
                  · exact h1c t ht' i1' i2' A' B' v' S' hcase
                · simp only [List.map_cons, List.sum_cons]
                  nlinarith only [h1z]
            · refine ⟨b1, h1e, fun t ht i1' i2' A' B' v' S' hcase => ?_, ?_⟩
              · rcases List.mem_cons.mp ht with rfl | ht'
                · rcases hcase with ⟨hL, _⟩ | ⟨hR, _⟩
                  · cases hL
                  · cases hR
                · exact h1c t ht' i1' i2' A' B' v' S' hcase
              · simp only [List.map_cons, List.sum_cons]; nlinarith only [h1z]
        | pdecR i₁ i₂ A B l S =>
            rcases l with ⟨v, (_ | _)⟩
            · by_cases hmem : pdecLitForm A (negVarLit v) B ∈ S.suc
              · obtain ⟨b2, iD, j1, j2, j3, j4, h2e, hiD, hs1, hs2, hs3, hs4, h2z⟩ :=
                  htr_one A B v S (Or.inr hmem) rfl
                refine ⟨b2, h1e.trans h2e, fun t ht i1' i2' A' B' v' S' hcase => ?_, ?_⟩
                · rcases List.mem_cons.mp ht with rfl | ht'
                  · rcases hcase with ⟨hL, _⟩ | ⟨hR, _⟩
                    · cases hL
                    · cases hR
                      exact ⟨iD, j1, j2, j3, j4, hiD, hs1, hs2, hs3, hs4⟩
                  · obtain ⟨iD', a1, a2, a3, a4, hD', ha1, ha2, ha3, ha4⟩ :=
                      h1c t ht' i1' i2' A' B' v' S' hcase
                    exact ⟨iD', a1, a2, a3, a4, hD', h2e _ _ ha1, h2e _ _ ha2,
                      h2e _ _ ha3, h2e _ _ ha4⟩
                · simp only [List.map_cons, List.sum_cons]
                  rw [Nat.mul_add]
                  change b2.size ≤ b0.size + (210 * (P.size + 1) ^ 2 * S.size ENDTForm.size +
                    210 * (P.size + 1) ^ 2 *
                      (rest.map (fun t => t.sequent.size ENDTForm.size)).sum)
                  omega
              · refine ⟨b1, h1e, fun t ht i1' i2' A' B' v' S' hcase => ?_, ?_⟩
                · rcases List.mem_cons.mp ht with rfl | ht'
                  · rcases hcase with ⟨hL, _⟩ | ⟨hR, hm⟩
                    · cases hL
                    · cases hR; exact absurd hm hmem
                  · exact h1c t ht' i1' i2' A' B' v' S' hcase
                · simp only [List.map_cons, List.sum_cons]; nlinarith only [h1z]
            · refine ⟨b1, h1e, fun t ht i1' i2' A' B' v' S' hcase => ?_, ?_⟩
              · rcases List.mem_cons.mp ht with rfl | ht'
                · rcases hcase with ⟨hL, _⟩ | ⟨hR, _⟩
                  · cases hL
                  · cases hR
                · exact h1c t ht' i1' i2' A' B' v' S' hcase
              · simp only [List.map_cons, List.sum_cons]; nlinarith only [h1z]
        | axId _ _ | axContra _ _ | axEM _ _ | axFalse _ | axTrue _ | struct _ _
        | cut _ _ _ _ | orL _ _ _ _ _ | orR _ _ _ _ | extL _ _ _ | extR _ _ _ =>
            refine ⟨b1, h1e, fun t ht i1' i2' A' B' v' S' hcase => ?_, ?_⟩
            · rcases List.mem_cons.mp ht with rfl | ht'
              · rcases hcase with ⟨hL, _⟩ | ⟨hR, _⟩
                · cases hL
                · cases hR
              · exact h1c t ht' i1' i2' A' B' v' S' hcase
            · simp only [List.map_cons, List.sum_cons]; nlinarith only [h1z]
  obtain ⟨bPre, hPreExt, hPre68, hPreSz⟩ := hPre68 P.steps (fun _ h => h)
  -- Phase 2: Embed `bPre` into `PosELNDTKBuf` at offset `0`.
  let kb0 : PosELNDTKBuf n env p tHat := posKBuf_of_posBuf p tHat bPre
  have hkb0Ext : ∀ i < env.env.defs.length, ∃ idx, kb0.seqAt idx = some ⟨[.ext i], [.ext i]⟩ := by
    intro i hi
    obtain ⟨idx, hidx⟩ := hExt0 i hi
    exact ⟨idx, by rw [posKBuf_of_posBuf_seqAt]; exact hPreExt _ _ hidx⟩
  have hkb0_68 : ∀ s ∈ P.steps, ∀ i₁ i₂ A B v S,
      (s = .pdecL i₁ i₂ A B (negVarLit v) S ∧ pdecLitForm A (negVarLit v) B ∈ S.ant ∨
       s = .pdecR i₁ i₂ A B (negVarLit v) S ∧ pdecLitForm A (negVarLit v) B ∈ S.suc) →
      ∃ iD j1 j2 j3 j4,
        tdRoot (tr A) v (tr B) = some iD ∧
        kb0.seqAt j1 = some ⟨[.ext iD], [tr A, .ext (tHat v)]⟩ ∧
        kb0.seqAt j2 = some ⟨[.ext iD], [tr A, tr B]⟩ ∧
        kb0.seqAt j3 = some ⟨[tr A], [.ext iD]⟩ ∧
        kb0.seqAt j4 = some ⟨[.ext (tHat v), tr B], [.ext iD]⟩ := by
    intro s hs i₁ i₂ A B v S hc
    obtain ⟨iD, j1, j2, j3, j4, hD, h1, h2, h3, h4⟩ := hPre68 s hs i₁ i₂ A B v S hc
    exact ⟨iD, j1, j2, j3, j4, hD, by rwa [posKBuf_of_posBuf_seqAt],
      by rwa [posKBuf_of_posBuf_seqAt], by rwa [posKBuf_of_posBuf_seqAt],
      by rwa [posKBuf_of_posBuf_seqAt]⟩
  -- Phase 3: Walk `P.steps` into `kb`.
  have htrS_sz : ∀ s ∈ P.steps, (trS s.sequent).size ENDTForm.size ≤ s.sequent.size ENDTForm.size := by
    intro s hs
    have hmap : ∀ xs : List (ENDTForm n), (∀ X ∈ xs, isPosNegENDT X = true) →
        ((xs.map tr).map ENDTForm.size).sum ≤ (xs.map ENDTForm.size).sum := by
      intro xs hxs; induction xs with
      | nil => simp
      | cons X rest ihr =>
          have h1 : (tr X).size ≤ X.size :=
            size_transFormK_le extMap tHat tdRoot X (hxs X List.mem_cons_self)
          have h2 := ihr (fun Y hY => hxs Y (List.mem_cons_of_mem _ hY))
          simp only [List.map_cons, List.sum_cons]; omega
    have hall : ∀ (prev : List (BDKSeq (ENDTForm n))) (ts : List (PosNegELNDTStep n)),
        posNegELNDTStepsValid P.env prev ts = true → ∀ t ∈ ts, posNegSeqWF P.env t.sequent = true := by
      intro prev ts; induction ts generalizing prev with
      | nil => intro _ _ h; cases h
      | cons hd tl iht =>
          intro hv' t ht'
          simp only [posNegELNDTStepsValid, Bool.and_eq_true] at hv'
          rcases List.mem_cons.mp ht' with rfl | htl
          · exact (Bool.and_eq_true _ _ |>.mp hv'.1).1
          · exact iht (prev ++ [hd.sequent]) hv'.2 t htl
    have hwf := hall [] P.steps P.valid s hs
    simp only [posNegSeqWF, BDKSeq.allForm, Bool.and_eq_true, List.all_eq_true] at hwf
    change ((s.sequent.ant.map tr).map ENDTForm.size).sum +
      ((s.sequent.suc.map tr).map ENDTForm.size).sum + 1 ≤
      (s.sequent.ant.map ENDTForm.size).sum + (s.sequent.suc.map ENDTForm.size).sum + 1
    have h1 := hmap s.sequent.ant hwf.1.1; have h2 := hmap s.sequent.suc hwf.1.2; omega
  have hwalk : ∀ (prev : List (BDKSeq (ENDTForm n))) (ss : List (PosNegELNDTStep n))
      (kb : PosELNDTKBuf n env p tHat),
      kb0.Extends kb →
      (∀ s ∈ ss, s ∈ P.steps) →
      (∀ (j : Nat) S, prev[j]? = some S → ∃ idx, kb.seqAt idx = some (trS S)) →
      (∀ (j : Nat) S, prev[j]? = some S →
        ∀ A ∈ S.suc, CompiledForm p P.env.env.defs.length extMap tHat tdRoot A) →
      posNegELNDTStepsValid P.env prev ss = true →
      ∃ kb' : PosELNDTKBuf n env p tHat,
        kb.Extends kb' ∧
        (∀ (j : Nat) S, getElem? (prev ++ ss.map PosNegELNDTStep.sequent) j = some S →
          ∃ idx, kb'.seqAt idx = some (trS S)) ∧
        kb'.size ≤ kb.size + 6 * (ss.map (fun s => s.sequent.size ENDTForm.size)).sum := by
    intro prev ss
    induction ss generalizing prev with
    | nil =>
        intro kb _ _ hprev _ _
        exact ⟨kb, PosELNDTKBuf.Extends.refl kb, by simpa using hprev, by simp⟩
    | cons s rest ih =>
        intro kb hkb0 hss hprev hprevC hv
        simp only [posNegELNDTStepsValid, Bool.and_eq_true] at hv
        have hsP : s ∈ P.steps := hss s List.mem_cons_self
        have hwfS' := hwf_trS s hsP
        have hSsz' := htrS_sz s hsP
        have hv1 := hv.1
        simp only [PosNegELNDTStep.isValid, Bool.and_eq_true] at hv1
        have hv2 := hv1.2
        have hstep : ∃ (kb1 : PosELNDTKBuf n env p tHat) (jS : Nat),
            kb.Extends kb1 ∧ kb1.seqAt jS = some (trS s.sequent) ∧
            kb1.size ≤ kb.size + 6 * s.sequent.size ENDTForm.size := by
          cases s with
          | axId l S =>
              dsimp only [PosNegELNDTStep.sequent] at hwfS' hSsz' ⊢
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hv2
              rcases l with ⟨v, (_ | _)⟩
              · -- Negative literal `p̄_v ⊢ p̄_v` → `t^{p̂_v}_k ⊢ t^{p̂_v}_k` via `Prop 3.20` (`kb0`)!
                have hvMem : v ∈ p := by
                  obtain ⟨hAc, _⟩ := hStepsC _ hsP
                  exact hAc (.atom (negVarLit v)) hv2.1
                obtain ⟨iExt, hiExt⟩ := hkb0Ext (tHat v) (htHatLt v hvMem)
                have hiExt' := hkb0 _ _ hiExt
                have hvS : (PosELNDTStep.struct iExt (trS S)).isValid env
                    (kb.steps.map PosELNDTKStep.sequent) = true := by
                  dsimp only [PosELNDTKBuf.seqAt] at hiExt'
                  simp only [PosELNDTStep.isValid, PosELNDTStep.sequent, hwfS', hiExt',
                    Bool.and_eq_true, listSubBool_eq_true_iff]
                  refine ⟨trivial, fun X hX => ?_, fun Y hY => ?_⟩
                  · obtain rfl := List.mem_singleton.mp hX
                    exact List.mem_map_of_mem (f := tr) hv2.1
                  · obtain rfl := List.mem_singleton.mp hY
                    exact List.mem_map_of_mem (f := tr) hv2.2
                obtain ⟨kb1, idx, he, hs, hz⟩ := posKBuf_push_base kb _ hvS
                exact ⟨kb1, idx, he, hs, by dsimp only [PosELNDTStep.sequent] at hz; omega⟩
              · have hvS : (PosELNDTStep.axId v (trS S)).isValid env
                    (kb.steps.map PosELNDTKStep.sequent) = true := by
                  simp only [PosELNDTStep.isValid, PosELNDTStep.sequent, hwfS', Bool.and_eq_true,
                    decide_eq_true_eq]
                  exact ⟨trivial, List.mem_map_of_mem (f := tr) hv2.1,
                    List.mem_map_of_mem (f := tr) hv2.2⟩
                obtain ⟨kb1, idx, he, hs, hz⟩ := posKBuf_push_base kb _ hvS
                exact ⟨kb1, idx, he, hs, by dsimp only [PosELNDTStep.sequent] at hz; omega⟩
          | axContra v S =>
              dsimp only [PosNegELNDTStep.sequent] at hwfS' hSsz' ⊢
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hv2
              have hvMem : v ∈ p := by
                obtain ⟨hAc, _⟩ := hStepsC _ hsP
                exact hAc (.atom (negVarLit v)) hv2.2
              have hvS : (PosELNDTKStep.tL v (trS S)).isValid env p tHat
                  (kb.steps.map PosELNDTKStep.sequent) = true := by
                simp only [PosELNDTKStep.isValid, hwfS', Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨⟨⟨trivial, hvMem⟩, List.mem_map_of_mem (f := tr) hv2.1⟩,
                  List.mem_map_of_mem (f := tr) hv2.2⟩
              exact ⟨kb.push _ hvS, kb.steps.length, kb.push_extends _ hvS, kb.push_new _ hvS,
                by rw [kb.push_size _ hvS]; dsimp only [PosELNDTKStep.sequent]; omega⟩
          | axEM v S =>
              dsimp only [PosNegELNDTStep.sequent] at hwfS' hSsz' ⊢
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hv2
              have hvMem : v ∈ p := by
                obtain ⟨_, hBc⟩ := hStepsC _ hsP
                exact hBc (.atom (negVarLit v)) hv2.2
              have hvS : (PosELNDTKStep.tR v (trS S)).isValid env p tHat
                  (kb.steps.map PosELNDTKStep.sequent) = true := by
                simp only [PosELNDTKStep.isValid, hwfS', Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨⟨⟨trivial, hvMem⟩, List.mem_map_of_mem (f := tr) hv2.1⟩,
                  List.mem_map_of_mem (f := tr) hv2.2⟩
              exact ⟨kb.push _ hvS, kb.steps.length, kb.push_extends _ hvS, kb.push_new _ hvS,
                by rw [kb.push_size _ hvS]; dsimp only [PosELNDTKStep.sequent]; omega⟩
          | axFalse S =>
              dsimp only [PosNegELNDTStep.sequent] at hwfS' hSsz' ⊢
              simp only [decide_eq_true_eq] at hv2
              have hvS : (PosELNDTStep.axFalse (trS S)).isValid env
                  (kb.steps.map PosELNDTKStep.sequent) = true := by
                simp only [PosELNDTStep.isValid, PosELNDTStep.sequent, hwfS', Bool.and_eq_true,
                  decide_eq_true_eq]
                exact ⟨trivial, List.mem_map_of_mem (f := tr) hv2⟩
              obtain ⟨kb1, idx, he, hs, hz⟩ := posKBuf_push_base kb _ hvS
              exact ⟨kb1, idx, he, hs, by dsimp only [PosELNDTStep.sequent] at hz; omega⟩
          | axTrue S =>
              dsimp only [PosNegELNDTStep.sequent] at hwfS' hSsz' ⊢
              simp only [decide_eq_true_eq] at hv2
              have hvS : (PosELNDTStep.axTrue (trS S)).isValid env
                  (kb.steps.map PosELNDTKStep.sequent) = true := by
                simp only [PosELNDTStep.isValid, PosELNDTStep.sequent, hwfS', Bool.and_eq_true,
                  decide_eq_true_eq]
                exact ⟨trivial, List.mem_map_of_mem (f := tr) hv2⟩
              obtain ⟨kb1, idx, he, hs, hz⟩ := posKBuf_push_base kb _ hvS
              exact ⟨kb1, idx, he, hs, by dsimp only [PosELNDTStep.sequent] at hz; omega⟩
          | struct i S =>
              dsimp only [PosNegELNDTStep.sequent] at hwfS' hSsz' ⊢
              cases h1 : prev[i]? with | none => simp [h1] at hv2 | some S₁ =>
              simp only [h1, Bool.and_eq_true, listSubBool_eq_true_iff] at hv2
              obtain ⟨j1, hj1⟩ := hprev i S₁ h1
              have hvS : (PosELNDTStep.struct j1 (trS S)).isValid env
                  (kb.steps.map PosELNDTKStep.sequent) = true := by
                dsimp only [PosELNDTKBuf.seqAt] at hj1
                simp only [PosELNDTStep.isValid, PosELNDTStep.sequent, hwfS', hj1,
                  Bool.and_eq_true, listSubBool_eq_true_iff]
                refine ⟨trivial, fun X hX => ?_, fun Y hY => ?_⟩
                · obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX; exact List.mem_map_of_mem (hv2.1 U hU)
                · obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hY; exact List.mem_map_of_mem (hv2.2 V hV)
              obtain ⟨kb1, idx, he, hs, hz⟩ := posKBuf_push_base kb _ hvS
              exact ⟨kb1, idx, he, hs, by dsimp only [PosELNDTStep.sequent] at hz; omega⟩
          | cut i₁ i₂ A S =>
              dsimp only [PosNegELNDTStep.sequent] at hwfS' hSsz' ⊢
              simp only [Bool.and_eq_true] at hv2
              cases h1 : prev[i₁]? with | none => simp [h1] at hv2 | some S₁ =>
              cases h2 : prev[i₂]? with | none => simp [h1, h2] at hv2 | some S₂ =>
              simp only [h1, h2, Bool.and_eq_true, listSubBool_eq_true_iff] at hv2
              obtain ⟨j1, hj1⟩ := hprev i₁ S₁ h1
              obtain ⟨j2, hj2⟩ := hprev i₂ S₂ h2
              by_cases hmem : A ∈ S₁.suc
              · have hAC := hprevC i₁ S₁ h1 A hmem
                have hAke := extVarsLt_transFormK_of_compiled hextLt htHatLt
                  (fun _ _ _ _ hi => hTD.idx_lt hi) A hAC
                have hvS : (PosELNDTStep.cut j1 j2 (tr A) (trS S)).isValid env
                    (kb.steps.map PosELNDTKStep.sequent) = true := by
                  dsimp only [PosELNDTKBuf.seqAt] at hj1 hj2
                  simp only [PosELNDTStep.isValid, PosELNDTStep.sequent, hwfS',
                    hj1, hj2, Bool.and_eq_true, listSubBool_eq_true_iff]
                  refine ⟨trivial, ⟨isPosENDT_transFormK _ _ _ A, hAke⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
                  · intro X hX; obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX
                    exact List.mem_map_of_mem (hv2.2.1.1.1 U hU)
                  · intro Y hY; obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hY
                    rcases List.mem_cons.mp (hv2.2.1.1.2 V hV) with rfl | hVs
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hVs)
                  · intro X hX; obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX
                    rcases List.mem_cons.mp (hv2.2.1.2 U hU) with rfl | hUa
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hUa)
                  · intro Y hY; obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hY
                    exact List.mem_map_of_mem (hv2.2.2 V hV)
                obtain ⟨kb1, idx, he, hs, hz⟩ := posKBuf_push_base kb _ hvS
                exact ⟨kb1, idx, he, hs, by dsimp only [PosELNDTStep.sequent] at hz; omega⟩
              · have hvS : (PosELNDTStep.struct j1 (trS S)).isValid env
                    (kb.steps.map PosELNDTKStep.sequent) = true := by
                  dsimp only [PosELNDTKBuf.seqAt] at hj1
                  simp only [PosELNDTStep.isValid, PosELNDTStep.sequent, hwfS', hj1,
                    Bool.and_eq_true, listSubBool_eq_true_iff]
                  refine ⟨trivial, fun X hX => ?_, fun Y hY => ?_⟩
                  · obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX
                    exact List.mem_map_of_mem (hv2.2.1.1.1 U hU)
                  · obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hY
                    rcases List.mem_cons.mp (hv2.2.1.1.2 V hV) with rfl | hVs
                    · exact absurd hV hmem
                    · exact List.mem_map_of_mem hVs
                obtain ⟨kb1, idx, he, hs, hz⟩ := posKBuf_push_base kb _ hvS
                exact ⟨kb1, idx, he, hs, by dsimp only [PosELNDTStep.sequent] at hz; omega⟩
          | pdecL i₁ i₂ A B l S =>
              dsimp only [PosNegELNDTStep.sequent] at hwfS' hSsz' ⊢
              cases h1 : prev[i₁]? with | none => simp [h1] at hv2 | some S₁ =>
              cases h2 : prev[i₂]? with | none => simp [h1, h2] at hv2 | some S₂ =>
              simp only [h1, h2, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv2
              obtain ⟨j1, hj1⟩ := hprev i₁ S₁ h1
              obtain ⟨j2, hj2⟩ := hprev i₂ S₂ h2
              rcases l with ⟨v, (_ | _)⟩
              · obtain ⟨iD, jp1, jp2, _, _, hiD, hp1, hp2, _, _⟩ :=
                  hkb0_68 _ hsP i₁ i₂ A B v S (Or.inl ⟨rfl, hv2.1.1.1.1⟩)
                obtain ⟨hAc, _⟩ := hStepsC _ hsP
                obtain ⟨_, hvMem, hAC, hBC, _, _⟩ := hAc _ hv2.1.1.1.1
                have hAke := extVarsLt_transFormK_of_compiled hextLt htHatLt
                  (fun _ _ _ _ hi => hTD.idx_lt hi) A hAC
                have hBke := extVarsLt_transFormK_of_compiled hextLt htHatLt
                  (fun _ _ _ _ hi => hTD.idx_lt hi) B hBC
                have hmemD : .ext iD ∈ (trS S).ant := by
                  have hm := List.mem_map_of_mem (f := tr) hv2.1.1.1.1
                  simpa [trS, seqTransK, tr, transFormK, pdecLitForm, negVarLit, hiD] using hm
                obtain ⟨kb1, idx, he, hs, hz⟩ := posKBuf_sim_neg_pdecL kb (tr A) (tr B) v iD
                  hj1 hj2 (hkb0 _ _ hp1) (hkb0 _ _ hp2)
                  (isPosENDT_transFormK _ _ _ A) (isPosENDT_transFormK _ _ _ B)
                  hAke hBke (htHatLt v hvMem) hwfS' hmemD
                  (fun X hX => by
                    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX
                    rcases List.mem_cons.mp (hv2.1.1.1.2 U hU) with rfl | hUa
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hUa))
                  (fun Y hY => by
                    obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hY
                    exact List.mem_map_of_mem (hv2.1.1.2 V hV))
                  (fun X hX => by
                    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX
                    rcases List.mem_cons.mp (hv2.1.2 U hU) with rfl | hU'
                    · exact List.mem_cons_self
                    · rcases List.mem_cons.mp hU' with rfl | hUa
                      · exact List.mem_cons_of_mem _ List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_map_of_mem hUa)))
                  (fun Y hY => by
                    obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hY
                    exact List.mem_map_of_mem (hv2.2 V hV))
                have hAsz_le : (tr A).size ≤ S.size ENDTForm.size := by
                  have hwfP := hv1.1
                  simp only [PosNegELNDTStep.sequent, posNegSeqWF, BDKSeq.allForm,
                    Bool.and_eq_true, List.all_eq_true] at hwfP
                  have hP := hwfP.1.1 _ hv2.1.1.1.1
                  simp only [pdecLitForm, isPosNegENDT, Bool.and_eq_true] at hP
                  have h1 : (tr A).size ≤ A.size := size_transFormK_le extMap tHat tdRoot A hP.1.2
                  have h2 := List.le_sum_of_mem
                    (List.mem_map_of_mem (f := ENDTForm.size) hv2.1.1.1.1)
                  simp only [BDKSeq.size, pdecLitForm, ENDTForm.size] at h2 ⊢; omega
                have hSpos : 1 ≤ S.size ENDTForm.size := by dsimp only [BDKSeq.size]; omega
                exact ⟨kb1, idx, he, hs, by omega⟩
              · have hvS : (PosELNDTStep.pdecL j1 j2 (tr A) (tr B) v (trS S)).isValid env
                    (kb.steps.map PosELNDTKStep.sequent) = true := by
                  dsimp only [PosELNDTKBuf.seqAt] at hj1 hj2
                  simp only [PosELNDTStep.isValid, PosELNDTStep.sequent, hwfS', hj1, hj2,
                    Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff]
                  refine ⟨trivial, ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
                  · exact List.mem_map_of_mem (f := tr) hv2.1.1.1.1
                  · intro X hX; obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX
                    rcases List.mem_cons.mp (hv2.1.1.1.2 U hU) with rfl | hUa
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hUa)
                  · intro Y hY; obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hY
                    exact List.mem_map_of_mem (hv2.1.1.2 V hV)
                  · intro X hX; obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX
                    rcases List.mem_cons.mp (hv2.1.2 U hU) with rfl | hU'
                    · exact List.mem_cons_self
                    · rcases List.mem_cons.mp hU' with rfl | hUa
                      · exact List.mem_cons_of_mem _ List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_map_of_mem hUa))
                  · intro Y hY; obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hY
                    exact List.mem_map_of_mem (hv2.2 V hV)
                obtain ⟨kb1, idx, he, hs, hz⟩ := posKBuf_push_base kb _ hvS
                exact ⟨kb1, idx, he, hs, by dsimp only [PosELNDTStep.sequent] at hz; omega⟩
          | pdecR i₁ i₂ A B l S =>
              dsimp only [PosNegELNDTStep.sequent] at hwfS' hSsz' ⊢
              cases h1 : prev[i₁]? with | none => simp [h1] at hv2 | some S₁ =>
              cases h2 : prev[i₂]? with | none => simp [h1, h2] at hv2 | some S₂ =>
              simp only [h1, h2, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv2
              obtain ⟨j1, hj1⟩ := hprev i₁ S₁ h1
              obtain ⟨j2, hj2⟩ := hprev i₂ S₂ h2
              rcases l with ⟨v, (_ | _)⟩
              · obtain ⟨iD, _, _, jp3, jp4, hiD, _, _, hp3, hp4⟩ :=
                  hkb0_68 _ hsP i₁ i₂ A B v S (Or.inr ⟨rfl, hv2.1.1.1.1⟩)
                obtain ⟨_, hBc⟩ := hStepsC _ hsP
                obtain ⟨_, hvMem, hAC, hBC, _, _⟩ := hBc _ hv2.1.1.1.1
                have hAke := extVarsLt_transFormK_of_compiled hextLt htHatLt
                  (fun _ _ _ _ hi => hTD.idx_lt hi) A hAC
                have hBke := extVarsLt_transFormK_of_compiled hextLt htHatLt
                  (fun _ _ _ _ hi => hTD.idx_lt hi) B hBC
                have hmemD : .ext iD ∈ (trS S).suc := by
                  have hm := List.mem_map_of_mem (f := tr) hv2.1.1.1.1
                  simpa [trS, seqTransK, tr, transFormK, pdecLitForm, negVarLit, hiD] using hm
                obtain ⟨kb1, idx, he, hs, hz⟩ := posKBuf_sim_neg_pdecR kb (tr A) (tr B) v iD
                  hj1 hj2 (hkb0 _ _ hp3) (hkb0 _ _ hp4)
                  (isPosENDT_transFormK _ _ _ A) (isPosENDT_transFormK _ _ _ B)
                  hAke hBke (htHatLt v hvMem) hwfS' hmemD
                  (fun X hX => by
                    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX
                    exact List.mem_map_of_mem (hv2.1.1.1.2 U hU))
                  (fun Y hY => by
                    obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hY
                    rcases List.mem_cons.mp (hv2.1.1.2 V hV) with rfl | hV'
                    · exact List.mem_cons_self
                    · rcases List.mem_cons.mp hV' with rfl | hVs
                      · exact List.mem_cons_of_mem _ List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_map_of_mem hVs)))
                  (fun X hX => by
                    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX
                    exact List.mem_map_of_mem (hv2.1.2 U hU))
                  (fun Y hY => by
                    obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hY
                    rcases List.mem_cons.mp (hv2.2 V hV) with rfl | hV'
                    · exact List.mem_cons_self
                    · rcases List.mem_cons.mp hV' with rfl | hVs
                      · exact List.mem_cons_of_mem _ List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_map_of_mem hVs)))
                have hAsz_le : (tr A).size ≤ S.size ENDTForm.size := by
                  have hwfP := hv1.1
                  simp only [PosNegELNDTStep.sequent, posNegSeqWF, BDKSeq.allForm,
                    Bool.and_eq_true, List.all_eq_true] at hwfP
                  have hP := hwfP.1.2 _ hv2.1.1.1.1
                  simp only [pdecLitForm, isPosNegENDT, Bool.and_eq_true] at hP
                  have h1 : (tr A).size ≤ A.size := size_transFormK_le extMap tHat tdRoot A hP.1.2
                  have h2 := List.le_sum_of_mem
                    (List.mem_map_of_mem (f := ENDTForm.size) hv2.1.1.1.1)
                  simp only [BDKSeq.size, pdecLitForm, ENDTForm.size] at h2 ⊢; omega
                have hSpos : 1 ≤ S.size ENDTForm.size := by dsimp only [BDKSeq.size]; omega
                exact ⟨kb1, idx, he, hs, by omega⟩
              · have hvS : (PosELNDTStep.pdecR j1 j2 (tr A) (tr B) v (trS S)).isValid env
                    (kb.steps.map PosELNDTKStep.sequent) = true := by
                  dsimp only [PosELNDTKBuf.seqAt] at hj1 hj2
                  simp only [PosELNDTStep.isValid, PosELNDTStep.sequent, hwfS', hj1, hj2,
                    Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff]
                  refine ⟨trivial, ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
                  · exact List.mem_map_of_mem (f := tr) hv2.1.1.1.1
                  · intro X hX; obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX
                    exact List.mem_map_of_mem (hv2.1.1.1.2 U hU)
                  · intro Y hY; obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hY
                    rcases List.mem_cons.mp (hv2.1.1.2 V hV) with rfl | hV'
                    · exact List.mem_cons_self
                    · rcases List.mem_cons.mp hV' with rfl | hVs
                      · exact List.mem_cons_of_mem _ List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_map_of_mem hVs))
                  · intro X hX; obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX
                    exact List.mem_map_of_mem (hv2.1.2 U hU)
                  · intro Y hY; obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hY
                    rcases List.mem_cons.mp (hv2.2 V hV) with rfl | hV'
                    · exact List.mem_cons_self
                    · rcases List.mem_cons.mp hV' with rfl | hVs
                      · exact List.mem_cons_of_mem _ List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_map_of_mem hVs))
                obtain ⟨kb1, idx, he, hs, hz⟩ := posKBuf_push_base kb _ hvS
                exact ⟨kb1, idx, he, hs, by dsimp only [PosELNDTStep.sequent] at hz; omega⟩
          | orL i₁ i₂ A B S =>
              dsimp only [PosNegELNDTStep.sequent] at hwfS' hSsz' ⊢
              cases h1 : prev[i₁]? with | none => simp [h1] at hv2 | some S₁ =>
              cases h2 : prev[i₂]? with | none => simp [h1, h2] at hv2 | some S₂ =>
              simp only [h1, h2, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv2
              obtain ⟨j1, hj1⟩ := hprev i₁ S₁ h1
              obtain ⟨j2, hj2⟩ := hprev i₂ S₂ h2
              have hvS : (PosELNDTStep.orL j1 j2 (tr A) (tr B) (trS S)).isValid env
                  (kb.steps.map PosELNDTKStep.sequent) = true := by
                dsimp only [PosELNDTKBuf.seqAt] at hj1 hj2
                simp only [PosELNDTStep.isValid, PosELNDTStep.sequent, hwfS', hj1, hj2,
                  Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff]
                refine ⟨trivial, ⟨⟨⟨⟨List.mem_map_of_mem (f := tr) hv2.1.1.1.1, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
                · intro X hX; obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX
                  rcases List.mem_cons.mp (hv2.1.1.1.2 U hU) with rfl | hUa
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hUa)
                · intro Y hY; obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hY
                  exact List.mem_map_of_mem (hv2.1.1.2 V hV)
                · intro X hX; obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX
                  rcases List.mem_cons.mp (hv2.1.2 U hU) with rfl | hUa
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hUa)
                · intro Y hY; obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hY
                  exact List.mem_map_of_mem (hv2.2 V hV)
              obtain ⟨kb1, idx, he, hs, hz⟩ := posKBuf_push_base kb _ hvS
              exact ⟨kb1, idx, he, hs, by dsimp only [PosELNDTStep.sequent] at hz; omega⟩
          | orR i A B S =>
              dsimp only [PosNegELNDTStep.sequent] at hwfS' hSsz' ⊢
              cases h1 : prev[i]? with | none => simp [h1] at hv2 | some S₁ =>
              simp only [h1, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv2
              obtain ⟨j1, hj1⟩ := hprev i S₁ h1
              have hvS : (PosELNDTStep.orR j1 (tr A) (tr B) (trS S)).isValid env
                  (kb.steps.map PosELNDTKStep.sequent) = true := by
                dsimp only [PosELNDTKBuf.seqAt] at hj1
                simp only [PosELNDTStep.isValid, PosELNDTStep.sequent, hwfS', hj1,
                  Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff]
                refine ⟨trivial, ⟨⟨List.mem_map_of_mem (f := tr) hv2.1.1, ?_⟩, ?_⟩⟩
                · intro X hX; obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX
                  exact List.mem_map_of_mem (hv2.1.2 U hU)
                · intro Y hY; obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hY
                  rcases List.mem_cons.mp (hv2.2 V hV) with rfl | hV'
                  · exact List.mem_cons_self
                  · rcases List.mem_cons.mp hV' with rfl | hVs
                    · exact List.mem_cons_of_mem _ List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_map_of_mem hVs))
              obtain ⟨kb1, idx, he, hs, hz⟩ := posKBuf_push_base kb _ hvS
              exact ⟨kb1, idx, he, hs, by dsimp only [PosELNDTStep.sequent] at hz; omega⟩
          | extL j i S =>
              dsimp only [PosNegELNDTStep.sequent] at hwfS' hSsz' ⊢
              cases h1 : prev[j]? with | none => simp [h1] at hv2 | some S₁ =>
              cases hd : P.env.env.defs[i]? with | none => simp [h1, hd] at hv2 | some D =>
              simp only [h1, hd, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv2
              obtain ⟨j1, hj1⟩ := hprev j S₁ h1
              have hd' := hDefs i D hd
              have hvS : (PosELNDTStep.extL j1 (extMap i) (trS S)).isValid env
                  (kb.steps.map PosELNDTKStep.sequent) = true := by
                dsimp only [PosELNDTKBuf.seqAt] at hj1
                simp only [PosELNDTStep.isValid, PosELNDTStep.sequent, hwfS', hj1, hd',
                  Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff]
                refine ⟨trivial, ⟨⟨List.mem_map_of_mem (f := tr) hv2.1.1, ?_⟩, ?_⟩⟩
                · intro X hX; obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX
                  rcases List.mem_cons.mp (hv2.1.2 U hU) with rfl | hUa
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hUa)
                · intro Y hY; obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hY
                  exact List.mem_map_of_mem (hv2.2 V hV)
              obtain ⟨kb1, idx, he, hs, hz⟩ := posKBuf_push_base kb _ hvS
              exact ⟨kb1, idx, he, hs, by dsimp only [PosELNDTStep.sequent] at hz; omega⟩
          | extR j i S =>
              dsimp only [PosNegELNDTStep.sequent] at hwfS' hSsz' ⊢
              cases h1 : prev[j]? with | none => simp [h1] at hv2 | some S₁ =>
              cases hd : P.env.env.defs[i]? with | none => simp [h1, hd] at hv2 | some D =>
              simp only [h1, hd, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv2
              obtain ⟨j1, hj1⟩ := hprev j S₁ h1
              have hd' := hDefs i D hd
              have hvS : (PosELNDTStep.extR j1 (extMap i) (trS S)).isValid env
                  (kb.steps.map PosELNDTKStep.sequent) = true := by
                dsimp only [PosELNDTKBuf.seqAt] at hj1
                simp only [PosELNDTStep.isValid, PosELNDTStep.sequent, hwfS', hj1, hd',
                  Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff]
                refine ⟨trivial, ⟨⟨List.mem_map_of_mem (f := tr) hv2.1.1, ?_⟩, ?_⟩⟩
                · intro X hX; obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hX
                  exact List.mem_map_of_mem (hv2.1.2 U hU)
                · intro Y hY; obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hY
                  rcases List.mem_cons.mp (hv2.2 V hV) with rfl | hVs
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hVs)
              obtain ⟨kb1, idx, he, hs, hz⟩ := posKBuf_push_base kb _ hvS
              exact ⟨kb1, idx, he, hs, by dsimp only [PosELNDTStep.sequent] at hz; omega⟩
        obtain ⟨kb1, jS, h1e, h1s, h1z⟩ := hstep
        have hprev1 : ∀ (j : Nat) S, getElem? (prev ++ [s.sequent]) j = some S →
            ∃ idx, kb1.seqAt idx = some (trS S) := by
          intro j S hj
          by_cases hlt : j < prev.length
          · rw [List.getElem?_append_left hlt] at hj
            obtain ⟨idx, hidx⟩ := hprev j S hj; exact ⟨idx, h1e _ _ hidx⟩
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hj
            cases hk : j - prev.length with
            | zero => simp [hk] at hj; subst hj; exact ⟨jS, h1s⟩
            | succ _ => simp [hk] at hj
        have hprevC1 : ∀ (j : Nat) S, getElem? (prev ++ [s.sequent]) j = some S →
            ∀ A ∈ S.suc, CompiledForm p P.env.env.defs.length extMap tHat tdRoot A := by
          intro j S hj A hA
          by_cases hlt : j < prev.length
          · rw [List.getElem?_append_left hlt] at hj; exact hprevC j S hj A hA
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hj
            cases hk : j - prev.length with
            | zero => simp [hk] at hj; subst hj; exact (hStepsC s hsP).2 A hA
            | succ _ => simp [hk] at hj
        obtain ⟨kb2, h2e, h2p, h2z⟩ := ih (prev ++ [s.sequent]) kb1 (hkb0.trans h1e)
          (fun t ht => hss t (List.mem_cons_of_mem _ ht)) hprev1 hprevC1 hv.2
        refine ⟨kb2, h1e.trans h2e, by simpa [List.append_assoc] using h2p, ?_⟩
        simp only [List.map_cons, List.sum_cons]; omega
  obtain ⟨kb1, _, h1p, h1z⟩ := hwalk [] P.steps kb0 (PosELNDTKBuf.Extends.refl kb0)
    (fun _ h => h) (fun _ _ h => by simp at h) (fun _ _ h => by simp at h) P.valid
  have hlast : getElem? ([] ++ P.steps.map PosNegELNDTStep.sequent) (P.steps.length - 1) =
      some goal := by
    have hpos_len : 0 < P.steps.length := List.length_pos_of_ne_nil P.nonempty
    have hlt : P.steps.length - 1 < (P.steps.map PosNegELNDTStep.sequent).length := by simp; omega
    simp only [List.nil_append, List.getElem?_eq_getElem hlt, List.getElem_map]
    rw [← List.getLast_eq_getElem P.nonempty, P.last_eq]
  obtain ⟨idxG, hidxG⟩ := h1p (P.steps.length - 1) goal hlast
  -- Since `goal` is positive and extension-free, `trS goal = goal`!
  simp only [BDKSeq.allForm, Bool.and_eq_true, List.all_eq_true] at hpos hfree
  have htrG : trS goal = goal := by
    have hmap_id : ∀ (f : ENDTForm n → ENDTForm n) (xs : List (ENDTForm n)),
        (∀ x ∈ xs, f x = x) → xs.map f = xs := by
      intro f xs hxs; induction xs with
      | nil => rfl
      | cons x rest ihr =>
          simp [hxs x List.mem_cons_self, ihr (fun y hy => hxs y (List.mem_cons_of_mem _ hy))]
    cases goal with
    | mk ant suc =>
        simp only [trS, seqTransK, BDKSeq.mk.injEq]
        exact ⟨hmap_id _ ant (fun A hA =>
            transFormK_eq_self_of_posFree extMap tHat tdRoot A (hpos.1 A hA) (hfree.1 A hA)),
          hmap_id _ suc (fun B hB =>
            transFormK_eq_self_of_posFree extMap tHat tdRoot B (hpos.2 B hB) (hfree.2 B hB))⟩
  rw [htrG] at hidxG
  have hwfG : posSeqWF env goal = true := by
    apply posSeqWF_mk
    · intro A hA; exact hpos.1 A hA
    · intro B hB; exact hpos.2 B hB
    · intro A hA; exact A.extVarsLt_mono (Nat.zero_le env.env.defs.length) (hfree.1 A hA)
    · intro B hB; exact B.extVarsLt_mono (Nat.zero_le env.env.defs.length) (hfree.2 B hB)
  refine ⟨kb1.toProof hidxG hwfG, rfl, ?_⟩
  rw [kb1.toProof_stepsSize hidxG hwfG]
  have hkb0_sz : kb0.size = bPre.size := posKBuf_of_posBuf_size p tHat bPre
  have hStepsLe : (P.steps.map (fun s => s.sequent.size ENDTForm.size)).sum ≤ P.size := by
    dsimp only [PosNegELNDTProof.size]; omega
  have hGoalLe : goal.size ENDTForm.size ≤ P.size := by
    have hmem : P.steps.getLast P.nonempty ∈ P.steps := List.getLast_mem P.nonempty
    have h := List.le_sum_of_mem
      (List.mem_map_of_mem (f := fun s : PosNegELNDTStep n => s.sequent.size ENDTForm.size) hmem)
    rw [P.last_eq] at h; dsimp only [PosNegELNDTProof.size]; omega
  have hmul : 210 * (P.size + 1) ^ 2 *
      (P.steps.map (fun s => s.sequent.size ENDTForm.size)).sum ≤ 210 * (P.size + 1) ^ 3 := by
    have h1 := Nat.mul_le_mul_left (210 * (P.size + 1) ^ 2)
      (Nat.le_trans hStepsLe (Nat.le_add_right P.size 1))
    have h2 : 210 * (P.size + 1) ^ 2 * (P.size + 1) = 210 * (P.size + 1) ^ 3 := by ring
    omega
  have hlin : P.size ≤ (P.size + 1) ^ 3 := by
    have hr : (P.size + 1) ^ 3 = P.size ^ 3 + 3 * P.size ^ 2 + 3 * P.size + 1 := by ring
    omega
  omega

/-! ## Section 2: `Proposition 6.13`, `Lemma 6.14`, & `Theorem 6.1` (`§6.5`) -/

/-- **Proposition 6.13 (Das–Delkos 2025 — Threshold-Variable Elimination, Eqs. 6.12 & 6.13):**
For `v ∈ p` and `0 ≤ k ≤ p.length`, derives BOTH:
- Eq. (6.12): `p_v, t^{p̂_v}_k ⊢ t^p_{k+1}`,
- Eq. (6.13): `t^p_k ⊢ p_v, t^{p̂_v}_k`,
in polynomial size `≤ 5000 * (p.length + 1) ^ 2`. -/
theorem posBuf_prop613 {n : Nat} {env : PosENDTExtEnv n} (ht : HasThresh n env)
    (b : PosELNDTBuf n env) (hExt : HasAllExtIds b) (p : List (Fin n)) (v : Fin n)
    (hv : v ∈ p) (k : Nat) (hk : k ≤ p.length)
    (hcov : ∀ l ∈ simThreshLists p, ∀ j : Int, -(p.length : Int) - 2 ≤ j →
      j ≤ (p.length : Int) + 2 → ∃ i, ht.idx l j = some i)
    {iPk iPk1 iHat : Nat}
    (hPk : ht.idx p (k : Int) = some iPk)
    (hPk1 : ht.idx p ((k + 1 : Nat) : Int) = some iPk1)
    (hHat : ht.idx (pHat p v) (k : Int) = some iHat) :
    ∃ (b' : PosELNDTBuf n env) (j612 j613 : Nat),
      b.Extends b' ∧
      b'.seqAt j612 = some ⟨[.atom (posLit v), .ext iHat], [.ext iPk1]⟩ ∧
      b'.seqAt j613 = some ⟨[.ext iPk], [.atom (posLit v), .ext iHat]⟩ ∧
      b'.size ≤ b.size + 5000 * (p.length + 1) ^ 2 := by
  obtain ⟨pre, suf, _, heq, hphat, hv1Mem, hhatMem, hconsMem, hpullMem⟩ :=
    (simThreshLists_spec p).2.2.2 v hv
  obtain ⟨iV1, hV1⟩ := hcov [v] hv1Mem 1 (by omega) (by omega)
  obtain ⟨iCk1, hCk1⟩ := hcov (v :: (pre ++ suf)) hconsMem ((k + 1 : Nat) : Int) (by omega) (by omega)
  obtain ⟨iCk, hCk⟩ := hcov (v :: (pre ++ suf)) hconsMem (k : Int) (by omega) (by omega)
  -- `Eq. 5.1`: `p_v ↔ t^{[v]}_1`
  obtain ⟨b1, jV_fwd, jV_bwd, h1e, hVf, hVb, h1z⟩ := posBuf_eq51 ht b v hV1
  -- `Lemma 5.4(1)` on `[v]` and `pre ++ suf` at `(1, k)`: `t^{[v]}_1, t^{p̂_v}_k ⊢ t^{v :: p̂_v}_{k+1}`
  have hHat' : ht.idx (pre ++ suf) (k : Int) = some iHat := by rwa [← hphat]
  have hCk1' : ht.idx ([v] ++ (pre ++ suf)) ((1 + k : Nat) : Int) = some iCk1 := by
    have heq1 : ((1 + k : Nat) : Int) = ((k + 1 : Nat) : Int) := by omega
    simpa [heq1] using hCk1
  obtain ⟨b2, j54_1, h2e, h54_1, h2z⟩ := posBuf_lemma54_1 ht b1 (hExt.of_extends h1e)
    [v] (pre ++ suf) 1 k
    (fun j hj1 hj2 => hcov [v] hv1Mem j (by omega) (by omega))
    (fun j hj1 hj2 => hcov (v :: (pre ++ suf)) hconsMem j (by omega) (by omega))
    hV1 hHat' hCk1'
  -- `Lemma 4.7` at `k + 1`: `t^{v :: p̂_v}_{k+1} ⊢ t^p_{k+1}`
  have hpre_le : pre.length ≤ p.length := by
    rw [heq]; simp only [List.length_append, List.length_cons]; omega
  have hPk1' : ht.idx (pre ++ v :: suf) ((k + 1 : Nat) : Int) = some iPk1 := by rwa [← heq]
  obtain ⟨b3, _, jPull1, h3e, _, hPull1, h3z⟩ := posBuf_lemma47_pull ht b2
    (hExt.of_extends (h1e.trans h2e)) pre suf v ((k + 1 : Nat) : Int)
    (fun l hl off hoff => hcov l (hpullMem l hl) _ (by omega) (by omega)) hPk1' hCk1
  -- Two cuts for Eq. (6.12): `p_v, t^{p̂_v}_k ⊢ t^p_{k+1}`
  have hwf12a : posSeqWF env ⟨[.atom (posLit v), .ext iHat], [.ext iCk1]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, posLit, ht.idx_lt hHat,
      ht.idx_lt hCk1]
  obtain ⟨b4, j12a, h4e, h12a, h4z⟩ := posBuf_push_cut b3 (.ext iV1)
    ⟨[.atom (posLit v), .ext iHat], [.ext iCk1]⟩ ((h2e.trans h3e) _ _ hVf) (h3e _ _ h54_1)
    rfl (by simp [ENDTForm.extVarsLt, ht.idx_lt hV1]) hwf12a
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
    (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hX'
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (fun _ h => h)
  have hwf612 : posSeqWF env ⟨[.atom (posLit v), .ext iHat], [.ext iPk1]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, posLit, ht.idx_lt hHat,
      ht.idx_lt hPk1]
  obtain ⟨b5, j612, h5e, h612, h5z⟩ := posBuf_push_cut b4 (.ext iCk1)
    ⟨[.atom (posLit v), .ext iHat], [.ext iPk1]⟩ h12a (h4e _ _ hPull1)
    rfl (by simp [ENDTForm.extVarsLt, ht.idx_lt hCk1]) hwf612
    (fun _ h => h)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun _ h => h)
  -- `Lemma 4.7` at `k`: `t^p_k ⊢ t^{v :: p̂_v}_k`
  have h05 : b.Extends b5 := h1e.trans (h2e.trans (h3e.trans (h4e.trans h5e)))
  have hPk' : ht.idx (pre ++ v :: suf) (k : Int) = some iPk := by rwa [← heq]
  obtain ⟨b6, jPull0, _, h6e, hPull0, _, h6z⟩ := posBuf_lemma47_pull ht b5 (hExt.of_extends h05)
    pre suf v (k : Int) (fun l hl off hoff => hcov l (hpullMem l hl) _ (by omega) (by omega))
    hPk' hCk
  -- `Lemma 5.4(2)` on `[v]` and `pre ++ suf` at `(0, k)`: `t^{v :: p̂_v}_k ⊢ t^{[v]}_1, t^{p̂_v}_k`
  have hCk' : ht.idx ([v] ++ (pre ++ suf)) ((0 + k : Nat) : Int) = some iCk := by simpa using hCk
  obtain ⟨b7, j54_2, h7e, h54_2, h7z⟩ := posBuf_lemma54_2 ht b6
    (hExt.of_extends (h05.trans h6e)) [v] (pre ++ suf) 0 k
    (fun j hj => hcov (pre ++ suf) hhatMem (j : Int) (by omega) (by omega))
    hCk' (by simpa using hV1) hHat'
  -- Two cuts for Eq. (6.13): `t^p_k ⊢ p_v, t^{p̂_v}_k`
  have hwf13a : posSeqWF env ⟨[.ext iPk], [.ext iV1, .ext iHat]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, ht.idx_lt hPk,
      ht.idx_lt hV1, ht.idx_lt hHat]
  obtain ⟨b8, j13a, h8e, h13a, h8z⟩ := posBuf_push_cut b7 (.ext iCk)
    ⟨[.ext iPk], [.ext iV1, .ext iHat]⟩ (h7e _ _ hPull0) h54_2
    rfl (by simp [ENDTForm.extVarsLt, ht.idx_lt hCk]) hwf13a
    (fun _ h => h)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun _ h => h)
  have hwf613 : posSeqWF env ⟨[.ext iPk], [.atom (posLit v), .ext iHat]⟩ = true := by
    simp [posSeqWF, BDKSeq.allForm, isPosENDT, ENDTForm.extVarsLt, posLit, ht.idx_lt hPk,
      ht.idx_lt hHat]
  have h18 : b1.Extends b8 :=
    h2e.trans (h3e.trans (h4e.trans (h5e.trans (h6e.trans (h7e.trans h8e)))))
  obtain ⟨b9, j613, h9e, h613, h9z⟩ := posBuf_push_cut b8 (.ext iV1)
    ⟨[.ext iPk], [.atom (posLit v), .ext iHat]⟩ h13a (h18 _ _ hVb)
    rfl (by simp [ENDTForm.extVarsLt, ht.idx_lt hV1]) hwf613
    (fun _ h => h)
    (fun Y hY => by
      rcases List.mem_cons.mp hY with rfl | hY'
      · exact List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp hY'
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
  refine ⟨b9, j612, j613, h05.trans (h6e.trans (h7e.trans (h8e.trans h9e))),
    (h6e.trans (h7e.trans (h8e.trans h9e))) _ _ h612, h613, ?_⟩
  have hlen_hat : (pre ++ suf).length + 1 = p.length := by rw [heq]; simp; omega
  have hsq1 : (pre.length + 1) ^ 2 ≤ (p.length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hsq2 : (1 + (pre ++ suf).length + 1) ^ 2 ≤ (p.length + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hmul7 : ((pre ++ suf).length + 1) * (0 + k + 1) ≤ (p.length + 1) ^ 2 := by
    have h1 := Nat.mul_le_mul (show (pre ++ suf).length + 1 ≤ p.length + 1 by omega)
      (show 0 + k + 1 ≤ p.length + 1 by omega)
    have h2 : (p.length + 1) * (p.length + 1) = (p.length + 1) ^ 2 := by ring
    omega
  have h1sq : 1 ≤ (p.length + 1) ^ 2 := by
    have hr : (p.length + 1) ^ 2 = p.length ^ 2 + 2 * p.length + 1 := by ring
    omega
  simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    ENDTForm.size, List.length_singleton] at h2z h4z h5z h7z h8z h9z
  have h7z' : b7.size ≤ b6.size + 160 + 145 * (p.length + 1) ^ 2 := by
    have h90 := Nat.mul_le_mul_left 90 hmul7
    rw [← Nat.mul_assoc] at h90
    omega
  omega

/-- Context-widening operator for `Lemma 6.14`: prepends `t^p_k` to `ant` and `t^p_{k+1}` to `suc`. -/
def widenSeq {n : Nat} (iPk iPk1 : Nat) (S : BDKSeq (ENDTForm n)) : BDKSeq (ENDTForm n) :=
  ⟨.ext iPk :: S.ant, .ext iPk1 :: S.suc⟩

/-- **Lemma 6.14 (Das–Delkos 2025 — Lifting `eLNDT+_k(P)` into `eLNDT+`):**
Given any `PosELNDTKProof p tHat goal` whose environment extends into `envFinal`, derives
`t^p_k, goal.ant ⊢ t^p_{k+1}, goal.suc` directly inside a shared `PosELNDTBuf n envFinal`, adding
at most `5000 * (p.length + 1) ^ 3 + 3 * πk.stepsSize` symbols. -/
theorem posBuf_lemma614 {n : Nat} {p : List (Fin n)} {tHat : Fin n → Nat}
    {goal : BDKSeq (ENDTForm n)} (πk : PosELNDTKProof p tHat goal)
    {envFinal : PosENDTExtEnv n} (heEnv : πk.env.Extends envFinal)
    (ht : HasThresh n envFinal) (b : PosELNDTBuf n envFinal) (hExt : HasAllExtIds b)
    (k : Nat) (hk : k ≤ p.length)
    (hcov : ∀ l ∈ simThreshLists p, ∀ j : Int, -(p.length : Int) - 2 ≤ j →
      j ≤ (p.length : Int) + 2 → ∃ i, ht.idx l j = some i)
    (htHat : ∀ v ∈ p, ht.idx (pHat p v) (k : Int) = some (tHat v))
    {iPk iPk1 : Nat}
    (hPk : ht.idx p (k : Int) = some iPk)
    (hPk1 : ht.idx p ((k + 1 : Nat) : Int) = some iPk1) :
    ∃ (b' : PosELNDTBuf n envFinal) (idx : Nat),
      b.Extends b' ∧ b'.seqAt idx = some (widenSeq iPk iPk1 goal) ∧
      b'.size ≤ b.size + 5000 * (p.length + 1) ^ 3 + 3 * πk.stepsSize := by
  have hiPkLt := ht.idx_lt hPk; have hiPk1Lt := ht.idx_lt hPk1
  -- Precompute `Proposition 6.13` once for every `v ∈ p`.
  have hpre613 : ∀ vs : List (Fin n), (∀ v ∈ vs, v ∈ p) →
      ∃ b1 : PosELNDTBuf n envFinal, b.Extends b1 ∧
        (∀ v ∈ vs,
          (∃ j, b1.seqAt j = some ⟨[.atom (posLit v), .ext (tHat v)], [.ext iPk1]⟩) ∧
          (∃ j, b1.seqAt j = some ⟨[.ext iPk], [.atom (posLit v), .ext (tHat v)]⟩)) ∧
        b1.size ≤ b.size + vs.length * (5000 * (p.length + 1) ^ 2) := by
    intro vs
    induction vs with
    | nil =>
        intro _
        exact ⟨b, PosELNDTBuf.Extends.refl b, (fun _ h => by cases h), by simp⟩
    | cons v rest ih =>
        intro hvs
        obtain ⟨b1, h1e, h1c, h1z⟩ := ih (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
        have hv : v ∈ p := hvs v List.mem_cons_self
        obtain ⟨b2, j12, j13, h2e, hs12, hs13, h2z⟩ := posBuf_prop613 ht b1 (hExt.of_extends h1e)
          p v hv k hk hcov hPk hPk1 (htHat v hv)
        refine ⟨b2, h1e.trans h2e, fun w hw => ?_, ?_⟩
        · rcases List.mem_cons.mp hw with rfl | hw'
          · exact ⟨⟨j12, hs12⟩, ⟨j13, hs13⟩⟩
          · obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := h1c w hw'
            exact ⟨⟨a, h2e _ _ ha⟩, ⟨c, h2e _ _ hc⟩⟩
        · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  obtain ⟨b1, h1e, h613, h1z⟩ := hpre613 p (fun _ h => h)
  -- Helper lifting `posSeqWF` under `widenSeq`.
  have hwfW : ∀ S : BDKSeq (ENDTForm n), posSeqWF πk.env S = true →
      posSeqWF envFinal (widenSeq iPk iPk1 S) = true := by
    intro S hS
    have hS' := posSeqWF_of_extends heEnv hS
    simp only [widenSeq, posSeqWF, BDKSeq.allForm, Bool.and_eq_true, List.all_cons, isPosENDT,
      ENDTForm.extVarsLt, decide_eq_true_eq] at hS' ⊢
    exact ⟨⟨⟨trivial, hS'.1.1⟩, ⟨trivial, hS'.1.2⟩⟩, ⟨⟨hiPkLt, hS'.2.1⟩, ⟨hiPk1Lt, hS'.2.2⟩⟩⟩
  -- Walk `πk.steps`, widening every step in `1` step (`size ≤ 3 * s.sequent.size`).
  have hwalk : ∀ (prev : List (BDKSeq (ENDTForm n))) (ss : List (PosELNDTKStep n))
      (cur : PosELNDTBuf n envFinal),
      b1.Extends cur →
      (∀ (j : Nat) S, prev[j]? = some S → ∃ idx, cur.seqAt idx = some (widenSeq iPk iPk1 S)) →
      posELNDTKStepsValid πk.env p tHat prev ss = true →
      ∃ cur' : PosELNDTBuf n envFinal,
        cur.Extends cur' ∧
        (∀ (j : Nat) S, getElem? (prev ++ ss.map PosELNDTKStep.sequent) j = some S →
          ∃ idx, cur'.seqAt idx = some (widenSeq iPk iPk1 S)) ∧
        cur'.size ≤ cur.size + 3 * (ss.map (fun s => s.sequent.size ENDTForm.size)).sum := by
    intro prev ss
    induction ss generalizing prev with
    | nil =>
        intro cur _ hprev _
        exact ⟨cur, PosELNDTBuf.Extends.refl cur, by simpa using hprev, by simp⟩
    | cons s rest ih =>
        intro cur hb1c hprev hv
        simp only [posELNDTKStepsValid, Bool.and_eq_true] at hv
        have hwSz : ∀ S : BDKSeq (ENDTForm n),
            (widenSeq iPk iPk1 S).size ENDTForm.size ≤ 3 * S.size ENDTForm.size := by
          intro S; simp only [widenSeq, BDKSeq.size, List.map_cons, List.sum_cons, ENDTForm.size]
          omega
        have hstep : ∃ (cur1 : PosELNDTBuf n envFinal) (jS : Nat),
            cur.Extends cur1 ∧ cur1.seqAt jS = some (widenSeq iPk iPk1 s.sequent) ∧
            cur1.size ≤ cur.size + 3 * s.sequent.size ENDTForm.size := by
          have hv1 := hv.1
          cases s with
          | tL v S =>
              simp only [PosELNDTKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv1
              obtain ⟨⟨j12, hj12⟩, _⟩ := h613 v hv1.1.1.2
              obtain ⟨cur1, idx, he, hs, hz⟩ := posBuf_push_struct cur (widenSeq iPk iPk1 S)
                (hb1c _ _ hj12) (hwfW S hv1.1.1.1)
                (fun X hX => by
                  rcases List.mem_cons.mp hX with rfl | hX'
                  · exact List.mem_cons_of_mem _ hv1.1.2
                  · obtain rfl := List.mem_singleton.mp hX'; exact List.mem_cons_of_mem _ hv1.2)
                (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
              exact ⟨cur1, idx, he, hs, by have := hwSz S; dsimp only [PosELNDTKStep.sequent]; omega⟩
          | tR v S =>
              simp only [PosELNDTKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv1
              obtain ⟨_, ⟨j13, hj13⟩⟩ := h613 v hv1.1.1.2
              obtain ⟨cur1, idx, he, hs, hz⟩ := posBuf_push_struct cur (widenSeq iPk iPk1 S)
                (hb1c _ _ hj13) (hwfW S hv1.1.1.1)
                (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
                (fun Y hY => by
                  rcases List.mem_cons.mp hY with rfl | hY'
                  · exact List.mem_cons_of_mem _ hv1.1.2
                  · obtain rfl := List.mem_singleton.mp hY'; exact List.mem_cons_of_mem _ hv1.2)
              exact ⟨cur1, idx, he, hs, by have := hwSz S; dsimp only [PosELNDTKStep.sequent]; omega⟩
          | base bs =>
              simp only [PosELNDTKStep.isValid, PosELNDTStep.isValid, Bool.and_eq_true] at hv1
              have hwfS := hwfW bs.sequent hv1.1
              have hv2 := hv1.2
              cases bs with
              | axId v S =>
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv2
                  obtain ⟨cur1, idx, he, hs, hz⟩ := posBuf_push_axId cur v (widenSeq iPk iPk1 S)
                    hwfS (List.mem_cons_of_mem _ hv2.1) (List.mem_cons_of_mem _ hv2.2)
                  exact ⟨cur1, idx, he, hs, by
                    have := hwSz S; dsimp only [PosELNDTKStep.sequent, PosELNDTStep.sequent]; omega⟩
              | axFalse S =>
                  simp only [decide_eq_true_eq] at hv2
                  obtain ⟨cur1, idx, he, hs, hz⟩ := posBuf_push_axFalse cur (widenSeq iPk iPk1 S)
                    hwfS (List.mem_cons_of_mem _ hv2)
                  exact ⟨cur1, idx, he, hs, by
                    have := hwSz S; dsimp only [PosELNDTKStep.sequent, PosELNDTStep.sequent]; omega⟩
              | axTrue S =>
                  simp only [decide_eq_true_eq] at hv2
                  obtain ⟨cur1, idx, he, hs, hz⟩ := posBuf_push_axTrue cur (widenSeq iPk iPk1 S)
                    hwfS (List.mem_cons_of_mem _ hv2)
                  exact ⟨cur1, idx, he, hs, by
                    have := hwSz S; dsimp only [PosELNDTKStep.sequent, PosELNDTStep.sequent]; omega⟩
              | struct i S =>
                  cases h1 : prev[i]? with | none => simp [h1] at hv2 | some S₁ =>
                  simp only [h1, Bool.and_eq_true, listSubBool_eq_true_iff] at hv2
                  obtain ⟨j1, hj1⟩ := hprev i S₁ h1
                  obtain ⟨cur1, idx, he, hs, hz⟩ := posBuf_push_struct cur (widenSeq iPk iPk1 S)
                    hj1 hwfS
                    (fun X hX => by
                      rcases List.mem_cons.mp hX with rfl | hX'
                      · exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (hv2.1 X hX'))
                    (fun Y hY => by
                      rcases List.mem_cons.mp hY with rfl | hY'
                      · exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (hv2.2 Y hY'))
                  exact ⟨cur1, idx, he, hs, by
                    have := hwSz S; dsimp only [PosELNDTKStep.sequent, PosELNDTStep.sequent]; omega⟩
              | cut i₁ i₂ A S =>
                  simp only [Bool.and_eq_true] at hv2
                  cases h1 : prev[i₁]? with | none => simp [h1] at hv2 | some S₁ =>
                  cases h2 : prev[i₂]? with | none => simp [h1, h2] at hv2 | some S₂ =>
                  simp only [h1, h2, Bool.and_eq_true, listSubBool_eq_true_iff] at hv2
                  obtain ⟨j1, hj1⟩ := hprev i₁ S₁ h1
                  obtain ⟨j2, hj2⟩ := hprev i₂ S₂ h2
                  obtain ⟨cur1, idx, he, hs, hz⟩ := posBuf_push_cut cur A (widenSeq iPk iPk1 S)
                    hj1 hj2 hv2.1.1 (A.extVarsLt_mono heEnv.length_le hv2.1.2) hwfS
                    (fun X hX => by
                      rcases List.mem_cons.mp hX with rfl | hX'
                      · exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (hv2.2.1.1.1 X hX'))
                    (fun Y hY => by
                      rcases List.mem_cons.mp hY with rfl | hY'
                      · exact List.mem_cons_of_mem _ List.mem_cons_self
                      · rcases List.mem_cons.mp (hv2.2.1.1.2 Y hY') with rfl | hYs
                        · exact List.mem_cons_self
                        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hYs))
                    (fun X hX => by
                      rcases List.mem_cons.mp hX with rfl | hX'
                      · exact List.mem_cons_of_mem _ List.mem_cons_self
                      · rcases List.mem_cons.mp (hv2.2.1.2 X hX') with rfl | hXa
                        · exact List.mem_cons_self
                        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hXa))
                    (fun Y hY => by
                      rcases List.mem_cons.mp hY with rfl | hY'
                      · exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (hv2.2.2 Y hY'))
                  exact ⟨cur1, idx, he, hs, by
                    have := hwSz S; dsimp only [PosELNDTKStep.sequent, PosELNDTStep.sequent]; omega⟩
              | pdecL i₁ i₂ A B v S =>
                  cases h1 : prev[i₁]? with | none => simp [h1] at hv2 | some S₁ =>
                  cases h2 : prev[i₂]? with | none => simp [h1, h2] at hv2 | some S₂ =>
                  simp only [h1, h2, Bool.and_eq_true, decide_eq_true_eq,
                    listSubBool_eq_true_iff] at hv2
                  obtain ⟨j1, hj1⟩ := hprev i₁ S₁ h1
                  obtain ⟨j2, hj2⟩ := hprev i₂ S₂ h2
                  obtain ⟨cur1, idx, he, hs, hz⟩ := posBuf_push_pdecL cur A B v
                    (widenSeq iPk iPk1 S) hj1 hj2 hwfS (List.mem_cons_of_mem _ hv2.1.1.1.1)
                    (fun X hX => by
                      rcases List.mem_cons.mp hX with rfl | hX'
                      · exact List.mem_cons_of_mem _ List.mem_cons_self
                      · rcases List.mem_cons.mp (hv2.1.1.1.2 X hX') with rfl | hXa
                        · exact List.mem_cons_self
                        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hXa))
                    (fun Y hY => by
                      rcases List.mem_cons.mp hY with rfl | hY'
                      · exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (hv2.1.1.2 Y hY'))
                    (fun X hX => by
                      rcases List.mem_cons.mp hX with rfl | hX'
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                      · rcases List.mem_cons.mp (hv2.1.2 X hX') with rfl | hX''
                        · exact List.mem_cons_self
                        · rcases List.mem_cons.mp hX'' with rfl | hXa
                          · exact List.mem_cons_of_mem _ List.mem_cons_self
                          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                              (List.mem_cons_of_mem _ hXa)))
                    (fun Y hY => by
                      rcases List.mem_cons.mp hY with rfl | hY'
                      · exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (hv2.2 Y hY'))
                  exact ⟨cur1, idx, he, hs, by
                    have := hwSz S; dsimp only [PosELNDTKStep.sequent, PosELNDTStep.sequent]; omega⟩
              | pdecR i₁ i₂ A B v S =>
                  cases h1 : prev[i₁]? with | none => simp [h1] at hv2 | some S₁ =>
                  cases h2 : prev[i₂]? with | none => simp [h1, h2] at hv2 | some S₂ =>
                  simp only [h1, h2, Bool.and_eq_true, decide_eq_true_eq,
                    listSubBool_eq_true_iff] at hv2
                  obtain ⟨j1, hj1⟩ := hprev i₁ S₁ h1
                  obtain ⟨j2, hj2⟩ := hprev i₂ S₂ h2
                  obtain ⟨cur1, idx, he, hs, hz⟩ := posBuf_push_pdecR cur A B v
                    (widenSeq iPk iPk1 S) hj1 hj2 hwfS (List.mem_cons_of_mem _ hv2.1.1.1.1)
                    (fun X hX => by
                      rcases List.mem_cons.mp hX with rfl | hX'
                      · exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (hv2.1.1.1.2 X hX'))
                    (fun Y hY => by
                      rcases List.mem_cons.mp hY with rfl | hY'
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                      · rcases List.mem_cons.mp (hv2.1.1.2 Y hY') with rfl | hY''
                        · exact List.mem_cons_self
                        · rcases List.mem_cons.mp hY'' with rfl | hYs
                          · exact List.mem_cons_of_mem _ List.mem_cons_self
                          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                              (List.mem_cons_of_mem _ hYs)))
                    (fun X hX => by
                      rcases List.mem_cons.mp hX with rfl | hX'
                      · exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (hv2.1.2 X hX'))
                    (fun Y hY => by
                      rcases List.mem_cons.mp hY with rfl | hY'
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                      · rcases List.mem_cons.mp (hv2.2 Y hY') with rfl | hY''
                        · exact List.mem_cons_self
                        · rcases List.mem_cons.mp hY'' with rfl | hYs
                          · exact List.mem_cons_of_mem _ List.mem_cons_self
                          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                              (List.mem_cons_of_mem _ hYs)))
                  exact ⟨cur1, idx, he, hs, by
                    have := hwSz S; dsimp only [PosELNDTKStep.sequent, PosELNDTStep.sequent]; omega⟩
              | orL i₁ i₂ A B S =>
                  cases h1 : prev[i₁]? with | none => simp [h1] at hv2 | some S₁ =>
                  cases h2 : prev[i₂]? with | none => simp [h1, h2] at hv2 | some S₂ =>
                  simp only [h1, h2, Bool.and_eq_true, decide_eq_true_eq,
                    listSubBool_eq_true_iff] at hv2
                  obtain ⟨j1, hj1⟩ := hprev i₁ S₁ h1
                  obtain ⟨j2, hj2⟩ := hprev i₂ S₂ h2
                  obtain ⟨cur1, idx, he, hs, hz⟩ := posBuf_push_orL cur A B (widenSeq iPk iPk1 S)
                    hj1 hj2 hwfS (List.mem_cons_of_mem _ hv2.1.1.1.1)
                    (fun X hX => by
                      rcases List.mem_cons.mp hX with rfl | hX'
                      · exact List.mem_cons_of_mem _ List.mem_cons_self
                      · rcases List.mem_cons.mp (hv2.1.1.1.2 X hX') with rfl | hXa
                        · exact List.mem_cons_self
                        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hXa))
                    (fun Y hY => by
                      rcases List.mem_cons.mp hY with rfl | hY'
                      · exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (hv2.1.1.2 Y hY'))
                    (fun X hX => by
                      rcases List.mem_cons.mp hX with rfl | hX'
                      · exact List.mem_cons_of_mem _ List.mem_cons_self
                      · rcases List.mem_cons.mp (hv2.1.2 X hX') with rfl | hXa
                        · exact List.mem_cons_self
                        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hXa))
                    (fun Y hY => by
                      rcases List.mem_cons.mp hY with rfl | hY'
                      · exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (hv2.2 Y hY'))
                  exact ⟨cur1, idx, he, hs, by
                    have := hwSz S; dsimp only [PosELNDTKStep.sequent, PosELNDTStep.sequent]; omega⟩
              | orR i A B S =>
                  cases h1 : prev[i]? with | none => simp [h1] at hv2 | some S₁ =>
                  simp only [h1, Bool.and_eq_true, decide_eq_true_eq,
                    listSubBool_eq_true_iff] at hv2
                  obtain ⟨j1, hj1⟩ := hprev i S₁ h1
                  obtain ⟨cur1, idx, he, hs, hz⟩ := posBuf_push_orR cur A B (widenSeq iPk iPk1 S)
                    hj1 hwfS (List.mem_cons_of_mem _ hv2.1.1)
                    (fun X hX => by
                      rcases List.mem_cons.mp hX with rfl | hX'
                      · exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (hv2.1.2 X hX'))
                    (fun Y hY => by
                      rcases List.mem_cons.mp hY with rfl | hY'
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                      · rcases List.mem_cons.mp (hv2.2 Y hY') with rfl | hY''
                        · exact List.mem_cons_self
                        · rcases List.mem_cons.mp hY'' with rfl | hYs
                          · exact List.mem_cons_of_mem _ List.mem_cons_self
                          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                              (List.mem_cons_of_mem _ hYs)))
                  exact ⟨cur1, idx, he, hs, by
                    have := hwSz S; dsimp only [PosELNDTKStep.sequent, PosELNDTStep.sequent]; omega⟩
              | extL j i S =>
                  cases h1 : prev[j]? with | none => simp [h1] at hv2 | some S₁ =>
                  cases hd : πk.env.env.defs[i]? with | none => simp [h1, hd] at hv2 | some D =>
                  simp only [h1, hd, Bool.and_eq_true, decide_eq_true_eq,
                    listSubBool_eq_true_iff] at hv2
                  obtain ⟨j1, hj1⟩ := hprev j S₁ h1
                  obtain ⟨cur1, idx, he, hs, hz⟩ := posBuf_push_extL cur (widenSeq iPk iPk1 S)
                    hj1 (heEnv.getElem?_eq hd) hwfS (List.mem_cons_of_mem _ hv2.1.1)
                    (fun X hX => by
                      rcases List.mem_cons.mp hX with rfl | hX'
                      · exact List.mem_cons_of_mem _ List.mem_cons_self
                      · rcases List.mem_cons.mp (hv2.1.2 X hX') with rfl | hXa
                        · exact List.mem_cons_self
                        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hXa))
                    (fun Y hY => by
                      rcases List.mem_cons.mp hY with rfl | hY'
                      · exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (hv2.2 Y hY'))
                  exact ⟨cur1, idx, he, hs, by
                    have := hwSz S; dsimp only [PosELNDTKStep.sequent, PosELNDTStep.sequent]; omega⟩
              | extR j i S =>
                  cases h1 : prev[j]? with | none => simp [h1] at hv2 | some S₁ =>
                  cases hd : πk.env.env.defs[i]? with | none => simp [h1, hd] at hv2 | some D =>
                  simp only [h1, hd, Bool.and_eq_true, decide_eq_true_eq,
                    listSubBool_eq_true_iff] at hv2
                  obtain ⟨j1, hj1⟩ := hprev j S₁ h1
                  obtain ⟨cur1, idx, he, hs, hz⟩ := posBuf_push_extR cur (widenSeq iPk iPk1 S)
                    hj1 (heEnv.getElem?_eq hd) hwfS (List.mem_cons_of_mem _ hv2.1.1)
                    (fun X hX => by
                      rcases List.mem_cons.mp hX with rfl | hX'
                      · exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (hv2.1.2 X hX'))
                    (fun Y hY => by
                      rcases List.mem_cons.mp hY with rfl | hY'
                      · exact List.mem_cons_of_mem _ List.mem_cons_self
                      · rcases List.mem_cons.mp (hv2.2 Y hY') with rfl | hYs
                        · exact List.mem_cons_self
                        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hYs))
                  exact ⟨cur1, idx, he, hs, by
                    have := hwSz S; dsimp only [PosELNDTKStep.sequent, PosELNDTStep.sequent]; omega⟩
        obtain ⟨cur1, jS, h1e', h1s', h1z'⟩ := hstep
        have hprev1 : ∀ (j : Nat) S, getElem? (prev ++ [s.sequent]) j = some S →
            ∃ idx, cur1.seqAt idx = some (widenSeq iPk iPk1 S) := by
          intro j S hj
          by_cases hlt : j < prev.length
          · rw [List.getElem?_append_left hlt] at hj
            obtain ⟨idx, hidx⟩ := hprev j S hj; exact ⟨idx, h1e' _ _ hidx⟩
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hj
            cases hk' : j - prev.length with
            | zero => simp [hk'] at hj; subst hj; exact ⟨jS, h1s'⟩
            | succ _ => simp [hk'] at hj
        obtain ⟨cur2, h2e', h2p', h2z'⟩ := ih (prev ++ [s.sequent]) cur1 (hb1c.trans h1e') hprev1 hv.2
        refine ⟨cur2, h1e'.trans h2e', by simpa [List.append_assoc] using h2p', ?_⟩
        simp only [List.map_cons, List.sum_cons]; omega
  obtain ⟨b2, h2e, h2p, h2z⟩ := hwalk [] πk.steps b1 (PosELNDTBuf.Extends.refl b1)
    (fun _ _ h => by simp at h) πk.valid
  have hlast : getElem? ([] ++ πk.steps.map PosELNDTKStep.sequent) (πk.steps.length - 1) =
      some goal := by
    have hpos_len : 0 < πk.steps.length := List.length_pos_of_ne_nil πk.nonempty
    have hlt : πk.steps.length - 1 < (πk.steps.map PosELNDTKStep.sequent).length := by simp; omega
    simp only [List.nil_append, List.getElem?_eq_getElem hlt, List.getElem_map]
    rw [← List.getLast_eq_getElem πk.nonempty, πk.last_eq]
  obtain ⟨idxG, hidxG⟩ := h2p (πk.steps.length - 1) goal hlast
  refine ⟨b2, idxG, h1e.trans h2e, hidxG, ?_⟩
  have hcub : p.length * (5000 * (p.length + 1) ^ 2) ≤ 5000 * (p.length + 1) ^ 3 := by
    have h1 := Nat.mul_le_mul_right (5000 * (p.length + 1) ^ 2) (Nat.le_add_right p.length 1)
    have h2 : (p.length + 1) * (5000 * (p.length + 1) ^ 2) = 5000 * (p.length + 1) ^ 3 := by ring
    omega
  dsimp only [PosELNDTKProof.stepsSize]
  omega

/-- Fixed degree-18 polynomial constant for `Theorem 6.1` (`eLNDT+ ≤_p eLNDT`). -/
def dd25Thm61PolyConst : Nat := 10000000 * 4001 ^ 9

/-- Helper compiling a `PosNegELNDTProof goal` of a positive extension-free sequent `goal` into a
`PosELNDTProof goal` of size `≤ 10000000 * (P.size + 1) ^ 9`, threading a single monotonic
extension environment across stages `0 ≤ k ≤ m` (`m + 1` instances of `Lemma 6.14`, `m + 2` cuts). -/
theorem posELNDT_thm61_from_posNeg {n : Nat} {goal : BDKSeq (ENDTForm n)}
    (P : PosNegELNDTProof goal)
    (hpos : goal.allForm isPosENDT = true)
    (hfree : goal.allForm (ENDTForm.extVarsLt 0) = true) :
    ∃ π' : PosELNDTProof goal, π'.size ≤ 10000000 * (P.size + 1) ^ 9 := by
  let p := proofVars P
  let m := p.length
  have hmLe : m ≤ P.size := length_proofVars_le P
  -- Step 1: Allocate base threshold store `stBase` covering `simThreshLists p` on `[-m - 2, m + 3)`.
  let stBase := (ThreshStore.empty n).allocMany (-(m : Int) - 2) (2 * m + 5) (simThreshLists p)
  obtain ⟨_, hcovAll, hstSz⟩ := ThreshStore.allocMany_spec (-(m : Int) - 2) (2 * m + 5) m
    (simThreshLists p) (ThreshStore.empty n) (simThreshLists_spec p).2.1
  have hcov : ∀ l ∈ simThreshLists p, ∀ j : Int, -(m : Int) - 2 ≤ j → j ≤ (m : Int) + 2 →
      ∃ i, stBase.ht.idx l j = some i := fun l hl j h1 h2 => hcovAll l hl j h1 (by omega)
  have hstBaseSz : stBase.env.size ≤ 200 * (P.size + 1) ^ 4 := by
    have h1 := (simThreshLists_spec p).2.2.1
    have h2 : (ThreshStore.empty n).env.size = 0 := rfl
    have h3 : (simThreshLists p).length ≤ 5 * (P.size + 1) ^ 2 :=
      Nat.le_trans h1 (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (by omega) 2))
    have h4 : 6 * (m + 1) * (2 * m + 5 + m) ≤ 30 * (P.size + 1) ^ 2 := by
      have hr : 30 * (P.size + 1) ^ 2 = 30 * P.size ^ 2 + 60 * P.size + 30 := by ring
      nlinarith only [hmLe, hr]
    have h5 := Nat.mul_le_mul h3 h4
    have h6 : 5 * (P.size + 1) ^ 2 * (30 * (P.size + 1) ^ 2) = 150 * (P.size + 1) ^ 4 := by ring
    change stBase.env.size ≤ _ at hstSz
    omega
  -- Step 2: Thread `compileProofK` + `posELNDTK_lemma612` across `0 ≤ k < lim` (`lim = m + 1`),
  -- strictly over `0 ≤ k ≤ m` (`m + 1` stages total).
  have hstages : ∀ lim : Nat, lim ≤ m + 1 →
      ∃ envF : PosENDTExtEnv n,
        stBase.env.Extends envF ∧
        envF.size ≤ stBase.env.size + lim * (25 * (P.size + 1) ^ 3) ∧
        (∀ k : Nat, k < lim →
          ∃ (tHat : Fin n → Nat) (πk : PosELNDTKProof p tHat goal),
            πk.env.Extends envF ∧
            (∀ v ∈ p, stBase.ht.idx (pHat p v) (k : Int) = some (tHat v)) ∧
            πk.stepsSize ≤ 20 * envF.size ^ 2 + 250 * (P.size + 1) ^ 3) := by
    intro lim
    induction lim with
    | zero =>
        intro _
        exact ⟨stBase.env, PosENDTExtEnv.Extends.refl _, by simp, (fun _ h => by omega)⟩
    | succ s ih =>
        intro hs
        obtain ⟨env0, h0e, h0z, h0k⟩ := ih (Nat.le_of_succ_le hs)
        -- Extract `tHat : Fin n → Nat` for stage `s` (`0 ≤ s ≤ m`).
        have htHatEx : ∀ v : Fin n, ∃ idx : Nat,
            v ∈ p → stBase.ht.idx (pHat p v) (s : Int) = some idx := by
          intro v
          by_cases hv : v ∈ p
          · obtain ⟨pre, suf, _, _, hphat, _, hhatMem, _, _⟩ := (simThreshLists_spec p).2.2.2 v hv
            obtain ⟨idx, hidx⟩ := hcov (pre ++ suf) hhatMem (s : Int) (by omega) (by omega)
            exact ⟨idx, fun _ => by rwa [hphat]⟩
          · exact ⟨0, fun h => absurd h hv⟩
        let tHat : Fin n → Nat := fun v => Classical.choose (htHatEx v)
        have htHatSpec : ∀ v ∈ p, stBase.ht.idx (pHat p v) (s : Int) = some (tHat v) :=
          fun v hv => Classical.choose_spec (htHatEx v) hv
        have htHatLt0 : ∀ v ∈ p, tHat v < env0.env.defs.length :=
          fun v hv => Nat.lt_of_lt_of_le (stBase.ht.idx_lt (htHatSpec v hv)) h0e.length_le
        obtain ⟨env1, extMap, tdRoot, h1e, hTD, hextLt, hDefs, hStepsC, h1z⟩ :=
          compileProofK P env0 s tHat htHatLt0
        let hht1 : HasThresh n env1 := stBase.ht.lift (h0e.trans h1e)
        obtain ⟨πs, hπsEnv, hπsSz⟩ := posELNDTK_lemma612 P env1 hht1 s tHat extMap tdRoot
          hpos hfree htHatSpec hTD hextLt hDefs hStepsC
        refine ⟨env1, h0e.trans h1e, ?_, fun k hk => ?_⟩
        · have hstep : (s + 1) * (25 * (P.size + 1) ^ 3) =
              s * (25 * (P.size + 1) ^ 3) + 25 * (P.size + 1) ^ 3 := by ring
          omega
        · by_cases htop : k = s
          · subst htop
            exact ⟨tHat, πs, by rw [hπsEnv]; exact PosENDTExtEnv.Extends.refl env1,
              htHatSpec, hπsSz⟩
          · obtain ⟨tH', πk', he', htH', hsz'⟩ := h0k k (by omega)
            have hle : env0.size ≤ env1.size := by
              obtain ⟨ex, hex⟩ := h1e
              dsimp only [PosENDTExtEnv.size, ENDTExtEnv.size]
              rw [hex, List.map_append, List.sum_append]; omega
            have hsq : env0.size ^ 2 ≤ env1.size ^ 2 := Nat.pow_le_pow_left hle 2
            exact ⟨tH', πk', he'.trans h1e, htH', by omega⟩
  obtain ⟨envFinal, hBaseF, hEnvFSz0, hStages⟩ := hstages (m + 1) (Nat.le_refl _)
  have hEnvFSz : envFinal.size ≤ 250 * (P.size + 1) ^ 4 := by
    have h1 : (m + 1) * (25 * (P.size + 1) ^ 3) ≤ 25 * (P.size + 1) ^ 4 := by
      have ha := Nat.mul_le_mul_right (25 * (P.size + 1) ^ 3) (Nat.add_le_add_right hmLe 1)
      have hb : (P.size + 1) * (25 * (P.size + 1) ^ 3) = 25 * (P.size + 1) ^ 4 := by ring
      omega
    omega
  -- Step 3: Build ONE `PosELNDTBuf n envFinal` with `posBuf_allExtId`, `Prop 4.6(1)` (`⊢ t^p_0`),
  -- chain `m + 1` cuts across `Lemma 6.14` (`k = 0 .. m`), then cut with `Prop 4.6(3)` (`t^p_{m+1} ⊢`).
  let htF : HasThresh n envFinal := stBase.ht.lift hBaseF
  have hcovF : ∀ l ∈ simThreshLists p, ∀ j : Int, -(m : Int) - 2 ≤ j → j ≤ (m : Int) + 2 →
      ∃ i, htF.idx l j = some i := hcov
  obtain ⟨b0, hExt0, hsz0⟩ := posBuf_allExtId envFinal
  have hExt0' : HasAllExtIds b0 := hExt0
  obtain ⟨iP0, hP0⟩ := hcovF p (simThreshLists_spec p).1 0 (by omega) (by omega)
  obtain ⟨b1, jP0, h1e, h1s, h1z⟩ := posBuf_prop46_1 htF b0 hExt0' p iP0 hP0
  -- Prep `posSeqWF envFinal goal`.
  simp only [BDKSeq.allForm, Bool.and_eq_true, List.all_eq_true] at hpos hfree
  have hwfG : posSeqWF envFinal goal = true := by
    apply posSeqWF_mk
    · intro A hA; exact hpos.1 A hA
    · intro B hB; exact hpos.2 B hB
    · intro A hA; exact A.extVarsLt_mono (Nat.zero_le envFinal.env.defs.length) (hfree.1 A hA)
    · intro B hB; exact B.extVarsLt_mono (Nat.zero_le envFinal.env.defs.length) (hfree.2 B hB)
  have hGoalLe : goal.size ENDTForm.size ≤ P.size := by
    have hmem : P.steps.getLast P.nonempty ∈ P.steps := List.getLast_mem P.nonempty
    have h := List.le_sum_of_mem
      (List.mem_map_of_mem (f := fun s : PosNegELNDTStep n => s.sequent.size ENDTForm.size) hmem)
    rw [P.last_eq] at h; dsimp only [PosNegELNDTProof.size]; omega
  -- Loop over `0 ≤ k < lim` (`lim = m + 1`), accumulating `goal.ant ⊢ t^p_{lim} :: goal.suc`.
  let stageBound := 5000 * (P.size + 1) ^ 3 + 3 * (20 * envFinal.size ^ 2 + 250 * (P.size + 1) ^ 3) +
    P.size + 2
  have hchain : ∀ lim : Nat, lim ≤ m + 1 →
      ∀ iPlim : Nat, htF.idx p (lim : Int) = some iPlim →
        ∃ (bL : PosELNDTBuf n envFinal) (jL : Nat),
          b1.Extends bL ∧
          bL.seqAt jL = some ⟨goal.ant, .ext iPlim :: goal.suc⟩ ∧
          bL.size ≤ b1.size + P.size + 2 + lim * stageBound := by
    intro lim
    induction lim with
    | zero =>
        intro _ iP0' hP0'
        simp only [Nat.cast_zero, hP0, Option.some.injEq] at hP0'; subst iP0'
        have hwf0 : posSeqWF envFinal ⟨goal.ant, .ext iP0 :: goal.suc⟩ = true := by
          simp only [posSeqWF, BDKSeq.allForm, Bool.and_eq_true, List.all_cons, isPosENDT,
            ENDTForm.extVarsLt, decide_eq_true_eq] at hwfG ⊢
          exact ⟨⟨hwfG.1.1, ⟨trivial, hwfG.1.2⟩⟩, ⟨hwfG.2.1, ⟨htF.idx_lt hP0, hwfG.2.2⟩⟩⟩
        obtain ⟨bL, jL, hLe, hLs, hLz⟩ := posBuf_push_struct b1 ⟨goal.ant, .ext iP0 :: goal.suc⟩
          h1s hwf0 (fun _ h => by cases h)
          (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
        refine ⟨bL, jL, hLe, hLs, ?_⟩
        simp only [BDKSeq.size, List.map_cons, List.sum_cons, ENDTForm.size] at hLz hGoalLe
        have hGd : goal.size ENDTForm.size =
            (goal.ant.map ENDTForm.size).sum + (goal.suc.map ENDTForm.size).sum + 1 := rfl
        omega
    | succ k ih =>
        intro hk iPk1 hPk1
        obtain ⟨iPk, hPk⟩ := hcovF p (simThreshLists_spec p).1 (k : Int) (by omega) (by omega)
        obtain ⟨bK, jK, hKe, hKs, hKz⟩ := ih (Nat.le_of_succ_le hk) iPk hPk
        obtain ⟨tHat, πk, heEnv, htHatSpec, hπkSz⟩ := hStages k (by omega)
        obtain ⟨bW, jW, hWe, hWs, hWz⟩ := posBuf_lemma614 πk heEnv htF bK
          (hExt0'.of_extends (h1e.trans hKe)) k (by omega) hcovF htHatSpec hPk hPk1
        have hwfNext : posSeqWF envFinal ⟨goal.ant, .ext iPk1 :: goal.suc⟩ = true := by
          simp only [posSeqWF, BDKSeq.allForm, Bool.and_eq_true, List.all_cons, isPosENDT,
            ENDTForm.extVarsLt, decide_eq_true_eq] at hwfG ⊢
          exact ⟨⟨hwfG.1.1, ⟨trivial, hwfG.1.2⟩⟩, ⟨hwfG.2.1, ⟨htF.idx_lt hPk1, hwfG.2.2⟩⟩⟩
        obtain ⟨bN, jN, hNe, hNs, hNz⟩ := posBuf_push_cut bW (.ext iPk)
          ⟨goal.ant, .ext iPk1 :: goal.suc⟩ (hWe _ _ hKs) hWs
          rfl (by simp [ENDTForm.extVarsLt, htF.idx_lt hPk]) hwfNext
          (fun _ h => h)
          (fun Y hY => by
            rcases List.mem_cons.mp hY with rfl | hYs
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hYs))
          (fun _ h => h)
          (fun _ h => h)
        refine ⟨bN, jN, hKe.trans (hWe.trans hNe), hNs, ?_⟩
        have hcub : (p.length + 1) ^ 3 ≤ (P.size + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        have hGd : goal.size ENDTForm.size =
            (goal.ant.map ENDTForm.size).sum + (goal.suc.map ENDTForm.size).sum + 1 := rfl
        simp only [BDKSeq.size, List.map_cons, List.sum_cons, ENDTForm.size] at hNz
        have hstep : (k + 1) * stageBound = k * stageBound + stageBound := by ring
        dsimp only [stageBound] at hKz hstep ⊢
        omega
  obtain ⟨iPm1, hPm1⟩ := hcovF p (simThreshLists_spec p).1 ((m + 1 : Nat) : Int)
    (by omega) (by omega)
  obtain ⟨bM, jM, hMe, hMs, hMz⟩ := hchain (m + 1) (Nat.le_refl _) iPm1 hPm1
  -- Final `(m + 2)`-th cut with `Proposition 4.6(3)` (`t^p_{m+1} ⊢`)!
  obtain ⟨bRef, jRef, hRe, hRs, hRz⟩ := posBuf_prop46_3 htF bM (hExt0'.of_extends (h1e.trans hMe))
    p (m + 1) (by omega)
    (fun j hj => hcovF p (simThreshLists_spec p).1 (j : Int) (by omega) (by omega)) hPm1
  obtain ⟨bFin, jFin, hFe, hFs, hFz⟩ := posBuf_push_cut bRef (.ext iPm1) goal
    (hRe _ _ hMs) hRs rfl (by simp [ENDTForm.extVarsLt, htF.idx_lt hPm1]) hwfG
    (fun _ h => h) (fun _ h => h)
    (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
    (fun _ h => by cases h)
  refine ⟨bFin.toProof hFs hwfG, ?_⟩
  rw [bFin.toProof_size hFs hwfG]
  -- Clean degree-9 polynomial arithmetic in `Q := P.size + 1` (`Q ≥ 1`).
  set Q := P.size + 1
  have hQpos : 1 ≤ Q := by omega
  have hQ19 : Q ≤ Q ^ 9 := Nat.le_self_pow (by omega) Q
  have hQ29 : Q ^ 2 ≤ Q ^ 9 := Nat.pow_le_pow_right hQpos (by omega)
  have hQ39 : Q ^ 3 ≤ Q ^ 9 := Nat.pow_le_pow_right hQpos (by omega)
  have hQ49 : Q ^ 4 ≤ Q ^ 9 := Nat.pow_le_pow_right hQpos (by omega)
  have hQ89 : Q ^ 8 ≤ Q ^ 9 := Nat.pow_le_pow_right hQpos (by omega)
  have hEnvFSzQ : envFinal.size ≤ 250 * Q ^ 4 := hEnvFSz
  have hEnvSq : envFinal.size ^ 2 ≤ 62500 * Q ^ 8 := by
    have h1 := Nat.pow_le_pow_left hEnvFSzQ 2
    have h2 : (250 * Q ^ 4) ^ 2 = 62500 * Q ^ 8 := by ring
    omega
  have hStageLe : stageBound ≤ 4000000 * Q ^ 8 := by
    have h38 : Q ^ 3 ≤ Q ^ 8 := Nat.pow_le_pow_right hQpos (by omega)
    have h18 : Q ≤ Q ^ 8 := Nat.le_self_pow (by omega) Q
    have h08 : 1 ≤ Q ^ 8 := Nat.one_le_pow 8 Q hQpos
    change 5000 * Q ^ 3 + 3 * (20 * envFinal.size ^ 2 + 250 * Q ^ 3) + P.size + 2 ≤ _
    omega
  have hChainMul : (m + 1) * stageBound ≤ 4000000 * Q ^ 9 := by
    have h1 := Nat.mul_le_mul (show m + 1 ≤ Q by omega) hStageLe
    have h2 : Q * (4000000 * Q ^ 8) = 4000000 * Q ^ 9 := by ring
    omega
  have hRefLe : 120 * (p.length + 1) * (m + 1 + 1) + 25 * (p.length + 1) ^ 2 ≤ 400 * Q ^ 2 := by
    have h1 : p.length + 1 ≤ Q := by omega
    have h2 : m + 1 + 1 ≤ 2 * Q := by omega
    have h3 : 120 * (p.length + 1) * (m + 1 + 1) ≤ 120 * (Q * (2 * Q)) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 120 (Nat.mul_le_mul h1 h2)
    have h4 : 120 * (Q * (2 * Q)) = 240 * Q ^ 2 := by ring
    have h5 : (p.length + 1) ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left h1 2
    omega
  have h1z' : b1.size ≤ b0.size + 20 * Q := by omega
  have h09 : 1 ≤ Q ^ 9 := Nat.one_le_pow 9 Q hQpos
  have hPQ : P.size ≤ Q := Nat.le_succ P.size
  have hGoalQ : goal.size ENDTForm.size ≤ Q := Nat.le_trans hGoalLe hPQ
  linarith only [hsz0, h1z', hMz, hRz, hFz, hEnvFSzQ, hEnvSq, hChainMul, hRefLe, hGoalQ, hPQ,
    hQ19, hQ29, hQ49, hQ89, h09]

/-- **Theorem 6.1 (Das–Delkos 2025 — `eLNDT+ ≤_p eLNDT` over Positive Sequents):**
Every live `BDK20ExtendedBPCore.ELNDTProof goal` of a positive extension-free sequent `goal`
has a polynomial-size `eLNDT+` (`PosELNDTProof goal`) proof of explicit size
`≤ dd25Thm61PolyConst * (π.size + 1) ^ 18`. -/
theorem posELNDT_thm61_p_simulates_eLNDT {n : Nat} {goal : BDKSeq (ENDTForm n)}
    (π : ELNDTProof goal)
    (hpos : goal.allForm isPosENDT = true)
    (hfree : goal.allForm (ENDTForm.extVarsLt 0) = true) :
    ∃ π' : PosELNDTProof goal, π'.size ≤ dd25Thm61PolyConst * (π.size + 1) ^ 18 := by
  obtain ⟨P, _, hPsz⟩ := posNegELNDT_cor65 π hpos hfree
  obtain ⟨π', hπ'sz⟩ := posELNDT_thm61_from_posNeg P hpos hfree
  refine ⟨π', ?_⟩
  have hbase : P.size + 1 ≤ 4001 * (π.size + 1) ^ 2 := by
    have h1 : 1 ≤ (π.size + 1) ^ 2 := by
      have hr : (π.size + 1) ^ 2 = π.size ^ 2 + 2 * π.size + 1 := by ring
      omega
    have h2 : π.size ^ 2 ≤ (π.size + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ _) 2
    nlinarith only [hPsz, h1, h2]
  have hpow : (P.size + 1) ^ 9 ≤ (4001 * (π.size + 1) ^ 2) ^ 9 := Nat.pow_le_pow_left hbase 9
  have hmul : (4001 * (π.size + 1) ^ 2) ^ 9 = 4001 ^ 9 * (π.size + 1) ^ 18 := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  rw [hmul] at hpow
  have hfin := Nat.mul_le_mul_left 10000000 hpow
  dsimp only [dd25Thm61PolyConst]
  rw [Nat.mul_assoc]
  exact Nat.le_trans hπ'sz hfin

end PNP.PositiveELNDTSimulationTheorem
