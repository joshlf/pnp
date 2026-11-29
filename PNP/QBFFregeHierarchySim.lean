/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QBFFregeAC0Compile

/-!
# QBF Frege Hierarchy Completion (`TC⁰-Frege + ∀-red ≤_p Frege + ∀-red`)

Building on `PNP.QBFFregeAC0Compile`, this module completes the Beyersdorff–Bonacina–Chew–Janjic
(*ITCS 2016* / *JACM 2019*, `ECCC TR16-005` & `TR16-048`) line-based QBF Frege simulation
hierarchy:

1. **Exact Commutation with Universal Reduction `∀-red`:**
   - `pktToBForm_pktSubstVar` & `ac0SeqToPForm_pktSeqSubstVar`: substituting a Boolean constant
     into a `PKTFormula` / `PKTSequent` commutes strictly on the nose with Buss's `NC¹` threshold
     compilation (`pktToBForm`) and `ac0SeqToPForm`.
2. **Simulating `TC⁰-Frege + ∀-red` in `Frege + ∀-red`:**
   - `qTC0Frege_p_simulates_in_qFrege`: compiles every constant-depth `TC⁰-Frege + ∀-red`
     refutation (`QTC0FregeProof d Φ`) into an explicit polynomial-size unrestricted Hilbert
     `Frege + ∀-red` refutation (`QFregeProof Φ`) via Buss's `NC¹` balanced ripple-carry counting
     trees (`BussFregePHP.{bac, frege_count_const, frege_count_inc_single_bit}`) and 1-step
     `∀-red` translation.
   - `qbf_frege_hierarchy_p_simulations`: packages every link of
     `Q-Res / QU-Res ≤_p AC⁰-Frege + ∀-red ≤_p TC⁰-Frege + ∀-red ≤_p Frege + ∀-red ≤_p EF + ∀-red`.

## Related Mechanizations

Zero prior formalization of QBF Frege proof calculi, `TC⁰-Frege + ∀-red ≤_p Frege + ∀-red`
simulations, or `C-Frege + ∀-red` strategy extraction exists in Lean, Coq/Rocq, or Isabelle/HOL:
`cslib-frontier` (`Logics/Propositional/QBF/{Arithmetization,Assignment,Blocks}.lean`,
`Computability/Complexity/Classes/Space/TQBF/*`) models QBF syntax and `IP = PSPACE` (`TQBF`),
and Axel Bergström & Tjark Weber's Isabelle AFP entry `QBF_Solver_Verification` (March 2024)
verifies QBF solvers and QDIMACS parsing, with zero QBF proof-complexity overlap.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.QBFFregeHierarchySim

open PNP.OracleCircuit
open PNP.ConstructiveKarpLipton
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word Clause CNF
open PNP.DAGResolutionWidthSize
open PNP.AC0ParityLowerBound hiding Word Literal Term DNF Clause CNF
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BussFregePHP
open PNP.QBFProofComplexityCore
open PNP.QBFStrategyLowerBounds
open PNP.TC0Frege
open PNP.ExtendedAndSubstitutionFrege
open PNP.QBFFregeStrategyCore
open PNP.QBFFregeParitySeparation
open PNP.QBFFregeAC0Compile

/-! ### Exact Commutation of `pktToBForm` & `ac0SeqToPForm` with Universal Reduction `∀-red` -/

/-- Variable substitution inside `BForm (Fin n)` replacing `u` by constant `b`. -/
private def bformSubstVar {n : Nat} (u : Fin n) (b : Bool) : BForm (Fin n) → BForm (Fin n) :=
  BForm.subst (fun v => if v = u then .cst b else .var v)

private theorem subst_xor2 {α β : Type} (σ : α → BForm β) (u v : BForm α) :
    (BForm.xor2 u v).subst σ = BForm.xor2 (u.subst σ) (v.subst σ) := rfl

private theorem subst_xor3 {α β : Type} (σ : α → BForm β) (x y c : BForm α) :
    (BForm.xor3 x y c).subst σ = BForm.xor3 (x.subst σ) (y.subst σ) (c.subst σ) := rfl

private theorem subst_maj {α β : Type} (σ : α → BForm β) (x y c : BForm α) :
    (BForm.maj x y c).subst σ = BForm.maj (x.subst σ) (y.subst σ) (c.subst σ) := rfl

private theorem subst_addAux {α β : Type} (σ : α → BForm β) :
    ∀ (c : BForm α) (X Y : List (BForm α)),
      (addAux c X Y).map (BForm.subst σ) =
        addAux (c.subst σ) (X.map (BForm.subst σ)) (Y.map (BForm.subst σ))
  | c, [], [] => rfl
  | c, [], _ :: _ => rfl
  | c, _ :: _, [] => rfl
  | c, x :: xs, y :: ys => by
      simp only [addAux, List.map_cons, subst_xor3, subst_maj, subst_addAux σ]

private theorem subst_addBits {α β : Type} (σ : α → BForm β) (X Y : List (BForm α)) :
    (addBits X Y).map (BForm.subst σ) =
      addBits (X.map (BForm.subst σ)) (Y.map (BForm.subst σ)) :=
  subst_addAux σ (.cst false) X Y

private theorem subst_countBits {α β : Type} (σ : α → BForm β) (leaf : Nat → BForm α) :
    ∀ (h off : Nat),
      (countBits leaf h off).map (BForm.subst σ) =
        countBits (fun i => (leaf i).subst σ) h off
  | 0, _ => rfl
  | h + 1, off => by
      simp only [countBits, subst_addBits, subst_countBits σ leaf h]

private theorem pktLeaf_map_subst {α β : Type} (σ : α → BForm β) (bs : List (BForm α)) (i : Nat) :
    pktLeaf (bs.map (BForm.subst σ)) i = (pktLeaf bs i).subst σ := by
  dsimp only [pktLeaf]
  rw [← List.map_reverse]
  generalize bs.reverse = rs
  induction rs generalizing i with
  | nil => cases i <;> rfl
  | cons r rs ih =>
      cases i with
      | zero => rfl
      | succ i' => simpa only [List.map_cons, List.getD_cons_succ] using ih i'

private theorem subst_thBForm {α β : Type} (σ : α → BForm β) (H k : Nat) (bs : List (BForm α)) :
    (thBForm H k bs).subst σ = thBForm H k (bs.map (BForm.subst σ)) := by
  dsimp only [thBForm]
  rw [show ∀ X, geF X k = tt X (geP k) from fun _ => rfl, subst_tt, subst_countBits]
  congr 1
  exact countBits_congr _ _ H 0 (fun i _ _ => (pktLeaf_map_subst σ bs i).symm)

private theorem subst_foldAnd {α β : Type} (σ : α → BForm β) :
    ∀ bs : List (BForm α), (foldAnd bs).subst σ = foldAnd (bs.map (BForm.subst σ))
  | [] => rfl
  | b :: bs => by
      simp only [foldAnd, List.map_cons, BForm.subst, subst_foldAnd σ bs]

private theorem subst_foldOr {α β : Type} (σ : α → BForm β) :
    ∀ bs : List (BForm α), (foldOr bs).subst σ = foldOr (bs.map (BForm.subst σ))
  | [] => rfl
  | b :: bs => by
      simp only [foldOr, List.map_cons, BForm.subst, subst_foldOr σ bs]

private theorem pktToBForm_mapList_eq {n : Nat} (H : Nat) :
    ∀ fs : List (PKTFormula n), pktToBForm.mapList H fs = fs.map (pktToBForm H)
  | [] => rfl
  | f :: fs => by simp only [pktToBForm.mapList, List.map_cons, pktToBForm_mapList_eq H fs]

/-- Exact syntactic commutation of `pktToBForm H` with universal Boolean substitution `pktSubstVar`. -/
theorem pktToBForm_pktSubstVar {n : Nat} (H : Nat) (u : Fin n) (b : Bool) :
    ∀ φ : PKTFormula n,
      pktToBForm H (pktSubstVar u b φ) = bformSubstVar u b (pktToBForm H φ)
  | .const _ => rfl
  | .var v => by
      dsimp only [pktSubstVar, pktToBForm, bformSubstVar, BForm.subst]
      split <;> rfl
  | .neg φ => congrArg BForm.neg (pktToBForm_pktSubstVar H u b φ)
  | .andList fs => by
      simp only [pktSubstVar, pktSubstVar_mapSubst_eq_map, pktToBForm,
        pktToBForm_mapList_eq, bformSubstVar, subst_foldAnd, List.map_map]
      congr 1
      exact List.map_congr_left fun f _ => pktToBForm_pktSubstVar H u b f
  | .orList fs => by
      simp only [pktSubstVar, pktSubstVar_mapSubst_eq_map, pktToBForm,
        pktToBForm_mapList_eq, bformSubstVar, subst_foldOr, List.map_map]
      congr 1
      exact List.map_congr_left fun f _ => pktToBForm_pktSubstVar H u b f
  | .th k fs => by
      simp only [pktSubstVar, pktSubstVar_mapSubst_eq_map, pktToBForm,
        pktToBForm_mapList_eq, bformSubstVar, subst_thBForm, List.map_map]
      congr 1
      exact List.map_congr_left fun f _ => pktToBForm_pktSubstVar H u b f

private theorem pformSubstBool_top (u : Nat) (b : Bool) :
    pformSubstBool u b PForm.top = PForm.top := rfl

private theorem pformSubstBool_neg (u : Nat) (b : Bool) (φ : PForm) :
    pformSubstBool u b φ.neg = (pformSubstBool u b φ).neg := rfl

private theorem pformSubstBool_and (u : Nat) (b : Bool) (φ ψ : PForm) :
    pformSubstBool u b (φ.and ψ) = (pformSubstBool u b φ).and (pformSubstBool u b ψ) := rfl

private theorem pformSubstBool_or (u : Nat) (b : Bool) (φ ψ : PForm) :
    pformSubstBool u b (φ.or ψ) = (pformSubstBool u b φ).or (pformSubstBool u b ψ) := rfl

private theorem pformSubstBool_pformOrList (u : Nat) (b : Bool) :
    ∀ xs : List PForm,
      pformSubstBool u b (pformOrList xs) = pformOrList (xs.map (pformSubstBool u b))
  | [] => rfl
  | x :: xs => by
      simp only [pformOrList, List.map_cons, pformSubstBool_or, pformSubstBool_pformOrList u b xs]

private theorem pformSubstBool_wrapImp (u : Nat) (b : Bool) :
    ∀ (Γ : List PForm) (φ : PForm),
      pformSubstBool u b (PForm.wrapImp Γ φ) =
        PForm.wrapImp (Γ.map (pformSubstBool u b)) (pformSubstBool u b φ)
  | [], _ => rfl
  | g :: gs, φ => by
      simp only [PForm.wrapImp, List.map_cons, List.foldr_cons, pformSubstBool, PForm.subst]
      congr 1
      exact pformSubstBool_wrapImp u b gs φ

private theorem ac02ToPForm_toAC_subst {n : Nat} (u : Fin n) (b : Bool) :
    ∀ φ : BForm (Fin n),
      ac02ToPForm (bformSubstVar u b φ).toAC = pformSubstBool u.val b (ac02ToPForm φ.toAC)
  | .cst false => rfl
  | .cst true => rfl
  | .var v => by
      dsimp only [bformSubstVar, BForm.subst, BForm.toAC, ac02ToPForm, pformSubstBool, PForm.subst]
      by_cases h : v = u
      · subst h; simp only [↓reduceIte]; cases b <;> rfl
      · have hval : v.val ≠ u.val := fun heq => h (Fin.ext heq)
        simp only [h, hval, ↓reduceIte]; rfl
  | .neg φ => congrArg PForm.neg (ac02ToPForm_toAC_subst u b φ)
  | .and φ ψ => by
      have h1 := ac02ToPForm_toAC_subst u b φ
      have h2 := ac02ToPForm_toAC_subst u b ψ
      dsimp only [bformSubstVar] at h1 h2
      simp only [bformSubstVar, BForm.subst, BForm.toAC, ac02ToPForm, ac02ToPForm.mapList,
        pformAndList, h1, h2]
      rfl
  | .or φ ψ => by
      have h1 := ac02ToPForm_toAC_subst u b φ
      have h2 := ac02ToPForm_toAC_subst u b ψ
      dsimp only [bformSubstVar] at h1 h2
      simp only [bformSubstVar, BForm.subst, BForm.toAC, ac02ToPForm, ac02ToPForm.mapList,
        pformOrList, h1, h2]
      rfl

/-- Exact commutation of `ac0SeqToPForm ∘ pktSeqToBSeq H` with `pktSeqSubstVar` and
`pformSubstBool`. -/
theorem ac0SeqToPForm_pktSeqSubstVar {n : Nat} (H : Nat) (u : Fin n) (b : Bool)
    (S : PKTSequent n) :
    ac0SeqToPForm (pktSeqToBSeq H (pktSeqSubstVar u b S)) =
      pformSubstBool u.val b (ac0SeqToPForm (pktSeqToBSeq H S)) := by
  simp only [ac0SeqToPForm, pktSeqToBSeq, bseq, pktSeqSubstVar, pformSubstBool_wrapImp,
    pformSubstBool_pformOrList, List.map_map]
  congr 1
  · exact List.map_congr_left fun f _ => by
      simp only [Function.comp_apply, pktToBForm_pktSubstVar, ac02ToPForm_toAC_subst]
  · congr 1
    exact List.map_congr_left fun f _ => by
      simp only [Function.comp_apply, pktToBForm_pktSubstVar, ac02ToPForm_toAC_subst]

/-! ### Variable-Occurrence Preservation for `ac0SeqToPForm ∘ pktSeqToBSeq` -/

private def bformOccursIn {n : Nat} (v : Fin n) : BForm (Fin n) → Bool
  | .cst _ => false
  | .var w => decide (v = w)
  | .neg φ => bformOccursIn v φ
  | .and φ ψ => bformOccursIn v φ || bformOccursIn v ψ
  | .or φ ψ => bformOccursIn v φ || bformOccursIn v ψ

private theorem occursIn_ac02ToPForm_toAC {n : Nat} (v : Nat) :
    ∀ φ : BForm (Fin n),
      (ac02ToPForm φ.toAC).occursIn v = true →
      ∃ hv : v < n, bformOccursIn ⟨v, hv⟩ φ = true
  | .cst false, h => by simp [BForm.toAC, ac02ToPForm, PForm.occursIn] at h
  | .cst true, h => by simp [BForm.toAC, ac02ToPForm, PForm.top, PForm.occursIn] at h
  | .var w, h => by
      simp only [BForm.toAC, ac02ToPForm, PForm.occursIn, decide_eq_true_eq] at h
      subst h
      exact ⟨w.isLt, by simp [bformOccursIn]⟩
  | .neg φ, h => by
      simp only [BForm.toAC, ac02ToPForm, PForm.neg, PForm.occursIn, Bool.or_false] at h
      exact occursIn_ac02ToPForm_toAC v φ h
  | .and φ ψ, h => by
      simp only [BForm.toAC, ac02ToPForm, ac02ToPForm.mapList, pformAndList, PForm.and, PForm.neg,
        PForm.top, PForm.occursIn, Bool.or_false, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · obtain ⟨hv, hb⟩ := occursIn_ac02ToPForm_toAC v φ h1
        exact ⟨hv, by simp only [bformOccursIn, hb, Bool.true_or]⟩
      · obtain ⟨hv, hb⟩ := occursIn_ac02ToPForm_toAC v ψ h2
        exact ⟨hv, by simp only [bformOccursIn, hb, Bool.or_true]⟩
  | .or φ ψ, h => by
      simp only [BForm.toAC, ac02ToPForm, ac02ToPForm.mapList, pformOrList, PForm.or, PForm.neg,
        PForm.occursIn, Bool.or_false, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · obtain ⟨hv, hb⟩ := occursIn_ac02ToPForm_toAC v φ h1
        exact ⟨hv, by simp only [bformOccursIn, hb, Bool.true_or]⟩
      · obtain ⟨hv, hb⟩ := occursIn_ac02ToPForm_toAC v ψ h2
        exact ⟨hv, by simp only [bformOccursIn, hb, Bool.or_true]⟩

private theorem bformOccursIn_addAux {n : Nat} (v : Fin n) :
    ∀ (c : BForm (Fin n)) (X Y : List (BForm (Fin n))) (b : BForm (Fin n)),
      b ∈ addAux c X Y → bformOccursIn v b = true →
      bformOccursIn v c = true ∨ (∃ x ∈ X, bformOccursIn v x = true) ∨
        (∃ y ∈ Y, bformOccursIn v y = true)
  | c, [], [], b, hb, hv => by rw [List.mem_singleton.mp hb] at hv; exact Or.inl hv
  | c, [], _ :: _, b, hb, hv => by rw [List.mem_singleton.mp hb] at hv; exact Or.inl hv
  | c, _ :: _, [], b, hb, hv => by rw [List.mem_singleton.mp hb] at hv; exact Or.inl hv
  | c, x :: xs, y :: ys, b, hb, hv => by
      simp only [addAux, List.mem_cons] at hb
      rcases hb with rfl | hb'
      · cases hx : bformOccursIn v x <;> cases hy : bformOccursIn v y <;> cases hc : bformOccursIn v c
        all_goals simp only [BForm.xor3, BForm.xor2, bformOccursIn, hx, hy, hc, Bool.or_false,
          Bool.false_or, Bool.or_true, Bool.true_or] at hv
        all_goals first
          | exact Or.inl rfl
          | exact Or.inr (Or.inl ⟨x, List.mem_cons_self, hx⟩)
          | exact Or.inr (Or.inr ⟨y, List.mem_cons_self, hy⟩)
          | cases hv
      · rcases bformOccursIn_addAux v (BForm.maj x y c) xs ys b hb' hv with hm | hx | hy
        · cases hxv : bformOccursIn v x <;> cases hyv : bformOccursIn v y <;> cases hcv : bformOccursIn v c
          all_goals simp only [BForm.maj, bformOccursIn, hxv, hyv, hcv, Bool.or_false,
            Bool.false_or, Bool.or_true, Bool.true_or] at hm
          all_goals first
            | exact Or.inl rfl
            | exact Or.inr (Or.inl ⟨x, List.mem_cons_self, hxv⟩)
            | exact Or.inr (Or.inr ⟨y, List.mem_cons_self, hyv⟩)
            | cases hm
        · obtain ⟨x', hx', hxv⟩ := hx
          exact Or.inr (Or.inl ⟨x', List.mem_cons_of_mem _ hx', hxv⟩)
        · obtain ⟨y', hy', hyv⟩ := hy
          exact Or.inr (Or.inr ⟨y', List.mem_cons_of_mem _ hy', hyv⟩)

private theorem bformOccursIn_countBits {n : Nat} (v : Fin n) (leaf : Nat → BForm (Fin n)) :
    ∀ (h off : Nat) (b : BForm (Fin n)),
      b ∈ countBits leaf h off → bformOccursIn v b = true →
      ∃ i, bformOccursIn v (leaf i) = true
  | 0, off, b, hb, hv => by
      rw [countBits, List.mem_singleton] at hb; subst hb; exact ⟨off, hv⟩
  | h + 1, off, b, hb, hv => by
      dsimp only [countBits, addBits] at hb
      rcases bformOccursIn_addAux v (.cst false) _ _ b hb hv with hc | hx | hy
      · simp [bformOccursIn] at hc
      · obtain ⟨x, hx, hxv⟩ := hx; exact bformOccursIn_countBits v leaf h off x hx hxv
      · obtain ⟨y, hy, hyv⟩ := hy; exact bformOccursIn_countBits v leaf h (off + 2 ^ h) y hy hyv

private theorem bformOccursIn_tt {n : Nat} (v : Fin n) :
    ∀ (X : List (BForm (Fin n))) (p : List Bool → Bool),
      bformOccursIn v (tt X p) = true → ∃ x ∈ X, bformOccursIn v x = true
  | [], p, h => by simp [tt, bformOccursIn] at h
  | x :: xs, p, h => by
      simp only [tt, bformOccursIn, Bool.or_eq_true] at h
      rcases h with (hx | ht) | (hx | hf)
      · exact ⟨x, List.mem_cons_self, hx⟩
      · obtain ⟨y, hy, hyv⟩ := bformOccursIn_tt v xs _ ht
        exact ⟨y, List.mem_cons_of_mem _ hy, hyv⟩
      · exact ⟨x, List.mem_cons_self, hx⟩
      · obtain ⟨y, hy, hyv⟩ := bformOccursIn_tt v xs _ hf
        exact ⟨y, List.mem_cons_of_mem _ hy, hyv⟩

private theorem bformOccursIn_foldAnd {n : Nat} (v : Fin n) :
    ∀ (bs : List (BForm (Fin n))),
      bformOccursIn v (foldAnd bs) = true → ∃ b ∈ bs, bformOccursIn v b = true
  | [], h => by simp [foldAnd, bformOccursIn] at h
  | b :: bs, h => by
      simp only [foldAnd, bformOccursIn, Bool.or_eq_true] at h
      rcases h with hb | hrest
      · exact ⟨b, List.mem_cons_self, hb⟩
      · obtain ⟨x, hx, hxv⟩ := bformOccursIn_foldAnd v bs hrest
        exact ⟨x, List.mem_cons_of_mem _ hx, hxv⟩

private theorem bformOccursIn_foldOr {n : Nat} (v : Fin n) :
    ∀ (bs : List (BForm (Fin n))),
      bformOccursIn v (foldOr bs) = true → ∃ b ∈ bs, bformOccursIn v b = true
  | [], h => by simp [foldOr, bformOccursIn] at h
  | b :: bs, h => by
      simp only [foldOr, bformOccursIn, Bool.or_eq_true] at h
      rcases h with hb | hrest
      · exact ⟨b, List.mem_cons_self, hb⟩
      · obtain ⟨x, hx, hxv⟩ := bformOccursIn_foldOr v bs hrest
        exact ⟨x, List.mem_cons_of_mem _ hx, hxv⟩

private theorem bformOccursIn_pktToBForm {n : Nat} (H : Nat) (v : Fin n) :
    ∀ φ : PKTFormula n, bformOccursIn v (pktToBForm H φ) = true → pktOccursIn v φ = true
  | .const _, h => by simp [pktToBForm, bformOccursIn] at h
  | .var w, h => by
      simp only [pktToBForm, bformOccursIn, decide_eq_true_eq] at h
      subst h; simp [pktOccursIn]
  | .neg φ, h => bformOccursIn_pktToBForm H v φ h
  | .andList fs, h => by
      simp only [pktToBForm, pktToBForm_mapList_eq] at h
      obtain ⟨b, hb, hbv⟩ := bformOccursIn_foldAnd v _ h
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
      exact anyOccurs_of_mem (bformOccursIn_pktToBForm H v f hbv) hf
  | .orList fs, h => by
      simp only [pktToBForm, pktToBForm_mapList_eq] at h
      obtain ⟨b, hb, hbv⟩ := bformOccursIn_foldOr v _ h
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
      exact anyOccurs_of_mem (bformOccursIn_pktToBForm H v f hbv) hf
  | .th k fs, h => by
      simp only [pktToBForm, pktToBForm_mapList_eq, thBForm] at h
      obtain ⟨x, hx, hxv⟩ := bformOccursIn_tt v _ (geP k) h
      obtain ⟨i, hi⟩ := bformOccursIn_countBits v _ H 0 x hx hxv
      have hmem : pktLeaf (fs.map (pktToBForm H)) i ∈ fs.map (pktToBForm H) := by
        dsimp only [pktLeaf]
        rcases Nat.lt_or_ge i (fs.map (pktToBForm H)).reverse.length with hlt | hge
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact List.mem_reverse.mp (List.getElem_mem hlt)
        · dsimp only [pktLeaf] at hi
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none] at hi
          simp [bformOccursIn] at hi
      obtain ⟨f, hf, hfeq⟩ := List.mem_map.mp hmem
      rw [← hfeq] at hi
      exact anyOccurs_of_mem (bformOccursIn_pktToBForm H v f hi) hf
where
  anyOccurs_of_mem {n : Nat} {v : Fin n} {f : PKTFormula n} (hfv : pktOccursIn v f = true) :
      ∀ {fs : List (PKTFormula n)}, f ∈ fs → pktOccursIn.anyOccurs v fs = true
    | [], hm => by cases hm
    | g :: gs, hm => by
        simp only [pktOccursIn.anyOccurs, Bool.or_eq_true]
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact Or.inl hfv
        · exact Or.inr (anyOccurs_of_mem hfv hm')

private theorem occursIn_ac0SeqToPForm_pktSeqToBSeq {n : Nat} (H : Nat) (S : PKTSequent n)
    (v : Nat) (hv : (ac0SeqToPForm (pktSeqToBSeq H S)).occursIn v = true) :
    ∃ hvn : v < n, pktSeqOccursIn ⟨v, hvn⟩ S = true := by
  have hwrap : ∀ (Γ : List PForm) (R : PForm),
      (PForm.wrapImp Γ R).occursIn v = true →
      (∃ g ∈ Γ, g.occursIn v = true) ∨ R.occursIn v = true := by
    intro Γ R
    induction Γ with
    | nil => intro h; exact Or.inr h
    | cons g gs ih =>
        intro h
        simp only [PForm.wrapImp, List.foldr_cons, PForm.occursIn, Bool.or_eq_true] at h
        rcases h with hg | hrest
        · exact Or.inl ⟨g, List.mem_cons_self, hg⟩
        · rcases ih hrest with ⟨g', hg', hv'⟩ | hR
          · exact Or.inl ⟨g', List.mem_cons_of_mem _ hg', hv'⟩
          · exact Or.inr hR
  have hor : ∀ (Δ : List PForm),
      (pformOrList Δ).occursIn v = true → ∃ d ∈ Δ, d.occursIn v = true := by
    intro Δ
    induction Δ with
    | nil => intro h; simp [pformOrList, PForm.occursIn] at h
    | cons d ds ih =>
        intro h
        simp only [pformOrList, PForm.or, PForm.neg, PForm.occursIn, Bool.or_false,
          Bool.or_eq_true] at h
        rcases h with hd | hrest
        · exact ⟨d, List.mem_cons_self, hd⟩
        · obtain ⟨d', hd', hv'⟩ := ih hrest
          exact ⟨d', List.mem_cons_of_mem _ hd', hv'⟩
  dsimp only [ac0SeqToPForm, pktSeqToBSeq, bseq] at hv
  rcases hwrap _ _ hv with ⟨g, hg, hgv⟩ | hR
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
    obtain ⟨hvn, hbf⟩ := occursIn_ac02ToPForm_toAC v _ hgv
    refine ⟨hvn, ?_⟩
    simp only [pktSeqOccursIn, Bool.or_eq_true, List.any_eq_true]
    exact Or.inl ⟨f, hf, bformOccursIn_pktToBForm H ⟨v, hvn⟩ f hbf⟩
  · obtain ⟨d, hd, hdv⟩ := hor _ hR
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
    obtain ⟨hvn, hbf⟩ := occursIn_ac02ToPForm_toAC v _ hdv
    refine ⟨hvn, ?_⟩
    simp only [pktSeqOccursIn, Bool.or_eq_true, List.any_eq_true]
    exact Or.inr ⟨f, hf, bformOccursIn_pktToBForm H ⟨v, hvn⟩ f hbf⟩

/-! ### Simulating `QTC0FregeProof` Steps in `QFregeProof` (`TC⁰-Frege + ∀-red ≤_p Frege + ∀-red`) -/

private theorem qsim_pktLeaf_ge {α : Type} (bs : List (BForm α)) {i : Nat} (hi : bs.length ≤ i) :
    pktLeaf bs i = .cst false := by
  dsimp only [pktLeaf]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_reverse]; exact hi)]
  rfl

private theorem qsim_pktLeaf_cons_at_len {α : Type} (b : BForm α) (bs : List (BForm α)) :
    pktLeaf (b :: bs) bs.length = b := by
  dsimp only [pktLeaf]
  rw [List.reverse_cons]
  have hlen : bs.reverse.length = bs.length := List.length_reverse
  rw [← hlen]
  exact getD_append_cons (.cst false) b [] bs.reverse

private theorem qsim_pktLeaf_cons_ne {α : Type} (b : BForm α) (bs : List (BForm α)) {i : Nat}
    (hne : i ≠ bs.length) : pktLeaf bs i = pktLeaf (b :: bs) i := by
  rcases Nat.lt_or_ge i bs.length with hlt | hge
  · dsimp only [pktLeaf]
    rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [List.length_reverse]; exact hlt)]
  · rw [qsim_pktLeaf_ge bs hge, qsim_pktLeaf_ge (b :: bs) (by simp only [List.length_cons]; omega)]

private theorem qsim_pktLeaf_size_le {α : Type} (bs : List (BForm α)) (i : Nat) :
    (pktLeaf bs i).size ≤ fsum bs + 1 := by
  dsimp only [pktLeaf]
  rcases Nat.lt_or_ge i bs.reverse.length with hlt | hge
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    have hmem : bs.reverse[i] ∈ bs := List.mem_reverse.mp (List.getElem_mem hlt)
    have hle := size_le_fsum_of_mem hmem
    simp only [Option.getD_some]; omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    simp only [Option.getD_none, BForm.size]; omega

private theorem qsim_countSizeOK {α : Type} (bs : List (BForm α)) {E_form : Nat}
    (hbs : fsum bs ≤ E_form) (H : Nat) :
    CountSizeOK (pktLeaf bs) H (2 * 78 ^ H * (E_form + 1)) :=
  countSizeOK_of_leaf (by omega)
    (fun i => Nat.le_trans (qsim_pktLeaf_size_le bs i) (by omega)) H

private theorem size_foldOr_le {α : Type} :
    ∀ bs : List (BForm α), (foldOr bs).size ≤ 2 * fsum bs + 1
  | [] => by simp [foldOr, BForm.size, fsum_nil]
  | b :: bs => by
      have ih := size_foldOr_le bs
      have hb := BForm.size_pos b
      simp only [foldOr, BForm.size, fsum_cons] at ih ⊢; omega

private theorem size_foldAnd_le {α : Type} :
    ∀ bs : List (BForm α), (foldAnd bs).size ≤ 2 * fsum bs + 1
  | [] => by simp [foldAnd, BForm.size, fsum_nil]
  | b :: bs => by
      have ih := size_foldAnd_le bs
      have hb := BForm.size_pos b
      simp only [foldAnd, BForm.size, fsum_cons] at ih ⊢; omega

private theorem qsim_derives_foldOr_of_rhs {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    {w : Nat} :
    ∀ (bs Δ : List (BForm (Fin n))) {k : Nat},
      Derives cnf [] w (bseq [] (bs ++ Δ)) k →
      4 * fsum bs + 2 * fsum Δ + 10 ≤ w →
      Derives cnf [] w (bseq [] (foldOr bs :: Δ)) (k + 5 * bs.length + 1)
  | [], Δ, _, h, hw => by
      dsimp only [foldOr]
      rw [List.nil_append] at h
      exact (Derives.struct h (fun _ hx => hx) (fun x hx => List.mem_cons_of_mem _ hx)
        (by simp only [fsum_cons, fsum_nil, BForm.size] at hw ⊢; omega)).steps_le (by omega)
  | b :: bs, Δ, k, h, hw => by
      have hfo := size_foldOr_le bs
      have h1 : Derives cnf [] w (bseq [] (bs ++ (b :: Δ))) (k + 1) :=
        Derives.struct h (fun _ hx => hx)
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_append_right _ List.mem_cons_self
            · rcases List.mem_append.mp hx' with h1' | h2'
              · exact List.mem_append_left _ h1'
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2'))
          (by simp only [fsum_append, fsum_cons, fsum_nil] at hw ⊢; omega)
      have h2 := qsim_derives_foldOr_of_rhs bs (b :: Δ) h1
        (by simp only [fsum_cons] at hw ⊢; omega)
      have h3 : Derives cnf [] w (bseq [] (BForm.or b (foldOr bs) :: (b :: Δ)))
          (k + 1 + 5 * bs.length + 1 + 1) :=
        Derives.orR₂ b (foldOr bs) h2
          (by simp only [fsum_cons, fsum_nil, BForm.size] at hw ⊢; omega)
      have h4 : Derives cnf [] w (bseq [] (b :: BForm.or b (foldOr bs) :: Δ))
          (k + 1 + 5 * bs.length + 1 + 2) :=
        Derives.struct h3 (fun _ hx => hx)
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp hx' with rfl | hx''
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx''))
          (by simp only [fsum_cons, fsum_nil, BForm.size] at hw ⊢; omega)
      have h5 : Derives cnf [] w (bseq [] (BForm.or b (foldOr bs) ::
          BForm.or b (foldOr bs) :: Δ)) (k + 1 + 5 * bs.length + 1 + 3) :=
        Derives.orR₁ b (foldOr bs) h4
          (by simp only [fsum_cons, fsum_nil, BForm.size] at hw ⊢; omega)
      have h6 : Derives cnf [] w (bseq [] (BForm.or b (foldOr bs) :: Δ))
          (k + 1 + 5 * bs.length + 1 + 4) :=
        Derives.struct h5 (fun _ hx => hx)
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_self
            · exact hx')
          (by simp only [fsum_cons, fsum_nil, BForm.size] at hw ⊢; omega)
      exact h6.steps_le (by simp only [List.length_cons]; omega)

private theorem qsim_derives_foldAnd_proj {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    {w : Nat} :
    ∀ (bs : List (BForm (Fin n))) (b : BForm (Fin n)), b ∈ bs →
      4 * fsum bs + 6 ≤ w →
      Derives cnf [] w (bseq [foldAnd bs] [b]) (2 * bs.length + 2)
  | [], _, hb, _ => by cases hb
  | x :: xs, b, hb, hw => by
      have hfa := size_foldAnd_le xs
      rcases List.mem_cons.mp hb with rfl | hb'
      · have hax := Derives.axRaw (cnf := cnf) (avail := []) (w := w) b
          (by simp only [fsum_cons] at hw; omega)
        exact (Derives.andL₁ b (foldAnd xs) hax
          (by simp only [fsum_cons, fsum_nil, BForm.size] at hw ⊢; omega)).steps_le
          (by simp only [List.length_cons]; omega)
      · have ih := qsim_derives_foldAnd_proj (cnf := cnf) (w := w) xs b hb'
          (by simp only [fsum_cons] at hw; omega)
        have hb_sz := size_le_fsum_of_mem hb'
        exact (Derives.andL₂ x (foldAnd xs) ih
          (by simp only [fsum_cons, fsum_nil, BForm.size] at hw ⊢; omega)).steps_le
          (by simp only [List.length_cons]; omega)

private theorem qsim_derives_foldOr_inj {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    {w : Nat} :
    ∀ (bs : List (BForm (Fin n))) (b : BForm (Fin n)), b ∈ bs →
      4 * fsum bs + 6 ≤ w →
      Derives cnf [] w (bseq [b] [foldOr bs]) (2 * bs.length + 2)
  | [], _, hb, _ => by cases hb
  | x :: xs, b, hb, hw => by
      have hfo := size_foldOr_le xs
      rcases List.mem_cons.mp hb with rfl | hb'
      · have hax := Derives.axRaw (cnf := cnf) (avail := []) (w := w) b
          (by simp only [fsum_cons] at hw; omega)
        exact (Derives.orR₁ b (foldOr xs) hax
          (by simp only [fsum_cons, fsum_nil, BForm.size] at hw ⊢; omega)).steps_le
          (by simp only [List.length_cons]; omega)
      · have ih := qsim_derives_foldOr_inj (cnf := cnf) (w := w) xs b hb'
          (by simp only [fsum_cons] at hw; omega)
        have hb_sz := size_le_fsum_of_mem hb'
        exact (Derives.orR₂ x (foldOr xs) ih
          (by simp only [fsum_cons, fsum_nil, BForm.size] at hw ⊢; omega)).steps_le
          (by simp only [List.length_cons]; omega)

private theorem qsim_thZeroR {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    {H E_form w : Nat} (bs : List (BForm (Fin n))) (hbs : fsum bs ≤ E_form)
    (hw : widthReq H (2 * 78 ^ H * (E_form + 1)) ≤ w) :
    Derives cnf [] w (bseq [] [thBForm H 0 bs]) (bacSteps H) := by
  let E_bit := 2 * 78 ^ H * (E_form + 1)
  change widthReq H E_bit ≤ w at hw
  let C := countBits (pktLeaf bs) H 0
  have hC_len : C.length = H + 1 := countBits_length (pktLeaf bs) H 0
  have hC_sz : ∀ x ∈ C, x.size ≤ E_bit := qsim_countSizeOK bs hbs H H (Nat.le_refl H) 0
  have eC : (varsFrom 0 (H + 1)).map (BForm.subst (atomσ C)) = C :=
    varsFrom_subst_eq (pre := []) (post := []) (by simp) rfl hC_len.symm
  have hge_sub : (geF (varsFrom 0 (H + 1)) 0).subst (atomσ C) = thBForm H 0 bs := by
    dsimp only [geF, thBForm]; rw [subst_tt, eC]
  have h78 := le_tmpl H
  refine bac (H := H) (E := E_bit) C [] [geF (varsFrom 0 (H + 1)) 0]
    rfl (by simp only [List.map_cons, List.map_nil, hge_sub])
    ?_ (by omega) hC_sz (fun _ h => by cases h)
    (fun x hx => by
      rw [List.mem_singleton.mp hx]
      exact size_tt_le _ (geP 0) (fun y hy => Nat.le_trans (varsFrom_size 0 (H + 1) y hy) (by omega))
        (by rw [varsFrom_length]; omega))
    (fun _ h => by cases h)
    (fun x hx => by
      rw [List.mem_singleton.mp hx]
      exact size_tt_le C (geP 0) hC_sz (by omega))
    (by simp only [List.length_cons, List.length_nil]; omega) hw
  intro vals _ _
  exact ⟨_, List.mem_singleton.mpr rfl, by
    rw [show geF (varsFrom 0 (H + 1)) 0 = tt (varsFrom 0 (H + 1)) (geP 0) from rfl, eval_tt]
    exact decide_eq_true (Nat.zero_le _)⟩

private theorem qsim_thEmptyL {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    {H E_form w : Nat} (k : Nat)
    (hw : widthReq H (2 * 78 ^ H * (E_form + 1)) ≤ w) :
    Derives cnf [] w (bseq [thBForm H (k + 1) []] [])
      (cstSteps (bacSteps H + 6) H + bacSteps H + 3) := by
  let E_bit := 2 * 78 ^ H * (E_form + 1)
  change widthReq H E_bit ≤ w at hw
  let C₀ : List (BForm (Fin n)) := countBits (pktLeaf []) H 0
  have hS₀ : CountSizeOK (pktLeaf ([] : List (BForm (Fin n)))) H E_bit :=
    qsim_countSizeOK [] (Nat.zero_le E_form) H
  have hC_len : C₀.length = H + 1 := countBits_length _ H 0
  have hC_sz : ∀ x ∈ C₀, x.size ≤ E_bit := hS₀ H (Nat.le_refl H) 0
  have hW := le_widthReq H E_bit
  have h_zero := frege_count_const (cnf := cnf) (avail := []) (w := w) (kL := 2)
    (pktLeaf ([] : List (BForm (Fin n)))) (fun _ => false) hS₀ hw H 0 (Nat.le_refl H)
    (fun i _ _ => ⟨fun hg => (by cases hg), fun _ => (by
      rw [qsim_pktLeaf_ge [] (Nat.zero_le i)]
      exact Derives.falseL List.mem_cons_self
        (by simp only [fsum_cons, fsum_nil, BForm.size]; omega))⟩)
  rw [cntRange_false, show 2 + bacSteps H + 4 = bacSteps H + 6 by omega] at h_zero
  have eC : (varsFrom 0 (H + 1)).map (BForm.subst (atomσ C₀)) = C₀ :=
    varsFrom_subst_eq (pre := []) (post := []) (by simp) rfl hC_len.symm
  have hge_sub : (geF (varsFrom 0 (H + 1)) (k + 1)).subst (atomσ C₀) = thBForm H (k + 1) [] := by
    dsimp only [geF, thBForm]; rw [subst_tt, eC]
  have h_eq_sz : (eqF C₀ 0).size ≤ ttSize H E_bit :=
    size_tt_le C₀ (fun bs => decide (bval bs = 0)) hC_sz (by omega)
  have h_ge_sz : (thBForm H (k + 1) ([] : List (BForm (Fin n)))).size ≤ ttSize H E_bit :=
    size_tt_le C₀ (geP (k + 1)) hC_sz (by omega)
  have h78 := le_tmpl H
  have h_contra : Derives cnf [] w (bseq [eqF C₀ 0, thBForm H (k + 1) []] []) (bacSteps H) := by
    refine bac (H := H) (E := E_bit) C₀
      [eqF (varsFrom 0 (H + 1)) 0, geF (varsFrom 0 (H + 1)) (k + 1)] []
      (by simp only [List.map_cons, List.map_nil, subst_eqF, hge_sub, eC]) rfl
      ?_ (by omega) hC_sz
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact size_tt_le _ (fun bs => decide (bval bs = 0))
            (fun y hy => Nat.le_trans (varsFrom_size 0 (H + 1) y hy) (by omega))
            (by rw [varsFrom_length]; omega)
        · rw [List.mem_singleton.mp hx']
          exact size_tt_le _ (geP (k + 1))
            (fun y hy => Nat.le_trans (varsFrom_size 0 (H + 1) y hy) (by omega))
            (by rw [varsFrom_length]; omega))
      (fun _ h => by cases h)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact h_eq_sz
        · rw [List.mem_singleton.mp hx']; exact h_ge_sz)
      (fun _ h => by cases h)
      (by simp only [List.length_cons, List.length_nil]; omega) hw
    intro vals _ hΓ
    exfalso
    have h1 := hΓ _ List.mem_cons_self
    have h2 := hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [eval_eqF, decide_eq_true_eq] at h1
    rw [show geF (varsFrom 0 (H + 1)) (k + 1) = tt (varsFrom 0 (H + 1)) (geP (k + 1)) from rfl,
      eval_tt, geP, decide_eq_true_eq] at h2
    omega
  have h_zero' : Derives cnf [] w (bseq [thBForm H (k + 1) []] [eqF C₀ 0])
      (cstSteps (bacSteps H + 6) H + 1) :=
    Derives.struct h_zero (fun _ h => by cases h) (fun _ h => h)
      (by simp only [fsum_cons, fsum_nil]; omega)
  exact (Derives.mp (eqF C₀ 0) h_zero' h_contra
    (by simp only [fsum_cons, fsum_nil]; omega)).steps_le (by omega)

private theorem qsim_thCons_core {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    {H E_form w : Nat} (k : Nat) (b : BForm (Fin n)) (bs : List (BForm (Fin n)))
    (hlen : bs.length < 2 ^ H) (hbs : b.size + fsum bs ≤ E_form)
    (hw : widthReq H (2 * 78 ^ H * (E_form + 1)) ≤ w) :
    Derives cnf [] w (bseq [thBForm H (k + 1) (b :: bs)] [b, thBForm H (k + 1) bs])
        ((H + 2) * (bacSteps H + 3)) ∧
      Derives cnf [] w (bseq [thBForm H (k + 1) (b :: bs)] [thBForm H k bs])
        ((H + 2) * (bacSteps H + 3)) ∧
      Derives cnf [] w (bseq [b, thBForm H k bs] [thBForm H (k + 1) (b :: bs)])
        ((H + 2) * (bacSteps H + 3)) ∧
      Derives cnf [] w (bseq [thBForm H (k + 1) bs] [thBForm H (k + 1) (b :: bs)])
        ((H + 2) * (bacSteps H + 3)) := by
  let E_bit := 2 * 78 ^ H * (E_form + 1)
  change widthReq H E_bit ≤ w at hw
  have hE1 : 1 ≤ E_bit :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (by omega)
  have hb_E : b.size ≤ E_bit := by
    have hp : 1 * (E_form + 1) ≤ 2 * 78 ^ H * (E_form + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
    dsimp only [E_bit]; omega
  have hS : CountSizeOK (pktLeaf bs) H E_bit := qsim_countSizeOK bs (by omega) H
  have hS' : CountSizeOK (pktLeaf (b :: bs)) H E_bit :=
    qsim_countSizeOK (b :: bs) (by simp only [fsum_cons]; omega) H
  let C := countBits (pktLeaf bs) H 0
  let C' := countBits (pktLeaf (b :: bs)) H 0
  have hC_len : C.length = H + 1 := countBits_length _ H 0
  have hC'_len : C'.length = H + 1 := countBits_length _ H 0
  have hC_sz : ∀ x ∈ C, x.size ≤ E_bit := hS H (Nat.le_refl H) 0
  have hC'_sz : ∀ x ∈ C', x.size ≤ E_bit := hS' H (Nat.le_refl H) 0
  have hW := le_widthReq H E_bit
  have hTT := le_ttSize H E_bit
  have h78 := le_tmpl H
  have h161 := le_tmplSize H
  have h_inc : Derives cnf [] w (bseq [] [relF (.cst false) b C C'])
      ((H + 1) * (bacSteps H + 2)) := by
    have h0 := frege_count_inc_single_bit (cnf := cnf) (avail := []) (w := w)
      (pktLeaf bs) (pktLeaf (b :: bs)) bs.length hS hS' hw H 0 (Nat.le_refl H)
      (Nat.zero_le _) (by omega) (fun i _ _ hne => qsim_pktLeaf_cons_ne b bs hne)
    rw [qsim_pktLeaf_ge bs (Nat.le_refl _), qsim_pktLeaf_cons_at_len] at h0
    exact h0
  let atoms := b :: (C ++ C')
  have hatoms_len : atoms.length ≤ 3 * H + 5 := by
    dsimp only [atoms]; simp only [List.length_cons, List.length_append, hC_len, hC'_len]; omega
  have hatoms_sz : ∀ x ∈ atoms, x.size ≤ E_bit := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hb_E
    · rcases List.mem_append.mp hx' with h1 | h2
      · exact hC_sz x h1
      · exact hC'_sz x h2
  have eb : (BForm.var 0).subst (atomσ atoms) = b := rfl
  have eC : (varsFrom 1 (H + 1)).map (BForm.subst (atomσ atoms)) = C :=
    varsFrom_subst_eq (pre := [b]) (post := C')
      (by simp only [atoms, List.cons_append, List.nil_append]) rfl hC_len.symm
  have eC' : (varsFrom (H + 2) (H + 1)).map (BForm.subst (atomσ atoms)) = C' :=
    varsFrom_subst_eq (pre := b :: C) (post := [])
      (by simp only [atoms, List.append_nil, List.cons_append])
      (by simp only [List.length_cons, hC_len]) hC'_len.symm
  let relT : BForm Nat :=
    relF (.cst false) (.var 0) (varsFrom 1 (H + 1)) (varsFrom (H + 2) (H + 1))
  have hrelT_sub : relT.subst (atomσ atoms) = relF (.cst false) b C C' := by
    dsimp only [relT]; rw [subst_relF, eb, eC, eC']; rfl
  have hge_sub_C : ∀ u, (geF (varsFrom 1 (H + 1)) u).subst (atomσ atoms) = thBForm H u bs :=
    fun u => by dsimp only [geF, thBForm]; rw [subst_tt, eC]
  have hge_sub_C' : ∀ u, (geF (varsFrom (H + 2) (H + 1)) u).subst (atomσ atoms) =
      thBForm H u (b :: bs) :=
    fun u => by dsimp only [geF, thBForm]; rw [subst_tt, eC']
  have hvar_sz : ∀ off len, ∀ y ∈ varsFrom off len, y.size ≤ 1 := varsFrom_size
  have hrelT_sz : relT.size ≤ tmplSize H :=
    size_relF_le _ _ _ _ (by simp [BForm.size]; omega) (by simp [BForm.size]; omega)
      (fun y hy => Nat.le_trans (hvar_sz _ _ y hy) (by omega))
      (fun y hy => Nat.le_trans (hvar_sz _ _ y hy) (by omega))
      (by rw [varsFrom_length, varsFrom_length]; omega)
  have hrel_sz : (relF (.cst false) b C C').size ≤ ttSize H E_bit :=
    size_relF_le _ _ _ _ (by simp [BForm.size]; omega) hb_E hC_sz hC'_sz (by omega)
  have hgeT_C : ∀ u, (geF (varsFrom 1 (H + 1)) u).size ≤ tmplSize H := fun u =>
    size_tt_le _ (geP u) (fun y hy => Nat.le_trans (hvar_sz _ _ y hy) (by omega))
      (by rw [varsFrom_length]; omega)
  have hgeT_C' : ∀ u, (geF (varsFrom (H + 2) (H + 1)) u).size ≤ tmplSize H := fun u =>
    size_tt_le _ (geP u) (fun y hy => Nat.le_trans (hvar_sz _ _ y hy) (by omega))
      (by rw [varsFrom_length]; omega)
  have hge_C : ∀ u, (thBForm H u bs).size ≤ ttSize H E_bit := fun u =>
    size_tt_le C (geP u) hC_sz (by omega)
  have hge_C' : ∀ u, (thBForm H u (b :: bs)).size ≤ ttSize H E_bit := fun u =>
    size_tt_le C' (geP u) hC'_sz (by omega)
  have hb_tt : b.size ≤ ttSize H E_bit := by omega
  have hvar0_tm : (BForm.var (0 : Nat)).size ≤ tmplSize H := by simp only [BForm.size]; omega
  have hstep_le : (H + 1) * (bacSteps H + 2) + bacSteps H + 4 ≤ (H + 2) * (bacSteps H + 3) := by
    have hm : (H + 1) * (bacSteps H + 3) = (H + 1) * (bacSteps H + 2) + (H + 1) := by
      rw [show bacSteps H + 3 = (bacSteps H + 2) + 1 by omega, Nat.mul_add, Nat.mul_one]
    have hsucc : (H + 2) * (bacSteps H + 3) = (H + 1) * (bacSteps H + 3) + (bacSteps H + 3) := by
      rw [show H + 2 = (H + 1) + 1 by omega, Nat.succ_mul]
    rw [hsucc, hm]; omega
  have cutRel : ∀ Γ Δ, fsum Γ + fsum Δ + ttSize H E_bit + 2 ≤ w →
      Derives cnf [] w (bseq (relF (.cst false) b C C' :: Γ) Δ) (bacSteps H) →
      Derives cnf [] w (bseq Γ Δ) ((H + 2) * (bacSteps H + 3)) := by
    intro Γ Δ hwd hbac
    have h1 : Derives cnf [] w (bseq Γ [relF (.cst false) b C C']) ((H + 1) * (bacSteps H + 2) + 1) :=
      Derives.struct h_inc (fun _ h => by cases h) (fun _ h => h)
        (by simp only [fsum_cons, fsum_nil]; omega)
    exact (Derives.mp (relF (.cst false) b C C') h1 hbac
      (by simp only [fsum_cons]; omega)).steps_le (by omega)
  have hL1 : Derives cnf [] w
      (bseq [relF (.cst false) b C C', thBForm H (k + 1) (b :: bs)] [b, thBForm H (k + 1) bs])
      (bacSteps H) := by
    refine bac (H := H) (E := E_bit) atoms
      [relT, geF (varsFrom (H + 2) (H + 1)) (k + 1)] [.var 0, geF (varsFrom 1 (H + 1)) (k + 1)]
      (by simp only [List.map_cons, List.map_nil, hrelT_sub, hge_sub_C'])
      (by simp only [List.map_cons, List.map_nil, eb, hge_sub_C])
      ?_ hatoms_len hatoms_sz
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | h'
        · exact hrelT_sz
        · rw [List.mem_singleton.mp h']; exact hgeT_C' _)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | h'
        · exact hvar0_tm
        · rw [List.mem_singleton.mp h']; exact hgeT_C _)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | h'
        · exact hrel_sz
        · rw [List.mem_singleton.mp h']; exact hge_C' _)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | h'
        · exact hb_tt
        · rw [List.mem_singleton.mp h']; exact hge_C _)
      (by simp only [List.length_cons, List.length_nil]; omega) hw
    intro vals _ hΓ
    have hr := hΓ _ List.mem_cons_self
    have hg := hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
    dsimp only [relT] at hr; rw [eval_relF, decide_eq_true_eq] at hr
    rw [show geF (varsFrom (H + 2) (H + 1)) (k + 1) = tt _ (geP (k + 1)) from rfl,
      eval_tt, geP, decide_eq_true_eq] at hg
    cases hb0 : asg vals 0 with
    | true => exact ⟨_, List.mem_cons_self, hb0⟩
    | false =>
        refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        rw [show geF (varsFrom 1 (H + 1)) (k + 1) = tt _ (geP (k + 1)) from rfl,
          eval_tt, geP, decide_eq_true_eq]
        simp only [BForm.eval, Bool.toNat_false] at hr; rw [hb0, Bool.toNat_false] at hr; omega
  have hL2 : Derives cnf [] w
      (bseq [relF (.cst false) b C C', thBForm H (k + 1) (b :: bs)] [thBForm H k bs])
      (bacSteps H) := by
    refine bac (H := H) (E := E_bit) atoms
      [relT, geF (varsFrom (H + 2) (H + 1)) (k + 1)] [geF (varsFrom 1 (H + 1)) k]
      (by simp only [List.map_cons, List.map_nil, hrelT_sub, hge_sub_C'])
      (by simp only [List.map_cons, List.map_nil, hge_sub_C])
      ?_ hatoms_len hatoms_sz
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | h'
        · exact hrelT_sz
        · rw [List.mem_singleton.mp h']; exact hgeT_C' _)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hgeT_C _)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | h'
        · exact hrel_sz
        · rw [List.mem_singleton.mp h']; exact hge_C' _)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hge_C _)
      (by simp only [List.length_cons, List.length_nil]; omega) hw
    intro vals _ hΓ
    have hr := hΓ _ List.mem_cons_self
    have hg := hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
    dsimp only [relT] at hr; rw [eval_relF, decide_eq_true_eq] at hr
    rw [show geF (varsFrom (H + 2) (H + 1)) (k + 1) = tt _ (geP (k + 1)) from rfl,
      eval_tt, geP, decide_eq_true_eq] at hg
    refine ⟨_, List.mem_cons_self, ?_⟩
    rw [show geF (varsFrom 1 (H + 1)) k = tt _ (geP k) from rfl, eval_tt, geP, decide_eq_true_eq]
    have hb_le := Bool.toNat_le (asg vals 0)
    simp only [BForm.eval, Bool.toNat_false] at hr; omega
  have hR1 : Derives cnf [] w
      (bseq [relF (.cst false) b C C', b, thBForm H k bs] [thBForm H (k + 1) (b :: bs)])
      (bacSteps H) := by
    refine bac (H := H) (E := E_bit) atoms
      [relT, .var 0, geF (varsFrom 1 (H + 1)) k] [geF (varsFrom (H + 2) (H + 1)) (k + 1)]
      (by simp only [List.map_cons, List.map_nil, hrelT_sub, eb, hge_sub_C])
      (by simp only [List.map_cons, List.map_nil, hge_sub_C'])
      ?_ hatoms_len hatoms_sz
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact hrelT_sz
        · rcases List.mem_cons.mp hx1 with rfl | hx2
          · exact hvar0_tm
          · rw [List.mem_singleton.mp hx2]; exact hgeT_C _)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hgeT_C' _)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact hrel_sz
        · rcases List.mem_cons.mp hx1 with rfl | hx2
          · exact hb_tt
          · rw [List.mem_singleton.mp hx2]; exact hge_C _)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hge_C' _)
      (by simp only [List.length_cons, List.length_nil]; omega) hw
    intro vals _ hΓ
    have hr := hΓ _ List.mem_cons_self
    have hb0 := hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hg := hΓ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    dsimp only [relT] at hr; rw [eval_relF, decide_eq_true_eq] at hr
    rw [show geF (varsFrom 1 (H + 1)) k = tt _ (geP k) from rfl, eval_tt, geP, decide_eq_true_eq] at hg
    refine ⟨_, List.mem_cons_self, ?_⟩
    rw [show geF (varsFrom (H + 2) (H + 1)) (k + 1) = tt _ (geP (k + 1)) from rfl,
      eval_tt, geP, decide_eq_true_eq]
    simp only [BForm.eval, Bool.toNat_false] at hr hb0; rw [hb0, Bool.toNat_true] at hr; omega
  have hR2 : Derives cnf [] w
      (bseq [relF (.cst false) b C C', thBForm H (k + 1) bs] [thBForm H (k + 1) (b :: bs)])
      (bacSteps H) := by
    refine bac (H := H) (E := E_bit) atoms
      [relT, geF (varsFrom 1 (H + 1)) (k + 1)] [geF (varsFrom (H + 2) (H + 1)) (k + 1)]
      (by simp only [List.map_cons, List.map_nil, hrelT_sub, hge_sub_C])
      (by simp only [List.map_cons, List.map_nil, hge_sub_C'])
      ?_ hatoms_len hatoms_sz
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | h'
        · exact hrelT_sz
        · rw [List.mem_singleton.mp h']; exact hgeT_C _)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hgeT_C' _)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | h'
        · exact hrel_sz
        · rw [List.mem_singleton.mp h']; exact hge_C _)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hge_C' _)
      (by simp only [List.length_cons, List.length_nil]; omega) hw
    intro vals _ hΓ
    have hr := hΓ _ List.mem_cons_self
    have hg := hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
    dsimp only [relT] at hr; rw [eval_relF, decide_eq_true_eq] at hr
    rw [show geF (varsFrom 1 (H + 1)) (k + 1) = tt _ (geP (k + 1)) from rfl,
      eval_tt, geP, decide_eq_true_eq] at hg
    refine ⟨_, List.mem_cons_self, ?_⟩
    rw [show geF (varsFrom (H + 2) (H + 1)) (k + 1) = tt _ (geP (k + 1)) from rfl,
      eval_tt, geP, decide_eq_true_eq]
    simp only [BForm.eval, Bool.toNat_false] at hr; omega
  exact ⟨cutRel _ _ (by simp only [fsum_cons, fsum_nil]; have := hge_C (k + 1); have := hge_C' (k + 1); omega) hL1,
    cutRel _ _ (by simp only [fsum_cons, fsum_nil]; have := hge_C k; have := hge_C' (k + 1); omega) hL2,
    cutRel _ _ (by simp only [fsum_cons, fsum_nil]; have := hge_C k; have := hge_C' (k + 1); omega) hR1,
    cutRel _ _ (by simp only [fsum_cons, fsum_nil]; have := hge_C (k + 1); have := hge_C' (k + 1); omega) hR2⟩

private theorem qef_ac0_struct {Φ : PCNF} {avail : List PForm} {W : Nat} (hW : 1 ≤ W)
    {S : AC0Sequent (pcnfVarBound Φ)} {Γ' Δ' : List (AC02Formula (pcnfVarBound Φ))}
    (hS_av : ac0SeqToPForm S ∈ avail)
    (hL : ∀ x ∈ S.lhs, x ∈ Γ') (hR : ∀ x ∈ S.rhs, x ∈ Δ')
    (hG : Γ'.all AC02Formula.hasNoXor = true) (hD : Δ'.all AC02Formula.hasNoXor = true)
    (hS_sz : S.size ≤ W) (hT_sz : (⟨Γ', Δ'⟩ : AC0Sequent (pcnfVarBound Φ)).size ≤ W) :
    QEFDerives Φ (pcnfVarBound Φ) [] avail (ac0SeqToPForm ⟨Γ', Δ'⟩)
      (10 ^ 12 * schemaMaxTree * (W + 4) ^ 6) := by
  have hv : (AC0FregeStep.struct 0 Γ' Δ').isValid (pcnfToCNF Φ) [S] = true := by
    simp only [AC0FregeStep.isValid, List.getElem?_cons_zero, Bool.and_eq_true,
      listSubsetBool_eq_true_iff]
    exact ⟨⟨⟨hL, hR⟩, hG⟩, hD⟩
  have h := ac0FregeStep_to_qefDerives (Φ := Φ) (prev := [S]) (.struct 0 Γ' Δ') hv hW hT_sz
    (fun T hT => by rw [List.mem_singleton.mp hT]; exact hS_sz)
  exact h.mono (fun x hx => by rw [List.map_singleton, List.mem_singleton] at hx; rw [hx]; exact hS_av)
    (Nat.le_refl _)

private theorem qef_ac0_cut {Φ : PCNF} {avail : List PForm} {W : Nat} (hW : 1 ≤ W)
    (φ : AC02Formula (pcnfVarBound Φ)) (Γ Δ : List (AC02Formula (pcnfVarBound Φ)))
    (h1 : ac0SeqToPForm ⟨Γ, φ :: Δ⟩ ∈ avail) (h2 : ac0SeqToPForm ⟨φ :: Γ, Δ⟩ ∈ avail)
    (hsz1 : (⟨Γ, φ :: Δ⟩ : AC0Sequent (pcnfVarBound Φ)).size ≤ W)
    (hsz2 : (⟨φ :: Γ, Δ⟩ : AC0Sequent (pcnfVarBound Φ)).size ≤ W) :
    QEFDerives Φ (pcnfVarBound Φ) [] avail (ac0SeqToPForm ⟨Γ, Δ⟩)
      (10 ^ 12 * schemaMaxTree * (W + 4) ^ 6) := by
  let prev : List (AC0Sequent (pcnfVarBound Φ)) := [⟨Γ, φ :: Δ⟩, ⟨φ :: Γ, Δ⟩]
  have hv : (AC0FregeStep.cut 0 1 φ Γ Δ).isValid (pcnfToCNF Φ) prev = true := by
    simp [AC0FregeStep.isValid, prev]
  have hsz_c : (⟨Γ, Δ⟩ : AC0Sequent (pcnfVarBound Φ)).size ≤ W := by
    simp only [AC0Sequent.size, AC02Formula.size.sumSize] at hsz1 ⊢; omega
  have h := ac0FregeStep_to_qefDerives (Φ := Φ) (prev := prev) (.cut 0 1 φ Γ Δ) hv hW hsz_c
    (fun T hT => by
      rcases List.mem_cons.mp hT with rfl | hT'
      · exact hsz1
      · rw [List.mem_singleton.mp hT']; exact hsz2)
  exact h.mono (fun x hx => by
    simp only [prev, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption) (Nat.le_refl _)

private theorem qef_bseq_cutGen {Φ : PCNF} {avail : List PForm} {W c₁ c₂ : Nat} (hW : 1 ≤ W)
    (φ : BForm (Fin (pcnfVarBound Φ)))
    {Γ₁ Δ₁ Γ₂ Δ₂ Γ Δ : List (BForm (Fin (pcnfVarBound Φ)))}
    (h₁ : QEFDerives Φ (pcnfVarBound Φ) [] avail (ac0SeqToPForm (bseq Γ₁ Δ₁)) c₁)
    (h₂ : QEFDerives Φ (pcnfVarBound Φ) [] avail (ac0SeqToPForm (bseq Γ₂ Δ₂)) c₂)
    (hG1 : ∀ x ∈ Γ₁, x ∈ Γ) (hD1 : ∀ x ∈ Δ₁, x = φ ∨ x ∈ Δ)
    (hG2 : ∀ x ∈ Γ₂, x = φ ∨ x ∈ Γ) (hD2 : ∀ x ∈ Δ₂, x ∈ Δ)
    (hsz1 : fsum Γ₁ + fsum Δ₁ + 1 ≤ W) (hsz2 : fsum Γ₂ + fsum Δ₂ + 1 ≤ W)
    (hszC : φ.size + fsum Γ + fsum Δ + 1 ≤ W) :
    QEFDerives Φ (pcnfVarBound Φ) [] avail (ac0SeqToPForm (bseq Γ Δ))
      (c₁ + c₂ + 3 * (10 ^ 12 * schemaMaxTree * (W + 4) ^ 6)) := by
  let S₁ := bseq Γ₁ Δ₁
  let S₂ := bseq Γ₂ Δ₂
  let T₁ := bseq Γ (φ :: Δ)
  let T₂ := bseq (φ :: Γ) Δ
  have h1' : QEFDerives Φ (pcnfVarBound Φ) [] (ac0SeqToPForm S₁ :: avail) (ac0SeqToPForm T₁)
      (10 ^ 12 * schemaMaxTree * (W + 4) ^ 6) :=
    qef_ac0_struct hW List.mem_cons_self
      (fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact List.mem_map_of_mem (hG1 a ha))
      (fun x hx => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        rcases hD1 a ha with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hm))
      (all_hasNoXor_map_toAC Γ) (all_hasNoXor_map_toAC (φ :: Δ))
      (by rw [bseq_size]; omega)
      (by simp only [AC0Sequent.size, sumSize_map_toAC, fsum_cons]; omega)
  have h2' : QEFDerives Φ (pcnfVarBound Φ) [] (ac0SeqToPForm S₂ :: ac0SeqToPForm T₁ :: avail)
      (ac0SeqToPForm T₂) (10 ^ 12 * schemaMaxTree * (W + 4) ^ 6) :=
    qef_ac0_struct hW List.mem_cons_self
      (fun x hx => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        rcases hG2 a ha with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hm))
      (fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact List.mem_map_of_mem (hD2 a ha))
      (all_hasNoXor_map_toAC (φ :: Γ)) (all_hasNoXor_map_toAC Δ)
      (by rw [bseq_size]; omega)
      (by simp only [AC0Sequent.size, sumSize_map_toAC, fsum_cons]; omega)
  have hcut := qef_ac0_cut (Φ := Φ)
    (avail := ac0SeqToPForm T₂ :: ac0SeqToPForm S₂ :: ac0SeqToPForm T₁ :: avail) hW
    φ.toAC (Γ.map BForm.toAC) (Δ.map BForm.toAC)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) List.mem_cons_self
    (by show T₁.size ≤ W; rw [bseq_size]; simp only [fsum_cons]; omega)
    (by show T₂.size ≤ W; rw [bseq_size]; simp only [fsum_cons]; omega)
  have hstep1 := QEFDerives.chain h₁ h1'
  have hstep2 := QEFDerives.chain hstep1
    (QEFDerives.chain (h₂.mono (fun _ hx => List.mem_cons_of_mem _ hx) (Nat.le_refl _))
      (QEFDerives.chain h2' hcut))
  exact hstep2.mono (fun _ hx => hx) (by omega)

private theorem qef_ac0_foldAndR {Φ : PCNF} {avail : List PForm} {W : Nat} (hW : 1 ≤ W)
    (Γ Δ : List (BForm (Fin (pcnfVarBound Φ)))) :
    ∀ bs : List (BForm (Fin (pcnfVarBound Φ))),
      (∀ b ∈ bs, ac0SeqToPForm (bseq Γ (b :: Δ)) ∈ avail) →
      fsum Γ + 2 * fsum bs + fsum Δ + 4 ≤ W →
      QEFDerives Φ (pcnfVarBound Φ) [] avail (ac0SeqToPForm (bseq Γ (foldAnd bs :: Δ)))
        ((2 * bs.length + 2) * (10 ^ 12 * schemaMaxTree * (W + 4) ^ 6))
  | [], _, hsz => by
      have hv : (AC0FregeStep.constTrueR : AC0FregeStep (pcnfVarBound Φ)).isValid (pcnfToCNF Φ) [] = true := rfl
      have h1 := ac0FregeStep_to_qefDerives (Φ := Φ) (prev := []) .constTrueR hv hW
        (by simp [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
        (fun _ h => by cases h)
      have h2 : QEFDerives Φ (pcnfVarBound Φ) []
          (ac0SeqToPForm (⟨[], [.const true]⟩ : AC0Sequent (pcnfVarBound Φ)) :: avail)
          (ac0SeqToPForm (bseq Γ (.cst true :: Δ)))
          (10 ^ 12 * schemaMaxTree * (W + 4) ^ 6) :=
        qef_ac0_struct hW List.mem_cons_self (fun _ h => by cases h)
          (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
          (all_hasNoXor_map_toAC Γ) (all_hasNoXor_map_toAC (.cst true :: Δ))
          (by simp [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
          (by simp only [AC0Sequent.size, sumSize_map_toAC, fsum_cons, BForm.size]; omega)
      have hch := QEFDerives.chain (h1.mono (fun _ h => by cases h) (Nat.le_refl _)) h2
      refine hch.mono (fun _ h => h) ?_
      simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, Nat.add_mul, Nat.one_mul]; omega
  | b :: bs, hav, hsz => by
      have hfa := size_foldAnd_le bs
      have hb_pos := BForm.size_pos b
      have ih := qef_ac0_foldAndR hW Γ Δ bs
        (fun x hx => hav x (List.mem_cons_of_mem _ hx))
        (by simp only [fsum_cons] at hsz ⊢; omega)
      let prev : List (AC0Sequent (pcnfVarBound Φ)) :=
        [bseq Γ (b :: Δ), bseq Γ (foldAnd bs :: Δ)]
      have hv : (AC0FregeStep.andR [0, 1] [b.toAC, (foldAnd bs).toAC]
          (Γ.map BForm.toAC) (Δ.map BForm.toAC)).isValid (pcnfToCNF Φ) prev = true := by
        simp only [AC0FregeStep.isValid, prev, bseq, List.length_cons, List.length_nil, decide_true,
          all_hasNoXor_map_toAC, List.zip_cons_cons, List.zip_nil_right, List.all_cons,
          List.all_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, List.map_cons,
          BForm.toAC_hasNoXor, Bool.and_self]
      have hstep := ac0FregeStep_to_qefDerives (Φ := Φ) (prev := prev)
        (.andR [0, 1] [b.toAC, (foldAnd bs).toAC] (Γ.map BForm.toAC) (Δ.map BForm.toAC))
        hv hW
        (by
          show (bseq Γ (BForm.and b (foldAnd bs) :: Δ)).size ≤ W
          rw [bseq_size]; simp only [fsum_cons, BForm.size] at hsz ⊢; omega)
        (fun T hT => by
          rcases List.mem_cons.mp hT with rfl | hT'
          · rw [bseq_size]; simp only [fsum_cons] at hsz ⊢; omega
          · rw [List.mem_singleton.mp hT', bseq_size]; simp only [fsum_cons] at hsz ⊢; omega)
      have hch := QEFDerives.chain ih (hstep.mono (fun x hx => by
        simp only [prev, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact List.mem_cons_of_mem _ (hav b List.mem_cons_self)
        · exact List.mem_cons_self) (Nat.le_refl _))
      refine hch.mono (fun _ h => h) ?_
      simp only [List.length_cons, Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega

private theorem qef_ac0_foldOrL {Φ : PCNF} {avail : List PForm} {W : Nat} (hW : 1 ≤ W)
    (Γ Δ : List (BForm (Fin (pcnfVarBound Φ)))) :
    ∀ bs : List (BForm (Fin (pcnfVarBound Φ))),
      (∀ b ∈ bs, ac0SeqToPForm (bseq (b :: Γ) Δ) ∈ avail) →
      fsum Γ + 2 * fsum bs + fsum Δ + 4 ≤ W →
      QEFDerives Φ (pcnfVarBound Φ) [] avail (ac0SeqToPForm (bseq (foldOr bs :: Γ) Δ))
        ((2 * bs.length + 2) * (10 ^ 12 * schemaMaxTree * (W + 4) ^ 6))
  | [], _, hsz => by
      have hv : (AC0FregeStep.constFalseL : AC0FregeStep (pcnfVarBound Φ)).isValid (pcnfToCNF Φ) [] = true := rfl
      have h1 := ac0FregeStep_to_qefDerives (Φ := Φ) (prev := []) .constFalseL hv hW
        (by simp [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
        (fun _ h => by cases h)
      have h2 : QEFDerives Φ (pcnfVarBound Φ) []
          (ac0SeqToPForm (⟨[.const false], []⟩ : AC0Sequent (pcnfVarBound Φ)) :: avail)
          (ac0SeqToPForm (bseq (.cst false :: Γ) Δ))
          (10 ^ 12 * schemaMaxTree * (W + 4) ^ 6) :=
        qef_ac0_struct hW List.mem_cons_self
          (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
          (fun _ h => by cases h)
          (all_hasNoXor_map_toAC (.cst false :: Γ)) (all_hasNoXor_map_toAC Δ)
          (by simp [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
          (by simp only [AC0Sequent.size, sumSize_map_toAC, fsum_cons, BForm.size]; omega)
      have hch := QEFDerives.chain (h1.mono (fun _ h => by cases h) (Nat.le_refl _)) h2
      refine hch.mono (fun _ h => h) ?_
      simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, Nat.add_mul, Nat.one_mul]; omega
  | b :: bs, hav, hsz => by
      have hfo := size_foldOr_le bs
      have hb_pos := BForm.size_pos b
      have ih := qef_ac0_foldOrL hW Γ Δ bs
        (fun x hx => hav x (List.mem_cons_of_mem _ hx))
        (by simp only [fsum_cons] at hsz ⊢; omega)
      let prev : List (AC0Sequent (pcnfVarBound Φ)) :=
        [bseq (b :: Γ) Δ, bseq (foldOr bs :: Γ) Δ]
      have hv : (AC0FregeStep.orL [0, 1] [b.toAC, (foldOr bs).toAC]
          (Γ.map BForm.toAC) (Δ.map BForm.toAC)).isValid (pcnfToCNF Φ) prev = true := by
        simp only [AC0FregeStep.isValid, prev, bseq, List.length_cons, List.length_nil, decide_true,
          all_hasNoXor_map_toAC, List.zip_cons_cons, List.zip_nil_right, List.all_cons,
          List.all_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, List.map_cons,
          BForm.toAC_hasNoXor, Bool.and_self]
      have hstep := ac0FregeStep_to_qefDerives (Φ := Φ) (prev := prev)
        (.orL [0, 1] [b.toAC, (foldOr bs).toAC] (Γ.map BForm.toAC) (Δ.map BForm.toAC))
        hv hW
        (by
          show (bseq (BForm.or b (foldOr bs) :: Γ) Δ).size ≤ W
          rw [bseq_size]; simp only [fsum_cons, BForm.size] at hsz ⊢; omega)
        (fun T hT => by
          rcases List.mem_cons.mp hT with rfl | hT'
          · rw [bseq_size]; simp only [fsum_cons] at hsz ⊢; omega
          · rw [List.mem_singleton.mp hT', bseq_size]; simp only [fsum_cons] at hsz ⊢; omega)
      have hch := QEFDerives.chain ih (hstep.mono (fun x hx => by
        simp only [prev, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact List.mem_cons_of_mem _ (hav b List.mem_cons_self)
        · exact List.mem_cons_self) (Nat.le_refl _))
      refine hch.mono (fun _ h => h) ?_
      simp only [List.length_cons, Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega

private def qsimEForm (H d S_max : Nat) : Nat :=
  (pktBlowup H) ^ d * S_max

private def qsimWidth (H d S_max : Nat) : Nat :=
  widthReq H (2 * 78 ^ H * (qsimEForm H d S_max + 1)) + 16 * qsimEForm H d S_max + 64

private def qsimBussCost (H S_max : Nat) : Nat :=
  4 * (H + 2) * (bacSteps H + 4) + 2 ^ (H + 2) * (bacSteps H + 6) + 10 * S_max + 40

private theorem qsim_fsum_pktToBForm_le {n : Nat} (H d : Nat) :
    ∀ fs : List (PKTFormula n), PKTFormula.depth.maxDepth fs ≤ d →
      fsum (fs.map (pktToBForm H)) ≤ (pktBlowup H) ^ d * PKTFormula.size.sumSize fs
  | [], _ => by simp [fsum_nil]
  | f :: fs, hd => by
      simp only [PKTFormula.depth.maxDepth, Nat.max_le] at hd
      have hB_pos : 0 < pktBlowup H := by
        dsimp only [pktBlowup]; exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
      have hf := Nat.le_trans (size_pktToBForm_le H f)
        (Nat.mul_le_mul_right f.size (Nat.pow_le_pow_right hB_pos hd.1))
      have hfs := qsim_fsum_pktToBForm_le H d fs hd.2
      simp only [List.map_cons, fsum_cons, PKTFormula.size.sumSize, Nat.mul_add]
      omega

private theorem qsim_bseq_size_le {n : Nat} (H d S_max : Nat) (T : PKTSequent n)
    (hTd : T.depth ≤ d) (hTs : T.size ≤ S_max) :
    (pktSeqToBSeq H T).size ≤ qsimEForm H d S_max + 1 := by
  simp only [PKTSequent.depth, Nat.max_le] at hTd
  have hl := qsim_fsum_pktToBForm_le H d T.lhs hTd.1
  have hr := qsim_fsum_pktToBForm_le H d T.rhs hTd.2
  rw [pktSeqToBSeq, bseq_size]
  have hsum : fsum (T.lhs.map (pktToBForm H)) + fsum (T.rhs.map (pktToBForm H)) ≤
      (pktBlowup H) ^ d * (PKTFormula.size.sumSize T.lhs + PKTFormula.size.sumSize T.rhs) := by
    rw [Nat.mul_add]; omega
  have hle : (pktBlowup H) ^ d * (PKTFormula.size.sumSize T.lhs + PKTFormula.size.sumSize T.rhs) ≤
      qsimEForm H d S_max := Nat.mul_le_mul_left _ (by simp only [PKTSequent.size] at hTs; omega)
  omega

/-- Simulate one propositional `PKTStep` inside `QEFDerives Φ (pcnfVarBound Φ) []`. -/
private theorem qsim_pktStep_to_qefDerives {Φ : PCNF} {prev : List (PKTSequent (pcnfVarBound Φ))}
    {H d S_max : Nat} (hSH : S_max ≤ 2 ^ H)
    (hprev : ∀ T ∈ prev, T.depth ≤ d ∧ T.size ≤ S_max)
    (s : PKTStep (pcnfVarBound Φ)) (hv : s.isValid (pcnfToCNF Φ) prev = true)
    (hs_d : s.sequent.depth ≤ d) (hs_sz : s.sequent.size ≤ S_max) :
    QEFDerives Φ (pcnfVarBound Φ) []
      ((prev.map (pktSeqToBSeq H)).map ac0SeqToPForm)
      (ac0SeqToPForm (pktSeqToBSeq H s.sequent))
      (qsimBussCost H S_max * (10 ^ 12 * schemaMaxTree * (qsimWidth H d S_max + 4) ^ 6)) := by
  let N := pcnfVarBound Φ
  let W := qsimWidth H d S_max
  let E := qsimEForm H d S_max
  let Cstep := 10 ^ 12 * schemaMaxTree * (W + 4) ^ 6
  let avail := (prev.map (pktSeqToBSeq H)).map ac0SeqToPForm
  have hW_pos : 1 ≤ W := by dsimp only [W, qsimWidth]; omega
  have hW_req : widthReq H (2 * 78 ^ H * (E + 1)) ≤ W := by dsimp only [W, qsimWidth, E]; omega
  have hE_le_W : 16 * E + 64 ≤ W := by dsimp only [W, qsimWidth, E]; omega
  have hS_le_E : S_max ≤ E := by
    have hB : 1 ≤ (pktBlowup H) ^ d := Nat.pow_pos (by
      dsimp only [pktBlowup]; exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
    dsimp only [E, qsimEForm]; exact Nat.le_mul_of_pos_left S_max hB
  have hprev_W : ∀ T ∈ prev.map (pktSeqToBSeq H), T.size ≤ W := by
    intro T hT
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hT
    obtain ⟨hdU, hsU⟩ := hprev U hU
    have := qsim_bseq_size_le H d S_max U hdU hsU; omega
  have hconcl_W : (pktSeqToBSeq H s.sequent).size ≤ W := by
    have := qsim_bseq_size_le H d S_max s.sequent hs_d hs_sz; omega
  have hC_ge : ∀ m, m ≤ qsimBussCost H S_max → m * Cstep ≤ qsimBussCost H S_max * Cstep :=
    fun _ hm => Nat.mul_le_mul_right Cstep hm
  have hcost1 : Cstep ≤ qsimBussCost H S_max * Cstep :=
    Nat.le_mul_of_pos_left Cstep (by dsimp only [qsimBussCost]; omega)
  cases s with
  | ax φ =>
      have hv' : (AC0FregeStep.ax (pktToBForm H φ).toAC).isValid (pcnfToCNF Φ) (prev.map (pktSeqToBSeq H)) = true :=
        BForm.toAC_hasNoXor _
      exact (ac0FregeStep_to_qefDerives (.ax (pktToBForm H φ).toAC) hv' hW_pos hconcl_W hprev_W).mono
        (fun _ h => h) hcost1
  | hyp c =>
      have hc : c ∈ pcnfToCNF Φ := of_decide_eq_true hv
      have hcl_len : c.length ≤ S_max := by
        simp only [PKTStep.sequent, clauseToPKT, PKTSequent.size, PKTFormula.size,
          PKTFormula.size.sumSize] at hs_sz
        have hl := PKTFormula.length_le_sumSize (c.map litToPKT); rw [List.length_map] at hl; omega
      have hmap_eq : (c.map litToPKT).map (pktToBForm H) = c.map litB := by
        rw [List.map_map]; exact List.map_congr_left fun l _ => by rcases l with ⟨v, b⟩; cases b <;> rfl
      have hcl_fsum : fsum (c.map litB) ≤ 2 * S_max := by
        have hf : ∀ bs : List (BForm (Fin N)), (∀ x ∈ bs, x.size ≤ 2) → fsum bs ≤ 2 * bs.length := by
          intro bs; induction bs with
          | nil => intro _; simp [fsum_nil]
          | cons b bs ihb =>
              intro h; have h1 := h b List.mem_cons_self
              have h2 := ihb (fun y hy => h y (List.mem_cons_of_mem _ hy))
              simp only [fsum_cons, List.length_cons]; omega
        have h1 := hf (c.map litB) (fun x hx => by
          obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx; rcases l with ⟨v, b⟩; cases b <;> simp [litB, BForm.size])
        rw [List.length_map] at h1; omega
      have hcl_drv := Derives.clause (cnf := pcnfToCNF Φ) (avail := []) (w := W) hc (by omega)
      have hfold := qsim_derives_foldOr_of_rhs (c.map litB) []
        (by simpa only [List.append_nil] using hcl_drv) (by simp only [fsum_nil]; omega)
      rw [List.length_map] at hfold
      have hq := bussDerives_nil_to_qefDerives (Φ := Φ) (avail := avail) hW_pos hfold
      simp only [PKTStep.sequent, pktSeqToBSeq, clauseToPKT, List.map_nil, List.map_cons,
        pktToBForm, pktToBForm_mapList_eq, hmap_eq]
      exact hq.mono (fun _ h => h) (hC_ge _ (by dsimp only [qsimBussCost]; omega))
  | constFalseL =>
      exact (ac0FregeStep_to_qefDerives .constFalseL rfl hW_pos hconcl_W hprev_W).mono
        (fun _ h => h) hcost1
  | constTrueR =>
      exact (ac0FregeStep_to_qefDerives .constTrueR rfl hW_pos hconcl_W hprev_W).mono
        (fun _ h => h) hcost1
  | struct i Γ' Δ' =>
      dsimp only [PKTStep.isValid] at hv
      cases hi : prev[i]? with
      | none => simp [hi] at hv
      | some T =>
          simp only [hi, Bool.and_eq_true] at hv
          have hL := (listSubsetBool_eq_true_iff T.lhs Γ').mp hv.1
          have hR := (listSubsetBool_eq_true_iff T.rhs Δ').mp hv.2
          have hT_mem : pktSeqToBSeq H T ∈ prev.map (pktSeqToBSeq H) :=
            List.mem_map_of_mem (List.mem_of_getElem? hi)
          exact (qef_ac0_struct hW_pos (List.mem_map_of_mem hT_mem)
            (fun x hx => by
              obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
              obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
              exact List.mem_map_of_mem (List.mem_map_of_mem (hL f hf)))
            (fun x hx => by
              obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
              obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
              exact List.mem_map_of_mem (List.mem_map_of_mem (hR f hf)))
            (all_hasNoXor_map_toAC _) (all_hasNoXor_map_toAC _) (hprev_W _ hT_mem) hconcl_W).mono
            (fun _ h => h) hcost1
  | cut i j φ Γ Δ =>
      dsimp only [PKTStep.isValid] at hv; rw [Bool.and_eq_true] at hv
      have hm1 : pktSeqToBSeq H ⟨Γ, φ :: Δ⟩ ∈ prev.map (pktSeqToBSeq H) :=
        List.mem_map_of_mem (List.mem_of_getElem? (of_decide_eq_true hv.1))
      have hm2 : pktSeqToBSeq H ⟨φ :: Γ, Δ⟩ ∈ prev.map (pktSeqToBSeq H) :=
        List.mem_map_of_mem (List.mem_of_getElem? (of_decide_eq_true hv.2))
      exact (qef_ac0_cut hW_pos (pktToBForm H φ).toAC
        ((Γ.map (pktToBForm H)).map BForm.toAC) ((Δ.map (pktToBForm H)).map BForm.toAC)
        (List.mem_map_of_mem hm1) (List.mem_map_of_mem hm2) (hprev_W _ hm1) (hprev_W _ hm2)).mono
        (fun _ h => h) hcost1
  | negL i φ Γ Δ =>
      have hm1 : pktSeqToBSeq H ⟨Γ, φ :: Δ⟩ ∈ prev.map (pktSeqToBSeq H) :=
        List.mem_map_of_mem (List.mem_of_getElem? (of_decide_eq_true hv))
      obtain ⟨idx, hidx⟩ := List.getElem?_of_mem hm1
      have hv' : (AC0FregeStep.negL idx (pktToBForm H φ).toAC
          ((Γ.map (pktToBForm H)).map BForm.toAC) ((Δ.map (pktToBForm H)).map BForm.toAC)).isValid
          (pcnfToCNF Φ) (prev.map (pktSeqToBSeq H)) = true := by
        simpa [AC0FregeStep.isValid, pktSeqToBSeq, bseq] using hidx
      exact (ac0FregeStep_to_qefDerives _ hv' hW_pos hconcl_W hprev_W).mono (fun _ h => h) hcost1
  | negR i φ Γ Δ =>
      have hm1 : pktSeqToBSeq H ⟨φ :: Γ, Δ⟩ ∈ prev.map (pktSeqToBSeq H) :=
        List.mem_map_of_mem (List.mem_of_getElem? (of_decide_eq_true hv))
      obtain ⟨idx, hidx⟩ := List.getElem?_of_mem hm1
      have hv' : (AC0FregeStep.negR idx (pktToBForm H φ).toAC
          ((Γ.map (pktToBForm H)).map BForm.toAC) ((Δ.map (pktToBForm H)).map BForm.toAC)).isValid
          (pcnfToCNF Φ) (prev.map (pktSeqToBSeq H)) = true := by
        simpa [AC0FregeStep.isValid, pktSeqToBSeq, bseq] using hidx
      exact (ac0FregeStep_to_qefDerives _ hv' hW_pos hconcl_W hprev_W).mono (fun _ h => h) hcost1
  | andL i k fs Γ Δ =>
      dsimp only [PKTStep.isValid] at hv; rw [Bool.and_eq_true] at hv
      have hk : k < fs.length := of_decide_eq_true hv.1
      have hm1 : pktSeqToBSeq H ⟨fs.getD k (.const false) :: Γ, Δ⟩ ∈ prev.map (pktSeqToBSeq H) :=
        List.mem_map_of_mem (List.mem_of_getElem? (of_decide_eq_true hv.2))
      let bs := fs.map (pktToBForm H)
      let bk := pktToBForm H (fs.getD k (.const false))
      have hbk_mem : bk ∈ bs := by
        dsimp only [bk, bs]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
        exact List.mem_map_of_mem (List.getElem_mem hk)
      simp only [PKTStep.sequent, PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth,
        Nat.max_le] at hs_d
      simp only [PKTStep.sequent, PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size] at hs_sz
      have hbs_fsum : fsum bs ≤ E := Nat.le_trans (qsim_fsum_pktToBForm_le H d fs (by omega))
        (Nat.mul_le_mul_left _ (by omega))
      have hG_fsum : fsum (Γ.map (pktToBForm H)) ≤ E := Nat.le_trans
        (qsim_fsum_pktToBForm_le H d Γ hs_d.1.2) (Nat.mul_le_mul_left _ (by omega))
      have hD_fsum : fsum (Δ.map (pktToBForm H)) ≤ E := Nat.le_trans
        (qsim_fsum_pktToBForm_le H d Δ hs_d.2) (Nat.mul_le_mul_left _ (by omega))
      have hfa_sz := size_foldAnd_le bs
      have hbk_sz := size_le_fsum_of_mem hbk_mem
      have hproj := bussDerives_nil_to_qefDerives (Φ := Φ) (avail := avail) hW_pos
        (qsim_derives_foldAnd_proj (cnf := pcnfToCNF Φ) (w := W) bs bk hbk_mem (by omega))
      have hcut := qef_bseq_cutGen (Φ := Φ) (avail := avail)
        (Γ := foldAnd bs :: Γ.map (pktToBForm H)) (Δ := Δ.map (pktToBForm H))
        hW_pos bk hproj
        (QEFDerives.of_avail (by
          simpa only [pktSeqToBSeq, List.map_cons] using List.mem_map_of_mem hm1))
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        (fun x hx => Or.inl (List.mem_singleton.mp hx))
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ hx'))
        (fun x hx => hx)
        (by simp only [fsum_cons, fsum_nil]; omega)
        (by simp only [fsum_cons]; dsimp only [bk] at hbk_sz ⊢; omega)
        (by simp only [fsum_cons]; omega)
      have hblen : bs.length ≤ S_max := by
        have := PKTFormula.length_le_sumSize fs; simp only [bs, List.length_map]; omega
      simp only [PKTStep.sequent, pktSeqToBSeq, List.map_cons, pktToBForm, pktToBForm_mapList_eq]
      exact hcut.mono (fun _ h => h) (by
        have h1 : (2 * bs.length + 2) * Cstep + 0 + 3 * Cstep = (2 * bs.length + 5) * Cstep := by
          simp only [Nat.add_mul, Nat.one_mul]; omega
        rw [h1]; exact hC_ge _ (by dsimp only [qsimBussCost]; omega))
  | andR idxs fs Γ Δ =>
      dsimp only [PKTStep.isValid] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
      have hmem_all : ∀ f ∈ fs, (⟨Γ, f :: Δ⟩ : PKTSequent N) ∈ prev := by
        intro f hf
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
        have hzk : (idxs[k]'(by omega), fs[k]'hk) ∈ idxs.zip fs := by
          rw [List.mem_iff_getElem]
          exact ⟨k, by rw [List.length_zip, hv.1, Nat.min_self]; exact hk, by simp [List.getElem_zip]⟩
        exact List.mem_of_getElem? (hv.2 _ hzk)
      simp only [PKTStep.sequent, PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth,
        Nat.max_le] at hs_d
      simp only [PKTStep.sequent, PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size] at hs_sz
      have hbs_fsum : fsum (fs.map (pktToBForm H)) ≤ E := Nat.le_trans
        (qsim_fsum_pktToBForm_le H d fs (by omega)) (Nat.mul_le_mul_left _ (by omega))
      have hG_fsum : fsum (Γ.map (pktToBForm H)) ≤ E := Nat.le_trans
        (qsim_fsum_pktToBForm_le H d Γ hs_d.1) (Nat.mul_le_mul_left _ (by omega))
      have hD_fsum : fsum (Δ.map (pktToBForm H)) ≤ E := Nat.le_trans
        (qsim_fsum_pktToBForm_le H d Δ hs_d.2.2) (Nat.mul_le_mul_left _ (by omega))
      have hq := qef_ac0_foldAndR (Φ := Φ) (avail := avail) hW_pos
        (Γ.map (pktToBForm H)) (Δ.map (pktToBForm H)) (fs.map (pktToBForm H))
        (fun b hb => by
          obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
          exact List.mem_map_of_mem (List.mem_map_of_mem (hmem_all f hf))) (by omega)
      have hblen : (fs.map (pktToBForm H)).length ≤ S_max := by
        have := PKTFormula.length_le_sumSize fs; simp only [List.length_map]; omega
      simp only [PKTStep.sequent, pktSeqToBSeq, List.map_cons, pktToBForm, pktToBForm_mapList_eq]
      exact hq.mono (fun _ h => h) (hC_ge _ (by dsimp only [qsimBussCost]; omega))
  | orL idxs fs Γ Δ =>
      dsimp only [PKTStep.isValid] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
      have hmem_all : ∀ f ∈ fs, (⟨f :: Γ, Δ⟩ : PKTSequent N) ∈ prev := by
        intro f hf
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
        have hzk : (idxs[k]'(by omega), fs[k]'hk) ∈ idxs.zip fs := by
          rw [List.mem_iff_getElem]
          exact ⟨k, by rw [List.length_zip, hv.1, Nat.min_self]; exact hk, by simp [List.getElem_zip]⟩
        exact List.mem_of_getElem? (hv.2 _ hzk)
      simp only [PKTStep.sequent, PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth,
        Nat.max_le] at hs_d
      simp only [PKTStep.sequent, PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size] at hs_sz
      have hbs_fsum : fsum (fs.map (pktToBForm H)) ≤ E := Nat.le_trans
        (qsim_fsum_pktToBForm_le H d fs (by omega)) (Nat.mul_le_mul_left _ (by omega))
      have hG_fsum : fsum (Γ.map (pktToBForm H)) ≤ E := Nat.le_trans
        (qsim_fsum_pktToBForm_le H d Γ hs_d.1.2) (Nat.mul_le_mul_left _ (by omega))
      have hD_fsum : fsum (Δ.map (pktToBForm H)) ≤ E := Nat.le_trans
        (qsim_fsum_pktToBForm_le H d Δ hs_d.2) (Nat.mul_le_mul_left _ (by omega))
      have hq := qef_ac0_foldOrL (Φ := Φ) (avail := avail) hW_pos
        (Γ.map (pktToBForm H)) (Δ.map (pktToBForm H)) (fs.map (pktToBForm H))
        (fun b hb => by
          obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
          exact List.mem_map_of_mem (List.mem_map_of_mem (hmem_all f hf))) (by omega)
      have hblen : (fs.map (pktToBForm H)).length ≤ S_max := by
        have := PKTFormula.length_le_sumSize fs; simp only [List.length_map]; omega
      simp only [PKTStep.sequent, pktSeqToBSeq, List.map_cons, pktToBForm, pktToBForm_mapList_eq]
      exact hq.mono (fun _ h => h) (hC_ge _ (by dsimp only [qsimBussCost]; omega))
  | orR i k fs Γ Δ =>
      dsimp only [PKTStep.isValid] at hv; rw [Bool.and_eq_true] at hv
      have hk : k < fs.length := of_decide_eq_true hv.1
      have hm1 : pktSeqToBSeq H ⟨Γ, fs.getD k (.const false) :: Δ⟩ ∈ prev.map (pktSeqToBSeq H) :=
        List.mem_map_of_mem (List.mem_of_getElem? (of_decide_eq_true hv.2))
      let bs := fs.map (pktToBForm H)
      let bk := pktToBForm H (fs.getD k (.const false))
      have hbk_mem : bk ∈ bs := by
        dsimp only [bk, bs]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
        exact List.mem_map_of_mem (List.getElem_mem hk)
      simp only [PKTStep.sequent, PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth,
        Nat.max_le] at hs_d
      simp only [PKTStep.sequent, PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size] at hs_sz
      have hbs_fsum : fsum bs ≤ E := Nat.le_trans (qsim_fsum_pktToBForm_le H d fs (by omega))
        (Nat.mul_le_mul_left _ (by omega))
      have hG_fsum : fsum (Γ.map (pktToBForm H)) ≤ E := Nat.le_trans
        (qsim_fsum_pktToBForm_le H d Γ hs_d.1) (Nat.mul_le_mul_left _ (by omega))
      have hD_fsum : fsum (Δ.map (pktToBForm H)) ≤ E := Nat.le_trans
        (qsim_fsum_pktToBForm_le H d Δ hs_d.2.2) (Nat.mul_le_mul_left _ (by omega))
      have hfo_sz := size_foldOr_le bs
      have hbk_sz := size_le_fsum_of_mem hbk_mem
      have hinj := bussDerives_nil_to_qefDerives (Φ := Φ) (avail := avail) hW_pos
        (qsim_derives_foldOr_inj (cnf := pcnfToCNF Φ) (w := W) bs bk hbk_mem (by omega))
      have hcut := qef_bseq_cutGen (Φ := Φ) (avail := avail)
        (Γ := Γ.map (pktToBForm H)) (Δ := foldOr bs :: Δ.map (pktToBForm H))
        hW_pos bk
        (QEFDerives.of_avail (by
          simpa only [pktSeqToBSeq, List.map_cons] using List.mem_map_of_mem hm1)) hinj
        (fun x hx => hx)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ hx'))
        (fun x hx => Or.inl (List.mem_singleton.mp hx))
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        (by simp only [fsum_cons]; dsimp only [bk] at hbk_sz ⊢; omega)
        (by simp only [fsum_cons, fsum_nil]; omega)
        (by simp only [fsum_cons]; omega)
      have hblen : bs.length ≤ S_max := by
        have := PKTFormula.length_le_sumSize fs; simp only [bs, List.length_map]; omega
      simp only [PKTStep.sequent, pktSeqToBSeq, List.map_cons, pktToBForm, pktToBForm_mapList_eq]
      exact hcut.mono (fun _ h => h) (by
        have h1 : 0 + (2 * bs.length + 2) * Cstep + 3 * Cstep = (2 * bs.length + 5) * Cstep := by
          simp only [Nat.add_mul, Nat.one_mul]; omega
        rw [h1]; exact hC_ge _ (by dsimp only [qsimBussCost]; omega))
  | thZeroR fs =>
      simp only [PKTStep.sequent, PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth,
        Nat.max_le] at hs_d
      simp only [PKTStep.sequent, PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size] at hs_sz
      have hbs_fsum : fsum (fs.map (pktToBForm H)) ≤ E := Nat.le_trans
        (qsim_fsum_pktToBForm_le H d fs (by omega)) (Nat.mul_le_mul_left _ (by omega))
      have hq := bussDerives_nil_to_qefDerives (Φ := Φ) (avail := avail) hW_pos
        (qsim_thZeroR (cnf := pcnfToCNF Φ) (H := H) (E_form := E) (w := W)
          (fs.map (pktToBForm H)) hbs_fsum hW_req)
      simp only [PKTStep.sequent, pktSeqToBSeq, List.map_nil, List.map_cons, pktToBForm,
        pktToBForm_mapList_eq]
      have hle : bacSteps H ≤ qsimBussCost H S_max := by
        have h1 : 1 * (bacSteps H + 6) ≤ 2 ^ (H + 2) * (bacSteps H + 6) :=
          Nat.mul_le_mul_right _ (Nat.pow_pos (by decide))
        dsimp only [qsimBussCost]; omega
      exact hq.mono (fun _ h => h) (hC_ge _ hle)
  | thEmptyL k =>
      have hq := bussDerives_nil_to_qefDerives (Φ := Φ) (avail := avail) hW_pos
        (qsim_thEmptyL (cnf := pcnfToCNF Φ) (H := H) (E_form := E) (w := W) k hW_req)
      simp only [PKTStep.sequent, pktSeqToBSeq, List.map_nil, List.map_cons, pktToBForm,
        pktToBForm.mapList]
      have hcst := cstSteps_le (bacSteps H + 6) H
      have hpow : 2 ^ (H + 2) * (bacSteps H + 6) = 2 * (2 ^ (H + 1) * (bacSteps H + 6)) := by
        rw [show H + 2 = (H + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm (2 ^ (H + 1)) 2,
          Nat.mul_assoc]
      have hpos_p : bacSteps H + 6 ≤ 2 ^ (H + 1) * (bacSteps H + 6) :=
        Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
      exact hq.mono (fun _ h => h) (hC_ge _ (by dsimp only [qsimBussCost]; omega))
  | thConsL i j k φ fs Γ Δ =>
      dsimp only [PKTStep.isValid] at hv; rw [Bool.and_eq_true] at hv
      have hm1 : pktSeqToBSeq H ⟨φ :: .th k fs :: Γ, Δ⟩ ∈ prev.map (pktSeqToBSeq H) :=
        List.mem_map_of_mem (List.mem_of_getElem? (of_decide_eq_true hv.1))
      have hm2 : pktSeqToBSeq H ⟨.th (k + 1) fs :: Γ, Δ⟩ ∈ prev.map (pktSeqToBSeq H) :=
        List.mem_map_of_mem (List.mem_of_getElem? (of_decide_eq_true hv.2))
      simp only [PKTStep.sequent, PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth,
        Nat.max_le] at hs_d
      simp only [PKTStep.sequent, PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size] at hs_sz
      let b := pktToBForm H φ
      let bs := fs.map (pktToBForm H)
      let Gb := Γ.map (pktToBForm H)
      let Db := Δ.map (pktToBForm H)
      have hB_pos : 0 < pktBlowup H := by
        dsimp only [pktBlowup]; exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
      have hb_sz : b.size ≤ (pktBlowup H) ^ d * φ.size := Nat.le_trans (size_pktToBForm_le H φ)
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hB_pos (by omega)))
      have hbs_sz : fsum bs ≤ (pktBlowup H) ^ d * PKTFormula.size.sumSize fs :=
        qsim_fsum_pktToBForm_le H d fs (by omega)
      have hbs_sum : b.size + fsum bs ≤ E := by
        have : (pktBlowup H) ^ d * φ.size + (pktBlowup H) ^ d * PKTFormula.size.sumSize fs =
            (pktBlowup H) ^ d * (φ.size + PKTFormula.size.sumSize fs) := (Nat.mul_add _ _ _).symm
        have hle := Nat.mul_le_mul_left ((pktBlowup H) ^ d)
          (show φ.size + PKTFormula.size.sumSize fs ≤ S_max by omega)
        dsimp only [E, qsimEForm]; omega
      have hblen : bs.length < 2 ^ H := by
        have := PKTFormula.length_le_sumSize fs; simp only [bs, List.length_map]; omega
      obtain ⟨hL1, hL2, _, _⟩ := qsim_thCons_core (cnf := pcnfToCNF Φ) (H := H) (E_form := E) (w := W)
        k b bs hblen hbs_sum hW_req
      have hq1 := bussDerives_nil_to_qefDerives (Φ := Φ) (avail := avail) hW_pos hL1
      have hq2 := bussDerives_nil_to_qefDerives (Φ := Φ)
        (avail := ac0SeqToPForm (bseq [thBForm H (k + 1) (b :: bs)] [b, thBForm H (k + 1) bs]) :: avail)
        hW_pos hL2
      have hsz_t1 : (thBForm H (k + 1) (b :: bs)).size ≤ E := by
        have := qsim_bseq_size_le H d S_max ⟨[.th (k + 1) (φ :: fs)], []⟩
          (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth, Nat.max_le]; omega)
          (by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)
        dsimp only [b, bs]
        simp only [pktSeqToBSeq, bseq_size, List.map_cons, List.map_nil, pktToBForm,
          pktToBForm.mapList, pktToBForm_mapList_eq, fsum_cons, fsum_nil] at this; omega
      have hsz_thk : (thBForm H k bs).size ≤ E := by
        have := qsim_bseq_size_le H d S_max ⟨[.th k fs], []⟩
          (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth, Nat.max_le]; omega)
          (by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)
        dsimp only [bs]
        simp only [pktSeqToBSeq, bseq_size, List.map_cons, List.map_nil, pktToBForm,
          pktToBForm_mapList_eq, fsum_cons, fsum_nil] at this; omega
      have hsz_thk1 : (thBForm H (k + 1) bs).size ≤ E := by
        have := qsim_bseq_size_le H d S_max ⟨[.th (k + 1) fs], []⟩
          (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth, Nat.max_le]; omega)
          (by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)
        dsimp only [bs]
        simp only [pktSeqToBSeq, bseq_size, List.map_cons, List.map_nil, pktToBForm,
          pktToBForm_mapList_eq, fsum_cons, fsum_nil] at this; omega
      have hGb_sz : fsum Gb ≤ E := Nat.le_trans (qsim_fsum_pktToBForm_le H d Γ hs_d.1.2)
        (Nat.mul_le_mul_left _ (by omega))
      have hDb_sz : fsum Db ≤ E := Nat.le_trans (qsim_fsum_pktToBForm_le H d Δ hs_d.2)
        (Nat.mul_le_mul_left _ (by omega))
      let T' := thBForm H (k + 1) (b :: bs)
      let T0 := thBForm H k bs
      let T1 := thBForm H (k + 1) bs
      have hq2' := bussDerives_nil_to_qefDerives (Φ := Φ) (avail := avail) hW_pos hL2
      have hcut1 := qef_bseq_cutGen (Φ := Φ) (avail := avail)
        (Γ := b :: T' :: Gb) (Δ := Db) hW_pos T0 hq2'
        (QEFDerives.of_avail (by
          simpa only [pktSeqToBSeq, List.map_cons, pktToBForm, pktToBForm_mapList_eq] using
            List.mem_map_of_mem hm1))
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        (fun x hx => Or.inl (List.mem_singleton.mp hx))
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact Or.inr List.mem_cons_self
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx2)))
        (fun x hx => hx)
        (by simp only [fsum_cons, fsum_nil]; dsimp only [b, bs, T', T0] at hsz_t1 hsz_thk ⊢; omega)
        (by simp only [fsum_cons]; dsimp only [b, bs, Gb, Db] at hbs_sum hsz_thk hGb_sz hDb_sz ⊢; omega)
        (by simp only [fsum_cons]; dsimp only [b, bs, Gb, Db, T', T0] at hbs_sum hsz_t1 hsz_thk hGb_sz hDb_sz ⊢; omega)
      have hcut2 := qef_bseq_cutGen (Φ := Φ) (avail := avail)
        (Γ := T' :: Gb) (Δ := T1 :: Db) hW_pos b hq1 hcut1
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact Or.inl rfl
          · rw [List.mem_singleton.mp hx1]; exact Or.inr List.mem_cons_self)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact Or.inl rfl
          · exact Or.inr hx1)
        (fun x hx => List.mem_cons_of_mem _ hx)
        (by simp only [fsum_cons, fsum_nil]; dsimp only [b, bs, T', T1] at hbs_sum hsz_t1 hsz_thk1 ⊢; omega)
        (by simp only [fsum_cons]; dsimp only [b, bs, Gb, Db, T'] at hbs_sum hsz_t1 hGb_sz hDb_sz ⊢; omega)
        (by simp only [fsum_cons]; dsimp only [b, bs, Gb, Db, T', T1] at hbs_sum hsz_t1 hsz_thk1 hGb_sz hDb_sz ⊢; omega)
      have hcut3 := qef_bseq_cutGen (Φ := Φ) (avail := avail)
        (Γ := T' :: Gb) (Δ := Db) hW_pos T1 hcut2
        (QEFDerives.of_avail (by
          simpa only [pktSeqToBSeq, List.map_cons, pktToBForm, pktToBForm_mapList_eq] using
            List.mem_map_of_mem hm2))
        (fun x hx => hx)
        (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx1; exact Or.inl rfl; exact Or.inr hx1)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ hx1))
        (fun x hx => hx)
        (by simp only [fsum_cons]; dsimp only [b, bs, Gb, Db, T', T1] at hsz_t1 hsz_thk1 hGb_sz hDb_sz ⊢; omega)
        (by simp only [fsum_cons]; dsimp only [bs, Gb, Db] at hsz_thk1 hGb_sz hDb_sz ⊢; omega)
        (by simp only [fsum_cons]; dsimp only [b, bs, Gb, Db, T', T1] at hsz_t1 hsz_thk1 hGb_sz hDb_sz ⊢; omega)
      simp only [PKTStep.sequent, pktSeqToBSeq, List.map_cons, pktToBForm, pktToBForm.mapList,
        pktToBForm_mapList_eq]
      refine hcut3.mono (fun _ h => h) ?_
      have hsum : (H + 2) * (bacSteps H + 3) * Cstep +
          ((H + 2) * (bacSteps H + 3) * Cstep + 0 + 3 * Cstep) + 3 * Cstep + 0 + 3 * Cstep =
          (2 * ((H + 2) * (bacSteps H + 3)) + 9) * Cstep := by
        simp only [Nat.add_mul, Nat.one_mul, Nat.two_mul]; omega
      rw [hsum]
      exact hC_ge _ (by
        have h1 : (H + 2) * (bacSteps H + 3) ≤ (H + 2) * (bacSteps H + 4) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : 2 * ((H + 2) * (bacSteps H + 4)) ≤ 4 * (H + 2) * (bacSteps H + 4) := by
          rw [Nat.mul_assoc 4]; exact Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)
        dsimp only [qsimBussCost]; omega)
  | thConsR i j k φ fs Γ Δ =>
      dsimp only [PKTStep.isValid] at hv; rw [Bool.and_eq_true] at hv
      have hm2 : pktSeqToBSeq H ⟨Γ, .th k fs :: Δ⟩ ∈ prev.map (pktSeqToBSeq H) :=
        List.mem_map_of_mem (List.mem_of_getElem? (of_decide_eq_true hv.1))
      have hm1 : pktSeqToBSeq H ⟨Γ, φ :: .th (k + 1) fs :: Δ⟩ ∈ prev.map (pktSeqToBSeq H) :=
        List.mem_map_of_mem (List.mem_of_getElem? (of_decide_eq_true hv.2))
      simp only [PKTStep.sequent, PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth,
        Nat.max_le] at hs_d
      simp only [PKTStep.sequent, PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size] at hs_sz
      let b := pktToBForm H φ
      let bs := fs.map (pktToBForm H)
      let Gb := Γ.map (pktToBForm H)
      let Db := Δ.map (pktToBForm H)
      have hB_pos : 0 < pktBlowup H := by
        dsimp only [pktBlowup]; exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
      have hb_sz : b.size ≤ (pktBlowup H) ^ d * φ.size := Nat.le_trans (size_pktToBForm_le H φ)
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hB_pos (by omega)))
      have hbs_sz : fsum bs ≤ (pktBlowup H) ^ d * PKTFormula.size.sumSize fs :=
        qsim_fsum_pktToBForm_le H d fs (by omega)
      have hbs_sum : b.size + fsum bs ≤ E := by
        have : (pktBlowup H) ^ d * φ.size + (pktBlowup H) ^ d * PKTFormula.size.sumSize fs =
            (pktBlowup H) ^ d * (φ.size + PKTFormula.size.sumSize fs) := (Nat.mul_add _ _ _).symm
        have hle := Nat.mul_le_mul_left ((pktBlowup H) ^ d)
          (show φ.size + PKTFormula.size.sumSize fs ≤ S_max by omega)
        dsimp only [E, qsimEForm]; omega
      have hblen : bs.length < 2 ^ H := by
        have := PKTFormula.length_le_sumSize fs; simp only [bs, List.length_map]; omega
      obtain ⟨_, _, hR1, hR2⟩ := qsim_thCons_core (cnf := pcnfToCNF Φ) (H := H) (E_form := E) (w := W)
        k b bs hblen hbs_sum hW_req
      have hq1 := bussDerives_nil_to_qefDerives (Φ := Φ) (avail := avail) hW_pos hR1
      have hsz_t1 : (thBForm H (k + 1) (b :: bs)).size ≤ E := by
        have := qsim_bseq_size_le H d S_max ⟨[], [.th (k + 1) (φ :: fs)]⟩
          (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth, Nat.max_le]; omega)
          (by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)
        dsimp only [b, bs]
        simp only [pktSeqToBSeq, bseq_size, List.map_cons, List.map_nil, pktToBForm,
          pktToBForm.mapList, pktToBForm_mapList_eq, fsum_cons, fsum_nil] at this; omega
      have hsz_thk : (thBForm H k bs).size ≤ E := by
        have := qsim_bseq_size_le H d S_max ⟨[], [.th k fs]⟩
          (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth, Nat.max_le]; omega)
          (by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)
        dsimp only [bs]
        simp only [pktSeqToBSeq, bseq_size, List.map_cons, List.map_nil, pktToBForm,
          pktToBForm_mapList_eq, fsum_cons, fsum_nil] at this; omega
      have hsz_thk1 : (thBForm H (k + 1) bs).size ≤ E := by
        have := qsim_bseq_size_le H d S_max ⟨[], [.th (k + 1) fs]⟩
          (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth, Nat.max_le]; omega)
          (by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)
        dsimp only [bs]
        simp only [pktSeqToBSeq, bseq_size, List.map_cons, List.map_nil, pktToBForm,
          pktToBForm_mapList_eq, fsum_cons, fsum_nil] at this; omega
      have hGb_sz : fsum Gb ≤ E := Nat.le_trans (qsim_fsum_pktToBForm_le H d Γ hs_d.1)
        (Nat.mul_le_mul_left _ (by omega))
      have hDb_sz : fsum Db ≤ E := Nat.le_trans (qsim_fsum_pktToBForm_le H d Δ hs_d.2.2)
        (Nat.mul_le_mul_left _ (by omega))
      let T' := thBForm H (k + 1) (b :: bs)
      let T0 := thBForm H k bs
      let T1 := thBForm H (k + 1) bs
      have hq2' := bussDerives_nil_to_qefDerives (Φ := Φ) (avail := avail) hW_pos hR2
      have hcut1 := qef_bseq_cutGen (Φ := Φ) (avail := avail)
        (Γ := b :: Gb) (Δ := T' :: Db) hW_pos T0
        (QEFDerives.of_avail (by
          simpa only [pktSeqToBSeq, List.map_cons, pktToBForm, pktToBForm_mapList_eq] using
            List.mem_map_of_mem hm2)) hq1
        (fun x hx => List.mem_cons_of_mem _ hx)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ hx1))
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact Or.inr List.mem_cons_self
          · rw [List.mem_singleton.mp hx1]; exact Or.inl rfl)
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        (by simp only [fsum_cons]; dsimp only [bs, Gb, Db] at hsz_thk hGb_sz hDb_sz ⊢; omega)
        (by simp only [fsum_cons, fsum_nil]; dsimp only [b, bs, T', T0] at hbs_sum hsz_t1 hsz_thk ⊢; omega)
        (by simp only [fsum_cons]; dsimp only [b, bs, Gb, Db, T', T0] at hbs_sum hsz_t1 hsz_thk hGb_sz hDb_sz ⊢; omega)
      have hcut2 := qef_bseq_cutGen (Φ := Φ) (avail := avail)
        (Γ := Gb) (Δ := T1 :: T' :: Db) hW_pos b
        (QEFDerives.of_avail (by
          simpa only [pktSeqToBSeq, List.map_cons, pktToBForm, pktToBForm_mapList_eq] using
            List.mem_map_of_mem hm1)) hcut1
        (fun x hx => hx)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact Or.inl rfl
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact Or.inr List.mem_cons_self
            · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx2)))
        (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx1; exact Or.inl rfl; exact Or.inr hx1)
        (fun x hx => List.mem_cons_of_mem _ hx)
        (by simp only [fsum_cons]; dsimp only [b, bs, Gb, Db] at hbs_sum hsz_thk1 hGb_sz hDb_sz ⊢; omega)
        (by simp only [fsum_cons]; dsimp only [b, bs, Gb, Db, T'] at hbs_sum hsz_t1 hGb_sz hDb_sz ⊢; omega)
        (by simp only [fsum_cons]; dsimp only [b, bs, Gb, Db, T', T1] at hbs_sum hsz_t1 hsz_thk1 hGb_sz hDb_sz ⊢; omega)
      have hcut3 := qef_bseq_cutGen (Φ := Φ) (avail := avail)
        (Γ := Gb) (Δ := T' :: Db) hW_pos T1 hcut2 hq2'
        (fun x hx => hx)
        (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx1; exact Or.inl rfl; exact Or.inr hx1)
        (fun x hx => Or.inl (List.mem_singleton.mp hx))
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        (by simp only [fsum_cons]; dsimp only [b, bs, Gb, Db, T', T1] at hsz_t1 hsz_thk1 hGb_sz hDb_sz ⊢; omega)
        (by simp only [fsum_cons, fsum_nil]; dsimp only [b, bs, T', T1] at hsz_t1 hsz_thk1 ⊢; omega)
        (by simp only [fsum_cons]; dsimp only [b, bs, Gb, Db, T', T1] at hsz_t1 hsz_thk1 hGb_sz hDb_sz ⊢; omega)
      simp only [PKTStep.sequent, pktSeqToBSeq, List.map_cons, pktToBForm, pktToBForm.mapList,
        pktToBForm_mapList_eq]
      refine hcut3.mono (fun _ h => h) ?_
      have hsum : 0 + (0 + (H + 2) * (bacSteps H + 3) * Cstep + 3 * Cstep) + 3 * Cstep +
          (H + 2) * (bacSteps H + 3) * Cstep + 3 * Cstep =
          (2 * ((H + 2) * (bacSteps H + 3)) + 9) * Cstep := by
        simp only [Nat.add_mul, Nat.one_mul, Nat.two_mul]; omega
      rw [hsum]
      exact hC_ge _ (by
        have h1 : (H + 2) * (bacSteps H + 3) ≤ (H + 2) * (bacSteps H + 4) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : 2 * ((H + 2) * (bacSteps H + 4)) ≤ 4 * (H + 2) * (bacSteps H + 4) := by
          rw [Nat.mul_assoc 4]; exact Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)
        dsimp only [qsimBussCost]; omega)

/-- Simulate a full `QPKTStep Φ` trace inside `QEFDerives Φ (pcnfVarBound Φ) []`. -/
private theorem qsim_qpktSteps_to_qefDerives {Φ : PCNF} {H d S_max : Nat} (hSH : S_max ≤ 2 ^ H) :
    ∀ (steps : List (QPKTStep Φ)) (prev : List (PKTSequent (pcnfVarBound Φ))),
      qpktStepsValid Φ prev steps = true →
      (∀ T ∈ prev, T.depth ≤ d ∧ T.size ≤ S_max) →
      (∀ s ∈ steps, s.sequent.depth ≤ d ∧ s.sequent.size ≤ S_max) →
      ∀ T ∈ qpktRun prev steps,
        QEFDerives Φ (pcnfVarBound Φ) []
          ((prev.map (pktSeqToBSeq H)).map ac0SeqToPForm)
          (ac0SeqToPForm (pktSeqToBSeq H T))
          (steps.length * (qsimBussCost H S_max *
            (10 ^ 12 * schemaMaxTree * (qsimWidth H d S_max + 4) ^ 6)))
  | [], prev, _, _, _, T, hT => by
      simp only [qpktRun] at hT; simp only [List.length_nil, Nat.zero_mul]
      exact QEFDerives.of_avail (List.mem_map_of_mem (List.mem_map_of_mem hT))
  | s :: ss, prev, hv, hprev, hsteps, T, hT => by
      simp only [qpktStepsValid, Bool.and_eq_true] at hv
      obtain ⟨hs_d, hs_sz⟩ := hsteps s List.mem_cons_self
      let K := qsimBussCost H S_max * (10 ^ 12 * schemaMaxTree * (qsimWidth H d S_max + 4) ^ 6)
      have h1 : QEFDerives Φ (pcnfVarBound Φ) []
          ((prev.map (pktSeqToBSeq H)).map ac0SeqToPForm)
          (ac0SeqToPForm (pktSeqToBSeq H s.sequent)) K := by
        cases s with
        | prop ps => exact qsim_pktStep_to_qefDerives hSH hprev ps hv.1 hs_d hs_sz
        | univRed u b i S' =>
            dsimp only [QPKTStep.isValid] at hv
            cases hi : prev[i]? with
            | none => simp [hi] at hv
            | some S₀ =>
                simp only [hi, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
                  Bool.not_eq_true', decide_eq_true_eq] at hv
                have hS' : S' = pktSeqSubstVar u b S₀ := hv.1.2
                have hu : quantOf Φ.qprefix u.val = some .univ := hv.1.1.1
                have hall : pformVarsAllowed u.val (extDepLevel Φ (pcnfVarBound Φ) [])
                    (levelOf Φ.qprefix u.val) (ac0SeqToPForm (pktSeqToBSeq H S₀)) = true := by
                  rw [pformVarsAllowed_iff]
                  intro v hv_occ
                  obtain ⟨hvn, hpkt⟩ := occursIn_ac0SeqToPForm_pktSeqToBSeq H S₀ v hv_occ
                  rw [extDepLevel_lt_base Φ (pcnfVarBound Φ) [] hvn]
                  have hlev := hv.1.1.2 ⟨v, hvn⟩ (List.mem_finRange _)
                  rcases hlev with hno | hle
                  · rw [hpkt] at hno; cases hno
                  · by_cases heq : v = u.val
                    · exact Or.inl heq
                    · right
                      dsimp only at hle
                      have hv_lt : levelOf Φ.qprefix v < Φ.qprefix.length :=
                        Nat.lt_of_le_of_lt hle (levelOf_lt_length_iff_mem_vars.mpr (mem_vars_of_quantOf_eq_some hu))
                      have hne : levelOf Φ.qprefix v ≠ levelOf Φ.qprefix u.val := fun hlv =>
                        heq (levelOf_inj_of_nodup Φ.wf_prefix
                          (levelOf_lt_length_iff_mem_vars.mp hv_lt)
                          (mem_vars_of_quantOf_eq_some hu) hlv)
                      omega
                have hS0_mem : ac0SeqToPForm (pktSeqToBSeq H S₀) ∈
                    (prev.map (pktSeqToBSeq H)).map ac0SeqToPForm :=
                  List.mem_map_of_mem (List.mem_map_of_mem (List.mem_of_getElem? hi))
                have hur := QEFDerives.univRed (Φ := Φ) (base := pcnfVarBound Φ) (defs := [])
                  u.val b hu hall (QEFDerives.of_avail hS0_mem)
                rw [QPKTStep.sequent, hS', ac0SeqToPForm_pktSeqSubstVar]
                refine hur.mono (fun _ h => h) ?_
                have hfsz : (pformSubstBool u.val b (ac0SeqToPForm (pktSeqToBSeq H S₀))).formSize ≤
                    14 * (qsimWidth H d S_max + 4) := by
                  rw [← ac0SeqToPForm_pktSeqSubstVar, ← hS']
                  have h1 := formSize_ac0SeqToPForm_le (pktSeqToBSeq H S')
                  have h2 := qsim_bseq_size_le H d S_max S' hs_d hs_sz
                  dsimp only [qsimWidth, qsimEForm] at *; omega
                have hpow : qsimWidth H d S_max + 4 ≤ (qsimWidth H d S_max + 4) ^ 6 := by
                  have := Nat.pow_le_pow_right (show 1 ≤ qsimWidth H d S_max + 4 by omega) (by decide : 1 ≤ 6)
                  rwa [Nat.pow_one] at this
                have hsch : 1 ≤ schemaMaxTree := schemaMaxTree_pos
                have hK1 : 1 ≤ qsimBussCost H S_max := by dsimp only [qsimBussCost]; omega
                have h14 : 14 * (qsimWidth H d S_max + 4) ≤ K := by
                  have ha := Nat.mul_le_mul (Nat.le_trans (by decide : 14 ≤ 10 ^ 12)
                    (Nat.le_mul_of_pos_right _ hsch)) hpow
                  exact Nat.le_trans ha (Nat.le_mul_of_pos_left _ hK1)
                omega
      have hprev' : ∀ U ∈ prev ++ [s.sequent], U.depth ≤ d ∧ U.size ≤ S_max := by
        intro U hU
        rcases List.mem_append.mp hU with hU1 | hU2
        · exact hprev U hU1
        · rw [List.mem_singleton.mp hU2]; exact ⟨hs_d, hs_sz⟩
      have h2 := qsim_qpktSteps_to_qefDerives hSH ss (prev ++ [s.sequent]) hv.2 hprev'
        (fun x hx => hsteps x (List.mem_cons_of_mem _ hx)) T hT
      have h2' : QEFDerives Φ (pcnfVarBound Φ) []
          (ac0SeqToPForm (pktSeqToBSeq H s.sequent) :: (prev.map (pktSeqToBSeq H)).map ac0SeqToPForm)
          (ac0SeqToPForm (pktSeqToBSeq H T)) (ss.length * K) :=
        h2.mono (fun x hx => by
          rw [List.map_append, List.map_append, List.map_singleton, List.map_singleton] at hx
          rcases List.mem_append.mp hx with h1' | h2'
          · exact List.mem_cons_of_mem _ h1'
          · rw [List.mem_singleton.mp h2']; exact List.mem_cons_self) (Nat.le_refl _)
      have hch := QEFDerives.chain h1 h2'
      refine hch.mono (fun _ h => h) ?_
      have heq : (s :: ss).length * K = K + ss.length * K := by
        rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.le_of_eq heq.symm

/-- **Polynomial Simulation `TC⁰-Frege + ∀-red ≤_p Frege + ∀-red`:**
Every depth-`d` `QTC0FregeProof d Φ` of symbol size `S` compiles into an explicit unrestricted
Hilbert `QFregeProof Φ` of polynomial size
`≤ 2 ^ 205 * schemaMaxTree * 8192 ^ (6 * d) * (S + 4) ^ (48 * d + 73)`. -/
theorem qTC0Frege_p_simulates_in_qFrege {d : Nat} {Φ : PCNF} (π : QTC0FregeProof d Φ) :
    ∃ π' : QFregeProof Φ,
      π'.proofSize ≤
        2 ^ 205 * schemaMaxTree * 8192 ^ (6 * d) * (π.symbolSize + 4) ^ (48 * d + 73) := by
  let S := π.symbolSize
  let H := Nat.log2 S + 1
  have hS1 : 1 ≤ S := by dsimp only [S, QTC0FregeProof.symbolSize]; omega
  have hSH : S ≤ 2 ^ H := Nat.le_of_lt (Nat.lt_log2_self)
  have h2H : 2 ^ H ≤ 2 * S := by
    have hlog := Nat.log2_self_le (by omega : S ≠ 0)
    dsimp only [H]; rw [Nat.pow_succ]; omega
  have hfold_mem : ∀ (l : List (PKTSequent (pcnfVarBound Φ))) (acc : Nat),
      (∀ T ∈ l, T.size ≤ l.foldl (fun a U => a + U.size) acc) ∧
        acc + l.length ≤ l.foldl (fun a U => a + U.size) acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨(fun _ h => by cases h), by simp⟩
    | cons x xs ih =>
        intro acc
        have hpos : 1 ≤ x.size := by simp [PKTSequent.size]
        obtain ⟨hm, hl⟩ := ih (acc + x.size)
        have hacc_le : ∀ (ys : List (PKTSequent (pcnfVarBound Φ))) (a : Nat),
            a ≤ ys.foldl (fun u v => u + v.size) a := by
          intro ys; induction ys with
          | nil => intro a; exact Nat.le_refl a
          | cons y ys ihy => intro a; exact Nat.le_trans (by omega) (ihy (a + y.size))
        simp only [List.foldl_cons, List.length_cons]
        refine ⟨fun T hT => ?_, by omega⟩
        rcases List.mem_cons.mp hT with rfl | hT'
        · have := hacc_le xs (acc + T.size); omega
        · exact hm T hT'
  have hsteps_bd : ∀ s ∈ π.steps, s.sequent.depth ≤ d ∧ s.sequent.size ≤ S := fun s hs =>
    ⟨π.depth_le s hs, Nat.le_trans ((hfold_mem (π.steps.map QPKTStep.sequent) 0).1 s.sequent
      (List.mem_map_of_mem hs)) (by dsimp only [S, QTC0FregeProof.symbolSize]; omega)⟩
  have hlen_le : π.steps.length ≤ S := by
    have := (hfold_mem (π.steps.map QPKTStep.sequent) 0).2
    rw [List.length_map] at this; dsimp only [S, QTC0FregeProof.symbolSize]; omega
  have hempty_run : (⟨[], []⟩ : PKTSequent (pcnfVarBound Φ)) ∈ qpktRun [] π.steps := by
    rw [qpktRun_nil_eq_map, ← π.last_empty]
    exact List.mem_map_of_mem (List.getLast_mem π.nonempty)
  have hq := qsim_qpktSteps_to_qefDerives (Φ := Φ) (H := H) (d := d) (S_max := S) hSH
    π.steps [] π.valid (fun _ h => by cases h) hsteps_bd ⟨[], []⟩ hempty_run
  obtain ⟨ext, hv_ext, hsz_ext, hbot_mem⟩ := hq [] rfl (fun _ h => by cases h)
  simp only [List.nil_append, ac0SeqToPForm, pktSeqToBSeq, bseq, List.map_nil, PForm.wrapImp,
    pformOrList] at hv_ext hbot_mem
  obtain ⟨ib, hib⟩ := List.getElem?_of_mem hbot_mem
  have hL : ext.length = (ext.map QEFStep.formula).length := (List.length_map _).symm
  have hbot_lt : ib < (ext.map QEFStep.formula).length := (List.getElem?_eq_some_iff.mp hib).1
  let tail : List QEFStep :=
    [ .prop (.rule 1 [] (fun v => if v = 0 then PForm.bot else if v = 1 then PForm.bot.imp PForm.bot else PForm.bot)),
      .prop (.rule 0 [] (fun v => if v = 0 then PForm.bot else PForm.bot.imp PForm.bot)),
      .prop (.rule 3 [ext.length, ext.length + 1]
        (fun v => if v = 0 then PForm.bot.imp ((PForm.bot.imp PForm.bot).imp PForm.bot)
          else (PForm.bot.imp (PForm.bot.imp PForm.bot)).imp (PForm.bot.imp PForm.bot))),
      .prop (.rule 0 [] (fun _ => PForm.bot)),
      .prop (.rule 3 [ext.length + 2, ext.length + 3]
        (fun v => if v = 0 then PForm.bot.imp (PForm.bot.imp PForm.bot)
          else PForm.bot.imp PForm.bot)),
      .prop (.rule 3 [ext.length + 4, ib] (fun _ => PForm.bot)) ]
  have htail_val : qefStepsValid Φ (pcnfVarBound Φ) [] (ext.map QEFStep.formula) tail = true := by
    have hgd_off : ∀ (tl : List PForm) (j : Nat),
        (ext.map QEFStep.formula ++ tl).getD (ext.length + j) PForm.bot = tl.getD j PForm.bot :=
      fun tl j => by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hL,
          List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    have hgd_0 : ∀ (tl : List PForm),
        (ext.map QEFStep.formula ++ tl).getD ext.length PForm.bot = tl.getD 0 PForm.bot :=
      fun tl => by simpa only [Nat.add_zero] using hgd_off tl 0
    have hgd_b : ∀ tl, (ext.map QEFStep.formula ++ tl).getD ib PForm.bot = PForm.bot := fun tl => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hbot_lt, hib]; rfl
    dsimp only [tail, qefStepsValid, QEFStep.formula, GenFregeStep.formula, stdPFormRules,
      pformLang, PForm.subst]
    simp only [List.append_assoc, List.singleton_append, Bool.and_eq_true]
    refine ⟨rfl, rfl, ?_, rfl, ?_, ?_, trivial⟩
    · dsimp only [QEFStep.isValid, GenFregeStep.isValid, stdPFormRules, GenFregeStep.formula,
        pformLang, PForm.subst]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, show (3 : Nat) < 4 by decide,
        ↓reduceDIte, List.getElem_cons_succ, List.getElem_cons_zero, List.zip_cons_cons,
        List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true, hgd_0, hgd_off,
        List.getD_cons_zero, List.getD_cons_succ, List.length_append, ← hL,
        PForm.maxVarSucc, Nat.max_self, Nat.zero_le, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨trivial, ⟨by omega, rfl⟩, ⟨by omega, rfl⟩⟩, by simp [PForm.subst, PForm.maxVarSucc]⟩
    · dsimp only [QEFStep.isValid, GenFregeStep.isValid, stdPFormRules, GenFregeStep.formula,
        pformLang, PForm.subst]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, show (3 : Nat) < 4 by decide,
        ↓reduceDIte, List.getElem_cons_succ, List.getElem_cons_zero, List.zip_cons_cons,
        List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true, hgd_off,
        List.getD_cons_zero, List.getD_cons_succ, List.length_append, ← hL,
        PForm.maxVarSucc, Nat.max_self, Nat.zero_le, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨trivial, ⟨by omega, rfl⟩, ⟨by omega, rfl⟩⟩, by simp [PForm.subst, PForm.maxVarSucc]⟩
    · dsimp only [QEFStep.isValid, GenFregeStep.isValid, stdPFormRules, GenFregeStep.formula,
        pformLang, PForm.subst]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, show (3 : Nat) < 4 by decide,
        ↓reduceDIte, List.getElem_cons_succ, List.getElem_cons_zero, List.zip_cons_cons,
        List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true, hgd_off, hgd_b,
        List.getD_cons_zero, List.getD_cons_succ, List.length_append, ← hL,
        PForm.maxVarSucc, Nat.zero_le, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨trivial, ⟨by omega, rfl⟩, ⟨by omega, rfl⟩⟩, by simp [PForm.subst, PForm.maxVarSucc]⟩
  let π' : QFregeProof Φ :=
    { steps := ext ++ tail
      valid := by rw [qefStepsValid_append, hv_ext, Bool.true_and, qefRun_nil_eq_map]; exact htail_val
      nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      last_bot := by
        simp only [tail, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]; rfl }
  refine ⟨π', ?_⟩
  let Z := 2 * (S + 4)
  have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
  have hH_lt : H < 2 ^ H := Nat.lt_two_pow_self
  have h2H_Z : 2 ^ H ≤ Z := by dsimp only [Z]; omega
  have hpowH : ∀ b k : Nat, b ≤ 2 ^ k → b ^ H ≤ Z ^ k := fun b k hb => by
    have h1 : b ^ H ≤ (2 ^ k) ^ H := Nat.pow_le_pow_left hb H
    rw [← Nat.pow_mul, Nat.mul_comm k H, Nat.pow_mul] at h1
    exact Nat.le_trans h1 (Nat.pow_le_pow_left h2H_Z k)
  have h156 : 156 ^ H ≤ Z ^ 8 := hpowH 156 8 (by decide)
  have h78 : 78 ^ H ≤ Z ^ 7 := hpowH 78 7 (by decide)
  have hB : pktBlowup H ≤ 32 * Z ^ 8 := by unfold pktBlowup; exact Nat.mul_le_mul_left 32 h156
  have hBd : (pktBlowup H) ^ d ≤ 32 ^ d * Z ^ (8 * d) := by
    have h1 := Nat.pow_le_pow_left hB d; rwa [Nat.mul_pow, ← Nat.pow_mul] at h1
  have hE_le : qsimEForm H d S + 1 ≤ 2 * 32 ^ d * Z ^ (8 * d + 1) := by
    have h1 := Nat.mul_le_mul hBd (show S ≤ Z by dsimp only [Z]; omega)
    rw [Nat.mul_assoc, ← Nat.pow_succ, Nat.succ_eq_add_one] at h1
    have hpos : 1 ≤ 32 ^ d * Z ^ (8 * d + 1) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hZ1)
    have h2 : 2 * 32 ^ d * Z ^ (8 * d + 1) = 32 ^ d * Z ^ (8 * d + 1) + 32 ^ d * Z ^ (8 * d + 1) := by
      rw [Nat.two_mul, Nat.add_mul]
    dsimp only [qsimEForm]; omega
  have hEbit_le : 2 * 78 ^ H * (qsimEForm H d S + 1) ≤ 4 * 32 ^ d * Z ^ (8 * d + 8) := by
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h78) hE_le
    have heq : 2 * Z ^ 7 * (2 * 32 ^ d * Z ^ (8 * d + 1)) = 4 * 32 ^ d * Z ^ (8 * d + 8) := by
      calc 2 * Z ^ 7 * (2 * 32 ^ d * Z ^ (8 * d + 1))
          = (2 * 2) * 32 ^ d * (Z ^ 7 * Z ^ (8 * d + 1)) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 4 * 32 ^ d * Z ^ (7 + (8 * d + 1)) := by rw [← Nat.pow_add]
        _ = 4 * 32 ^ d * Z ^ (8 * d + 8) := by rw [show 7 + (8 * d + 1) = 8 * d + 8 by omega]
    rwa [heq] at hm
  have h2H4 : 2 ^ (2 * H + 4) ≤ 16 * Z ^ 2 := by
    rw [Nat.pow_add, Nat.pow_mul, show (2 : Nat) ^ 4 = 16 by decide, Nat.mul_comm _ 16]
    have hsq : (2 ^ H) ^ 2 ≤ Z ^ 2 := Nat.pow_le_pow_left h2H_Z 2
    rw [← Nat.pow_mul, Nat.mul_comm H 2] at hsq
    rw [← Nat.pow_mul]; exact Nat.mul_le_mul_left 16 hsq
  have htmpl_le : tmplSize H ≤ 2 ^ 12 * Z ^ 8 := by
    dsimp only [tmplSize, ttSize]
    have hmul : 16 * Z ^ 2 * (2 * (78 * Z) + 5) ≤ 2576 * Z ^ 3 := by
      have hb := Nat.mul_le_mul_left (16 * Z ^ 2) (show 2 * (78 * Z) + 5 ≤ 161 * Z by omega)
      have heq : 16 * Z ^ 2 * (161 * Z) = 2576 * Z ^ 3 := by
        calc 16 * Z ^ 2 * (161 * Z) = (16 * 161) * (Z ^ 2 * Z) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = 2576 * Z ^ 3 := by rw [← Nat.pow_succ]
      rwa [heq] at hb
    have hm1 := Nat.mul_le_mul h2H4 (show 2 * (78 * 2 ^ H) + 5 ≤ 2 * (78 * Z) + 5 by omega)
    have h3 : 2 ^ (2 * H + 4) * (2 * (78 * 2 ^ H) + 5) ≤ 2576 * Z ^ 3 := Nat.le_trans hm1 hmul
    have hZ38 : Z ^ 3 ≤ Z ^ 8 := Nat.pow_le_pow_right hZ1 (by decide : 3 ≤ 8)
    exact Nat.le_trans h3 (Nat.mul_le_mul (by decide : 2576 ≤ 2 ^ 12) hZ38)
  have hbac_le : bacSteps H ≤ 2 ^ 19 * Z ^ 11 := by
    dsimp only [bacSteps]
    have h3H : 2 ^ (3 * H + 5) ≤ 32 * Z ^ 3 := by
      rw [Nat.pow_add, Nat.pow_mul, show (2 : Nat) ^ 5 = 32 by decide]
      have h8 := hpowH 8 3 (by decide)
      rw [show (2 : Nat) ^ 3 = 8 by decide, Nat.mul_comm]
      exact Nat.mul_le_mul_left 32 h8
    have h2t : 2 * tmplSize H + 2 ≤ 2 ^ 14 * Z ^ 8 := by
      have hpos : 1 ≤ Z ^ 8 := Nat.pow_pos hZ1
      have h2t' : 2 * tmplSize H ≤ 2 * (2 ^ 12 * Z ^ 8) := Nat.mul_le_mul_left 2 htmpl_le
      have hpow13 : 2 * (2 ^ 12 * Z ^ 8) = 2 ^ 13 * Z ^ 8 := by
        rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ 12), ← Nat.pow_succ]
      have h14 : 2 ^ 14 * Z ^ 8 = 2 ^ 13 * Z ^ 8 + 2 ^ 13 * Z ^ 8 := by
        rw [show (14 : Nat) = 13 + 1 by decide, Nat.pow_succ, Nat.mul_two, Nat.add_mul]
      have hZ8 : 2 ≤ 2 ^ 13 * Z ^ 8 := by
        have h213 : 2 ≤ 2 ^ 13 := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 1 ≤ 13)
          rwa [Nat.pow_one] at this
        exact Nat.le_trans h213 (Nat.le_mul_of_pos_right _ hpos)
      omega
    have hm := Nat.mul_le_mul h3H h2t
    have heq : 32 * Z ^ 3 * (2 ^ 14 * Z ^ 8) = 2 ^ 19 * Z ^ 11 := by
      calc 32 * Z ^ 3 * (2 ^ 14 * Z ^ 8) = (2 ^ 5 * 2 ^ 14) * (Z ^ 3 * Z ^ 8) := by
            rw [show (32 : Nat) = 2 ^ 5 by decide]
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 2 ^ 19 * Z ^ 11 := by rw [← Nat.pow_add, ← Nat.pow_add]
    rwa [heq] at hm
  have hwidth_le : qsimWidth H d S + 4 ≤ 2 ^ 11 * 32 ^ d * Z ^ (8 * d + 10) := by
    dsimp only [qsimWidth, widthReq, ttSize]
    have hEbit_pos : 1 ≤ 2 * 78 ^ H * (qsimEForm H d S + 1) :=
      Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (by omega)
    have h2e : 2 * (2 * 78 ^ H * (qsimEForm H d S + 1)) + 5 ≤
        7 * (2 * 78 ^ H * (qsimEForm H d S + 1)) := by omega
    have htt : 2 ^ (2 * H + 4) * (2 * (2 * 78 ^ H * (qsimEForm H d S + 1)) + 5) ≤
        448 * 32 ^ d * Z ^ (8 * d + 10) := by
      have hm := Nat.mul_le_mul h2H4 (Nat.le_trans h2e (Nat.mul_le_mul_left 7 hEbit_le))
      have heq : 16 * Z ^ 2 * (7 * (4 * 32 ^ d * Z ^ (8 * d + 8))) =
          448 * 32 ^ d * Z ^ (8 * d + 10) := by
        calc 16 * Z ^ 2 * (7 * (4 * 32 ^ d * Z ^ (8 * d + 8)))
            = (16 * 7 * 4) * 32 ^ d * (Z ^ (8 * d + 8) * Z ^ 2) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = 448 * 32 ^ d * Z ^ (8 * d + 10) := by
                rw [← Nat.pow_add, show 8 * d + 8 + 2 = 8 * d + 10 by omega]
      rwa [heq] at hm
    have hZ_pow : Z ^ (8 * d + 1) ≤ Z ^ (8 * d + 10) ∧ Z ^ (8 * d + 9) ≤ Z ^ (8 * d + 10) ∧
        1 ≤ 32 ^ d * Z ^ (8 * d + 10) :=
      ⟨Nat.pow_le_pow_right hZ1 (by omega), Nat.pow_le_pow_right hZ1 (by omega),
       Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hZ1)⟩
    have h1 : 4 * (2 ^ (2 * H + 4) * (2 * (2 * 78 ^ H * (qsimEForm H d S + 1)) + 5)) ≤
        1792 * 32 ^ d * Z ^ (8 * d + 10) :=
      Nat.le_trans (Nat.mul_le_mul_left 4 htt) (Nat.le_of_eq (by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc, show 4 * 448 = 1792 by decide]))
    have h2 : (3 * H + 8) * (2 * 78 ^ H * (qsimEForm H d S + 1)) ≤
        44 * 32 ^ d * Z ^ (8 * d + 10) := by
      have h3H8 : 3 * H + 8 ≤ 11 * Z := by dsimp only [Z] at *; omega
      have hm := Nat.mul_le_mul h3H8 hEbit_le
      have heq : 11 * Z * (4 * 32 ^ d * Z ^ (8 * d + 8)) = 44 * 32 ^ d * Z ^ (8 * d + 9) := by
        calc 11 * Z * (4 * 32 ^ d * Z ^ (8 * d + 8))
            = (11 * 4) * 32 ^ d * (Z ^ (8 * d + 8) * Z) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = 44 * 32 ^ d * Z ^ (8 * d + 9) := by rw [← Nat.pow_succ, Nat.succ_eq_add_one]
      rw [heq] at hm
      exact Nat.le_trans hm (Nat.mul_le_mul_left _ hZ_pow.2.1)
    have h3 : 16 * qsimEForm H d S ≤ 32 * 32 ^ d * Z ^ (8 * d + 10) :=
      Nat.le_trans (Nat.mul_le_mul_left 16 (Nat.le_trans (by omega : qsimEForm H d S ≤ qsimEForm H d S + 1)
        (Nat.le_trans hE_le (Nat.mul_le_mul_left _ hZ_pow.1)))) (Nat.le_of_eq (by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc, show 16 * 2 = 32 by decide]))
    have h80 : 80 ≤ 80 * (32 ^ d * Z ^ (8 * d + 10)) := Nat.le_mul_of_pos_right 80 hZ_pow.2.2
    have hsum : 44 * 32 ^ d * Z ^ (8 * d + 10) + 1792 * 32 ^ d * Z ^ (8 * d + 10) +
        32 * 32 ^ d * Z ^ (8 * d + 10) + 80 * (32 ^ d * Z ^ (8 * d + 10)) ≤
        2 ^ 11 * 32 ^ d * Z ^ (8 * d + 10) := by
      simp only [Nat.mul_assoc, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by decide)
    omega
  have hbuss_le : qsimBussCost H S ≤ 2 ^ 24 * Z ^ 12 := by
    dsimp only [qsimBussCost]
    have hpos11 : 1 ≤ Z ^ 11 := Nat.pow_pos hZ1
    have hpos12 : 1 ≤ Z ^ 12 := Nat.pow_pos hZ1
    have hH2 : H + 2 ≤ 2 * Z := by omega
    have h2H2 : 2 ^ (H + 2) ≤ 4 * Z := by rw [Nat.pow_succ, Nat.pow_succ]; omega
    have hbac4 : bacSteps H + 4 ≤ 2 ^ 20 * Z ^ 11 := by
      have h20 : 2 ^ 20 * Z ^ 11 = 2 ^ 19 * Z ^ 11 + 2 ^ 19 * Z ^ 11 := by
        rw [show (20 : Nat) = 19 + 1 by decide, Nat.pow_succ, Nat.mul_two, Nat.add_mul]
      have h4 : 4 ≤ 2 ^ 19 * Z ^ 11 :=
        Nat.le_trans (Nat.le_trans (by decide : 4 ≤ 2 ^ 2)
          (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 2 ≤ 19)))
          (Nat.le_mul_of_pos_right _ hpos11)
      rw [h20]; exact Nat.add_le_add hbac_le h4
    have hbac6 : bacSteps H + 6 ≤ 2 ^ 20 * Z ^ 11 := by
      have h20 : 2 ^ 20 * Z ^ 11 = 2 ^ 19 * Z ^ 11 + 2 ^ 19 * Z ^ 11 := by
        rw [show (20 : Nat) = 19 + 1 by decide, Nat.pow_succ, Nat.mul_two, Nat.add_mul]
      have h6 : 6 ≤ 2 ^ 19 * Z ^ 11 :=
        Nat.le_trans (Nat.le_trans (by decide : 6 ≤ 2 ^ 3)
          (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 3 ≤ 19)))
          (Nat.le_mul_of_pos_right _ hpos11)
      rw [h20]; exact Nat.add_le_add hbac_le h6
    have hm1 : 4 * (H + 2) * (bacSteps H + 4) ≤ 2 ^ 23 * Z ^ 12 := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hH2) hbac4
      have heq : 4 * (2 * Z) * (2 ^ 20 * Z ^ 11) = 2 ^ 23 * Z ^ 12 := by
        calc 4 * (2 * Z) * (2 ^ 20 * Z ^ 11) = (2 ^ 3 * 2 ^ 20) * (Z ^ 11 * Z) := by
              rw [show (4 : Nat) * (2 * Z) = (2 ^ 3) * Z by rw [← Nat.mul_assoc]; rfl]
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = 2 ^ 23 * Z ^ 12 := by rw [← Nat.pow_add, ← Nat.pow_succ]
      rwa [heq] at hm
    have hm2 : 2 ^ (H + 2) * (bacSteps H + 6) ≤ 2 ^ 22 * Z ^ 12 := by
      have hm := Nat.mul_le_mul h2H2 hbac6
      have heq : 4 * Z * (2 ^ 20 * Z ^ 11) = 2 ^ 22 * Z ^ 12 := by
        calc 4 * Z * (2 ^ 20 * Z ^ 11) = (2 ^ 2 * 2 ^ 20) * (Z ^ 11 * Z) := by
              rw [show (4 : Nat) = 2 ^ 2 by decide]
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = 2 ^ 22 * Z ^ 12 := by rw [← Nat.pow_add, ← Nat.pow_succ]
      rwa [heq] at hm
    have hS12 : 10 * S + 40 ≤ 60 * Z ^ 12 := by
      have hZ12 : Z ≤ Z ^ 12 := by
        have := Nat.pow_le_pow_right hZ1 (by decide : 1 ≤ 12); rwa [Nat.pow_one] at this
      dsimp only [Z] at *; omega
    have hsum : 2 ^ 23 * Z ^ 12 + 2 ^ 22 * Z ^ 12 + 60 * Z ^ 12 ≤ 2 ^ 24 * Z ^ 12 := by
      simp only [← Nat.add_mul]
      refine Nat.mul_le_mul_right _ ?_
      have h24 : 2 ^ 24 = 2 ^ 23 + 2 ^ 23 := by
        rw [show (24 : Nat) = 23 + 1 by decide, Nat.pow_succ, Nat.mul_two]
      have h23 : 2 ^ 23 = 2 ^ 22 + 2 ^ 22 := by
        rw [show (23 : Nat) = 22 + 1 by decide, Nat.pow_succ, Nat.mul_two]
      have h60 : 60 ≤ 2 ^ 22 :=
        Nat.le_trans (by decide : 60 ≤ 2 ^ 6)
          (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 6 ≤ 22))
      have haux : ∀ a b c : Nat, a = b + b → b = c + c → 60 ≤ c → b + c + 60 ≤ a := by omega
      exact haux (2 ^ 24) (2 ^ 23) (2 ^ 22) h24 h23 h60
    rw [Nat.add_assoc (4 * (H + 2) * (bacSteps H + 4) + 2 ^ (H + 2) * (bacSteps H + 6)) (10 * S) 40]
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hm1 hm2) hS12) hsum
  have hw6 : (qsimWidth H d S + 4) ^ 6 ≤ 2 ^ 66 * 32 ^ (6 * d) * Z ^ (48 * d + 60) := by
    have h1 := Nat.pow_le_pow_left hwidth_le 6
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at h1
    have heq1 : d * 6 = 6 * d := Nat.mul_comm d 6
    have heq2 : (8 * d + 10) * 6 = 48 * d + 60 := by omega
    rw [heq1, heq2] at h1; exact h1
  have h10_12 : (10 : Nat) ^ 12 ≤ 2 ^ 40 := by
    have h1 : (10 : Nat) ^ 3 ≤ 2 ^ 10 := by decide
    have h2 := Nat.pow_le_pow_left h1 4
    rwa [← Nat.pow_mul, ← Nat.pow_mul] at h2
  have hstep_le : π.steps.length * (qsimBussCost H S * (10 ^ 12 * schemaMaxTree *
      (qsimWidth H d S + 4) ^ 6)) ≤
      2 ^ 130 * schemaMaxTree * 32 ^ (6 * d) * Z ^ (48 * d + 73) := by
    have hlen_Z : π.steps.length ≤ Z := by dsimp only [Z]; omega
    have hm1 := Nat.mul_le_mul (Nat.mul_le_mul_right schemaMaxTree h10_12) hw6
    have hm2 := Nat.mul_le_mul hbuss_le hm1
    have hm3 := Nat.mul_le_mul hlen_Z hm2
    have heq : Z * (2 ^ 24 * Z ^ 12 * (2 ^ 40 * schemaMaxTree *
        (2 ^ 66 * 32 ^ (6 * d) * Z ^ (48 * d + 60)))) =
        2 ^ 130 * schemaMaxTree * 32 ^ (6 * d) * Z ^ (48 * d + 73) := by
      calc Z * (2 ^ 24 * Z ^ 12 * (2 ^ 40 * schemaMaxTree *
            (2 ^ 66 * 32 ^ (6 * d) * Z ^ (48 * d + 60))))
          = (2 ^ 24 * 2 ^ 40 * 2 ^ 66) * schemaMaxTree * 32 ^ (6 * d) *
              (Z * Z ^ 12 * Z ^ (48 * d + 60)) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 2 ^ 130 * schemaMaxTree * 32 ^ (6 * d) * Z ^ (48 * d + 73) := by
              rw [← Nat.pow_add, ← Nat.pow_add, Nat.mul_comm Z (Z ^ 12), ← Nat.pow_succ,
                ← Nat.pow_add, show 12 + 1 + (48 * d + 60) = 48 * d + 73 by omega]
    rwa [heq] at hm3
  have hZ_expand : 2 ^ 130 * schemaMaxTree * 32 ^ (6 * d) * Z ^ (48 * d + 73) =
      2 ^ 203 * schemaMaxTree * 8192 ^ (6 * d) * (S + 4) ^ (48 * d + 73) := by
    dsimp only [Z]
    rw [Nat.mul_pow, Nat.pow_add 2 (48 * d) 73]
    have h8192 : 32 ^ (6 * d) * 2 ^ (48 * d) = 8192 ^ (6 * d) := by
      rw [show (32 : Nat) = 2 ^ 5 by decide, show (8192 : Nat) = 2 ^ 13 by decide,
        ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add,
        show 5 * (6 * d) + 48 * d = 13 * (6 * d) by omega]
    calc 2 ^ 130 * schemaMaxTree * 32 ^ (6 * d) * (2 ^ (48 * d) * 2 ^ 73 * (S + 4) ^ (48 * d + 73))
        = (2 ^ 130 * 2 ^ 73) * schemaMaxTree * (32 ^ (6 * d) * 2 ^ (48 * d)) *
            (S + 4) ^ (48 * d + 73) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = 2 ^ 203 * schemaMaxTree * 8192 ^ (6 * d) * (S + 4) ^ (48 * d + 73) := by
            rw [← Nat.pow_add, h8192]
  have htail_sz : PForm.listFormSize (tail.map QEFStep.formula) ≤ 200 := by
    simp only [tail, List.map_cons, List.map_nil, QEFStep.formula, GenFregeStep.formula,
      stdPFormRules, pformLang, PForm.subst, PForm.listFormSize, PForm.formSize,
      List.sum_cons, List.sum_nil]
    decide
  have hfold_eq : ∀ (fs : List PForm) (acc : Nat),
      fs.foldl (fun a φ => a + φ.formSize) acc = acc + PForm.listFormSize fs := by
    intro fs; induction fs with
    | nil => intro acc; simp [PForm.listFormSize]
    | cons f fs ih =>
        intro acc
        simp only [List.foldl_cons, ih, PForm.listFormSize, List.map_cons, List.sum_cons]
        omega
  have hpos_rhs : 1 ≤ schemaMaxTree * 8192 ^ (6 * d) * (S + 4) ^ (48 * d + 73) :=
    Nat.mul_pos (Nat.mul_pos schemaMaxTree_pos (Nat.pow_pos (by decide))) (Nat.pow_pos (by omega))
  dsimp only [QFregeProof.proofSize, π']
  rw [hfold_eq, Nat.zero_add, List.map_append, PForm.listFormSize_append]
  have h205 : 2 ^ 203 * schemaMaxTree * 8192 ^ (6 * d) * (S + 4) ^ (48 * d + 73) + 200 + 1 ≤
      2 ^ 205 * schemaMaxTree * 8192 ^ (6 * d) * (S + 4) ^ (48 * d + 73) := by
    let T := schemaMaxTree * 8192 ^ (6 * d) * (S + 4) ^ (48 * d + 73)
    have h4 : 2 ^ 205 = 2 ^ 203 + 3 * 2 ^ 203 := by
      rw [show (205 : Nat) = 203 + 2 by decide, Nat.pow_add, show (2 : Nat) ^ 2 = 4 by decide,
        Nat.mul_comm (2 ^ 203) 4, show (4 : Nat) = 1 + 3 by decide, Nat.add_mul, Nat.one_mul]
    have hdiff : 2 ^ 205 * T = 2 ^ 203 * T + 3 * 2 ^ 203 * T := by rw [h4, Nat.add_mul]
    have h201 : 200 + 1 ≤ 3 * 2 ^ 203 * T :=
      Nat.le_trans (Nat.le_trans (by decide : 200 + 1 ≤ 3 * 2 ^ 7)
        (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 7 ≤ 203))))
        (Nat.le_mul_of_pos_right _ hpos_rhs)
    have hle : 2 ^ 203 * T + (200 + 1) ≤ 2 ^ 205 * T := by
      rw [hdiff]; exact Nat.add_le_add_left h201 (2 ^ 203 * T)
    rw [← Nat.add_assoc] at hle
    have hL1 : 2 ^ 203 * T = 2 ^ 203 * schemaMaxTree * 8192 ^ (6 * d) * (S + 4) ^ (48 * d + 73) := by
      dsimp only [T]; rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    have hL2 : 2 ^ 205 * T = 2 ^ 205 * schemaMaxTree * 8192 ^ (6 * d) * (S + 4) ^ (48 * d + 73) := by
      dsimp only [T]; rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    rw [← hL1, ← hL2]
    exact hle
  have hext_fin : PForm.listFormSize (ext.map QEFStep.formula) ≤
      2 ^ 203 * schemaMaxTree * 8192 ^ (6 * d) * (S + 4) ^ (48 * d + 73) :=
    Nat.le_trans hsz_ext (by rw [← hZ_expand]; exact hstep_le)
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hext_fin htail_sz) 1) h205

/-- **Complete QBF Frege Hierarchy `p`-Simulations:**
Simultaneously packages every link of the Beyersdorff–Bonacina–Chew–Janjic line-based QBF proof
complexity hierarchy:
`Q-Res / QU-Res ≤_p AC⁰-Frege + ∀-red ≤_p TC⁰-Frege + ∀-red ≤_p Frege + ∀-red ≤_p EF + ∀-red`. -/
theorem qbf_frege_hierarchy_p_simulations :
    (∀ {Φ : PCNF} (π : QUResProof Φ),
      ∃ π' : QAC0FregeProof 1 Φ,
        π'.symbolSize ≤
          π.size * (6 * Φ.qprefix.length + 8 * qbfResMaxClauseLen π.steps + 21) *
            (4 * qbfResMaxClauseLen π.steps + 6) + 2) ∧
    (∀ {Φ : PCNF} (π : QResProof Φ),
      ∃ π' : QAC0FregeProof 1 Φ,
        π'.symbolSize ≤
          π.size * (6 * Φ.qprefix.length + 8 * qbfResMaxClauseLen π.steps + 21) *
            (4 * qbfResMaxClauseLen π.steps + 6) + 2) ∧
    (∀ {d : Nat} {Φ : PCNF} (π : QAC0FregeProof d Φ),
      ∃ π' : QTC0FregeProof d Φ, π'.symbolSize = π.symbolSize) ∧
    (∀ {d : Nat} {Φ : PCNF} (π : QTC0FregeProof d Φ),
      ∃ π' : QFregeProof Φ,
        π'.proofSize ≤
          2 ^ 205 * schemaMaxTree * 8192 ^ (6 * d) * (π.symbolSize + 4) ^ (48 * d + 73)) ∧
    (∀ {Φ : PCNF} (π : QFregeProof Φ),
      ∃ π' : QEFProof Φ, π'.proofSize = π.proofSize) :=
  ⟨fun π => qures_p_simulates_in_qAC0Frege π,
   fun π => qres_p_simulates_in_qAC0Frege π,
   fun π => qAC0Frege_p_simulates_in_qTC0Frege π,
   fun π => qTC0Frege_p_simulates_in_qFrege π,
   fun π => qFrege_p_simulates_in_qEF π⟩

end PNP.QBFFregeHierarchySim

