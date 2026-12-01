/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.S12ToG1StarSubstEquiv
import PNP.S12FreeCutElimination

/-!
# Structural Sequent Proof Compiler `S¹₂ → G_1^*`

This module formalizes the recursive structural proof compiler from Buss's bounded arithmetic
`S¹₂` (and its intuitionistic, free-cut-carrying, and full first-order variants `IS¹₂`,
`FullS12Proof`, `FullIS12Proof`, `FOS12Proof BussBasicAx`) to polynomial-size tree-like
quantified propositional proofs in Krajíček–Pudlák's `G_1^*` (Krajíček & Pudlák 1990;
Krajíček 1995, Ch. 9).

## Contents

1. **Section 1 — Sequent Translation, Polynomial Envelopes, and Structural Combinators:**
   `translateSeqPol`, `translateSeq`, `listFormSizePoly`, `polyCostPoly`,
   `gStarB_absorbHeadR`, `gStarB_exchangeR0`, `gStarB_weakenSeq`, and `AllSigma1b` helpers.
2. **Section 2 — `S¹₂` Rule Compilers in `G_1^*`:**
   Constructive polynomial-size compilers for equality reflexivity (`g1StarB_s12_eqRefl`),
   equality substitution (`g1StarB_s12_eqSubst`), bounded existentials (`g1StarB_s12_exBL`,
   `g1StarB_s12_exBR`), sharply bounded quantifiers (`g1StarB_sharp_witness_cases`,
   `g1StarB_s12_exSharpL`, `g1StarB_s12_allSharpR`, `g1StarB_s12_exSharpR`,
   `g1StarB_s12_allSharpL`), and `Σ^b_1-PIND` (`g1StarB_s12_pind`).
3. **Section 3 — `S12Deriv`, Recursive `compileS12ToG1Star`, and `S¹₂ → G_1^*` Theorems:**
   `Type`-valued mirror `S12Deriv`, choice-free lift `s12Proof_to_nonempty_deriv`,
   recursive compiler `compileS12ToG1Star`, and uniform polynomial-size compilation theorems
   for `S12Proof`, `IS12Proof`, `FullS12Proof`, `FullIS12Proof`, and `FOS12Proof BussBasicAx`.
-/

namespace PNP.S12ToG1Star

open PNP.QuantifiedFregeG
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.S12FreeCutElimination

/-- `termSizePoly u` is bounded by `atomCircuitPoly u u`. -/
private theorem eval_termSizePoly_le_atomCircuitPoly {ctx : Nat} (u : PV1Term false ctx) (M : Nat) :
    (termSizePoly u).eval M ≤ (atomCircuitPoly u u).eval M := by
  dsimp only [atomCircuitPoly]
  have h1 := PolyBound.le_eval_add (termSizePoly u) (termSizePoly u) M
  have h2 := PolyBound.le_eval_add ((termSizePoly u).add (termSizePoly u))
    (((PolyBound.const 6).mul ((termBitPoly u).max (termBitPoly u))).add (PolyBound.const 2)) M
  omega

/-- `bitLenTerm` commutes with term substitution `PV1Term.subst σ`. -/
private theorem bitLenTerm_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (t : PV1Term false ctx₁) : (bitLenTerm t).subst σ = bitLenTerm (t.subst σ) := by
  simp only [bitLenTerm, PV1Term.subst]

/-- Substituting `substOne u` into `t.rename Fin.succ` recovers `t`. -/
private theorem pv1Term_subst_rename_succ {ctx : Nat} (u : PV1Term false ctx) :
    ∀ t : PV1Term false ctx, (t.rename Fin.succ).subst (substOne u) = t
  | .var i => rfl
  | .app f args => by
      simp only [PV1Term.rename, PV1Term.subst]
      congr 1; funext j; exact pv1Term_subst_rename_succ u (args j)

/-- Element size bound inside `qListSize`. -/
private theorem qSize_le_qListSize_of_mem {a : QForm} :
    ∀ {xs : List QForm}, a ∈ xs → qSize a ≤ qListSize xs
  | [], h => nomatch h
  | x :: xs, h => by
      rcases List.mem_cons.mp h with rfl | h'
      · simp only [qListSize]; omega
      · have ih := qSize_le_qListSize_of_mem h'
        simp only [qListSize]; omega

/-- Unary-step `polyCost` growth helper (`P -> P + 2`). -/
private theorem polyCost_unary_step {Γ₁ Δ₁ Γ₂ Δ₂ : List QForm} {P : Nat}
    (hLen : Γ₁.length + Δ₁.length ≤ Γ₂.length + Δ₂.length + 1)
    (hSeq : seqSize Γ₁ Δ₁ ≤ seqSize Γ₂ Δ₂) :
    seqSize Γ₂ Δ₂ + polyCost P Γ₁ Δ₁ ≤ polyCost (P + 2) Γ₂ Δ₂ := by
  dsimp only [polyCost]
  have h1 : P * (Γ₁.length + Δ₁.length + P + 20) ^ 2 * (seqSize Γ₁ Δ₁ + P + 20) ≤
      P * (Γ₂.length + Δ₂.length + (P + 2) + 20) ^ 2 * (seqSize Γ₂ Δ₂ + (P + 2) + 20) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left P (Nat.pow_le_pow_left (by omega) 2)) (by omega)
  have hOne : 1 ≤ (Γ₂.length + Δ₂.length + (P + 2) + 20) ^ 2 := one_le_sq_add20 _
  have h2 : seqSize Γ₂ Δ₂ ≤
      2 * (Γ₂.length + Δ₂.length + (P + 2) + 20) ^ 2 * (seqSize Γ₂ Δ₂ + (P + 2) + 20) := by
    have ha : 1 * (seqSize Γ₂ Δ₂ + (P + 2) + 20) ≤
        2 * (Γ₂.length + Δ₂.length + (P + 2) + 20) ^ 2 * (seqSize Γ₂ Δ₂ + (P + 2) + 20) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.one_mul] at ha; omega
  have hAdd : 2 * (Γ₂.length + Δ₂.length + (P + 2) + 20) ^ 2 * (seqSize Γ₂ Δ₂ + (P + 2) + 20) +
      P * (Γ₂.length + Δ₂.length + (P + 2) + 20) ^ 2 * (seqSize Γ₂ Δ₂ + (P + 2) + 20) =
      (P + 2) * (Γ₂.length + Δ₂.length + (P + 2) + 20) ^ 2 * (seqSize Γ₂ Δ₂ + (P + 2) + 20) := by
    rw [← Nat.add_mul, ← Nat.add_mul, Nat.add_comm 2 P]
  exact Nat.le_trans (Nat.add_le_add h2 h1) (Nat.le_of_eq hAdd)

/-- Length of `circuitDefList c b` equals `c.size`. -/
private theorem circuitDefList_length (c : QCircuit) (b : Nat) :
    (circuitDefList c b).length = c.size :=
  circuitDefListAux_length b c.gatesRev

/-- Total `qListSize` of `circuitDefList c b` for atomic-leaf circuits (`maxLeafSize ≤ 1`). -/
private theorem qListSize_circuitDefList_le (c : QCircuit) (b : Nat) (hml : c.maxLeafSize ≤ 1) :
    qListSize (circuitDefList c b) ≤ 11 * c.size := by
  have h := qListSize_circuitDefListAux_le b c.gatesRev
  have hm : c.size * (2 * c.maxLeafSize + 9) ≤ c.size * 11 :=
    Nat.mul_le_mul_left c.size (by omega)
  exact Nat.le_trans (Nat.le_trans h hm) (Nat.le_of_eq (Nat.mul_comm c.size 11))

/-! ## Section 1: Sequent Translation, Polynomial Envelopes, and Structural Combinators -/

/-- Translate a list of `BussForm` formulas under polarity `pol` and bit-vector environment `env`. -/
def translateSeqPol (pol : Bool) {ctx : Nat} (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (fs : List (BussForm ctx)) : List QForm :=
  fs.map (translateBussFormPol pol m env)

/-- Canonical positive (`Σ^q_1`) translation of a `BussForm` list at bit-bounds `m`. -/
def translateSeq {ctx : Nat} (m : Fin ctx → Nat) (fs : List (BussForm ctx)) : List QForm :=
  fs.map (translateBussForm m)

/-- `translateSeq m fs` equals `translateSeqPol true m (stdVarEnv m) fs`. -/
theorem translateSeq_eq_translateSeqPol {ctx : Nat} (m : Fin ctx → Nat)
    (fs : List (BussForm ctx)) :
    translateSeq m fs = translateSeqPol true m (stdVarEnv m) fs := rfl

/-- `translateSeqPol` commutes with renaming a formula list via `translateBussFormPol_rename`. -/
theorem translateSeqPol_map_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (pol : Bool) (m : Fin ctx₂ → Nat) (env : ∀ i : Fin ctx₂, BitVecQ (m i))
    (hQF : ∀ i, BitVecQFree (env i)) (fs : List (BussForm ctx₁)) :
    translateSeqPol pol m env (fs.map (·.rename r)) =
      translateSeqPol pol (fun i => m (r i)) (fun i => env (r i)) fs := by
  induction fs with
  | nil => rfl
  | cons φ rest ih =>
      simp only [translateSeqPol, List.map_cons] at ih ⊢
      rw [translateBussFormPol_rename r m env hQF φ pol, ih]

/-- Polynomial upper bound on `qListSize (translateSeqPol pol m env fs)` for atomic `env`. -/
def listFormSizePoly {ctx : Nat} : List (BussForm ctx) → PolyBound
  | [] => PolyBound.const 1
  | φ :: rest => (formSizePoly φ).add (listFormSizePoly rest)

/-- `qListSize` of a translated `BussForm` list is bounded by `(listFormSizePoly fs).eval M`. -/
theorem qListSize_translateSeqPol_le {ctx : Nat} (pol : Bool) {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) :
    ∀ fs : List (BussForm ctx),
      qListSize (translateSeqPol pol m env fs) ≤ (listFormSizePoly fs).eval M
  | [] => by simp only [translateSeqPol, List.map_nil, qListSize, Nat.zero_le]
  | φ :: rest => by
      simp only [translateSeqPol, List.map_cons, qListSize, listFormSizePoly]
      have h1 := qSize_translateBussFormPol_le φ pol m env (fun i => bitVecQFree_of_atom (hA i))
      have hAt : envMaxQSize m env ≤ 1 := envMaxQSize_of_atom m env hA
      have h1' : qSize (translateBussFormPol pol m env φ) ≤ (formSizePoly φ).eval M := by
        have hM1 := PolyBound.eval_mono (formSizePoly φ) hM
        have hm := Nat.mul_le_mul hM1 hAt
        rw [Nat.mul_one] at hm
        exact Nat.le_trans h1 hm
      have h2 := qListSize_translateSeqPol_le pol env hA hM rest
      dsimp only [translateSeqPol] at h2
      have hAdd := PolyBound.le_eval_add (formSizePoly φ) (listFormSizePoly rest) M
      omega

/-- Pure polynomial bound dominating `polyCost (p.eval M) Γ' Δ'` for translated sequents. -/
def polyCostPoly {ctx : Nat} (p : PolyBound) (Γ Δ : List (BussForm ctx)) : PolyBound :=
  let pL := (p.add (PolyBound.const (Γ.length + Δ.length + 20)))
  let pS := ((listFormSizePoly Γ).add (listFormSizePoly Δ)).add (p.add (PolyBound.const 20))
  (p.add (PolyBound.const 1)).mul ((pL.mul pL).mul pS)

/-- `polyCost (p.eval M)` on a translated sequent is bounded by `(polyCostPoly p Γ Δ).eval M`. -/
theorem polyCost_translateSeqPol_le {ctx : Nat} (p : PolyBound) (Γ Δ : List (BussForm ctx))
    {m : Fin ctx → Nat} (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) :
    polyCost (p.eval M) (translateSeqPol true m env Γ) (translateSeqPol true m env Δ) ≤
      (polyCostPoly p Γ Δ).eval M := by
  let Γ' := translateSeqPol true m env Γ
  let Δ' := translateSeqPol true m env Δ
  let pL := p.add (PolyBound.const (Γ.length + Δ.length + 20))
  let pS := ((listFormSizePoly Γ).add (listFormSizePoly Δ)).add (p.add (PolyBound.const 20))
  have hL : Γ'.length + Δ'.length + p.eval M + 20 ≤ pL.eval M := by
    have h1 := PolyBound.le_eval_add p (PolyBound.const (Γ.length + Δ.length + 20)) M
    rw [PolyBound.eval_const] at h1
    have hG : Γ'.length = Γ.length := List.length_map _
    have hD : Δ'.length = Δ.length := List.length_map _
    dsimp only [pL]; omega
  have hS : seqSize Γ' Δ' + p.eval M + 20 ≤ pS.eval M := by
    have hG := qListSize_translateSeqPol_le true env hA hM Γ
    have hD := qListSize_translateSeqPol_le true env hA hM Δ
    have h1 := PolyBound.le_eval_add (listFormSizePoly Γ) (listFormSizePoly Δ) M
    have h2 := PolyBound.le_eval_add p (PolyBound.const 20) M
    have h3 := PolyBound.le_eval_add ((listFormSizePoly Γ).add (listFormSizePoly Δ))
      (p.add (PolyBound.const 20)) M
    rw [PolyBound.eval_const] at h2
    dsimp only [seqSize, Γ', Δ', pS] at hG hD ⊢; omega
  have hP : p.eval M ≤ (p.add (PolyBound.const 1)).eval M := by
    have h1 := PolyBound.le_eval_add p (PolyBound.const 1) M
    omega
  have hSq : (Γ'.length + Δ'.length + p.eval M + 20) ^ 2 ≤ (pL.mul pL).eval M := by
    rw [Nat.pow_two, PolyBound.eval_mul]
    exact Nat.mul_le_mul hL hL
  dsimp only [polyCost, polyCostPoly]
  rw [PolyBound.eval_mul, PolyBound.eval_mul]
  have hm := Nat.mul_le_mul (Nat.mul_le_mul hP hSq) hS
  simpa only [Nat.mul_assoc] using hm

/-- Every `PolyBound.eval M` satisfies the standard `(M + 2)^deg` envelope. -/
theorem polyBound_eval_le_pow_add2 (p : PolyBound) (M : Nat) :
    p.eval M ≤ p.coeff * (M + 2) ^ p.deg := by
  dsimp only [PolyBound.eval]
  exact Nat.mul_le_mul_left p.coeff (Nat.pow_le_pow_left (by omega) p.deg)

/-- Absorb a duplicate succedent head `A ∈ Δ` in `G_r^*` with overhead independent of `qSize A`. -/
def gStarB_absorbHeadR {r : Nat} {A : QForm} {Γ Δ : List QForm} {P : Nat} (hMem : A ∈ Δ)
    (d : GStarBounded r Γ (A :: Δ) (polyCost P Γ (A :: Δ))) :
    GStarBounded r Γ Δ (polyCost (2 * P + 60) Γ Δ) := by
  have hSub : ∀ x ∈ A :: Δ, x ∈ Δ := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | h'
    · exact hMem
    · exact h'
  have hSzA : qSize A ≤ seqSize Γ Δ := by
    have h1 := qSize_le_qListSize_of_mem hMem
    simp only [seqSize]; omega
  refine (d.subset (fun _ h => h) hSub).mono ?_
  let P' := 2 * P + 60
  let L := Γ.length + Δ.length + P' + 20
  let S := seqSize Γ Δ + P' + 20
  have hLen1 : Γ.length + (A :: Δ).length + P + 20 ≤ L := by
    simp only [L, P', List.length_cons]; omega
  have hSeq1 : seqSize Γ (A :: Δ) + P + 20 ≤ 2 * S := by
    simp only [S, P', seqSize, qListSize] at hSzA ⊢; omega
  have h1 : polyCost P Γ (A :: Δ) ≤ (2 * P) * L ^ 2 * S := by
    dsimp only [polyCost]
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left P (Nat.pow_le_pow_left hLen1 2)) hSeq1
    have hRe : P * L ^ 2 * (2 * S) = 2 * P * L ^ 2 * S := by
      rw [Nat.mul_left_comm (P * L ^ 2) 2 S, ← Nat.mul_assoc, ← Nat.mul_assoc]
    rwa [hRe] at hm
  have hLen2 : Γ.length + Γ.length + (A :: Δ).length + Δ.length + 1 ≤ 2 * L := by
    simp only [L, P', List.length_cons]; omega
  have hSq2 : (Γ.length + Γ.length + (A :: Δ).length + Δ.length + 1) ^ 2 ≤ 4 * L ^ 2 := by
    have hsq := Nat.pow_le_pow_left hLen2 2
    have h4 : (2 * L) ^ 2 = 4 * L ^ 2 := by
      simp only [Nat.pow_two]; rw [Nat.mul_assoc 2, Nat.mul_left_comm L 2, ← Nat.mul_assoc 2 2]
    rwa [h4] at hsq
  have hSeq2 : seqSize Γ (A :: Δ) + seqSize Γ Δ ≤ 3 * S := by
    simp only [S, P', seqSize, qListSize] at hSzA ⊢; omega
  have h2 : 4 * (Γ.length + Γ.length + (A :: Δ).length + Δ.length + 1) ^ 2 *
      (seqSize Γ (A :: Δ) + seqSize Γ Δ) ≤ 48 * L ^ 2 * S := by
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hSq2) hSeq2
    have hRe : 4 * (4 * L ^ 2) * (3 * S) = 48 * L ^ 2 * S := by
      rw [← Nat.mul_assoc 4 4, Nat.mul_assoc 16 (L ^ 2), Nat.mul_left_comm (L ^ 2) 3 S,
        ← Nat.mul_assoc 16 3, ← Nat.mul_assoc 48]
    rwa [hRe] at hm
  have hSum : (2 * P) * L ^ 2 * S + 48 * L ^ 2 * S ≤ P' * L ^ 2 * S := by
    have hAdd : (2 * P) * L ^ 2 * S + 48 * L ^ 2 * S = (2 * P + 48) * L ^ 2 * S := by
      rw [← Nat.add_mul, ← Nat.add_mul]
    rw [hAdd]
    exact Nat.mul_le_mul_right S (Nat.mul_le_mul_right (L ^ 2) (by dsimp only [P']; omega))
  exact Nat.le_trans (Nat.add_le_add h1 h2) hSum

/-- Swap the top two formulas of the succedent in `G_r^*` (`+ 2` budget overhead). -/
def gStarB_exchangeR0 {r : Nat} {Γ Δ : List QForm} {P : Nat} (A B : QForm)
    (d : GStarBounded r Γ (A :: B :: Δ) (polyCost P Γ (A :: B :: Δ))) :
    GStarBounded r Γ (B :: A :: Δ) (polyCost (P + 2) Γ (B :: A :: Δ)) :=
  ⟨.exchangeR (Δ₁ := []) A B d.proof, by
    have hd := d.size_le
    dsimp only [gStarSize, List.nil_append]
    exact Nat.le_trans (Nat.add_le_add_left hd _)
      (polyCost_unary_step (by simp only [List.length_cons]; omega)
        (by simp only [seqSize, qListSize]; omega))⟩

/-- Pure `Nat` arithmetic helper bounding `polyCost P₁ Γ₁ Δ₁ + polyCost P₂ Γ₂ Δ₂` inside
`polyCost (P₁ + P₂ + K + Q + 60) Γ₂ Δ₂` when `Γ₁, Δ₁` have length/size excess at most `K, Q`. -/
private theorem polyCost_subset_combine (L₁ L₂ S₁ S₂ P₁ P₂ K Q : Nat)
    (hL : L₁ ≤ L₂ + K) (hS : S₁ ≤ S₂ + Q) :
    P₁ * (L₁ + P₁ + 20) ^ 2 * (S₁ + P₁ + 20) +
      P₂ * (L₂ + P₂ + 20) ^ 2 * (S₂ + P₂ + 20) ≤
      (P₁ + P₂ + K + Q + 60) * (L₂ + (P₁ + P₂ + K + Q + 60) + 20) ^ 2 *
        (S₂ + (P₁ + P₂ + K + Q + 60) + 20) := by
  let P := P₁ + P₂ + K + Q + 60
  have h1 : P₁ * (L₁ + P₁ + 20) ^ 2 * (S₁ + P₁ + 20) ≤
      P₁ * (L₂ + P + 20) ^ 2 * (S₂ + P + 20) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left P₁ (Nat.pow_le_pow_left (by omega) 2)) (by omega)
  have h2 : P₂ * (L₂ + P₂ + 20) ^ 2 * (S₂ + P₂ + 20) ≤
      P₂ * (L₂ + P + 20) ^ 2 * (S₂ + P + 20) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left P₂ (Nat.pow_le_pow_left (by omega) 2)) (by omega)
  have hSum : P₁ * (L₂ + P + 20) ^ 2 * (S₂ + P + 20) +
      P₂ * (L₂ + P + 20) ^ 2 * (S₂ + P + 20) =
      (P₁ + P₂) * (L₂ + P + 20) ^ 2 * (S₂ + P + 20) := by
    rw [← Nat.add_mul, ← Nat.add_mul]
  exact Nat.le_trans (Nat.add_le_add h1 h2)
    (by rw [hSum]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

/-- Polynomial envelope for weakening/contraction/permutation of a translated sequent. -/
def weakenSeqPoly {ctx : Nat} (p : PolyBound) (Γ₁ Δ₁ : List (BussForm ctx)) : PolyBound :=
  (p.add ((PolyBound.const 2).mul ((listFormSizePoly Γ₁).add (listFormSizePoly Δ₁)))).add
    (PolyBound.const (2 * (Γ₁.length + Δ₁.length) + 120))

/-- General structural weakening/contraction/exchange on translated `BussForm` sequents. -/
def gStarB_weakenSeq {r ctx : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List (BussForm ctx)}
    (hL : ∀ γ ∈ Γ₁, γ ∈ Γ₂) (hR : ∀ δ ∈ Δ₁, δ ∈ Δ₂)
    {m : Fin ctx → Nat} (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) {p : PolyBound}
    (d : GStarBounded r (translateSeqPol true m env Γ₁) (translateSeqPol true m env Δ₁)
      (polyCost (p.eval M) (translateSeqPol true m env Γ₁) (translateSeqPol true m env Δ₁))) :
    GStarBounded r (translateSeqPol true m env Γ₂) (translateSeqPol true m env Δ₂)
      (polyCost ((weakenSeqPoly p Γ₁ Δ₁).eval M)
        (translateSeqPol true m env Γ₂) (translateSeqPol true m env Δ₂)) := by
  let Γ₁' := translateSeqPol true m env Γ₁
  let Δ₁' := translateSeqPol true m env Δ₁
  let Γ₂' := translateSeqPol true m env Γ₂
  let Δ₂' := translateSeqPol true m env Δ₂
  have hL' : ∀ a ∈ Γ₁', a ∈ Γ₂' := fun a ha => by
    rcases List.mem_map.mp ha with ⟨γ, hγ, rfl⟩
    exact List.mem_map.mpr ⟨γ, hL γ hγ, rfl⟩
  have hR' : ∀ b ∈ Δ₁', b ∈ Δ₂' := fun b hb => by
    rcases List.mem_map.mp hb with ⟨δ, hδ, rfl⟩
    exact List.mem_map.mpr ⟨δ, hR δ hδ, rfl⟩
  let K := Γ₁.length + Δ₁.length
  let Q := ((listFormSizePoly Γ₁).add (listFormSizePoly Δ₁)).eval M
  have hLen : Γ₁'.length + Δ₁'.length ≤ Γ₂'.length + Δ₂'.length + K := by
    have h1 : Γ₁'.length = Γ₁.length := List.length_map _
    have h2 : Δ₁'.length = Δ₁.length := List.length_map _
    dsimp only [K]; omega
  have hSz : seqSize Γ₁' Δ₁' ≤ seqSize Γ₂' Δ₂' + Q := by
    have h1 := qListSize_translateSeqPol_le true env hA hM Γ₁
    have h2 := qListSize_translateSeqPol_le true env hA hM Δ₁
    have h3 := PolyBound.le_eval_add (listFormSizePoly Γ₁) (listFormSizePoly Δ₁) M
    dsimp only [seqSize, Γ₁', Δ₁', Q] at h1 h2 ⊢; omega
  let dSub := d.subsetPoly (K := K) (Q := Q) hL' hR' hLen hSz
  refine dSub.mono ?_
  have hComb := polyCost_subset_combine (Γ₁'.length + Δ₁'.length) (Γ₂'.length + Δ₂'.length)
    (seqSize Γ₁' Δ₁') (seqSize Γ₂' Δ₂') (p.eval M) (32 + K + Q) K Q hLen hSz
  have hMono : p.eval M + (32 + K + Q) + K + Q + 60 ≤ (weakenSeqPoly p Γ₁ Δ₁).eval M := by
    have ha1 := PolyBound.le_eval_add p
      ((PolyBound.const 2).mul ((listFormSizePoly Γ₁).add (listFormSizePoly Δ₁))) M
    have ha2 := PolyBound.le_eval_add
      (p.add ((PolyBound.const 2).mul ((listFormSizePoly Γ₁).add (listFormSizePoly Δ₁))))
      (PolyBound.const (2 * (Γ₁.length + Δ₁.length) + 120)) M
    rw [PolyBound.eval_mul, PolyBound.eval_const] at ha1
    rw [PolyBound.eval_const] at ha2
    dsimp only [weakenSeqPoly, K, Q] at ha1 ha2 ⊢; omega
  exact Nat.le_trans hComb (polyCost_mono hMono Γ₂' Δ₂')

/-- `AllSigma1b` is preserved by variable renaming. -/
theorem allSigma1b_map_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    {Γ : List (BussForm ctx₁)} (hΓ : AllSigma1b Γ) :
    AllSigma1b (Γ.map (·.rename r)) := by
  intro φ hφ
  rcases List.mem_map.mp hφ with ⟨ψ, hψ, rfl⟩
  rw [isSigma1b_rename]; exact hΓ ψ hψ

/-- `AllSigma1b` on a cons list decomposes into head and tail. -/
theorem allSigma1b_cons_iff {ctx : Nat} {φ : BussForm ctx} {Γ : List (BussForm ctx)} :
    AllSigma1b (φ :: Γ) ↔ IsSigma1b φ = true ∧ AllSigma1b Γ := by
  constructor
  · intro h
    exact ⟨h φ List.mem_cons_self, fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)⟩
  · rintro ⟨h1, h2⟩ ψ hψ
    rcases List.mem_cons.mp hψ with rfl | h'
    · exact h1
    · exact h2 ψ h'

/-- Chain-cut `Γ ⊢ A :: Δ` with `A :: Γ ⊢ B :: Δ` to derive `Γ ⊢ B :: Δ` in `G_r^*`. -/
def gStarB_cutR_poly {r : Nat} {Γ Δ : List QForm} {P₁ P₂ : Nat} (A B : QForm) (ASz : Nat)
    (hSig : IsSigmaQ r A = true) (hSz : qSize A ≤ ASz)
    (d₁ : GStarBounded r Γ (A :: Δ) (polyCost P₁ Γ (A :: Δ)))
    (d₂ : GStarBounded r (A :: Γ) (B :: Δ) (polyCost P₂ (A :: Γ) (B :: Δ))) :
    GStarBounded r Γ (B :: Δ) (polyCost (P₁ + P₂ + ASz + 12) Γ (B :: Δ)) :=
  (gStarB_cut_poly A ASz hSig hSz (gStarB_exchangeR0 B A (gStarB_weakenR_poly B d₁)) d₂).mono
    (polyCost_mono (by omega) Γ (B :: Δ))

/-- Trivial `G_r^*` derivation of `qIff .bot .bot` with sequent-independent `polyCost 20 Γ Δ`. -/
def gStarB_qIff_bot_bot {r : Nat} (Γ Δ : List QForm) :
    GStarBounded r Γ (qIff .bot .bot :: Δ) (polyCost 20 Γ Δ) :=
  let dImp := gStarB_impR_poly2 .bot .bot (gStarB_ax_poly .bot List.mem_cons_self List.mem_cons_self)
  let d : GStarBounded r Γ (qIff .bot .bot :: Δ) (polyCost 10 Γ (qIff .bot .bot :: Δ)) :=
    (gStarB_andR_poly (.imp .bot .bot) (.imp .bot .bot) dImp dImp).mono (polyCost_mono (by omega) _ _)
  d.dropRPoly (Rsz := 7) (by decide) |>.mono (polyCost_mono (by omega) Γ Δ)

/-! ## Section 2: `S¹₂` Rule Compilers in `G_1^*` -/

/-- `S¹₂` `eqRefl` rule compiler in `G_1^*`: derives `Γ ⊢ ⟦t = t⟧^+ :: Δ`. -/
def g1StarB_s12_eqRefl {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (t : PV1Term false ctx) (Γ Δ : List QForm) :
    GStarBounded 1 Γ (translateBussFormPol true m env (.eq t t) :: Δ)
      (polyCost ((proveEqPoly (termCongrPoly t) t t).eval M)
        Γ (translateBussFormPol true m env (.eq t t) :: Δ)) :=
  (g1StarB_proveEqR env hA hM t t (termCongrPoly t) Γ Δ (fun _b {_ _} B' _ hDef dB =>
    let r₁ := compileTerm QCircuit.empty m env t
    let r₂ := compileTerm r₁.circuit m env t
    let hSz := r₁.circuit.size_le_of_extends r₂.ext
    have eEq : (addBvEqFlex r₂.circuit r₁.wires r₂.wires
        (fun j => Nat.lt_of_lt_of_le (r₁.lt j) hSz) r₂.lt).circuit.Extends
        (compileEqCircuit m env t t).1 := ⟨[], rfl⟩
    have e₂ : r₂.circuit.Extends (compileEqCircuit m env t t).1 :=
      r₂.circuit.extends_trans
        (r₂.circuit.extends_of_logicExtends
          (addBvEqFlex r₂.circuit r₁.wires r₂.wires
            (fun j => Nat.lt_of_lt_of_le (r₁.lt j) hSz) r₂.lt).ext) eEq
    have e₁ : r₁.circuit.Extends (compileEqCircuit m env t t).1 :=
      r₁.circuit.extends_trans r₂.ext e₂
    g0StarB_compileTerm_sameEnv_congr t env hA M hM e₁ e₂ B' hDef hDef dB)).mono
    (polyCost_mono_consR _ Γ Δ _)

/-- Pure `Nat` arithmetic combiner for `o₂` inside `g1StarB_s12_eqSubst`. -/
private theorem eqSubst_o2_arith {cT2 W1 W2 B1 B2 BS M' A1 A2 A3 m12 m21 : Nat}
    (hW1 : W1 ≤ B1) (hW2 : W2 ≤ B2) (hAdd : B1 + B2 ≤ BS)
    (h1 : cT2 + (27500 + 1) * BS ≤ A1) (h2 : A1 + (10000 + 1) * (M' + 1) ≤ A2)
    (h3 : A2 + (55000 + 1) ≤ A3) (hM1 : m12 ≤ W1 + W2) (hM2 : m21 ≤ W1 + W2) :
    cT2 + ((m12 + 1) * 21500 + 21500 + 1500 * m12 + 1500) +
      m21 * 4320 + 16 * W2 + 16 * m21 + 4500 ≤ A3 := by
  have hS : W1 + W2 ≤ BS := Nat.le_trans (Nat.add_le_add hW1 hW2) hAdd
  have ha : m12 * 21500 ≤ (W1 + W2) * 21500 := Nat.mul_le_mul_right _ hM1
  have hb : 1500 * m12 ≤ 1500 * (W1 + W2) := Nat.mul_le_mul_left _ hM1
  have hc : m21 * 4320 ≤ (W1 + W2) * 4320 := Nat.mul_le_mul_right _ hM2
  have hd : 16 * W2 ≤ 16 * (W1 + W2) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have he : 16 * m21 ≤ 16 * (W1 + W2) := Nat.mul_le_mul_left _ hM2
  have hf : (W1 + W2) * 21500 + 1500 * (W1 + W2) + (W1 + W2) * 4320 + 16 * (W1 + W2) +
      16 * (W1 + W2) = 27352 * (W1 + W2) := by
    rw [Nat.mul_comm (W1 + W2) 21500, Nat.mul_comm (W1 + W2) 4320]
    simp only [← Nat.add_mul]
  have hg : 27352 * (W1 + W2) ≤ (27500 + 1) * BS := Nat.mul_le_mul (by decide) hS
  have hLin : m12 * 21500 + 1500 * m12 + m21 * 4320 + 16 * W2 + 16 * m21 ≤ (27500 + 1) * BS :=
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha hb) hc) hd) he)
      (by rw [hf]; exact hg)
  have hOut : cT2 + (27500 + 1) * BS + 49000 ≤ A3 := by
    have h49 : 49000 ≤ 55000 + 1 := by decide
    have hA13 : A1 + (55000 + 1) ≤ A3 :=
      Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right _ _) h2) _) h3
    exact Nat.le_trans (Nat.add_le_add h1 h49) hA13
  have hExp : (m12 + 1) * 21500 = m12 * 21500 + 21500 := Nat.add_mul m12 1 21500
  rw [hExp]
  have hRe : cT2 + (m12 * 21500 + 21500 + 21500 + 1500 * m12 + 1500) +
      m21 * 4320 + 16 * W2 + 16 * m21 + 4500 =
      cT2 + (m12 * 21500 + 1500 * m12 + m21 * 4320 + 16 * W2 + 16 * m21) + 49000 := by omega
  rw [hRe]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hLin cT2) 49000) hOut

/-- Pure `Nat` arithmetic combiner for `o1` inside `g1StarB_s12_exBR`. -/
private theorem exBR_o1_arith {cU sq M' Wu Wt A1 A2 A3 : Nat}
    (hSq : 60000 * sq ≤ (600000 + 1) * ((M' + 1) * (M' + 1)))
    (hWu : Wu ≤ M') (hMax : Nat.max Wu Wt ≤ M')
    (h1 : cU + (600000 + 1) * ((M' + 1) * (M' + 1)) ≤ A1)
    (h2 : A1 + (10000 + 1) * (M' + 1) ≤ A2) (h3 : A2 + (600000 + 1) ≤ A3) :
    cU + 60000 * sq + Nat.max Wu Wt * 4320 + 16 * Wu + 16 * Nat.max Wu Wt + 4500 ≤ A3 := by
  have hLin : Nat.max Wu Wt * 4320 + 16 * Wu + 16 * Nat.max Wu Wt ≤ (10000 + 1) * (M' + 1) := by
    have ha : Nat.max Wu Wt * 4320 ≤ (M' + 1) * 4320 := Nat.mul_le_mul_right _ (by omega)
    have hb : 16 * Wu ≤ 16 * (M' + 1) := Nat.mul_le_mul_left _ (by omega)
    have hc : 16 * Nat.max Wu Wt ≤ 16 * (M' + 1) := Nat.mul_le_mul_left _ (by omega)
    have hf : (M' + 1) * 4320 + 16 * (M' + 1) + 16 * (M' + 1) = 4352 * (M' + 1) := by
      rw [Nat.mul_comm (M' + 1) 4320]; simp only [← Nat.add_mul]
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add ha hb) hc)
      (by rw [hf]; exact Nat.mul_le_mul_right _ (by decide))
  have h1' : cU + 60000 * sq ≤ A1 := Nat.le_trans (Nat.add_le_add_left hSq cU) h1
  have h2' : cU + 60000 * sq + (Nat.max Wu Wt * 4320 + 16 * Wu + 16 * Nat.max Wu Wt) ≤ A2 :=
    Nat.le_trans (Nat.add_le_add h1' hLin) h2
  have h3' := Nat.le_trans (Nat.add_le_add h2' (by decide : 4500 ≤ 600000 + 1)) h3
  simpa only [Nat.add_assoc] using h3'

/-- Pure `Nat` arithmetic combiner for `exBR_trunc_wrap_le`. -/
private theorem exB_combine_le {a b c d e A B C D R : Nat}
    (h1 : a ≤ A) (h2 : b ≤ B) (h3 : c + d ≤ C) (h4 : e ≤ D) (h5 : A + B + C + D ≤ R) :
    a + b + c + d + e ≤ R := by
  omega

/-- Polynomial envelope for the `S¹₂` `eqSubst` rule (`t₁ = t₂, φ[t₁], Γ ⊢ φ[t₂], Δ`). -/
def s12EqSubstPoly {ctx : Nat} (t₁ t₂ : PV1Term false ctx) (φ : BussForm (ctx + 1)) : PolyBound :=
  let pM := PolyBound.id.add (termBitPoly t₁)
  let pO1 := ((termCongrPoly t₁).add ((PolyBound.const 16).mul PolyBound.id)).add (PolyBound.const 64)
  let pE2 := (((termCongrPoly t₂).add ((PolyBound.const 27500).mul
    ((termBitPoly t₁).add (termBitPoly t₂)))).add ((PolyBound.const 10000).mul PolyBound.id)).add
    (PolyBound.const 55000)
  let pO2 := (pE2.add ((PolyBound.const 16).mul PolyBound.id)).add (PolyBound.const 64)
  let pCut := (((substEquivPoly (substOne t₁) pO1 φ).add (substEquivPoly (substOne t₂) pO2 φ)).add
    (formSizePoly φ)).add (PolyBound.const 100)
  let pBody := ((PolyBound.const 2).mul pCut).add (PolyBound.const 120)
  let pAll := (pBody.comp pM).add ((PolyBound.const 40).mul (atomDualPoly t₁ t₂))
  pAll.add (PolyBound.const 100)

/-- `S¹₂` `eqSubst` rule compiler in `G_1^*`:
derives `⟦t₁ = t₂⟧^+ :: ⟦φ[t₁]⟧^+ :: Γ ⊢ ⟦φ[t₂]⟧^+ :: Δ` for any `IsSigma1b φ = true`. -/
def g1StarB_s12_eqSubst {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (t₁ t₂ : PV1Term false ctx) (φ : BussForm (ctx + 1)) (hφ : IsSigma1b φ = true)
    (Γ Δ : List QForm) :
    GStarBounded 1
      (translateBussFormPol true m env (.eq t₁ t₂) ::
        translateBussFormPol true m env (φ.subst (substOne t₁)) :: Γ)
      (translateBussFormPol true m env (φ.subst (substOne t₂)) :: Δ)
      (polyCost ((s12EqSubstPoly t₁ t₂ φ).eval M)
        (translateBussFormPol true m env (.eq t₁ t₂) ::
          translateBussFormPol true m env (φ.subst (substOne t₁)) :: Γ)
        (translateBussFormPol true m env (φ.subst (substOne t₂)) :: Δ)) := by
  let eqC := compileEqCircuit m env t₁ t₂
  have hSpEq := compileEqCircuit_spec (fun _ => false) m env (fun i => bitVecQFree_of_atom (hA i)) t₁ t₂
  let r₁ := compileTerm QCircuit.empty m env t₁
  let r₂ := compileTerm r₁.circuit m env t₂
  let W₁ := termWidth m t₁
  let W₂ := termWidth m t₂
  let hSz := r₁.circuit.size_le_of_extends r₂.ext
  have eEq : (addBvEqFlex r₂.circuit r₁.wires r₂.wires
      (fun j => Nat.lt_of_lt_of_le (r₁.lt j) hSz) r₂.lt).circuit.Extends eqC.1 := ⟨[], rfl⟩
  have e₂ : r₂.circuit.Extends eqC.1 :=
    r₂.circuit.extends_trans
      (r₂.circuit.extends_of_logicExtends
        (addBvEqFlex r₂.circuit r₁.wires r₂.wires
          (fun j => Nat.lt_of_lt_of_le (r₁.lt j) hSz) r₂.lt).ext) eEq
  have e₁ : r₁.circuit.Extends eqC.1 := r₁.circuit.extends_trans r₂.ext e₂
  let pM := PolyBound.id.add (termBitPoly t₁)
  let M' := pM.eval M
  have hMM' : M ≤ M' := by
    have h1 := PolyBound.le_eval_add PolyBound.id (termBitPoly t₁) M
    rw [PolyBound.eval_id] at h1; dsimp only [M', pM]; omega
  have hW1 : W₁ ≤ M' := by
    have h1 := PolyBound.le_eval_add PolyBound.id (termBitPoly t₁) M
    have h2 := Nat.le_trans (termWidth_le_poly m t₁) ((termBitPoly t₁).eval_mono hM)
    dsimp only [W₁, M', pM]; omega
  have hMC : maxBitBound (consBounds W₁ m) ≤ M' :=
    Nat.le_trans (maxBitBound_consBounds_le W₁ m) (Nat.max_le.mpr ⟨hW1, Nat.le_trans hM hMM'⟩)
  have hM' : maxBitBound m ≤ M' := Nat.le_trans hM hMM'
  let Γ0 := translateBussFormPol true m env (φ.subst (substOne t₁)) :: Γ
  let Δ0 := translateBussFormPol true m env (φ.subst (substOne t₂)) :: Δ
  let b := freshBase eqC.1 Γ0 Δ0
  let Γ1 := .fvar (b + eqC.2) :: (circuitDefList eqC.1 b ++ Γ0)
  let v₁ := circuitBitVec b r₁.wires
  have hv₁ : BitVecAtom v₁ := bitVecAtom_circuitBitVec b _
  let v₂ := circuitBitVec b r₂.wires
  have hv₂ : BitVecAtom v₂ := bitVecAtom_circuitBitVec b _
  have hDef1 : ∀ ψ ∈ circuitDefList eqC.1 b, ψ ∈ Γ1 := fun _ h =>
    List.mem_cons_of_mem _ (List.mem_append_left _ h)
  have hIn1 : .fvar (b + eqC.2) ∈ Γ1 := List.mem_cons_self
  let pO1 := ((termCongrPoly t₁).add ((PolyBound.const 16).mul PolyBound.id)).add (PolyBound.const 64)
  let pE2 := (((termCongrPoly t₂).add ((PolyBound.const 27500).mul
    ((termBitPoly t₁).add (termBitPoly t₂)))).add ((PolyBound.const 10000).mul PolyBound.id)).add
    (PolyBound.const 55000)
  let pO2 := (pE2.add ((PolyBound.const 16).mul PolyBound.id)).add (PolyBound.const 64)
  let o₁ : SubstOracle (substOne t₁) pO1 (consBounds W₁ m) (consBitVec v₁ env) m env M' Γ1 :=
    SubstOracle.ofSubstOne hA hM' (p₀ := termCongrPoly t₁) (v₀ := v₁) (u := t₁)
      (fun {c' cTot b'} ex' {_ _} B' hS hD' dB =>
        g0StarB_compileTerm_sameEnv_congr t₁ env hA M' hM' ex' e₁ B' hD'
          (fun _ h => hS _ (hDef1 _ h)) dB)
  let o₂ : SubstOracle (substOne t₂) pO2 (consBounds W₁ m) (consBitVec v₁ env) m env M' Γ1 :=
    SubstOracle.ofSubstOne hA hM' (p₀ := pE2) (v₀ := v₁) (u := t₂)
      (fun {c' cTot b'} ex' {Γ' Δ'} B' hS hD' dB => by
        let wC := circuitBitVec b' (compileTerm c' m env t₂).wires
        have hwC : BitVecAtom wC := bitVecAtom_circuitBitVec b' _
        let dCh := g0StarB_chain_bvEq hwC hv₂ hv₁
          (fun {Γ''} B'' hS'' dC =>
            g0StarB_compileTerm_sameEnv_congr t₂ env hA M' hM' ex' e₂ B''
              (fun _ h => hS'' _ (hD' _ h)) (fun _ h => hS'' _ (hS _ (hDef1 _ h))) dC)
          (fun {Γ''} B'' hS'' dC =>
            g0StarB_bvEq_oracle_symm hv₁ hv₂
              (fun B0 d0 => g0StarB_addBvEqFlex_elim eEq B0
                (fun _ h => hS'' _ (hS _ (hDef1 _ h))) (hS'' _ (hS _ hIn1)) d0) dC) dB
        refine dCh.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ' Δ') B')
        have hW2 : W₂ ≤ (termBitPoly t₂).eval M' :=
          Nat.le_trans (termWidth_le_poly m t₂) ((termBitPoly t₂).eval_mono hM')
        have hW1' : W₁ ≤ (termBitPoly t₁).eval M' :=
          Nat.le_trans (termWidth_le_poly m t₁) ((termBitPoly t₁).eval_mono hM')
        have hAdd12 := PolyBound.le_eval_add (termBitPoly t₁) (termBitPoly t₂) M'
        have hMax12 : Nat.max W₁ W₂ ≤ W₁ + W₂ := Nat.max_le.mpr ⟨by omega, by omega⟩
        have hMax21 : Nat.max W₂ W₁ ≤ W₁ + W₂ := Nat.max_le.mpr ⟨by omega, by omega⟩
        have hMax22 : Nat.max W₂ W₂ = W₂ := Nat.max_self W₂
        have ha1 := PolyBound.le_eval_add (termCongrPoly t₂)
          ((PolyBound.const 27500).mul ((termBitPoly t₁).add (termBitPoly t₂))) M'
        have ha2 := PolyBound.le_eval_add
          ((termCongrPoly t₂).add ((PolyBound.const 27500).mul ((termBitPoly t₁).add (termBitPoly t₂))))
          ((PolyBound.const 10000).mul PolyBound.id) M'
        have ha3 := PolyBound.le_eval_add
          (((termCongrPoly t₂).add ((PolyBound.const 27500).mul
            ((termBitPoly t₁).add (termBitPoly t₂)))).add ((PolyBound.const 10000).mul PolyBound.id))
          (PolyBound.const 55000) M'
        rw [PolyBound.eval_mul, PolyBound.eval_const] at ha1
        rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id] at ha2
        rw [PolyBound.eval_const] at ha3
        dsimp only [W₁, W₂, pE2] at hW1' hW2 hAdd12 hMax12 hMax21 hMax22 ⊢
        rw [hMax22]
        exact eqSubst_o2_arith hW1' hW2 hAdd12 ha1 ha2 ha3 hMax12 hMax21)
  let mid := translateBussFormPol true (consBounds W₁ m) (consBitVec v₁ env) φ
  have hMidSig : IsSigmaQ 1 mid = true :=
    (rank_translateBussFormPol φ (consBounds W₁ m) (consBitVec v₁ env)
      (fun i => bitVecQFree_of_atom (bitVecAtom_consBitVec hv₁ hA i))).1 hφ
  have hMidSz : qSize mid ≤ (formSizePoly φ).eval M' := by
    have h1 := qSize_translateBussFormPol_le φ true (consBounds W₁ m) (consBitVec v₁ env)
      (fun i => bitVecQFree_of_atom (bitVecAtom_consBitVec hv₁ hA i))
    have hAt := envMaxQSize_of_atom (consBounds W₁ m) (consBitVec v₁ env) (bitVecAtom_consBitVec hv₁ hA)
    have hM2 := PolyBound.eval_mono (formSizePoly φ) hMC
    have hm := Nat.mul_le_mul hM2 hAt
    rw [Nat.mul_one] at hm
    exact Nat.le_trans h1 hm
  let d1 := gStarB_absorbHeadL (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
    (g1StarB_translate_subst_equiv (substOne t₁) pO1 φ hφ (consBitVec v₁ env) env
      (bitVecAtom_consBitVec hv₁ hA) hA hMC hM' (Γ := Γ1) (Δ := Δ0) o₁).1
  let d2 := (g1StarB_translate_subst_equiv (substOne t₂) pO2 φ hφ (consBitVec v₁ env) env
    (bitVecAtom_consBitVec hv₁ hA) hA hMC hM' (Γ := Γ1) (Δ := Δ) o₂).2
  let dCut := gStarB_cut_poly mid ((formSizePoly φ).eval M') hMidSig hMidSz d1 d2
  let pCut := (((substEquivPoly (substOne t₁) pO1 φ).add (substEquivPoly (substOne t₂) pO2 φ)).add
    (formSizePoly φ)).add (PolyBound.const 100)
  let pBody := ((PolyBound.const 2).mul pCut).add (PolyBound.const 120)
  let dBody : GStarBounded 1 Γ1 Δ0 (polyCost (pBody.eval M') Γ1 Δ0) :=
    dCut.mono (polyCost_mono (by
      have h1 := PolyBound.le_eval_add (substEquivPoly (substOne t₁) pO1 φ)
        (substEquivPoly (substOne t₂) pO2 φ) M'
      have h2 := PolyBound.le_eval_add
        ((substEquivPoly (substOne t₁) pO1 φ).add (substEquivPoly (substOne t₂) pO2 φ))
        (formSizePoly φ) M'
      have h3 := PolyBound.le_eval_add
        (((substEquivPoly (substOne t₁) pO1 φ).add (substEquivPoly (substOne t₂) pO2 φ)).add
          (formSizePoly φ)) (PolyBound.const 100) M'
      have h4 := PolyBound.le_eval_add ((PolyBound.const 2).mul pCut) (PolyBound.const 120) M'
      rw [PolyBound.eval_const] at h3
      rw [PolyBound.eval_mul, PolyBound.eval_const] at h4
      dsimp only [pCut, pBody] at h4 ⊢; omega) Γ1 Δ0)
  let dUnp := g1StarB_unpackSigmaL_auto eqC.1 eqC.2 Γ0 Δ0 (polyCost (pBody.eval M') Γ1 Δ0)
    hSpEq.1 hSpEq.2.2.1 dBody
  have hPack : circuitPackBudget eqC.1 + eqC.1.size ≤ 2 * (atomDualPoly t₁ t₂).eval M :=
    circuitPack_plus_size_le eqC.1 (atomCircuitPoly t₁ t₂) M
      (Nat.le_trans hSpEq.2.1 (PolyBound.eval_mono (atomCircuitPoly t₁ t₂) hM))
      (Nat.le_trans hSpEq.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
  refine dUnp.mono ?_
  have hP1 : polyCost (pBody.eval M') Γ1 Δ0 ≤
      polyCost (pBody.eval M' + 11 * eqC.1.size + 10)
        (translateBussFormPol true m env (.eq t₁ t₂) :: Γ0) Δ0 := by
    have hLen : Γ1.length + Δ0.length ≤
        (translateBussFormPol true m env (.eq t₁ t₂) :: Γ0).length + Δ0.length + eqC.1.size := by
      simp only [Γ1, List.length_cons, List.length_append, circuitDefList_length]; omega
    have hSeq : seqSize Γ1 Δ0 ≤
        seqSize (translateBussFormPol true m env (.eq t₁ t₂) :: Γ0) Δ0 + 11 * eqC.1.size + 2 := by
      have hDefSz := qListSize_circuitDefList_le eqC.1 b
        (Nat.le_trans hSpEq.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
      simp only [Γ1, seqSize, qListSize, qListSize_append, qSize]; omega
    dsimp only [polyCost]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)) (by omega)
  have hP2 : polyCost (circuitPackBudget eqC.1) Γ0 Δ0 ≤
      polyCost (circuitPackBudget eqC.1) (translateBussFormPol true m env (.eq t₁ t₂) :: Γ0) Δ0 :=
    polyCost_mono_consL _ _ _ _
  have hSum := polyCost_add_self (P₁ := pBody.eval M' + 11 * eqC.1.size + 10)
    (P₂ := circuitPackBudget eqC.1) (translateBussFormPol true m env (.eq t₁ t₂) :: Γ0) Δ0
  refine Nat.le_trans (Nat.add_le_add hP1 hP2) (Nat.le_trans hSum (polyCost_mono ?_ _ _))
  have hComp := PolyBound.le_eval_comp pBody pM M
  have ha1 := PolyBound.le_eval_add (pBody.comp pM) ((PolyBound.const 40).mul (atomDualPoly t₁ t₂)) M
  have ha2 := PolyBound.le_eval_add
    ((pBody.comp pM).add ((PolyBound.const 40).mul (atomDualPoly t₁ t₂))) (PolyBound.const 100) M
  rw [PolyBound.eval_mul, PolyBound.eval_const] at ha1
  rw [PolyBound.eval_const] at ha2
  dsimp only [s12EqSubstPoly, M', pM, pO1, pE2, pO2, pCut, pBody] at hComp ha1 ha2 ⊢
  omega

/-- Polynomial envelope for the `S¹₂` `exBL` rule (`∃ x ≤ t, φ` on LHS). -/
def s12ExBLPoly {ctx : Nat} (t : PV1Term false ctx) (pPrem : PolyBound) : PolyBound :=
  let pM := PolyBound.id.add (termBitPoly t)
  ((pPrem.comp pM).add (termBitPoly t)).add (PolyBound.const 20)

/-- `S¹₂` `exBL` rule compiler in `G_1^*`: unpacks `∃ x ≤ t, φ` on LHS and invokes the premise
at the fresh witness vector `bvFVars bNew (termWidth m t)`. -/
def g1StarB_s12_exBL {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (t : PV1Term false ctx) (φ : BussForm (ctx + 1)) (Γ Δ : List (BussForm ctx))
    (pPrem : PolyBound)
    (dPrem : ∀ {W : Nat} (u : BitVecQ W), BitVecAtom u →
      ∀ {M' : Nat}, maxBitBound (consBounds W m) ≤ M' →
        GStarBounded 1
          (translateSeqPol true (consBounds W m) (consBitVec u env)
            (.le (.var 0) (t.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ)))
          (translateSeqPol true (consBounds W m) (consBitVec u env) (Δ.map (·.rename Fin.succ)))
          (polyCost (pPrem.eval M')
            (translateSeqPol true (consBounds W m) (consBitVec u env)
              (.le (.var 0) (t.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ)))
            (translateSeqPol true (consBounds W m) (consBitVec u env)
              (Δ.map (·.rename Fin.succ))))) :
    GStarBounded 1 (translateSeqPol true m env (.exB t φ :: Γ)) (translateSeqPol true m env Δ)
      (polyCost ((s12ExBLPoly t pPrem).eval M)
        (translateSeqPol true m env (.exB t φ :: Γ)) (translateSeqPol true m env Δ)) := by
  let pM := PolyBound.id.add (termBitPoly t)
  let M' := pM.eval M
  let W := termWidth m t
  have hMM' : M ≤ M' := by
    have h1 := PolyBound.le_eval_add PolyBound.id (termBitPoly t) M
    rw [PolyBound.eval_id] at h1; dsimp only [M', pM]; omega
  have hW : W ≤ (termBitPoly t).eval M :=
    Nat.le_trans (termWidth_le_poly m t) ((termBitPoly t).eval_mono hM)
  have hW' : W ≤ M' := by
    have h1 := PolyBound.le_eval_add PolyBound.id (termBitPoly t) M
    dsimp only [M', pM]; omega
  have hMC : maxBitBound (consBounds W m) ≤ M' :=
    Nat.le_trans (maxBitBound_consBounds_le W m) (Nat.max_le.mpr ⟨hW', Nat.le_trans hM hMM'⟩)
  let Γ' := translateSeqPol true m env Γ
  let Δ' := translateSeqPol true m env Δ
  let bNew := Nat.max (envMaxFVar m env) (Nat.max (listMaxFVar Γ') (listMaxFVar Δ'))
  let u := bvFVars bNew W
  have hu : BitVecAtom u := bitVecAtom_bvFVars bNew W
  let envNew := consBitVec u env
  have hQFNew : ∀ i, BitVecQFree (envNew i) := fun i =>
    bitVecQFree_of_atom (bitVecAtom_consBitVec hu hA i)
  have hEqΓ : translateSeqPol true (consBounds W m) envNew (Γ.map (·.rename Fin.succ)) = Γ' :=
    translateSeqPol_map_rename Fin.succ true (consBounds W m) envNew hQFNew Γ
  have hEqΔ : translateSeqPol true (consBounds W m) envNew (Δ.map (·.rename Fin.succ)) = Δ' :=
    translateSeqPol_map_rename Fin.succ true (consBounds W m) envNew hQFNew Δ
  let d0 := dPrem u hu hMC
  have hCast : GStarBounded 1
      (translateLePol true (consBounds W m) envNew (.var 0) (t.rename Fin.succ) ::
        translateBussFormPol true (consBounds W m) envNew φ :: Γ') Δ'
      (polyCost (pPrem.eval M')
        (translateLePol true (consBounds W m) envNew (.var 0) (t.rename Fin.succ) ::
          translateBussFormPol true (consBounds W m) envNew φ :: Γ') Δ') := by
    have hL : translateSeqPol true (consBounds W m) envNew
        (.le (.var 0) (t.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ)) =
        translateLePol true (consBounds W m) envNew (.var 0) (t.rename Fin.succ) ::
          translateBussFormPol true (consBounds W m) envNew φ :: Γ' := by
      simp only [translateSeqPol, List.map_cons, translateBussFormPol]
      exact congrArg (_ :: _ :: ·) hEqΓ
    exact (d0.castL hL |>.castR hEqΔ).mono (by rw [hL, hEqΔ])
  let dUnp := g1StarB_unpackExBL env hA t φ (Γ := Γ') (Δ := Δ') hCast
  refine dUnp.mono (polyCost_mono ?_ _ _)
  have hComp := PolyBound.le_eval_comp pPrem pM M
  have ha1 := PolyBound.le_eval_add (pPrem.comp pM) (termBitPoly t) M
  have ha2 := PolyBound.le_eval_add ((pPrem.comp pM).add (termBitPoly t)) (PolyBound.const 20) M
  rw [PolyBound.eval_const] at ha2
  dsimp only [s12ExBLPoly, M', pM, W] at hW hComp ha1 ha2 ⊢
  omega

/-- Polynomial envelope for the `S¹₂` `exBR` rule (`Γ ⊢ ∃ x ≤ t, φ :: Δ`). -/
def s12ExBRPoly {ctx : Nat} (t u : PV1Term false ctx) (φ : BussForm (ctx + 1))
    (pBound pBody : PolyBound) : PolyBound :=
  let pM := (PolyBound.id.add (termBitPoly u)).add (termBitPoly t)
  let pOU := ((termCongrPoly u).add ((PolyBound.const 16).mul PolyBound.id)).add (PolyBound.const 64)
  let pO1Inner := (((termCongrPoly u).add ((PolyBound.const 600000).mul
    (PolyBound.id.mul PolyBound.id))).add ((PolyBound.const 10000).mul PolyBound.id)).add
    (PolyBound.const 600000)
  let pO1 := (pO1Inner.add ((PolyBound.const 16).mul PolyBound.id)).add (PolyBound.const 64)
  let pG1 := leSubstEquivPoly (substOne u) pO1 (.var 0) (t.rename Fin.succ)
  let pB1 := substEquivPoly (substOne u) pO1 φ
  let pPack := ((((pG1.add pB1).add (pBound.add pBody)).add
    ((formSizePoly (.le u t)).add (formSizePoly (φ.subst (substOne u))))).add
    PolyBound.id).add (PolyBound.const 200)
  let pTruncWrap := (((termCongrPoly t).add ((PolyBound.const 150000).mul PolyBound.id)).add
    ((PolyBound.const 60).mul
      ((atomDualPoly (.var 0) (t.rename Fin.succ)).add (atomDualPoly t t)))).add
    (PolyBound.const 250000)
  let pMid := ((((pPack.add pTruncWrap).add
    (leSubstEquivPoly (substOne u) pOU (.var 0) (t.rename Fin.succ))).add
    (pBound.add (formSizePoly (.le (.var 0) (t.rename Fin.succ))))).add
    (formSizePoly (.le u t))).add (PolyBound.const 200)
  let pAll := (pMid.comp pM).add ((PolyBound.const 40).mul (atomDualPoly u u))
  pAll.add (PolyBound.const 120)

/-- Arithmetic helper bounding the `g1StarB_le_trunc_context` wrapper in `g1StarB_s12_exBR`. -/
private theorem exBR_trunc_wrap_le {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M' : Nat} (hM' : maxBitBound m ≤ M') (t : PV1Term false ctx)
    {Wu : Nat} (u₂ : BitVecQ Wu) (hu₂ : BitVecAtom u₂) (hWu : Wu ≤ M') (hWt : termWidth m t ≤ M') :
    let mU := consBounds Wu m
    let envU := consBitVec u₂ env
    let leL := compileLeCircuit mU envU (.var 0) (t.rename Fin.succ)
    let rT := compileTerm QCircuit.empty m env t
    (termCongrPoly t).eval M' + 50000 * (3 + Wu + termWidth m t + termWidth m t) +
      30 * (circuitPackBudget leL.1 + leL.1.size) +
      30 * (circuitPackBudget rT.circuit + rT.circuit.size) + 50000 ≤
      ((((termCongrPoly t).add ((PolyBound.const 150000).mul PolyBound.id)).add
        ((PolyBound.const 60).mul
          ((atomDualPoly (.var 0) (t.rename Fin.succ)).add (atomDualPoly t t)))).add
        (PolyBound.const 250000)).eval M' := by
  let mU := consBounds Wu m
  let envU := consBitVec u₂ env
  have hAU : ∀ i, BitVecAtom (envU i) := bitVecAtom_consBitVec hu₂ hA
  have hMU : maxBitBound mU ≤ M' :=
    Nat.le_trans (maxBitBound_consBounds_le Wu m) (Nat.max_le.mpr ⟨hWu, hM'⟩)
  let leL := compileLeCircuit mU envU (.var 0) (t.rename Fin.succ)
  have hSpL := compileLeCircuit_spec (fun _ => false) mU envU
    (fun i => bitVecQFree_of_atom (hAU i)) (.var 0) (t.rename Fin.succ)
  have hPackL : circuitPackBudget leL.1 + leL.1.size ≤
      2 * (atomDualPoly (.var 0) (t.rename Fin.succ)).eval M' :=
    circuitPack_plus_size_le leL.1 (atomCircuitPoly (.var 0) (t.rename Fin.succ)) M'
      (Nat.le_trans hSpL.2.1 (PolyBound.eval_mono _ hMU))
      (Nat.le_trans hSpL.2.2.2.2.1 (envMaxQSize_of_atom mU envU hAU))
  let rT := compileTerm QCircuit.empty m env t
  have hSpT := compileTerm_spec (fun _ => false) m env (fun i => bitVecQFree_of_atom (hA i))
    t QCircuit.empty
  have hMlT : rT.circuit.maxLeafSize ≤ 1 := by
    have h := hSpT.2.2.2.2
    have h0 : QCircuit.empty.maxLeafSize = 1 := rfl
    rw [h0] at h
    exact Nat.le_trans h (Nat.max_le.mpr ⟨Nat.le_refl 1, envMaxQSize_of_atom m env hA⟩)
  have hPackT : circuitPackBudget rT.circuit + rT.circuit.size ≤ 2 * (atomDualPoly t t).eval M' :=
    circuitPack_plus_size_le rT.circuit (atomCircuitPoly t t) M'
      (Nat.le_trans (Nat.le_trans hSpT.1 (by change 0 + _ ≤ _; omega))
        (Nat.le_trans (PolyBound.eval_mono _ hM') (eval_termSizePoly_le_atomCircuitPoly t M')))
      hMlT
  have hMid : 50000 * (3 + Wu + termWidth m t + termWidth m t) ≤ (150000 + 1) * (M' + 1) := by
    have hS : 3 + Wu + termWidth m t + termWidth m t ≤ 3 * (M' + 1) := by omega
    have hm := Nat.mul_le_mul_left 50000 hS
    have hRe : 50000 * (3 * (M' + 1)) = 150000 * (M' + 1) := by rw [← Nat.mul_assoc]
    rw [hRe] at hm
    exact Nat.le_trans hm (Nat.mul_le_mul_right (M' + 1) (Nat.le_succ 150000))
  have hC1 := PolyBound.le_eval_add (atomDualPoly (.var 0) (t.rename Fin.succ)) (atomDualPoly t t) M'
  have ha1 := PolyBound.le_eval_add (termCongrPoly t) ((PolyBound.const 150000).mul PolyBound.id) M'
  have ha2 := PolyBound.le_eval_add ((termCongrPoly t).add ((PolyBound.const 150000).mul PolyBound.id))
    ((PolyBound.const 60).mul ((atomDualPoly (.var 0) (t.rename Fin.succ)).add (atomDualPoly t t))) M'
  have ha3 := PolyBound.le_eval_add
    (((termCongrPoly t).add ((PolyBound.const 150000).mul PolyBound.id)).add
      ((PolyBound.const 60).mul ((atomDualPoly (.var 0) (t.rename Fin.succ)).add (atomDualPoly t t))))
    (PolyBound.const 250000) M'
  rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id] at ha1
  rw [PolyBound.eval_mul, PolyBound.eval_const] at ha2
  rw [PolyBound.eval_const] at ha3
  have hpC : 30 * (circuitPackBudget leL.1 + leL.1.size) +
      30 * (circuitPackBudget rT.circuit + rT.circuit.size) ≤
      (60 + 1) * ((atomDualPoly (.var 0) (t.rename Fin.succ)).add (atomDualPoly t t)).eval M' := by
    have hL30 := Nat.mul_le_mul_left 30 hPackL
    have hT30 := Nat.mul_le_mul_left 30 hPackT
    have hReL : 30 * (2 * (atomDualPoly (.var 0) (t.rename Fin.succ)).eval M') =
        60 * (atomDualPoly (.var 0) (t.rename Fin.succ)).eval M' := by rw [← Nat.mul_assoc]
    have hReT : 30 * (2 * (atomDualPoly t t).eval M') = 60 * (atomDualPoly t t).eval M' := by
      rw [← Nat.mul_assoc]
    rw [hReL] at hL30; rw [hReT] at hT30
    have hSum : 60 * (atomDualPoly (.var 0) (t.rename Fin.succ)).eval M' +
        60 * (atomDualPoly t t).eval M' =
        60 * ((atomDualPoly (.var 0) (t.rename Fin.succ)).eval M' + (atomDualPoly t t).eval M') :=
      (Nat.mul_add 60 _ _).symm
    refine Nat.le_trans (Nat.add_le_add hL30 hT30) ?_
    rw [hSum]
    exact Nat.le_trans (Nat.mul_le_mul_left 60 hC1) (Nat.mul_le_mul_right _ (Nat.le_succ 60))
  have hOut : (termCongrPoly t).eval M' + (150000 + 1) * (M' + 1) +
      (60 + 1) * ((atomDualPoly (.var 0) (t.rename Fin.succ)).add (atomDualPoly t t)).eval M' +
      (250000 + 1) ≤
      ((((termCongrPoly t).add ((PolyBound.const 150000).mul PolyBound.id)).add
        ((PolyBound.const 60).mul
          ((atomDualPoly (.var 0) (t.rename Fin.succ)).add (atomDualPoly t t)))).add
        (PolyBound.const 250000)).eval M' :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add_right ha1 _) ha2) _) ha3
  exact exB_combine_le (Nat.le_refl _) hMid hpC (by decide : 50000 ≤ 250000 + 1) hOut

/-- `S¹₂` `exBR` rule compiler in `G_1^*`:
from `Γ ⊢ ⟦u ≤ t⟧^+ :: Δ` and `Γ ⊢ ⟦φ[u]⟧^+ :: Δ`, derives `Γ ⊢ ⟦∃ x ≤ t, φ⟧^+ :: Δ`. -/
def g1StarB_s12_exBR {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (t u : PV1Term false ctx) (φ : BussForm (ctx + 1)) (hφ : IsSigma1b φ = true)
    {Γ Δ : List QForm} {pBound pBody : PolyBound}
    (dBound : ∀ {Γ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 1 Γ' (translateBussFormPol true m env (.le u t) :: Δ)
        (polyCost (pBound.eval M) Γ' (translateBussFormPol true m env (.le u t) :: Δ)))
    (dBody : ∀ {Γ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 1 Γ' (translateBussFormPol true m env (φ.subst (substOne u)) :: Δ)
        (polyCost (pBody.eval M) Γ' (translateBussFormPol true m env (φ.subst (substOne u)) :: Δ))) :
    GStarBounded 1 Γ (translateBussFormPol true m env (.exB t φ) :: Δ)
      (polyCost ((s12ExBRPoly t u φ pBound pBody).eval M)
        Γ (translateBussFormPol true m env (.exB t φ) :: Δ)) := by
  let rU := compileTerm QCircuit.empty m env u
  have hSpU := compileTerm_spec (fun _ => false) m env (fun i => bitVecQFree_of_atom (hA i))
    u QCircuit.empty
  let Wu := termWidth m u
  let Wt := termWidth m t
  let pM := (PolyBound.id.add (termBitPoly u)).add (termBitPoly t)
  let M' := pM.eval M
  have hMM' : M ≤ M' := by
    have h1 := PolyBound.le_eval_add PolyBound.id (termBitPoly u) M
    have h2 := PolyBound.le_eval_add (PolyBound.id.add (termBitPoly u)) (termBitPoly t) M
    rw [PolyBound.eval_id] at h1; dsimp only [M', pM]; omega
  have hWu : Wu ≤ M' := by
    have h1 := PolyBound.le_eval_add PolyBound.id (termBitPoly u) M
    have h2 := PolyBound.le_eval_add (PolyBound.id.add (termBitPoly u)) (termBitPoly t) M
    have h3 := Nat.le_trans (termWidth_le_poly m u) ((termBitPoly u).eval_mono hM)
    dsimp only [Wu, M', pM]; omega
  have hWt : Wt ≤ M' := by
    have h2 := PolyBound.le_eval_add (PolyBound.id.add (termBitPoly u)) (termBitPoly t) M
    have h3 := Nat.le_trans (termWidth_le_poly m t) ((termBitPoly t).eval_mono hM)
    dsimp only [Wt, M', pM]; omega
  have hM' : maxBitBound m ≤ M' := Nat.le_trans hM hMM'
  have hMU : maxBitBound (consBounds Wu m) ≤ M' :=
    Nat.le_trans (maxBitBound_consBounds_le Wu m) (Nat.max_le.mpr ⟨hWu, hM'⟩)
  have hMT : maxBitBound (consBounds Wt m) ≤ M' :=
    Nat.le_trans (maxBitBound_consBounds_le Wt m) (Nat.max_le.mpr ⟨hWt, hM'⟩)
  let ΔR := translateBussFormPol true m env (.exB t φ) :: Δ
  let bU := freshBase rU.circuit Γ ΔR
  let Γ1 := circuitDefList rU.circuit bU ++ Γ
  have s01 : ∀ a ∈ Γ, a ∈ Γ1 := fun _ h => List.mem_append_right _ h
  have hDefU : ∀ ψ ∈ circuitDefList rU.circuit bU, ψ ∈ Γ1 := fun _ h => List.mem_append_left _ h
  let u₂ := circuitBitVec bU rU.wires
  have hu₂ : BitVecAtom u₂ := bitVecAtom_circuitBitVec bU _
  let pOU := ((termCongrPoly u).add ((PolyBound.const 16).mul PolyBound.id)).add (PolyBound.const 64)
  let pO1Inner := (((termCongrPoly u).add ((PolyBound.const 600000).mul
    (PolyBound.id.mul PolyBound.id))).add ((PolyBound.const 10000).mul PolyBound.id)).add
    (PolyBound.const 600000)
  let pO1 := (pO1Inner.add ((PolyBound.const 16).mul PolyBound.id)).add (PolyBound.const 64)
  let pG1 := leSubstEquivPoly (substOne u) pO1 (.var 0) (t.rename Fin.succ)
  let pB1 := substEquivPoly (substOne u) pO1 φ
  let pPack := ((((pG1.add pB1).add (pBound.add pBody)).add
    ((formSizePoly (.le u t)).add (formSizePoly (φ.subst (substOne u))))).add
    PolyBound.id).add (PolyBound.const 200)
  let pTruncWrap := (((termCongrPoly t).add ((PolyBound.const 150000).mul PolyBound.id)).add
    ((PolyBound.const 60).mul
      ((atomDualPoly (.var 0) (t.rename Fin.succ)).add (atomDualPoly t t)))).add
    (PolyBound.const 250000)
  let pMid := ((((pPack.add pTruncWrap).add
    (leSubstEquivPoly (substOne u) pOU (.var 0) (t.rename Fin.succ))).add
    (pBound.add (formSizePoly (.le (.var 0) (t.rename Fin.succ))))).add
    (formSizePoly (.le u t))).add (PolyBound.const 200)
  let oU : SubstOracle (substOne u) pOU (consBounds Wu m) (consBitVec u₂ env) m env M' Γ1 :=
    SubstOracle.ofSubstOne hA hM' (p₀ := termCongrPoly u) (v₀ := u₂) (u := u)
      (fun {c' cTot b'} ex' {_ _} B' hS hD' dB =>
        g0StarB_compileTerm_sameEnv_congr u env hA M' hM' ex' ⟨[], rfl⟩ B' hD'
          (fun _ h => hS _ (hDefU _ h)) dB)
  have hSubT : (t.rename Fin.succ).subst (substOne u) = t := pv1Term_subst_rename_succ u t
  have hEqLeU : translateLePol true m env ((PV1Term.var 0).subst (substOne u))
      ((t.rename Fin.succ).subst (substOne u)) = translateBussFormPol true m env (.le u t) := by
    rw [hSubT]; rfl
  let guardU := translateLePol true (consBounds Wu m) (consBitVec u₂ env) (.var 0) (t.rename Fin.succ)
  -- Step 1: derive `Γ1 ⊢ guardU :: ΔR` by cutting `dBound` with `g1StarB_le_subst_equiv` on `oU`.
  let dLeU_step := ((g1StarB_le_subst_equiv (consBitVec u₂ env) env
    (bitVecAtom_consBitVec hu₂ hA) hA hMU hM' (.var 0) (t.rename Fin.succ)
    (Γ := Γ1) (Δ := ΔR) oU).1.castHeadL' hEqLeU).mono (by rw [hEqLeU])
  let dBound1 := gStarB_weakenR_poly (translateBussFormPol true m env (.exB t φ)) (dBound s01)
  have hLeSig : IsSigmaQ 1 (translateBussFormPol true m env (.le u t)) = true :=
    isSigmaQ1_translateBussFormPol_atom m env hA rfl
  have hLeSz : qSize (translateBussFormPol true m env (.le u t)) ≤ (formSizePoly (.le u t)).eval M' :=
    qSize_translateBussFormPol_atom true m env hA hM' (.le u t)
  let dGuardU := gStarB_cutR_poly (translateBussFormPol true m env (.le u t)) guardU
    ((formSizePoly (.le u t)).eval M') hLeSig hLeSz
    ((gStarB_exchangeR0 _ _ dBound1).mono (polyCost_mono (P₂ := pBound.eval M' + 4) (by
      have hm := pBound.eval_mono hMM'; omega) _ _)) dLeU_step
  -- Step 2: derive `guardU :: Γ1 ⊢ ΔR` via `g1StarB_le_trunc_context` + `g1StarB_packExBR`!
  let dTrunc := g1StarB_le_trunc_context env env hA hA u₂ hu₂ t t
    ((termCongrPoly t).eval M') (pPack.eval M') (Γ := Γ1) (Δ := ΔR)
    (fun B' e₂ e₁ hSub hDef₂ hDef₁ dB =>
      g0StarB_compileTerm_sameEnv_congr t env hA M' hM' e₂ e₁ B' hDef₂ hDef₁ dB)
    (fun {Γ2} s12 hTrunc => by
      let u₁ := truncBitVec u₂ Wt
      have hu₁ : BitVecAtom u₁ := bitVecAtom_truncBitVec hu₂ Wt
      let o1 : SubstOracle (substOne u) pO1 (consBounds Wt m) (consBitVec u₁ env) m env M' Γ2 :=
        SubstOracle.ofSubstOne hA hM' (p₀ := pO1Inner) (v₀ := u₁) (u := u)
          (fun {c' cTot b'} ex' {Γ'' Δ''} B'' hS hD' dB => by
            let wC := circuitBitVec b' (compileTerm c' m env u).wires
            have hwC : BitVecAtom wC := bitVecAtom_circuitBitVec b' _
            let dCh := g0StarB_chain_bvEq hwC hu₂ hu₁
              (fun {Γ3} B3 hS3 dC =>
                g0StarB_compileTerm_sameEnv_congr u env hA M' hM' ex' ⟨[], rfl⟩ B3
                  (fun _ h => hS3 _ (hD' _ h)) (fun _ h => hS3 _ (hS _ (s12 _ (hDefU _ h)))) dC)
              (fun {Γ3} B3 hS3 dC => hTrunc B3 (fun _ h => hS3 _ (hS _ h)) dC) dB
            refine dCh.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ'' Δ'') B'')
            have hS3 : 3 + Wu + Wt + Wt ≤ 3 * (M' + 1) := by omega
            have hSq : (3 + Wu + Wt + Wt) * (3 + Wu + Wt + Wt) ≤ 9 * ((M' + 1) * (M' + 1)) := by
              have hm := Nat.mul_le_mul hS3 hS3
              have hRe : 3 * (M' + 1) * (3 * (M' + 1)) = 9 * ((M' + 1) * (M' + 1)) := by
                rw [Nat.mul_assoc 3, Nat.mul_left_comm (M' + 1) 3, ← Nat.mul_assoc 3 3]
              rwa [hRe] at hm
            have hm2 := Nat.mul_le_mul_left 60000 hSq
            have hRe2 : 60000 * (9 * ((M' + 1) * (M' + 1))) = 540000 * ((M' + 1) * (M' + 1)) := by
              rw [← Nat.mul_assoc]
            rw [hRe2] at hm2
            have hM3 : 540000 * ((M' + 1) * (M' + 1)) ≤ (600000 + 1) * ((M' + 1) * (M' + 1)) :=
              Nat.mul_le_mul_right _ (by decide)
            have hMaxUT : Nat.max Wu Wt ≤ M' := Nat.max_le.mpr ⟨hWu, hWt⟩
            have hMaxUU : Nat.max Wu Wu = Wu := Nat.max_self Wu
            have ha1 := PolyBound.le_eval_add (termCongrPoly u)
              ((PolyBound.const 600000).mul (PolyBound.id.mul PolyBound.id)) M'
            have ha2 := PolyBound.le_eval_add
              ((termCongrPoly u).add ((PolyBound.const 600000).mul (PolyBound.id.mul PolyBound.id)))
              ((PolyBound.const 10000).mul PolyBound.id) M'
            have ha3 := PolyBound.le_eval_add
              (((termCongrPoly u).add ((PolyBound.const 600000).mul (PolyBound.id.mul PolyBound.id))).add
                ((PolyBound.const 10000).mul PolyBound.id)) (PolyBound.const 600000) M'
            rw [PolyBound.eval_mul, PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id] at ha1
            rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id] at ha2
            rw [PolyBound.eval_const] at ha3
            dsimp only [Wu, Wt, pO1Inner] at hWu hWt hMaxUT hMaxUU hm2 hM3 ⊢
            rw [hMaxUU]
            exact exBR_o1_arith (Nat.le_trans hm2 hM3) hWu hMaxUT ha1 ha2 ha3)
      -- Guard `Γ2 ⊢ u₁ ≤ t :: Δ`: cut `dBound` with `g1StarB_le_subst_equiv` on `o1`.
      let dG1_step := ((g1StarB_le_subst_equiv (consBitVec u₁ env) env
        (bitVecAtom_consBitVec hu₁ hA) hA hMT hM' (.var 0) (t.rename Fin.succ)
        (Γ := Γ2) (Δ := Δ) o1).1.castHeadL' hEqLeU).mono (by rw [hEqLeU])
      let dG1 := gStarB_cutR_poly (translateBussFormPol true m env (.le u t)) _
        ((formSizePoly (.le u t)).eval M') hLeSig hLeSz
        ((dBound (fun _ h => s12 _ (s01 _ h))).mono (polyCost_mono (pBound.eval_mono hMM') _ _))
        dG1_step
      -- Body `Γ2 ⊢ φ(u₁) :: Δ`: cut `dBody` with `g1StarB_translate_subst_equiv` on `o1`.
      let dB1_step := (g1StarB_translate_subst_equiv (substOne u) pO1 φ hφ (consBitVec u₁ env) env
        (bitVecAtom_consBitVec hu₁ hA) hA hMT hM' (Γ := Γ2) (Δ := Δ) o1).1
      have hSubSig : IsSigmaQ 1 (translateBussFormPol true m env (φ.subst (substOne u))) = true :=
        (rank_translateBussFormPol _ m env (fun i => bitVecQFree_of_atom (hA i))).1
          ((isSigma1b_subst (substOne u) φ).trans hφ)
      have hSubSz : qSize (translateBussFormPol true m env (φ.subst (substOne u))) ≤
          (formSizePoly (φ.subst (substOne u))).eval M' := by
        have h1 := qSize_translateBussFormPol_le (φ.subst (substOne u)) true m env
          (fun i => bitVecQFree_of_atom (hA i))
        have hAt := envMaxQSize_of_atom m env hA
        have hm := Nat.mul_le_mul (PolyBound.eval_mono (formSizePoly (φ.subst (substOne u))) hM') hAt
        rw [Nat.mul_one] at hm; exact Nat.le_trans h1 hm
      let dB1 := gStarB_cutR_poly (translateBussFormPol true m env (φ.subst (substOne u))) _
        ((formSizePoly (φ.subst (substOne u))).eval M') hSubSig hSubSz
        ((dBody (fun _ h => s12 _ (s01 _ h))).mono (polyCost_mono (pBody.eval_mono hMM') _ _))
        dB1_step
      let dPack := g1StarB_packExBR env hA t φ u₁ hu₁ dG1 dB1
      refine dPack.mono (polyCost_mono ?_ Γ2 ΔR)
      have h1 := PolyBound.le_eval_add pG1 pB1 M'
      have h2 := PolyBound.le_eval_add pBound pBody M'
      have h3 := PolyBound.le_eval_add (pG1.add pB1) (pBound.add pBody) M'
      have h4 := PolyBound.le_eval_add (formSizePoly (.le u t)) (formSizePoly (φ.subst (substOne u))) M'
      have h5 := PolyBound.le_eval_add ((pG1.add pB1).add (pBound.add pBody))
        ((formSizePoly (.le u t)).add (formSizePoly (φ.subst (substOne u)))) M'
      have h6 := PolyBound.le_eval_add (((pG1.add pB1).add (pBound.add pBody)).add
        ((formSizePoly (.le u t)).add (formSizePoly (φ.subst (substOne u))))) PolyBound.id M'
      have h7 := PolyBound.le_eval_add ((((pG1.add pB1).add (pBound.add pBody)).add
        ((formSizePoly (.le u t)).add (formSizePoly (φ.subst (substOne u))))).add PolyBound.id)
        (PolyBound.const 200) M'
      rw [PolyBound.eval_id] at h6
      rw [PolyBound.eval_const] at h7
      dsimp only [pPack, pG1, pB1, Wt] at hWt h1 h3 h5 h6 h7 ⊢; omega)
  -- Step 3: cut `guardU` between `dGuardU` and `dTrunc`, then close `circuitDefList rU.circuit bU`.
  have hWr := exBR_trunc_wrap_le env hA hM' t u₂ hu₂ hWu hWt
  dsimp only at hWr
  let dTrunc' : GStarBounded 1 (guardU :: Γ1) ΔR
      (polyCost (pPack.eval M' + pTruncWrap.eval M') (guardU :: Γ1) ΔR) :=
    dTrunc.mono (polyCost_mono (by
      simpa only [Nat.add_assoc] using Nat.add_le_add_left hWr (pPack.eval M')) _ _)
  have hGuardSig : IsSigmaQ 1 guardU = true :=
    isSigmaQ1_translateBussFormPol_atom (consBounds Wu m) (consBitVec u₂ env)
      (bitVecAtom_consBitVec hu₂ hA) (φ := .le (.var 0) (t.rename Fin.succ)) rfl
  have hGuardSz : qSize guardU ≤ (formSizePoly (.le (.var 0) (t.rename Fin.succ))).eval M' :=
    qSize_translateBussFormPol_atom true (consBounds Wu m) (consBitVec u₂ env)
      (bitVecAtom_consBitVec hu₂ hA) hMU (.le (.var 0) (t.rename Fin.succ))
  let dMid : GStarBounded 1 Γ1 ΔR (polyCost (pMid.eval M') Γ1 ΔR) :=
    (gStarB_cut_poly guardU ((formSizePoly (.le (.var 0) (t.rename Fin.succ))).eval M')
      hGuardSig hGuardSz dGuardU dTrunc').mono (polyCost_mono (by
        have h1 := PolyBound.le_eval_add pPack pTruncWrap M'
        have h2 := PolyBound.le_eval_add (pPack.add pTruncWrap)
          (leSubstEquivPoly (substOne u) pOU (.var 0) (t.rename Fin.succ)) M'
        have h3 := PolyBound.le_eval_add pBound (formSizePoly (.le (.var 0) (t.rename Fin.succ))) M'
        have h4 := PolyBound.le_eval_add
          ((pPack.add pTruncWrap).add (leSubstEquivPoly (substOne u) pOU (.var 0) (t.rename Fin.succ)))
          (pBound.add (formSizePoly (.le (.var 0) (t.rename Fin.succ)))) M'
        have h5 := PolyBound.le_eval_add
          (((pPack.add pTruncWrap).add (leSubstEquivPoly (substOne u) pOU (.var 0) (t.rename Fin.succ))).add
            (pBound.add (formSizePoly (.le (.var 0) (t.rename Fin.succ)))))
          (formSizePoly (.le u t)) M'
        have h6 := PolyBound.le_eval_add
          ((((pPack.add pTruncWrap).add (leSubstEquivPoly (substOne u) pOU (.var 0) (t.rename Fin.succ))).add
            (pBound.add (formSizePoly (.le (.var 0) (t.rename Fin.succ))))).add
            (formSizePoly (.le u t))) (PolyBound.const 200) M'
        rw [PolyBound.eval_const] at h6
        dsimp only [pMid] at h6 ⊢; omega) Γ1 ΔR)
  let dElim := g1StarB_elimCircuitDef_auto rU.circuit Γ ΔR (polyCost (pMid.eval M') Γ1 ΔR)
    (hSpU.2.2.1 rfl) dMid
  have hMlU : rU.circuit.maxLeafSize ≤ 1 := by
    have h := hSpU.2.2.2.2
    have h0 : QCircuit.empty.maxLeafSize = 1 := rfl
    rw [h0] at h
    exact Nat.le_trans h (Nat.max_le.mpr ⟨Nat.le_refl 1, envMaxQSize_of_atom m env hA⟩)
  have hPackU : circuitPackBudget rU.circuit + rU.circuit.size ≤ 2 * (atomDualPoly u u).eval M :=
    circuitPack_plus_size_le rU.circuit (atomCircuitPoly u u) M
      (Nat.le_trans (Nat.le_trans hSpU.1 (by change 0 + _ ≤ _; omega))
        (Nat.le_trans (PolyBound.eval_mono _ hM) (eval_termSizePoly_le_atomCircuitPoly u M))) hMlU
  refine dElim.mono ?_
  have hP1 : polyCost (pMid.eval M') Γ1 ΔR ≤ polyCost (pMid.eval M' + 11 * rU.circuit.size + 10) Γ ΔR := by
    have hLen : Γ1.length + ΔR.length ≤ Γ.length + ΔR.length + rU.circuit.size := by
      simp only [Γ1, List.length_append, circuitDefList_length]; omega
    have hSeq : seqSize Γ1 ΔR ≤ seqSize Γ ΔR + 11 * rU.circuit.size := by
      have hDefSz := qListSize_circuitDefList_le rU.circuit bU hMlU
      simp only [Γ1, seqSize, qListSize_append]; omega
    dsimp only [polyCost]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)) (by omega)
  have hSum := polyCost_add_self (P₁ := pMid.eval M' + 11 * rU.circuit.size + 10)
    (P₂ := circuitPackBudget rU.circuit) Γ ΔR
  refine Nat.le_trans (Nat.add_le_add_right hP1 _) (Nat.le_trans hSum (polyCost_mono ?_ Γ ΔR))
  have hComp := PolyBound.le_eval_comp pMid pM M
  have ha1 := PolyBound.le_eval_add (pMid.comp pM) ((PolyBound.const 40).mul (atomDualPoly u u)) M
  have ha2 := PolyBound.le_eval_add
    ((pMid.comp pM).add ((PolyBound.const 40).mul (atomDualPoly u u))) (PolyBound.const 120) M
  rw [PolyBound.eval_mul, PolyBound.eval_const] at ha1
  rw [PolyBound.eval_const] at ha2
  dsimp only [s12ExBRPoly, M', pM, pOU, pO1Inner, pO1, pG1, pB1, pPack, pTruncWrap, pMid] at hComp ha1 ha2 ⊢
  omega

/-- Polynomial envelope for the sharp-witness oracle constructed inside `g1StarB_sharp_witness_cases`. -/
def sharpWitnessOraclePoly {ctx : Nat} (u : PV1Term false ctx) : PolyBound :=
  let pInner := ((termCongrPoly u).add ((PolyBound.const 6000).mul PolyBound.id)).add
    (PolyBound.const 10000)
  (pInner.add ((PolyBound.const 16).mul PolyBound.id)).add (PolyBound.const 64)

/-- Polynomial envelope for `g1StarB_sharp_witness_cases` (in `M` via `pM := id + termBitPoly u +
termBitPoly t + termBitPoly (bitLenTerm t)`). -/
def sharpCasesBoundPoly {ctx : Nat} (u t : PV1Term false ctx) : PolyBound :=
  ((PolyBound.id.add (termBitPoly u)).add (termBitPoly t)).add (termBitPoly (bitLenTerm t))

/-- Outer polynomial envelope for `g1StarB_sharp_witness_cases`. -/
def sharpWitnessCasesPoly {ctx : Nat} (u t : PV1Term false ctx) (pCase : PolyBound) : PolyBound :=
  let pM := sharpCasesBoundPoly u t
  let pS := ((PolyBound.const 5).mul PolyBound.id).add (PolyBound.const 6)
  let pS2 := pS.mul pS
  let pS4 := pS2.mul pS2
  let pS5 := pS.mul pS4
  let pLeEq := leSubstEquivPoly (substOne u) (sharpWitnessOraclePoly u)
    (.var 0) (bitLenTerm (t.rename Fin.succ))
  let pStep := (((pCase.add ((PolyBound.const 2).mul pLeEq)).add
    (formSizePoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ))))).add
    ((PolyBound.const 500000).mul pS2)).add (PolyBound.const 1000)
  let pBody := (((PolyBound.id.add (PolyBound.const 1)).mul pStep).add
    ((PolyBound.const 20000000).mul pS5)).add (PolyBound.const 200000)
  let pAll := ((PolyBound.const 2).mul (pBody.comp pM)).add
    ((PolyBound.const 60).mul (atomDualPoly u (bitLenTerm t)))
  pAll.add (PolyBound.const 200)

/-- Arithmetic dominance helper for the inner `g1StarB_le_const_cases` + `g1StarB_compileBitLen_le_width`
budget inside `g1StarB_sharp_witness_cases`. -/
private theorem sharpCases_arith_le {S PStep PBody PBitLen PTrans W M' : Nat}
    (hW : W ≤ M')
    (hBitLen : PBitLen ≤ 16000000 * (S * S * S * S * S))
    (hTrans : PTrans ≤ 200000 * S + 100000)
    (hBody : (M' + 1) * PStep + 20000000 * (S * S * S * S * S) + 200000 ≤ PBody) :
    (W + 1) * PStep + PBitLen + PTrans + 20000 * S + 60000 ≤ PBody := by
  have h1 : (W + 1) * PStep ≤ (M' + 1) * PStep := Nat.mul_le_mul_right PStep (by omega)
  have hS1 : S ≤ S * S := Nat.le_mul_self S
  have hS4 : S ≤ S * S * S * S * S := by
    by_cases h0 : S = 0
    · subst h0; omega
    · have hpos : 1 ≤ S := by omega
      have h2 := Nat.le_mul_of_pos_right S hpos
      have h3 := Nat.le_mul_of_pos_right (S * S) hpos
      have h4 := Nat.le_mul_of_pos_right (S * S * S) hpos
      have h5 := Nat.le_mul_of_pos_right (S * S * S * S) hpos
      omega
  omega

/-- Pure-`Nat` arithmetic helper for `oY` inside `g1StarB_sharp_witness_cases`. -/
private theorem sharp_oY_arith {c m1 m2 u1 M' a1 a2 : Nat}
    (h1 : m1 ≤ M') (h2 : m2 ≤ M') (h3 : u1 ≤ M')
    (ha1 : c + (6000 + 1) * (M' + 1) ≤ a1) (ha2 : a1 + (10000 + 1) ≤ a2) :
    c + (32 + m2 + 7 * m2 + 1500 * m2 + 1500) + m1 * 4320 + 16 * u1 + 16 * m1 + 4500 ≤ a2 := by
  have hm1 : m1 * 4320 ≤ 4320 * M' := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left 4320 h1
  have hm1b : 16 * m1 ≤ 16 * M' := Nat.mul_le_mul_left 16 h1
  have hm2a : 7 * m2 ≤ 7 * M' := Nat.mul_le_mul_left 7 h2
  have hm2b : 1500 * m2 ≤ 1500 * M' := Nat.mul_le_mul_left 1500 h2
  have hu1 : 16 * u1 ≤ 16 * M' := Nat.mul_le_mul_left 16 h3
  have hSum : M' + 7 * M' + 1500 * M' + 4320 * M' + 16 * M' + 16 * M' ≤ 6000 * M' := by
    have hEq : M' + 7 * M' + 1500 * M' + 4320 * M' + 16 * M' + 16 * M' =
        (1 + 7 + 1500 + 4320 + 16 + 16) * M' := by
      simp only [Nat.add_mul, Nat.one_mul]
    rw [hEq]; exact Nat.mul_le_mul_right M' (by decide)
  have hM : 6000 * M' + 6000 ≤ (6000 + 1) * (M' + 1) :=
    Nat.le_trans (by rw [Nat.mul_add, Nat.mul_one])
      (Nat.mul_le_mul (Nat.le_succ 6000) (Nat.le_refl _))
  clear h1 h3
  generalize 7 * m2 = x1 at hm2a ⊢; generalize 7 * M' = y1 at hm2a hSum
  generalize 1500 * m2 = x2 at hm2b ⊢; generalize 1500 * M' = y2 at hm2b hSum
  generalize m1 * 4320 = x3 at hm1 ⊢; generalize 4320 * M' = y3 at hm1 hSum
  generalize 16 * u1 = x4 at hu1 ⊢; generalize 16 * m1 = x5 at hm1b ⊢
  generalize 16 * M' = y4 at hu1 hm1b hSum
  generalize 6000 * M' = z1 at hSum hM; generalize (6000 + 1) * (M' + 1) = z2 at hM ha1
  omega

/-- Pure-`Nat` arithmetic helper for the final `dBody` bound inside `g1StarB_sharp_witness_cases`. -/
private theorem sharp_dBody_final_arith {Pin Pbit Ptrans N S WP PBody : Nat}
    (hIn : Pin ≤ WP) (hN : N + 1 ≤ S)
    (hComb : WP + Pbit + Ptrans + 20000 * S + 60000 ≤ PBody) :
    Pin + Pbit + Ptrans + 100 + 3000 * (N + 1) + 5000 + 3000 * (N + 1) + 5000 ≤ PBody := by
  have h1 : 3000 * (N + 1) + 3000 * (N + 1) ≤ 20000 * S := by
    have h2 : 3000 * (N + 1) + 3000 * (N + 1) = (3000 + 3000) * (N + 1) :=
      (Nat.add_mul 3000 3000 _).symm
    rw [h2]; exact Nat.mul_le_mul (by decide) hN
  clear hN
  generalize 3000 * (N + 1) = A at h1 ⊢
  generalize 20000 * S = B at h1 hComb
  omega

/-- Pure-`Nat` arithmetic helper for `pStep` inside `g1StarB_sharp_witness_cases`. -/
private theorem sharp_pStep_arith {pc ple pf sq ps2 a1 a2 a3 a4 : Nat}
    (h1 : pc + (2 + 1) * ple ≤ a1) (h2 : a1 + pf ≤ a2) (h3 : a2 + (500000 + 1) * ps2 ≤ a3)
    (h4 : a3 + (1000 + 1) ≤ a4) (hsq : sq ≤ ps2) :
    pc + 2 * ple + pf + 100 + 400000 * sq ≤ a4 := by
  omega

/-- Pure-`Nat` arithmetic helper for `pBody` inside `g1StarB_sharp_witness_cases`. -/
private theorem sharp_pBody_arith {M' id1 ps p5 a2 a3 : Nat}
    (h1 : (M' + 1) + (1 + 1) ≤ id1) (h2 : id1 * ps + (20000000 + 1) * p5 ≤ a2)
    (h3 : a2 + (200000 + 1) ≤ a3) :
    (M' + 1) * ps + 20000000 * p5 + 200000 ≤ a3 := by
  have hm1 : (M' + 1) * ps ≤ id1 * ps := Nat.mul_le_mul_right ps (by omega)
  omega

/-- Pure-`Nat` arithmetic helper for `P_trans` inside `g1StarB_sharp_witness_cases`. -/
private theorem sharp_pTrans_arith {N S : Nat} (hN : N + 1 ≤ S) :
    (N + 1) * (9000 + 14000 + 14000 + 7100) + (9000 + 14000 + 14000 + 7100) ≤
      200000 * S + 100000 := by
  omega

/-- Pure-`Nat` arithmetic helper for `dCutLW` inside `g1StarB_sharp_witness_cases`. -/
private theorem sharp_cutLW_arith {Pbit Ptrans Pin : Nat} :
    Pbit + ((Ptrans + 20) + Pin + 1 + 4) + 1 + 4 ≤ Pin + Pbit + Ptrans + 100 := by
  omega

/-- Wire-family congruence for `compileFunc`. -/
private theorem compileFunc_congr_wires {k : Nat} (f : PV1Func false k) (c : QCircuit)
    {ws : Fin k → Nat} {in₁ in₂ : ∀ i : Fin k, Fin (ws i) → Nat}
    (h₁ : ∀ i j, in₁ i j < c.size) (h₂ : ∀ i j, in₂ i j < c.size) (heq : in₁ = in₂) :
    compileFunc c f in₁ h₁ = compileFunc c f in₂ h₂ := by
  subst heq; rfl

/-- Casting the LHS bit-vector of a `LeChain` along an equality preserves `.wire k`. -/
private theorem leChain_cast_wire {Γ : List QForm} {W₁ W₂ N P : Nat} {u₁ u₂ : BitVecQ W₁}
    {v : BitVecQ W₂} (h : u₁ = u₂) (ch : LeChain Γ u₁ v N P) (k : Nat) :
    (h ▸ ch).wire k = ch.wire k := by
  subst h; rfl

/-- Canonical identification of `compileTerm c m env (bitLenTerm t)` with unary `compileFunc`
on `bitLenFunc` applied to `compileTerm c m env t`. -/
private theorem compileTerm_bitLenTerm_eq {ctx : Nat} (c : QCircuit) (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (t : PV1Term false ctx) :
    let rT := compileTerm c m env t
    let rIn := compileTermFam c (fun (_ : Fin 1) c' => compileTerm c' m env t)
    compileFunc rIn.circuit bitLenFunc rIn.wires rIn.lt =
      compileFunc rT.circuit bitLenFunc (fun _ : Fin 1 => rT.wires) (fun _ => rT.lt) :=
  compileFunc_congr_wires bitLenFunc (compileTerm c m env t).circuit
    (compileTermFam c (fun (_ : Fin 1) c' => compileTerm c' m env t)).lt
    (fun _ => (compileTerm c m env t).lt) (by funext j; fin_cases j; rfl)

/-- **Shared Sharp-Witness Case-Split Combinator (`g1StarB_sharp_witness_cases`):**
Given `⟦u ≤ |t|⟧^+` on the LHS, proves `|t| ≤ W := termWidth m t`, chains `u ≤ |t| ≤ W`,
and case-splits over `y = 0, …, W` via `g1StarB_le_const_cases`, supplying each branch `y ≤ W`
with BOTH a `SubstOracle (substOne u)` equating `u` with `bvConst (bitLen W) y` AND the guard
`translateLePol true (consBounds (bitLen W) m) (consBitVec (bvConst (bitLen W) y) env)
(.var 0) (bitLenTerm (t.rename Fin.succ))` on the LHS. Used by `S¹₂` (`exSharpR`, `allSharpL`)
and `T¹₂` (`sExR`, `sAllL`). -/
def g1StarB_sharp_witness_cases {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (u t : PV1Term false ctx) (pCase : PolyBound) {Γ Δ : List QForm}
    (dCase : ∀ (y : Nat) (_hy : y ≤ termWidth m t) {Γ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
      let W := termWidth m t
      let Wy := bitLen W
      let M' := (sharpCasesBoundPoly u t).eval M
      SubstOracle (substOne u) (sharpWitnessOraclePoly u)
        (consBounds Wy m) (consBitVec (bvConst Wy y) env) m env M' Γ' →
      translateLePol true (consBounds Wy m) (consBitVec (bvConst Wy y) env)
        (.var 0) (bitLenTerm (t.rename Fin.succ)) ∈ Γ' →
      GStarBounded 1 Γ' Δ (polyCost (pCase.eval M') Γ' Δ)) :
    GStarBounded 1 (translateBussFormPol true m env (.le u (bitLenTerm t)) :: Γ) Δ
      (polyCost ((sharpWitnessCasesPoly u t pCase).eval M)
        (translateBussFormPol true m env (.le u (bitLenTerm t)) :: Γ) Δ) := by
  let W := termWidth m t
  let Wy := bitLen W
  let Wu := termWidth m u
  let Wbl := termWidth m (bitLenTerm t)
  let pM := sharpCasesBoundPoly u t
  let M' := pM.eval M
  have hQ : M ≤ M' ∧ Wu ≤ M' ∧ W ≤ M' ∧ Wbl ≤ M' ∧ Wy ≤ M' := by
    have h1 := PolyBound.le_eval_add PolyBound.id (termBitPoly u) M
    have h2 := PolyBound.le_eval_add (PolyBound.id.add (termBitPoly u)) (termBitPoly t) M
    have h3 := PolyBound.le_eval_add
      ((PolyBound.id.add (termBitPoly u)).add (termBitPoly t)) (termBitPoly (bitLenTerm t)) M
    rw [PolyBound.eval_id] at h1
    have huB := Nat.le_trans (termWidth_le_poly m u) ((termBitPoly u).eval_mono hM)
    have htB := Nat.le_trans (termWidth_le_poly m t) ((termBitPoly t).eval_mono hM)
    have hblB := Nat.le_trans (termWidth_le_poly m (bitLenTerm t))
      ((termBitPoly (bitLenTerm t)).eval_mono hM)
    have hWyW := bitLen_le_self W
    dsimp only [M', pM, sharpCasesBoundPoly, Wu, W, Wbl, Wy] at huB htB hblB hWyW ⊢
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hM' : maxBitBound m ≤ M' := Nat.le_trans hM hQ.1
  have hMY : maxBitBound (consBounds Wy m) ≤ M' :=
    Nat.le_trans (maxBitBound_consBounds_le Wy m) (Nat.max_le.mpr ⟨hQ.2.2.2.2, hM'⟩)
  let N := Nat.max Wu (Nat.max Wbl (Nat.max W Wy)) + 1
  have hN_UL : Nat.max Wu Wbl ≤ N := by
    dsimp only [N]
    exact Nat.max_le.mpr
      ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _),
       Nat.le_trans (Nat.le_max_left Wbl _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _))⟩
  have hN_LW : Nat.max Wbl Wy ≤ N := by
    dsimp only [N]
    exact Nat.max_le.mpr
      ⟨Nat.le_trans (Nat.le_max_left Wbl _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _)),
       Nat.le_trans (Nat.le_max_right W Wy) (Nat.le_trans (Nat.le_max_right Wbl _)
         (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _)))⟩
  have hN_UW : Nat.max Wu Wy + 1 ≤ N := by
    dsimp only [N]
    have h1 : Nat.max Wu Wy ≤ Nat.max Wu (Nat.max Wbl (Nat.max W Wy)) :=
      Nat.max_le.mpr ⟨Nat.le_max_left _ _,
        Nat.le_trans (Nat.le_max_right W Wy) (Nat.le_trans (Nat.le_max_right Wbl _) (Nat.le_max_right _ _))⟩
    omega
  have hN_W1 : W + 1 ≤ N := by
    dsimp only [N]
    have h1 : W ≤ Nat.max Wu (Nat.max Wbl (Nat.max W Wy)) :=
      Nat.le_trans (Nat.le_max_left W Wy) (Nat.le_trans (Nat.le_max_right Wbl _) (Nat.le_max_right _ _))
    omega
  let leC := compileLeCircuit m env u (bitLenTerm t)
  have hSpL := compileLeCircuit_spec (fun _ => false) m env (fun i => bitVecQFree_of_atom (hA i))
    u (bitLenTerm t)
  let rU := compileTerm QCircuit.empty m env u
  let rBL := compileTerm rU.circuit m env (bitLenTerm t)
  let hSzU := rU.circuit.size_le_of_extends rBL.ext
  have eBL : rBL.circuit.Extends leC.1 :=
    rBL.circuit.extends_of_logicExtends
      (addBvLeFlex rBL.circuit rU.wires rBL.wires (fun j => Nat.lt_of_lt_of_le (rU.lt j) hSzU) rBL.lt).ext
  have eRU : rU.circuit.Extends leC.1 := rU.circuit.extends_trans rBL.ext eBL
  let leF := translateBussFormPol true m env (.le u (bitLenTerm t))
  let Γ0 := leF :: Γ
  let bL := freshBase leC.1 Γ0 Δ
  let Γ1 := .fvar (bL + leC.2) :: (circuitDefList leC.1 bL ++ Γ0)
  have s01 : ∀ a ∈ Γ, a ∈ Γ1 := fun _ h =>
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hLeIn1 : leF ∈ Γ1 := List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
  have hDef1 : ∀ ψ ∈ circuitDefList leC.1 bL, ψ ∈ Γ1 := fun _ h =>
    List.mem_cons_of_mem _ (List.mem_append_left _ h)
  let uVec := circuitBitVec bL rU.wires
  have huVec : BitVecAtom uVec := bitVecAtom_circuitBitVec bL _
  let blVec := circuitBitVec bL rBL.wires
  have hblVec : BitVecAtom blVec := bitVecAtom_circuitBitVec bL _
  let pS := ((PolyBound.const 5).mul PolyBound.id).add (PolyBound.const 6)
  let pS2 := pS.mul pS
  let pS4 := pS2.mul pS2
  let pS5 := pS.mul pS4
  let pLeEq := leSubstEquivPoly (substOne u) (sharpWitnessOraclePoly u)
    (.var 0) (bitLenTerm (t.rename Fin.succ))
  let pStep := (((pCase.add ((PolyBound.const 2).mul pLeEq)).add
    (formSizePoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ))))).add
    ((PolyBound.const 500000).mul pS2)).add (PolyBound.const 1000)
  let pBody := (((PolyBound.id.add (PolyBound.const 1)).mul pStep).add
    ((PolyBound.const 20000000).mul pS5)).add (PolyBound.const 200000)
  -- Allocate `chLW : blVec ≤ W` and `chUW : uVec ≤ W` via `g1StarB_withLeChain`.
  let dBody : GStarBounded 1 Γ1 Δ (polyCost (pBody.eval M') Γ1 Δ) := by
    have hS_bound : 4 + Wu + Wy + N ≤ pS.eval M' ∧ 4 + W + Wy + N ≤ pS.eval M' ∧
        N + 1 ≤ pS.eval M' := by
      have hNLe : N ≤ Wu + Wbl + W + Wy + 1 := by
        have h1 : Nat.max W Wy ≤ W + Wy := Nat.max_le.mpr ⟨by omega, by omega⟩
        have h2 : Nat.max Wbl (Nat.max W Wy) ≤ Wbl + W + Wy := Nat.max_le.mpr ⟨by omega, by omega⟩
        have h3 : Nat.max Wu (Nat.max Wbl (Nat.max W Wy)) ≤ Wu + Wbl + W + Wy :=
          Nat.max_le.mpr ⟨by omega, by omega⟩
        dsimp only [N]; omega
      have hps := PolyBound.le_eval_add ((PolyBound.const 5).mul PolyBound.id) (PolyBound.const 6) M'
      rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id, PolyBound.eval_const] at hps
      dsimp only [pS] at hps ⊢; omega
    let P_inner := (W + 1) * (pCase.eval M' + 2 * pLeEq.eval M' +
      (formSizePoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ)))).eval M' + 100 +
      400000 * ((4 + Wu + Wy + N) * (4 + Wu + Wy + N)))
    let P_bitLen := (W + 1) * (15000000 * ((4 + W + Wy + N) * (4 + W + Wy + N) *
      (4 + W + Wy + N) * (4 + W + Wy + N)))
    let P_trans := (N + 1) * (9000 + 14000 + 14000 + 7100) + (9000 + 14000 + 14000 + 7100)
    refine (g1StarB_withLeChain hblVec (bitVecAtom_bvConst Wy W) N
      ((P_inner + P_bitLen + P_trans + 100) + 3000 * (N + 1) + 5000) hN_LW (Γ := Γ1) (Δ := Δ)
      (fun {Γ2} s12 chLW =>
        g1StarB_withLeChain huVec (bitVecAtom_bvConst Wy W) N
          (P_inner + P_bitLen + P_trans + 100) (Nat.le_of_lt hN_UW) (Γ := Γ2) (Δ := Δ)
          (fun {Γ3} s23 chUW => by
            have s13 : ∀ a ∈ Γ1, a ∈ Γ3 := fun _ h => s23 _ (s12 _ h)
            have hDef3 : ∀ ψ ∈ circuitDefList leC.1 bL, ψ ∈ Γ3 := fun _ h => s13 _ (hDef1 _ h)
            let chUL := leChain_compileLe m env u (bitLenTerm t) N hN_UL bL Γ3 hDef3
            have hwUL : chUL.wire N = .fvar (bL + leC.2) :=
              leChain_compileLe_wire_top m env u (bitLenTerm t) N hN_UL bL Γ3 hDef3
            -- 1. Prove `Γ3 ⊢ chLW.wire N :: Δ` via `g1StarB_compileBitLen_le_width`.
            let rT0 := compileTerm rU.circuit m env t
            have hEqBL := compileTerm_bitLenTerm_eq rU.circuit m env t
            have hDefT : (compileFunc rT0.circuit bitLenFunc (fun _ : Fin 1 => rT0.wires)
                (fun _ => rT0.lt)).circuit.Extends leC.1 := by
              rw [← hEqBL]; exact eBL
            have hChBL : circuitBitVec bL (compileFunc rT0.circuit bitLenFunc
                (fun _ : Fin 1 => rT0.wires) (fun _ => rT0.lt)).wires = blVec := by
              dsimp only [blVec, rBL, compileTerm]; rw [← hEqBL]; rfl
            let chLW' : LeChain Γ3 (circuitBitVec bL (compileFunc rT0.circuit bitLenFunc
                (fun _ : Fin 1 => rT0.wires) (fun _ => rT0.lt)).wires)
                (bvConst Wy W) N 14000 := hChBL.symm ▸ (chLW.weaken s23)
            have hChWireEq : chLW'.wire N = chLW.wire N :=
              leChain_cast_wire hChBL.symm (chLW.weaken s23) N
            let dLW : GStarBounded 1 Γ3 (chLW.wire N :: Δ) (polyCost P_bitLen Γ3 (chLW.wire N :: Δ)) :=
              ((g1StarB_compileBitLen_le_width rT0.wires rT0.lt hDefT hDef3 hN_W1 chLW').castHeadR'
                hChWireEq).mono (by rw [← hChWireEq]; exact polyCost_mono_consR _ _ _ _)
            -- 2. From `chLW.wire N :: Γ3`, prove `chUW.wire N` by `g0StarB_leTrans`.
            let Γ4 := chLW.wire N :: Γ3
            have s34 : ∀ a ∈ Γ3, a ∈ Γ4 := fun _ h => List.mem_cons_of_mem _ h
            let dTrRaw := (g0StarB_leTrans huVec hblVec (bitVecAtom_bvConst Wy W)
              (chUL.weaken s34) (chLW.weaken (fun _ h => s34 _ (s23 _ h)))
              (chUW.weaken s34) (Δ := chUW.wire N :: Δ)).monoRank (Nat.zero_le 1)
            let dImpCut := gStarB_impL_poly (r := 1) (Δ := chUW.wire N :: Δ)
              (.and (chUL.wire N) (chLW.wire N)) (chUW.wire N)
              (gStarB_andR_poly (chUL.wire N) (chLW.wire N)
                (gStarB_ax_poly (chUL.wire N) (hwUL.symm ▸ s34 _ (s13 _ List.mem_cons_self))
                  List.mem_cons_self)
                (gStarB_ax_poly (chLW.wire N) List.mem_cons_self List.mem_cons_self))
              (gStarB_ax_poly (chUW.wire N) List.mem_cons_self List.mem_cons_self)
            have hTrQF : IsSigmaQ 1 (.imp (.and (chUL.wire N) (chLW.wire N)) (chUW.wire N)) = true := by
              have h1 := (chUL.wire_atom N (Nat.le_refl N)).1
              have h2 := (chLW.wire_atom N (Nat.le_refl N)).1
              have h3 := (chUW.wire_atom N (Nat.le_refl N)).1
              exact isSigmaQ_of_isQFree 1 (by
                simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1 h2 h3 ⊢
                exact ⟨⟨⟨h1.1, h2.1⟩, h3.1⟩, ⟨⟨h1.2, h2.2⟩, h3.2⟩⟩)
            have hTrSz : qSize (.imp (.and (chUL.wire N) (chLW.wire N)) (chUW.wire N)) ≤ 5 := by
              simp only [qSize, (chUL.wire_atom N (Nat.le_refl N)).2,
                (chLW.wire_atom N (Nat.le_refl N)).2,
                (chUW.wire_atom N (Nat.le_refl N)).2]; exact Nat.le_refl 5
            let dUW : GStarBounded 1 Γ4 (chUW.wire N :: Δ)
                (polyCost (P_trans + 20) Γ4 (chUW.wire N :: Δ)) :=
              (gStarB_cut_poly _ 5 hTrQF hTrSz
                (dTrRaw.mono (polyCost_mono_consR _ _ _ _))
                dImpCut).mono (polyCost_mono (by dsimp only [P_trans]; omega) _ _)
            -- 3. Case split over `y ≤ W` via `g1StarB_le_const_cases` in `Γ5 := chUW.wire N :: Γ4`.
            let Γ5 := chUW.wire N :: Γ4
            have s45 : ∀ a ∈ Γ4, a ∈ Γ5 := fun _ h => List.mem_cons_of_mem _ h
            let dCases : GStarBounded 1 Γ5 Δ (polyCost P_inner Γ5 Δ) :=
              g1StarB_le_const_cases huVec hN_UW W (lt_two_pow_bitLen W)
              (chUW.weaken (fun _ h => s45 _ (s34 _ h))) List.mem_cons_self
              (Pcase := pCase.eval M' + 2 * pLeEq.eval M' +
                (formSizePoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ)))).eval M' + 100)
              (fun y hy {Γ6} s56 => by
                let Γy := bvEqList (bvConst Wy y) uVec ++ Γ6
                have s0y : ∀ a ∈ Γ, a ∈ Γy := fun _ h =>
                  List.mem_append_right _ (s56 _ (s45 _ (s34 _ (s13 _ (s01 _ h)))))
                have hLeInY : leF ∈ Γy :=
                  List.mem_append_right _ (s56 _ (s45 _ (s34 _ (s13 _ hLeIn1))))
                have hDefY : ∀ ψ ∈ circuitDefList leC.1 bL, ψ ∈ Γy := fun _ h =>
                  List.mem_append_right _ (s56 _ (s45 _ (s34 _ (hDef3 _ h))))
                let oY : SubstOracle (substOne u) (sharpWitnessOraclePoly u)
                    (consBounds Wy m) (consBitVec (bvConst Wy y) env) m env M' Γy :=
                  SubstOracle.ofSubstOne hA hM'
                    (p₀ := ((termCongrPoly u).add ((PolyBound.const 6000).mul PolyBound.id)).add
                      (PolyBound.const 10000))
                    (v₀ := bvConst Wy y) (u := u)
                    (fun {c' cTot b'} ex' {Γ'' Δ''} B'' hS hD' dB => by
                      let wC := circuitBitVec b' (compileTerm c' m env u).wires
                      have hwC : BitVecAtom wC := bitVecAtom_circuitBitVec b' _
                      let dCh := g0StarB_chain_bvEq hwC huVec (bitVecAtom_bvConst Wy y)
                        (fun {Γa} Ba hSa dC =>
                          g0StarB_compileTerm_sameEnv_congr u env hA M' hM' ex' eRU Ba
                            (fun _ h => hSa _ (hD' _ h)) (fun _ h => hSa _ (hS _ (hDefY _ h))) dC)
                        (fun {Γa} Ba hSa dC =>
                          g0StarB_bvEq_oracle_symm (bitVecAtom_bvConst Wy y) huVec
                            (fun B0 d0 => by
                              have hSubB : ∀ a ∈ bvEqList (bvConst Wy y) uVec ++ Γa, a ∈ Γa := fun a ha => by
                                rcases List.mem_append.mp ha with h1 | h2
                                · exact hSa _ (hS _ (List.mem_append_left _ h1))
                                · exact h2
                              exact (d0.subsetPoly (K := Nat.max Wy Wu) (Q := 7 * Nat.max Wy Wu) hSubB
                                (fun _ h => h)
                                (by dsimp only [Wu]
                                    simp only [List.length_append, bvEqList, bvEqListN,
                                      accumList_length]; omega)
                                (by
                                  have hq := qListSize_accumList_le (bvBitEq (bvConst Wy y) uVec) 7
                                    (Nat.max Wy Wu)
                                    (fun k _ => Nat.le_of_eq (qSize_bvBitEq (bitVecAtom_bvConst Wy y) huVec k))
                                  dsimp only [Wu] at hq ⊢
                                  simp only [seqSize, qListSize_append, bvEqList, bvEqListN]
                                  rw [Nat.mul_comm] at hq; omega))) dC) dB
                      refine dCh.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ'' Δ'') B'')
                      have hMax1 : Nat.max Wu Wy ≤ M' := Nat.max_le.mpr ⟨hQ.2.1, hQ.2.2.2.2⟩
                      have hMax2 : Nat.max Wy Wu ≤ M' := Nat.max_le.mpr ⟨hQ.2.2.2.2, hQ.2.1⟩
                      have hMax3 : Nat.max Wu Wu = Wu := Nat.max_self Wu
                      have ha1 := PolyBound.le_eval_add (termCongrPoly u)
                        ((PolyBound.const 6000).mul PolyBound.id) M'
                      have ha2 := PolyBound.le_eval_add
                        ((termCongrPoly u).add ((PolyBound.const 6000).mul PolyBound.id))
                        (PolyBound.const 10000) M'
                      rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id] at ha1
                      rw [PolyBound.eval_const] at ha2
                      dsimp only [Wu, Wy] at hMax1 hMax2 hMax3 ⊢
                      rw [hMax3]
                      exact sharp_oY_arith hMax1 hMax2 hQ.2.1 ha1 ha2)
                let gY := translateLePol true (consBounds Wy m) (consBitVec (bvConst Wy y) env)
                  (.var 0) (bitLenTerm (t.rename Fin.succ))
                have hEqLe : translateLePol true m env ((PV1Term.var 0).subst (substOne u))
                    ((bitLenTerm (t.rename Fin.succ)).subst (substOne u)) = leF := by
                  rw [bitLenTerm_subst, pv1Term_subst_rename_succ u t]; rfl
                let dGY := gStarB_absorbHeadL hLeInY
                  (((g1StarB_le_subst_equiv (consBitVec (bvConst Wy y) env) env
                    (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy y) hA) hA hMY hM'
                    (.var 0) (bitLenTerm (t.rename Fin.succ))
                    (Γ := Γy) (Δ := Δ) oY).1.castHeadL' hEqLe).mono (by rw [hEqLe]))
                let dBr := dCase y hy (Γ' := gY :: Γy)
                  (fun _ h => List.mem_cons_of_mem _ (s0y _ h))
                  (oY.weaken (fun _ h => List.mem_cons_of_mem _ h)) List.mem_cons_self
                have hgSig : IsSigmaQ 1 gY = true :=
                  isSigmaQ1_translateBussFormPol_atom _ _
                    (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy y) hA)
                    (φ := .le (.var 0) (bitLenTerm (t.rename Fin.succ))) rfl
                have hgSz : qSize gY ≤ (formSizePoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ)))).eval M' :=
                  qSize_translateBussFormPol_atom true _ _
                    (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy y) hA) hMY
                    (.le (.var 0) (bitLenTerm (t.rename Fin.succ)))
                exact (gStarB_cut_poly gY _ hgSig hgSz dGY dBr).mono
                  (polyCost_mono (by dsimp only [pLeEq, M', pM]; omega) _ _))
            -- 4. Cut `chUW.wire N` and `chLW.wire N`!
            have hUWSig : IsSigmaQ 1 (chUW.wire N) = true :=
              isSigmaQ_of_isQFree 1 (chUW.wire_atom N (Nat.le_refl N)).1
            have hUWSz : qSize (chUW.wire N) ≤ 1 := Nat.le_of_eq (chUW.wire_atom N (Nat.le_refl N)).2
            have hLWSig : IsSigmaQ 1 (chLW.wire N) = true :=
              isSigmaQ_of_isQFree 1 (chLW.wire_atom N (Nat.le_refl N)).1
            have hLWSz : qSize (chLW.wire N) ≤ 1 := Nat.le_of_eq (chLW.wire_atom N (Nat.le_refl N)).2
            let dCutUW := gStarB_cut_poly (chUW.wire N) 1 hUWSig hUWSz dUW dCases
            let dCutLW := gStarB_cut_poly (chLW.wire N) 1 hLWSig hLWSz dLW dCutUW
            exact dCutLW.mono (polyCost_mono sharp_cutLW_arith _ _)))).mono
      (polyCost_mono ?_ Γ1 Δ)
    have h1 := PolyBound.le_eval_add pCase ((PolyBound.const 2).mul pLeEq) M'
    have h2 := PolyBound.le_eval_add (pCase.add ((PolyBound.const 2).mul pLeEq))
      (formSizePoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ)))) M'
    have h3 := PolyBound.le_eval_add
      ((pCase.add ((PolyBound.const 2).mul pLeEq)).add
        (formSizePoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ)))))
      ((PolyBound.const 500000).mul pS2) M'
    have h4 := PolyBound.le_eval_add
      (((pCase.add ((PolyBound.const 2).mul pLeEq)).add
        (formSizePoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ))))).add
        ((PolyBound.const 500000).mul pS2)) (PolyBound.const 1000) M'
    rw [PolyBound.eval_mul, PolyBound.eval_const] at h1
    rw [PolyBound.eval_mul, PolyBound.eval_const] at h3
    rw [PolyBound.eval_const] at h4
    have hSq2 : (4 + Wu + Wy + N) * (4 + Wu + Wy + N) ≤ pS2.eval M' := by
      dsimp only [pS2]; rw [PolyBound.eval_mul]
      exact Nat.mul_le_mul hS_bound.1 hS_bound.1
    have hPStepLe : pCase.eval M' + 2 * pLeEq.eval M' +
        (formSizePoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ)))).eval M' + 100 +
        400000 * ((4 + Wu + Wy + N) * (4 + Wu + Wy + N)) ≤ pStep.eval M' :=
      sharp_pStep_arith h1 h2 h3 h4 hSq2
    have hBitLe : P_bitLen ≤ 16000000 * (pS.eval M' * pS.eval M' * pS.eval M' * pS.eval M' * pS.eval M') := by
      have hS1 := hS_bound.2.1
      have hW1 : W + 1 ≤ pS.eval M' := by
        have hps := PolyBound.le_eval_add ((PolyBound.const 5).mul PolyBound.id) (PolyBound.const 6) M'
        rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id, PolyBound.eval_const] at hps
        dsimp only [pS] at hps ⊢; omega
      have h2 := Nat.mul_le_mul hS1 hS1
      have h3 := Nat.mul_le_mul h2 hS1
      have h4 := Nat.mul_le_mul h3 hS1
      have h5 := Nat.mul_le_mul h4 hW1
      have hRe : (4 + W + Wy + N) * (4 + W + Wy + N) * (4 + W + Wy + N) * (4 + W + Wy + N) * (W + 1) =
          (W + 1) * ((4 + W + Wy + N) * (4 + W + Wy + N) * (4 + W + Wy + N) * (4 + W + Wy + N)) :=
        Nat.mul_comm _ _
      rw [hRe] at h5
      have hm := Nat.mul_le_mul_left 15000000 h5
      have hRe2 : 15000000 * ((W + 1) * ((4 + W + Wy + N) * (4 + W + Wy + N) *
          (4 + W + Wy + N) * (4 + W + Wy + N))) = P_bitLen := by
        dsimp only [P_bitLen]; rw [Nat.mul_left_comm]
      rw [hRe2] at hm
      exact Nat.le_trans hm (Nat.mul_le_mul_right _ (by decide))
    have hP5 : pS5.eval M' = pS.eval M' * (pS.eval M' * pS.eval M' * (pS.eval M' * pS.eval M')) := by
      dsimp only [pS5, pS4, pS2]; simp only [PolyBound.eval_mul]
    have hP5Eq : pS.eval M' * pS.eval M' * pS.eval M' * pS.eval M' * pS.eval M' = pS5.eval M' := by
      rw [hP5]; simp only [Nat.mul_assoc]
    have hBodyLe : (M' + 1) * pStep.eval M' +
        20000000 * (pS.eval M' * pS.eval M' * pS.eval M' * pS.eval M' * pS.eval M') + 200000 ≤
        pBody.eval M' := by
      have ha1 := PolyBound.le_eval_add PolyBound.id (PolyBound.const 1) M'
      rw [PolyBound.eval_id, PolyBound.eval_const] at ha1
      have ha2 := PolyBound.le_eval_add ((PolyBound.id.add (PolyBound.const 1)).mul pStep)
        ((PolyBound.const 20000000).mul pS5) M'
      have ha3 := PolyBound.le_eval_add
        (((PolyBound.id.add (PolyBound.const 1)).mul pStep).add ((PolyBound.const 20000000).mul pS5))
        (PolyBound.const 200000) M'
      rw [PolyBound.eval_mul, PolyBound.eval_mul, PolyBound.eval_const] at ha2
      rw [PolyBound.eval_const] at ha3
      rw [hP5Eq]
      exact sharp_pBody_arith ha1 ha2 ha3
    have hTrLe : P_trans ≤ 200000 * pS.eval M' + 100000 := sharp_pTrans_arith hS_bound.2.2
    have hInLe : P_inner ≤ (W + 1) * pStep.eval M' :=
      Nat.mul_le_mul_left (W + 1) hPStepLe
    have hComb := sharpCases_arith_le hQ.2.2.1 hBitLe hTrLe hBodyLe
    exact sharp_dBody_final_arith hInLe hS_bound.2.2 hComb
  -- Close `unpackSigmaL_auto` + `absorbHeadL`!
  let dUnp := g1StarB_unpackSigmaL_auto leC.1 leC.2 Γ0 Δ (polyCost (pBody.eval M') Γ1 Δ)
    hSpL.1 hSpL.2.2.1 dBody
  have hPack : circuitPackBudget leC.1 + leC.1.size ≤ 2 * (atomDualPoly u (bitLenTerm t)).eval M :=
    circuitPack_plus_size_le leC.1 (atomCircuitPoly u (bitLenTerm t)) M
      (Nat.le_trans hSpL.2.1 (PolyBound.eval_mono _ hM))
      (Nat.le_trans hSpL.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
  let dUnp' : GStarBounded 1 (leF :: Γ0) Δ
      (polyCost ((pBody.comp pM).eval M + 25 * (atomDualPoly u (bitLenTerm t)).eval M + 20)
        (leF :: Γ0) Δ) := by
    refine dUnp.mono ?_
    have hP1 : polyCost (pBody.eval M') Γ1 Δ ≤
        polyCost (pBody.eval M' + 11 * leC.1.size + 10) (leF :: Γ0) Δ := by
      have hLen : Γ1.length + Δ.length ≤ (leF :: Γ0).length + Δ.length + leC.1.size := by
        simp only [Γ1, List.length_cons, List.length_append, circuitDefList_length]; omega
      have hSeq : seqSize Γ1 Δ ≤ seqSize (leF :: Γ0) Δ + 11 * leC.1.size + 2 := by
        have hDefSz := qListSize_circuitDefList_le leC.1 bL
          (Nat.le_trans hSpL.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
        simp only [Γ1, seqSize, qListSize, qListSize_append, qSize]; omega
      dsimp only [polyCost]
      exact Nat.mul_le_mul
        (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)) (by omega)
    have hP2 : polyCost (circuitPackBudget leC.1) Γ0 Δ ≤
        polyCost (circuitPackBudget leC.1) (leF :: Γ0) Δ :=
      polyCost_mono_consL _ _ _ _
    have hSum := polyCost_add_self (P₁ := pBody.eval M' + 11 * leC.1.size + 10)
      (P₂ := circuitPackBudget leC.1) (leF :: Γ0) Δ
    have hComp := PolyBound.le_eval_comp pBody pM M
    exact Nat.le_trans (Nat.add_le_add hP1 hP2)
      (Nat.le_trans hSum (polyCost_mono (by dsimp only [M']; omega) _ _))
  refine (gStarB_absorbHeadL List.mem_cons_self dUnp').mono (polyCost_mono ?_ _ _)
  have ha1 := PolyBound.le_eval_add ((PolyBound.const 2).mul (pBody.comp pM))
    ((PolyBound.const 60).mul (atomDualPoly u (bitLenTerm t))) M
  have ha2 := PolyBound.le_eval_add
    (((PolyBound.const 2).mul (pBody.comp pM)).add
      ((PolyBound.const 60).mul (atomDualPoly u (bitLenTerm t))))
    (PolyBound.const 200) M
  rw [PolyBound.eval_mul, PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at ha1
  rw [PolyBound.eval_const] at ha2
  dsimp only [sharpWitnessCasesPoly, pM, pS, pS2, pS4, pS5, pLeEq, pStep, pBody] at ha1 ha2 ⊢
  omega

/-- Polynomial envelope for the `S¹₂` `exSharpL` rule (`∃ x ≤ |t|, φ` on LHS). -/
def s12ExSharpLPoly {ctx : Nat} (t : PV1Term false ctx) (pPrem : PolyBound) : PolyBound :=
  let pM := PolyBound.id.add (termBitPoly t)
  let pInner := ((PolyBound.id.add (PolyBound.const 1)).mul (pPrem.add (PolyBound.const 10))).add
    (PolyBound.const 20)
  pInner.comp pM

/-- `S¹₂` `exSharpL` rule compiler in `G_1^*`. -/
def g1StarB_s12_exSharpL {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (t : PV1Term false ctx) (φ : BussForm (ctx + 1)) (Γ Δ : List (BussForm ctx))
    (pPrem : PolyBound)
    (dPrem : ∀ {W : Nat} (u : BitVecQ W), BitVecAtom u →
      ∀ {M' : Nat}, maxBitBound (consBounds W m) ≤ M' →
        GStarBounded 1
          (translateSeqPol true (consBounds W m) (consBitVec u env)
            (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: φ :: Γ.map (·.rename Fin.succ)))
          (translateSeqPol true (consBounds W m) (consBitVec u env) (Δ.map (·.rename Fin.succ)))
          (polyCost (pPrem.eval M')
            (translateSeqPol true (consBounds W m) (consBitVec u env)
              (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: φ :: Γ.map (·.rename Fin.succ)))
            (translateSeqPol true (consBounds W m) (consBitVec u env)
              (Δ.map (·.rename Fin.succ))))) :
    GStarBounded 1 (translateSeqPol true m env (.exSharp t φ :: Γ)) (translateSeqPol true m env Δ)
      (polyCost ((s12ExSharpLPoly t pPrem).eval M)
        (translateSeqPol true m env (.exSharp t φ :: Γ)) (translateSeqPol true m env Δ)) := by
  let pM := PolyBound.id.add (termBitPoly t)
  let M' := pM.eval M
  let W := termWidth m t
  let Wy := bitLen W
  have hMM' : M ≤ M' := by
    have h1 := PolyBound.le_eval_add PolyBound.id (termBitPoly t) M
    rw [PolyBound.eval_id] at h1; dsimp only [M', pM]; omega
  have hW : W ≤ M' := by
    have h1 := PolyBound.le_eval_add PolyBound.id (termBitPoly t) M
    have h2 := Nat.le_trans (termWidth_le_poly m t) ((termBitPoly t).eval_mono hM)
    dsimp only [W, M', pM]; omega
  have hMY : maxBitBound (consBounds Wy m) ≤ M' :=
    Nat.le_trans (maxBitBound_consBounds_le Wy m)
      (Nat.max_le.mpr ⟨Nat.le_trans (bitLen_le_self W) hW, Nat.le_trans hM hMM'⟩)
  let Γ' := translateSeqPol true m env Γ
  let Δ' := translateSeqPol true m env Δ
  let fs := (List.range (W + 1)).map fun y =>
    QForm.and
      (translateLePol true (consBounds Wy m) (consBitVec (bvConst Wy y) env)
        (.var 0) (bitLenTerm (t.rename Fin.succ)))
      (translateBussFormPol true (consBounds Wy m) (consBitVec (bvConst Wy y) env) φ)
  let dElim := gStarB_qDisj_elimL (r := 1) (Pstep := pPrem.eval M' + 2) (Γ := Γ') (Δ := Δ')
    fs (fun y hy => by
      have hElem : fs[y] = QForm.and
          (translateLePol true (consBounds Wy m) (consBitVec (bvConst Wy y) env)
            (.var 0) (bitLenTerm (t.rename Fin.succ)))
          (translateBussFormPol true (consBounds Wy m) (consBitVec (bvConst Wy y) env) φ) := by
        simp only [fs, List.getElem_map, List.getElem_range]
      rw [hElem]
      let u := bvConst Wy y
      have hu : BitVecAtom u := bitVecAtom_bvConst Wy y
      let envY := consBitVec u env
      have hQFY : ∀ i, BitVecQFree (envY i) := fun i =>
        bitVecQFree_of_atom (bitVecAtom_consBitVec hu hA i)
      have hEqΓ : translateSeqPol true (consBounds Wy m) envY (Γ.map (·.rename Fin.succ)) = Γ' :=
        translateSeqPol_map_rename Fin.succ true (consBounds Wy m) envY hQFY Γ
      have hEqΔ : translateSeqPol true (consBounds Wy m) envY (Δ.map (·.rename Fin.succ)) = Δ' :=
        translateSeqPol_map_rename Fin.succ true (consBounds Wy m) envY hQFY Δ
      have hL : translateSeqPol true (consBounds Wy m) envY
          (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: φ :: Γ.map (·.rename Fin.succ)) =
          translateLePol true (consBounds Wy m) envY (.var 0) (bitLenTerm (t.rename Fin.succ)) ::
            translateBussFormPol true (consBounds Wy m) envY φ :: Γ' := by
        simp only [translateSeqPol, List.map_cons, translateBussFormPol]
        exact congrArg (_ :: _ :: ·) hEqΓ
      let d0 := ((dPrem u hu hMY).castL hL |>.castR hEqΔ).mono (by rw [hL, hEqΔ])
      exact gStarB_andL_poly2 _ _ d0)
  refine dElim.mono (polyCost_mono ?_ _ _)
  have hLen : fs.length = W + 1 := by simp [fs]
  let pInner := ((PolyBound.id.add (PolyBound.const 1)).mul (pPrem.add (PolyBound.const 10))).add
    (PolyBound.const 20)
  have h1 := PolyBound.le_eval_add PolyBound.id (PolyBound.const 1) M'
  have h2 := PolyBound.le_eval_add pPrem (PolyBound.const 10) M'
  have h3 := PolyBound.le_eval_add
    ((PolyBound.id.add (PolyBound.const 1)).mul (pPrem.add (PolyBound.const 10)))
    (PolyBound.const 20) M'
  rw [PolyBound.eval_id, PolyBound.eval_const] at h1
  rw [PolyBound.eval_const] at h2
  rw [PolyBound.eval_mul, PolyBound.eval_const] at h3
  have hProd := Nat.mul_le_mul (by omega : W + 1 ≤ (PolyBound.id.add (PolyBound.const 1)).eval M')
    (by omega : pPrem.eval M' + 2 + 3 ≤ (pPrem.add (PolyBound.const 10)).eval M')
  have hComp := PolyBound.le_eval_comp pInner pM M
  rw [hLen]
  dsimp only [s12ExSharpLPoly, pInner, M', pM] at h3 hComp hProd ⊢; omega

/-- Polynomial envelope for the `S¹₂` `allSharpR` rule (`∀ x ≤ |t|, φ` on RHS). -/
def s12AllSharpRPoly {ctx : Nat} (t : PV1Term false ctx) (pPrem : PolyBound) : PolyBound :=
  let pM := PolyBound.id.add (termBitPoly t)
  let pStep := ((pPrem.add (polEquivPoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ))))).add
    (formSizePoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ))))).add (PolyBound.const 30)
  let pInner := ((PolyBound.id.add (PolyBound.const 1)).mul (pStep.add (PolyBound.const 10))).add
    (PolyBound.const 20)
  pInner.comp pM

/-- `S¹₂` `allSharpR` rule compiler in `G_1^*`. -/
def g1StarB_s12_allSharpR {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (t : PV1Term false ctx) (φ : BussForm (ctx + 1)) (Γ Δ : List (BussForm ctx))
    (pPrem : PolyBound)
    (dPrem : ∀ {W : Nat} (u : BitVecQ W), BitVecAtom u →
      ∀ {M' : Nat}, maxBitBound (consBounds W m) ≤ M' →
        GStarBounded 1
          (translateSeqPol true (consBounds W m) (consBitVec u env)
            (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: Γ.map (·.rename Fin.succ)))
          (translateSeqPol true (consBounds W m) (consBitVec u env)
            (φ :: Δ.map (·.rename Fin.succ)))
          (polyCost (pPrem.eval M')
            (translateSeqPol true (consBounds W m) (consBitVec u env)
              (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: Γ.map (·.rename Fin.succ)))
            (translateSeqPol true (consBounds W m) (consBitVec u env)
              (φ :: Δ.map (·.rename Fin.succ))))) :
    GStarBounded 1 (translateSeqPol true m env Γ) (translateSeqPol true m env (.allSharp t φ :: Δ))
      (polyCost ((s12AllSharpRPoly t pPrem).eval M)
        (translateSeqPol true m env Γ) (translateSeqPol true m env (.allSharp t φ :: Δ))) := by
  let pM := PolyBound.id.add (termBitPoly t)
  let M' := pM.eval M
  let W := termWidth m t
  let Wy := bitLen W
  have hMM' : M ≤ M' := by
    have h1 := PolyBound.le_eval_add PolyBound.id (termBitPoly t) M
    rw [PolyBound.eval_id] at h1; dsimp only [M', pM]; omega
  have hW : W ≤ M' := by
    have h1 := PolyBound.le_eval_add PolyBound.id (termBitPoly t) M
    have h2 := Nat.le_trans (termWidth_le_poly m t) ((termBitPoly t).eval_mono hM)
    dsimp only [W, M', pM]; omega
  have hMY : maxBitBound (consBounds Wy m) ≤ M' :=
    Nat.le_trans (maxBitBound_consBounds_le Wy m)
      (Nat.max_le.mpr ⟨Nat.le_trans (bitLen_le_self W) hW, Nat.le_trans hM hMM'⟩)
  let Γ' := translateSeqPol true m env Γ
  let Δ' := translateSeqPol true m env Δ
  let pStep := ((pPrem.add (polEquivPoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ))))).add
    (formSizePoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ))))).add (PolyBound.const 30)
  let fs := (List.range (W + 1)).map fun y =>
    QForm.imp
      (translateLePol false (consBounds Wy m) (consBitVec (bvConst Wy y) env)
        (.var 0) (bitLenTerm (t.rename Fin.succ)))
      (translateBussFormPol true (consBounds Wy m) (consBitVec (bvConst Wy y) env) φ)
  let dIntro := gStarB_qConj_introR (r := 1) (Pstep := pStep.eval M') (Γ := Γ') (Δ := Δ')
    fs (fun y hy => by
      have hElem : fs[y] = QForm.imp
          (translateLePol false (consBounds Wy m) (consBitVec (bvConst Wy y) env)
            (.var 0) (bitLenTerm (t.rename Fin.succ)))
          (translateBussFormPol true (consBounds Wy m) (consBitVec (bvConst Wy y) env) φ) := by
        simp only [fs, List.getElem_map, List.getElem_range]
      rw [hElem]
      let u := bvConst Wy y
      have hu : BitVecAtom u := bitVecAtom_bvConst Wy y
      let envY := consBitVec u env
      have hQFY : ∀ i, BitVecQFree (envY i) := fun i =>
        bitVecQFree_of_atom (bitVecAtom_consBitVec hu hA i)
      have hEqΓ : translateSeqPol true (consBounds Wy m) envY (Γ.map (·.rename Fin.succ)) = Γ' :=
        translateSeqPol_map_rename Fin.succ true (consBounds Wy m) envY hQFY Γ
      have hEqΔ : translateSeqPol true (consBounds Wy m) envY (Δ.map (·.rename Fin.succ)) = Δ' :=
        translateSeqPol_map_rename Fin.succ true (consBounds Wy m) envY hQFY Δ
      let gPos := translateLePol true (consBounds Wy m) envY (.var 0) (bitLenTerm (t.rename Fin.succ))
      let gNeg := translateLePol false (consBounds Wy m) envY (.var 0) (bitLenTerm (t.rename Fin.succ))
      let bodyY := translateBussFormPol true (consBounds Wy m) envY φ
      have hL : translateSeqPol true (consBounds Wy m) envY
          (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: Γ.map (·.rename Fin.succ)) = gPos :: Γ' := by
        simp only [translateSeqPol, List.map_cons, translateBussFormPol, gPos]
        exact congrArg (_ :: ·) hEqΓ
      have hR : translateSeqPol true (consBounds Wy m) envY
          (φ :: Δ.map (·.rename Fin.succ)) = bodyY :: Δ' := by
        simp only [translateSeqPol, List.map_cons, bodyY]
        exact congrArg (_ :: ·) hEqΔ
      let d0 := ((dPrem u hu hMY).castL hL |>.castR hR).mono (by rw [hL, hR])
      let dPol := (g1StarB_sigma0b_pol_equiv (.le (.var 0) (bitLenTerm (t.rename Fin.succ))) rfl
        envY (bitVecAtom_consBitVec hu hA) hMY (Γ := Γ') (Δ := bodyY :: Δ')).2
      let dW := gStarB_weakenL_poly gNeg d0
      let dCut := gStarB_cut_poly gPos
        ((formSizePoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ)))).eval M')
        (isSigmaQ1_translateBussFormPol_atom _ _ (bitVecAtom_consBitVec hu hA)
          (φ := .le (.var 0) (bitLenTerm (t.rename Fin.succ))) rfl)
        (qSize_translateBussFormPol_atom true _ _ (bitVecAtom_consBitVec hu hA) hMY
          (.le (.var 0) (bitLenTerm (t.rename Fin.succ))))
        dPol (gStarB_exchangeL0 gNeg gPos dW)
      refine (gStarB_impR_poly2 gNeg bodyY dCut).mono (polyCost_mono ?_ _ _)
      have h1 := PolyBound.le_eval_add pPrem
        (polEquivPoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ)))) M'
      have h2 := PolyBound.le_eval_add
        (pPrem.add (polEquivPoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ)))))
        (formSizePoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ)))) M'
      have h3 := PolyBound.le_eval_add
        ((pPrem.add (polEquivPoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ))))).add
          (formSizePoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ))))) (PolyBound.const 30) M'
      rw [PolyBound.eval_const] at h3
      dsimp only [pStep] at h3 ⊢; omega)
  refine dIntro.mono (polyCost_mono ?_ _ _)
  have hLen : fs.length = W + 1 := by simp [fs]
  let pInner := ((PolyBound.id.add (PolyBound.const 1)).mul (pStep.add (PolyBound.const 10))).add
    (PolyBound.const 20)
  have h1 := PolyBound.le_eval_add PolyBound.id (PolyBound.const 1) M'
  have h2 := PolyBound.le_eval_add pStep (PolyBound.const 10) M'
  have h3 := PolyBound.le_eval_add
    ((PolyBound.id.add (PolyBound.const 1)).mul (pStep.add (PolyBound.const 10)))
    (PolyBound.const 20) M'
  rw [PolyBound.eval_id, PolyBound.eval_const] at h1
  rw [PolyBound.eval_const] at h2
  rw [PolyBound.eval_mul, PolyBound.eval_const] at h3
  have hProd := Nat.mul_le_mul (by omega : W + 1 ≤ (PolyBound.id.add (PolyBound.const 1)).eval M')
    (by omega : pStep.eval M' + 3 ≤ (pStep.add (PolyBound.const 10)).eval M')
  have hComp := PolyBound.le_eval_comp pInner pM M
  rw [hLen]
  dsimp only [s12AllSharpRPoly, pInner, pStep, M', pM] at h3 hComp hProd ⊢; omega

/-- Polynomial envelope for the `S¹₂` `exSharpR` rule (`Γ ⊢ ∃ x ≤ |t|, φ :: Δ`). -/
def s12ExSharpRPoly {ctx : Nat} (t u : PV1Term false ctx) (φ : BussForm (ctx + 1))
    (pBound pBody : PolyBound) : PolyBound :=
  let pCase := (((pBody.add (substEquivPoly (substOne u) (sharpWitnessOraclePoly u) φ)).add
    (formSizePoly (φ.subst (substOne u)))).add ((PolyBound.const 4).mul PolyBound.id)).add
    (PolyBound.const 100)
  ((pBound.add (sharpWitnessCasesPoly u t pCase)).add
    (formSizePoly (.le u (bitLenTerm t)))).add (PolyBound.const 50)

/-- `S¹₂` `exSharpR` rule compiler in `G_1^*`. -/
def g1StarB_s12_exSharpR {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (t u : PV1Term false ctx) (φ : BussForm (ctx + 1)) (hφ : IsSigma1b φ = true)
    {Γ Δ : List QForm} {pBound pBody : PolyBound}
    (dBound : GStarBounded 1 Γ (translateBussFormPol true m env (.le u (bitLenTerm t)) :: Δ)
      (polyCost (pBound.eval M) Γ (translateBussFormPol true m env (.le u (bitLenTerm t)) :: Δ)))
    (dBody : ∀ {Γ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 1 Γ' (translateBussFormPol true m env (φ.subst (substOne u)) :: Δ)
        (polyCost (pBody.eval M) Γ' (translateBussFormPol true m env (φ.subst (substOne u)) :: Δ))) :
    GStarBounded 1 Γ (translateBussFormPol true m env (.exSharp t φ) :: Δ)
      (polyCost ((s12ExSharpRPoly t u φ pBound pBody).eval M)
        Γ (translateBussFormPol true m env (.exSharp t φ) :: Δ)) := by
  let W := termWidth m t
  let Wy := bitLen W
  let pM := sharpCasesBoundPoly u t
  let M' := pM.eval M
  have hMM' : M ≤ M' := by
    have h1 := PolyBound.le_eval_add PolyBound.id (termBitPoly u) M
    have h2 := PolyBound.le_eval_add (PolyBound.id.add (termBitPoly u)) (termBitPoly t) M
    have h3 := PolyBound.le_eval_add
      ((PolyBound.id.add (termBitPoly u)).add (termBitPoly t)) (termBitPoly (bitLenTerm t)) M
    rw [PolyBound.eval_id] at h1; dsimp only [M', pM, sharpCasesBoundPoly]; omega
  have hW : W ≤ M' := by
    have h2 := PolyBound.le_eval_add (PolyBound.id.add (termBitPoly u)) (termBitPoly t) M
    have h3 := PolyBound.le_eval_add
      ((PolyBound.id.add (termBitPoly u)).add (termBitPoly t)) (termBitPoly (bitLenTerm t)) M
    have ht := Nat.le_trans (termWidth_le_poly m t) ((termBitPoly t).eval_mono hM)
    dsimp only [W, M', pM, sharpCasesBoundPoly]; omega
  have hM' : maxBitBound m ≤ M' := Nat.le_trans hM hMM'
  have hMY : maxBitBound (consBounds Wy m) ≤ M' :=
    Nat.le_trans (maxBitBound_consBounds_le Wy m)
      (Nat.max_le.mpr ⟨Nat.le_trans (bitLen_le_self W) hW, hM'⟩)
  let pCase := (((pBody.add (substEquivPoly (substOne u) (sharpWitnessOraclePoly u) φ)).add
    (formSizePoly (φ.subst (substOne u)))).add ((PolyBound.const 4).mul PolyBound.id)).add
    (PolyBound.const 100)
  let fs := (List.range (W + 1)).map fun y =>
    QForm.and
      (translateLePol true (consBounds Wy m) (consBitVec (bvConst Wy y) env)
        (.var 0) (bitLenTerm (t.rename Fin.succ)))
      (translateBussFormPol true (consBounds Wy m) (consBitVec (bvConst Wy y) env) φ)
  let ΔR := translateBussFormPol true m env (.exSharp t φ) :: Δ
  let dCases := g1StarB_sharp_witness_cases env hA hM u t pCase (Γ := Γ) (Δ := ΔR)
    (fun y hy {Γ'} hSub oY hGY => by
      have hylt : y < fs.length := by simp only [fs, List.length_map, List.length_range]; omega
      have hElem : fs[y]'hylt = QForm.and
          (translateLePol true (consBounds Wy m) (consBitVec (bvConst Wy y) env)
            (.var 0) (bitLenTerm (t.rename Fin.succ)))
          (translateBussFormPol true (consBounds Wy m) (consBitVec (bvConst Wy y) env) φ) := by
        simp only [fs, List.getElem_map, List.getElem_range]
      let dSubst := (g1StarB_translate_subst_equiv (substOne u) (sharpWitnessOraclePoly u) φ hφ
        (consBitVec (bvConst Wy y) env) env (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy y) hA)
        hA hMY hM' (Γ := Γ') (Δ := Δ) oY).1
      have hSubSig : IsSigmaQ 1 (translateBussFormPol true m env (φ.subst (substOne u))) = true :=
        (rank_translateBussFormPol _ m env (fun i => bitVecQFree_of_atom (hA i))).1
          ((isSigma1b_subst (substOne u) φ).trans hφ)
      have hSubSz : qSize (translateBussFormPol true m env (φ.subst (substOne u))) ≤
          (formSizePoly (φ.subst (substOne u))).eval M' := by
        have h1 := qSize_translateBussFormPol_le (φ.subst (substOne u)) true m env
          (fun i => bitVecQFree_of_atom (hA i))
        have hAt := envMaxQSize_of_atom m env hA
        have hm := Nat.mul_le_mul (PolyBound.eval_mono (formSizePoly (φ.subst (substOne u))) hM') hAt
        rw [Nat.mul_one] at hm; exact Nat.le_trans h1 hm
      let dBodyY := gStarB_cutR_poly _ _ ((formSizePoly (φ.subst (substOne u))).eval M')
        hSubSig hSubSz ((dBody hSub).mono (polyCost_mono (pBody.eval_mono hMM') _ _)) dSubst
      let dGuardY := gStarB_ax_poly (r := 1)
        (Δ := translateLePol true (consBounds Wy m) (consBitVec (bvConst Wy y) env)
          (.var 0) (bitLenTerm (t.rename Fin.succ)) :: Δ) _ hGY List.mem_cons_self
      let dPair := gStarB_andR_poly _ _ dGuardY dBodyY
      let dMem := gStarB_qDisj_memR fs y hylt ((dPair.castHeadR' hElem.symm).mono (by rw [hElem]))
      refine dMem.mono (polyCost_mono ?_ Γ' ΔR)
      have hLen : fs.length = W + 1 := by simp [fs]
      have h1 := PolyBound.le_eval_add pBody
        (substEquivPoly (substOne u) (sharpWitnessOraclePoly u) φ) M'
      have h2 := PolyBound.le_eval_add
        (pBody.add (substEquivPoly (substOne u) (sharpWitnessOraclePoly u) φ))
        (formSizePoly (φ.subst (substOne u))) M'
      have h3 := PolyBound.le_eval_add
        ((pBody.add (substEquivPoly (substOne u) (sharpWitnessOraclePoly u) φ)).add
          (formSizePoly (φ.subst (substOne u)))) ((PolyBound.const 4).mul PolyBound.id) M'
      have h4 := PolyBound.le_eval_add
        (((pBody.add (substEquivPoly (substOne u) (sharpWitnessOraclePoly u) φ)).add
          (formSizePoly (φ.subst (substOne u)))).add ((PolyBound.const 4).mul PolyBound.id))
        (PolyBound.const 100) M'
      rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id] at h3
      rw [PolyBound.eval_const] at h4
      rw [hLen]; dsimp only [pCase, M', pM, W] at h1 h2 h3 h4 hW ⊢; omega)
  let dBoundW := gStarB_exchangeR0 _ _
    (gStarB_weakenR_poly (translateBussFormPol true m env (.exSharp t φ)) dBound)
  let dCut := gStarB_cut_poly (translateBussFormPol true m env (.le u (bitLenTerm t)))
    ((formSizePoly (.le u (bitLenTerm t))).eval M)
    (isSigmaQ1_translateBussFormPol_atom m env hA rfl)
    (qSize_translateBussFormPol_atom true m env hA hM (.le u (bitLenTerm t)))
    dBoundW dCases
  refine dCut.mono (polyCost_mono ?_ Γ ΔR)
  have h1 := PolyBound.le_eval_add pBound (sharpWitnessCasesPoly u t pCase) M
  have h2 := PolyBound.le_eval_add (pBound.add (sharpWitnessCasesPoly u t pCase))
    (formSizePoly (.le u (bitLenTerm t))) M
  have h3 := PolyBound.le_eval_add
    ((pBound.add (sharpWitnessCasesPoly u t pCase)).add (formSizePoly (.le u (bitLenTerm t))))
    (PolyBound.const 50) M
  rw [PolyBound.eval_const] at h3
  dsimp only [s12ExSharpRPoly, pCase] at h1 h2 h3 ⊢; omega

/-- Polynomial envelope for the `S¹₂` `allSharpL` rule (`∀ x ≤ |t|, φ` on LHS). -/
def s12AllSharpLPoly {ctx : Nat} (t u : PV1Term false ctx) (φ : BussForm (ctx + 1))
    (pBound pBody : PolyBound) : PolyBound :=
  let pInner := (((pBody.add (substEquivPoly (substOne u) (sharpWitnessOraclePoly u) φ)).add
    (((PolyBound.const 2).mul (polEquivPoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ))))).add
      (formSizePoly (φ.subst (substOne u))))).add
    ((PolyBound.const 4).mul PolyBound.id)).add (PolyBound.const 160)
  let pCase := ((PolyBound.const 2).mul pInner).add (PolyBound.const 100)
  ((pBound.add (sharpWitnessCasesPoly u t pCase)).add
    (formSizePoly (.le u (bitLenTerm t)))).add (PolyBound.const 60)

/-- `S¹₂` `allSharpL` rule compiler in `G_1^*`. -/
def g1StarB_s12_allSharpL {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (t u : PV1Term false ctx) (φ : BussForm (ctx + 1)) (hφ : IsSigma1b φ = true)
    {Γ Δ : List QForm} {pBound pBody : PolyBound}
    (dBound : GStarBounded 1 Γ (translateBussFormPol true m env (.le u (bitLenTerm t)) :: Δ)
      (polyCost (pBound.eval M) Γ (translateBussFormPol true m env (.le u (bitLenTerm t)) :: Δ)))
    (dBody : ∀ {Γ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 1 (translateBussFormPol true m env (φ.subst (substOne u)) :: Γ') Δ
        (polyCost (pBody.eval M) (translateBussFormPol true m env (φ.subst (substOne u)) :: Γ') Δ)) :
    GStarBounded 1 (translateBussFormPol true m env (.allSharp t φ) :: Γ) Δ
      (polyCost ((s12AllSharpLPoly t u φ pBound pBody).eval M)
        (translateBussFormPol true m env (.allSharp t φ) :: Γ) Δ) := by
  let W := termWidth m t
  let Wy := bitLen W
  let pM := sharpCasesBoundPoly u t
  let M' := pM.eval M
  have hMM' : M ≤ M' := by
    have h1 := PolyBound.le_eval_add PolyBound.id (termBitPoly u) M
    have h2 := PolyBound.le_eval_add (PolyBound.id.add (termBitPoly u)) (termBitPoly t) M
    have h3 := PolyBound.le_eval_add
      ((PolyBound.id.add (termBitPoly u)).add (termBitPoly t)) (termBitPoly (bitLenTerm t)) M
    rw [PolyBound.eval_id] at h1; dsimp only [M', pM, sharpCasesBoundPoly]; omega
  have hW : W ≤ M' := by
    have h2 := PolyBound.le_eval_add (PolyBound.id.add (termBitPoly u)) (termBitPoly t) M
    have h3 := PolyBound.le_eval_add
      ((PolyBound.id.add (termBitPoly u)).add (termBitPoly t)) (termBitPoly (bitLenTerm t)) M
    have ht := Nat.le_trans (termWidth_le_poly m t) ((termBitPoly t).eval_mono hM)
    dsimp only [W, M', pM, sharpCasesBoundPoly]; omega
  have hM' : maxBitBound m ≤ M' := Nat.le_trans hM hMM'
  have hMY : maxBitBound (consBounds Wy m) ≤ M' :=
    Nat.le_trans (maxBitBound_consBounds_le Wy m)
      (Nat.max_le.mpr ⟨Nat.le_trans (bitLen_le_self W) hW, hM'⟩)
  let pInner := (((pBody.add (substEquivPoly (substOne u) (sharpWitnessOraclePoly u) φ)).add
    (((PolyBound.const 2).mul (polEquivPoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ))))).add
      (formSizePoly (φ.subst (substOne u))))).add
    ((PolyBound.const 4).mul PolyBound.id)).add (PolyBound.const 160)
  let pCase := ((PolyBound.const 2).mul pInner).add (PolyBound.const 100)
  let fs := (List.range (W + 1)).map fun y =>
    QForm.imp
      (translateLePol false (consBounds Wy m) (consBitVec (bvConst Wy y) env)
        (.var 0) (bitLenTerm (t.rename Fin.succ)))
      (translateBussFormPol true (consBounds Wy m) (consBitVec (bvConst Wy y) env) φ)
  let allF := translateBussFormPol true m env (.allSharp t φ)
  let ΓL := allF :: Γ
  let dCases := g1StarB_sharp_witness_cases env hA hM u t pCase (Γ := ΓL) (Δ := Δ)
    (fun y hy {Γ'} hSub oY hGY => by
      have hylt : y < fs.length := by simp only [fs, List.length_map, List.length_range]; omega
      have hElem : fs[y]'hylt = QForm.imp
          (translateLePol false (consBounds Wy m) (consBitVec (bvConst Wy y) env)
            (.var 0) (bitLenTerm (t.rename Fin.succ)))
          (translateBussFormPol true (consBounds Wy m) (consBitVec (bvConst Wy y) env) φ) := by
        simp only [fs, List.getElem_map, List.getElem_range]
      let gNeg := translateLePol false (consBounds Wy m) (consBitVec (bvConst Wy y) env)
        (.var 0) (bitLenTerm (t.rename Fin.succ))
      let bY := translateBussFormPol true (consBounds Wy m) (consBitVec (bvConst Wy y) env) φ
      let dG := gStarB_absorbHeadL hGY
        (g1StarB_sigma0b_pol_equiv (.le (.var 0) (bitLenTerm (t.rename Fin.succ))) rfl
          (consBitVec (bvConst Wy y) env)
          (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy y) hA) hMY (Γ := Γ') (Δ := Δ)).1
      let dSubst := (g1StarB_translate_subst_equiv (substOne u) (sharpWitnessOraclePoly u) φ hφ
        (consBitVec (bvConst Wy y) env) env (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy y) hA)
        hA hMY hM' (Γ := Γ') (Δ := Δ) oY).2
      have hSubSig : IsSigmaQ 1 (translateBussFormPol true m env (φ.subst (substOne u))) = true :=
        (rank_translateBussFormPol _ m env (fun i => bitVecQFree_of_atom (hA i))).1
          ((isSigma1b_subst (substOne u) φ).trans hφ)
      have hSubSz : qSize (translateBussFormPol true m env (φ.subst (substOne u))) ≤
          (formSizePoly (φ.subst (substOne u))).eval M' := by
        have h1 := qSize_translateBussFormPol_le (φ.subst (substOne u)) true m env
          (fun i => bitVecQFree_of_atom (hA i))
        have hAt := envMaxQSize_of_atom m env hA
        have hm := Nat.mul_le_mul (PolyBound.eval_mono (formSizePoly (φ.subst (substOne u))) hM') hAt
        rw [Nat.mul_one] at hm; exact Nat.le_trans h1 hm
      let dBodyY := gStarB_cut_poly _ ((formSizePoly (φ.subst (substOne u))).eval M')
        hSubSig hSubSz dSubst
        ((dBody (fun _ h => List.mem_cons_of_mem _ (hSub _ (List.mem_cons_of_mem _ h)))).mono
          (polyCost_mono (pBody.eval_mono hMM') _ _))
      let dImp := gStarB_impL_poly gNeg bY dG dBodyY
      let dMem := gStarB_qConj_memL fs y hylt ((dImp.castHeadL' hElem.symm).mono (by rw [hElem]))
      let dFin := gStarB_absorbHeadL (hSub _ List.mem_cons_self) dMem
      refine dFin.mono (polyCost_mono ?_ Γ' Δ)
      have hLen : fs.length = W + 1 := by simp [fs]
      have h1 := PolyBound.le_eval_add pBody
        (substEquivPoly (substOne u) (sharpWitnessOraclePoly u) φ) M'
      have h2 := PolyBound.le_eval_add
        ((PolyBound.const 2).mul (polEquivPoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ)))))
        (formSizePoly (φ.subst (substOne u))) M'
      have h3 := PolyBound.le_eval_add
        (pBody.add (substEquivPoly (substOne u) (sharpWitnessOraclePoly u) φ))
        (((PolyBound.const 2).mul (polEquivPoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ))))).add
          (formSizePoly (φ.subst (substOne u)))) M'
      have h4 := PolyBound.le_eval_add
        ((pBody.add (substEquivPoly (substOne u) (sharpWitnessOraclePoly u) φ)).add
          (((PolyBound.const 2).mul (polEquivPoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ))))).add
            (formSizePoly (φ.subst (substOne u))))) ((PolyBound.const 4).mul PolyBound.id) M'
      have h5 := PolyBound.le_eval_add
        (((pBody.add (substEquivPoly (substOne u) (sharpWitnessOraclePoly u) φ)).add
          (((PolyBound.const 2).mul (polEquivPoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ))))).add
            (formSizePoly (φ.subst (substOne u))))).add ((PolyBound.const 4).mul PolyBound.id))
        (PolyBound.const 160) M'
      have h6 := PolyBound.le_eval_add ((PolyBound.const 2).mul pInner) (PolyBound.const 100) M'
      rw [PolyBound.eval_mul, PolyBound.eval_const] at h2
      rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id] at h4
      rw [PolyBound.eval_const] at h5
      rw [PolyBound.eval_mul, PolyBound.eval_const] at h6
      rw [hLen]; dsimp only [pCase, pInner, M', pM, W] at h1 h2 h3 h4 h5 h6 hW ⊢; omega)
  let dBoundW := gStarB_weakenL_poly allF dBound
  let dCut := gStarB_cut_poly (translateBussFormPol true m env (.le u (bitLenTerm t)))
    ((formSizePoly (.le u (bitLenTerm t))).eval M)
    (isSigmaQ1_translateBussFormPol_atom m env hA rfl)
    (qSize_translateBussFormPol_atom true m env hA hM (.le u (bitLenTerm t)))
    dBoundW dCases
  refine dCut.mono (polyCost_mono ?_ ΓL Δ)
  have h1 := PolyBound.le_eval_add pBound (sharpWitnessCasesPoly u t pCase) M
  have h2 := PolyBound.le_eval_add (pBound.add (sharpWitnessCasesPoly u t pCase))
    (formSizePoly (.le u (bitLenTerm t))) M
  have h3 := PolyBound.le_eval_add
    ((pBound.add (sharpWitnessCasesPoly u t pCase)).add (formSizePoly (.le u (bitLenTerm t))))
    (PolyBound.const 60) M
  rw [PolyBound.eval_const] at h3
  dsimp only [s12AllSharpLPoly, pCase, pInner] at h1 h2 h3 ⊢; omega

/-- Pure `Nat` helper combining `gStarCutChain_size` into a single `polyCost` bound. -/
private theorem polyCost_cutChain_combine {L S W Pb Ps Mf Pout : Nat}
    (hOut : Pb + Mf + 2 + W * (Ps + 2 * Mf + 5 * Mf + 12) + 10 ≤ Pout) :
    Pb * (L + 1 + Pb + 20) ^ 2 * (S + Mf + Pb + 20) +
      W * (Ps * (L + 2 + Ps + 20) ^ 2 * (S + 2 * Mf + Ps + 20) + 3 * S + 5 * Mf) ≤
      Pout * (L + Pout + 20) ^ 2 * (S + Pout + 20) := by
  have hBase : Pb * (L + 1 + Pb + 20) ^ 2 * (S + Mf + Pb + 20) ≤
      Pb * (L + Pout + 20) ^ 2 * (S + Pout + 20) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left Pb (Nat.pow_le_pow_left (by omega) 2)) (by omega)
  cases W with
  | zero =>
      simp only [Nat.zero_mul, Nat.add_zero]
      exact Nat.le_trans hBase (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  | succ W' =>
      have hW1 : Ps + 2 * Mf + 5 * Mf + 12 ≤ (W' + 1) * (Ps + 2 * Mf + 5 * Mf + 12) := by
        have hm := Nat.mul_le_mul_right (Ps + 2 * Mf + 5 * Mf + 12) (Nat.succ_pos W')
        rwa [Nat.one_mul] at hm
      have hPs : Ps * (L + 2 + Ps + 20) ^ 2 * (S + 2 * Mf + Ps + 20) ≤
          Ps * (L + Pout + 20) ^ 2 * (S + Pout + 20) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left Ps (Nat.pow_le_pow_left (by omega) 2)) (by omega)
      have hOneSq : 1 ≤ (L + Pout + 20) ^ 2 := one_le_sq_add20 (L + Pout)
      have hExtra : 3 * S + 5 * Mf ≤ (5 * Mf + 6) * (L + Pout + 20) ^ 2 * (S + Pout + 20) := by
        have h1 : 3 * S + 5 * Mf ≤ (5 * Mf + 6) * (S + Pout + 20) := by
          have h3S : 3 * S ≤ 6 * (S + Pout + 20) := by omega
          have h5M : 5 * Mf ≤ (5 * Mf) * (S + Pout + 20) :=
            Nat.le_mul_of_pos_right (5 * Mf) (by omega)
          rw [Nat.add_mul]; omega
        have h2 := Nat.mul_le_mul_right (S + Pout + 20)
          (Nat.mul_le_mul_left (5 * Mf + 6) hOneSq)
        rw [Nat.mul_one] at h2
        exact Nat.le_trans h1 h2
      have hStep : Ps * (L + 2 + Ps + 20) ^ 2 * (S + 2 * Mf + Ps + 20) + 3 * S + 5 * Mf ≤
          (Ps + 5 * Mf + 6) * (L + Pout + 20) ^ 2 * (S + Pout + 20) := by
        have hAdd : Ps * (L + Pout + 20) ^ 2 * (S + Pout + 20) +
            (5 * Mf + 6) * (L + Pout + 20) ^ 2 * (S + Pout + 20) =
            (Ps + 5 * Mf + 6) * (L + Pout + 20) ^ 2 * (S + Pout + 20) := by
          rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_assoc Ps (5 * Mf) 6]
        have hAssoc : Ps * (L + 2 + Ps + 20) ^ 2 * (S + 2 * Mf + Ps + 20) + 3 * S + 5 * Mf =
            Ps * (L + 2 + Ps + 20) ^ 2 * (S + 2 * Mf + Ps + 20) + (3 * S + 5 * Mf) :=
          Nat.add_assoc _ _ _
        rw [hAssoc]
        exact Nat.le_trans (Nat.add_le_add hPs hExtra) (Nat.le_of_eq hAdd)
      have hMul := Nat.mul_le_mul_left (W' + 1) hStep
      have hRe : (W' + 1) * ((Ps + 5 * Mf + 6) * (L + Pout + 20) ^ 2 * (S + Pout + 20)) =
          ((W' + 1) * (Ps + 5 * Mf + 6)) * (L + Pout + 20) ^ 2 * (S + Pout + 20) := by
        simp only [Nat.mul_assoc]
      rw [hRe] at hMul
      have hSum := Nat.add_le_add hBase hMul
      have hComb : Pb * (L + Pout + 20) ^ 2 * (S + Pout + 20) +
          ((W' + 1) * (Ps + 5 * Mf + 6)) * (L + Pout + 20) ^ 2 * (S + Pout + 20) =
          (Pb + (W' + 1) * (Ps + 5 * Mf + 6)) * (L + Pout + 20) ^ 2 * (S + Pout + 20) := by
        rw [← Nat.add_mul, ← Nat.add_mul]
      rw [hComb] at hSum
      have hWle : (W' + 1) * (Ps + 5 * Mf + 6) ≤ (W' + 1) * (Ps + 2 * Mf + 5 * Mf + 12) :=
        Nat.mul_le_mul_left (W' + 1) (by omega)
      exact Nat.le_trans hSum
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

/-- Polynomial envelope for the `S¹₂` `Σ^b_1-PIND` rule (`Γ ⊢ φ[t] :: Δ`). -/
def s12PindPoly {ctx : Nat} (φ : BussForm (ctx + 1)) (t : PV1Term false ctx)
    (pBase pStep : PolyBound) : PolyBound :=
  let pM := PolyBound.id.add (termBitPoly t)
  let pO0 := ((((PolyBound.const 35).mul PolyBound.id).add (PolyBound.const 40)).add
    ((PolyBound.const 16).mul PolyBound.id)).add (PolyBound.const 64)
  let pOHalf := ((((PolyBound.const 20).mul PolyBound.id).add (PolyBound.const 80)).add
    ((PolyBound.const 16).mul PolyBound.id)).add (PolyBound.const 64)
  let pOT := ((termCongrPoly t).add ((PolyBound.const 16).mul PolyBound.id)).add (PolyBound.const 64)
  let pB0 := ((pBase.add (substEquivPoly (substOne zeroTerm) pO0 φ)).add
    (formSizePoly (φ.subst (substOne zeroTerm)))).add (PolyBound.const 40)
  let pS0 := ((pStep.add (substEquivPoly (substZeroInPlace (halfTerm (.var 0))) pOHalf φ)).add
    (formSizePoly (φ.subst (substZeroInPlace (halfTerm (.var 0)))))).add (PolyBound.const 40)
  let pChain := ((pB0.add (PolyBound.id.mul
    ((pS0.add ((PolyBound.const 8).mul (formSizePoly φ))).add (PolyBound.const 20)))).add
    (formSizePoly φ)).add (PolyBound.const 80)
  let pFin := ((pChain.add (substEquivPoly (substOne t) pOT φ)).add (formSizePoly φ)).add
    (PolyBound.const 60)
  let pAll := (pFin.comp pM).add ((PolyBound.const 40).mul (atomDualPoly t t))
  pAll.add (PolyBound.const 120)

/-- `S¹₂` `Σ^b_1-PIND` rule compiler in `G_1^*`:
compiles `t` into a `W`-bit wire vector `rT`, defines the `W + 1` prefix bit-vectors
`uSeq k` (`uSeq 0 = 0`, `half(uSeq (k + 1)) = uSeq k`, `uSeq W = rT`), derives
`Φ k ⊢ Φ (k + 1)` directly from the `PIND` step premise + `g1StarB_translate_subst_equiv`,
and chains `k = 0 .. W` via `QuantifiedFregeGEquiv.gStarCutChain`. -/
def g1StarB_s12_pind {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (φ : BussForm (ctx + 1)) (hφ : IsSigma1b φ = true)
    (t : PV1Term false ctx) (Γ Δ : List (BussForm ctx))
    (pBase pStep : PolyBound)
    (dBase : GStarBounded 1 (translateSeqPol true m env Γ)
      (translateSeqPol true m env (φ.subst (substOne zeroTerm) :: Δ))
      (polyCost (pBase.eval M) (translateSeqPol true m env Γ)
        (translateSeqPol true m env (φ.subst (substOne zeroTerm) :: Δ))))
    (dStep : ∀ {W : Nat} (u : BitVecQ W), BitVecAtom u →
      ∀ {M' : Nat}, maxBitBound (consBounds W m) ≤ M' →
        GStarBounded 1
          (translateSeqPol true (consBounds W m) (consBitVec u env)
            (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ)))
          (translateSeqPol true (consBounds W m) (consBitVec u env)
            (φ :: Δ.map (·.rename Fin.succ)))
          (polyCost (pStep.eval M')
            (translateSeqPol true (consBounds W m) (consBitVec u env)
              (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ)))
            (translateSeqPol true (consBounds W m) (consBitVec u env)
              (φ :: Δ.map (·.rename Fin.succ))))) :
    GStarBounded 1 (translateSeqPol true m env Γ)
      (translateSeqPol true m env (φ.subst (substOne t) :: Δ))
      (polyCost ((s12PindPoly φ t pBase pStep).eval M)
        (translateSeqPol true m env Γ)
        (translateSeqPol true m env (φ.subst (substOne t) :: Δ))) := by
  let rT := compileTerm QCircuit.empty m env t
  have hSpT := compileTerm_spec (fun _ => false) m env (fun i => bitVecQFree_of_atom (hA i))
    t QCircuit.empty
  let W := termWidth m t
  let pM := PolyBound.id.add (termBitPoly t)
  let M' := pM.eval M
  have hMM' : M ≤ M' := by
    have h1 := PolyBound.le_eval_add PolyBound.id (termBitPoly t) M
    rw [PolyBound.eval_id] at h1; dsimp only [M', pM]; omega
  have hW : W ≤ M' := by
    have h1 := PolyBound.le_eval_add PolyBound.id (termBitPoly t) M
    have h2 := Nat.le_trans (termWidth_le_poly m t) ((termBitPoly t).eval_mono hM)
    dsimp only [W, M', pM]; omega
  have hM' : maxBitBound m ≤ M' := Nat.le_trans hM hMM'
  have hMW : maxBitBound (consBounds W m) ≤ M' :=
    Nat.le_trans (maxBitBound_consBounds_le W m) (Nat.max_le.mpr ⟨hW, hM'⟩)
  let Γ' := translateSeqPol true m env Γ
  let Δ' := translateSeqPol true m env Δ
  let ΔR := translateBussFormPol true m env (φ.subst (substOne t)) :: Δ'
  let bT := freshBase rT.circuit Γ' ΔR
  let Γ1 := circuitDefList rT.circuit bT ++ Γ'
  have s01 : ∀ a ∈ Γ', a ∈ Γ1 := fun _ h => List.mem_append_right _ h
  have hDefT : ∀ ψ ∈ circuitDefList rT.circuit bT, ψ ∈ Γ1 := fun _ h => List.mem_append_left _ h
  let uSeq : Nat → BitVecQ W := fun k j =>
    if h : j.val + (W - k) < W then .fvar (bT + rT.wires ⟨j.val + (W - k), h⟩) else .bot
  have huSeq : ∀ k, BitVecAtom (uSeq k) := fun k j => by
    dsimp only [uSeq]; split
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  let Φ : Nat → QForm := fun k =>
    translateBussFormPol true (consBounds W m) (consBitVec (uSeq k) env) φ
  have hΦSig : ∀ k ≤ W, IsSigmaQ 1 (Φ k) = true := fun k _ =>
    (rank_translateBussFormPol φ (consBounds W m) (consBitVec (uSeq k) env)
      (fun i => bitVecQFree_of_atom (bitVecAtom_consBitVec (huSeq k) hA i))).1 hφ
  have hΦSz : ∀ k ≤ W, qSize (Φ k) ≤ (formSizePoly φ).eval M' := fun k _ => by
    have h1 := qSize_translateBussFormPol_le φ true (consBounds W m) (consBitVec (uSeq k) env)
      (fun i => bitVecQFree_of_atom (bitVecAtom_consBitVec (huSeq k) hA i))
    have hAt := envMaxQSize_of_atom (consBounds W m) (consBitVec (uSeq k) env)
      (bitVecAtom_consBitVec (huSeq k) hA)
    have hm := Nat.mul_le_mul (PolyBound.eval_mono (formSizePoly φ) hMW) hAt
    rw [Nat.mul_one] at hm; exact Nat.le_trans h1 hm
  let pO0 := ((((PolyBound.const 35).mul PolyBound.id).add (PolyBound.const 40)).add
    ((PolyBound.const 16).mul PolyBound.id)).add (PolyBound.const 64)
  let pOHalf := ((((PolyBound.const 20).mul PolyBound.id).add (PolyBound.const 80)).add
    ((PolyBound.const 16).mul PolyBound.id)).add (PolyBound.const 64)
  let pOT := ((termCongrPoly t).add ((PolyBound.const 16).mul PolyBound.id)).add (PolyBound.const 64)
  let pB0 := ((pBase.add (substEquivPoly (substOne zeroTerm) pO0 φ)).add
    (formSizePoly (φ.subst (substOne zeroTerm)))).add (PolyBound.const 40)
  let pS0 := ((pStep.add (substEquivPoly (substZeroInPlace (halfTerm (.var 0))) pOHalf φ)).add
    (formSizePoly (φ.subst (substZeroInPlace (halfTerm (.var 0)))))).add (PolyBound.const 40)
  -- 1. Base (`Γ1 ⊢ Φ 0 :: Δ'`): `uSeq 0 = fun _ => .bot`, matching `zeroTerm` (width `0`).
  let o0 : SubstOracle (substOne zeroTerm) pO0 (consBounds W m) (consBitVec (uSeq 0) env) m env M' Γ1 :=
    SubstOracle.ofSubstOne hA hM'
      (p₀ := ((PolyBound.const 35).mul PolyBound.id).add (PolyBound.const 40))
      (v₀ := uSeq 0) (u := zeroTerm)
      (fun {c' cTot b'} _ex' {Γ'' Δ''} B'' _hS _hD' dB => by
        let wZ := circuitBitVec b' (compileTerm c' m env zeroTerm).wires
        have hwZ : BitVecAtom wZ := bitVecAtom_circuitBitVec b' _
        have hW0 : termWidth m (zeroTerm (ctx := ctx)) = 0 := rfl
        let dAcc := g0StarBAccumCuts (Γ := Γ'') (Δ := Δ'')
          (bvBitEq wZ (uSeq 0)) (isQFree_bvBitEq hwZ (huSeq 0))
          20 7 B'' (Nat.max (termWidth m zeroTerm) W)
          (fun j _ => Nat.le_of_eq (qSize_bvBitEq hwZ (huSeq 0) j))
          (fun j _ => by
            have hEq : bvBitEq wZ (uSeq 0) j = qIff .bot .bot := by
              dsimp only [bvBitEq, bitAt, wZ, uSeq]
              have h0 : ¬ j < termWidth m (zeroTerm (ctx := ctx)) := by rw [hW0]; omega
              simp only [h0, ↓reduceDIte]
              split
              · rename_i hj
                have hno : ¬ j + (W - 0) < W := by omega
                simp only [hno, ↓reduceDIte]
              · rfl
            rw [hEq]; exact gStarB_qIff_bot_bot (accumList (bvBitEq wZ (uSeq 0)) j ++ Γ'') Δ'') dB
        refine dAcc.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ'' Δ'') B'')
        have h1 := PolyBound.le_eval_add ((PolyBound.const 35).mul PolyBound.id) (PolyBound.const 40) M'
        rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id, PolyBound.eval_const] at h1
        have h0W : Nat.max 0 W = W := Nat.zero_max W
        rw [hW0, h0W]; omega)
  let dBaseW : GStarBounded 1 Γ1
      (translateBussFormPol true m env (φ.subst (substOne zeroTerm)) :: Δ')
      (polyCost (pBase.eval M' + 32) Γ1
        (translateBussFormPol true m env (φ.subst (substOne zeroTerm)) :: Δ')) := by
    have hL : ∀ a ∈ Γ', a ∈ Γ1 := s01
    have hR : ∀ b ∈ translateBussFormPol true m env (φ.subst (substOne zeroTerm)) :: Δ',
        b ∈ translateBussFormPol true m env (φ.subst (substOne zeroTerm)) :: Δ' := fun _ h => h
    have hLen : Γ'.length + (translateBussFormPol true m env (φ.subst (substOne zeroTerm)) :: Δ').length ≤
        Γ1.length + (translateBussFormPol true m env (φ.subst (substOne zeroTerm)) :: Δ').length + 0 := by
      simp only [Γ1, List.length_append, List.length_cons]; omega
    have hSz : seqSize Γ' (translateBussFormPol true m env (φ.subst (substOne zeroTerm)) :: Δ') ≤
        seqSize Γ1 (translateBussFormPol true m env (φ.subst (substOne zeroTerm)) :: Δ') + 0 := by
      simp only [Γ1, seqSize, qListSize, qListSize_append]; omega
    let dSub := dBase.subsetPoly (K := 0) (Q := 0) hL hR hLen hSz
    refine dSub.mono ?_
    have hP0 : polyCost (pBase.eval M) Γ'
        (translateBussFormPol true m env (φ.subst (substOne zeroTerm)) :: Δ') ≤
        polyCost (pBase.eval M') Γ1
          (translateBussFormPol true m env (φ.subst (substOne zeroTerm)) :: Δ') := by
      have hBM := pBase.eval_mono hMM'
      dsimp only [polyCost]
      exact Nat.mul_le_mul
        (Nat.mul_le_mul hBM (Nat.pow_le_pow_left (by omega) 2)) (by omega)
    have hSum := polyCost_add_self (P₁ := pBase.eval M') (P₂ := 32 + 0 + 0) Γ1
      (translateBussFormPol true m env (φ.subst (substOne zeroTerm)) :: Δ')
    exact Nat.le_trans (Nat.add_le_add_right hP0 _) (Nat.le_trans hSum (polyCost_mono (by omega) _ _))
  have hSub0Sig : IsSigmaQ 1 (translateBussFormPol true m env (φ.subst (substOne zeroTerm))) = true :=
    (rank_translateBussFormPol _ m env (fun i => bitVecQFree_of_atom (hA i))).1
      ((isSigma1b_subst (substOne zeroTerm) φ).trans hφ)
  have hSub0Sz : qSize (translateBussFormPol true m env (φ.subst (substOne zeroTerm))) ≤
      (formSizePoly (φ.subst (substOne zeroTerm))).eval M' := by
    have h1 := qSize_translateBussFormPol_le (φ.subst (substOne zeroTerm)) true m env
      (fun i => bitVecQFree_of_atom (hA i))
    have hAt := envMaxQSize_of_atom m env hA
    have hm := Nat.mul_le_mul
      (PolyBound.eval_mono (formSizePoly (φ.subst (substOne zeroTerm))) hM') hAt
    rw [Nat.mul_one] at hm; exact Nat.le_trans h1 hm
  let dBasePhi : GStarBounded 1 Γ1 (Φ 0 :: Δ') (polyCost (pB0.eval M') Γ1 (Φ 0 :: Δ')) := by
    let dCut := gStarB_cut_poly _ ((formSizePoly (φ.subst (substOne zeroTerm))).eval M')
      hSub0Sig hSub0Sz
      (gStarB_exchangeR0 _ _ (gStarB_weakenR_poly (Φ 0) dBaseW))
      (g1StarB_translate_subst_equiv (substOne zeroTerm) pO0 φ hφ
        (consBitVec (uSeq 0) env) env (bitVecAtom_consBitVec (huSeq 0) hA) hA hMW hM'
        (Γ := Γ1) (Δ := Δ') o0).1
    refine dCut.mono (polyCost_mono ?_ Γ1 (Φ 0 :: Δ'))
    have h1 := PolyBound.le_eval_add pBase (substEquivPoly (substOne zeroTerm) pO0 φ) M'
    have h2 := PolyBound.le_eval_add (pBase.add (substEquivPoly (substOne zeroTerm) pO0 φ))
      (formSizePoly (φ.subst (substOne zeroTerm))) M'
    have h3 := PolyBound.le_eval_add
      ((pBase.add (substEquivPoly (substOne zeroTerm) pO0 φ)).add
        (formSizePoly (φ.subst (substOne zeroTerm)))) (PolyBound.const 40) M'
    rw [PolyBound.eval_const] at h3
    dsimp only [pB0] at h3 ⊢; omega
  -- 2. Step (`Φ k :: Γ1 ⊢ Φ (k + 1) :: Δ'` for `k < W`): `half(uSeq (k + 1))` matches `uSeq k`!
  let dStepPhi : ∀ (k : Nat) (_hk : k < W),
      GStarBounded 1 (Φ k :: Γ1) (Φ (k + 1) :: Δ')
        (polyCost (pS0.eval M') (Φ k :: Γ1) (Φ (k + 1) :: Δ')) := fun k hk => by
    let envK1 := consBitVec (uSeq (k + 1)) env
    have hQFK1 : ∀ i, BitVecQFree (envK1 i) := fun i =>
      bitVecQFree_of_atom (bitVecAtom_consBitVec (huSeq (k + 1)) hA i)
    have hEqΓ : translateSeqPol true (consBounds W m) envK1 (Γ.map (·.rename Fin.succ)) = Γ' :=
      translateSeqPol_map_rename Fin.succ true (consBounds W m) envK1 hQFK1 Γ
    have hEqΔ : translateSeqPol true (consBounds W m) envK1 (Δ.map (·.rename Fin.succ)) = Δ' :=
      translateSeqPol_map_rename Fin.succ true (consBounds W m) envK1 hQFK1 Δ
    let hForm := translateBussFormPol true (consBounds W m) envK1
      (φ.subst (substZeroInPlace (halfTerm (.var 0))))
    have hL : translateSeqPol true (consBounds W m) envK1
        (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ)) = hForm :: Γ' := by
      simp only [translateSeqPol, List.map_cons, hForm]; exact congrArg (_ :: ·) hEqΓ
    have hR : translateSeqPol true (consBounds W m) envK1
        (φ :: Δ.map (·.rename Fin.succ)) = Φ (k + 1) :: Δ' := by
      simp only [translateSeqPol, List.map_cons, Φ, envK1]; exact congrArg (_ :: ·) hEqΔ
    let dPrem0 := ((dStep (uSeq (k + 1)) (huSeq (k + 1)) hMW).castL hL |>.castR hR).mono
      (by rw [hL, hR])
    let dPrem1 : GStarBounded 1 (hForm :: Φ k :: Γ1) (Φ (k + 1) :: Δ')
        (polyCost (pStep.eval M' + 32) (hForm :: Φ k :: Γ1) (Φ (k + 1) :: Δ')) := by
      have hSubL : ∀ a ∈ hForm :: Γ', a ∈ hForm :: Φ k :: Γ1 := fun a ha => by
        rcases List.mem_cons.mp ha with rfl | h'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (s01 _ h'))
      have hLen : (hForm :: Γ').length + (Φ (k + 1) :: Δ').length ≤
          (hForm :: Φ k :: Γ1).length + (Φ (k + 1) :: Δ').length + 0 := by
        simp only [Γ1, List.length_cons, List.length_append]; omega
      have hSz : seqSize (hForm :: Γ') (Φ (k + 1) :: Δ') ≤
          seqSize (hForm :: Φ k :: Γ1) (Φ (k + 1) :: Δ') + 0 := by
        simp only [Γ1, seqSize, qListSize, qListSize_append]; omega
      let dSub := dPrem0.subsetPoly (K := 0) (Q := 0) hSubL (fun _ h => h) hLen hSz
      refine dSub.mono ?_
      have hP0 : polyCost (pStep.eval M') (hForm :: Γ') (Φ (k + 1) :: Δ') ≤
          polyCost (pStep.eval M') (hForm :: Φ k :: Γ1) (Φ (k + 1) :: Δ') := by
        dsimp only [polyCost]
        exact Nat.mul_le_mul
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) (by omega)
      have hSum := polyCost_add_self (P₁ := pStep.eval M') (P₂ := 32 + 0 + 0)
        (hForm :: Φ k :: Γ1) (Φ (k + 1) :: Δ')
      exact Nat.le_trans (Nat.add_le_add_right hP0 _)
        (Nat.le_trans hSum (polyCost_mono (by omega) _ _))
    -- Construct `oHalf : SubstOracle (substZeroInPlace (halfTerm (.var 0)))` matching `uSeq k`!
    let oHalf : SubstOracle (substZeroInPlace (halfTerm (.var 0))) pOHalf
        (consBounds W m) (consBitVec (uSeq k) env) (consBounds W m) envK1 M' Γ1 :=
      SubstOracle.ofZeroInPlace hA hM'
        (p₀ := ((PolyBound.const 20).mul PolyBound.id).add (PolyBound.const 80))
        (u := halfTerm (.var 0)) (v₁ := uSeq k) (v₂ := uSeq (k + 1))
        (fun {c' cTot b'} ex' {Γ'' Δ''} B'' _hS hD' dB => by
          let rH := compileTerm c' (consBounds W m) envK1 (halfTerm (.var 0))
          let wH := circuitBitVec b' rH.wires
          have hwH : BitVecAtom wH := bitVecAtom_circuitBitVec b' _
          have hWH : termWidth (consBounds W m) (halfTerm (.var 0)) = W := rfl
          let rIn := addInputVec c' (uSeq (k + 1))
          let rZ := addConstFalse rIn.circuit
          have eRZ : rZ.circuit.Extends cTot := ex'
          have eRIn : rIn.circuit.Extends cTot :=
            rIn.circuit.extends_trans (rIn.circuit.extends_of_logicExtends rZ.ext) eRZ
          have hMemIn := mem_bvBitEq_addInputVec (uSeq (k + 1)) eRIn hD'
          have hMemZ : qIff (.fvar (b' + rZ.wire)) .bot ∈ Γ'' := mem_addConstFalse eRZ hD'
          have hSubC : ∀ a ∈ bvEqList wH (uSeq k) ++ Γ'', a ∈ Γ'' := fun a ha => by
            rcases List.mem_append.mp ha with h1 | h2
            · dsimp only [bvEqList, bvEqListN] at h1
              rcases mem_accumList_inv h1 with ⟨j, hj, rfl⟩
              have hMaxW : W.max W = W := Nat.max_self W
              have hjW : j < W := by rw [hWH, hMaxW] at hj; exact hj
              have hWires : rH.wires = shiftRightWires 1 rIn.wires rZ.wire := rfl
              have hEqBit : bvBitEq wH (uSeq k) j =
                  if h1 : j + 1 < W then bvBitEq (circuitBitVec b' rIn.wires) (uSeq (k + 1)) (j + 1)
                  else qIff (.fvar (b' + rZ.wire)) .bot := by
                dsimp only [bvBitEq, bitAt, wH, circuitBitVec]
                simp only [hWH, hjW, ↓reduceDIte]
                rw [hWires]
                dsimp only [shiftRightWires]
                by_cases h1 : j + 1 < W
                · simp only [h1, ↓reduceDIte]
                  have hIdx : j + 1 + (W - (k + 1)) = j + (W - k) := by omega
                  have huEq : uSeq (k + 1) ⟨j + 1, h1⟩ = uSeq k ⟨j, hjW⟩ := by
                    dsimp only [uSeq]; simp only [hIdx]
                  rw [huEq]
                · simp only [h1, ↓reduceDIte]
                  have hNo : ¬ j + (W - k) < W := by omega
                  have huBot : uSeq k ⟨j, hjW⟩ = .bot := by dsimp only [uSeq]; simp only [hNo, ↓reduceDIte]
                  rw [huBot]
              rw [hEqBit]
              split
              · rename_i h1
                exact hMemIn (j + 1) (by rw [hMaxW]; exact h1)
              · exact hMemZ
            · exact h2
          exact (dB.subsetPoly (K := W) (Q := 7 * W) hSubC (fun _ h => h)
            (by
              have hMaxW : W.max W = W := Nat.max_self W
              simp only [List.length_append, bvEqList, bvEqListN, accumList_length, hWH, hMaxW]
              omega)
            (by
              have hMaxW : W.max W = W := Nat.max_self W
              have hq := qListSize_accumList_le (bvBitEq wH (uSeq k)) 7 W
                (fun j _ => Nat.le_of_eq (qSize_bvBitEq hwH (huSeq k) j))
              simp only [seqSize, qListSize_append, bvEqList, bvEqListN, hWH, hMaxW]
              rw [Nat.mul_comm] at hq; omega)).mono
            (Nat.add_le_add_left (polyCost_mono (by
              have h1 := PolyBound.le_eval_add ((PolyBound.const 20).mul PolyBound.id) (PolyBound.const 80) M'
              rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id, PolyBound.eval_const] at h1
              omega) Γ'' Δ'') B''))
    let dEq := (g1StarB_translate_subst_equiv (substZeroInPlace (halfTerm (.var 0))) pOHalf φ hφ
      (consBitVec (uSeq k) env) envK1 (bitVecAtom_consBitVec (huSeq k) hA)
      (bitVecAtom_consBitVec (huSeq (k + 1)) hA) hMW hMW
      (Γ := Γ1) (Δ := Φ (k + 1) :: Δ') oHalf).2
    have hHSig : IsSigmaQ 1 hForm = true :=
      (rank_translateBussFormPol _ (consBounds W m) envK1 hQFK1).1
        ((isSigma1b_subst (substZeroInPlace (halfTerm (.var 0))) φ).trans hφ)
    have hHSz : qSize hForm ≤ (formSizePoly (φ.subst (substZeroInPlace (halfTerm (.var 0))))).eval M' := by
      have h1 := qSize_translateBussFormPol_le (φ.subst (substZeroInPlace (halfTerm (.var 0))))
        true (consBounds W m) envK1 hQFK1
      have hAt := envMaxQSize_of_atom (consBounds W m) envK1 (bitVecAtom_consBitVec (huSeq (k + 1)) hA)
      have hm := Nat.mul_le_mul
        (PolyBound.eval_mono (formSizePoly (φ.subst (substZeroInPlace (halfTerm (.var 0))))) hMW) hAt
      rw [Nat.mul_one] at hm; exact Nat.le_trans h1 hm
    let dCut := gStarB_cut_poly hForm _ hHSig hHSz dEq dPrem1
    refine dCut.mono (polyCost_mono ?_ (Φ k :: Γ1) (Φ (k + 1) :: Δ'))
    have h1 := PolyBound.le_eval_add pStep
      (substEquivPoly (substZeroInPlace (halfTerm (.var 0))) pOHalf φ) M'
    have h2 := PolyBound.le_eval_add
      (pStep.add (substEquivPoly (substZeroInPlace (halfTerm (.var 0))) pOHalf φ))
      (formSizePoly (φ.subst (substZeroInPlace (halfTerm (.var 0))))) M'
    have h3 := PolyBound.le_eval_add
      ((pStep.add (substEquivPoly (substZeroInPlace (halfTerm (.var 0))) pOHalf φ)).add
        (formSizePoly (φ.subst (substZeroInPlace (halfTerm (.var 0)))))) (PolyBound.const 40) M'
    rw [PolyBound.eval_const] at h3
    dsimp only [pS0] at h3 ⊢; omega
  -- 3. Chain `k = 0 .. W` via `QuantifiedFregeGEquiv.gStarCutChain` -> `Γ1 ⊢ Φ W :: Δ'`!
  let pChain := ((pB0.add (PolyBound.id.mul
    ((pS0.add ((PolyBound.const 8).mul (formSizePoly φ))).add (PolyBound.const 20)))).add
    (formSizePoly φ)).add (PolyBound.const 80)
  let dChain : GStarBounded 1 Γ1 (Φ W :: Δ') (polyCost (pChain.eval M') Γ1 (Φ W :: Δ')) := by
    let pr := QuantifiedFregeG.gStarCutChain Φ W hΦSig dBasePhi.proof (fun k hk => (dStepPhi k hk).proof)
    refine ⟨pr, ?_⟩
    let Mf := (formSizePoly φ).eval M'
    have hStepB : ∀ k (hk : k < W),
        gStarSize (dStepPhi k hk).proof ≤
          (pS0.eval M') * (Γ1.length + Δ'.length + 2 + pS0.eval M' + 20) ^ 2 *
            (seqSize Γ1 Δ' + 2 * Mf + pS0.eval M' + 20) := fun k hk => by
      refine Nat.le_trans (dStepPhi k hk).size_le ?_
      dsimp only [polyCost]
      have hSk := hΦSz k (Nat.le_of_lt hk)
      have hSk1 := hΦSz (k + 1) hk
      have hLen : (Φ k :: Γ1).length + (Φ (k + 1) :: Δ').length = Γ1.length + Δ'.length + 2 := by
        simp only [List.length_cons]; omega
      have hSeq : seqSize (Φ k :: Γ1) (Φ (k + 1) :: Δ') ≤ seqSize Γ1 Δ' + 2 * Mf := by
        simp only [seqSize, qListSize]; omega
      rw [hLen]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_refl _)) (by omega)
    have hBaseB : gStarSize dBasePhi.proof ≤
        (pB0.eval M') * (Γ1.length + Δ'.length + 1 + pB0.eval M' + 20) ^ 2 *
          (seqSize Γ1 Δ' + Mf + pB0.eval M' + 20) := by
      refine Nat.le_trans dBasePhi.size_le ?_
      dsimp only [polyCost]
      have hS0 := hΦSz 0 (Nat.zero_le W)
      have hLen : Γ1.length + (Φ 0 :: Δ').length = Γ1.length + Δ'.length + 1 := by
        simp only [List.length_cons]; omega
      have hSeq : seqSize Γ1 (Φ 0 :: Δ') ≤ seqSize Γ1 Δ' + Mf := by
        simp only [seqSize, qListSize]; omega
      rw [hLen]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_refl _)) (by omega)
    have hSz := QuantifiedFregeG.gStarCutChain_size Φ W
      ((pS0.eval M') * (Γ1.length + Δ'.length + 2 + pS0.eval M' + 20) ^ 2 *
        (seqSize Γ1 Δ' + 2 * Mf + pS0.eval M' + 20)) Mf hΦSig hΦSz
      dBasePhi.proof (fun k hk => (dStepPhi k hk).proof) hStepB
    have hPChain : pB0.eval M' + Mf + 2 + W * (pS0.eval M' + 2 * Mf + 5 * Mf + 12) + 10 ≤
        pChain.eval M' := by
      have ha1 := PolyBound.le_eval_add pS0 ((PolyBound.const 8).mul (formSizePoly φ)) M'
      have ha2 := PolyBound.le_eval_add (pS0.add ((PolyBound.const 8).mul (formSizePoly φ)))
        (PolyBound.const 20) M'
      have ha3 := PolyBound.le_eval_add pB0
        (PolyBound.id.mul ((pS0.add ((PolyBound.const 8).mul (formSizePoly φ))).add
          (PolyBound.const 20))) M'
      have ha4 := PolyBound.le_eval_add
        (pB0.add (PolyBound.id.mul ((pS0.add ((PolyBound.const 8).mul (formSizePoly φ))).add
          (PolyBound.const 20)))) (formSizePoly φ) M'
      have ha5 := PolyBound.le_eval_add
        ((pB0.add (PolyBound.id.mul ((pS0.add ((PolyBound.const 8).mul (formSizePoly φ))).add
          (PolyBound.const 20)))).add (formSizePoly φ)) (PolyBound.const 80) M'
      rw [PolyBound.eval_mul, PolyBound.eval_const] at ha1
      rw [PolyBound.eval_const] at ha2
      rw [PolyBound.eval_mul, PolyBound.eval_id] at ha3
      rw [PolyBound.eval_const] at ha5
      have hProd := Nat.mul_le_mul (by omega : W ≤ M' + 1)
        (by dsimp only [Mf]; omega : pS0.eval M' + 2 * Mf + 5 * Mf + 12 ≤
          ((pS0.add ((PolyBound.const 8).mul (formSizePoly φ))).add (PolyBound.const 20)).eval M')
      dsimp only [pChain, Mf] at ha4 ha5 hProd ⊢; omega
    have hComb := polyCost_cutChain_combine (L := Γ1.length + Δ'.length) (S := seqSize Γ1 Δ') hPChain
    exact Nat.le_trans hSz
      (Nat.le_trans (Nat.add_le_add_right hBaseB _)
        (Nat.le_trans hComb (polyCost_mono_consR _ Γ1 Δ' (Φ W))))
  -- 4. Finalize (`Φ W → φ[t]`): `uSeq W = circuitBitVec bT rT.wires`!
  have hSeqW : uSeq W = circuitBitVec bT rT.wires := by
    funext j
    dsimp only [uSeq, circuitBitVec]
    have h0 : j.val + (W - W) < W := by simp only [Nat.sub_self, Nat.add_zero]; exact j.isLt
    simp only [h0, ↓reduceDIte]
    have hFin : (⟨j.val + (W - W), h0⟩ : Fin W) = j :=
      Fin.ext (by simp only [Nat.sub_self, Nat.add_zero])
    rw [hFin]
  let oT : SubstOracle (substOne t) pOT (consBounds W m) (consBitVec (uSeq W) env) m env M' Γ1 :=
    SubstOracle.ofSubstOne hA hM' (p₀ := termCongrPoly t) (v₀ := uSeq W) (u := t)
      (fun {c' cTot b'} ex' {_ _} B' hS hD' dB => by
        rw [hSeqW] at dB
        exact g0StarB_compileTerm_sameEnv_congr t env hA M' hM' ex' ⟨[], rfl⟩ B' hD'
          (fun _ h => hS _ (hDefT _ h)) dB)
  let dToT := (g1StarB_translate_subst_equiv (substOne t) pOT φ hφ
    (consBitVec (uSeq W) env) env (bitVecAtom_consBitVec (huSeq W) hA) hA hMW hM'
    (Γ := Γ1) (Δ := Δ') oT).2
  let pFin := ((pChain.add (substEquivPoly (substOne t) pOT φ)).add (formSizePoly φ)).add
    (PolyBound.const 60)
  let dFin : GStarBounded 1 Γ1 ΔR (polyCost (pFin.eval M') Γ1 ΔR) := by
    let dCut := gStarB_cut_poly (Φ W) ((formSizePoly φ).eval M')
      (hΦSig W (Nat.le_refl W)) (hΦSz W (Nat.le_refl W))
      (gStarB_exchangeR0 _ _ (gStarB_weakenR_poly _ dChain)) dToT
    refine dCut.mono (polyCost_mono ?_ Γ1 ΔR)
    have h1 := PolyBound.le_eval_add pChain (substEquivPoly (substOne t) pOT φ) M'
    have h2 := PolyBound.le_eval_add (pChain.add (substEquivPoly (substOne t) pOT φ))
      (formSizePoly φ) M'
    have h3 := PolyBound.le_eval_add
      ((pChain.add (substEquivPoly (substOne t) pOT φ)).add (formSizePoly φ))
      (PolyBound.const 60) M'
    rw [PolyBound.eval_const] at h3
    dsimp only [pFin] at h3 ⊢; omega
  -- 5. Close `circuitDefList rT.circuit bT` via `g1StarB_elimCircuitDef_auto`!
  let dElim := g1StarB_elimCircuitDef_auto rT.circuit Γ' ΔR (polyCost (pFin.eval M') Γ1 ΔR)
    (hSpT.2.2.1 rfl) dFin
  have hMlT : rT.circuit.maxLeafSize ≤ 1 := by
    have h := hSpT.2.2.2.2
    have h0 : QCircuit.empty.maxLeafSize = 1 := rfl
    rw [h0] at h
    exact Nat.le_trans h (Nat.max_le.mpr ⟨Nat.le_refl 1, envMaxQSize_of_atom m env hA⟩)
  have hPackT : circuitPackBudget rT.circuit + rT.circuit.size ≤ 2 * (atomDualPoly t t).eval M :=
    circuitPack_plus_size_le rT.circuit (atomCircuitPoly t t) M
      (Nat.le_trans (Nat.le_trans hSpT.1 (by change 0 + _ ≤ _; omega))
        (Nat.le_trans (PolyBound.eval_mono _ hM) (eval_termSizePoly_le_atomCircuitPoly t M))) hMlT
  refine dElim.mono ?_
  have hP1 : polyCost (pFin.eval M') Γ1 ΔR ≤ polyCost (pFin.eval M' + 11 * rT.circuit.size + 10) Γ' ΔR := by
    have hLen : Γ1.length + ΔR.length ≤ Γ'.length + ΔR.length + rT.circuit.size := by
      simp only [Γ1, List.length_append, circuitDefList_length]; omega
    have hSeq : seqSize Γ1 ΔR ≤ seqSize Γ' ΔR + 11 * rT.circuit.size := by
      have hDefSz := qListSize_circuitDefList_le rT.circuit bT hMlT
      simp only [Γ1, seqSize, qListSize_append]; omega
    dsimp only [polyCost]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)) (by omega)
  have hSum := polyCost_add_self (P₁ := pFin.eval M' + 11 * rT.circuit.size + 10)
    (P₂ := circuitPackBudget rT.circuit) Γ' ΔR
  refine Nat.le_trans (Nat.add_le_add_right hP1 _) (Nat.le_trans hSum (polyCost_mono ?_ Γ' ΔR))
  have hComp := PolyBound.le_eval_comp pFin pM M
  have ha1 := PolyBound.le_eval_add (pFin.comp pM) ((PolyBound.const 40).mul (atomDualPoly t t)) M
  have ha2 := PolyBound.le_eval_add
    ((pFin.comp pM).add ((PolyBound.const 40).mul (atomDualPoly t t))) (PolyBound.const 120) M
  rw [PolyBound.eval_mul, PolyBound.eval_const] at ha1
  rw [PolyBound.eval_const] at ha2
  dsimp only [s12PindPoly, M', pM, pO0, pOHalf, pOT, pB0, pS0, pChain, pFin] at hComp ha1 ha2 ⊢
  omega

/-! ## Section 3: `S12Deriv`, Recursive `compileS12ToG1Star`, and `S¹₂ → G_1^*` Theorems -/

/-- `qSize` bound for translating any `BussForm` under an atomic bit-vector environment. -/
theorem qSize_translateBussFormPol_atom_le {ctx : Nat} (pol : Bool) {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (φ : BussForm ctx) :
    qSize (translateBussFormPol pol m env φ) ≤ (formSizePoly φ).eval M := by
  have h1 := qSize_translateBussFormPol_le φ pol m env (fun i => bitVecQFree_of_atom (hA i))
  have hAt := envMaxQSize_of_atom m env hA
  have hm := Nat.mul_le_mul (PolyBound.eval_mono (formSizePoly φ) hM) hAt
  rw [Nat.mul_one] at hm
  exact Nat.le_trans h1 hm

/-- Every `Σ₁ᵇ` formula translates positively into a `Σ^q_1` formula under atomic bit-vectors. -/
theorem isSigmaQ1_translateBussFormPol_of_sigma1b {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {φ : BussForm ctx} (hφ : IsSigma1b φ = true) :
    IsSigmaQ 1 (translateBussFormPol true m env φ) = true :=
  (rank_translateBussFormPol φ m env (fun i => bitVecQFree_of_atom (hA i))).1 hφ

/-- Polynomial envelope for weakening a translated antecedent `Γ` to any superset `Γ'`. -/
def weakenLSeqPoly {ctx : Nat} (p : PolyBound) (Γ : List (BussForm ctx)) : PolyBound :=
  (p.add ((PolyBound.const 2).mul (listFormSizePoly Γ))).add (PolyBound.const (2 * Γ.length + 120))

/-- Weaken a translated antecedent `translateSeqPol true m env Γ` to any superset `Γ'`. -/
def gStarB_weakenL_superset {r ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) {p : PolyBound}
    {Γ : List (BussForm ctx)} {Γ' Δ' : List QForm}
    (hSub : ∀ a ∈ translateSeqPol true m env Γ, a ∈ Γ')
    (d : GStarBounded r (translateSeqPol true m env Γ) Δ'
      (polyCost (p.eval M) (translateSeqPol true m env Γ) Δ')) :
    GStarBounded r Γ' Δ' (polyCost ((weakenLSeqPoly p Γ).eval M) Γ' Δ') := by
  let Γ0 := translateSeqPol true m env Γ
  let K := Γ.length
  let Q := (listFormSizePoly Γ).eval M
  have hLen : Γ0.length + Δ'.length ≤ Γ'.length + Δ'.length + K := by
    have hG : Γ0.length = Γ.length := List.length_map _
    dsimp only [K]; omega
  have hSz : seqSize Γ0 Δ' ≤ seqSize Γ' Δ' + Q := by
    have hG := qListSize_translateSeqPol_le true env hA hM Γ
    dsimp only [seqSize, Γ0, Q] at hG ⊢; omega
  let dSub := d.subsetPoly (K := K) (Q := Q) hSub (fun _ h => h) hLen hSz
  refine dSub.mono ?_
  have hComb := polyCost_subset_combine (Γ0.length + Δ'.length) (Γ'.length + Δ'.length)
    (seqSize Γ0 Δ') (seqSize Γ' Δ') (p.eval M) (32 + K + Q) K Q hLen hSz
  have hMono : p.eval M + (32 + K + Q) + K + Q + 60 ≤ (weakenLSeqPoly p Γ).eval M := by
    have ha1 := PolyBound.le_eval_add p ((PolyBound.const 2).mul (listFormSizePoly Γ)) M
    have ha2 := PolyBound.le_eval_add (p.add ((PolyBound.const 2).mul (listFormSizePoly Γ)))
      (PolyBound.const (2 * Γ.length + 120)) M
    rw [PolyBound.eval_mul, PolyBound.eval_const] at ha1
    rw [PolyBound.eval_const] at ha2
    dsimp only [weakenLSeqPoly, K, Q] at ha1 ha2 ⊢; omega
  exact Nat.le_trans hComb (polyCost_mono hMono Γ' Δ')

/-- Weaken the tail `translateSeqPol true m env Γ` beneath a fixed head formula `A` to any superset `Γ'`. -/
def gStarB_weakenL_tail_superset {r ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) {p : PolyBound}
    {Γ : List (BussForm ctx)} {A : QForm} {Γ' Δ' : List QForm}
    (hSub : ∀ a ∈ translateSeqPol true m env Γ, a ∈ Γ')
    (d : GStarBounded r (A :: translateSeqPol true m env Γ) Δ'
      (polyCost (p.eval M) (A :: translateSeqPol true m env Γ) Δ')) :
    GStarBounded r (A :: Γ') Δ' (polyCost ((weakenLSeqPoly p Γ).eval M) (A :: Γ') Δ') := by
  let Γ0 := translateSeqPol true m env Γ
  let K := Γ.length
  let Q := (listFormSizePoly Γ).eval M
  have hSubA : ∀ a ∈ A :: Γ0, a ∈ A :: Γ' := fun a ha => by
    rcases List.mem_cons.mp ha with rfl | h'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hSub a h')
  have hLen : (A :: Γ0).length + Δ'.length ≤ (A :: Γ').length + Δ'.length + K := by
    have hG : Γ0.length = Γ.length := List.length_map _
    simp only [List.length_cons, K]; omega
  have hSz : seqSize (A :: Γ0) Δ' ≤ seqSize (A :: Γ') Δ' + Q := by
    have hG := qListSize_translateSeqPol_le true env hA hM Γ
    simp only [seqSize, qListSize, Γ0, Q] at hG ⊢; omega
  let dSub := d.subsetPoly (K := K) (Q := Q) hSubA (fun _ h => h) hLen hSz
  refine dSub.mono ?_
  have hComb := polyCost_subset_combine ((A :: Γ0).length + Δ'.length) ((A :: Γ').length + Δ'.length)
    (seqSize (A :: Γ0) Δ') (seqSize (A :: Γ') Δ') (p.eval M) (32 + K + Q) K Q hLen hSz
  have hMono : p.eval M + (32 + K + Q) + K + Q + 60 ≤ (weakenLSeqPoly p Γ).eval M := by
    have ha1 := PolyBound.le_eval_add p ((PolyBound.const 2).mul (listFormSizePoly Γ)) M
    have ha2 := PolyBound.le_eval_add (p.add ((PolyBound.const 2).mul (listFormSizePoly Γ)))
      (PolyBound.const (2 * Γ.length + 120)) M
    rw [PolyBound.eval_mul, PolyBound.eval_const] at ha1
    rw [PolyBound.eval_const] at ha2
    dsimp only [weakenLSeqPoly, K, Q] at ha1 ha2 ⊢; omega
  exact Nat.le_trans hComb (polyCost_mono hMono (A :: Γ') Δ')

/-- `Type`-valued structural mirror of `BussS12Witnessing.S12Proof` for constructive recursion
without `Classical.choice`. -/
inductive S12Deriv : ∀ {ctx : Nat}, List (BussForm ctx) → List (BussForm ctx) → Type
  | ax {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      φ ∈ Γ → φ ∈ Δ → IsSigma1b φ = true → S12Deriv Γ Δ
  | basicAx {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      BussBasicAxData ctx φ → φ ∈ Δ → S12Deriv Γ Δ
  | botL {ctx : Nat} {Γ Δ : List (BussForm ctx)} :
      .bot ∈ Γ → S12Deriv Γ Δ
  | topR {ctx : Nat} {Γ Δ : List (BussForm ctx)} :
      .top ∈ Δ → S12Deriv Γ Δ
  | weaken {ctx : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List (BussForm ctx)} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → (∀ δ ∈ Δ₁, δ ∈ Δ₂) →
      AllSigma1b Δ₁ →
      S12Deriv Γ₁ Δ₁ → S12Deriv Γ₂ Δ₂
  | eqRefl {ctx : Nat} {Γ Δ : List (BussForm ctx)} (t : PV1Term false ctx) :
      .eq t t ∈ Δ → S12Deriv Γ Δ
  | eqSubst {ctx : Nat} {Γ Δ : List (BussForm ctx)}
      (t₁ t₂ : PV1Term false ctx) (φ : BussForm (ctx + 1)) :
      IsSigma1b φ = true →
      S12Deriv (.eq t₁ t₂ :: φ.subst (substOne t₁) :: Γ) (φ.subst (substOne t₂) :: Δ)
  | negL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      IsSigma0b φ = true → S12Deriv Γ (φ :: Δ) → S12Deriv (.neg φ :: Γ) Δ
  | negR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      IsSigma0b φ = true → S12Deriv (φ :: Γ) Δ → S12Deriv Γ (.neg φ :: Δ)
  | conjL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      S12Deriv (φ :: ψ :: Γ) Δ → S12Deriv (.conj φ ψ :: Γ) Δ
  | conjR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      AllSigma1b Δ →
      S12Deriv Γ (φ :: Δ) → S12Deriv Γ (ψ :: Δ) → S12Deriv Γ (.conj φ ψ :: Δ)
  | disjL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IsSigma1b φ = true → IsSigma1b ψ = true →
      S12Deriv (φ :: Γ) Δ → S12Deriv (ψ :: Γ) Δ → S12Deriv (.disj φ ψ :: Γ) Δ
  | disjR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      S12Deriv Γ (φ :: ψ :: Δ) → S12Deriv Γ (.disj φ ψ :: Δ)
  | implL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IsSigma0b φ = true →
      S12Deriv Γ (φ :: Δ) → S12Deriv (ψ :: Γ) Δ → S12Deriv (.impl φ ψ :: Γ) Δ
  | implR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IsSigma0b φ = true →
      S12Deriv (φ :: Γ) (ψ :: Δ) → S12Deriv Γ (.impl φ ψ :: Δ)
  | cut {ctx : Nat} {Γ Δ : List (BussForm ctx)} (A : BussForm ctx) :
      IsSigma1b A = true →
      S12Deriv Γ (A :: Δ) → S12Deriv (A :: Γ) Δ → S12Deriv Γ Δ
  | exBL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      S12Deriv (.le (.var 0) (t.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) →
      S12Deriv (.exB t φ :: Γ) Δ
  | exBR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      AllSigma1b Δ →
      S12Deriv Γ (.le u t :: Δ) → S12Deriv Γ (φ.subst (substOne u) :: Δ) →
      S12Deriv Γ (.exB t φ :: Δ)
  | exSharpL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      S12Deriv (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) →
      S12Deriv (.exSharp t φ :: Γ) Δ
  | exSharpR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      AllSigma1b Δ →
      S12Deriv Γ (.le u (bitLenTerm t) :: Δ) → S12Deriv Γ (φ.subst (substOne u) :: Δ) →
      S12Deriv Γ (.exSharp t φ :: Δ)
  | allSharpL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      AllSigma1b Δ →
      S12Deriv Γ (.le u (bitLenTerm t) :: Δ) → S12Deriv (φ.subst (substOne u) :: Γ) Δ →
      S12Deriv (.allSharp t φ :: Γ) Δ
  | allSharpR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      IsSigma1b φ = true → AllSigma1b Δ →
      S12Deriv (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      S12Deriv Γ (.allSharp t φ :: Δ)
  | pind {ctx : Nat} {Γ Δ : List (BussForm ctx)} (φ : BussForm (ctx + 1)) (t : PV1Term false ctx) :
      IsSigma1b φ = true → AllSigma1b Δ →
      S12Deriv Γ (φ.subst (substOne zeroTerm) :: Δ) →
      S12Deriv (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      S12Deriv Γ (φ.subst (substOne t) :: Δ)

/-- Choice-free reification of `S12Proof Γ Δ` into `Nonempty (S12Deriv Γ Δ)`. -/
theorem s12Proof_to_nonempty_deriv {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (π : S12Proof Γ Δ) : Nonempty (S12Deriv Γ Δ) := by
  induction π with
  | ax h1 h2 h3 => exact ⟨.ax h1 h2 h3⟩
  | basicAx hax hmem =>
      rcases bussBasicAx_to_nonempty_data hax with ⟨d⟩
      exact ⟨.basicAx d hmem⟩
  | botL h => exact ⟨.botL h⟩
  | topR h => exact ⟨.topR h⟩
  | weaken hL hR hΔ _ ih =>
      rcases ih with ⟨d⟩; exact ⟨.weaken hL hR hΔ d⟩
  | eqRefl t h => exact ⟨.eqRefl t h⟩
  | eqSubst t₁ t₂ φ hφ => exact ⟨.eqSubst t₁ t₂ φ hφ⟩
  | negL h0 _ ih => rcases ih with ⟨d⟩; exact ⟨.negL h0 d⟩
  | negR h0 _ ih => rcases ih with ⟨d⟩; exact ⟨.negR h0 d⟩
  | conjL _ ih => rcases ih with ⟨d⟩; exact ⟨.conjL d⟩
  | conjR hΔ _ _ ih1 ih2 =>
      rcases ih1 with ⟨d1⟩; rcases ih2 with ⟨d2⟩; exact ⟨.conjR hΔ d1 d2⟩
  | disjL hφ hψ _ _ ih1 ih2 =>
      rcases ih1 with ⟨d1⟩; rcases ih2 with ⟨d2⟩; exact ⟨.disjL hφ hψ d1 d2⟩
  | disjR _ ih => rcases ih with ⟨d⟩; exact ⟨.disjR d⟩
  | implL h0 _ _ ih1 ih2 =>
      rcases ih1 with ⟨d1⟩; rcases ih2 with ⟨d2⟩; exact ⟨.implL h0 d1 d2⟩
  | implR h0 _ ih => rcases ih with ⟨d⟩; exact ⟨.implR h0 d⟩
  | cut A hA _ _ ih1 ih2 =>
      rcases ih1 with ⟨d1⟩; rcases ih2 with ⟨d2⟩; exact ⟨.cut A hA d1 d2⟩
  | exBL _ ih => rcases ih with ⟨d⟩; exact ⟨.exBL d⟩
  | exBR u hΔ _ _ ih1 ih2 =>
      rcases ih1 with ⟨d1⟩; rcases ih2 with ⟨d2⟩; exact ⟨.exBR u hΔ d1 d2⟩
  | exSharpL _ ih => rcases ih with ⟨d⟩; exact ⟨.exSharpL d⟩
  | exSharpR u hΔ _ _ ih1 ih2 =>
      rcases ih1 with ⟨d1⟩; rcases ih2 with ⟨d2⟩; exact ⟨.exSharpR u hΔ d1 d2⟩
  | allSharpL u hΔ _ _ ih1 ih2 =>
      rcases ih1 with ⟨d1⟩; rcases ih2 with ⟨d2⟩; exact ⟨.allSharpL u hΔ d1 d2⟩
  | allSharpR hφ hΔ _ ih => rcases ih with ⟨d⟩; exact ⟨.allSharpR hφ hΔ d⟩
  | pind φ t hφ hΔ _ _ ih1 ih2 =>
      rcases ih1 with ⟨d1⟩; rcases ih2 with ⟨d2⟩; exact ⟨.pind φ t hφ hΔ d1 d2⟩

/-- Recursive polynomial proof-size envelope `s12Poly d` for a `S12Deriv` tree, independent of
the bit-length assignment `m`. -/
def s12Poly : ∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)}, S12Deriv Γ Δ → PolyBound
  | _, _, _, .ax _ _ _ => PolyBound.const 1
  | _, _, _, .basicAx d _ => ((PolyBound.const 2).mul (bussBasicAxPoly d)).add (PolyBound.const 60)
  | _, _, _, .botL _ => PolyBound.const 1
  | _, _, _, .topR _ => PolyBound.const 1
  | _, _, _, .weaken (Γ₁ := Γ₁) (Δ₁ := Δ₁) _ _ _ d => weakenSeqPoly (s12Poly d) Γ₁ Δ₁
  | _, _, _, .eqRefl t _ =>
      ((PolyBound.const 2).mul (proveEqPoly (termCongrPoly t) t t)).add (PolyBound.const 60)
  | _, _, _, .eqSubst t₁ t₂ φ _ => s12EqSubstPoly t₁ t₂ φ
  | _, _, _, .negL (φ := φ) _ d =>
      (((s12Poly d).add (polEquivPoly φ)).add (formSizePoly φ)).add (PolyBound.const 30)
  | _, _, _, .negR (φ := φ) _ d =>
      (((s12Poly d).add (polEquivPoly φ)).add (formSizePoly φ)).add (PolyBound.const 30)
  | _, _, _, .conjL d => (s12Poly d).add (PolyBound.const 10)
  | _, _, _, .conjR _ d₁ d₂ => ((s12Poly d₁).add (s12Poly d₂)).add (PolyBound.const 10)
  | _, _, _, .disjL _ _ d₁ d₂ => ((s12Poly d₁).add (s12Poly d₂)).add (PolyBound.const 10)
  | _, _, _, .disjR d => (s12Poly d).add (PolyBound.const 10)
  | _, _, _, .implL (φ := φ) _ d₁ d₂ =>
      ((((s12Poly d₁).add (s12Poly d₂)).add (polEquivPoly φ)).add (formSizePoly φ)).add
        (PolyBound.const 40)
  | _, _, _, .implR (φ := φ) _ d =>
      (((s12Poly d).add (polEquivPoly φ)).add (formSizePoly φ)).add (PolyBound.const 30)
  | _, _, _, .cut A _ d₁ d₂ =>
      (((s12Poly d₁).add (s12Poly d₂)).add (formSizePoly A)).add (PolyBound.const 20)
  | _, _, _, .exBL (t := t) d => s12ExBLPoly t (s12Poly d)
  | _, Γ, _, .exBR (t := t) (φ := φ) u _ dBound dBody =>
      s12ExBRPoly t u φ (weakenLSeqPoly (s12Poly dBound) Γ) (weakenLSeqPoly (s12Poly dBody) Γ)
  | _, _, _, .exSharpL (t := t) d => s12ExSharpLPoly t (s12Poly d)
  | _, Γ, _, .exSharpR (t := t) (φ := φ) u _ dBound dBody =>
      s12ExSharpRPoly t u φ (s12Poly dBound) (weakenLSeqPoly (s12Poly dBody) Γ)
  | _, _ :: Γ, _, .allSharpL (t := t) (φ := φ) u _ dBound dBody =>
      s12AllSharpLPoly t u φ (s12Poly dBound) (weakenLSeqPoly (s12Poly dBody) Γ)
  | _, _, _, .allSharpR (t := t) _ _ d => s12AllSharpRPoly t (s12Poly d)
  | _, _, _, .pind φ t _ _ dBase dStep => s12PindPoly φ t (s12Poly dBase) (s12Poly dStep)

/-- **Recursive Structural `S¹₂ → G_1^*` Proof Compiler (`compileS12ToG1Star`):**
Compiles any `S12Deriv Γ Δ` of a `Σ₁ᵇ` sequent directly into a uniform polynomial-size tree-like
`G_1^*` derivation of `translateSeqPol true m env Γ ⊢ translateSeqPol true m env Δ` for every
atomic bit-vector environment `env` with `maxBitBound m ≤ M`. -/
def compileS12ToG1Star :
    ∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)} (d : S12Deriv Γ Δ),
      AllSigma1b Γ → AllSigma1b Δ →
      ∀ {m : Fin ctx → Nat} (env : ∀ i : Fin ctx, BitVecQ (m i)),
        (∀ i, BitVecAtom (env i)) →
        ∀ {M : Nat}, maxBitBound m ≤ M →
          GStarBounded 1 (translateSeqPol true m env Γ) (translateSeqPol true m env Δ)
            (polyCost ((s12Poly d).eval M)
              (translateSeqPol true m env Γ) (translateSeqPol true m env Δ))
  | _, _, _, .ax (φ := φ) hL hR _, _, _, _, env, _, M, _ =>
      (gStarB_ax_poly (translateBussFormPol true _ env φ)
        (List.mem_map.mpr ⟨φ, hL, rfl⟩) (List.mem_map.mpr ⟨φ, hR, rfl⟩)).mono
        (polyCost_mono (by simp only [s12Poly, PolyBound.eval_const]; omega) _ _)
  | _, Γ, Δ, .basicAx (φ := φ) dAx hMem, _, _, m, env, hA, M, hM => by
      let Γ' := translateSeqPol true m env Γ
      let Δ' := translateSeqPol true m env Δ
      let A := translateBussFormPol true m env φ
      have hMem' : A ∈ Δ' := List.mem_map.mpr ⟨φ, hMem, rfl⟩
      let d0 : GStarBounded 1 Γ' (A :: Δ') (polyCost ((bussBasicAxPoly dAx).eval M) Γ' (A :: Δ')) :=
        (g1StarB_bussBasicAxData env hA hM dAx Γ' Δ').mono (polyCost_mono_consR _ _ _ _)
      refine (gStarB_absorbHeadR hMem' d0).mono (polyCost_mono ?_ Γ' Δ')
      have h1 := PolyBound.le_eval_add ((PolyBound.const 2).mul (bussBasicAxPoly dAx))
        (PolyBound.const 60) M
      rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at h1
      dsimp only [s12Poly]; omega
  | _, _, _, .botL hL, _, _, _, env, _, M, _ =>
      (gStarB_botL_poly (List.mem_map.mpr ⟨.bot, hL, rfl⟩)).mono
        (polyCost_mono (by simp only [s12Poly, PolyBound.eval_const]; omega) _ _)
  | _, _, _, .topR hR, _, _, _, env, _, M, _ =>
      (gStarB_topR_poly (List.mem_map.mpr ⟨.top, hR, rfl⟩)).mono
        (polyCost_mono (by simp only [s12Poly, PolyBound.eval_const]; omega) _ _)
  | _, _, _, .weaken hL hR hΔ₁ d, hΓ₂, _, _, env, hA, _, hM =>
      gStarB_weakenSeq hL hR env hA hM
        (compileS12ToG1Star d (fun γ hγ => hΓ₂ γ (hL γ hγ)) hΔ₁ env hA hM)
  | _, Γ, Δ, .eqRefl t hMem, _, _, m, env, hA, M, hM => by
      let Γ' := translateSeqPol true m env Γ
      let Δ' := translateSeqPol true m env Δ
      let A := translateBussFormPol true m env (.eq t t)
      have hMem' : A ∈ Δ' := List.mem_map.mpr ⟨.eq t t, hMem, rfl⟩
      let d0 := g1StarB_s12_eqRefl env hA hM t Γ' Δ'
      refine (gStarB_absorbHeadR hMem' d0).mono (polyCost_mono ?_ Γ' Δ')
      have h1 := PolyBound.le_eval_add
        ((PolyBound.const 2).mul (proveEqPoly (termCongrPoly t) t t)) (PolyBound.const 60) M
      rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at h1
      dsimp only [s12Poly]; omega
  | _, _, _, .eqSubst t₁ t₂ φ hφ, _, _, _, env, hA, _, hM =>
      g1StarB_s12_eqSubst env hA hM t₁ t₂ φ hφ _ _
  | _, .neg φ :: Γ, Δ, .negL h0 d, hΓ, hΔ, m, env, hA, M, hM => by
      have hΓ' := (allSigma1b_cons_iff.mp hΓ).2
      have hφ1 := isSigma1b_of_isSigma0b h0
      have hΔ' := allSigma1b_cons_iff.mpr ⟨hφ1, hΔ⟩
      let dPrem := compileS12ToG1Star d hΓ' hΔ' env hA hM
      let dPol := (g1StarB_sigma0b_pol_equiv φ h0 env hA hM
        (Γ := translateSeqPol true m env Γ) (Δ := translateSeqPol true m env Δ)).1
      let dBridged := gStarB_cutR_poly _ _ ((formSizePoly φ).eval M)
        (isSigmaQ1_translateBussFormPol_of_sigma1b env hA hφ1)
        (qSize_translateBussFormPol_atom_le true env hA hM φ) dPrem dPol
      refine (gStarB_negL_poly (translateBussFormPol false m env φ) dBridged).mono
        (polyCost_mono ?_ _ _)
      have h1 := PolyBound.le_eval_add (s12Poly d) (polEquivPoly φ) M
      have h2 := PolyBound.le_eval_add ((s12Poly d).add (polEquivPoly φ)) (formSizePoly φ) M
      have h3 := PolyBound.le_eval_add
        (((s12Poly d).add (polEquivPoly φ)).add (formSizePoly φ)) (PolyBound.const 30) M
      rw [PolyBound.eval_const] at h3; dsimp only [s12Poly]; omega
  | _, Γ, .neg φ :: Δ, .negR h0 d, hΓ, hΔ, m, env, hA, M, hM => by
      have hΔ' := (allSigma1b_cons_iff.mp hΔ).2
      have hφ1 := isSigma1b_of_isSigma0b h0
      have hΓ' := allSigma1b_cons_iff.mpr ⟨hφ1, hΓ⟩
      let dPrem := compileS12ToG1Star d hΓ' hΔ' env hA hM
      let dPol := (g1StarB_sigma0b_pol_equiv φ h0 env hA hM
        (Γ := translateSeqPol true m env Γ) (Δ := translateSeqPol true m env Δ)).2
      let dBridged := gStarB_cut_poly _ ((formSizePoly φ).eval M)
        (isSigmaQ1_translateBussFormPol_of_sigma1b env hA hφ1)
        (qSize_translateBussFormPol_atom_le true env hA hM φ) dPol
        (gStarB_exchangeL0 _ _ (gStarB_weakenL_poly _ dPrem))
      refine (gStarB_negR_poly (translateBussFormPol false m env φ) dBridged).mono
        (polyCost_mono ?_ _ _)
      have h1 := PolyBound.le_eval_add (s12Poly d) (polEquivPoly φ) M
      have h2 := PolyBound.le_eval_add ((s12Poly d).add (polEquivPoly φ)) (formSizePoly φ) M
      have h3 := PolyBound.le_eval_add
        (((s12Poly d).add (polEquivPoly φ)).add (formSizePoly φ)) (PolyBound.const 30) M
      rw [PolyBound.eval_const] at h3; dsimp only [s12Poly]; omega
  | _, .conj φ ψ :: Γ, Δ, .conjL d, hΓ, hΔ, m, env, hA, M, hM => by
      have ⟨hConj, hΓTail⟩ := allSigma1b_cons_iff.mp hΓ
      have ⟨hφ, hψ⟩ := Bool.and_eq_true_iff.mp hConj
      let dPrem := compileS12ToG1Star d
        (allSigma1b_cons_iff.mpr ⟨hφ, allSigma1b_cons_iff.mpr ⟨hψ, hΓTail⟩⟩) hΔ env hA hM
      refine (gStarB_andL_poly2 _ _ dPrem).mono (polyCost_mono ?_ _ _)
      have h1 := PolyBound.le_eval_add (s12Poly d) (PolyBound.const 10) M
      rw [PolyBound.eval_const] at h1; dsimp only [s12Poly]; omega
  | _, Γ, .conj φ ψ :: Δ, .conjR _ d₁ d₂, hΓ, hΔ, m, env, hA, M, hM => by
      have ⟨hConj, hΔTail⟩ := allSigma1b_cons_iff.mp hΔ
      have ⟨hφ, hψ⟩ := Bool.and_eq_true_iff.mp hConj
      let d1 := compileS12ToG1Star d₁ hΓ (allSigma1b_cons_iff.mpr ⟨hφ, hΔTail⟩) env hA hM
      let d2 := compileS12ToG1Star d₂ hΓ (allSigma1b_cons_iff.mpr ⟨hψ, hΔTail⟩) env hA hM
      refine (gStarB_andR_poly _ _ d1 d2).mono (polyCost_mono ?_ _ _)
      have h1 := PolyBound.le_eval_add (s12Poly d₁) (s12Poly d₂) M
      have h2 := PolyBound.le_eval_add ((s12Poly d₁).add (s12Poly d₂)) (PolyBound.const 10) M
      rw [PolyBound.eval_const] at h2; dsimp only [s12Poly]; omega
  | _, .disj φ ψ :: Γ, Δ, .disjL hφ hψ d₁ d₂, hΓ, hΔ, m, env, hA, M, hM => by
      have hΓTail := (allSigma1b_cons_iff.mp hΓ).2
      let d1 := compileS12ToG1Star d₁ (allSigma1b_cons_iff.mpr ⟨hφ, hΓTail⟩) hΔ env hA hM
      let d2 := compileS12ToG1Star d₂ (allSigma1b_cons_iff.mpr ⟨hψ, hΓTail⟩) hΔ env hA hM
      refine (gStarB_orL_poly _ _ d1 d2).mono (polyCost_mono ?_ _ _)
      have h1 := PolyBound.le_eval_add (s12Poly d₁) (s12Poly d₂) M
      have h2 := PolyBound.le_eval_add ((s12Poly d₁).add (s12Poly d₂)) (PolyBound.const 10) M
      rw [PolyBound.eval_const] at h2; dsimp only [s12Poly]; omega
  | _, Γ, .disj φ ψ :: Δ, .disjR d, hΓ, hΔ, m, env, hA, M, hM => by
      have ⟨hDisj, hΔTail⟩ := allSigma1b_cons_iff.mp hΔ
      have ⟨hφ, hψ⟩ := Bool.and_eq_true_iff.mp hDisj
      let dPrem := compileS12ToG1Star d hΓ
        (allSigma1b_cons_iff.mpr ⟨hφ, allSigma1b_cons_iff.mpr ⟨hψ, hΔTail⟩⟩) env hA hM
      refine (gStarB_orR_poly2 _ _ dPrem).mono (polyCost_mono ?_ _ _)
      have h1 := PolyBound.le_eval_add (s12Poly d) (PolyBound.const 10) M
      rw [PolyBound.eval_const] at h1; dsimp only [s12Poly]; omega
  | _, .impl φ ψ :: Γ, Δ, .implL h0 d₁ d₂, hΓ, hΔ, m, env, hA, M, hM => by
      have ⟨hImp, hΓTail⟩ := allSigma1b_cons_iff.mp hΓ
      have hψ := (Bool.and_eq_true_iff.mp hImp).2
      have hφ1 := isSigma1b_of_isSigma0b h0
      let d1 := compileS12ToG1Star d₁ hΓTail (allSigma1b_cons_iff.mpr ⟨hφ1, hΔ⟩) env hA hM
      let d2 := compileS12ToG1Star d₂ (allSigma1b_cons_iff.mpr ⟨hψ, hΓTail⟩) hΔ env hA hM
      let dPol := (g1StarB_sigma0b_pol_equiv φ h0 env hA hM
        (Γ := translateSeqPol true m env Γ) (Δ := translateSeqPol true m env Δ)).1
      let d1' := gStarB_cutR_poly _ _ ((formSizePoly φ).eval M)
        (isSigmaQ1_translateBussFormPol_of_sigma1b env hA hφ1)
        (qSize_translateBussFormPol_atom_le true env hA hM φ) d1 dPol
      refine (gStarB_impL_poly _ _ d1' d2).mono (polyCost_mono ?_ _ _)
      have h1 := PolyBound.le_eval_add (s12Poly d₁) (s12Poly d₂) M
      have h2 := PolyBound.le_eval_add ((s12Poly d₁).add (s12Poly d₂)) (polEquivPoly φ) M
      have h3 := PolyBound.le_eval_add
        (((s12Poly d₁).add (s12Poly d₂)).add (polEquivPoly φ)) (formSizePoly φ) M
      have h4 := PolyBound.le_eval_add
        ((((s12Poly d₁).add (s12Poly d₂)).add (polEquivPoly φ)).add (formSizePoly φ))
        (PolyBound.const 40) M
      rw [PolyBound.eval_const] at h4; dsimp only [s12Poly]; omega
  | _, Γ, .impl φ ψ :: Δ, .implR h0 d, hΓ, hΔ, m, env, hA, M, hM => by
      have ⟨hImp, hΔTail⟩ := allSigma1b_cons_iff.mp hΔ
      have hψ := (Bool.and_eq_true_iff.mp hImp).2
      have hφ1 := isSigma1b_of_isSigma0b h0
      let dPrem := compileS12ToG1Star d (allSigma1b_cons_iff.mpr ⟨hφ1, hΓ⟩)
        (allSigma1b_cons_iff.mpr ⟨hψ, hΔTail⟩) env hA hM
      let dPol := (g1StarB_sigma0b_pol_equiv φ h0 env hA hM
        (Γ := translateSeqPol true m env Γ)
        (Δ := translateBussFormPol true m env ψ :: translateSeqPol true m env Δ)).2
      let dBridged := gStarB_cut_poly _ ((formSizePoly φ).eval M)
        (isSigmaQ1_translateBussFormPol_of_sigma1b env hA hφ1)
        (qSize_translateBussFormPol_atom_le true env hA hM φ) dPol
        (gStarB_exchangeL0 _ _ (gStarB_weakenL_poly _ dPrem))
      refine (gStarB_impR_poly2 _ _ dBridged).mono (polyCost_mono ?_ _ _)
      have h1 := PolyBound.le_eval_add (s12Poly d) (polEquivPoly φ) M
      have h2 := PolyBound.le_eval_add ((s12Poly d).add (polEquivPoly φ)) (formSizePoly φ) M
      have h3 := PolyBound.le_eval_add
        (((s12Poly d).add (polEquivPoly φ)).add (formSizePoly φ)) (PolyBound.const 30) M
      rw [PolyBound.eval_const] at h3; dsimp only [s12Poly]; omega
  | _, Γ, Δ, .cut A hASig d₁ d₂, hΓ, hΔ, m, env, hA, M, hM => by
      let d1 := compileS12ToG1Star d₁ hΓ (allSigma1b_cons_iff.mpr ⟨hASig, hΔ⟩) env hA hM
      let d2 := compileS12ToG1Star d₂ (allSigma1b_cons_iff.mpr ⟨hASig, hΓ⟩) hΔ env hA hM
      refine (gStarB_cut_poly _ ((formSizePoly A).eval M)
        (isSigmaQ1_translateBussFormPol_of_sigma1b env hA hASig)
        (qSize_translateBussFormPol_atom_le true env hA hM A) d1 d2).mono
        (polyCost_mono ?_ _ _)
      have h1 := PolyBound.le_eval_add (s12Poly d₁) (s12Poly d₂) M
      have h2 := PolyBound.le_eval_add ((s12Poly d₁).add (s12Poly d₂)) (formSizePoly A) M
      have h3 := PolyBound.le_eval_add
        (((s12Poly d₁).add (s12Poly d₂)).add (formSizePoly A)) (PolyBound.const 20) M
      rw [PolyBound.eval_const] at h3; dsimp only [s12Poly]; omega
  | _, .exB t φ :: Γ, Δ, .exBL d, hΓ, hΔ, m, env, hA, _, hM => by
      have ⟨hφ, hΓTail⟩ := allSigma1b_cons_iff.mp hΓ
      exact g1StarB_s12_exBL env hA hM t φ Γ Δ (s12Poly d)
        (fun {W} u hu {M'} hM' =>
          compileS12ToG1Star d
            (allSigma1b_cons_iff.mpr ⟨rfl, allSigma1b_cons_iff.mpr ⟨hφ, allSigma1b_map_rename Fin.succ hΓTail⟩⟩)
            (allSigma1b_map_rename Fin.succ hΔ) (consBitVec u env) (bitVecAtom_consBitVec hu hA) hM')
  | _, Γ, .exB t φ :: Δ, .exBR u _ dBound dBody, hΓ, hΔ, m, env, hA, _, hM => by
      have ⟨hφ, hΔTail⟩ := allSigma1b_cons_iff.mp hΔ
      let dB := compileS12ToG1Star dBound hΓ (allSigma1b_cons_iff.mpr ⟨rfl, hΔTail⟩) env hA hM
      let dP := compileS12ToG1Star dBody hΓ
        (allSigma1b_cons_iff.mpr ⟨(isSigma1b_subst (substOne u) φ).trans hφ, hΔTail⟩) env hA hM
      exact g1StarB_s12_exBR env hA hM t u φ hφ
        (fun hSub => gStarB_weakenL_superset env hA hM hSub dB)
        (fun hSub => gStarB_weakenL_superset env hA hM hSub dP)
  | _, .exSharp t φ :: Γ, Δ, .exSharpL d, hΓ, hΔ, m, env, hA, _, hM => by
      have ⟨hφ, hΓTail⟩ := allSigma1b_cons_iff.mp hΓ
      exact g1StarB_s12_exSharpL env hA hM t φ Γ Δ (s12Poly d)
        (fun {W} u hu {M'} hM' =>
          compileS12ToG1Star d
            (allSigma1b_cons_iff.mpr ⟨rfl, allSigma1b_cons_iff.mpr ⟨hφ, allSigma1b_map_rename Fin.succ hΓTail⟩⟩)
            (allSigma1b_map_rename Fin.succ hΔ) (consBitVec u env) (bitVecAtom_consBitVec hu hA) hM')
  | _, Γ, .exSharp t φ :: Δ, .exSharpR u _ dBound dBody, hΓ, hΔ, m, env, hA, _, hM => by
      have ⟨hφ, hΔTail⟩ := allSigma1b_cons_iff.mp hΔ
      let dB := compileS12ToG1Star dBound hΓ (allSigma1b_cons_iff.mpr ⟨rfl, hΔTail⟩) env hA hM
      let dP := compileS12ToG1Star dBody hΓ
        (allSigma1b_cons_iff.mpr ⟨(isSigma1b_subst (substOne u) φ).trans hφ, hΔTail⟩) env hA hM
      exact g1StarB_s12_exSharpR env hA hM t u φ hφ dB
        (fun hSub => gStarB_weakenL_superset env hA hM hSub dP)
  | _, .allSharp t φ :: Γ, Δ, .allSharpL u _ dBound dBody, hΓ, hΔ, m, env, hA, _, hM => by
      have ⟨hφ, hΓTail⟩ := allSigma1b_cons_iff.mp hΓ
      let dB := compileS12ToG1Star dBound hΓTail (allSigma1b_cons_iff.mpr ⟨rfl, hΔ⟩) env hA hM
      let dP := compileS12ToG1Star dBody
        (allSigma1b_cons_iff.mpr ⟨(isSigma1b_subst (substOne u) φ).trans hφ, hΓTail⟩) hΔ env hA hM
      exact g1StarB_s12_allSharpL env hA hM t u φ hφ dB
        (fun hSub => gStarB_weakenL_tail_superset env hA hM hSub dP)
  | _, Γ, .allSharp t φ :: Δ, .allSharpR hφ _ d, hΓ, hΔ, m, env, hA, _, hM => by
      have hΔTail := (allSigma1b_cons_iff.mp hΔ).2
      exact g1StarB_s12_allSharpR env hA hM t φ Γ Δ (s12Poly d)
        (fun {W} u hu {M'} hM' =>
          compileS12ToG1Star d
            (allSigma1b_cons_iff.mpr ⟨rfl, allSigma1b_map_rename Fin.succ hΓ⟩)
            (allSigma1b_cons_iff.mpr ⟨hφ, allSigma1b_map_rename Fin.succ hΔTail⟩)
            (consBitVec u env) (bitVecAtom_consBitVec hu hA) hM')
  | _, Γ, _ :: Δ, .pind φ t hφ _ dBase dStep, hΓ, hΔ, m, env, hA, _, hM => by
      have hΔTail := (allSigma1b_cons_iff.mp hΔ).2
      let dB := compileS12ToG1Star dBase hΓ
        (allSigma1b_cons_iff.mpr ⟨(isSigma1b_subst (substOne zeroTerm) φ).trans hφ, hΔTail⟩) env hA hM
      exact g1StarB_s12_pind env hA hM φ hφ t Γ Δ (s12Poly dBase) (s12Poly dStep) dB
        (fun {W} u hu {M'} hM' =>
          compileS12ToG1Star dStep
            (allSigma1b_cons_iff.mpr
              ⟨(isSigma1b_subst (substZeroInPlace (halfTerm (.var 0))) φ).trans hφ,
               allSigma1b_map_rename Fin.succ hΓ⟩)
            (allSigma1b_cons_iff.mpr ⟨hφ, allSigma1b_map_rename Fin.succ hΔTail⟩)
            (consBitVec u env) (bitVecAtom_consBitVec hu hA) hM')

/-- Casting the sequent lists of a `GStarProof` preserves `gStarSize`. -/
private theorem gStarSize_cast {r : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List QForm}
    (hL : Γ₁ = Γ₂) (hR : Δ₁ = Δ₂) (p : GStarProof r Γ₁ Δ₁) :
    gStarSize (hL ▸ hR ▸ p) = gStarSize p := by
  subst hL; subst hR; rfl

/-- **Theorem 1 (`S¹₂ → G_1^*` Structural Proof Compiler, Krajíček & Pudlák 1990):**
Every classical `S¹₂` sequent proof (`S12Proof Γ Δ`) of a `Σ₁ᵇ` sequent compiles to a uniform
polynomial-size family of tree-like `G_1^*` proofs of `translateSeq m Γ ⊢ translateSeq m Δ`
of size `≤ c · (maxBitBound m + 2) ^ k`. -/
theorem s12_proof_compiles_to_poly_g1Star {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (hΓ : AllSigma1b Γ) (hΔ : AllSigma1b Δ) (π : S12Proof Γ Δ) :
    ∃ c k : Nat, ∀ (m : Fin ctx → Nat),
      ∃ p : GStarProof 1 (translateSeq m Γ) (translateSeq m Δ),
        gStarSize p ≤ c * (maxBitBound m + 2) ^ k := by
  refine Nonempty.elim (s12Proof_to_nonempty_deriv π) fun d => ?_
  let pTot := polyCostPoly (s12Poly d) Γ Δ
  refine ⟨pTot.coeff, pTot.deg, fun m => ?_⟩
  let dG := compileS12ToG1Star d hΓ hΔ (stdVarEnv m) (bitVecAtom_stdVarEnv m)
    (Nat.le_refl (maxBitBound m))
  have hL : translateSeqPol true m (stdVarEnv m) Γ = translateSeq m Γ :=
    (translateSeq_eq_translateSeqPol m Γ).symm
  have hR : translateSeqPol true m (stdVarEnv m) Δ = translateSeq m Δ :=
    (translateSeq_eq_translateSeqPol m Δ).symm
  refine ⟨hL ▸ hR ▸ dG.proof, ?_⟩
  rw [gStarSize_cast hL hR dG.proof]
  exact Nat.le_trans dG.size_le
    (Nat.le_trans (polyCost_translateSeqPol_le (s12Poly d) Γ Δ (stdVarEnv m)
      (bitVecAtom_stdVarEnv m) (Nat.le_refl (maxBitBound m)))
      (polyBound_eval_le_pow_add2 pTot (maxBitBound m)))

/-- Every intuitionistic `IS¹₂` proof (`IS12Proof Γ C`) of a `Σ₁ᵇ` sequent compiles to a uniform
polynomial-size family of tree-like `G_1^*` proofs of `translateSeq m Γ ⊢ [translateBussForm m C]`. -/
theorem is12_proof_compiles_to_poly_g1Star {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx}
    (hΓ : AllSigma1b Γ) (hC : IsSigma1b C = true) (π : IS12Proof Γ C) :
    ∃ c k : Nat, ∀ (m : Fin ctx → Nat),
      ∃ p : GStarProof 1 (translateSeq m Γ) [translateBussForm m C],
        gStarSize p ≤ c * (maxBitBound m + 2) ^ k :=
  s12_proof_compiles_to_poly_g1Star hΓ (allSigma1b_cons_iff.mpr ⟨hC, fun _ h => absurd h (List.not_mem_nil)⟩)
    (is12_to_s12 π)

/-- Every unrestricted `FullS12Proof Γ Δ` (with arbitrary non-`Σ₁ᵇ` bounded cuts) of a `Σ₁ᵇ`
sequent compiles via Gentzen–Buss free-cut elimination to a uniform polynomial-size family of
tree-like `G_1^*` proofs. -/
theorem fullS12_proof_compiles_to_poly_g1Star {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (hΓ : AllSigma1b Γ) (hΔ : AllSigma1b Δ) (π : FullS12Proof Γ Δ) :
    ∃ c k : Nat, ∀ (m : Fin ctx → Nat),
      ∃ p : GStarProof 1 (translateSeq m Γ) (translateSeq m Δ),
        gStarSize p ≤ c * (maxBitBound m + 2) ^ k :=
  s12_proof_compiles_to_poly_g1Star hΓ hΔ (fullS12_free_cut_elimination hΓ hΔ π)

/-- Every unrestricted intuitionistic `FullIS12Proof Γ C` of a `Σ₁ᵇ` sequent compiles via free-cut
elimination to a uniform polynomial-size family of tree-like `G_1^*` proofs. -/
theorem fullIS12_proof_compiles_to_poly_g1Star {ctx : Nat} {Γ : List (BussForm ctx)}
    {C : BussForm ctx} (hΓ : AllSigma1b Γ) (hC : IsSigma1b C = true) (π : FullIS12Proof Γ C) :
    ∃ c k : Nat, ∀ (m : Fin ctx → Nat),
      ∃ p : GStarProof 1 (translateSeq m Γ) [translateBussForm m C],
        gStarSize p ≤ c * (maxBitBound m + 2) ^ k :=
  is12_proof_compiles_to_poly_g1Star hΓ hC (fullIS12_free_cut_elimination hΓ hC π)

/-- Every unrestricted first-order `FOS12Proof BussBasicAx` (even with arbitrary unbounded
first-order cuts) of a `Σ₁ᵇ` sequent compiles via full first-order free-cut elimination to a
uniform polynomial-size family of tree-like `G_1^*` proofs. -/
theorem foS12_proof_compiles_to_poly_g1Star {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (hΓ : AllSigma1b Γ) (hΔ : AllSigma1b Δ)
    (π : FOS12Proof BussBasicAx (Γ.map ofBussForm) (Δ.map ofBussForm)) :
    ∃ c k : Nat, ∀ (m : Fin ctx → Nat),
      ∃ p : GStarProof 1 (translateSeq m Γ) (translateSeq m Δ),
        gStarSize p ≤ c * (maxBitBound m + 2) ^ k :=
  s12_proof_compiles_to_poly_g1Star hΓ hΔ (foS12_free_cut_elimination_to_s12 hΓ hΔ π)

end PNP.S12ToG1Star
