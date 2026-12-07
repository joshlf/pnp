/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RSUVIsomorphismCore
import PNP.S12FreeCutEliminationCore

/-!
# RSUV Level-0 Proof Compiler (`V⁰ ≃ S¹₁`) and Single-Sorted `S¹₂` Proof-Compiler Engine

This module builds on `PNP.RSUVIsomorphismCore` to establish:
1. **Section 1 — Level-0 Bidirectional RSUV Isomorphism (`V⁰ ≃_{RSUV} S¹₁`):**
   - Single-sorted `S¹₁` (`S11Idx`, `S11Form`, `S11CodeDef`, `S11Sigma1Form`, sharply bounded
     `S11SharpProof` with `BIT` + `Σ^b_0-LIND`, and `Σ^b_1` `S11Proof` with `Δ^b_0` / `Σ^b_0`
     bit-packing comprehension) and its truth-preserving embedding into `BussForm`.
   - Constructive forward (`v0_to_s11Sharp_rsuv`, `v0_to_s11_rsuv`) and backward
     (`s11Sharp_to_v0_rsuv`, `s11_to_v0_rsuv`) proof compilers, soundness (`s11Sharp_sound`,
     `s11_sound`), and the bidirectional Level-0 isomorphism (`v0_rsuv_iff_s11`).
2. **Section 2 — Single-Sorted `S¹₂` Proof-Compiler Engine (`FullS12ProofAx`, `LIND`, Bit-Packing, `S12Iff`):**
   - Substitution, renaming, axiom lifting, and choice-free soundness for `FullS12ProofAx`.
   - Derivation of `Σ₁ᵇ-LIND` up to `|c|` from `Σ₁ᵇ-PIND` on `c` (`s12_lind_of_pind`, `s12Rsuv_lind`).
   - Syntactic `PV₁` bit-packing comprehension (`packSigma0bTerm`, `padBinCodeTerm`), simultaneous
     `RSUVBind` substitution/renaming coherence, `S12Iff` congruence combinators, and unique-witness
     collapse theorems (`s12_uniqueExStr_iff`, `s12_exStr_s0_iff`, `s12_bEx_s0_iff`).
-/

namespace PNP.RSUVIsomorphism

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderPSpaceExpArith
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.S12FreeCutElimination

/-! ## Section 1: Level-0 Bidirectional RSUV Proof Compiler (`V⁰ ≃_{RSUV} S¹₁`) -/

/-- Unary-length index expressions of single-sorted `S¹₁` (`IΔ₀(BIT, #)`), built from sharp/length
index variables `.uvar x`, constants `0` and `1`, decoded code lengths `|x_X / 2|`
(`.halfCodeLen X`, equal to `|x_X| - 1`), addition, and multiplication. -/
inductive S11Idx where
  | uvar (x : Nat)
  | zero
  | one
  | halfCodeLen (X : Nat)
  | add (e₁ e₂ : S11Idx)
  | mul (e₁ e₂ : S11Idx)
  deriving DecidableEq, Repr

/-- Standard-model evaluation of an `S11Idx` expression under index assignment `uenv : Nat → Nat`
and single-sorted number assignment `cenv : Nat → Nat`. -/
def S11Idx.eval (uenv cenv : Nat → Nat) : S11Idx → Nat
  | .uvar x => uenv x
  | .zero => 0
  | .one => 1
  | .halfCodeLen X => bitLen (cenv X / 2)
  | .add e₁ e₂ => e₁.eval uenv cenv + e₂.eval uenv cenv
  | .mul e₁ e₂ => e₁.eval uenv cenv * e₂.eval uenv cenv

/-- Evaluate an `S11Idx` expression using only `uenv` and abstract code lengths `L : Nat → Nat`. -/
def S11Idx.evalLen (uenv L : Nat → Nat) : S11Idx → Nat
  | .uvar x => uenv x
  | .zero => 0
  | .one => 1
  | .halfCodeLen X => L X
  | .add e₁ e₂ => e₁.evalLen uenv L + e₂.evalLen uenv L
  | .mul e₁ e₂ => e₁.evalLen uenv L * e₂.evalLen uenv L

/-- `S11Idx.eval` agrees with `S11Idx.evalLen` at `L X := bitLen (cenv X / 2)`. -/
theorem S11Idx.eval_eq_evalLen (uenv cenv : Nat → Nat) :
    ∀ e : S11Idx, e.eval uenv cenv = e.evalLen uenv (fun X => bitLen (cenv X / 2))
  | .uvar _ | .zero | .one | .halfCodeLen _ => rfl
  | .add e₁ e₂ => congrArg₂ (· + ·) (e₁.eval_eq_evalLen uenv cenv) (e₂.eval_eq_evalLen uenv cenv)
  | .mul e₁ e₂ => congrArg₂ (· * ·) (e₁.eval_eq_evalLen uenv cenv) (e₂.eval_eq_evalLen uenv cenv)

/-- Maximum index variable `.uvar x` occurring in an `S11Idx` expression. -/
def S11Idx.uMaxVar : S11Idx → Nat
  | .uvar x => x
  | .zero | .one | .halfCodeLen _ => 0
  | .add e₁ e₂ | .mul e₁ e₂ => max e₁.uMaxVar e₂.uMaxVar

/-- Decidable check for whether code variable `Y` occurs in an `S11Idx` expression. -/
def S11Idx.hasCodeVar (Y : Nat) : S11Idx → Bool
  | .uvar _ | .zero | .one => false
  | .halfCodeLen X => decide (X = Y)
  | .add e₁ e₂ | .mul e₁ e₂ => e₁.hasCodeVar Y || e₂.hasCodeVar Y

/-- Rename index variables inside an `S11Idx` expression via `ren : Nat → Nat`. -/
def S11Idx.mapUVar (ren : Nat → Nat) : S11Idx → S11Idx
  | .uvar x => .uvar (ren x)
  | .zero => .zero
  | .one => .one
  | .halfCodeLen X => .halfCodeLen X
  | .add e₁ e₂ => .add (e₁.mapUVar ren) (e₂.mapUVar ren)
  | .mul e₁ e₂ => .mul (e₁.mapUVar ren) (e₂.mapUVar ren)

/-- Substitute `s : S11Idx` for index variable `x` inside an `S11Idx` expression. -/
def S11Idx.substUVar (e : S11Idx) (x : Nat) (s : S11Idx) : S11Idx :=
  match e with
  | .uvar y => if y = x then s else .uvar y
  | .zero => .zero
  | .one => .one
  | .halfCodeLen X => .halfCodeLen X
  | .add e₁ e₂ => .add (e₁.substUVar x s) (e₂.substUVar x s)
  | .mul e₁ e₂ => .mul (e₁.substUVar x s) (e₂.substUVar x s)

/-- Substitute `lenIdx` for `.halfCodeLen Y` inside an `S11Idx` expression. -/
def S11Idx.substCodeLen (e : S11Idx) (Y : Nat) (lenIdx : S11Idx) : S11Idx :=
  match e with
  | .uvar x => .uvar x
  | .zero => .zero
  | .one => .one
  | .halfCodeLen X => if X = Y then lenIdx else .halfCodeLen X
  | .add e₁ e₂ => .add (e₁.substCodeLen Y lenIdx) (e₂.substCodeLen Y lenIdx)
  | .mul e₁ e₂ => .mul (e₁.substCodeLen Y lenIdx) (e₂.substCodeLen Y lenIdx)

/-- Compile an `S11Idx` expression into a `PV1Term false bctx` unary-length carrier whose binary
bit-length equals `e.eval`. -/
def S11Idx.toCarrier {bctx : Nat} (umap : Nat → PV1Term false bctx)
    (cmap : Nat → PV1Term false bctx) : S11Idx → PV1Term false bctx
  | .uvar x => umap x
  | .zero => zeroTerm
  | .one => oneTerm
  | .halfCodeLen X => halfTerm (cmap X)
  | .add e₁ e₂ => concatOnesTerm (e₁.toCarrier umap cmap) (e₂.toCarrier umap cmap)
  | .mul e₁ e₂ => halfSmashTerm (e₁.toCarrier umap cmap) (e₂.toCarrier umap cmap)

/-- Exact carrier evaluation law: `bitLen (evalTermPure benv (e.toCarrier umap cmap))` equals
`e.eval` on the induced index and code environments. -/
@[simp] theorem bitLen_eval_s11Idx_toCarrier {bctx : Nat} (benv : Fin bctx → Nat)
    (umap cmap : Nat → PV1Term false bctx) :
    ∀ e : S11Idx,
      bitLen (evalTermPure benv (e.toCarrier umap cmap)) =
        e.eval (fun x => bitLen (evalTermPure benv (umap x)))
               (fun X => evalTermPure benv (cmap X))
  | .uvar _ => rfl
  | .zero => bitLen_zero
  | .one => bitLen_one
  | .halfCodeLen _ => rfl
  | .add e₁ e₂ => by
      dsimp only [S11Idx.toCarrier, S11Idx.eval]
      rw [bitLen_evalTermPure_concatOnesTerm,
        bitLen_eval_s11Idx_toCarrier benv umap cmap e₁,
        bitLen_eval_s11Idx_toCarrier benv umap cmap e₂]
  | .mul e₁ e₂ => by
      dsimp only [S11Idx.toCarrier, S11Idx.eval]
      rw [bitLen_evalTermPure_halfSmashTerm,
        bitLen_eval_s11Idx_toCarrier benv umap cmap e₁,
        bitLen_eval_s11Idx_toCarrier benv umap cmap e₂]

/-- Translate a two-sorted `NumTerm` forward to its single-sorted `S11Idx` counterpart. -/
def rsuvNumTerm : NumTerm → S11Idx
  | .var x => .uvar x
  | .zero => .zero
  | .one => .one
  | .len X => .halfCodeLen X
  | .add t₁ t₂ => .add (rsuvNumTerm t₁) (rsuvNumTerm t₂)
  | .mul t₁ t₂ => .mul (rsuvNumTerm t₁) (rsuvNumTerm t₂)

/-- Translate a single-sorted `S11Idx` expression back to its two-sorted `NumTerm` counterpart. -/
def S11Idx.toNumTerm : S11Idx → NumTerm
  | .uvar x => .var x
  | .zero => .zero
  | .one => .one
  | .halfCodeLen X => .len X
  | .add e₁ e₂ => .add e₁.toNumTerm e₂.toNumTerm
  | .mul e₁ e₂ => .mul e₁.toNumTerm e₂.toNumTerm

/-- `(rsuvNumTerm t).toNumTerm = t` identically for every `t : NumTerm`. -/
@[simp] theorem toNumTerm_rsuvNumTerm : ∀ t : NumTerm, (rsuvNumTerm t).toNumTerm = t
  | .var _ | .zero | .one | .len _ => rfl
  | .add t₁ t₂ => congrArg₂ NumTerm.add (toNumTerm_rsuvNumTerm t₁) (toNumTerm_rsuvNumTerm t₂)
  | .mul t₁ t₂ => congrArg₂ NumTerm.mul (toNumTerm_rsuvNumTerm t₁) (toNumTerm_rsuvNumTerm t₂)

/-- `rsuvNumTerm e.toNumTerm = e` identically for every `e : S11Idx`. -/
@[simp] theorem rsuvNumTerm_toNumTerm : ∀ e : S11Idx, rsuvNumTerm e.toNumTerm = e
  | .uvar _ | .zero | .one | .halfCodeLen _ => rfl
  | .add e₁ e₂ => congrArg₂ S11Idx.add (rsuvNumTerm_toNumTerm e₁) (rsuvNumTerm_toNumTerm e₂)
  | .mul e₁ e₂ => congrArg₂ S11Idx.mul (rsuvNumTerm_toNumTerm e₁) (rsuvNumTerm_toNumTerm e₂)

/-- `rsuvNumTerm` preserves `maxVar` (`(rsuvNumTerm t).uMaxVar = t.maxVar`). -/
@[simp] theorem uMaxVar_rsuvNumTerm : ∀ t : NumTerm, (rsuvNumTerm t).uMaxVar = t.maxVar
  | .var _ | .zero | .one | .len _ => rfl
  | .add t₁ t₂ | .mul t₁ t₂ =>
      congrArg₂ max (uMaxVar_rsuvNumTerm t₁) (uMaxVar_rsuvNumTerm t₂)

/-- `S11Idx.toNumTerm` preserves `uMaxVar` (`e.toNumTerm.maxVar = e.uMaxVar`). -/
@[simp] theorem maxVar_toNumTerm : ∀ e : S11Idx, e.toNumTerm.maxVar = e.uMaxVar
  | .uvar _ | .zero | .one | .halfCodeLen _ => rfl
  | .add e₁ e₂ | .mul e₁ e₂ => congrArg₂ max (maxVar_toNumTerm e₁) (maxVar_toNumTerm e₂)

/-- `rsuvNumTerm` preserves `hasStrVar` (`(rsuvNumTerm t).hasCodeVar Y = t.hasStrVar Y`). -/
@[simp] theorem hasCodeVar_rsuvNumTerm (Y : Nat) :
    ∀ t : NumTerm, (rsuvNumTerm t).hasCodeVar Y = t.hasStrVar Y
  | .var _ | .zero | .one | .len _ => rfl
  | .add t₁ t₂ | .mul t₁ t₂ =>
      congrArg₂ Bool.or (hasCodeVar_rsuvNumTerm Y t₁) (hasCodeVar_rsuvNumTerm Y t₂)

/-- `S11Idx.toNumTerm` preserves `hasCodeVar` (`e.toNumTerm.hasStrVar Y = e.hasCodeVar Y`). -/
@[simp] theorem hasStrVar_toNumTerm (Y : Nat) :
    ∀ e : S11Idx, e.toNumTerm.hasStrVar Y = e.hasCodeVar Y
  | .uvar _ | .zero | .one | .halfCodeLen _ => rfl
  | .add e₁ e₂ | .mul e₁ e₂ =>
      congrArg₂ Bool.or (hasStrVar_toNumTerm Y e₁) (hasStrVar_toNumTerm Y e₂)

/-- `rsuvNumTerm` commutes with `mapVar` / `mapUVar`. -/
@[simp] theorem rsuvNumTerm_mapVar (ren : Nat → Nat) :
    ∀ t : NumTerm, rsuvNumTerm (t.mapVar ren) = (rsuvNumTerm t).mapUVar ren
  | .var _ | .zero | .one | .len _ => rfl
  | .add t₁ t₂ => congrArg₂ S11Idx.add (rsuvNumTerm_mapVar ren t₁) (rsuvNumTerm_mapVar ren t₂)
  | .mul t₁ t₂ => congrArg₂ S11Idx.mul (rsuvNumTerm_mapVar ren t₁) (rsuvNumTerm_mapVar ren t₂)

/-- `S11Idx.toNumTerm` commutes with `mapUVar` / `mapVar`. -/
@[simp] theorem toNumTerm_mapUVar (ren : Nat → Nat) :
    ∀ e : S11Idx, (e.mapUVar ren).toNumTerm = e.toNumTerm.mapVar ren
  | .uvar _ | .zero | .one | .halfCodeLen _ => rfl
  | .add e₁ e₂ => congrArg₂ NumTerm.add (toNumTerm_mapUVar ren e₁) (toNumTerm_mapUVar ren e₂)
  | .mul e₁ e₂ => congrArg₂ NumTerm.mul (toNumTerm_mapUVar ren e₁) (toNumTerm_mapUVar ren e₂)

/-- `rsuvNumTerm` commutes with `substNum` / `substUVar`. -/
@[simp] theorem rsuvNumTerm_substNum (x : Nat) (s : NumTerm) :
    ∀ t : NumTerm, rsuvNumTerm (t.substNum x s) = (rsuvNumTerm t).substUVar x (rsuvNumTerm s)
  | .var y => by
      dsimp only [NumTerm.substNum, S11Idx.substUVar, rsuvNumTerm]
      rcases Decidable.em (y = x) with h | h <;> (simp only [h, ↓reduceIte]; try rfl)
  | .zero | .one | .len _ => rfl
  | .add t₁ t₂ => congrArg₂ S11Idx.add (rsuvNumTerm_substNum x s t₁) (rsuvNumTerm_substNum x s t₂)
  | .mul t₁ t₂ => congrArg₂ S11Idx.mul (rsuvNumTerm_substNum x s t₁) (rsuvNumTerm_substNum x s t₂)

/-- `S11Idx.toNumTerm` commutes with `substUVar` / `substNum`. -/
@[simp] theorem toNumTerm_substUVar (x : Nat) (s : S11Idx) :
    ∀ e : S11Idx, (e.substUVar x s).toNumTerm = e.toNumTerm.substNum x s.toNumTerm
  | .uvar y => by
      dsimp only [S11Idx.substUVar, NumTerm.substNum, S11Idx.toNumTerm]
      rcases Decidable.em (y = x) with h | h <;> (simp only [h, ↓reduceIte]; try rfl)
  | .zero | .one | .halfCodeLen _ => rfl
  | .add e₁ e₂ => congrArg₂ NumTerm.add (toNumTerm_substUVar x s e₁) (toNumTerm_substUVar x s e₂)
  | .mul e₁ e₂ => congrArg₂ NumTerm.mul (toNumTerm_substUVar x s e₁) (toNumTerm_substUVar x s e₂)

/-- `rsuvNumTerm` commutes with `substStrLen` / `substCodeLen`. -/
@[simp] theorem rsuvNumTerm_substStrLen (Y : Nat) (lenT : NumTerm) :
    ∀ t : NumTerm, rsuvNumTerm (t.substStrLen Y lenT) = (rsuvNumTerm t).substCodeLen Y (rsuvNumTerm lenT)
  | .var _ | .zero | .one => rfl
  | .len X => by
      dsimp only [NumTerm.substStrLen, S11Idx.substCodeLen, rsuvNumTerm]
      rcases Decidable.em (X = Y) with h | h <;> simp only [h, ↓reduceIte]; rfl
  | .add t₁ t₂ => congrArg₂ S11Idx.add (rsuvNumTerm_substStrLen Y lenT t₁) (rsuvNumTerm_substStrLen Y lenT t₂)
  | .mul t₁ t₂ => congrArg₂ S11Idx.mul (rsuvNumTerm_substStrLen Y lenT t₁) (rsuvNumTerm_substStrLen Y lenT t₂)

/-- `S11Idx.toNumTerm` commutes with `substCodeLen` / `substStrLen`. -/
@[simp] theorem toNumTerm_substCodeLen (Y : Nat) (lenIdx : S11Idx) :
    ∀ e : S11Idx, (e.substCodeLen Y lenIdx).toNumTerm = e.toNumTerm.substStrLen Y lenIdx.toNumTerm
  | .uvar _ | .zero | .one => rfl
  | .halfCodeLen X => by
      dsimp only [S11Idx.substCodeLen, NumTerm.substStrLen, S11Idx.toNumTerm]
      rcases Decidable.em (X = Y) with h | h <;> simp only [h, ↓reduceIte]; rfl
  | .add e₁ e₂ => congrArg₂ NumTerm.add (toNumTerm_substCodeLen Y lenIdx e₁) (toNumTerm_substCodeLen Y lenIdx e₂)
  | .mul e₁ e₂ => congrArg₂ NumTerm.mul (toNumTerm_substCodeLen Y lenIdx e₁) (toNumTerm_substCodeLen Y lenIdx e₂)

/-- `evalLen` of `e.toNumTerm` equals `e.evalLen` identically. -/
@[simp] theorem evalLen_toNumTerm (ρ L : Nat → Nat) :
    ∀ e : S11Idx, e.toNumTerm.evalLen ρ L = e.evalLen ρ L
  | .uvar _ | .zero | .one | .halfCodeLen _ => rfl
  | .add e₁ e₂ => congrArg₂ (· + ·) (evalLen_toNumTerm ρ L e₁) (evalLen_toNumTerm ρ L e₂)
  | .mul e₁ e₂ => congrArg₂ (· * ·) (evalLen_toNumTerm ρ L e₁) (evalLen_toNumTerm ρ L e₂)

/-- Evaluating `(rsuvNumTerm t)` under `(ρ, cenv)` equals `t.eval ρ (decodeWordRSUV ∘ cenv)`. -/
@[simp] theorem eval_rsuvNumTerm (ρ cenv : Nat → Nat) (t : NumTerm) :
    (rsuvNumTerm t).eval ρ cenv = t.eval ρ (fun X => decodeWordRSUV (cenv X)) := by
  rw [S11Idx.eval_eq_evalLen, ← evalLen_toNumTerm, toNumTerm_rsuvNumTerm]
  dsimp only [NumTerm.eval]
  congr 1; funext X; exact (length_decodeWordRSUV (cenv X)).symm

/-- Evaluating `e.toNumTerm` under `(ρ, σ)` equals `e.eval ρ (encodeWordRSUV ∘ σ)`. -/
@[simp] theorem eval_toNumTerm_encode (ρ : Nat → Nat) (σ : Nat → Word) (e : S11Idx) :
    e.toNumTerm.eval ρ σ = e.eval ρ (fun X => encodeWordRSUV (σ X)) := by
  rw [S11Idx.eval_eq_evalLen, ← evalLen_toNumTerm]
  dsimp only [NumTerm.eval]
  congr 1; funext X
  exact (bitLen_half_encodeStrNat (σ X).length (OracleCircuit.lookup (σ X))).symm

/-! ### Sharply Bounded Formulas (`S11Form`) and `Σ^b_1` Formulas (`S11Sigma1Form`) of `S¹₁` -/

/-- Sharply bounded (`Σ₀ᵇ`) formulas of single-sorted `S¹₁` (`IΔ₀(BIT, #)`), with index arithmetic
atoms, `BIT(x_X, e) = 1` bit-membership atoms (`.bit X e`), propositional connectives, and sharply
bounded index quantifiers `∀x < bound` and `∃x < bound`. -/
inductive S11Form where
  | bot
  | top
  | idxEq (e₁ e₂ : S11Idx)
  | idxLe (e₁ e₂ : S11Idx)
  | idxLt (e₁ e₂ : S11Idx)
  | bit (X : Nat) (e : S11Idx)
  | neg (φ : S11Form)
  | conj (φ ψ : S11Form)
  | disj (φ ψ : S11Form)
  | bAllSharp (x : Nat) (bound : S11Idx) (φ : S11Form)
  | bExSharp (x : Nat) (bound : S11Idx) (φ : S11Form)
  deriving DecidableEq, Repr

/-- Material implication `φ → ψ` encoded as `¬φ ∨ ψ` in `S11Form`. -/
def S11Form.imp (φ ψ : S11Form) : S11Form :=
  .disj (.neg φ) ψ

/-- Biconditional `φ ↔ ψ` encoded as `(φ → ψ) ∧ (ψ → φ)` in `S11Form`. -/
def S11Form.iff (φ ψ : S11Form) : S11Form :=
  .conj (φ.imp ψ) (ψ.imp φ)

/-- Exclusive-OR `φ ⊕ ψ` encoded as `(φ ∧ ¬ψ) ∨ (¬φ ∧ ψ)` in `S11Form`. -/
def S11Form.xorForm (φ ψ : S11Form) : S11Form :=
  .disj (.conj φ (.neg ψ)) (.conj (.neg φ) ψ)

/-- Computable Boolean truth evaluation of an `S11Form` under `(uenv, cenv)`, where `.bit X e`
evaluates the in-bounds RSUV bit predicate `e < |cenv X / 2| ∧ BIT(cenv X, e) = 1`. -/
def S11Form.eval (uenv cenv : Nat → Nat) : S11Form → Bool
  | .bot => false
  | .top => true
  | .idxEq e₁ e₂ => decide (e₁.eval uenv cenv = e₂.eval uenv cenv)
  | .idxLe e₁ e₂ => decide (e₁.eval uenv cenv ≤ e₂.eval uenv cenv)
  | .idxLt e₁ e₂ => decide (e₁.eval uenv cenv < e₂.eval uenv cenv)
  | .bit X e => decide (e.eval uenv cenv < bitLen (cenv X / 2)) && (cenv X).testBit (e.eval uenv cenv)
  | .neg φ => !(φ.eval uenv cenv)
  | .conj φ ψ => φ.eval uenv cenv && ψ.eval uenv cenv
  | .disj φ ψ => φ.eval uenv cenv || ψ.eval uenv cenv
  | .bAllSharp x bound φ =>
      (List.range (bound.eval uenv cenv)).all fun i => φ.eval (updateEnv uenv x i) cenv
  | .bExSharp x bound φ =>
      (List.range (bound.eval uenv cenv)).any fun i => φ.eval (updateEnv uenv x i) cenv

/-- Decidable check for whether an `S11Form` is a pure index-arithmetic atom (`idxEq`, `idxLe`, `idxLt`). -/
def S11Form.isIdxArithAtom : S11Form → Bool
  | .idxEq _ _ | .idxLe _ _ | .idxLt _ _ => true
  | _ => false

/-- Evaluate a pure index-arithmetic atom using only `(uenv, L)`. -/
def satIdxArithAtom (uenv L : Nat → Nat) : S11Form → Bool
  | .idxEq e₁ e₂ => decide (e₁.evalLen uenv L = e₂.evalLen uenv L)
  | .idxLe e₁ e₂ => decide (e₁.evalLen uenv L ≤ e₂.evalLen uenv L)
  | .idxLt e₁ e₂ => decide (e₁.evalLen uenv L < e₂.evalLen uenv L)
  | _ => false

/-- Maximum index variable `.uvar` (free or bound) appearing in an `S11Form`. -/
def S11Form.uMaxVar : S11Form → Nat
  | .bot | .top => 0
  | .idxEq e₁ e₂ | .idxLe e₁ e₂ | .idxLt e₁ e₂ => max e₁.uMaxVar e₂.uMaxVar
  | .bit _ e => e.uMaxVar
  | .neg φ => φ.uMaxVar
  | .conj φ ψ | .disj φ ψ => max φ.uMaxVar ψ.uMaxVar
  | .bAllSharp x b φ | .bExSharp x b φ => max x (max b.uMaxVar φ.uMaxVar)

/-- Decidable check for whether code variable `Y` occurs anywhere in an `S11Form`. -/
def S11Form.hasCodeVar (Y : Nat) : S11Form → Bool
  | .bot | .top => false
  | .idxEq e₁ e₂ | .idxLe e₁ e₂ | .idxLt e₁ e₂ => e₁.hasCodeVar Y || e₂.hasCodeVar Y
  | .bit X e => decide (X = Y) || e.hasCodeVar Y
  | .neg φ => φ.hasCodeVar Y
  | .conj φ ψ | .disj φ ψ => φ.hasCodeVar Y || ψ.hasCodeVar Y
  | .bAllSharp _ b φ | .bExSharp _ b φ => b.hasCodeVar Y || φ.hasCodeVar Y

/-- Alpha-rename all bound index variables of an `S11Form` to fresh indices `≥ next`, applying
`ren` to free index variables (mirroring `SigmaB0Form.freshen`). -/
def S11Form.freshen (ren : Nat → Nat) (next : Nat) : S11Form → S11Form × Nat
  | .bot => (.bot, next)
  | .top => (.top, next)
  | .idxEq e₁ e₂ => (.idxEq (e₁.mapUVar ren) (e₂.mapUVar ren), next)
  | .idxLe e₁ e₂ => (.idxLe (e₁.mapUVar ren) (e₂.mapUVar ren), next)
  | .idxLt e₁ e₂ => (.idxLt (e₁.mapUVar ren) (e₂.mapUVar ren), next)
  | .bit X e => (.bit X (e.mapUVar ren), next)
  | .neg φ =>
      let r := φ.freshen ren next
      (.neg r.1, r.2)
  | .conj φ ψ =>
      let r1 := φ.freshen ren next
      let r2 := ψ.freshen ren r1.2
      (.conj r1.1 r2.1, r2.2)
  | .disj φ ψ =>
      let r1 := φ.freshen ren next
      let r2 := ψ.freshen ren r1.2
      (.disj r1.1 r2.1, r2.2)
  | .bAllSharp x b φ =>
      let r := φ.freshen (updateEnv ren x next) (next + 1)
      (.bAllSharp next (b.mapUVar ren) r.1, r.2)
  | .bExSharp x b φ =>
      let r := φ.freshen (updateEnv ren x next) (next + 1)
      (.bExSharp next (b.mapUVar ren) r.1, r.2)

/-- Raw substitution of `s : S11Idx` for index variable `x` inside `φ : S11Form`. -/
def S11Form.substUVarRaw (x : Nat) (s : S11Idx) : S11Form → S11Form
  | .bot => .bot
  | .top => .top
  | .idxEq e₁ e₂ => .idxEq (e₁.substUVar x s) (e₂.substUVar x s)
  | .idxLe e₁ e₂ => .idxLe (e₁.substUVar x s) (e₂.substUVar x s)
  | .idxLt e₁ e₂ => .idxLt (e₁.substUVar x s) (e₂.substUVar x s)
  | .bit X e => .bit X (e.substUVar x s)
  | .neg φ => .neg (φ.substUVarRaw x s)
  | .conj φ ψ => .conj (φ.substUVarRaw x s) (ψ.substUVarRaw x s)
  | .disj φ ψ => .disj (φ.substUVarRaw x s) (ψ.substUVarRaw x s)
  | .bAllSharp y b φ => .bAllSharp y (b.substUVar x s) (if y = x then φ else φ.substUVarRaw x s)
  | .bExSharp y b φ => .bExSharp y (b.substUVar x s) (if y = x then φ else φ.substUVarRaw x s)

/-- Total capture-free substitution `φ[s/x]` of `s : S11Idx` for free occurrences of `x` in `φ`. -/
def S11Form.substUVar (x : Nat) (s : S11Idx) (φ : S11Form) : S11Form :=
  let next := max φ.uMaxVar s.uMaxVar + 1
  (φ.freshen id next).1.substUVarRaw x s

/-- Compile any `S11Form` into `BussForm bctx` given carrier maps `umap` and `cmap`. -/
def S11Form.toBuss {bctx : Nat} (umap cmap : Nat → PV1Term false bctx) : S11Form → BussForm bctx
  | .bot => .bot
  | .top => .top
  | .idxEq e₁ e₂ => .eq (bitLenTerm (e₁.toCarrier umap cmap)) (bitLenTerm (e₂.toCarrier umap cmap))
  | .idxLe e₁ e₂ => .le (bitLenTerm (e₁.toCarrier umap cmap)) (bitLenTerm (e₂.toCarrier umap cmap))
  | .idxLt e₁ e₂ =>
      .le (rsuvSuccTerm (bitLenTerm (e₁.toCarrier umap cmap))) (bitLenTerm (e₂.toCarrier umap cmap))
  | .bit X e =>
      let ie := bitLenTerm (e.toCarrier umap cmap)
      .conj (.le (rsuvSuccTerm ie) (bitLenTerm (halfTerm (cmap X))))
        (.eq (bitTestTerm (cmap X) ie) oneTerm)
  | .neg φ => .neg (φ.toBuss umap cmap)
  | .conj φ ψ => .conj (φ.toBuss umap cmap) (ψ.toBuss umap cmap)
  | .disj φ ψ => .disj (φ.toBuss umap cmap) (ψ.toBuss umap cmap)
  | .bAllSharp x b φ =>
      let cb := b.toCarrier umap cmap
      let umap' : Nat → PV1Term false (bctx + 1) := fun z =>
        if z = x then shlCarrierTerm (cb.rename Fin.succ) (.var 0)
        else (umap z).rename Fin.succ
      .allSharp cb
        (.impl (.le (rsuvSuccTerm (.var 0)) (bitLenTerm (cb.rename Fin.succ)))
          (φ.toBuss umap' (fun X => (cmap X).rename Fin.succ)))
  | .bExSharp x b φ =>
      let cb := b.toCarrier umap cmap
      let umap' : Nat → PV1Term false (bctx + 1) := fun z =>
        if z = x then shlCarrierTerm (cb.rename Fin.succ) (.var 0)
        else (umap z).rename Fin.succ
      .exSharp cb
        (.conj (.le (rsuvSuccTerm (.var 0)) (bitLenTerm (cb.rename Fin.succ)))
          (φ.toBuss umap' (fun X => (cmap X).rename Fin.succ)))

/-- Default code-variable map into `BussForm ctx`: `X < ctx` maps to `.var ⟨X, h⟩`, else `oneTerm`. -/
def stdCodeMap (ctx : Nat) : Nat → PV1Term false ctx :=
  fun X => if h : X < ctx then .var ⟨X, h⟩ else oneTerm

/-- Top-level compilation of an `S11Form` (with free index variables evaluated at `0`) into `BussForm ctx`. -/
def S11Form.toBussTop (ctx : Nat) (φ : S11Form) : BussForm ctx :=
  φ.toBuss (fun _ => zeroTerm) (stdCodeMap ctx)

/-- Every compiled `S11Form` is sharply bounded (`IsSigma0b = true`). -/
@[simp] theorem isSigma0b_s11Form_toBuss :
    ∀ {bctx : Nat} (umap cmap : Nat → PV1Term false bctx) (φ : S11Form),
      IsSigma0b (φ.toBuss umap cmap) = true
  | _, _, _, .bot | _, _, _, .top | _, _, _, .idxEq _ _ | _, _, _, .idxLe _ _
  | _, _, _, .idxLt _ _ | _, _, _, .bit _ _ => rfl
  | _, umap, cmap, .neg φ => isSigma0b_s11Form_toBuss umap cmap φ
  | _, umap, cmap, .conj φ ψ | _, umap, cmap, .disj φ ψ => by
      dsimp only [S11Form.toBuss, IsSigma0b]
      rw [isSigma0b_s11Form_toBuss umap cmap φ, isSigma0b_s11Form_toBuss umap cmap ψ]; rfl
  | _, umap, cmap, .bAllSharp _ _ φ | _, umap, cmap, .bExSharp _ _ φ => by
      dsimp only [S11Form.toBuss, IsSigma0b]; simp only [Bool.true_and]
      exact isSigma0b_s11Form_toBuss _ _ φ

/-- `IsSigma0b (φ.toBussTop ctx) = true` for every `φ : S11Form`. -/
@[simp] theorem isSigma0b_s11Form_toBussTop (ctx : Nat) (φ : S11Form) :
    IsSigma0b (φ.toBussTop ctx) = true :=
  isSigma0b_s11Form_toBuss _ _ φ

private theorem evalTermPure_rename_succ' {ctx : Nat} (y : Nat) (env : Fin ctx → Nat)
    (t : PV1Term false ctx) :
    evalTermPure (consEnv y env) (t.rename Fin.succ) = evalTermPure env t :=
  evalTerm_rename defaultOracleFamily Fin.succ (consEnv y env) t

/-- Exact Boolean evaluation preservation `evalSigma0b benv (φ.toBuss umap cmap) = φ.eval ...`. -/
theorem evalSigma0b_s11Form_toBuss (φ : S11Form) :
    ∀ {bctx : Nat} (benv : Fin bctx → Nat) (umap cmap : Nat → PV1Term false bctx),
      evalSigma0b benv (φ.toBuss umap cmap) =
        φ.eval (fun x => bitLen (evalTermPure benv (umap x)))
               (fun X => evalTermPure benv (cmap X)) := by
  induction φ with
  | bot | top => intro _ _ _ _; rfl
  | idxEq e₁ e₂ =>
      intro _ benv umap cmap
      dsimp only [S11Form.toBuss, evalSigma0b, S11Form.eval]
      rw [evalTermPure_bitLenTerm, evalTermPure_bitLenTerm,
        bitLen_eval_s11Idx_toCarrier, bitLen_eval_s11Idx_toCarrier]
  | idxLe e₁ e₂ =>
      intro _ benv umap cmap
      dsimp only [S11Form.toBuss, evalSigma0b, S11Form.eval]
      rw [evalTermPure_bitLenTerm, evalTermPure_bitLenTerm,
        bitLen_eval_s11Idx_toCarrier, bitLen_eval_s11Idx_toCarrier]
  | idxLt e₁ e₂ =>
      intro _ benv umap cmap
      dsimp only [S11Form.toBuss, evalSigma0b, S11Form.eval]
      rw [evalTermPure_rsuvSuccTerm, evalTermPure_bitLenTerm, evalTermPure_bitLenTerm,
        bitLen_eval_s11Idx_toCarrier, bitLen_eval_s11Idx_toCarrier]
      rfl
  | bit X e =>
      intro _ benv umap cmap
      dsimp only [S11Form.toBuss, evalSigma0b, S11Form.eval]
      have h1 : evalTermPure benv oneTerm = 1 := rfl
      have hh : evalTermPure benv (halfTerm (cmap X)) = evalTermPure benv (cmap X) / 2 := rfl
      rw [h1, evalTermPure_rsuvSuccTerm, evalTermPure_bitLenTerm, evalTermPure_bitLenTerm, hh,
        bitLen_eval_s11Idx_toCarrier]
      have hiff := bitTestTerm_eq_one_iff_testBit benv (cmap X) (bitLenTerm (e.toCarrier umap cmap))
      rw [evalTermPure_bitLenTerm, bitLen_eval_s11Idx_toCarrier] at hiff
      have hlt_eq :
          decide (e.eval (fun x => bitLen (evalTermPure benv (umap x)))
                         (fun Y => evalTermPure benv (cmap Y)) + 1 ≤
                  bitLen (evalTermPure benv (cmap X) / 2)) =
          decide (e.eval (fun x => bitLen (evalTermPure benv (umap x)))
                         (fun Y => evalTermPure benv (cmap Y)) <
                  bitLen (evalTermPure benv (cmap X) / 2)) := rfl
      rw [hlt_eq]
      congr 1
      cases htb : (evalTermPure benv (cmap X)).testBit
          (e.eval (fun x => bitLen (evalTermPure benv (umap x)))
                  (fun Y => evalTermPure benv (cmap Y))) with
      | false =>
          rw [htb] at hiff
          exact decide_eq_false (fun heq => Bool.noConfusion (hiff.mp heq))
      | true =>
          rw [htb] at hiff
          exact decide_eq_true (hiff.mpr rfl)
  | neg φ ih =>
      intro _ benv umap cmap
      exact congrArg Bool.not (ih benv umap cmap)
  | conj φ ψ ih1 ih2 =>
      intro _ benv umap cmap
      exact congrArg₂ Bool.and (ih1 benv umap cmap) (ih2 benv umap cmap)
  | disj φ ψ ih1 ih2 =>
      intro _ benv umap cmap
      exact congrArg₂ Bool.or (ih1 benv umap cmap) (ih2 benv umap cmap)
  | bAllSharp x b φ ih =>
      intro bctx benv umap cmap
      dsimp only [S11Form.toBuss, evalSigma0b, S11Form.eval]
      let cb := b.toCarrier umap cmap
      let N := bitLen (evalTermPure benv cb)
      have hN : b.eval (fun z => bitLen (evalTermPure benv (umap z)))
          (fun X => evalTermPure benv (cmap X)) = N :=
        (bitLen_eval_s11Idx_toCarrier benv umap cmap b).symm
      rw [hN]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, Nat.not_le]
      have hpush : ∀ j ≤ N,
          (fun z => bitLen (evalTermPure (consEnv j benv)
            (if z = x then shlCarrierTerm (cb.rename Fin.succ) (.var 0) else (umap z).rename Fin.succ))) =
          updateEnv (fun z => bitLen (evalTermPure benv (umap z))) x j := fun j hj => by
        funext z; dsimp only [updateEnv]
        rcases Decidable.em (z = x) with hzx | hzx
        · simp only [hzx, ↓reduceIte, bitLen_evalTermPure_shlCarrierTerm, evalTermPure_rename_succ']
          change min j N = j; exact Nat.min_eq_left hj
        · simp only [hzx, ↓reduceIte, evalTermPure_rename_succ']
      have hcode : ∀ j : Nat,
          (fun X => evalTermPure (consEnv j benv) ((cmap X).rename Fin.succ)) =
          (fun X => evalTermPure benv (cmap X)) :=
        fun j => funext fun X => evalTermPure_rename_succ' j benv (cmap X)
      constructor
      · intro hall j hj
        have h := hall j (Nat.lt_succ_of_lt hj)
        rw [evalTermPure_rsuvSuccTerm, evalTermPure_bitLenTerm, evalTermPure_rename_succ',
          ih (consEnv j benv), hpush j (Nat.le_of_lt hj), hcode j] at h
        change N < j + 1 ∨ _ at h
        rcases h with hbad | hok
        · exact False.elim (by omega)
        · exact hok
      · intro hall j hj_succ
        rw [evalTermPure_rsuvSuccTerm, evalTermPure_bitLenTerm, evalTermPure_rename_succ']
        change N < j + 1 ∨ _
        rcases Nat.lt_or_ge j N with hlt | hge
        · right
          rw [ih (consEnv j benv), hpush j (Nat.le_of_lt hlt), hcode j]
          exact hall j hlt
        · exact Or.inl (by omega)
  | bExSharp x b φ ih =>
      intro bctx benv umap cmap
      dsimp only [S11Form.toBuss, evalSigma0b, S11Form.eval]
      let cb := b.toCarrier umap cmap
      let N := bitLen (evalTermPure benv cb)
      have hN : b.eval (fun z => bitLen (evalTermPure benv (umap z)))
          (fun X => evalTermPure benv (cmap X)) = N :=
        (bitLen_eval_s11Idx_toCarrier benv umap cmap b).symm
      rw [hN]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      have hpush : ∀ j ≤ N,
          (fun z => bitLen (evalTermPure (consEnv j benv)
            (if z = x then shlCarrierTerm (cb.rename Fin.succ) (.var 0) else (umap z).rename Fin.succ))) =
          updateEnv (fun z => bitLen (evalTermPure benv (umap z))) x j := fun j hj => by
        funext z; dsimp only [updateEnv]
        rcases Decidable.em (z = x) with hzx | hzx
        · simp only [hzx, ↓reduceIte, bitLen_evalTermPure_shlCarrierTerm, evalTermPure_rename_succ']
          change min j N = j; exact Nat.min_eq_left hj
        · simp only [hzx, ↓reduceIte, evalTermPure_rename_succ']
      have hcode : ∀ j : Nat,
          (fun X => evalTermPure (consEnv j benv) ((cmap X).rename Fin.succ)) =
          (fun X => evalTermPure benv (cmap X)) :=
        fun j => funext fun X => evalTermPure_rename_succ' j benv (cmap X)
      constructor
      · rintro ⟨j, hj_succ, hguard, hbody⟩
        rw [evalTermPure_rsuvSuccTerm, evalTermPure_bitLenTerm, evalTermPure_rename_succ'] at hguard
        have hlt : j < N := hguard
        rw [ih (consEnv j benv), hpush j (Nat.le_of_lt hlt), hcode j] at hbody
        exact ⟨j, hlt, hbody⟩
      · rintro ⟨j, hlt, hbody⟩
        refine ⟨j, Nat.lt_succ_of_lt hlt, ?_, ?_⟩
        · rw [evalTermPure_rsuvSuccTerm, evalTermPure_bitLenTerm, evalTermPure_rename_succ']
          exact hlt
        · rw [ih (consEnv j benv), hpush j (Nat.le_of_lt hlt), hcode j]
          exact hbody

/-- Exact `Sat` preservation for `S11Form.toBussTop`:
`Sat env (φ.toBussTop ctx) ↔ φ.eval (fun _ => 0) (fun X => if h : X < ctx then env ⟨X, h⟩ else 1) = true`. -/
theorem sat_s11Form_toBussTop_iff {ctx : Nat} (env : Fin ctx → Nat) (φ : S11Form) :
    Sat env (φ.toBussTop ctx) ↔
      φ.eval (fun _ => 0) (fun X => if h : X < ctx then env ⟨X, h⟩ else 1) = true := by
  rw [← evalSigma0b_iff_sat env (isSigma0b_s11Form_toBussTop ctx φ)]
  dsimp only [S11Form.toBussTop]
  rw [evalSigma0b_s11Form_toBuss]
  have hu : (fun _ : Nat => bitLen (evalTermPure env zeroTerm)) = (fun _ => 0) :=
    funext fun _ => bitLen_zero
  have hc : (fun X : Nat => evalTermPure env (stdCodeMap ctx X)) =
      (fun X => if h : X < ctx then env ⟨X, h⟩ else 1) := by
    funext X; dsimp only [stdCodeMap]
    rcases Decidable.em (X < ctx) with h | h <;> simp only [h, ↓reduceDIte] <;> rfl
  rw [hu, hc]

/-- `Δ^b_0` / `Σ^b_0` bit-packing code definition in single-sorted `S¹₁` (counterpart of `SigmaB0StrDef`). -/
structure S11CodeDef where
  lenIdx : S11Idx
  bitUVar : Nat
  bitPred : S11Form
  deriving DecidableEq, Repr

/-- Evaluate an `S11CodeDef` to a positive RSUV natural-number code under `(uenv, cenv)`. -/
def S11CodeDef.evalCode (uenv cenv : Nat → Nat) (D : S11CodeDef) : Nat :=
  encodeStrNat (D.lenIdx.eval uenv cenv) (fun i => D.bitPred.eval (updateEnv uenv D.bitUVar i) cenv)

/-- Maximum index variable occurring in an `S11CodeDef`. -/
def S11CodeDef.uMaxVar (D : S11CodeDef) : Nat :=
  max D.lenIdx.uMaxVar (max D.bitUVar D.bitPred.uMaxVar)

/-- Raw substitution of `D : S11CodeDef` for code variable `Y` inside `φ : S11Form`. -/
def S11Form.substCodeDefRaw (Y : Nat) (D : S11CodeDef) : S11Form → S11Form
  | .bot => .bot
  | .top => .top
  | .idxEq e₁ e₂ => .idxEq (e₁.substCodeLen Y D.lenIdx) (e₂.substCodeLen Y D.lenIdx)
  | .idxLe e₁ e₂ => .idxLe (e₁.substCodeLen Y D.lenIdx) (e₂.substCodeLen Y D.lenIdx)
  | .idxLt e₁ e₂ => .idxLt (e₁.substCodeLen Y D.lenIdx) (e₂.substCodeLen Y D.lenIdx)
  | .bit Z e =>
      let e' := e.substCodeLen Y D.lenIdx
      if Z = Y then .conj (.idxLt e' D.lenIdx) (D.bitPred.substUVar D.bitUVar e')
      else .bit Z e'
  | .neg φ => .neg (φ.substCodeDefRaw Y D)
  | .conj φ ψ => .conj (φ.substCodeDefRaw Y D) (ψ.substCodeDefRaw Y D)
  | .disj φ ψ => .disj (φ.substCodeDefRaw Y D) (ψ.substCodeDefRaw Y D)
  | .bAllSharp x b φ => .bAllSharp x (b.substCodeLen Y D.lenIdx) (φ.substCodeDefRaw Y D)
  | .bExSharp x b φ => .bExSharp x (b.substCodeLen Y D.lenIdx) (φ.substCodeDefRaw Y D)

/-- Capture-free substitution `φ[D/Y]` of `D : S11CodeDef` for code variable `Y` inside `φ`. -/
def S11Form.substCodeDef (Y : Nat) (D : S11CodeDef) (φ : S11Form) : S11Form :=
  let next := max φ.uMaxVar D.uMaxVar + 1
  (φ.freshen id next).1.substCodeDefRaw Y D

/-- Single-sorted `Σ^b_1` formulas of `S¹₁`: either a sharply bounded `S11Form` or a `#`-smash-bounded
existential code formula `∃ y_Y ≤ 2 # s1(lenIdx), 1 ≤ y_Y ∧ |y_Y / 2| = lenIdx ∧ φ`. -/
inductive S11Sigma1Form where
  | s0 (φ : S11Form)
  | exStrCode (Y : Nat) (lenIdx : S11Idx) (φ : S11Form)
  deriving DecidableEq, Repr

/-- Decidable check for whether code variable `Z` occurs anywhere in an `S11Sigma1Form`. -/
def S11Sigma1Form.hasCodeVar (Z : Nat) : S11Sigma1Form → Bool
  | .s0 φ => φ.hasCodeVar Z
  | .exStrCode Y lenB φ => decide (Y = Z) || lenB.hasCodeVar Z || φ.hasCodeVar Z

/-- Standard-model satisfaction of an `S11Sigma1Form` under `(uenv, cenv)`. -/
def S11Sigma1Form.Sat (uenv cenv : Nat → Nat) : S11Sigma1Form → Prop
  | .s0 φ => φ.eval uenv cenv = true
  | .exStrCode Y lenB φ =>
      let n := lenB.eval uenv cenv
      ∃ y : Nat, 1 ≤ y ∧ bitLen (y / 2) = n ∧ φ.eval uenv (updateEnv cenv Y y) = true

/-- Compile an `S11Sigma1Form` (with free index variables at `0`) into `BussForm ctx` (`IsSigma1b = true`). -/
def S11Sigma1Form.toBuss (ctx : Nat) : S11Sigma1Form → BussForm ctx
  | .s0 φ => φ.toBussTop ctx
  | .exStrCode Y lenB φ =>
      let ct := lenB.toCarrier (fun _ => zeroTerm) (stdCodeMap ctx)
      let cmap' : Nat → PV1Term false (ctx + 1) := fun Z =>
        if Z = Y then .var 0 else (stdCodeMap ctx Z).rename Fin.succ
      .exB (rsuvSmashTerm twoPV1Term (s1Term ct))
        (.conj
          (.conj (.le oneTerm (.var 0))
            (.eq (bitLenTerm (halfTerm (.var 0))) (bitLenTerm (ct.rename Fin.succ))))
          (φ.toBuss (fun _ => zeroTerm) cmap'))

/-- Every compiled `S11Sigma1Form` satisfies `IsSigma1b (δ.toBuss ctx) = true`. -/
@[simp] theorem isSigma1b_s11Sigma1Form_toBuss (ctx : Nat) :
    ∀ δ : S11Sigma1Form, IsSigma1b (δ.toBuss ctx) = true
  | .s0 φ => isSigma1b_of_isSigma0b (isSigma0b_s11Form_toBussTop ctx φ)
  | .exStrCode _ _ φ => by
      dsimp only [S11Sigma1Form.toBuss, IsSigma1b]
      simp only [Bool.true_and]
      exact isSigma1b_of_isSigma0b (isSigma0b_s11Form_toBuss _ _ φ)

/-- Exact `Sat` preservation for `S11Sigma1Form.toBuss`. -/
theorem sat_s11Sigma1Form_toBuss_iff {ctx : Nat} (env : Fin ctx → Nat) :
    ∀ δ : S11Sigma1Form,
      BussS12Witnessing.Sat env (δ.toBuss ctx) ↔
        δ.Sat (fun _ => 0) (fun X => if h : X < ctx then env ⟨X, h⟩ else 1)
  | .s0 φ => sat_s11Form_toBussTop_iff env φ
  | .exStrCode Y lenB φ => by
      let cenv : Nat → Nat := fun X => if h : X < ctx then env ⟨X, h⟩ else 1
      let ct := lenB.toCarrier (fun _ => zeroTerm) (stdCodeMap ctx)
      have hu0 : (fun _ : Nat => bitLen (evalTermPure env zeroTerm)) = (fun _ => 0) :=
        funext fun _ => bitLen_zero
      have hc0 : (fun X : Nat => evalTermPure env (stdCodeMap ctx X)) = cenv := by
        funext X; dsimp only [stdCodeMap, cenv]
        rcases Decidable.em (X < ctx) with h | h <;> simp only [h, ↓reduceDIte] <;> rfl
      have hct_len : bitLen (evalTermPure env ct) = lenB.eval (fun _ => 0) cenv := by
        have h := bitLen_eval_s11Idx_toCarrier env (fun _ => zeroTerm) (stdCodeMap ctx) lenB
        rwa [hu0, hc0] at h
      dsimp only [S11Sigma1Form.toBuss, BussS12Witnessing.Sat, S11Sigma1Form.Sat]
      have hmap_y : ∀ y : Nat,
          BussS12Witnessing.Sat (consEnv y env)
            (φ.toBuss (fun _ => zeroTerm)
              (fun Z => if Z = Y then .var 0 else (stdCodeMap ctx Z).rename Fin.succ)) ↔
          φ.eval (fun _ => 0) (updateEnv cenv Y y) = true := fun y => by
        rw [← evalSigma0b_iff_sat (consEnv y env) (isSigma0b_s11Form_toBuss _ _ φ),
          evalSigma0b_s11Form_toBuss]
        have hu' : (fun _ : Nat => bitLen (evalTermPure (consEnv y env) zeroTerm)) = (fun _ => 0) :=
          funext fun _ => bitLen_zero
        have hc' : (fun Z : Nat => evalTermPure (consEnv y env)
            (if Z = Y then .var 0 else (stdCodeMap ctx Z).rename Fin.succ)) = updateEnv cenv Y y := by
          funext Z; dsimp only [updateEnv]
          rcases Decidable.em (Z = Y) with hZY | hZY
          · simp only [hZY, ↓reduceIte]; rfl
          · simp only [hZY, ↓reduceIte, evalTermPure_rename_succ']
            exact congrFun hc0 Z
        rw [hu', hc']
      constructor
      · rintro ⟨y, _, ⟨hy_pos, hy_len⟩, hφ⟩
        rw [evalTermPure_bitLenTerm, evalTermPure_bitLenTerm, evalTermPure_rename_succ', hct_len] at hy_len
        exact ⟨y, hy_pos, hy_len, (hmap_y y).mp hφ⟩
      · rintro ⟨y, hy_pos, hy_len, hφ⟩
        have hy_smash : y ≤ smash 2 (2 * evalTermPure env ct + 1) := by
          have hdec : encodeWordRSUV (decodeWordRSUV y) = y := encodeWordRSUV_decodeWordRSUV hy_pos
          rw [← hdec]
          exact encodeWordRSUV_le_smash_two_s1 (decodeWordRSUV y) (evalTermPure env ct)
            (by rw [length_decodeWordRSUV, hy_len, hct_len])
        refine ⟨y, hy_smash, ⟨hy_pos, ?_⟩, (hmap_y y).mpr hφ⟩
        rw [evalTermPure_bitLenTerm, evalTermPure_bitLenTerm, evalTermPure_rename_succ', hct_len]
        exact hy_len


/-! ### Bidirectional Formula & Comprehension Translations (`V⁰ ↔ S¹₁`) -/

/-- Forward RSUV formula translation (`SigmaB0Form → S11Form`), translating string membership
`t ∈ X` to single-sorted in-bounds RSUV bit lookup `.bit X (rsuvNumTerm t)`. -/
def rsuvSigmaB0ToS11 : SigmaB0Form → S11Form
  | .eq t₁ t₂ => .idxEq (rsuvNumTerm t₁) (rsuvNumTerm t₂)
  | .le t₁ t₂ => .idxLe (rsuvNumTerm t₁) (rsuvNumTerm t₂)
  | .lt t₁ t₂ => .idxLt (rsuvNumTerm t₁) (rsuvNumTerm t₂)
  | .mem t X => .bit X (rsuvNumTerm t)
  | .const false => .bot
  | .const true => .top
  | .neg φ => .neg (rsuvSigmaB0ToS11 φ)
  | .and φ ψ => .conj (rsuvSigmaB0ToS11 φ) (rsuvSigmaB0ToS11 ψ)
  | .or φ ψ => .disj (rsuvSigmaB0ToS11 φ) (rsuvSigmaB0ToS11 ψ)
  | .bAll x b φ => .bAllSharp x (rsuvNumTerm b) (rsuvSigmaB0ToS11 φ)
  | .bEx x b φ => .bExSharp x (rsuvNumTerm b) (rsuvSigmaB0ToS11 φ)

/-- Backward RSUV formula translation (`S11Form → SigmaB0Form`), translating `.bit X e` back to
two-sorted string membership `e.toNumTerm ∈ X`. -/
def rsuvS11ToV0 : S11Form → SigmaB0Form
  | .bot => .const false
  | .top => .const true
  | .idxEq e₁ e₂ => .eq e₁.toNumTerm e₂.toNumTerm
  | .idxLe e₁ e₂ => .le e₁.toNumTerm e₂.toNumTerm
  | .idxLt e₁ e₂ => .lt e₁.toNumTerm e₂.toNumTerm
  | .bit X e => .mem e.toNumTerm X
  | .neg φ => .neg (rsuvS11ToV0 φ)
  | .conj φ ψ => .and (rsuvS11ToV0 φ) (rsuvS11ToV0 ψ)
  | .disj φ ψ => .or (rsuvS11ToV0 φ) (rsuvS11ToV0 ψ)
  | .bAllSharp x b φ => .bAll x b.toNumTerm (rsuvS11ToV0 φ)
  | .bExSharp x b φ => .bEx x b.toNumTerm (rsuvS11ToV0 φ)

/-- Exact syntactic round-trip `rsuvS11ToV0 (rsuvSigmaB0ToS11 φ) = φ` for every `φ : SigmaB0Form`. -/
@[simp] theorem rsuvS11ToV0_rsuvSigmaB0ToS11 :
    ∀ φ : SigmaB0Form, rsuvS11ToV0 (rsuvSigmaB0ToS11 φ) = φ
  | .eq t₁ t₂ => congrArg₂ SigmaB0Form.eq (toNumTerm_rsuvNumTerm t₁) (toNumTerm_rsuvNumTerm t₂)
  | .le t₁ t₂ => congrArg₂ SigmaB0Form.le (toNumTerm_rsuvNumTerm t₁) (toNumTerm_rsuvNumTerm t₂)
  | .lt t₁ t₂ => congrArg₂ SigmaB0Form.lt (toNumTerm_rsuvNumTerm t₁) (toNumTerm_rsuvNumTerm t₂)
  | .mem t X => congrArg (SigmaB0Form.mem · X) (toNumTerm_rsuvNumTerm t)
  | .const b => by cases b <;> rfl
  | .neg φ => congrArg SigmaB0Form.neg (rsuvS11ToV0_rsuvSigmaB0ToS11 φ)
  | .and φ ψ => congrArg₂ SigmaB0Form.and (rsuvS11ToV0_rsuvSigmaB0ToS11 φ) (rsuvS11ToV0_rsuvSigmaB0ToS11 ψ)
  | .or φ ψ => congrArg₂ SigmaB0Form.or (rsuvS11ToV0_rsuvSigmaB0ToS11 φ) (rsuvS11ToV0_rsuvSigmaB0ToS11 ψ)
  | .bAll x b φ =>
      congrArg₂ (SigmaB0Form.bAll x) (toNumTerm_rsuvNumTerm b) (rsuvS11ToV0_rsuvSigmaB0ToS11 φ)
  | .bEx x b φ =>
      congrArg₂ (SigmaB0Form.bEx x) (toNumTerm_rsuvNumTerm b) (rsuvS11ToV0_rsuvSigmaB0ToS11 φ)

/-- Exact syntactic round-trip `rsuvSigmaB0ToS11 (rsuvS11ToV0 φ) = φ` for every `φ : S11Form`. -/
@[simp] theorem rsuvSigmaB0ToS11_rsuvS11ToV0 :
    ∀ φ : S11Form, rsuvSigmaB0ToS11 (rsuvS11ToV0 φ) = φ
  | .bot | .top => rfl
  | .idxEq e₁ e₂ => congrArg₂ S11Form.idxEq (rsuvNumTerm_toNumTerm e₁) (rsuvNumTerm_toNumTerm e₂)
  | .idxLe e₁ e₂ => congrArg₂ S11Form.idxLe (rsuvNumTerm_toNumTerm e₁) (rsuvNumTerm_toNumTerm e₂)
  | .idxLt e₁ e₂ => congrArg₂ S11Form.idxLt (rsuvNumTerm_toNumTerm e₁) (rsuvNumTerm_toNumTerm e₂)
  | .bit X e => congrArg (S11Form.bit X) (rsuvNumTerm_toNumTerm e)
  | .neg φ => congrArg S11Form.neg (rsuvSigmaB0ToS11_rsuvS11ToV0 φ)
  | .conj φ ψ => congrArg₂ S11Form.conj (rsuvSigmaB0ToS11_rsuvS11ToV0 φ) (rsuvSigmaB0ToS11_rsuvS11ToV0 ψ)
  | .disj φ ψ => congrArg₂ S11Form.disj (rsuvSigmaB0ToS11_rsuvS11ToV0 φ) (rsuvSigmaB0ToS11_rsuvS11ToV0 ψ)
  | .bAllSharp x b φ =>
      congrArg₂ (S11Form.bAllSharp x) (rsuvNumTerm_toNumTerm b) (rsuvSigmaB0ToS11_rsuvS11ToV0 φ)
  | .bExSharp x b φ =>
      congrArg₂ (S11Form.bExSharp x) (rsuvNumTerm_toNumTerm b) (rsuvSigmaB0ToS11_rsuvS11ToV0 φ)

/-- Forward RSUV translation of `Σ^B_0` string definitions (`SigmaB0StrDef → S11CodeDef`). -/
def rsuvStrDefToS11 (F : SigmaB0StrDef) : S11CodeDef where
  lenIdx := rsuvNumTerm F.lenTerm
  bitUVar := F.bitVar
  bitPred := rsuvSigmaB0ToS11 F.bitForm

/-- Backward RSUV translation of `S¹₁` code definitions (`S11CodeDef → SigmaB0StrDef`). -/
def rsuvCodeDefToV0 (D : S11CodeDef) : SigmaB0StrDef where
  lenTerm := D.lenIdx.toNumTerm
  bitVar := D.bitUVar
  bitForm := rsuvS11ToV0 D.bitPred

/-- Forward RSUV translation of `Σ^B_1` formulas (`SigmaB1Form → S11Sigma1Form`). -/
def rsuvSigmaB1ToS11 : SigmaB1Form → S11Sigma1Form
  | .s0 φ => .s0 (rsuvSigmaB0ToS11 φ)
  | .bExStr Y t φ => .exStrCode Y (rsuvNumTerm t) (rsuvSigmaB0ToS11 φ)

/-- Backward RSUV translation of `S11Sigma1Form` formulas (`S11Sigma1Form → SigmaB1Form`). -/
def rsuvS11Sigma1ToV0 : S11Sigma1Form → SigmaB1Form
  | .s0 φ => .s0 (rsuvS11ToV0 φ)
  | .exStrCode Y e φ => .bExStr Y e.toNumTerm (rsuvS11ToV0 φ)

/-- Exact syntactic round-trip `rsuvS11Sigma1ToV0 (rsuvSigmaB1ToS11 δ) = δ`. -/
@[simp] theorem rsuvS11Sigma1ToV0_rsuvSigmaB1ToS11 :
    ∀ δ : SigmaB1Form, rsuvS11Sigma1ToV0 (rsuvSigmaB1ToS11 δ) = δ
  | .s0 φ => congrArg SigmaB1Form.s0 (rsuvS11ToV0_rsuvSigmaB0ToS11 φ)
  | .bExStr Y t φ =>
      congrArg₂ (SigmaB1Form.bExStr Y) (toNumTerm_rsuvNumTerm t) (rsuvS11ToV0_rsuvSigmaB0ToS11 φ)

/-- Exact syntactic round-trip `rsuvSigmaB1ToS11 (rsuvS11Sigma1ToV0 δ) = δ`. -/
@[simp] theorem rsuvSigmaB1ToS11_rsuvS11Sigma1ToV0 :
    ∀ δ : S11Sigma1Form, rsuvSigmaB1ToS11 (rsuvS11Sigma1ToV0 δ) = δ
  | .s0 φ => congrArg S11Sigma1Form.s0 (rsuvSigmaB0ToS11_rsuvS11ToV0 φ)
  | .exStrCode Y e φ =>
      congrArg₂ (S11Sigma1Form.exStrCode Y) (rsuvNumTerm_toNumTerm e) (rsuvSigmaB0ToS11_rsuvS11ToV0 φ)

/-- Exact Boolean evaluation preservation for `rsuvSigmaB0ToS11`. -/
@[simp] theorem eval_rsuvSigmaB0ToS11 (φ : SigmaB0Form) :
    ∀ uenv cenv : Nat → Nat,
      (rsuvSigmaB0ToS11 φ).eval uenv cenv = satSigmaB0 uenv (fun X => decodeWordRSUV (cenv X)) φ := by
  induction φ with
  | eq t₁ t₂ => intro uenv cenv; simp only [rsuvSigmaB0ToS11, S11Form.eval, satSigmaB0, eval_rsuvNumTerm]
  | le t₁ t₂ => intro uenv cenv; simp only [rsuvSigmaB0ToS11, S11Form.eval, satSigmaB0, eval_rsuvNumTerm]
  | lt t₁ t₂ => intro uenv cenv; simp only [rsuvSigmaB0ToS11, S11Form.eval, satSigmaB0, eval_rsuvNumTerm]
  | mem t X =>
      intro uenv cenv
      simp only [rsuvSigmaB0ToS11, S11Form.eval, satSigmaB0, eval_rsuvNumTerm, lookup_decodeWordRSUV]
  | const b => intro _ _; cases b <;> rfl
  | neg φ ih => intro uenv cenv; exact congrArg Bool.not (ih uenv cenv)
  | and φ ψ ih1 ih2 => intro uenv cenv; exact congrArg₂ Bool.and (ih1 uenv cenv) (ih2 uenv cenv)
  | or φ ψ ih1 ih2 => intro uenv cenv; exact congrArg₂ Bool.or (ih1 uenv cenv) (ih2 uenv cenv)
  | bAll x b φ ih =>
      intro uenv cenv
      dsimp only [rsuvSigmaB0ToS11, S11Form.eval, satSigmaB0]
      rw [eval_rsuvNumTerm]
      congr 1; funext i; exact ih (updateEnv uenv x i) cenv
  | bEx x b φ ih =>
      intro uenv cenv
      dsimp only [rsuvSigmaB0ToS11, S11Form.eval, satSigmaB0]
      rw [eval_rsuvNumTerm]
      congr 1; funext i; exact ih (updateEnv uenv x i) cenv

/-- Exact Boolean evaluation preservation for `rsuvS11ToV0`. -/
@[simp] theorem sat_rsuvS11ToV0 (φ : S11Form) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ (rsuvS11ToV0 φ) = φ.eval ρ (fun X => encodeWordRSUV (σ X)) := by
  rw [← rsuvSigmaB0ToS11_rsuvS11ToV0 φ, eval_rsuvSigmaB0ToS11, rsuvS11ToV0_rsuvSigmaB0ToS11]
  have h : (fun X => decodeWordRSUV (encodeWordRSUV (σ X))) = σ :=
    funext fun X => decodeWordRSUV_encodeWordRSUV (σ X)
  rw [h]

/-- `rsuvSigmaB0ToS11` preserves `maxVar` (`uMaxVar = maxVar`). -/
@[simp] theorem uMaxVar_rsuvSigmaB0ToS11 :
    ∀ φ : SigmaB0Form, (rsuvSigmaB0ToS11 φ).uMaxVar = φ.maxVar
  | .eq t₁ t₂ | .le t₁ t₂ | .lt t₁ t₂ =>
      congrArg₂ max (uMaxVar_rsuvNumTerm t₁) (uMaxVar_rsuvNumTerm t₂)
  | .mem t _ => uMaxVar_rsuvNumTerm t
  | .const b => by cases b <;> rfl
  | .neg φ => uMaxVar_rsuvSigmaB0ToS11 φ
  | .and φ ψ | .or φ ψ =>
      congrArg₂ max (uMaxVar_rsuvSigmaB0ToS11 φ) (uMaxVar_rsuvSigmaB0ToS11 ψ)
  | .bAll x b φ | .bEx x b φ =>
      congrArg (max x) (congrArg₂ max (uMaxVar_rsuvNumTerm b) (uMaxVar_rsuvSigmaB0ToS11 φ))

/-- `rsuvS11ToV0` preserves `uMaxVar` (`maxVar = uMaxVar`). -/
@[simp] theorem maxVar_rsuvS11ToV0 (φ : S11Form) : (rsuvS11ToV0 φ).maxVar = φ.uMaxVar := by
  rw [← uMaxVar_rsuvSigmaB0ToS11 (rsuvS11ToV0 φ), rsuvSigmaB0ToS11_rsuvS11ToV0]

/-- `rsuvSigmaB0ToS11` preserves `hasStrVar` (`hasCodeVar = hasStrVar`). -/
@[simp] theorem hasCodeVar_rsuvSigmaB0ToS11 (Y : Nat) :
    ∀ φ : SigmaB0Form, (rsuvSigmaB0ToS11 φ).hasCodeVar Y = φ.hasStrVar Y
  | .eq t₁ t₂ | .le t₁ t₂ | .lt t₁ t₂ =>
      congrArg₂ Bool.or (hasCodeVar_rsuvNumTerm Y t₁) (hasCodeVar_rsuvNumTerm Y t₂)
  | .mem t X => by
      dsimp only [rsuvSigmaB0ToS11, S11Form.hasCodeVar, SigmaB0Form.hasStrVar]
      rw [hasCodeVar_rsuvNumTerm]
      exact Bool.or_comm _ _
  | .const b => by cases b <;> rfl
  | .neg φ => hasCodeVar_rsuvSigmaB0ToS11 Y φ
  | .and φ ψ | .or φ ψ =>
      congrArg₂ Bool.or (hasCodeVar_rsuvSigmaB0ToS11 Y φ) (hasCodeVar_rsuvSigmaB0ToS11 Y ψ)
  | .bAll _ b φ | .bEx _ b φ =>
      congrArg₂ Bool.or (hasCodeVar_rsuvNumTerm Y b) (hasCodeVar_rsuvSigmaB0ToS11 Y φ)

/-- `rsuvS11ToV0` preserves `hasCodeVar` (`hasStrVar = hasCodeVar`). -/
@[simp] theorem hasStrVar_rsuvS11ToV0 (Y : Nat) (φ : S11Form) :
    (rsuvS11ToV0 φ).hasStrVar Y = φ.hasCodeVar Y := by
  rw [← hasCodeVar_rsuvSigmaB0ToS11 Y (rsuvS11ToV0 φ), rsuvSigmaB0ToS11_rsuvS11ToV0]

/-- `rsuvSigmaB1ToS11` preserves `hasStrVar`. -/
@[simp] theorem hasCodeVar_rsuvSigmaB1ToS11 (Y : Nat) :
    ∀ δ : SigmaB1Form, (rsuvSigmaB1ToS11 δ).hasCodeVar Y = δ.hasStrVar Y
  | .s0 φ => hasCodeVar_rsuvSigmaB0ToS11 Y φ
  | .bExStr Z t φ => by
      dsimp only [rsuvSigmaB1ToS11, S11Sigma1Form.hasCodeVar, SigmaB1Form.hasStrVar]
      rw [hasCodeVar_rsuvNumTerm, hasCodeVar_rsuvSigmaB0ToS11]

/-- `rsuvS11Sigma1ToV0` preserves `hasCodeVar`. -/
@[simp] theorem hasStrVar_rsuvS11Sigma1ToV0 (Y : Nat) (δ : S11Sigma1Form) :
    (rsuvS11Sigma1ToV0 δ).hasStrVar Y = δ.hasCodeVar Y := by
  rw [← hasCodeVar_rsuvSigmaB1ToS11 Y (rsuvS11Sigma1ToV0 δ), rsuvSigmaB1ToS11_rsuvS11Sigma1ToV0]

private theorem rsuvSigmaB0ToS11_freshen (φ : SigmaB0Form) :
    ∀ (ren : Nat → Nat) (next : Nat),
      (rsuvSigmaB0ToS11 φ).freshen ren next =
        (rsuvSigmaB0ToS11 (φ.freshen ren next).1, (φ.freshen ren next).2) := by
  induction φ with
  | eq t₁ t₂ => intro ren next; simp only [rsuvSigmaB0ToS11, S11Form.freshen, SigmaB0Form.freshen, rsuvNumTerm_mapVar]
  | le t₁ t₂ => intro ren next; simp only [rsuvSigmaB0ToS11, S11Form.freshen, SigmaB0Form.freshen, rsuvNumTerm_mapVar]
  | lt t₁ t₂ => intro ren next; simp only [rsuvSigmaB0ToS11, S11Form.freshen, SigmaB0Form.freshen, rsuvNumTerm_mapVar]
  | mem t X => intro ren next; simp only [rsuvSigmaB0ToS11, S11Form.freshen, SigmaB0Form.freshen, rsuvNumTerm_mapVar]
  | const b => intro _ _; cases b <;> rfl
  | neg φ ih =>
      intro ren next; dsimp only [rsuvSigmaB0ToS11, S11Form.freshen, SigmaB0Form.freshen]
      rw [ih ren next]
  | and φ ψ ih1 ih2 =>
      intro ren next; dsimp only [rsuvSigmaB0ToS11, S11Form.freshen, SigmaB0Form.freshen]
      rw [ih1 ren next, ih2 ren (φ.freshen ren next).2]
  | or φ ψ ih1 ih2 =>
      intro ren next; dsimp only [rsuvSigmaB0ToS11, S11Form.freshen, SigmaB0Form.freshen]
      rw [ih1 ren next, ih2 ren (φ.freshen ren next).2]
  | bAll x b φ ih =>
      intro ren next; dsimp only [rsuvSigmaB0ToS11, S11Form.freshen, SigmaB0Form.freshen]
      rw [rsuvNumTerm_mapVar, ih (updateEnv ren x next) (next + 1)]
  | bEx x b φ ih =>
      intro ren next; dsimp only [rsuvSigmaB0ToS11, S11Form.freshen, SigmaB0Form.freshen]
      rw [rsuvNumTerm_mapVar, ih (updateEnv ren x next) (next + 1)]

private theorem rsuvS11ToV0_freshen (φ : S11Form) (ren : Nat → Nat) (next : Nat) :
    (rsuvS11ToV0 φ).freshen ren next =
      (rsuvS11ToV0 (φ.freshen ren next).1, (φ.freshen ren next).2) := by
  have h := rsuvSigmaB0ToS11_freshen (rsuvS11ToV0 φ) ren next
  rw [rsuvSigmaB0ToS11_rsuvS11ToV0] at h
  have h1 : (φ.freshen ren next).1 = rsuvSigmaB0ToS11 ((rsuvS11ToV0 φ).freshen ren next).1 :=
    congrArg Prod.fst h
  have h2 : (φ.freshen ren next).2 = ((rsuvS11ToV0 φ).freshen ren next).2 :=
    congrArg Prod.snd h
  exact Prod.ext (by rw [h1, rsuvS11ToV0_rsuvSigmaB0ToS11]) h2.symm

private theorem rsuvSigmaB0ToS11_substNumRaw (x : Nat) (s : NumTerm) :
    ∀ φ : SigmaB0Form,
      rsuvSigmaB0ToS11 (φ.substNumRaw x s) = (rsuvSigmaB0ToS11 φ).substUVarRaw x (rsuvNumTerm s)
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ => by
      simp only [SigmaB0Form.substNumRaw, rsuvSigmaB0ToS11, S11Form.substUVarRaw, rsuvNumTerm_substNum]
  | .const b => by cases b <;> rfl
  | .neg φ => congrArg S11Form.neg (rsuvSigmaB0ToS11_substNumRaw x s φ)
  | .and φ ψ => congrArg₂ S11Form.conj (rsuvSigmaB0ToS11_substNumRaw x s φ) (rsuvSigmaB0ToS11_substNumRaw x s ψ)
  | .or φ ψ => congrArg₂ S11Form.disj (rsuvSigmaB0ToS11_substNumRaw x s φ) (rsuvSigmaB0ToS11_substNumRaw x s ψ)
  | .bAll y b φ => by
      dsimp only [SigmaB0Form.substNumRaw, rsuvSigmaB0ToS11, S11Form.substUVarRaw]
      rw [rsuvNumTerm_substNum]
      rcases Decidable.em (y = x) with h | h <;> simp only [h, ↓reduceIte, rsuvSigmaB0ToS11_substNumRaw]
  | .bEx y b φ => by
      dsimp only [SigmaB0Form.substNumRaw, rsuvSigmaB0ToS11, S11Form.substUVarRaw]
      rw [rsuvNumTerm_substNum]
      rcases Decidable.em (y = x) with h | h <;> simp only [h, ↓reduceIte, rsuvSigmaB0ToS11_substNumRaw]

/-- Exact syntactic commutation of `rsuvSigmaB0ToS11` with capture-free number substitution. -/
@[simp] theorem rsuvSigmaB0ToS11_substNum (x : Nat) (s : NumTerm) (φ : SigmaB0Form) :
    rsuvSigmaB0ToS11 (φ.substNum x s) = (rsuvSigmaB0ToS11 φ).substUVar x (rsuvNumTerm s) := by
  dsimp only [SigmaB0Form.substNum, S11Form.substUVar]
  rw [uMaxVar_rsuvSigmaB0ToS11, uMaxVar_rsuvNumTerm, rsuvSigmaB0ToS11_freshen, rsuvSigmaB0ToS11_substNumRaw]

/-- Exact syntactic commutation of `rsuvS11ToV0` with capture-free index substitution. -/
@[simp] theorem rsuvS11ToV0_substUVar (x : Nat) (s : S11Idx) (φ : S11Form) :
    rsuvS11ToV0 (φ.substUVar x s) = (rsuvS11ToV0 φ).substNum x s.toNumTerm := by
  have h := rsuvSigmaB0ToS11_substNum x s.toNumTerm (rsuvS11ToV0 φ)
  rw [rsuvSigmaB0ToS11_rsuvS11ToV0, rsuvNumTerm_toNumTerm] at h
  rw [← h, rsuvS11ToV0_rsuvSigmaB0ToS11]

private theorem rsuvSigmaB0ToS11_substStrRaw (Y : Nat) (F : SigmaB0StrDef) :
    ∀ φ : SigmaB0Form,
      rsuvSigmaB0ToS11 (φ.substStrRaw Y F) = (rsuvSigmaB0ToS11 φ).substCodeDefRaw Y (rsuvStrDefToS11 F)
  | .eq _ _ | .le _ _ | .lt _ _ => by
      simp only [SigmaB0Form.substStrRaw, rsuvSigmaB0ToS11, S11Form.substCodeDefRaw,
        rsuvStrDefToS11, rsuvNumTerm_substStrLen]
  | .mem t Z => by
      dsimp only [SigmaB0Form.substStrRaw, rsuvSigmaB0ToS11, S11Form.substCodeDefRaw, rsuvStrDefToS11]
      rcases Decidable.em (Z = Y) with h | h
      · simp only [h, ↓reduceIte, rsuvSigmaB0ToS11, rsuvNumTerm_substStrLen, rsuvSigmaB0ToS11_substNum]
      · simp only [h, ↓reduceIte, rsuvSigmaB0ToS11, rsuvNumTerm_substStrLen]
  | .const b => by cases b <;> rfl
  | .neg φ => congrArg S11Form.neg (rsuvSigmaB0ToS11_substStrRaw Y F φ)
  | .and φ ψ => congrArg₂ S11Form.conj (rsuvSigmaB0ToS11_substStrRaw Y F φ) (rsuvSigmaB0ToS11_substStrRaw Y F ψ)
  | .or φ ψ => congrArg₂ S11Form.disj (rsuvSigmaB0ToS11_substStrRaw Y F φ) (rsuvSigmaB0ToS11_substStrRaw Y F ψ)
  | .bAll x b φ => by
      dsimp only [SigmaB0Form.substStrRaw, rsuvSigmaB0ToS11, S11Form.substCodeDefRaw]
      rw [rsuvNumTerm_substStrLen, rsuvSigmaB0ToS11_substStrRaw Y F φ]; rfl
  | .bEx x b φ => by
      dsimp only [SigmaB0Form.substStrRaw, rsuvSigmaB0ToS11, S11Form.substCodeDefRaw]
      rw [rsuvNumTerm_substStrLen, rsuvSigmaB0ToS11_substStrRaw Y F φ]; rfl

/-- Exact syntactic commutation of `rsuvSigmaB0ToS11` with capture-free string-definition substitution! -/
@[simp] theorem rsuvSigmaB0ToS11_substStr (Y : Nat) (F : SigmaB0StrDef) (φ : SigmaB0Form) :
    rsuvSigmaB0ToS11 (φ.substStr Y F) = (rsuvSigmaB0ToS11 φ).substCodeDef Y (rsuvStrDefToS11 F) := by
  dsimp only [SigmaB0Form.substStr, S11Form.substCodeDef]
  have hm : (rsuvStrDefToS11 F).uMaxVar = F.maxVar := by
    dsimp only [S11CodeDef.uMaxVar, rsuvStrDefToS11, SigmaB0StrDef.maxVar]
    rw [uMaxVar_rsuvNumTerm, uMaxVar_rsuvSigmaB0ToS11]
  rw [uMaxVar_rsuvSigmaB0ToS11, hm, rsuvSigmaB0ToS11_freshen, rsuvSigmaB0ToS11_substStrRaw]

/-- Exact syntactic commutation of `rsuvS11ToV0` with capture-free code-definition substitution! -/
@[simp] theorem rsuvS11ToV0_substCodeDef (Y : Nat) (D : S11CodeDef) (φ : S11Form) :
    rsuvS11ToV0 (φ.substCodeDef Y D) = (rsuvS11ToV0 φ).substStr Y (rsuvCodeDefToV0 D) := by
  have h := rsuvSigmaB0ToS11_substStr Y (rsuvCodeDefToV0 D) (rsuvS11ToV0 φ)
  have hd : rsuvStrDefToS11 (rsuvCodeDefToV0 D) = D := by
    cases D
    dsimp only [rsuvStrDefToS11, rsuvCodeDefToV0]
    rw [rsuvNumTerm_toNumTerm, rsuvSigmaB0ToS11_rsuvS11ToV0]
  rw [rsuvSigmaB0ToS11_rsuvS11ToV0, hd] at h
  rw [← h, rsuvS11ToV0_rsuvSigmaB0ToS11]

/-! ### Purely Syntactic Single-Sorted `S¹₁` Sequent Calculi (`S11SharpProof` & `S11Proof`) -/

/-- Purely syntactic Gentzen sequent calculus `S11SharpProof Γ Δ` for sharply bounded single-sorted
`S¹₁` (`IΔ₀(BIT, #)` with `Σ₀ᵇ-LIND` and `BIT` length/congruence axioms, zero semantic `Σ₀ᵇ` oracle). -/
inductive S11SharpProof : List S11Form → List S11Form → Type where
  | ax (φ : S11Form) : S11SharpProof [φ] [φ]
  | weakL {Γ Δ : List S11Form} (φ : S11Form) : S11SharpProof Γ Δ → S11SharpProof (φ :: Γ) Δ
  | weakR {Γ Δ : List S11Form} (φ : S11Form) : S11SharpProof Γ Δ → S11SharpProof Γ (φ :: Δ)
  | contrL {Γ Δ : List S11Form} (φ : S11Form) :
      S11SharpProof (φ :: φ :: Γ) Δ → S11SharpProof (φ :: Γ) Δ
  | contrR {Γ Δ : List S11Form} (φ : S11Form) :
      S11SharpProof Γ (φ :: φ :: Δ) → S11SharpProof Γ (φ :: Δ)
  | exchL {Γ₁ Γ₂ Δ : List S11Form} (φ ψ : S11Form) :
      S11SharpProof (Γ₁ ++ φ :: ψ :: Γ₂) Δ → S11SharpProof (Γ₁ ++ ψ :: φ :: Γ₂) Δ
  | exchR {Γ Δ₁ Δ₂ : List S11Form} (φ ψ : S11Form) :
      S11SharpProof Γ (Δ₁ ++ φ :: ψ :: Δ₂) → S11SharpProof Γ (Δ₁ ++ ψ :: φ :: Δ₂)
  | cut {Γ Δ : List S11Form} (φ : S11Form) :
      S11SharpProof Γ (φ :: Δ) → S11SharpProof (φ :: Γ) Δ → S11SharpProof Γ Δ
  | botL : S11SharpProof [.bot] []
  | topR : S11SharpProof [] [.top]
  | negL {Γ Δ : List S11Form} (φ : S11Form) :
      S11SharpProof Γ (φ :: Δ) → S11SharpProof (.neg φ :: Γ) Δ
  | negR {Γ Δ : List S11Form} (φ : S11Form) :
      S11SharpProof (φ :: Γ) Δ → S11SharpProof Γ (.neg φ :: Δ)
  | conjL₁ {Γ Δ : List S11Form} (φ ψ : S11Form) :
      S11SharpProof (φ :: Γ) Δ → S11SharpProof (.conj φ ψ :: Γ) Δ
  | conjL₂ {Γ Δ : List S11Form} (φ ψ : S11Form) :
      S11SharpProof (ψ :: Γ) Δ → S11SharpProof (.conj φ ψ :: Γ) Δ
  | conjR {Γ Δ : List S11Form} (φ ψ : S11Form) :
      S11SharpProof Γ (φ :: Δ) → S11SharpProof Γ (ψ :: Δ) → S11SharpProof Γ (.conj φ ψ :: Δ)
  | disjL {Γ Δ : List S11Form} (φ ψ : S11Form) :
      S11SharpProof (φ :: Γ) Δ → S11SharpProof (ψ :: Γ) Δ → S11SharpProof (.disj φ ψ :: Γ) Δ
  | disjR₁ {Γ Δ : List S11Form} (φ ψ : S11Form) :
      S11SharpProof Γ (φ :: Δ) → S11SharpProof Γ (.disj φ ψ :: Δ)
  | disjR₂ {Γ Δ : List S11Form} (φ ψ : S11Form) :
      S11SharpProof Γ (ψ :: Δ) → S11SharpProof Γ (.disj φ ψ :: Δ)
  | bAllSharpL {Γ Δ : List S11Form} (x : Nat) (b s : S11Idx) (φ : S11Form) :
      S11SharpProof (φ.substUVar x s :: Γ) Δ → S11SharpProof (.idxLt s b :: .bAllSharp x b φ :: Γ) Δ
  | bAllSharpR {Γ Δ : List S11Form} (x : Nat) (b : S11Idx) (φ : S11Form)
      (hfresh : b.uMaxVar < x ∧ (∀ γ ∈ Γ, γ.uMaxVar < x) ∧ (∀ δ ∈ Δ, δ.uMaxVar < x)) :
      S11SharpProof (.idxLt (.uvar x) b :: Γ) (φ :: Δ) → S11SharpProof Γ (.bAllSharp x b φ :: Δ)
  | bExSharpL {Γ Δ : List S11Form} (x : Nat) (b : S11Idx) (φ : S11Form)
      (hfresh : b.uMaxVar < x ∧ (∀ γ ∈ Γ, γ.uMaxVar < x) ∧ (∀ δ ∈ Δ, δ.uMaxVar < x)) :
      S11SharpProof (.idxLt (.uvar x) b :: φ :: Γ) Δ → S11SharpProof (.bExSharp x b φ :: Γ) Δ
  | bExSharpR {Γ Δ : List S11Form} (x : Nat) (b s : S11Idx) (φ : S11Form) :
      S11SharpProof Γ (φ.substUVar x s :: Δ) → S11SharpProof (.idxLt s b :: Γ) (.bExSharp x b φ :: Δ)
  | basicAddZero (e : S11Idx) : S11SharpProof [] [.idxEq (.add e .zero) e]
  | basicAddSucc (e₁ e₂ : S11Idx) :
      S11SharpProof [] [.idxEq (.add e₁ (.add e₂ .one)) (.add (.add e₁ e₂) .one)]
  | basicMulZero (e : S11Idx) : S11SharpProof [] [.idxEq (.mul e .zero) .zero]
  | basicMulSucc (e₁ e₂ : S11Idx) :
      S11SharpProof [] [.idxEq (.mul e₁ (.add e₂ .one)) (.add (.mul e₁ e₂) e₁)]
  | basicLtZero (e : S11Idx) : S11SharpProof [.idxLt e .zero] []
  | basicLtSucc (e₁ e₂ : S11Idx) : S11SharpProof [] [.iff (.idxLt e₁ (.add e₂ .one)) (.idxLe e₁ e₂)]
  | basicLeIff (e₁ e₂ : S11Idx) :
      S11SharpProof [] [.iff (.idxLe e₁ e₂) (.disj (.idxLt e₁ e₂) (.idxEq e₁ e₂))]
  | basicEqRefl (e : S11Idx) : S11SharpProof [] [.idxEq e e]
  | basicEqSymm (e₁ e₂ : S11Idx) : S11SharpProof [.idxEq e₁ e₂] [.idxEq e₂ e₁]
  | basicEqTrans (e₁ e₂ e₃ : S11Idx) : S11SharpProof [.idxEq e₁ e₂, .idxEq e₂ e₃] [.idxEq e₁ e₃]
  | bitLtLen (e : S11Idx) (X : Nat) : S11SharpProof [.bit X e] [.idxLt e (.halfCodeLen X)]
  | bitCong (e₁ e₂ : S11Idx) (X : Nat) : S11SharpProof [.idxEq e₁ e₂, .bit X e₁] [.bit X e₂]
  | basicIdxArith {Γ Δ : List S11Form}
      (hatoms : ∀ φ ∈ Γ ++ Δ, φ.isIdxArithAtom = true)
      (hvalid : ∀ uenv L : Nat → Nat,
        (∀ γ ∈ Γ, satIdxArithAtom uenv L γ = true) → ∃ δ ∈ Δ, satIdxArithAtom uenv L δ = true) :
      S11SharpProof Γ Δ
  | lind {Γ Δ : List S11Form} (x : Nat) (e : S11Idx) (φ : S11Form)
      (hfresh : (∀ γ ∈ Γ, γ.uMaxVar < x) ∧ (∀ δ ∈ Δ, δ.uMaxVar < x)) :
      S11SharpProof Γ (φ.substUVar x .zero :: Δ) →
      S11SharpProof (φ :: Γ) (φ.substUVar x (.add (.uvar x) .one) :: Δ) →
      S11SharpProof Γ (φ.substUVar x e :: Δ)

/-- Single-sorted `S¹₁` `Σ^b_1` sequent calculus (`S11Proof L Γ Δ`), extending `S11SharpProof`
(`IΔ₀(BIT, #)` + `Σ₀ᵇ-LIND`) with `Σ₀ᵇ` bit-packing comprehension (`comp`), code introduction
(`exCodeR`), `Σ₀ᵇ`-cut, and `Σ₁ᵇ`-cut. -/
inductive S11Proof : List (Nat × S11Idx) → List S11Form → List S11Sigma1Form → Type where
  | ofSharp {L : List (Nat × S11Idx)} {Γ Δ : List S11Form} :
      S11SharpProof Γ Δ → S11Proof L Γ (Δ.map .s0)
  | weakL {L Γ Δ} (φ : S11Form) : S11Proof L Γ Δ → S11Proof L (φ :: Γ) Δ
  | weakR {L Γ Δ} (δ : S11Sigma1Form) : S11Proof L Γ Δ → S11Proof L Γ (δ :: Δ)
  | contrL {L Γ Δ} (φ : S11Form) : S11Proof L (φ :: φ :: Γ) Δ → S11Proof L (φ :: Γ) Δ
  | contrR {L Γ Δ} (δ : S11Sigma1Form) : S11Proof L Γ (δ :: δ :: Δ) → S11Proof L Γ (δ :: Δ)
  | exchL {L Γ₁ Γ₂ Δ} (φ ψ : S11Form) :
      S11Proof L (Γ₁ ++ φ :: ψ :: Γ₂) Δ → S11Proof L (Γ₁ ++ ψ :: φ :: Γ₂) Δ
  | exchR {L Γ Δ₁ Δ₂} (δ₁ δ₂ : S11Sigma1Form) :
      S11Proof L Γ (Δ₁ ++ δ₁ :: δ₂ :: Δ₂) → S11Proof L Γ (Δ₁ ++ δ₂ :: δ₁ :: Δ₂)
  | comp (L : List (Nat × S11Idx)) (Y i : Nat) (e : S11Idx) (θ : S11Form)
      (heY : e.hasCodeVar Y = false) (hθY : θ.hasCodeVar Y = false) (hi : e.uMaxVar < i) :
      S11Proof L [] [.exStrCode Y e (.bAllSharp i e (.iff (.bit Y (.uvar i)) θ))]
  | exCodeR {L Γ Δ} (Y : Nat) (D : S11CodeDef) (φ : S11Form) :
      S11Proof L Γ (.s0 (φ.substCodeDef Y D) :: Δ) →
      S11Proof L Γ (.exStrCode Y D.lenIdx φ :: Δ)
  | cutS0 {L Γ Δ} (φ : S11Form) :
      S11Proof L Γ (.s0 φ :: Δ) → S11Proof L (φ :: Γ) Δ → S11Proof L Γ Δ
  | cutSigma1 {L Γ Δ} (Y : Nat) (e : S11Idx) (ψ : S11Form)
      (heY : e.hasCodeVar Y = false)
      (hLY : ∀ p ∈ L, p.1 ≠ Y ∧ p.2.hasCodeVar Y = false)
      (hΓY : ∀ γ ∈ Γ, γ.hasCodeVar Y = false)
      (hΔY : ∀ δ ∈ Δ, δ.hasCodeVar Y = false) :
      S11Proof L Γ (.exStrCode Y e ψ :: Δ) →
      S11Proof ((Y, e) :: L) (ψ :: Γ) Δ →
      S11Proof L Γ Δ

/-! ### Forward & Backward Level-0 RSUV Proof Compilers (`V⁰ ≃_{RSUV} S¹₁`) -/

private theorem isIdxArithAtom_rsuvSigmaB0ToS11 :
    ∀ φ : SigmaB0Form, φ.isArithAtom = true → (rsuvSigmaB0ToS11 φ).isIdxArithAtom = true
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ => rfl
  | .mem _ _, h | .const _, h | .neg _, h | .and _ _, h | .or _ _, h
  | .bAll _ _ _, h | .bEx _ _ _, h => Bool.noConfusion h

private theorem satIdxArithAtom_rsuvSigmaB0ToS11 (uenv L : Nat → Nat) :
    ∀ φ : SigmaB0Form, φ.isArithAtom = true →
      satIdxArithAtom uenv L (rsuvSigmaB0ToS11 φ) = satArithAtom uenv L φ
  | .eq t₁ t₂, _ | .le t₁ t₂, _ | .lt t₁ t₂, _ => by
      dsimp only [rsuvSigmaB0ToS11, satIdxArithAtom, satArithAtom]
      rw [← evalLen_toNumTerm uenv L (rsuvNumTerm t₁), ← evalLen_toNumTerm uenv L (rsuvNumTerm t₂),
        toNumTerm_rsuvNumTerm, toNumTerm_rsuvNumTerm]
  | .mem _ _, h | .const _, h | .neg _, h | .and _ _, h | .or _ _, h
  | .bAll _ _ _, h | .bEx _ _ _, h => Bool.noConfusion h

private theorem isArithAtom_rsuvS11ToV0 :
    ∀ φ : S11Form, φ.isIdxArithAtom = true → (rsuvS11ToV0 φ).isArithAtom = true
  | .idxEq _ _, _ | .idxLe _ _, _ | .idxLt _ _, _ => rfl
  | .bot, h | .top, h | .bit _ _, h | .neg _, h | .conj _ _, h | .disj _ _, h
  | .bAllSharp _ _ _, h | .bExSharp _ _ _, h => Bool.noConfusion h

private theorem satArithAtom_rsuvS11ToV0 (ρ L : Nat → Nat) :
    ∀ φ : S11Form, φ.isIdxArithAtom = true →
      satArithAtom ρ L (rsuvS11ToV0 φ) = satIdxArithAtom ρ L φ
  | .idxEq e₁ e₂, _ | .idxLe e₁ e₂, _ | .idxLt e₁ e₂, _ => by
      dsimp only [rsuvS11ToV0, satArithAtom, satIdxArithAtom]
      rw [evalLen_toNumTerm, evalLen_toNumTerm]
  | .bot, h | .top, h | .bit _ _, h | .neg _, h | .conj _ _, h | .disj _ _, h
  | .bAllSharp _ _ _, h | .bExSharp _ _ _, h => Bool.noConfusion h

/-- **Forward Sharply-Bounded RSUV Proof Compiler (`v0_to_s11Sharp_rsuv`):**
Every two-sorted `V⁰` proof `V0Proof Γ Δ` compiles constructively to a single-sorted `S¹₁` proof
`S11SharpProof (Γ.map rsuvSigmaB0ToS11) (Δ.map rsuvSigmaB0ToS11)` (`[propext, Quot.sound]`). -/
def v0_to_s11Sharp_rsuv : ∀ {Γ Δ : List SigmaB0Form},
    V0Proof Γ Δ → S11SharpProof (Γ.map rsuvSigmaB0ToS11) (Δ.map rsuvSigmaB0ToS11)
  | _, _, .ax φ => .ax (rsuvSigmaB0ToS11 φ)
  | _, _, .weakL φ π => .weakL (rsuvSigmaB0ToS11 φ) (v0_to_s11Sharp_rsuv π)
  | _, _, .weakR φ π => .weakR (rsuvSigmaB0ToS11 φ) (v0_to_s11Sharp_rsuv π)
  | _, _, .contrL φ π => .contrL (rsuvSigmaB0ToS11 φ) (v0_to_s11Sharp_rsuv π)
  | _, _, .contrR φ π => .contrR (rsuvSigmaB0ToS11 φ) (v0_to_s11Sharp_rsuv π)
  | _, _, @V0Proof.exchL Γ₁ Γ₂ Δ φ ψ π => by
      have h := v0_to_s11Sharp_rsuv π
      simp only [List.map_append, List.map_cons] at h ⊢
      exact .exchL (rsuvSigmaB0ToS11 φ) (rsuvSigmaB0ToS11 ψ) h
  | _, _, @V0Proof.exchR Γ Δ₁ Δ₂ φ ψ π => by
      have h := v0_to_s11Sharp_rsuv π
      simp only [List.map_append, List.map_cons] at h ⊢
      exact .exchR (rsuvSigmaB0ToS11 φ) (rsuvSigmaB0ToS11 ψ) h
  | _, _, .cut φ p₁ p₂ =>
      .cut (rsuvSigmaB0ToS11 φ) (v0_to_s11Sharp_rsuv p₁) (v0_to_s11Sharp_rsuv p₂)
  | _, _, .constFalseL => .botL
  | _, _, .constTrueR => .topR
  | _, _, .negL φ π => .negL (rsuvSigmaB0ToS11 φ) (v0_to_s11Sharp_rsuv π)
  | _, _, .negR φ π => .negR (rsuvSigmaB0ToS11 φ) (v0_to_s11Sharp_rsuv π)
  | _, _, .andL₁ φ ψ π => .conjL₁ (rsuvSigmaB0ToS11 φ) (rsuvSigmaB0ToS11 ψ) (v0_to_s11Sharp_rsuv π)
  | _, _, .andL₂ φ ψ π => .conjL₂ (rsuvSigmaB0ToS11 φ) (rsuvSigmaB0ToS11 ψ) (v0_to_s11Sharp_rsuv π)
  | _, _, .andR φ ψ p₁ p₂ =>
      .conjR (rsuvSigmaB0ToS11 φ) (rsuvSigmaB0ToS11 ψ) (v0_to_s11Sharp_rsuv p₁) (v0_to_s11Sharp_rsuv p₂)
  | _, _, .orL φ ψ p₁ p₂ =>
      .disjL (rsuvSigmaB0ToS11 φ) (rsuvSigmaB0ToS11 ψ) (v0_to_s11Sharp_rsuv p₁) (v0_to_s11Sharp_rsuv p₂)
  | _, _, .orR₁ φ ψ π => .disjR₁ (rsuvSigmaB0ToS11 φ) (rsuvSigmaB0ToS11 ψ) (v0_to_s11Sharp_rsuv π)
  | _, _, .orR₂ φ ψ π => .disjR₂ (rsuvSigmaB0ToS11 φ) (rsuvSigmaB0ToS11 ψ) (v0_to_s11Sharp_rsuv π)
  | _, _, .bAllL x b s φ π => by
      have h := v0_to_s11Sharp_rsuv π
      dsimp only [List.map] at h ⊢
      rw [rsuvSigmaB0ToS11_substNum] at h
      exact .bAllSharpL x (rsuvNumTerm b) (rsuvNumTerm s) (rsuvSigmaB0ToS11 φ) h
  | _, _, .bAllR x b φ hfresh π =>
      .bAllSharpR x (rsuvNumTerm b) (rsuvSigmaB0ToS11 φ)
        ⟨by rw [uMaxVar_rsuvNumTerm]; exact hfresh.1,
         fun γ' hγ' => by
           obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hγ'
           rw [uMaxVar_rsuvSigmaB0ToS11]; exact hfresh.2.1 γ hγ,
         fun δ' hδ' => by
           obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp hδ'
           rw [uMaxVar_rsuvSigmaB0ToS11]; exact hfresh.2.2 δ hδ⟩
        (v0_to_s11Sharp_rsuv π)
  | _, _, .bExL x b φ hfresh π =>
      .bExSharpL x (rsuvNumTerm b) (rsuvSigmaB0ToS11 φ)
        ⟨by rw [uMaxVar_rsuvNumTerm]; exact hfresh.1,
         fun γ' hγ' => by
           obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hγ'
           rw [uMaxVar_rsuvSigmaB0ToS11]; exact hfresh.2.1 γ hγ,
         fun δ' hδ' => by
           obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp hδ'
           rw [uMaxVar_rsuvSigmaB0ToS11]; exact hfresh.2.2 δ hδ⟩
        (v0_to_s11Sharp_rsuv π)
  | _, _, .bExR x b s φ π => by
      have h := v0_to_s11Sharp_rsuv π
      dsimp only [List.map] at h ⊢
      rw [rsuvSigmaB0ToS11_substNum] at h
      exact .bExSharpR x (rsuvNumTerm b) (rsuvNumTerm s) (rsuvSigmaB0ToS11 φ) h
  | _, _, .basicAddZero t => .basicAddZero (rsuvNumTerm t)
  | _, _, .basicAddSucc t₁ t₂ => .basicAddSucc (rsuvNumTerm t₁) (rsuvNumTerm t₂)
  | _, _, .basicMulZero t => .basicMulZero (rsuvNumTerm t)
  | _, _, .basicMulSucc t₁ t₂ => .basicMulSucc (rsuvNumTerm t₁) (rsuvNumTerm t₂)
  | _, _, .basicLtZero t => .basicLtZero (rsuvNumTerm t)
  | _, _, .basicLtSucc t₁ t₂ => .basicLtSucc (rsuvNumTerm t₁) (rsuvNumTerm t₂)
  | _, _, .basicLeIff t₁ t₂ => .basicLeIff (rsuvNumTerm t₁) (rsuvNumTerm t₂)
  | _, _, .basicEqRefl t => .basicEqRefl (rsuvNumTerm t)
  | _, _, .basicEqSymm t₁ t₂ => .basicEqSymm (rsuvNumTerm t₁) (rsuvNumTerm t₂)
  | _, _, .basicEqTrans t₁ t₂ t₃ =>
      .basicEqTrans (rsuvNumTerm t₁) (rsuvNumTerm t₂) (rsuvNumTerm t₃)
  | _, _, .basicMemLtLen t X => .bitLtLen (rsuvNumTerm t) X
  | _, _, .basicMemCong t₁ t₂ X => .bitCong (rsuvNumTerm t₁) (rsuvNumTerm t₂) X
  | _, _, @V0Proof.basicArith Γ Δ hatoms hvalid =>
      .basicIdxArith
        (fun φ' hφ' => by
          rw [← List.map_append] at hφ'
          obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hφ'
          exact isIdxArithAtom_rsuvSigmaB0ToS11 φ (hatoms φ hφ))
        (fun uenv L hΓ => by
          obtain ⟨δ, hδ, hδt⟩ := hvalid uenv L fun γ hγ => by
            rw [← satIdxArithAtom_rsuvSigmaB0ToS11 uenv L γ
              (hatoms γ (List.mem_append_left _ hγ))]
            exact hΓ _ (List.mem_map_of_mem hγ)
          exact ⟨rsuvSigmaB0ToS11 δ, List.mem_map_of_mem hδ, by
            rw [satIdxArithAtom_rsuvSigmaB0ToS11 uenv L δ
              (hatoms δ (List.mem_append_right _ hδ))]
            exact hδt⟩)
  | _, _, .ind x t φ hfresh π₀ πs => by
      have h0 := v0_to_s11Sharp_rsuv π₀
      have hs := v0_to_s11Sharp_rsuv πs
      dsimp only [List.map] at h0 hs ⊢
      rw [rsuvSigmaB0ToS11_substNum] at h0 hs ⊢
      exact .lind x (rsuvNumTerm t) (rsuvSigmaB0ToS11 φ)
        ⟨fun γ' hγ' => by
           obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hγ'
           rw [uMaxVar_rsuvSigmaB0ToS11]; exact hfresh.1 γ hγ,
         fun δ' hδ' => by
           obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp hδ'
           rw [uMaxVar_rsuvSigmaB0ToS11]; exact hfresh.2 δ hδ⟩
        h0 hs

/-- **Backward Sharply-Bounded RSUV Proof Compiler (`s11Sharp_to_v0_rsuv`):**
Every single-sorted `S11SharpProof Γ Δ` compiles constructively to a two-sorted `V⁰` proof
`V0Proof (Γ.map rsuvS11ToV0) (Δ.map rsuvS11ToV0)` (`[propext, Quot.sound]`). -/
def s11Sharp_to_v0_rsuv : ∀ {Γ Δ : List S11Form},
    S11SharpProof Γ Δ → V0Proof (Γ.map rsuvS11ToV0) (Δ.map rsuvS11ToV0)
  | _, _, .ax φ => .ax (rsuvS11ToV0 φ)
  | _, _, .weakL φ π => .weakL (rsuvS11ToV0 φ) (s11Sharp_to_v0_rsuv π)
  | _, _, .weakR φ π => .weakR (rsuvS11ToV0 φ) (s11Sharp_to_v0_rsuv π)
  | _, _, .contrL φ π => .contrL (rsuvS11ToV0 φ) (s11Sharp_to_v0_rsuv π)
  | _, _, .contrR φ π => .contrR (rsuvS11ToV0 φ) (s11Sharp_to_v0_rsuv π)
  | _, _, @S11SharpProof.exchL Γ₁ Γ₂ Δ φ ψ π => by
      have h := s11Sharp_to_v0_rsuv π
      simp only [List.map_append, List.map_cons] at h ⊢
      exact .exchL (rsuvS11ToV0 φ) (rsuvS11ToV0 ψ) h
  | _, _, @S11SharpProof.exchR Γ Δ₁ Δ₂ φ ψ π => by
      have h := s11Sharp_to_v0_rsuv π
      simp only [List.map_append, List.map_cons] at h ⊢
      exact .exchR (rsuvS11ToV0 φ) (rsuvS11ToV0 ψ) h
  | _, _, .cut φ p₁ p₂ =>
      .cut (rsuvS11ToV0 φ) (s11Sharp_to_v0_rsuv p₁) (s11Sharp_to_v0_rsuv p₂)
  | _, _, .botL => .constFalseL
  | _, _, .topR => .constTrueR
  | _, _, .negL φ π => .negL (rsuvS11ToV0 φ) (s11Sharp_to_v0_rsuv π)
  | _, _, .negR φ π => .negR (rsuvS11ToV0 φ) (s11Sharp_to_v0_rsuv π)
  | _, _, .conjL₁ φ ψ π => .andL₁ (rsuvS11ToV0 φ) (rsuvS11ToV0 ψ) (s11Sharp_to_v0_rsuv π)
  | _, _, .conjL₂ φ ψ π => .andL₂ (rsuvS11ToV0 φ) (rsuvS11ToV0 ψ) (s11Sharp_to_v0_rsuv π)
  | _, _, .conjR φ ψ p₁ p₂ =>
      .andR (rsuvS11ToV0 φ) (rsuvS11ToV0 ψ) (s11Sharp_to_v0_rsuv p₁) (s11Sharp_to_v0_rsuv p₂)
  | _, _, .disjL φ ψ p₁ p₂ =>
      .orL (rsuvS11ToV0 φ) (rsuvS11ToV0 ψ) (s11Sharp_to_v0_rsuv p₁) (s11Sharp_to_v0_rsuv p₂)
  | _, _, .disjR₁ φ ψ π => .orR₁ (rsuvS11ToV0 φ) (rsuvS11ToV0 ψ) (s11Sharp_to_v0_rsuv π)
  | _, _, .disjR₂ φ ψ π => .orR₂ (rsuvS11ToV0 φ) (rsuvS11ToV0 ψ) (s11Sharp_to_v0_rsuv π)
  | _, _, .bAllSharpL x b s φ π => by
      have h := s11Sharp_to_v0_rsuv π
      dsimp only [List.map] at h ⊢
      rw [rsuvS11ToV0_substUVar] at h
      exact .bAllL x b.toNumTerm s.toNumTerm (rsuvS11ToV0 φ) h
  | _, _, .bAllSharpR x b φ hfresh π =>
      .bAllR x b.toNumTerm (rsuvS11ToV0 φ)
        ⟨by rw [maxVar_toNumTerm]; exact hfresh.1,
         fun γ' hγ' => by
           obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hγ'
           rw [maxVar_rsuvS11ToV0]; exact hfresh.2.1 γ hγ,
         fun δ' hδ' => by
           obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp hδ'
           rw [maxVar_rsuvS11ToV0]; exact hfresh.2.2 δ hδ⟩
        (s11Sharp_to_v0_rsuv π)
  | _, _, .bExSharpL x b φ hfresh π =>
      .bExL x b.toNumTerm (rsuvS11ToV0 φ)
        ⟨by rw [maxVar_toNumTerm]; exact hfresh.1,
         fun γ' hγ' => by
           obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hγ'
           rw [maxVar_rsuvS11ToV0]; exact hfresh.2.1 γ hγ,
         fun δ' hδ' => by
           obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp hδ'
           rw [maxVar_rsuvS11ToV0]; exact hfresh.2.2 δ hδ⟩
        (s11Sharp_to_v0_rsuv π)
  | _, _, .bExSharpR x b s φ π => by
      have h := s11Sharp_to_v0_rsuv π
      dsimp only [List.map] at h ⊢
      rw [rsuvS11ToV0_substUVar] at h
      exact .bExR x b.toNumTerm s.toNumTerm (rsuvS11ToV0 φ) h
  | _, _, .basicAddZero e => .basicAddZero e.toNumTerm
  | _, _, .basicAddSucc e₁ e₂ => .basicAddSucc e₁.toNumTerm e₂.toNumTerm
  | _, _, .basicMulZero e => .basicMulZero e.toNumTerm
  | _, _, .basicMulSucc e₁ e₂ => .basicMulSucc e₁.toNumTerm e₂.toNumTerm
  | _, _, .basicLtZero e => .basicLtZero e.toNumTerm
  | _, _, .basicLtSucc e₁ e₂ => .basicLtSucc e₁.toNumTerm e₂.toNumTerm
  | _, _, .basicLeIff e₁ e₂ => .basicLeIff e₁.toNumTerm e₂.toNumTerm
  | _, _, .basicEqRefl e => .basicEqRefl e.toNumTerm
  | _, _, .basicEqSymm e₁ e₂ => .basicEqSymm e₁.toNumTerm e₂.toNumTerm
  | _, _, .basicEqTrans e₁ e₂ e₃ =>
      .basicEqTrans e₁.toNumTerm e₂.toNumTerm e₃.toNumTerm
  | _, _, .bitLtLen e X => .basicMemLtLen e.toNumTerm X
  | _, _, .bitCong e₁ e₂ X => .basicMemCong e₁.toNumTerm e₂.toNumTerm X
  | _, _, @S11SharpProof.basicIdxArith Γ Δ hatoms hvalid =>
      .basicArith
        (fun φ' hφ' => by
          rw [← List.map_append] at hφ'
          obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hφ'
          exact isArithAtom_rsuvS11ToV0 φ (hatoms φ hφ))
        (fun ρ L hΓ => by
          obtain ⟨δ, hδ, hδt⟩ := hvalid ρ L fun γ hγ => by
            rw [← satArithAtom_rsuvS11ToV0 ρ L γ (hatoms γ (List.mem_append_left _ hγ))]
            exact hΓ _ (List.mem_map_of_mem hγ)
          exact ⟨rsuvS11ToV0 δ, List.mem_map_of_mem hδ, by
            rw [satArithAtom_rsuvS11ToV0 ρ L δ (hatoms δ (List.mem_append_right _ hδ))]
            exact hδt⟩)
  | _, _, .lind x e φ hfresh π₀ πs => by
      have h0 := s11Sharp_to_v0_rsuv π₀
      have hs := s11Sharp_to_v0_rsuv πs
      dsimp only [List.map] at h0 hs ⊢
      rw [rsuvS11ToV0_substUVar] at h0 hs ⊢
      exact .ind x e.toNumTerm (rsuvS11ToV0 φ)
        ⟨fun γ' hγ' => by
           obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hγ'
           rw [maxVar_rsuvS11ToV0]; exact hfresh.1 γ hγ,
         fun δ' hδ' => by
           obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp hδ'
           rw [maxVar_rsuvS11ToV0]; exact hfresh.2 δ hδ⟩
        h0 hs

/-- **Soundness of `S11SharpProof` (`[propext, Quot.sound]`):**
Every `S11SharpProof Γ Δ` holds under every single-sorted environment `(uenv, cenv)`. -/
theorem s11Sharp_sound {Γ Δ : List S11Form} (π : S11SharpProof Γ Δ)
    (uenv cenv : Nat → Nat) (hΓ : ∀ γ ∈ Γ, γ.eval uenv cenv = true) :
    ∃ δ ∈ Δ, δ.eval uenv cenv = true := by
  let σ : Nat → Word := fun X => decodeWordRSUV (cenv X)
  have hΓ_v0 : ∀ γ' ∈ Γ.map rsuvS11ToV0, satSigmaB0 uenv σ γ' = true := by
    intro γ' hγ'
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hγ'
    rw [← eval_rsuvSigmaB0ToS11 (rsuvS11ToV0 γ) uenv cenv, rsuvSigmaB0ToS11_rsuvS11ToV0]
    exact hΓ γ hγ
  obtain ⟨δ', hδ', hδ't⟩ := v0Proof_sound (s11Sharp_to_v0_rsuv π) uenv σ hΓ_v0
  obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp hδ'
  rw [← eval_rsuvSigmaB0ToS11 (rsuvS11ToV0 δ) uenv cenv, rsuvSigmaB0ToS11_rsuvS11ToV0] at hδ't
  exact ⟨δ, hδ, hδ't⟩

/-- **Theorem 1A (`v0_to_s11_rsuv` — Forward Level-0 RSUV Proof Compiler `V⁰ → S¹₁`):**
Every two-sorted `V⁰` `Σ^B_1` derivation `V0SigmaB1Proof L Γ Δ` compiles constructively to a
single-sorted `S¹₁` derivation `S11Proof` of its RSUV translation (`[propext, Quot.sound]`). -/
def v0_to_s11_rsuv : ∀ {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form},
    V0SigmaB1Proof L Γ Δ →
    S11Proof (L.map fun p => (p.1, rsuvNumTerm p.2)) (Γ.map rsuvSigmaB0ToS11) (Δ.map rsuvSigmaB1ToS11)
  | _, _, _, @V0SigmaB1Proof.ofV0 _ _ Δ₀ π => by
      have h : (Δ₀.map rsuvSigmaB0ToS11).map S11Sigma1Form.s0 = (Δ₀.map SigmaB1Form.s0).map rsuvSigmaB1ToS11 := by
        simp only [List.map_map]; rfl
      exact h ▸ S11Proof.ofSharp (v0_to_s11Sharp_rsuv π)
  | _, _, _, .weakL φ π => .weakL (rsuvSigmaB0ToS11 φ) (v0_to_s11_rsuv π)
  | _, _, _, .weakR δ π => .weakR (rsuvSigmaB1ToS11 δ) (v0_to_s11_rsuv π)
  | _, _, _, .contrL φ π => .contrL (rsuvSigmaB0ToS11 φ) (v0_to_s11_rsuv π)
  | _, _, _, .contrR δ π => .contrR (rsuvSigmaB1ToS11 δ) (v0_to_s11_rsuv π)
  | _, _, _, @V0SigmaB1Proof.exchL L Γ₁ Γ₂ Δ φ ψ π => by
      have h := v0_to_s11_rsuv π
      simp only [List.map_append, List.map_cons] at h ⊢
      exact .exchL (rsuvSigmaB0ToS11 φ) (rsuvSigmaB0ToS11 ψ) h
  | _, _, _, @V0SigmaB1Proof.exchR L Γ Δ₁ Δ₂ δ₁ δ₂ π => by
      have h := v0_to_s11_rsuv π
      simp only [List.map_append, List.map_cons] at h ⊢
      exact .exchR (rsuvSigmaB1ToS11 δ₁) (rsuvSigmaB1ToS11 δ₂) h
  | L, _, _, .comp _ Y i t θ htY hθY hi =>
      .comp (L.map fun p => (p.1, rsuvNumTerm p.2)) Y i (rsuvNumTerm t) (rsuvSigmaB0ToS11 θ)
        (by rw [hasCodeVar_rsuvNumTerm]; exact htY)
        (by rw [hasCodeVar_rsuvSigmaB0ToS11]; exact hθY)
        (by rw [uMaxVar_rsuvNumTerm]; exact hi)
  | _, _, _, .exStrR Y F φ π => by
      have h := v0_to_s11_rsuv π
      dsimp only [List.map, rsuvSigmaB1ToS11] at h ⊢
      rw [rsuvSigmaB0ToS11_substStr] at h
      exact .exCodeR Y (rsuvStrDefToS11 F) (rsuvSigmaB0ToS11 φ) h
  | _, _, _, .cutSigmaB0 φ p₁ p₂ =>
      .cutS0 (rsuvSigmaB0ToS11 φ) (v0_to_s11_rsuv p₁) (v0_to_s11_rsuv p₂)
  | _, _, _, .cutSigmaB1 Y t ψ htY hLY hΓY hΔY p₁ p₂ =>
      .cutSigma1 Y (rsuvNumTerm t) (rsuvSigmaB0ToS11 ψ)
        (by rw [hasCodeVar_rsuvNumTerm]; exact htY)
        (fun p' hp' => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
          exact ⟨(hLY p hp).1, by rw [hasCodeVar_rsuvNumTerm]; exact (hLY p hp).2⟩)
        (fun γ' hγ' => by
          obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hγ'
          rw [hasCodeVar_rsuvSigmaB0ToS11]; exact hΓY γ hγ)
        (fun δ' hδ' => by
          obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp hδ'
          rw [hasCodeVar_rsuvSigmaB1ToS11]; exact hΔY δ hδ)
        (v0_to_s11_rsuv p₁) (v0_to_s11_rsuv p₂)

/-- **Theorem 1B (`s11_to_v0_rsuv` — Backward Level-0 RSUV Proof Compiler `S¹₁ → V⁰`):**
Every single-sorted `S¹₁` derivation `S11Proof L Γ Δ` compiles constructively to a two-sorted
`V⁰` `Σ^B_1` derivation `V0SigmaB1Proof` of its inverse RSUV translation (`[propext, Quot.sound]`). -/
def s11_to_v0_rsuv : ∀ {L : List (Nat × S11Idx)} {Γ : List S11Form} {Δ : List S11Sigma1Form},
    S11Proof L Γ Δ →
    V0SigmaB1Proof (L.map fun p => (p.1, p.2.toNumTerm)) (Γ.map rsuvS11ToV0) (Δ.map rsuvS11Sigma1ToV0)
  | _, _, _, @S11Proof.ofSharp _ _ Δ₀ π => by
      have h : (Δ₀.map rsuvS11ToV0).map SigmaB1Form.s0 = (Δ₀.map S11Sigma1Form.s0).map rsuvS11Sigma1ToV0 := by
        simp only [List.map_map]; rfl
      exact h ▸ V0SigmaB1Proof.ofV0 (s11Sharp_to_v0_rsuv π)
  | _, _, _, .weakL φ π => .weakL (rsuvS11ToV0 φ) (s11_to_v0_rsuv π)
  | _, _, _, .weakR δ π => .weakR (rsuvS11Sigma1ToV0 δ) (s11_to_v0_rsuv π)
  | _, _, _, .contrL φ π => .contrL (rsuvS11ToV0 φ) (s11_to_v0_rsuv π)
  | _, _, _, .contrR δ π => .contrR (rsuvS11Sigma1ToV0 δ) (s11_to_v0_rsuv π)
  | _, _, _, @S11Proof.exchL L Γ₁ Γ₂ Δ φ ψ π => by
      have h := s11_to_v0_rsuv π
      simp only [List.map_append, List.map_cons] at h ⊢
      exact .exchL (rsuvS11ToV0 φ) (rsuvS11ToV0 ψ) h
  | _, _, _, @S11Proof.exchR L Γ Δ₁ Δ₂ δ₁ δ₂ π => by
      have h := s11_to_v0_rsuv π
      simp only [List.map_append, List.map_cons] at h ⊢
      exact .exchR (rsuvS11Sigma1ToV0 δ₁) (rsuvS11Sigma1ToV0 δ₂) h
  | L, _, _, .comp _ Y i e θ heY hθY hi =>
      .comp (L.map fun p => (p.1, p.2.toNumTerm)) Y i e.toNumTerm (rsuvS11ToV0 θ)
        (by rw [hasStrVar_toNumTerm]; exact heY)
        (by rw [hasStrVar_rsuvS11ToV0]; exact hθY)
        (by rw [maxVar_toNumTerm]; exact hi)
  | _, _, _, .exCodeR Y D φ π => by
      have h := s11_to_v0_rsuv π
      dsimp only [List.map, rsuvS11Sigma1ToV0] at h ⊢
      rw [rsuvS11ToV0_substCodeDef] at h
      exact .exStrR Y (rsuvCodeDefToV0 D) (rsuvS11ToV0 φ) h
  | _, _, _, .cutS0 φ p₁ p₂ =>
      .cutSigmaB0 (rsuvS11ToV0 φ) (s11_to_v0_rsuv p₁) (s11_to_v0_rsuv p₂)
  | _, _, _, .cutSigma1 Y e ψ heY hLY hΓY hΔY p₁ p₂ =>
      .cutSigmaB1 Y e.toNumTerm (rsuvS11ToV0 ψ)
        (by rw [hasStrVar_toNumTerm]; exact heY)
        (fun p' hp' => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
          exact ⟨(hLY p hp).1, by rw [hasStrVar_toNumTerm]; exact (hLY p hp).2⟩)
        (fun γ' hγ' => by
          obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hγ'
          rw [hasStrVar_rsuvS11ToV0]; exact hΓY γ hγ)
        (fun δ' hδ' => by
          obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp hδ'
          rw [hasStrVar_rsuvS11Sigma1ToV0]; exact hΔY δ hδ)
        (s11_to_v0_rsuv p₁) (s11_to_v0_rsuv p₂)

/-- **Soundness of `S11Proof` (`[propext, Quot.sound]`):**
Every `S11Proof L Γ Δ` is sound on `(uenv, cenv)` whenever `cenv` satisfies the declared code-length
constraints `L` and hypotheses `Γ`. -/
theorem s11_sound {L : List (Nat × S11Idx)} {Γ : List S11Form} {Δ : List S11Sigma1Form}
    (π : S11Proof L Γ Δ) (uenv cenv : Nat → Nat)
    (hL : ∀ p ∈ L, bitLen (cenv p.1 / 2) = p.2.eval uenv cenv)
    (hΓ : ∀ γ ∈ Γ, γ.eval uenv cenv = true) :
    ∃ δ ∈ Δ, δ.Sat uenv cenv := by
  let σ : Nat → Word := fun X => decodeWordRSUV (cenv X)
  let r := extractV0Witness (s11_to_v0_rsuv π)
  have hL_v0 : ∀ p' ∈ L.map (fun p => (p.1, p.2.toNumTerm)), (σ p'.1).length = p'.2.eval uenv σ := by
    intro p' hp'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
    dsimp only [σ]
    rw [length_decodeWordRSUV, hL p hp, S11Idx.eval_eq_evalLen, ← evalLen_toNumTerm]
    dsimp only [NumTerm.eval]
    congr 1; funext X; exact (length_decodeWordRSUV (cenv X)).symm
  have hΓ_v0 : ∀ γ' ∈ Γ.map rsuvS11ToV0, satSigmaB0 uenv σ γ' = true := by
    intro γ' hγ'
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hγ'
    rw [← eval_rsuvSigmaB0ToS11 (rsuvS11ToV0 γ) uenv cenv, rsuvSigmaB0ToS11_rsuvS11ToV0]
    exact hΓ γ hγ
  have hw := r.2 uenv σ hL_v0 hΓ_v0
  have hex : ∀ (Δ₀ : List S11Sigma1Form) (W : WitnessList (Δ₀.map rsuvS11Sigma1ToV0)),
      satWitnessed uenv σ (Δ₀.map rsuvS11Sigma1ToV0) W → ∃ δ ∈ Δ₀, δ.Sat uenv cenv := by
    intro Δ₀
    induction Δ₀ with
    | nil => intro _ h; exact False.elim h
    | cons δ Δ₀ ih =>
        cases δ with
        | s0 φ =>
            intro W h
            rcases h with hφ | hrest
            · refine ⟨.s0 φ, List.mem_cons_self, ?_⟩
              rw [← eval_rsuvSigmaB0ToS11 (rsuvS11ToV0 φ) uenv cenv, rsuvSigmaB0ToS11_rsuvS11ToV0] at hφ
              exact hφ
            · obtain ⟨δ', hδ', hsat⟩ := ih W hrest
              exact ⟨δ', List.mem_cons_of_mem _ hδ', hsat⟩
        | exStrCode Y e φ =>
            intro ⟨F, W⟩ h
            rcases h with hφ | hrest
            · refine ⟨.exStrCode Y e φ, List.mem_cons_self, ?_⟩
              let w := F.1.eval uenv σ
              let y := encodeWordRSUV w
              refine ⟨y, encodeWordRSUV_pos w, ?_, ?_⟩
              · rw [show bitLen (y / 2) = w.length by
                  dsimp only [y, encodeWordRSUV]; exact bitLen_half_encodeStrNat _ _]
                rw [SigmaB0StrDef.eval_length, F.2]
                dsimp only [NumTerm.eval]
                rw [evalLen_toNumTerm, S11Idx.eval_eq_evalLen]
                congr 1; funext X; exact length_decodeWordRSUV (cenv X)
              · rw [← rsuvSigmaB0ToS11_rsuvS11ToV0 φ, eval_rsuvSigmaB0ToS11]
                have hupd : (fun X => decodeWordRSUV (updateEnv cenv Y y X)) = updateEnv σ Y w := by
                  funext X
                  rcases Decidable.em (X = Y) with hXY | hXY
                  · subst hXY; rw [updateEnv_same, updateEnv_same]; exact decodeWordRSUV_encodeWordRSUV w
                  · rw [updateEnv_ne _ _ hXY, updateEnv_ne _ _ hXY]
                rw [hupd]; exact hφ
            · obtain ⟨δ', hδ', hsat⟩ := ih W hrest
              exact ⟨δ', List.mem_cons_of_mem _ hδ', hsat⟩
  exact hex Δ r.1 hw

private theorem list_map_inv {α β : Type} (f : α → β) (g : β → α) (hfg : ∀ x, g (f x) = x) :
    ∀ xs : List α, (xs.map f).map g = xs
  | [] => rfl
  | x :: xs => congrArg₂ List.cons (hfg x) (list_map_inv f g hfg xs)

/-- **Theorem 1 (`v0_rsuv_iff_s11` — Exact Bidirectional Level-0 RSUV Isomorphism `V⁰ ≃_{RSUV} S¹₁`):**
1. Sharply bounded level:
   `Nonempty (V0Proof Γ Δ) ↔ Nonempty (S11SharpProof (Γ.map rsuvSigmaB0ToS11) (Δ.map rsuvSigmaB0ToS11))`,
   and `Nonempty (S11SharpProof Γ' Δ') ↔ Nonempty (V0Proof (Γ'.map rsuvS11ToV0) (Δ'.map rsuvS11ToV0))`.
2. `Σ^B_1` / `Σ^b_1` comprehension level: `Nonempty (V0SigmaB1Proof L Γ Δ₁) ↔ Nonempty (S11Proof ...)`,
   and `Nonempty (S11Proof L' Γ' Δ₁') ↔ Nonempty (V0SigmaB1Proof ...)`. -/
theorem v0_rsuv_iff_s11 :
    (∀ Γ Δ : List SigmaB0Form,
      Nonempty (V0Proof Γ Δ) ↔
        Nonempty (S11SharpProof (Γ.map rsuvSigmaB0ToS11) (Δ.map rsuvSigmaB0ToS11))) ∧
    (∀ Γ' Δ' : List S11Form,
      Nonempty (S11SharpProof Γ' Δ') ↔
        Nonempty (V0Proof (Γ'.map rsuvS11ToV0) (Δ'.map rsuvS11ToV0))) ∧
    (∀ (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form) (Δ : List SigmaB1Form),
      Nonempty (V0SigmaB1Proof L Γ Δ) ↔
        Nonempty (S11Proof (L.map fun p => (p.1, rsuvNumTerm p.2))
          (Γ.map rsuvSigmaB0ToS11) (Δ.map rsuvSigmaB1ToS11))) ∧
    (∀ (L' : List (Nat × S11Idx)) (Γ' : List S11Form) (Δ' : List S11Sigma1Form),
      Nonempty (S11Proof L' Γ' Δ') ↔
        Nonempty (V0SigmaB1Proof (L'.map fun p => (p.1, p.2.toNumTerm))
          (Γ'.map rsuvS11ToV0) (Δ'.map rsuvS11Sigma1ToV0))) := by
  refine ⟨fun Γ Δ => ⟨fun ⟨π⟩ => ⟨v0_to_s11Sharp_rsuv π⟩, fun ⟨π⟩ => ?_⟩,
          fun Γ' Δ' => ⟨fun ⟨π⟩ => ⟨s11Sharp_to_v0_rsuv π⟩, fun ⟨π⟩ => ?_⟩,
          fun L Γ Δ => ⟨fun ⟨π⟩ => ⟨v0_to_s11_rsuv π⟩, fun ⟨π⟩ => ?_⟩,
          fun L' Γ' Δ' => ⟨fun ⟨π⟩ => ⟨s11_to_v0_rsuv π⟩, fun ⟨π⟩ => ?_⟩⟩
  · have h := s11Sharp_to_v0_rsuv π
    rw [list_map_inv _ _ rsuvS11ToV0_rsuvSigmaB0ToS11,
      list_map_inv _ _ rsuvS11ToV0_rsuvSigmaB0ToS11] at h
    exact ⟨h⟩
  · have h := v0_to_s11Sharp_rsuv π
    rw [list_map_inv _ _ rsuvSigmaB0ToS11_rsuvS11ToV0,
      list_map_inv _ _ rsuvSigmaB0ToS11_rsuvS11ToV0] at h
    exact ⟨h⟩
  · have h := s11_to_v0_rsuv π
    rw [list_map_inv _ _ (fun p => Prod.ext rfl (toNumTerm_rsuvNumTerm p.2)),
      list_map_inv _ _ rsuvS11ToV0_rsuvSigmaB0ToS11,
      list_map_inv _ _ rsuvS11Sigma1ToV0_rsuvSigmaB1ToS11] at h
    exact ⟨h⟩
  · have h := v0_to_s11_rsuv π
    rw [list_map_inv _ _ (fun p => Prod.ext rfl (rsuvNumTerm_toNumTerm p.2)),
      list_map_inv _ _ rsuvSigmaB0ToS11_rsuvS11ToV0,
      list_map_inv _ _ rsuvSigmaB1ToS11_rsuvS11Sigma1ToV0] at h
    exact ⟨h⟩


/-! ## Section 2: Level-1 Bidirectional RSUV Proof Compiler (`V¹ ≃_{RSUV} S¹₂`) -/

/-- Cook–Nguyen two-sorted `V¹` sequent calculus (`2-BASIC + Σ^B_0-COMP + Σ^B_1-IND` on lengths). -/
abbrev CookNguyenV1Proof := V12Proof

/-! ### Simultaneous Substitution, `S12RsuvAx`, and Deriving `Σ₁ᵇ-LIND` from `Σ₁ᵇ-PIND` -/

private theorem map_bussForm_subst_lift_rename {c₁ c₂ : Nat}
    (σ : Fin c₁ → PV1Term false c₂) (l : List (BussForm c₁)) :
    (l.map (·.rename Fin.succ)).map (·.subst (liftSubst σ)) =
      (l.map (·.subst σ)).map (·.rename Fin.succ) := by
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun φ _ => bussForm_subst_liftSubst_rename_succ σ φ

/-- Simultaneous `PV₁` term substitution on `FullS12ProofAx Ax` for any `BasicAxSpec Ax`. -/
theorem fullS12ProofAx_subst {Ax : ∀ ctx, BussForm ctx → Prop} (hAx : BasicAxSpec Ax)
    {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂) {Γ Δ : List (BussForm c₁)}
    (π : FullS12ProofAx Ax Γ Δ) :
    FullS12ProofAx Ax (Γ.map (·.subst σ)) (Δ.map (·.subst σ)) := by
  induction π generalizing c₂ with
  | ax h1 h2 => exact .ax (List.mem_map_of_mem h1) (List.mem_map_of_mem h2)
  | basicAx hax hm => exact .basicAx (hAx.subst σ hax) (List.mem_map_of_mem hm)
  | botL h => exact .botL (by simpa [BussForm.subst] using List.mem_map_of_mem (f := (·.subst σ)) h)
  | topR h => exact .topR (by simpa [BussForm.subst] using List.mem_map_of_mem (f := (·.subst σ)) h)
  | weaken hΓ hΔ _ ih =>
      exact .weaken
        (fun γ hγ => let ⟨φ, hφ, heq⟩ := List.mem_map.mp hγ; heq ▸ List.mem_map_of_mem (hΓ φ hφ))
        (fun δ hδ => let ⟨φ, hφ, heq⟩ := List.mem_map.mp hδ; heq ▸ List.mem_map_of_mem (hΔ φ hφ))
        (ih σ)
  | eqRefl t h =>
      exact .eqRefl (t.subst σ) (by simpa [BussForm.subst] using List.mem_map_of_mem (f := (·.subst σ)) h)
  | eqSubst t₁ t₂ φ hφ =>
      simp only [List.map_cons, BussForm.subst, bussForm_subst_substOne]
      exact .eqSubst (t₁.subst σ) (t₂.subst σ) (φ.subst (liftSubst σ)) (by rwa [isSigma1b_subst])
  | negL _ ih => exact .negL (ih σ)
  | negR _ ih => exact .negR (ih σ)
  | conjL _ ih => exact .conjL (ih σ)
  | conjR _ _ ih1 ih2 => exact .conjR (ih1 σ) (ih2 σ)
  | disjL _ _ ih1 ih2 => exact .disjL (ih1 σ) (ih2 σ)
  | disjR _ ih => exact .disjR (ih σ)
  | implL _ _ ih1 ih2 => exact .implL (ih1 σ) (ih2 σ)
  | implR _ ih => exact .implR (ih σ)
  | cut A _ _ ih1 ih2 => exact .cut (A.subst σ) (ih1 σ) (ih2 σ)
  | exBL _ ih =>
      have hsub := ih (liftSubst σ)
      simp only [List.map_cons, BussForm.subst, PV1Term.subst, liftSubst,
        pv1Term_subst_liftSubst_rename_succ, map_bussForm_subst_lift_rename] at hsub ⊢
      exact .exBL hsub
  | exBR u _ _ ih1 ih2 =>
      have h1 := ih1 σ; have h2 := ih2 σ
      simp only [List.map_cons, BussForm.subst, bussForm_subst_substOne] at h1 h2 ⊢
      exact .exBR (u.subst σ) h1 h2
  | allBL u _ _ ih1 ih2 =>
      have h1 := ih1 σ; have h2 := ih2 σ
      simp only [List.map_cons, BussForm.subst, bussForm_subst_substOne] at h1 h2 ⊢
      exact .allBL (u.subst σ) h1 h2
  | allBR _ ih =>
      have hsub := ih (liftSubst σ)
      simp only [List.map_cons, BussForm.subst, PV1Term.subst, liftSubst,
        pv1Term_subst_liftSubst_rename_succ, map_bussForm_subst_lift_rename] at hsub ⊢
      exact .allBR hsub
  | exSharpL _ ih =>
      have hsub := ih (liftSubst σ)
      simp only [List.map_cons, BussForm.subst, PV1Term.subst, liftSubst, bitLenTerm_subst,
        pv1Term_subst_liftSubst_rename_succ, map_bussForm_subst_lift_rename] at hsub ⊢
      exact .exSharpL hsub
  | exSharpR u _ _ ih1 ih2 =>
      have h1 := ih1 σ; have h2 := ih2 σ
      simp only [List.map_cons, BussForm.subst, bitLenTerm_subst, bussForm_subst_substOne] at h1 h2 ⊢
      exact .exSharpR (u.subst σ) h1 h2
  | allSharpL u _ _ ih1 ih2 =>
      have h1 := ih1 σ; have h2 := ih2 σ
      simp only [List.map_cons, BussForm.subst, bitLenTerm_subst, bussForm_subst_substOne] at h1 h2 ⊢
      exact .allSharpL (u.subst σ) h1 h2
  | allSharpR _ ih =>
      have hsub := ih (liftSubst σ)
      simp only [List.map_cons, BussForm.subst, PV1Term.subst, liftSubst, bitLenTerm_subst,
        pv1Term_subst_liftSubst_rename_succ, map_bussForm_subst_lift_rename] at hsub ⊢
      exact .allSharpR hsub
  | pind φ t hφ _ _ ih1 ih2 =>
      have h1 := ih1 σ; have h2 := ih2 (liftSubst σ)
      simp only [List.map_cons, zeroTerm_subst, halfTerm_subst, PV1Term.subst, liftSubst,
        bussForm_subst_substOne, bussForm_subst_substZeroInPlace,
        map_bussForm_subst_lift_rename] at h1 h2 ⊢
      exact .pind (φ.subst (liftSubst σ)) (t.subst σ) (by rwa [isSigma1b_subst]) h1 h2

/-- Variable renaming on `FullS12ProofAx Ax` for any `BasicAxSpec Ax`. -/
theorem fullS12ProofAx_rename {Ax : ∀ ctx, BussForm ctx → Prop} (hAx : BasicAxSpec Ax)
    {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) {Γ Δ : List (BussForm c₁)}
    (π : FullS12ProofAx Ax Γ Δ) :
    FullS12ProofAx Ax (Γ.map (·.rename r)) (Δ.map (·.rename r)) := by
  have h := fullS12ProofAx_subst hAx (fun i => .var (r i)) π
  have heq : ∀ l : List (BussForm c₁), l.map (·.subst (fun i => .var (r i))) = l.map (·.rename r) :=
    fun l => List.map_congr_left fun φ _ => bussForm_subst_of_rename r φ
  rwa [heq, heq] at h

/-- Axiom monotonicity on `FullS12ProofAx`: `Ax₁ ⊆ Ax₂` lifts derivations. -/
theorem fullS12ProofAx_mapAx {Ax₁ Ax₂ : ∀ ctx, BussForm ctx → Prop}
    (himp : ∀ {c} {φ : BussForm c}, Ax₁ c φ → Ax₂ c φ)
    {ctx : Nat} {Γ Δ : List (BussForm ctx)} (π : FullS12ProofAx Ax₁ Γ Δ) :
    FullS12ProofAx Ax₂ Γ Δ := by
  induction π with
  | ax h1 h2 => exact .ax h1 h2
  | basicAx hax hm => exact .basicAx (himp hax) hm
  | botL h => exact .botL h
  | topR h => exact .topR h
  | weaken hΓ hΔ _ ih => exact .weaken hΓ hΔ ih
  | eqRefl t h => exact .eqRefl t h
  | eqSubst t₁ t₂ φ hφ => exact .eqSubst t₁ t₂ φ hφ
  | negL _ ih => exact .negL ih
  | negR _ ih => exact .negR ih
  | conjL _ ih => exact .conjL ih
  | conjR _ _ ih1 ih2 => exact .conjR ih1 ih2
  | disjL _ _ ih1 ih2 => exact .disjL ih1 ih2
  | disjR _ ih => exact .disjR ih
  | implL _ _ ih1 ih2 => exact .implL ih1 ih2
  | implR _ ih => exact .implR ih
  | cut A _ _ ih1 ih2 => exact .cut A ih1 ih2
  | exBL _ ih => exact .exBL ih
  | exBR u _ _ ih1 ih2 => exact .exBR u ih1 ih2
  | allBL u _ _ ih1 ih2 => exact .allBL u ih1 ih2
  | allBR _ ih => exact .allBR ih
  | exSharpL _ ih => exact .exSharpL ih
  | exSharpR u _ _ ih1 ih2 => exact .exSharpR u ih1 ih2
  | allSharpL u _ _ ih1 ih2 => exact .allSharpL u ih1 ih2
  | allSharpR _ ih => exact .allSharpR ih
  | pind φ t hφ _ _ ih1 ih2 => exact .pind φ t hφ ih1 ih2

private theorem evalTermPure_substOne_cons {ctx : Nat} (ρ : Fin ctx → Nat) (u : PV1Term false ctx) :
    (fun i => evalTermPure ρ (substOne u i)) = consEnv (evalTermPure ρ u) ρ := by
  funext i; cases i using Fin.cases <;> rfl

/-- Standard-model soundness of `FullS12ProofAx Ax` for any `Σ₀ᵇ`-sound axiom family `Ax`. -/
theorem fullS12Ax_sound {Ax : ∀ ctx, BussForm ctx → Prop}
    (hS0 : ∀ {c} {φ : BussForm c}, Ax c φ → IsSigma0b φ = true)
    (hSound : ∀ {c} (ρ : Fin c → Nat) {φ : BussForm c}, Ax c φ → evalSigma0b ρ φ = true)
    {ctx : Nat} {Γ Δ : List (BussForm ctx)} (π : FullS12ProofAx Ax Γ Δ) :
    ∀ ρ : Fin ctx → Nat, (∀ γ ∈ Γ, Sat ρ γ) → ∃ δ ∈ Δ, Sat ρ δ := by
  induction π with
  | ax h1 h2 => exact fun ρ hΓ => ⟨_, h2, hΓ _ h1⟩
  | basicAx hax hm => exact fun ρ _ => ⟨_, hm, (evalSigma0b_iff_sat ρ (hS0 hax)).mp (hSound ρ hax)⟩
  | botL h => exact fun ρ hΓ => False.elim (hΓ .bot h)
  | topR h => exact fun _ _ => ⟨.top, h, trivial⟩
  | weaken hΓ hΔ _ ih =>
      exact fun ρ h => let ⟨δ, hδ, hs⟩ := ih ρ (fun γ m => h γ (hΓ γ m)); ⟨δ, hΔ δ hδ, hs⟩
  | eqRefl t h => exact fun _ _ => ⟨.eq t t, h, rfl⟩
  | eqSubst t₁ t₂ φ _ =>
      intro ρ h
      have heq : evalTermPure ρ t₁ = evalTermPure ρ t₂ := h _ List.mem_cons_self
      have h1 : Sat ρ (φ.subst (substOne t₁)) := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [sat_subst, evalTermPure_substOne_cons] at h1
      exact ⟨_, List.mem_cons_self, by rw [sat_subst, evalTermPure_substOne_cons, ← heq]; exact h1⟩
  | negL _ ih =>
      intro ρ h
      obtain ⟨δ, hδ, hs⟩ := ih ρ (fun γ m => h γ (List.mem_cons_of_mem _ m))
      exact (List.mem_cons.mp hδ).elim (fun e => False.elim (h _ List.mem_cons_self (e ▸ hs)))
        (fun hr => ⟨δ, hr, hs⟩)
  | @negR _ _ _ A _ ih =>
      intro ρ h
      cases hb : evalBussForm ρ A with
      | true =>
          have hp := (evalBussForm_iff_sat ρ A).mp hb
          obtain ⟨δ, hδ, hs⟩ := ih ρ (fun γ m => (List.mem_cons.mp m).elim (fun e => e ▸ hp) (h γ))
          exact ⟨δ, List.mem_cons_of_mem _ hδ, hs⟩
      | false =>
          exact ⟨_, List.mem_cons_self, fun hp =>
            Bool.noConfusion (hb.symm.trans ((evalBussForm_iff_sat ρ A).mpr hp))⟩
  | conjL _ ih =>
      intro ρ h; obtain ⟨h1, h2⟩ := h _ List.mem_cons_self
      exact ih ρ fun γ m => (List.mem_cons.mp m).elim (fun e => e ▸ h1) fun m' =>
        (List.mem_cons.mp m').elim (fun e => e ▸ h2) (fun m'' => h γ (List.mem_cons_of_mem _ m''))
  | conjR _ _ ih1 ih2 =>
      intro ρ h; obtain ⟨δ₁, hδ₁, s₁⟩ := ih1 ρ h
      rcases List.mem_cons.mp hδ₁ with rfl | hr₁
      · obtain ⟨δ₂, hδ₂, s₂⟩ := ih2 ρ h
        exact (List.mem_cons.mp hδ₂).elim (fun e => ⟨_, List.mem_cons_self, ⟨s₁, e ▸ s₂⟩⟩)
          (fun hr₂ => ⟨δ₂, List.mem_cons_of_mem _ hr₂, s₂⟩)
      · exact ⟨δ₁, List.mem_cons_of_mem _ hr₁, s₁⟩
  | disjL _ _ ih1 ih2 =>
      intro ρ h; rcases h _ List.mem_cons_self with h1 | h2
      · exact ih1 ρ fun γ m => (List.mem_cons.mp m).elim (fun e => e ▸ h1) (fun m' => h γ (List.mem_cons_of_mem _ m'))
      · exact ih2 ρ fun γ m => (List.mem_cons.mp m).elim (fun e => e ▸ h2) (fun m' => h γ (List.mem_cons_of_mem _ m'))
  | disjR _ ih =>
      intro ρ h; obtain ⟨δ, hδ, s⟩ := ih ρ h
      rcases List.mem_cons.mp hδ with rfl | hδ'
      · exact ⟨_, List.mem_cons_self, Or.inl s⟩
      · exact (List.mem_cons.mp hδ').elim (fun e => ⟨_, List.mem_cons_self, Or.inr (e ▸ s)⟩)
          (fun hr => ⟨δ, List.mem_cons_of_mem _ hr, s⟩)
  | implL _ _ ih1 ih2 =>
      intro ρ h; have himp := h _ List.mem_cons_self
      obtain ⟨δ, hδ, s⟩ := ih1 ρ (fun γ m => h γ (List.mem_cons_of_mem _ m))
      exact (List.mem_cons.mp hδ).elim
        (fun e => ih2 ρ fun γ m => (List.mem_cons.mp m).elim (fun e' => e' ▸ himp (e ▸ s))
          (fun m' => h γ (List.mem_cons_of_mem _ m')))
        (fun hr => ⟨δ, hr, s⟩)
  | @implR _ _ _ A _ _ ih =>
      intro ρ h; cases hb : evalBussForm ρ A with
      | true =>
          have hp := (evalBussForm_iff_sat ρ A).mp hb
          obtain ⟨δ, hδ, s⟩ := ih ρ (fun γ m => (List.mem_cons.mp m).elim (fun e => e ▸ hp) (h γ))
          exact (List.mem_cons.mp hδ).elim (fun e => ⟨_, List.mem_cons_self, fun _ => e ▸ s⟩)
            (fun hr => ⟨δ, List.mem_cons_of_mem _ hr, s⟩)
      | false =>
          exact ⟨_, List.mem_cons_self, fun hp =>
            Bool.noConfusion (hb.symm.trans ((evalBussForm_iff_sat ρ A).mpr hp))⟩
  | cut A _ _ ih1 ih2 =>
      intro ρ h; obtain ⟨δ, hδ, s⟩ := ih1 ρ h
      exact (List.mem_cons.mp hδ).elim
        (fun e => ih2 ρ fun γ m => (List.mem_cons.mp m).elim (fun e' => e' ▸ e ▸ s) (h γ))
        (fun hr => ⟨δ, hr, s⟩)
  | exBL _ ih =>
      intro ρ h; obtain ⟨y, hy, hφ⟩ := h _ List.mem_cons_self
      obtain ⟨δ', hδ', s'⟩ := ih (consEnv y ρ) fun γ' m => by
        rcases List.mem_cons.mp m with rfl | m1
        · dsimp only [Sat]; rwa [evalTermPure_rename_succ]
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact hφ
          · obtain ⟨γ, mγ, rfl⟩ := List.mem_map.mp m2; rw [sat_rename]; exact h γ (List.mem_cons_of_mem _ mγ)
      obtain ⟨δ, mδ, rfl⟩ := List.mem_map.mp hδ'; rw [sat_rename] at s'; exact ⟨δ, mδ, s'⟩
  | exBR u _ _ ih1 ih2 =>
      intro ρ h; obtain ⟨δ₁, hδ₁, s₁⟩ := ih1 ρ h
      rcases List.mem_cons.mp hδ₁ with rfl | hr₁
      · obtain ⟨δ₂, hδ₂, s₂⟩ := ih2 ρ h
        rcases List.mem_cons.mp hδ₂ with rfl | hr₂
        · rw [sat_subst, evalTermPure_substOne_cons] at s₂
          exact ⟨_, List.mem_cons_self, ⟨evalTermPure ρ u, s₁, s₂⟩⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ hr₂, s₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hr₁, s₁⟩
  | allBL u _ _ ih1 ih2 =>
      intro ρ h; obtain ⟨δ₁, hδ₁, s₁⟩ := ih1 ρ (fun γ m => h γ (List.mem_cons_of_mem _ m))
      rcases List.mem_cons.mp hδ₁ with rfl | hr₁
      · have hall := h _ List.mem_cons_self (evalTermPure ρ u) s₁
        exact ih2 ρ fun γ m => (List.mem_cons.mp m).elim
          (fun e => e ▸ by rw [sat_subst, evalTermPure_substOne_cons]; exact hall)
          (fun m' => h γ (List.mem_cons_of_mem _ m'))
      · exact ⟨δ₁, hr₁, s₁⟩
  | @allBR _ _ _ t φ _ ih =>
      intro ρ h; cases hb : evalBussForm ρ (.allB t φ) with
      | true => exact ⟨_, List.mem_cons_self, (evalBussForm_iff_sat _ _).mp hb⟩
      | false =>
          dsimp only [evalBussForm] at hb; rw [list_all_eq_false_iff] at hb
          obtain ⟨y, hyr, hyn⟩ := hb; rw [List.mem_range, Nat.lt_succ_iff] at hyr
          obtain ⟨δ', hδ', s'⟩ := ih (consEnv y ρ) fun γ' m => by
            rcases List.mem_cons.mp m with rfl | m1
            · dsimp only [Sat]; rwa [evalTermPure_rename_succ]
            · obtain ⟨γ, mγ, rfl⟩ := List.mem_map.mp m1; rw [sat_rename]; exact h γ mγ
          rcases List.mem_cons.mp hδ' with rfl | hr'
          · exact Bool.noConfusion (hyn ▸ (evalBussForm_iff_sat _ _).mpr s')
          · obtain ⟨δ, mδ, rfl⟩ := List.mem_map.mp hr'
            rw [sat_rename] at s'; exact ⟨δ, List.mem_cons_of_mem _ mδ, s'⟩
  | exSharpL _ ih =>
      intro ρ h; obtain ⟨y, hy, hφ⟩ := h _ List.mem_cons_self
      obtain ⟨δ', hδ', s'⟩ := ih (consEnv y ρ) fun γ' m => by
        rcases List.mem_cons.mp m with rfl | m1
        · dsimp only [Sat]; rwa [evalTermPure_bitLenTerm, evalTermPure_rename_succ]
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact hφ
          · obtain ⟨γ, mγ, rfl⟩ := List.mem_map.mp m2; rw [sat_rename]; exact h γ (List.mem_cons_of_mem _ mγ)
      obtain ⟨δ, mδ, rfl⟩ := List.mem_map.mp hδ'; rw [sat_rename] at s'; exact ⟨δ, mδ, s'⟩
  | exSharpR u _ _ ih1 ih2 =>
      intro ρ h; obtain ⟨δ₁, hδ₁, s₁⟩ := ih1 ρ h
      rcases List.mem_cons.mp hδ₁ with rfl | hr₁
      · obtain ⟨δ₂, hδ₂, s₂⟩ := ih2 ρ h
        rcases List.mem_cons.mp hδ₂ with rfl | hr₂
        · rw [sat_subst, evalTermPure_substOne_cons] at s₂; rw [Sat, evalTermPure_bitLenTerm] at s₁
          exact ⟨_, List.mem_cons_self, ⟨evalTermPure ρ u, s₁, s₂⟩⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ hr₂, s₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hr₁, s₁⟩
  | allSharpL u _ _ ih1 ih2 =>
      intro ρ h; obtain ⟨δ₁, hδ₁, s₁⟩ := ih1 ρ (fun γ m => h γ (List.mem_cons_of_mem _ m))
      rcases List.mem_cons.mp hδ₁ with rfl | hr₁
      · rw [Sat, evalTermPure_bitLenTerm] at s₁
        have hall := h _ List.mem_cons_self (evalTermPure ρ u) s₁
        exact ih2 ρ fun γ m => (List.mem_cons.mp m).elim
          (fun e => e ▸ by rw [sat_subst, evalTermPure_substOne_cons]; exact hall)
          (fun m' => h γ (List.mem_cons_of_mem _ m'))
      · exact ⟨δ₁, hr₁, s₁⟩
  | @allSharpR _ _ _ t φ _ ih =>
      intro ρ h; cases hb : evalBussForm ρ (.allSharp t φ) with
      | true => exact ⟨_, List.mem_cons_self, (evalBussForm_iff_sat _ _).mp hb⟩
      | false =>
          dsimp only [evalBussForm] at hb; rw [list_all_eq_false_iff] at hb
          obtain ⟨y, hyr, hyn⟩ := hb; rw [List.mem_range, Nat.lt_succ_iff] at hyr
          obtain ⟨δ', hδ', s'⟩ := ih (consEnv y ρ) fun γ' m => by
            rcases List.mem_cons.mp m with rfl | m1
            · dsimp only [Sat]; rwa [evalTermPure_bitLenTerm, evalTermPure_rename_succ]
            · obtain ⟨γ, mγ, rfl⟩ := List.mem_map.mp m1; rw [sat_rename]; exact h γ mγ
          rcases List.mem_cons.mp hδ' with rfl | hr'
          · exact Bool.noConfusion (hyn ▸ (evalBussForm_iff_sat _ _).mpr s')
          · obtain ⟨δ, mδ, rfl⟩ := List.mem_map.mp hr'
            rw [sat_rename] at s'; exact ⟨δ, List.mem_cons_of_mem _ mδ, s'⟩
  | @pind _ _ Δ' φ t _ _ _ ih1 ih2 =>
      intro ρ h
      have hrec : ∀ v : Nat, Sat (consEnv v ρ) φ ∨ ∃ δ ∈ Δ', Sat ρ δ := fun v => by
        induction v using Nat.strongRecOn with
        | ind v ihv =>
            cases v with
            | zero =>
                obtain ⟨δ, hδ, s⟩ := ih1 ρ h
                exact (List.mem_cons.mp hδ).elim
                  (fun e => Or.inl (by have hs := e ▸ s; rwa [sat_subst, evalTermPure_substOne_cons] at hs))
                  (fun hr => Or.inr ⟨δ, hr, s⟩)
            | succ m =>
                rcases ihv ((m + 1) / 2) (by omega) with hprev | hside
                · obtain ⟨δ', hδ', s'⟩ := ih2 (consEnv (m + 1) ρ) fun γ' mem => by
                    rcases List.mem_cons.mp mem with rfl | mem1
                    · rw [sat_subst]
                      have henv : (fun i => evalTermPure (consEnv (m + 1) ρ)
                          (substZeroInPlace (halfTerm (.var 0)) i)) = consEnv ((m + 1) / 2) ρ := by
                        funext i; cases i using Fin.cases <;> rfl
                      rwa [henv]
                    · obtain ⟨γ, mγ, rfl⟩ := List.mem_map.mp mem1; rw [sat_rename]; exact h γ mγ
                  rcases List.mem_cons.mp hδ' with rfl | hr'
                  · exact Or.inl s'
                  · obtain ⟨δ, mδ, rfl⟩ := List.mem_map.mp hr'; rw [sat_rename] at s'; exact Or.inr ⟨δ, mδ, s'⟩
                · exact Or.inr hside
      rcases hrec (evalTermPure ρ t) with hv | ⟨δ, hδ, s⟩
      · exact ⟨_, List.mem_cons_self, by rwa [sat_subst, evalTermPure_substOne_cons]⟩
      · exact ⟨δ, List.mem_cons_of_mem _ hδ, s⟩

/-- Single-sorted `Σ₀ᵇ` RSUV base axiom family (`IsSigma0b = true` and `evalSigma0b = true`),
mirroring `SecondOrderPSpaceExpArith.SOProof.ax` (`Entails Γ φ`). -/
def S12RsuvAx (ctx : Nat) (φ : BussForm ctx) : Prop :=
  IsSigma0b φ = true ∧ ∀ ρ : Fin ctx → Nat, evalSigma0b ρ φ = true

/-- `S12RsuvAx` satisfies `BasicAxSpec` (sharply bounded and closed under substitution). -/
theorem s12RsuvAxSpec : BasicAxSpec S12RsuvAx :=
  ⟨fun h => h.1,
   fun {_ _} σ {_} h => ⟨by rw [isSigma0b_subst]; exact h.1, fun ρ => by rw [evalSigma0b_subst]; exact h.2 _⟩⟩

/-- Every `BussBasicAx` belongs to `S12RsuvAx`. -/
theorem bussBasicAx_imp_s12RsuvAx {ctx : Nat} {φ : BussForm ctx} (h : BussBasicAx ctx φ) :
    S12RsuvAx ctx φ :=
  ⟨bussBasicAx_isSigma0b h, fun ρ => bussBasicAx_sound ρ h⟩

private def conjBussList {ctx : Nat} : List (BussForm ctx) → BussForm ctx
  | [] => .top
  | φ :: Γ => .conj φ (conjBussList Γ)

private def disjBussList {ctx : Nat} : List (BussForm ctx) → BussForm ctx
  | [] => .bot
  | δ :: Δ => .disj δ (disjBussList Δ)

private theorem isSigma0b_conjBussList {ctx : Nat} : ∀ (Γ : List (BussForm ctx)),
    (∀ γ ∈ Γ, IsSigma0b γ = true) → IsSigma0b (conjBussList Γ) = true
  | [], _ => rfl
  | φ :: Γ, h => by
      dsimp only [conjBussList, IsSigma0b]
      rw [h φ List.mem_cons_self, isSigma0b_conjBussList Γ (fun γ m => h γ (List.mem_cons_of_mem _ m))]; rfl

private theorem isSigma0b_disjBussList {ctx : Nat} : ∀ (Δ : List (BussForm ctx)),
    (∀ δ ∈ Δ, IsSigma0b δ = true) → IsSigma0b (disjBussList Δ) = true
  | [], _ => rfl
  | δ :: Δ, h => by
      dsimp only [disjBussList, IsSigma0b]
      rw [h δ List.mem_cons_self, isSigma0b_disjBussList Δ (fun d m => h d (List.mem_cons_of_mem _ m))]; rfl

private theorem evalSigma0b_conjBussList {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ Γ : List (BussForm ctx), (evalSigma0b ρ (conjBussList Γ) = true ↔ ∀ γ ∈ Γ, evalSigma0b ρ γ = true)
  | [] => ⟨fun _ _ h => False.elim (List.not_mem_nil h), fun _ => rfl⟩
  | φ :: Γ => by
      dsimp only [conjBussList, evalSigma0b]; rw [Bool.and_eq_true, evalSigma0b_conjBussList]
      exact ⟨fun ⟨h1, h2⟩ γ m => (List.mem_cons.mp m).elim (fun e => e ▸ h1) (h2 γ),
             fun h => ⟨h φ List.mem_cons_self, fun γ m => h γ (List.mem_cons_of_mem _ m)⟩⟩

private theorem evalSigma0b_disjBussList {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ Δ : List (BussForm ctx), (evalSigma0b ρ (disjBussList Δ) = true ↔ ∃ δ ∈ Δ, evalSigma0b ρ δ = true)
  | [] => ⟨Bool.noConfusion, fun ⟨_, h, _⟩ => False.elim (List.not_mem_nil h)⟩
  | δ :: Δ => by
      dsimp only [disjBussList, evalSigma0b]; rw [Bool.or_eq_true, evalSigma0b_disjBussList]
      exact ⟨fun h => h.elim (fun h1 => ⟨δ, List.mem_cons_self, h1⟩)
               (fun ⟨d, m, hd⟩ => ⟨d, List.mem_cons_of_mem _ m, hd⟩),
             fun ⟨d, m, hd⟩ => (List.mem_cons.mp m).elim (fun e => Or.inl (e ▸ hd))
               (fun m' => Or.inr ⟨d, m', hd⟩)⟩

private theorem fullS12_conjBussList_R {Ax : ∀ ctx, BussForm ctx → Prop} {ctx : Nat}
    {Δ : List (BussForm ctx)} :
    ∀ Γ : List (BussForm ctx), FullS12ProofAx Ax Γ (conjBussList Γ :: Δ)
  | [] => .topR List.mem_cons_self
  | _ :: Γ =>
      .conjR (.ax List.mem_cons_self List.mem_cons_self)
        (.weaken (fun _ m => List.mem_cons_of_mem _ m) (fun _ m => m) (fullS12_conjBussList_R Γ))

private theorem fullS12_disjBussList_L {Ax : ∀ ctx, BussForm ctx → Prop} {ctx : Nat}
    {Γ : List (BussForm ctx)} :
    ∀ Δ : List (BussForm ctx), FullS12ProofAx Ax (disjBussList Δ :: Γ) Δ
  | [] => .botL List.mem_cons_self
  | _ :: Δ =>
      .disjL (.ax List.mem_cons_self List.mem_cons_self)
        (.weaken (fun _ m => m) (fun _ m => List.mem_cons_of_mem _ m) (fullS12_disjBussList_L Δ))

/-- Every semantically valid `Σ₀ᵇ` sequent `Γ ⇒ Δ` has a derivation in `FullS12ProofAx S12RsuvAx`. -/
theorem s12Rsuv_sigma0b_valid {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (hΓ : ∀ γ ∈ Γ, IsSigma0b γ = true) (hΔ : ∀ δ ∈ Δ, IsSigma0b δ = true)
    (hval : ∀ ρ : Fin ctx → Nat, (∀ γ ∈ Γ, evalSigma0b ρ γ = true) → ∃ δ ∈ Δ, evalSigma0b ρ δ = true) :
    FullS12ProofAx S12RsuvAx Γ Δ := by
  let A := conjBussList Γ
  let B := disjBussList Δ
  have hAx : S12RsuvAx ctx (.impl A B) := by
    refine ⟨by dsimp only [IsSigma0b]; rw [isSigma0b_conjBussList Γ hΓ, isSigma0b_disjBussList Δ hΔ]; rfl,
      fun ρ => ?_⟩
    dsimp only [evalSigma0b]
    cases hA : evalSigma0b ρ A with
    | false => rfl
    | true =>
        simp only [Bool.not_true, Bool.false_or]
        exact (evalSigma0b_disjBussList ρ Δ).mpr (hval ρ ((evalSigma0b_conjBussList ρ Γ).mp hA))
  exact .cut (.impl A B) (.basicAx hAx List.mem_cons_self)
    (.implL (fullS12_conjBussList_R Γ) (fullS12_disjBussList_L Δ))

/-- Right-weakening helper lifting `Γ ⊢ [A]` to `Γ ⊢ A :: Δ`. -/
theorem fullS12_wknR1 {Ax : ∀ ctx, BussForm ctx → Prop} {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    {A : BussForm ctx} (π : FullS12ProofAx Ax Γ [A]) : FullS12ProofAx Ax Γ (A :: Δ) :=
  .weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (fun e => e ▸ List.mem_cons_self)
    (fun m' => False.elim (List.not_mem_nil m'))) π

/-- Left-weakening helper lifting `[A] ⊢ Δ` to `A :: Γ ⊢ Δ`. -/
theorem fullS12_wknL1 {Ax : ∀ ctx, BussForm ctx → Prop} {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    {A : BussForm ctx} (π : FullS12ProofAx Ax [A] Δ) : FullS12ProofAx Ax (A :: Γ) Δ :=
  .weaken (fun _ mg => (List.mem_cons.mp mg).elim (fun e => e ▸ List.mem_cons_self)
    (fun m' => False.elim (List.not_mem_nil m'))) (fun _ m => m) π

/-- Single-formula cut helper combining `Γ ⊢ [A]` and `[A] ⊢ Δ` into `Γ ⊢ Δ`. -/
theorem fullS12_cut1 {Ax : ∀ ctx, BussForm ctx → Prop} {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (A : BussForm ctx) (p1 : FullS12ProofAx Ax Γ [A]) (p2 : FullS12ProofAx Ax [A] Δ) :
    FullS12ProofAx Ax Γ Δ :=
  .cut A (fullS12_wknR1 p1) (fullS12_wknL1 p2)

/-- Single-formula cut helper combining `Γ ⊢ [A]` and `A :: Γ ⊢ Δ` into `Γ ⊢ Δ`. -/
theorem fullS12_cut1L {Ax : ∀ ctx, BussForm ctx → Prop} {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (A : BussForm ctx) (p1 : FullS12ProofAx Ax Γ [A]) (p2 : FullS12ProofAx Ax (A :: Γ) Δ) :
    FullS12ProofAx Ax Γ Δ :=
  .cut A (fullS12_wknR1 p1) p2

/-- Single-succedent `Σ₀ᵇ` validity helper proving `Γ ⊢ δ :: Δ` directly in `FullS12ProofAx S12RsuvAx`. -/
theorem s12Rsuv_s0_1 {ctx : Nat} {Γ Δ : List (BussForm ctx)} {δ : BussForm ctx}
    (hΓ : ∀ γ ∈ Γ, IsSigma0b γ = true) (hδ : IsSigma0b δ = true)
    (hval : ∀ ρ : Fin ctx → Nat, (∀ γ ∈ Γ, evalSigma0b ρ γ = true) → evalSigma0b ρ δ = true) :
    FullS12ProofAx S12RsuvAx Γ (δ :: Δ) :=
  fullS12_wknR1 (s12Rsuv_sigma0b_valid hΓ
    (fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ hδ) (fun m' => False.elim (List.not_mem_nil m')))
    fun ρ h => ⟨δ, List.mem_cons_self, hval ρ h⟩)

/-- **Deriving `Σ₁ᵇ-LIND` up to `|c|` from `Σ₁ᵇ-PIND` on `c` (`s12_lind_of_pind`):**
Because `|u| = |u / 2| + 1` for every `u > 0`, `FullS12ProofAx.pind` applied to
`φ(u) := ψ(|u|)` derives ordinary successor induction up to `bitLenTerm c`! -/
theorem s12_lind_of_pind {Ax : ∀ ctx, BussForm ctx → Prop} (hAx : BasicAxSpec Ax)
    (hBuss : ∀ {c} {f : BussForm c}, BussBasicAx c f → Ax c f)
    (hStepAx : ∀ {c} (u : PV1Term false c),
      Ax c (.disj (.eq u zeroTerm) (.eq (bitLenTerm u) (rsuvSuccTerm (bitLenTerm (halfTerm u))))))
    {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (ψ : BussForm (ctx + 1)) (c : PV1Term false ctx) (hψ : IsSigma1b ψ = true)
    (hbase : FullS12ProofAx Ax Γ (ψ.subst (substOne zeroTerm) :: Δ))
    (hstep : FullS12ProofAx Ax (ψ :: Γ.map (·.rename Fin.succ))
      (ψ.subst (substZeroInPlace (rsuvSuccTerm (.var 0))) :: Δ.map (·.rename Fin.succ))) :
    FullS12ProofAx Ax Γ (ψ.subst (substOne (bitLenTerm c)) :: Δ) := by
  let φ : BussForm (ctx + 1) := ψ.subst (substZeroInPlace (bitLenTerm (.var 0)))
  have hφ : IsSigma1b φ = true := by dsimp only [φ]; rwa [isSigma1b_subst]
  have hφ_sub1 : ∀ t : PV1Term false ctx,
      φ.subst (substOne t) = ψ.subst (substOne (bitLenTerm t)) := fun t => by
    dsimp only [φ]; rw [bussForm_subst_comp]
    congr 1; funext i; cases i using Fin.cases <;> rfl
  have hbase_φ : FullS12ProofAx Ax Γ (φ.subst (substOne zeroTerm) :: Δ) := by
    rw [hφ_sub1 zeroTerm]
    have heq0 : FullS12ProofAx Ax Γ
        (.eq zeroTerm (bitLenTerm zeroTerm) :: ψ.subst (substOne (bitLenTerm zeroTerm)) :: Δ) :=
      .cut (.eq (bitLenTerm zeroTerm) zeroTerm)
        (.basicAx (hBuss .bitLenZero) List.mem_cons_self)
        (.weaken
          (fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ List.mem_cons_self)
            (fun m' => False.elim (List.not_mem_nil m')))
          (fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ List.mem_cons_self)
            (fun m' => False.elim (List.not_mem_nil m')))
          (fullS12_eqSymm (bitLenTerm zeroTerm) zeroTerm))
    have hsub := (fullS12_eqSubst_any (Ax := Ax) ψ zeroTerm (bitLenTerm zeroTerm)).1
    exact .cut (.eq zeroTerm (bitLenTerm zeroTerm)) heq0
      (.cut (ψ.subst (substOne zeroTerm))
        (.weaken (fun _ m => List.mem_cons_of_mem _ m)
          (fun d md => (List.mem_cons.mp md).elim (fun e => e ▸ List.mem_cons_self)
            (fun md' => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ md'))) hbase)
        (.weaken (fun g mg => by
            rcases List.mem_cons.mp mg with rfl | mg1
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp mg1 with rfl | mg2
              · exact List.mem_cons_self
              · exact False.elim (List.not_mem_nil mg2))
          (fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ List.mem_cons_self)
            (fun m' => False.elim (List.not_mem_nil m'))) hsub))
  have hstep_φ : FullS12ProofAx Ax
      (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ))
      (φ :: Δ.map (·.rename Fin.succ)) := by
    let σh : Fin (ctx + 1) → PV1Term false (ctx + 1) := substZeroInPlace (bitLenTerm (halfTerm (.var 0)))
    have hφ_half : φ.subst (substZeroInPlace (halfTerm (.var 0))) = ψ.subst σh := by
      dsimp only [φ, σh]; rw [bussForm_subst_comp]
      congr 1; funext i; cases i using Fin.cases <;> rfl
    rw [hφ_half]
    have hcases : FullS12ProofAx Ax (ψ.subst σh :: Γ.map (·.rename Fin.succ))
        (.disj (.eq (.var 0) zeroTerm)
          (.eq (bitLenTerm (.var 0)) (rsuvSuccTerm (bitLenTerm (halfTerm (.var 0))))) ::
          φ :: Δ.map (·.rename Fin.succ)) :=
      .basicAx (hStepAx (.var 0)) List.mem_cons_self
    -- Case 1: .var 0 = 0 => φ = ψ(|.var 0|), rewrite .var 0 = 0 into hbase_φ renamed by Fin.succ!
    have hcase0 : FullS12ProofAx Ax
        (.eq (.var 0) zeroTerm :: ψ.subst σh :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) := by
      have hb_ren := fullS12ProofAx_rename hAx Fin.succ hbase_φ
      simp only [List.map_cons] at hb_ren
      have hb_sub : (φ.subst (substOne zeroTerm)).rename Fin.succ =
          φ.subst (substZeroInPlace zeroTerm) := by
        rw [← bussForm_subst_of_rename, bussForm_subst_comp]
        congr 1; funext i; cases i using Fin.cases with
        | zero =>
            refine (pv1Term_subst_of_rename Fin.succ zeroTerm).trans ?_
            simp only [zeroTerm, PV1Term.rename]; congr 1; funext x; exact x.elim0
        | succ _ => rfl
      rw [hb_sub] at hb_ren
      have heq_φ : FullS12ProofAx Ax [.eq zeroTerm (.var 0), φ.subst (substZeroInPlace zeroTerm)] [φ] := by
        have h := (fullS12_eqSubst_any (Ax := Ax) (φ.rename (liftRen Fin.succ)) zeroTerm (.var 0)).1
        have hL : (φ.rename (liftRen Fin.succ)).subst (substOne zeroTerm) = φ.subst (substZeroInPlace zeroTerm) := by
          rw [bussForm_subst_rename]; congr 1; funext i; cases i using Fin.cases <;> rfl
        have hR : (φ.rename (liftRen Fin.succ)).subst (substOne (.var 0)) = φ := by
          rw [bussForm_subst_rename]
          refine (congrArg (fun σ => φ.subst σ) ?_).trans (bussForm_subst_var φ)
          funext i; cases i using Fin.cases <;> rfl
        rwa [hL, hR] at h
      have hsym := fullS12_eqSymm (Ax := Ax) (ctx := ctx + 1) (.var 0) zeroTerm
      exact .cut (.eq zeroTerm (.var 0))
        (.weaken
          (fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ List.mem_cons_self)
            (fun m' => False.elim (List.not_mem_nil m')))
          (fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ List.mem_cons_self)
            (fun m' => False.elim (List.not_mem_nil m'))) hsym)
        (.cut (φ.subst (substZeroInPlace zeroTerm))
          (.weaken (fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)))
            (fun d md => (List.mem_cons.mp md).elim (fun e => e ▸ List.mem_cons_self)
              (fun md' => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ md'))) hb_ren)
          (.weaken (fun g mg => by
              rcases List.mem_cons.mp mg with rfl | mg1
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases List.mem_cons.mp mg1 with rfl | mg2
                · exact List.mem_cons_self
                · exact False.elim (List.not_mem_nil mg2))
            (fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ List.mem_cons_self)
              (fun m' => False.elim (List.not_mem_nil m'))) heq_φ))
    -- Case 2: bitLen (.var 0) = rsuvSuccTerm (bitLen (half (.var 0)))
    have hcase1 : FullS12ProofAx Ax
        (.eq (bitLenTerm (.var 0)) (rsuvSuccTerm (bitLenTerm (halfTerm (.var 0)))) ::
          ψ.subst σh :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) := by
      have hs_inst := fullS12ProofAx_subst hAx σh hstep
      have hΓ_id : (Γ.map (·.rename Fin.succ)).map (·.subst σh) = Γ.map (·.rename Fin.succ) := by
        rw [List.map_map]; refine List.map_congr_left fun g _ => ?_
        dsimp only [Function.comp]; rw [bussForm_subst_rename]; exact bussForm_subst_of_rename Fin.succ g
      have hΔ_id : (Δ.map (·.rename Fin.succ)).map (·.subst σh) = Δ.map (·.rename Fin.succ) := by
        rw [List.map_map]; refine List.map_congr_left fun d _ => ?_
        dsimp only [Function.comp]; rw [bussForm_subst_rename]; exact bussForm_subst_of_rename Fin.succ d
      simp only [List.map_cons, hΓ_id, hΔ_id] at hs_inst
      have hsucc_eq : (ψ.subst (substZeroInPlace (rsuvSuccTerm (.var 0)))).subst σh =
          ψ.subst (substZeroInPlace (rsuvSuccTerm (bitLenTerm (halfTerm (.var 0))))) := by
        rw [bussForm_subst_comp]; congr 1; funext i; cases i using Fin.cases <;> rfl
      rw [hsucc_eq] at hs_inst
      let u1 : PV1Term false (ctx + 1) := rsuvSuccTerm (bitLenTerm (halfTerm (.var 0)))
      let u2 := bitLenTerm (.var (b := false) (0 : Fin (ctx + 1)))
      have hsym := fullS12_eqSymm (Ax := Ax) u2 u1
      have heq_ψ : FullS12ProofAx Ax [.eq u1 u2, ψ.subst (substZeroInPlace u1)] [φ] := by
        have h := (fullS12_eqSubst_any (Ax := Ax) (ψ.rename (liftRen Fin.succ)) u1 u2).1
        have hL : (ψ.rename (liftRen Fin.succ)).subst (substOne u1) = ψ.subst (substZeroInPlace u1) := by
          rw [bussForm_subst_rename]; congr 1; funext i; cases i using Fin.cases <;> rfl
        have hR : (ψ.rename (liftRen Fin.succ)).subst (substOne u2) = φ := by
          dsimp only [φ, u2]; rw [bussForm_subst_rename]; congr 1; funext i; cases i using Fin.cases <;> rfl
        rwa [hL, hR] at h
      exact .cut (.eq u1 u2)
        (.weaken
          (fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ List.mem_cons_self)
            (fun m' => False.elim (List.not_mem_nil m')))
          (fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ List.mem_cons_self)
            (fun m' => False.elim (List.not_mem_nil m'))) hsym)
        (.cut (ψ.subst (substZeroInPlace u1))
          (.weaken (fun g mg => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mg))
            (fun d md => (List.mem_cons.mp md).elim (fun e => e ▸ List.mem_cons_self)
              (fun md' => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ md'))) hs_inst)
          (.weaken (fun g mg => by
              rcases List.mem_cons.mp mg with rfl | mg1
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases List.mem_cons.mp mg1 with rfl | mg2
                · exact List.mem_cons_self
                · exact False.elim (List.not_mem_nil mg2))
            (fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ List.mem_cons_self)
              (fun m' => False.elim (List.not_mem_nil m'))) heq_ψ))
    exact .cut _ hcases (.disjL hcase0 hcase1)
  have hp := FullS12ProofAx.pind φ c hφ hbase_φ hstep_φ
  rwa [hφ_sub1 c] at hp

/-- `Σ₁ᵇ-LIND` up to `bitLenTerm c` specialized to `S12RsuvAx`. -/
theorem s12Rsuv_lind {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (ψ : BussForm (ctx + 1)) (c : PV1Term false ctx) (hψ : IsSigma1b ψ = true)
    (hbase : FullS12ProofAx S12RsuvAx Γ (ψ.subst (substOne zeroTerm) :: Δ))
    (hstep : FullS12ProofAx S12RsuvAx (ψ :: Γ.map (·.rename Fin.succ))
      (ψ.subst (substZeroInPlace (rsuvSuccTerm (.var 0))) :: Δ.map (·.rename Fin.succ))) :
    FullS12ProofAx S12RsuvAx Γ (ψ.subst (substOne (bitLenTerm c)) :: Δ) :=
  s12_lind_of_pind s12RsuvAxSpec bussBasicAx_imp_s12RsuvAx
    (fun u => ⟨rfl, fun ρ => by
      dsimp only [evalSigma0b]
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, evalTermPure_bitLenTerm,
        evalTermPure_rsuvSuccTerm, evalTermPure_bitLenTerm]
      cases hx : evalTermPure ρ u with
      | zero => exact Or.inl rfl
      | succ m =>
          have hh : evalTermPure ρ (halfTerm u) = (m + 1) / 2 := by change evalTermPure ρ u / 2 = _; rw [hx]
          rw [hh]; exact Or.inr (bitLen_pos (Nat.succ_ne_zero m))⟩)
    ψ c hψ hbase hstep

/-! ### `PV₁` Bit-Packing Comprehension (`packSigma0bTerm`) and `SOProof → S¹₂` Compiler -/

/-- `stripSentinelTerm y` evaluates to `binWordToNat (decodeWordRSUV (evalTermPure env y))` for all `y`. -/
@[simp] theorem evalTermPure_stripSentinelTerm_any {ctx : Nat} (env : Fin ctx → Nat)
    (y : PV1Term false ctx) :
    evalTermPure env (stripSentinelTerm y) = binWordToNat (decodeWordRSUV (evalTermPure env y)) := by
  cases hv : evalTermPure env y with
  | zero =>
      have hev : evalTermPure env (stripSentinelTerm y) = 0 := by
        change evalPV1Pure modPow2Func (fun j => evalTermPure env (vec2 y (bitLenTerm (halfTerm y)) j)) = 0
        rw [evalPV1Pure_modPow2Func]
        have hh : evalTermPure env (halfTerm y) = evalTermPure env y / 2 := rfl
        simp only [vec2_zero, vec2_one, evalTermPure_bitLenTerm, hh, hv]; rfl
      rw [hev]
      unfold decodeWordRSUV binWordToNat
      rw [Nat.zero_div, bitLen_zero, tab_length]; rfl
  | succ m =>
      exact evalTermPure_stripSentinelTerm_encode env y (decodeWordRSUV (m + 1))
        (hv.trans (encodeWordRSUV_decodeWordRSUV (Nat.succ_pos m)).symm)

private theorem two_mul_sumPow2Bits_shift (g : Nat → Bool) :
    ∀ k : Nat, 2 * sumPow2Bits k (fun j => g (j + 1)) + (if g 0 then 1 else 0) = sumPow2Bits (k + 1) g
  | 0 => by dsimp only [sumPow2Bits]; rw [Nat.mul_zero, Nat.zero_add, Nat.zero_add, Nat.pow_zero]
  | k + 1 => by
      dsimp only [sumPow2Bits]
      have ih := two_mul_sumPow2Bits_shift g k
      have hpow : 2 * (if g (k + 1) then 2 ^ k else 0) = (if g (k + 1) then 2 ^ (k + 1) else 0) := by
        cases g (k + 1) <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.pow_succ, Nat.mul_comm 2]
      calc 2 * (sumPow2Bits k (fun j => g (j + 1)) + (if g (k + 1) then 2 ^ k else 0)) + (if g 0 then 1 else 0)
          = (2 * sumPow2Bits k (fun j => g (j + 1)) + (if g 0 then 1 else 0)) +
              2 * (if g (k + 1) then 2 ^ k else 0) := by omega
        _ = sumPow2Bits (k + 1) g + (if g (k + 1) then 2 ^ (k + 1) else 0) := by rw [ih, hpow]

private theorem two_mul_encodeStrNat_shift (k : Nat) (g : Nat → Bool) :
    2 * encodeStrNat k (fun j => g (j + 1)) + (if g 0 then 1 else 0) = encodeStrNat (k + 1) g := by
  unfold encodeStrNat
  rw [Nat.mul_add, Nat.add_assoc, two_mul_sumPow2Bits_shift g k, Nat.pow_succ, Nat.mul_comm 2]

/-- Auxiliary `PV₁` `lrn` loop packing `|cur|` MSB-to-LSB bits of `θ` into an RSUV code. -/
def packSigma0bLoop {ctx : Nat} (θ : BussForm (ctx + 1)) : PV1Func false (ctx + 2) :=
  let base : PV1Func false (ctx + 1) := onePV1 (ctx + 1)
  let curLen : PV1Func false (ctx + 3) := .comp bitLenFunc (fun _ => .proj 0)
  let idxFn : PV1Func false (ctx + 3) :=
    .comp bitLenFunc (fun _ => .comp shrFunc (vec2 (.proj 2) curLen))
  let bitFn : PV1Func false (ctx + 3) :=
    .comp (sigma0bFunc θ) (Fin.cases idxFn (fun i => .proj i.succ.succ.succ))
  let step : PV1Func false (ctx + 3) :=
    iteFn bitFn (.comp .s1 (fun _ => .proj 1)) (.comp .s0 (fun _ => .proj 1))
  let twoFn : PV1Func false (ctx + 2) := .comp .s0 (fun _ => onePV1 (ctx + 2))
  let bound : PV1Func false (ctx + 2) :=
    .comp .smash (vec2 twoFn (.comp .s1 (fun _ => .proj 0)))
  .lrn base step step bound

/-- Syntactic `PV₁` term packing `[θ(0), ..., θ(|ct| - 1)]` into `encodeStrNat |ct| (evalSigma0b · θ)`. -/
def packSigma0bTerm {ctx : Nat} (ct : PV1Term false ctx) (θ : BussForm (ctx + 1)) :
    PV1Term false ctx :=
  .app (packSigma0bLoop θ) (Fin.cases ct (Fin.cases ct PV1Term.var))

/-- Exact evaluation law for `packSigma0bTerm`: evaluates to
`encodeStrNat |ct| (fun i => evalSigma0b (consEnv i env) θ)`. -/
theorem evalTermPure_packSigma0bTerm {ctx : Nat} (env : Fin ctx → Nat)
    (ct : PV1Term false ctx) (θ : BussForm (ctx + 1)) (hθ : IsSigma0b θ = true) :
    evalTermPure env (packSigma0bTerm ct θ) =
      encodeStrNat (bitLen (evalTermPure env ct)) (fun i => evalSigma0b (consEnv i env) θ) := by
  let cv := evalTermPure env ct
  let n := bitLen cv
  let f : Nat → Bool := fun i => evalSigma0b (consEnv i env) θ
  have harg : (fun j => evalTermPure env (Fin.cases ct (Fin.cases ct PV1Term.var) j)) =
      consEnv cv (consEnv cv env) := by
    funext j; cases j using Fin.cases with
    | zero => rfl
    | succ j' => cases j' using Fin.cases <;> rfl
  change evalPV1Pure (packSigma0bLoop θ)
    (fun j => evalTermPure env (Fin.cases ct (Fin.cases ct PV1Term.var) j)) = encodeStrNat n f
  rw [harg]
  have hinv : ∀ cur : Nat, bitLen cur ≤ n →
      evalPV1Pure (packSigma0bLoop θ) (consEnv cur (consEnv cv env)) =
        encodeStrNat (bitLen cur) (fun j => f (n - bitLen cur + j)) := by
    intro cur
    induction cur using Nat.strongRecOn with
    | ind c ih =>
        cases c with
        | zero =>
            intro _
            rw [packSigma0bLoop, evalPV1Pure_lrn, consEnv_zero, tailEnv_consEnv, evalLRN,
              evalPV1Pure_onePV1, bitLen_zero]
            rfl
        | succ m =>
            intro hle
            have hbit : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
            let k := bitLen ((m + 1) / 2)
            have hk_lt : k < n := by omega
            have hprev := ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide)) (by omega)
            rw [packSigma0bLoop, evalPV1Pure_lrn, consEnv_zero, tailEnv_consEnv, evalLRN, ite_self]
            let prev := evalPV1Pure (packSigma0bLoop θ) (consEnv ((m + 1) / 2) (consEnv cv env))
            have hprev_eq : prev = encodeStrNat k (fun j => f (n - k + j)) := hprev
            let curEnv := consEnv (m + 1) (consEnv prev (consEnv cv env))
            have hidx : evalPV1Pure (.comp bitLenFunc (fun _ => .comp shrFunc
                (vec2 (.proj 2) (.comp bitLenFunc (fun _ => .proj 0))))) curEnv = n - (k + 1) := by
              rw [evalPV1Pure_comp, evalPV1Pure_bitLenFunc, evalPV1Pure_comp, evalPV1Pure_shrFunc,
                vec2_zero, vec2_one, evalPV1Pure_proj, evalPV1Pure_comp, evalPV1Pure_bitLenFunc]
              have hc0 : curEnv 0 = m + 1 := rfl
              have hc2 : curEnv 2 = cv := rfl
              change bitLen (cv / 2 ^ bitLen (m + 1)) = n - (k + 1)
              rw [bitLen_div_two_pow, hbit]
            have hbitFn : evalPV1Pure (.comp (sigma0bFunc θ)
                (Fin.cases (.comp bitLenFunc (fun _ => .comp shrFunc
                  (vec2 (.proj 2) (.comp bitLenFunc (fun _ => .proj 0)))))
                  (fun i => .proj i.succ.succ.succ))) curEnv =
                if f (n - (k + 1)) then 1 else 0 := by
              rw [evalPV1Pure_comp_cons', hidx]
              have htail : (fun i : Fin ctx => evalPV1Pure (.proj i.succ.succ.succ) curEnv) = env :=
                funext fun _ => rfl
              rw [htail]
              exact evalPV1Pure_sigma0bFunc θ hθ (consEnv (n - (k + 1)) env)
            have hst : evalPV1Pure
                (iteFn (.comp (sigma0bFunc θ)
                  (Fin.cases (.comp bitLenFunc (fun _ => .comp shrFunc
                    (vec2 (.proj 2) (.comp bitLenFunc (fun _ => .proj 0)))))
                    (fun i => .proj i.succ.succ.succ)))
                  (.comp .s1 (fun _ => .proj 1)) (.comp .s0 (fun _ => .proj 1))) curEnv =
                encodeStrNat (k + 1) (fun j => f (n - (k + 1) + j)) := by
              simp only [evalPV1Pure_iteFn, hbitFn, evalPV1Pure_comp, evalPV1Pure_s1,
                evalPV1Pure_s0, evalPV1Pure_proj]
              have hp1 : curEnv 1 = prev := rfl
              rw [hp1, hprev_eq]
              have hshift : (fun j => f (n - k + j)) = (fun j => f (n - (k + 1) + (j + 1))) :=
                funext fun j => congrArg f (by omega)
              rw [hshift, ← two_mul_encodeStrNat_shift k (fun j => f (n - (k + 1) + j))]
              cases f (n - (k + 1)) <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.one_ne_zero, Nat.add_zero]
            have hbd : encodeStrNat (k + 1) (fun j => f (n - (k + 1) + j)) ≤
                evalPV1Pure (.comp .smash (vec2 (.comp .s0 (fun _ => onePV1 (ctx + 2)))
                  (.comp .s1 (fun _ => .proj 0)))) (consEnv (m + 1) (consEnv cv env)) := by
              rw [evalPV1Pure_comp, evalPV1Pure_smash, vec2_zero, vec2_one, evalPV1Pure_comp,
                evalPV1Pure_s0, evalPV1Pure_onePV1, evalPV1Pure_comp, evalPV1Pure_s1,
                evalPV1Pure_proj, consEnv_zero]
              unfold smash
              rw [Nat.mul_one, bitLen_two, bitLen_s1, hbit]
              exact Nat.le_trans (Nat.le_of_lt (encodeStrNat_lt_two_pow_succ (k + 1) _))
                (Nat.pow_le_pow_right (Nat.le_succ 1) (by omega))
            have hprev_def : evalLRN (evalPV1Pure (onePV1 (ctx + 1)) (consEnv cv env))
                (fun cur p => evalPV1Pure
                  (iteFn (.comp (sigma0bFunc θ)
                    (Fin.cases (.comp bitLenFunc (fun _ => .comp shrFunc
                      (vec2 (.proj 2) (.comp bitLenFunc (fun _ => .proj 0)))))
                      (fun i => .proj i.succ.succ.succ)))
                    (.comp .s1 (fun _ => .proj 1)) (.comp .s0 (fun _ => .proj 1)))
                  (consEnv cur (consEnv p (consEnv cv env))))
                (fun cur p => evalPV1Pure
                  (iteFn (.comp (sigma0bFunc θ)
                    (Fin.cases (.comp bitLenFunc (fun _ => .comp shrFunc
                      (vec2 (.proj 2) (.comp bitLenFunc (fun _ => .proj 0)))))
                      (fun i => .proj i.succ.succ.succ)))
                    (.comp .s1 (fun _ => .proj 1)) (.comp .s0 (fun _ => .proj 1)))
                  (consEnv cur (consEnv p (consEnv cv env))))
                (fun cur => evalPV1Pure
                  (.comp .smash (vec2 (.comp .s0 (fun _ => onePV1 (ctx + 2)))
                    (.comp .s1 (fun _ => .proj 0)))) (consEnv cur (consEnv cv env)))
                ((m + 1) / 2) = prev := by
              change _ = evalPV1Pure (packSigma0bLoop θ) (consEnv ((m + 1) / 2) (consEnv cv env))
              rw [packSigma0bLoop, evalPV1Pure_lrn, consEnv_zero, tailEnv_consEnv]
            rw [hprev_def, hst]
            exact (Nat.min_eq_left hbd).trans (by rw [hbit])
  have hcv := hinv cv (Nat.le_refl n)
  dsimp only [n] at hcv ⊢
  rw [hcv, Nat.sub_self]
  exact encodeStrNat_congr fun j _ => congrArg f (Nat.zero_add j)

/-- Existential string congruence in `FullS12ProofAx S12RsuvAx` under `Σ₀ᵇ` hypotheses `Γ₀`. -/
theorem s12Rsuv_exStr_congr {ctx : Nat} {Γ₀ : List (BussForm ctx)}
    (hΓ₀ : ∀ γ ∈ Γ₀, IsSigma0b γ = true)
    (B₁ B₂ : RSUVBind ctx) (X : Nat) (t₁ t₂ : NumTerm) (φ₁ φ₂ : SigmaB0Form)
    (heq : ∀ env : Fin ctx → Nat, (∀ γ ∈ Γ₀, evalSigma0b env γ = true) →
      t₁.eval (B₁.toNumEnv env) (B₁.toStrEnv env) = t₂.eval (B₂.toNumEnv env) (B₂.toStrEnv env) ∧
      ∀ w : Word, w.length = t₁.eval (B₁.toNumEnv env) (B₁.toStrEnv env) →
        satSigmaB0 (B₁.toNumEnv env) (updateEnv (B₁.toStrEnv env) X w) φ₁ = true →
        satSigmaB0 (B₂.toNumEnv env) (updateEnv (B₂.toStrEnv env) X w) φ₂ = true) :
    FullS12ProofAx S12RsuvAx
      (rsuvToSingle B₁ (.exStr X t₁ (.s0 φ₁)) :: Γ₀)
      [rsuvToSingle B₂ (.exStr X t₂ (.s0 φ₂))] := by
  let ct₁ := rsuvCarrier B₁ t₁; let ct₂ := rsuvCarrier B₂ t₂
  let G₁ := BussForm.conj (.conj (.le oneTerm (.var 0))
    (.eq (bitLenTerm (halfTerm (.var 0))) (bitLenTerm (ct₁.rename Fin.succ))))
    (rsuvToSingle0 (B₁.pushStr X) φ₁)
  let G₂ := BussForm.conj (.conj (.le oneTerm (.var 0))
    (.eq (bitLenTerm (halfTerm (.var 0))) (bitLenTerm (ct₂.rename Fin.succ))))
    (rsuvToSingle0 (B₂.pushStr X) φ₂)
  let Γ' := .le (.var 0) ((rsuvSmashTerm twoPV1Term (s1Term ct₁)).rename Fin.succ) ::
    G₁ :: Γ₀.map (·.rename Fin.succ)
  have hΓ'_s0 : ∀ g ∈ Γ', IsSigma0b g = true := fun g hg => by
    rcases List.mem_cons.mp hg with rfl | hg1
    · rfl
    · rcases List.mem_cons.mp hg1 with rfl | hg2
      · dsimp only [G₁, IsSigma0b]; rw [isSigma0b_rsuvToSingle0]; rfl
      · obtain ⟨γ, mγ, rfl⟩ := List.mem_map.mp hg2; rw [isSigma0b_rename]; exact hΓ₀ γ mγ
  have hstep1 : FullS12ProofAx S12RsuvAx Γ'
      [.le (.var 0) ((rsuvSmashTerm twoPV1Term (s1Term ct₂)).rename Fin.succ),
       (rsuvToSingle B₂ (.exStr X t₂ (.s0 φ₂))).rename Fin.succ] := by
    refine .weaken (fun _ m => m) (fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ List.mem_cons_self)
      (fun m' => False.elim (List.not_mem_nil m')))
      (s12Rsuv_sigma0b_valid hΓ'_s0 (fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ rfl)
        (fun m' => False.elim (List.not_mem_nil m'))) fun ρ' hall => ⟨_, List.mem_cons_self, ?_⟩)
    let y := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
    have henv_eq : ρ' = consEnv y env := by funext i; cases i using Fin.cases <;> rfl
    have hΓ₀_ev : ∀ γ ∈ Γ₀, evalSigma0b env γ = true := fun γ mγ => by
      have hm := hall (γ.rename Fin.succ) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem mγ)))
      rwa [henv_eq, evalSigma0b_rename] at hm
    have hG₁_ev := (evalSigma0b_iff_sat ρ' (by dsimp [G₁, IsSigma0b]; rw [isSigma0b_rsuvToSingle0]; rfl)).mp
      (hall G₁ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [henv_eq] at hG₁_ev
    obtain ⟨⟨hy1, hylen⟩, _⟩ := hG₁_ev
    have hh0 : evalTermPure (consEnv y env) (halfTerm (.var 0)) = y / 2 := rfl
    rw [Sat, evalTermPure_bitLenTerm, hh0, evalTermPure_bitLenTerm,
      evalTermPure_rename_succ, bitLen_eval_rsuvCarrier] at hylen
    have ht_eq := (heq env hΓ₀_ev).1
    have hy_enc : encodeWordRSUV (decodeWordRSUV y) = y := encodeWordRSUV_decodeWordRSUV hy1
    have hw_len : (decodeWordRSUV y).length = bitLen (evalTermPure env ct₂) := by
      rw [length_decodeWordRSUV, hylen, ht_eq, bitLen_eval_rsuvCarrier]
    have hsm := encodeWordRSUV_le_smash_two_s1 (decodeWordRSUV y) (evalTermPure env ct₂) hw_len
    rw [hy_enc] at hsm
    dsimp only [evalSigma0b]
    rw [henv_eq, evalTermPure_rename_succ, evalTermPure_rsuvSmashTerm]
    exact decide_eq_true hsm
  have hG₂_sub : (G₂.rename (liftRen Fin.succ)).subst (substOne (.var 0)) = G₂ := by
    rw [bussForm_subst_rename]
    refine (congrArg (fun σ => G₂.subst σ) ?_).trans (bussForm_subst_var G₂)
    funext i; cases i using Fin.cases <;> rfl
  have hstep2 : FullS12ProofAx S12RsuvAx Γ'
      [(G₂.rename (liftRen Fin.succ)).subst (substOne (.var 0)),
       (rsuvToSingle B₂ (.exStr X t₂ (.s0 φ₂))).rename Fin.succ] := by
    rw [hG₂_sub]
    have hG₂_s0 : IsSigma0b G₂ = true := by dsimp only [G₂, IsSigma0b]; rw [isSigma0b_rsuvToSingle0]; rfl
    refine .weaken (fun _ m => m) (fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ List.mem_cons_self)
      (fun m' => False.elim (List.not_mem_nil m')))
      (s12Rsuv_sigma0b_valid hΓ'_s0 (fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ hG₂_s0)
        (fun m' => False.elim (List.not_mem_nil m'))) fun ρ' hall => ⟨_, List.mem_cons_self, ?_⟩)
    let y := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
    have henv_eq : ρ' = consEnv y env := by funext i; cases i using Fin.cases <;> rfl
    have hΓ₀_ev : ∀ γ ∈ Γ₀, evalSigma0b env γ = true := fun γ mγ => by
      have hm := hall (γ.rename Fin.succ) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem mγ)))
      rwa [henv_eq, evalSigma0b_rename] at hm
    have hG₁_ev := (evalSigma0b_iff_sat ρ' (by dsimp [G₁, IsSigma0b]; rw [isSigma0b_rsuvToSingle0]; rfl)).mp
      (hall G₁ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [henv_eq] at hG₁_ev
    obtain ⟨⟨hy1, hylen⟩, hφ₁⟩ := hG₁_ev
    have hh0 : evalTermPure (consEnv y env) (halfTerm (.var 0)) = y / 2 := rfl
    rw [Sat, evalTermPure_bitLenTerm, hh0, evalTermPure_bitLenTerm,
      evalTermPure_rename_succ, bitLen_eval_rsuvCarrier] at hylen
    rw [rsuvToSingle0_sat_iff, (B₁.pushStr_envs env X y).1, (B₁.pushStr_envs env X y).2] at hφ₁
    obtain ⟨ht_eq, hw_imp⟩ := heq env hΓ₀_ev
    have hφ₂ := hw_imp (decodeWordRSUV y) (by rw [length_decodeWordRSUV]; exact hylen) hφ₁
    rw [henv_eq]; apply (evalSigma0b_iff_sat _ hG₂_s0).mpr
    refine ⟨⟨hy1, ?_⟩, ?_⟩
    · rw [Sat, evalTermPure_bitLenTerm, hh0, evalTermPure_bitLenTerm,
        evalTermPure_rename_succ, bitLen_eval_rsuvCarrier, ← ht_eq]; exact hylen
    · rw [rsuvToSingle0_sat_iff, (B₂.pushStr_envs env X y).1, (B₂.pushStr_envs env X y).2]; exact hφ₂
  have hexR : FullS12ProofAx S12RsuvAx Γ'
      [(rsuvToSingle B₂ (.exStr X t₂ (.s0 φ₂))).rename Fin.succ] := by
    have h := FullS12ProofAx.exBR (Ax := S12RsuvAx) (.var 0) hstep1 hstep2
    exact .weaken (fun _ m => m)
      (fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ List.mem_cons_self)
        (fun m' => (List.mem_cons.mp m').elim (fun e => e ▸ List.mem_cons_self)
          (fun m'' => False.elim (List.not_mem_nil m'')))) h
  exact .exBL hexR

/-- Simultaneous `PV₁` term substitution on an `RSUVBind` environment map. -/
def RSUVBind.subst {c₁ c₂ : Nat}
    (σ : Fin c₁ → PV1Term false c₂) (B : RSUVBind c₁) : RSUVBind c₂ where
  numC z := (B.numC z).subst σ
  strC Z := (B.strC Z).subst σ

/-- Variable renaming on an `RSUVBind` environment map. -/
def RSUVBind.rename {c₁ c₂ : Nat}
    (r : Fin c₁ → Fin c₂) (B : RSUVBind c₁) : RSUVBind c₂ where
  numC z := (B.numC z).rename r
  strC Z := (B.strC Z).rename r

private theorem rsuvBind_toEnvs_subst {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (B : RSUVBind c₁) (env : Fin c₂ → Nat) :
    (B.subst σ).toNumEnv env = B.toNumEnv (fun i => evalTermPure env (σ i)) ∧
    (B.subst σ).toStrEnv env = B.toStrEnv (fun i => evalTermPure env (σ i)) :=
  ⟨funext fun z => by
      dsimp only [RSUVBind.toNumEnv, RSUVBind.subst]
      unfold evalTermPure; rw [evalTerm_subst defaultOracleFamily],
   funext fun Z => by
      dsimp only [RSUVBind.toStrEnv, RSUVBind.subst]
      unfold evalTermPure; rw [evalTerm_subst defaultOracleFamily]⟩

private theorem rsuvBind_toEnvs_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (B : RSUVBind c₁) (env : Fin c₂ → Nat) :
    (B.rename r).toNumEnv env = B.toNumEnv (fun i => env (r i)) ∧
    (B.rename r).toStrEnv env = B.toStrEnv (fun i => env (r i)) :=
  ⟨funext fun z => by
      dsimp only [RSUVBind.toNumEnv, RSUVBind.rename]
      unfold evalTermPure; rw [evalTerm_rename defaultOracleFamily],
   funext fun Z => by
      dsimp only [RSUVBind.toStrEnv, RSUVBind.rename]
      unfold evalTermPure; rw [evalTerm_rename defaultOracleFamily]⟩

private theorem zeroTerm_subst_eq' {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂) :
    (zeroTerm (b := false) (ctx := c₁)).subst σ = zeroTerm := by
  dsimp only [zeroTerm, PV1Term.subst]; congr 1; funext a; exact a.elim0

private theorem oneTerm_subst_eq' {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂) :
    (oneTerm (b := false) (ctx := c₁)).subst σ = oneTerm := by
  dsimp only [oneTerm, s1Term, PV1Term.subst]; congr 1; funext _; exact zeroTerm_subst_eq' σ

private theorem twoPV1Term_subst_eq' {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂) :
    (twoPV1Term (ctx := c₁)).subst σ = twoPV1Term := by
  dsimp only [twoPV1Term, s0Term, PV1Term.subst]; congr 1; funext _; exact oneTerm_subst_eq' σ

private theorem halfTerm_subst_eq' {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (t : PV1Term false c₁) : (halfTerm t).subst σ = halfTerm (t.subst σ) := rfl

private theorem s1Term_subst_eq' {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (t : PV1Term false c₁) : (s1Term t).subst σ = s1Term (t.subst σ) := rfl

/-- `rsuvCarrier` commutes with simultaneous `PV₁` term substitution. -/
@[simp] theorem rsuvCarrier_subst {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂) (B : RSUVBind c₁) :
    ∀ t : NumTerm, (rsuvCarrier B t).subst σ = rsuvCarrier (B.subst σ) t
  | .var _ => rfl
  | .zero => zeroTerm_subst_eq' σ
  | .one => oneTerm_subst_eq' σ
  | .len X => halfTerm_subst_eq' σ (B.strC X)
  | .add t₁ t₂ => by
      dsimp only [rsuvCarrier]; rw [concatOnesTerm_subst, rsuvCarrier_subst σ B t₁, rsuvCarrier_subst σ B t₂]
  | .mul t₁ t₂ => by
      dsimp only [rsuvCarrier]; rw [halfSmashTerm_subst, rsuvCarrier_subst σ B t₁, rsuvCarrier_subst σ B t₂]

private theorem pushNum_subst_lift {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (B : RSUVBind c₁) (x : Nat) (cb : PV1Term false c₁) :
    (B.pushNum x cb).subst (liftSubst σ) = (B.subst σ).pushNum x (cb.subst σ) := by
  cases B with | mk nC sC =>
  dsimp only [RSUVBind.pushNum, RSUVBind.subst]
  congr 1
  · funext z
    rcases Decidable.em (z = x) with hz | hz
    · simp only [hz, ↓reduceIte, shlCarrierTerm_subst, pv1Term_subst_liftSubst_rename_succ]; rfl
    · simp only [hz, ↓reduceIte, pv1Term_subst_liftSubst_rename_succ]
  · funext X; exact pv1Term_subst_liftSubst_rename_succ σ (sC X)

private theorem pushStr_subst_lift {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (B : RSUVBind c₁) (X : Nat) :
    (B.pushStr X).subst (liftSubst σ) = (B.subst σ).pushStr X := by
  cases B with | mk nC sC =>
  dsimp only [RSUVBind.pushStr, RSUVBind.subst]
  congr 1
  · funext z; exact pv1Term_subst_liftSubst_rename_succ σ (nC z)
  · funext Z
    rcases Decidable.em (Z = X) with hZ | hZ
    · simp only [hZ, ↓reduceIte]; rfl
    · simp only [hZ, ↓reduceIte, pv1Term_subst_liftSubst_rename_succ]

/-- `rsuvToSingle0` commutes with simultaneous `PV₁` term substitution. -/
@[simp] theorem rsuvToSingle0_subst {c₁ c₂ : Nat} :
    ∀ (σ : Fin c₁ → PV1Term false c₂) (B : RSUVBind c₁) (φ : SigmaB0Form),
      (rsuvToSingle0 B φ).subst σ = rsuvToSingle0 (B.subst σ) φ
  | σ, B, .eq t₁ t₂ => by simp only [rsuvToSingle0, BussForm.subst, bitLenTerm_subst, rsuvCarrier_subst]
  | σ, B, .le t₁ t₂ => by simp only [rsuvToSingle0, BussForm.subst, bitLenTerm_subst, rsuvCarrier_subst]
  | σ, B, .lt t₁ t₂ => by
      simp only [rsuvToSingle0, BussForm.subst, rsuvSuccTerm_subst, bitLenTerm_subst, rsuvCarrier_subst]
  | σ, B, .mem t X => by
      simp only [rsuvToSingle0, BussForm.subst, rsuvSuccTerm_subst, bitLenTerm_subst,
        halfTerm_subst_eq', bitTestTerm_subst, oneTerm_subst_eq', rsuvCarrier_subst]; rfl
  | _, _, .const false | _, _, .const true => rfl
  | σ, B, .neg φ => congrArg BussForm.neg (rsuvToSingle0_subst σ B φ)
  | σ, B, .and φ ψ =>
      congrArg₂ BussForm.conj (rsuvToSingle0_subst σ B φ) (rsuvToSingle0_subst σ B ψ)
  | σ, B, .or φ ψ =>
      congrArg₂ BussForm.disj (rsuvToSingle0_subst σ B φ) (rsuvToSingle0_subst σ B ψ)
  | σ, B, .bAll x b φ => by
      dsimp only [rsuvToSingle0, BussForm.subst]
      rw [rsuvToSingle0_subst (liftSubst σ) (B.pushNum x (rsuvCarrier B b)) φ, pushNum_subst_lift]
      simp only [rsuvSuccTerm_subst, bitLenTerm_subst, PV1Term.subst, liftSubst, Fin.cases_zero,
        pv1Term_subst_liftSubst_rename_succ, rsuvCarrier_subst]
  | σ, B, .bEx x b φ => by
      dsimp only [rsuvToSingle0, BussForm.subst]
      rw [rsuvToSingle0_subst (liftSubst σ) (B.pushNum x (rsuvCarrier B b)) φ, pushNum_subst_lift]
      simp only [rsuvSuccTerm_subst, bitLenTerm_subst, PV1Term.subst, liftSubst, Fin.cases_zero,
        pv1Term_subst_liftSubst_rename_succ, rsuvCarrier_subst]

/-- `rsuvToSingle` commutes with simultaneous `PV₁` term substitution. -/
@[simp] theorem rsuvToSingle_subst {c₁ c₂ : Nat} :
    ∀ (σ : Fin c₁ → PV1Term false c₂) (B : RSUVBind c₁) (ψ : SOForm),
      (rsuvToSingle B ψ).subst σ = rsuvToSingle (B.subst σ) ψ
  | σ, B, .s0 φ => rsuvToSingle0_subst σ B φ
  | σ, B, .and φ ψ => congrArg₂ BussForm.conj (rsuvToSingle_subst σ B φ) (rsuvToSingle_subst σ B ψ)
  | σ, B, .or φ ψ => congrArg₂ BussForm.disj (rsuvToSingle_subst σ B φ) (rsuvToSingle_subst σ B ψ)
  | σ, B, .bAll x b φ => by
      dsimp only [rsuvToSingle, BussForm.subst]
      rw [rsuvToSingle_subst (liftSubst σ) (B.pushNum x (rsuvCarrier B b)) φ, pushNum_subst_lift]
      simp only [rsuvSuccTerm_subst, bitLenTerm_subst, PV1Term.subst, liftSubst, Fin.cases_zero,
        pv1Term_subst_liftSubst_rename_succ, rsuvCarrier_subst]
  | σ, B, .bEx x b φ => by
      dsimp only [rsuvToSingle, BussForm.subst]
      rw [rsuvToSingle_subst (liftSubst σ) (B.pushNum x (rsuvCarrier B b)) φ, pushNum_subst_lift]
      simp only [rsuvSuccTerm_subst, bitLenTerm_subst, PV1Term.subst, liftSubst, Fin.cases_zero,
        pv1Term_subst_liftSubst_rename_succ, rsuvCarrier_subst]
  | σ, B, .exStr X t φ => by
      dsimp only [rsuvToSingle, BussForm.subst]
      rw [rsuvToSingle_subst (liftSubst σ) (B.pushStr X) φ, pushStr_subst_lift]
      simp only [rsuvSmashTerm_subst, twoPV1Term_subst_eq', s1Term_subst_eq', oneTerm_subst_eq',
        bitLenTerm_subst, halfTerm_subst_eq', PV1Term.subst, liftSubst, Fin.cases_zero,
        pv1Term_subst_liftSubst_rename_succ, rsuvCarrier_subst]
  | σ, B, .allStr X t φ => by
      dsimp only [rsuvToSingle, BussForm.subst]
      rw [rsuvToSingle_subst (liftSubst σ) (B.pushStr X) φ, pushStr_subst_lift]
      simp only [rsuvSmashTerm_subst, twoPV1Term_subst_eq', s1Term_subst_eq', oneTerm_subst_eq',
        bitLenTerm_subst, halfTerm_subst_eq', PV1Term.subst, liftSubst, Fin.cases_zero,
        pv1Term_subst_liftSubst_rename_succ, rsuvCarrier_subst]

/-- `rsuvToSingle` commutes with variable renaming (`(rsuvToSingle B ψ).rename r = rsuvToSingle (B.rename r) ψ`). -/
@[simp] theorem rsuvToSingle_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (B : RSUVBind c₁) (ψ : SOForm) :
    (rsuvToSingle B ψ).rename r = rsuvToSingle (B.rename r) ψ := by
  rw [← bussForm_subst_of_rename, rsuvToSingle_subst]
  have hb : B.subst (fun i => .var (r i)) = B.rename r := by
    cases B with | mk nC sC =>
    dsimp only [RSUVBind.subst, RSUVBind.rename]
    congr 1 <;> (funext _; exact pv1Term_subst_of_rename r _)
  rw [hb]

/-- `rsuvToSingle0` commutes with variable renaming. -/
@[simp] theorem rsuvToSingle0_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (B : RSUVBind c₁) (φ : SigmaB0Form) :
    (rsuvToSingle0 B φ).rename r = rsuvToSingle0 (B.rename r) φ :=
  rsuvToSingle_rename r B (.s0 φ)

/-- Fresh string variable elimination for `Sig11` under `rsuvToSingle` in `FullS12ProofAx S12RsuvAx`. -/
theorem s12Rsuv_sig11_freshZ {ctx : Nat} (B : RSUVBind ctx) (Z : Nat) :
    ∀ (δ : Sig11), δ.Fresh Z →
      FullS12ProofAx S12RsuvAx [rsuvToSingle (B.pushStr Z) δ.toSO]
        [rsuvToSingle (B.rename Fin.succ) δ.toSO]
  | .s0 α, hZ => by
      refine s12Rsuv_sigma0b_valid
        (fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ isSigma0b_rsuvToSingle0 _ α)
          (fun m' => False.elim (List.not_mem_nil m')))
        (fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ isSigma0b_rsuvToSingle0 _ α)
          (fun m' => False.elim (List.not_mem_nil m'))) fun ρ' hall => ⟨_, List.mem_cons_self, ?_⟩
      have h1 := (evalSigma0b_iff_sat ρ' (isSigma0b_rsuvToSingle0 _ α)).mp (hall _ List.mem_cons_self)
      let y := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
      have hr : ρ' = consEnv y env := by funext i; cases i using Fin.cases <;> rfl
      rw [hr, rsuvToSingle0_sat_iff, (B.pushStr_envs env Z y).1, (B.pushStr_envs env Z y).2, hZ] at h1
      rw [hr]; apply (evalSigma0b_iff_sat _ (isSigma0b_rsuvToSingle0 _ α)).mpr
      rw [rsuvToSingle0_sat_iff, (rsuvBind_toEnvs_rename Fin.succ B (consEnv y env)).1,
        (rsuvBind_toEnvs_rename Fin.succ B (consEnv y env)).2]
      exact h1
  | .ex Y s β, ⟨hYZ, hsZ, hβZ⟩ => by
      have h := s12Rsuv_exStr_congr (Γ₀ := []) (fun _ m => False.elim (List.not_mem_nil m))
        (B.pushStr Z) (B.rename Fin.succ) Y s s β β fun ρ' _ => by
        let y := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
        have hr : ρ' = consEnv y env := by funext i; cases i using Fin.cases <;> rfl
        rw [hr, (B.pushStr_envs env Z y).1, (B.pushStr_envs env Z y).2,
          (rsuvBind_toEnvs_rename Fin.succ B (consEnv y env)).1,
          (rsuvBind_toEnvs_rename Fin.succ B (consEnv y env)).2]
        refine ⟨hsZ _ _ _, fun w _ hw => ?_⟩
        rwa [updateEnv_comm _ _ _ (Ne.symm hYZ), hβZ] at hw
      exact h

/-- Pointwise right-sequent implication lifting over a list in `FullS12ProofAx`. -/
theorem fullS12_mapR {Ax : ∀ ctx, BussForm ctx → Prop} {ctx : Nat} {α : Type}
    (f g : α → BussForm ctx) {Γ : List (BussForm ctx)} :
    ∀ (l : List α) (Δ₀ : List (BussForm ctx)),
      (∀ x ∈ l, FullS12ProofAx Ax [f x] [g x]) →
      FullS12ProofAx Ax Γ (l.map f ++ Δ₀) →
      FullS12ProofAx Ax Γ (l.map g ++ Δ₀)
  | [], _, _, π => π
  | x :: xs, Δ₀, hfg, π => by
      simp only [List.map_cons, List.cons_append] at π ⊢
      have π_cut : FullS12ProofAx Ax Γ (xs.map f ++ (g x :: Δ₀)) :=
        .cut (f x)
          (.weaken (fun _ m => m) (fun d md => by
            rcases List.mem_cons.mp md with rfl | md'
            · exact List.mem_cons_self
            · refine List.mem_cons_of_mem _ ?_
              rcases List.mem_append.mp md' with m1 | m2
              · exact List.mem_append_left _ m1
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ m2)) π)
          (.weaken (fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ List.mem_cons_self)
              (fun m' => False.elim (List.not_mem_nil m')))
            (fun _ m => (List.mem_cons.mp m).elim
              (fun e => e ▸ List.mem_append_right _ List.mem_cons_self)
              (fun m' => False.elim (List.not_mem_nil m'))) (hfg x List.mem_cons_self))
      have π_ih := fullS12_mapR f g xs (g x :: Δ₀)
        (fun y hy => hfg y (List.mem_cons_of_mem _ hy)) π_cut
      exact .weaken (fun _ m => m) (fun d md => by
        rcases List.mem_append.mp md with m1 | m2
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ m1)
        · rcases List.mem_cons.mp m2 with rfl | m3
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ m3)) π_ih

/-- Iterated left-cut discharging a list `L` of proved formulas from `L ++ Γ ⊢ Δ`. -/
theorem fullS12_cutAllL {Ax : ∀ ctx, BussForm ctx → Prop} {ctx : Nat}
    {Δ : List (BussForm ctx)} :
    ∀ (L : List (BussForm ctx)) (Γ : List (BussForm ctx)),
      (∀ f ∈ L, FullS12ProofAx Ax Γ [f]) →
      FullS12ProofAx Ax (L ++ Γ) Δ →
      FullS12ProofAx Ax Γ Δ
  | [], _, _, π => π
  | f :: fs, Γ, hf, π =>
      .cut f
        (.weaken (fun _ m => m) (fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ List.mem_cons_self)
          (fun m' => False.elim (List.not_mem_nil m'))) (hf f List.mem_cons_self))
        (fullS12_cutAllL fs (f :: Γ)
          (fun g mg => .weaken (fun _ m => List.mem_cons_of_mem _ m) (fun _ m => m)
            (hf g (List.mem_cons_of_mem _ mg)))
          (.weaken (fun a ma => by
              rcases List.mem_cons.mp ma with rfl | ma'
              · exact List.mem_append_right _ List.mem_cons_self
              · rcases List.mem_append.mp ma' with m1 | m2
                · exact List.mem_append_left _ m1
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ m2))
            (fun _ m => m) π))

/-- Update a single number-variable carrier binding in an `RSUVBind` environment map. -/
def setNumBind {c : Nat} (B : RSUVBind c) (x' : Nat) (ct : PV1Term false c) : RSUVBind c where
  numC z := if z = x' then ct else B.numC z
  strC := B.strC

/-- Environment evaluation law for `setNumBind`. -/
theorem setNumBind_envs {c : Nat} (B : RSUVBind c) (x' : Nat) (ct : PV1Term false c)
    (env : Fin c → Nat) :
    (setNumBind B x' ct).toNumEnv env = updateEnv (B.toNumEnv env) x' (bitLen (evalTermPure env ct)) ∧
    (setNumBind B x' ct).toStrEnv env = B.toStrEnv env := by
  refine ⟨funext fun z => ?_, rfl⟩
  dsimp only [RSUVBind.toNumEnv, setNumBind, updateEnv]
  rcases Decidable.em (z = x') with hz | hz <;> simp only [hz, ↓reduceIte]

/-- Updating a fresh number variable `x' > t.maxVar` leaves `NumTerm.eval` unchanged. -/
theorem eval_numTerm_update_fresh (x' v : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (t : NumTerm) (ht : t.maxVar < x') :
    t.eval (updateEnv ρ x' v) σ = t.eval ρ σ :=
  evalLen_update_fresh x' v ρ (fun X => (σ X).length) t ht


/-! ### Unique-Witness Collapse Combinators & `PV₁` Graph Equivalence in `S¹₂` -/

/-- Bidirectional `FullS12ProofAx S12RsuvAx` equivalence under `Σ₀ᵇ` side hypotheses `Γ₀`. -/
def S12Iff {ctx : Nat} (Γ₀ : List (BussForm ctx)) (A B : BussForm ctx) : Prop :=
  FullS12ProofAx S12RsuvAx (A :: Γ₀) [B] ∧ FullS12ProofAx S12RsuvAx (B :: Γ₀) [A]

/-- Reflexivity of `S12Iff`. -/
theorem S12Iff.refl {ctx : Nat} {Γ₀ : List (BussForm ctx)} (A : BussForm ctx) : S12Iff Γ₀ A A :=
  ⟨.ax List.mem_cons_self List.mem_cons_self, .ax List.mem_cons_self List.mem_cons_self⟩

/-- Symmetry of `S12Iff`. -/
theorem S12Iff.symm {ctx : Nat} {Γ₀ : List (BussForm ctx)} {A B : BussForm ctx} (h : S12Iff Γ₀ A B) :
    S12Iff Γ₀ B A := ⟨h.2, h.1⟩

/-- Transitivity of `S12Iff`. -/
theorem S12Iff.trans {ctx : Nat} {Γ₀ : List (BussForm ctx)} {A B C : BussForm ctx}
    (h1 : S12Iff Γ₀ A B) (h2 : S12Iff Γ₀ B C) : S12Iff Γ₀ A C :=
  ⟨fullS12_cut1L B h1.1 (.weaken (fun g mg => by
      rcases List.mem_cons.mp mg with rfl | m'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m')) (fun _ m => m) h2.1),
   fullS12_cut1L B h2.2 (.weaken (fun g mg => by
      rcases List.mem_cons.mp mg with rfl | m'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m')) (fun _ m => m) h1.2)⟩

/-- Monotonicity of `S12Iff` under strengthening `Γ₀ ⊆ Γ₀'`. -/
theorem S12Iff.mono {ctx : Nat} {Γ₀ Γ₀' : List (BussForm ctx)} {A B : BussForm ctx}
    (hsub : ∀ g ∈ Γ₀, g ∈ Γ₀') (h : S12Iff Γ₀ A B) : S12Iff Γ₀' A B :=
  ⟨.weaken (fun g mg => by
      rcases List.mem_cons.mp mg with rfl | m'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub g m')) (fun _ m => m) h.1,
   .weaken (fun g mg => by
      rcases List.mem_cons.mp mg with rfl | m'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub g m')) (fun _ m => m) h.2⟩

/-- Any two semantically equivalent `Σ₀ᵇ` formulas under `Γ₀` satisfy `S12Iff Γ₀ A B`. -/
theorem S12Iff.ofSigma0b {ctx : Nat} {Γ₀ : List (BussForm ctx)} {A B : BussForm ctx}
    (hΓ₀ : ∀ g ∈ Γ₀, IsSigma0b g = true) (hA : IsSigma0b A = true) (hB : IsSigma0b B = true)
    (heq : ∀ env : Fin ctx → Nat, (∀ g ∈ Γ₀, evalSigma0b env g = true) → (Sat env A ↔ Sat env B)) :
    S12Iff Γ₀ A B :=
  ⟨s12Rsuv_s0_1 (fun g mg => by rcases List.mem_cons.mp mg with rfl | m'; exact hA; exact hΓ₀ g m')
     hB fun env hall =>
       (evalSigma0b_iff_sat env hB).mpr ((heq env fun g mg => hall g (List.mem_cons_of_mem _ mg)).mp
         ((evalSigma0b_iff_sat env hA).mp (hall A List.mem_cons_self))),
   s12Rsuv_s0_1 (fun g mg => by rcases List.mem_cons.mp mg with rfl | m'; exact hB; exact hΓ₀ g m')
     hA fun env hall =>
       (evalSigma0b_iff_sat env hA).mpr ((heq env fun g mg => hall g (List.mem_cons_of_mem _ mg)).mpr
         ((evalSigma0b_iff_sat env hB).mp (hall B List.mem_cons_self)))⟩

/-- Conjunction congruence for `S12Iff`. -/
theorem S12Iff.conj {ctx : Nat} {Γ₀ : List (BussForm ctx)} {A₁ A₂ B₁ B₂ : BussForm ctx}
    (h1 : S12Iff Γ₀ A₁ B₁) (h2 : S12Iff Γ₀ A₂ B₂) : S12Iff Γ₀ (.conj A₁ A₂) (.conj B₁ B₂) :=
  ⟨.conjL (.conjR
      (.weaken (fun g mg => by
        rcases List.mem_cons.mp mg with rfl | m'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m')) (fun _ m => m) h1.1)
      (.weaken (fun g mg => by
        rcases List.mem_cons.mp mg with rfl | m'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m')) (fun _ m => m) h2.1)),
   .conjL (.conjR
      (.weaken (fun g mg => by
        rcases List.mem_cons.mp mg with rfl | m'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m')) (fun _ m => m) h1.2)
      (.weaken (fun g mg => by
        rcases List.mem_cons.mp mg with rfl | m'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m')) (fun _ m => m) h2.2))⟩

/-- Disjunction congruence for `S12Iff`. -/
theorem S12Iff.disj {ctx : Nat} {Γ₀ : List (BussForm ctx)} {A₁ A₂ B₁ B₂ : BussForm ctx}
    (h1 : S12Iff Γ₀ A₁ B₁) (h2 : S12Iff Γ₀ A₂ B₂) : S12Iff Γ₀ (.disj A₁ A₂) (.disj B₁ B₂) :=
  ⟨.disjL (.disjR (fullS12_wknR1 h1.1)) (.disjR (.weaken (fun _ m => m)
      (fun _ m => List.mem_cons_of_mem _ m) h2.1)),
   .disjL (.disjR (fullS12_wknR1 h1.2)) (.disjR (.weaken (fun _ m => m)
      (fun _ m => List.mem_cons_of_mem _ m) h2.2))⟩

/-- Guarded disjunction congruence for `S12Iff` (`(G₁ ∧ A₁) ∨ (G₂ ∧ A₂)`). -/
theorem S12Iff.guardedDisj {ctx : Nat} {Γ₀ : List (BussForm ctx)} {G₁ G₂ A₁ A₂ B₁ B₂ : BussForm ctx}
    (h1 : S12Iff (G₁ :: Γ₀) A₁ B₁) (h2 : S12Iff (G₂ :: Γ₀) A₂ B₂) :
    S12Iff Γ₀ (.disj (.conj G₁ A₁) (.conj G₂ A₂)) (.disj (.conj G₁ B₁) (.conj G₂ B₂)) := by
  have hc : ∀ (G X Y : BussForm ctx), FullS12ProofAx S12RsuvAx (X :: G :: Γ₀) [Y] →
      FullS12ProofAx S12RsuvAx (.conj G X :: Γ₀) [.conj G Y] := fun _ _ _ hp =>
    .conjL (.conjR (.ax List.mem_cons_self List.mem_cons_self)
      (.weaken (fun g mg => by
          rcases List.mem_cons.mp mg with rfl | mg1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp mg1 with rfl | mg2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mg2))
        (fun _ m => m) hp))
  exact S12Iff.disj ⟨hc _ _ _ h1.1, hc _ _ _ h1.2⟩ ⟨hc _ _ _ h2.1, hc _ _ _ h2.2⟩

/-- Implication congruence for `S12Iff`. -/
theorem S12Iff.impl {ctx : Nat} {Γ₀ : List (BussForm ctx)} {A₁ A₂ B₁ B₂ : BussForm ctx}
    (h1 : S12Iff Γ₀ A₁ B₁) (h2 : S12Iff Γ₀ A₂ B₂) : S12Iff Γ₀ (.impl A₁ A₂) (.impl B₁ B₂) :=
  ⟨.implR (.weaken (fun g mg => by
        rcases List.mem_cons.mp mg with rfl | mg1
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp mg1 with rfl | mg2
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mg2)) (fun _ m => m)
      (.implL (fullS12_wknR1 h1.2) (.weaken (fun g mg => by
          rcases List.mem_cons.mp mg with rfl | m'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m')) (fun _ m => m) h2.1))),
   .implR (.weaken (fun g mg => by
        rcases List.mem_cons.mp mg with rfl | mg1
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp mg1 with rfl | mg2
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mg2)) (fun _ m => m)
      (.implL (fullS12_wknR1 h1.1) (.weaken (fun g mg => by
          rcases List.mem_cons.mp mg with rfl | m'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m')) (fun _ m => m) h2.2)))⟩

/-- Bounded existential `.exB` congruence for `S12Iff`. -/
theorem S12Iff.exB {ctx : Nat} {Γ₀ : List (BussForm ctx)} (t : PV1Term false ctx)
    {A B : BussForm (ctx + 1)}
    (h : S12Iff (.le (.var 0) (t.rename Fin.succ) :: Γ₀.map (·.rename Fin.succ)) A B) :
    S12Iff Γ₀ (.exB t A) (.exB t B) := by
  have dir : ∀ (X Y : BussForm (ctx + 1)),
      FullS12ProofAx S12RsuvAx (X :: .le (.var 0) (t.rename Fin.succ) :: Γ₀.map (·.rename Fin.succ)) [Y] →
      FullS12ProofAx S12RsuvAx (.exB t X :: Γ₀) [.exB t Y] := fun X Y hp => by
    have hY_id : ((Y.rename (liftRen Fin.succ)).subst (substOne (.var 0))) = Y := by
      rw [bussForm_subst_rename]
      refine (congrArg (fun σ => Y.subst σ) ?_).trans (bussForm_subst_var Y)
      funext j; cases j using Fin.cases <;> rfl
    refine .exBL (.weaken (fun _ m => m)
      (fun d md => by
        rcases List.mem_cons.mp md with rfl | m1
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact List.mem_cons_self
          · exact False.elim (List.not_mem_nil m2))
      (FullS12ProofAx.exBR (.var 0) (.ax List.mem_cons_self List.mem_cons_self) ?_))
    rw [hY_id]
    exact fullS12_wknR1 (.weaken (fun g mg => by
        rcases List.mem_cons.mp mg with rfl | mg1
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp mg1 with rfl | mg2
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mg2))
      (fun _ m => m) hp)
  exact ⟨dir A B h.1, dir B A h.2⟩

/-- Sharply bounded existential `.exSharp` congruence for `S12Iff`. -/
theorem S12Iff.exSharp {ctx : Nat} {Γ₀ : List (BussForm ctx)} (t : PV1Term false ctx)
    {A B : BussForm (ctx + 1)}
    (h : S12Iff (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: Γ₀.map (·.rename Fin.succ)) A B) :
    S12Iff Γ₀ (.exSharp t A) (.exSharp t B) := by
  have dir : ∀ (X Y : BussForm (ctx + 1)),
      FullS12ProofAx S12RsuvAx
        (X :: .le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: Γ₀.map (·.rename Fin.succ)) [Y] →
      FullS12ProofAx S12RsuvAx (.exSharp t X :: Γ₀) [.exSharp t Y] := fun X Y hp => by
    have hY_id : ((Y.rename (liftRen Fin.succ)).subst (substOne (.var 0))) = Y := by
      rw [bussForm_subst_rename]
      refine (congrArg (fun σ => Y.subst σ) ?_).trans (bussForm_subst_var Y)
      funext j; cases j using Fin.cases <;> rfl
    refine .exSharpL (.weaken (fun _ m => m)
      (fun d md => by
        rcases List.mem_cons.mp md with rfl | m1
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact List.mem_cons_self
          · exact False.elim (List.not_mem_nil m2))
      (FullS12ProofAx.exSharpR (.var 0) (.ax List.mem_cons_self List.mem_cons_self) ?_))
    rw [hY_id]
    exact fullS12_wknR1 (.weaken (fun g mg => by
        rcases List.mem_cons.mp mg with rfl | mg1
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp mg1 with rfl | mg2
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mg2))
      (fun _ m => m) hp)
  exact ⟨dir A B h.1, dir B A h.2⟩

/-- Sharply bounded universal `.allSharp` congruence for `S12Iff`. -/
theorem S12Iff.allSharp {ctx : Nat} {Γ₀ : List (BussForm ctx)} (t : PV1Term false ctx)
    {A B : BussForm (ctx + 1)}
    (h : S12Iff (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: Γ₀.map (·.rename Fin.succ)) A B) :
    S12Iff Γ₀ (.allSharp t A) (.allSharp t B) := by
  have dir : ∀ (X Y : BussForm (ctx + 1)),
      FullS12ProofAx S12RsuvAx
        (X :: .le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: Γ₀.map (·.rename Fin.succ)) [Y] →
      FullS12ProofAx S12RsuvAx (.allSharp t X :: Γ₀) [.allSharp t Y] := fun X Y hp => by
    have hX_id : ((X.rename (liftRen Fin.succ)).subst (substOne (.var 0))) = X := by
      rw [bussForm_subst_rename]
      refine (congrArg (fun σ => X.subst σ) ?_).trans (bussForm_subst_var X)
      funext j; cases j using Fin.cases <;> rfl
    refine .allSharpR (.weaken (fun g mg => by
        rcases List.mem_cons.mp mg with rfl | mg1
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp mg1 with rfl | mg2
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mg2)) (fun _ m => m) ?_)
    refine FullS12ProofAx.allSharpL (.var 0)
      (.ax List.mem_cons_self List.mem_cons_self) ?_
    rw [hX_id]; exact hp
  exact ⟨dir A B h.1, dir B A h.2⟩

/-- Two-sorted `.bAll x b` congruence for `rsuvToSingle` in `S12Iff`. -/
theorem S12Iff.rsuvBAll {ctx : Nat} {Γ₀ : List (BussForm ctx)} (B : RSUVBind ctx)
    (x : Nat) (b : NumTerm) {φ ψ : SOForm}
    (h : S12Iff (.le (rsuvSuccTerm (.var 0)) (bitLenTerm ((rsuvCarrier B b).rename Fin.succ)) ::
      Γ₀.map (·.rename Fin.succ))
      (rsuvToSingle (B.pushNum x (rsuvCarrier B b)) φ)
      (rsuvToSingle (B.pushNum x (rsuvCarrier B b)) ψ)) :
    S12Iff Γ₀ (rsuvToSingle B (.bAll x b φ)) (rsuvToSingle B (.bAll x b ψ)) := by
  dsimp only [rsuvToSingle]
  refine S12Iff.allSharp (rsuvCarrier B b) ?_
  have himp : ∀ (G X Y : BussForm (ctx + 1)),
      FullS12ProofAx S12RsuvAx (X :: G :: .le (.var 0) (bitLenTerm ((rsuvCarrier B b).rename Fin.succ)) ::
        Γ₀.map (·.rename Fin.succ)) [Y] →
      FullS12ProofAx S12RsuvAx
        (.impl G X :: .le (.var 0) (bitLenTerm ((rsuvCarrier B b).rename Fin.succ)) ::
          Γ₀.map (·.rename Fin.succ)) [.impl G Y] := fun G X Y hp =>
    .implR (.weaken (fun g mg => by
        rcases List.mem_cons.mp mg with rfl | mg1
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp mg1 with rfl | mg2
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mg2)) (fun _ m => m)
      (.implL (.ax List.mem_cons_self List.mem_cons_self) hp))
  have hm : ∀ (G : BussForm (ctx + 1)),
      ∀ g ∈ G :: Γ₀.map (·.rename Fin.succ),
        g ∈ G :: .le (.var 0) (bitLenTerm ((rsuvCarrier B b).rename Fin.succ)) :: Γ₀.map (·.rename Fin.succ) :=
    fun _ g mg => by
      rcases List.mem_cons.mp mg with rfl | m'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m')
  exact ⟨himp _ _ _ (h.mono (hm _)).1, himp _ _ _ (h.mono (hm _)).2⟩

/-- Update a single string-variable RSUV code term in an `RSUVBind` environment map. -/
def setStrBind {c : Nat} (B : RSUVBind c) (Z : Nat) (u : PV1Term false c) : RSUVBind c where
  numC := B.numC
  strC W := if W = Z then u else B.strC W

/-- Environment evaluation law for `setStrBind`. -/
theorem setStrBind_envs {c : Nat} (B : RSUVBind c) (Z : Nat) (u : PV1Term false c)
    (env : Fin c → Nat) :
    (setStrBind B Z u).toNumEnv env = B.toNumEnv env ∧
    (setStrBind B Z u).toStrEnv env = updateEnv (B.toStrEnv env) Z (decodeWordRSUV (evalTermPure env u)) := by
  refine ⟨rfl, funext fun W => ?_⟩
  dsimp only [RSUVBind.toStrEnv, setStrBind, updateEnv]
  rcases Decidable.em (W = Z) with h | h <;> simp only [h, ↓reduceIte]

private theorem pushStr_substOne {c : Nat} (B : RSUVBind c) (Z : Nat) (u : PV1Term false c) :
    (B.pushStr Z).subst (substOne u) = setStrBind B Z u := by
  cases B with | mk nC sC =>
  dsimp only [RSUVBind.pushStr, RSUVBind.subst, setStrBind]
  congr 1
  · funext z; exact pv1Term_substOne_rename_succ u (nC z)
  · funext W; rcases Decidable.em (W = Z) with h | h
    · simp only [h, ↓reduceIte]; rfl
    · simp only [h, ↓reduceIte]; exact pv1Term_substOne_rename_succ u (sC W)

private theorem pushNum_substOne {c : Nat} (B : RSUVBind c) (v : Nat) (cb vt : PV1Term false c) :
    (B.pushNum v cb).subst (substOne vt) = setNumBind B v (shlCarrierTerm cb vt) := by
  cases B with | mk nC sC =>
  dsimp only [RSUVBind.pushNum, RSUVBind.subst, setNumBind]
  congr 1
  · funext z; rcases Decidable.em (z = v) with h | h
    · simp only [h, ↓reduceIte, shlCarrierTerm_subst, pv1Term_substOne_rename_succ]; rfl
    · simp only [h, ↓reduceIte]; exact pv1Term_substOne_rename_succ vt (nC z)
  · funext W; exact pv1Term_substOne_rename_succ vt (sC W)

/-- `PV₁` term computing the RSUV code of `padBinWord |ct| val`. -/
def padBinCodeTerm {c : Nat} (ct val : PV1Term false c) : PV1Term false c :=
  packSigma0bTerm ct (.eq (bitTestTerm (val.rename Fin.succ) (.var 0)) oneTerm)

/-- `decodeWordRSUV` of `padBinCodeTerm ct val` equals `padBinWord |ct| val`. -/
@[simp] theorem decodeWordRSUV_eval_padBinCodeTerm {c : Nat} (env : Fin c → Nat)
    (ct val : PV1Term false c) :
    decodeWordRSUV (evalTermPure env (padBinCodeTerm ct val)) =
      padBinWord (bitLen (evalTermPure env ct)) (evalTermPure env val) := by
  dsimp only [padBinCodeTerm]
  rw [evalTermPure_packSigma0bTerm env ct _ rfl]
  unfold decodeWordRSUV padBinWord
  rw [bitLen_half_encodeStrNat]
  refine tab_congr (bitLen (evalTermPure env ct)) _ _ fun i hi => ?_
  rw [testBit_encodeStrNat_lt _ hi]
  apply Bool.eq_iff_iff.mpr
  dsimp only [evalSigma0b]
  have h1 : evalTermPure (consEnv i env) oneTerm = 1 := rfl
  rw [h1, decide_eq_true_eq, bitTestTerm_eq_one_iff_testBit, evalTermPure_rename_succ]; rfl

/-- `padBinCodeTerm ct val` always evaluates to a positive RSUV code `≥ 1`. -/
theorem evalTermPure_padBinCodeTerm_pos {c : Nat} (env : Fin c → Nat) (ct val : PV1Term false c) :
    1 ≤ evalTermPure env (padBinCodeTerm ct val) := by
  dsimp only [padBinCodeTerm]; rw [evalTermPure_packSigma0bTerm env ct _ rfl]; exact encodeStrNat_pos _ _

/-- `bitLen (padBinCodeTerm ct val / 2)` equals `bitLen ct`. -/
@[simp] theorem bitLen_half_eval_padBinCodeTerm {c : Nat} (env : Fin c → Nat)
    (ct val : PV1Term false c) :
    bitLen (evalTermPure env (padBinCodeTerm ct val) / 2) = bitLen (evalTermPure env ct) := by
  dsimp only [padBinCodeTerm]; rw [evalTermPure_packSigma0bTerm env ct _ rfl]; exact bitLen_half_encodeStrNat _ _

/-- `stripSentinelTerm (padBinCodeTerm ct val)` evaluates to `val` whenever `bitLen val ≤ bitLen ct`. -/
theorem eval_stripSentinel_padBinCodeTerm {c : Nat} (env : Fin c → Nat) (ct val : PV1Term false c)
    (h : bitLen (evalTermPure env val) ≤ bitLen (evalTermPure env ct)) :
    evalTermPure env (stripSentinelTerm (padBinCodeTerm ct val)) = evalTermPure env val := by
  rw [evalTermPure_stripSentinelTerm_any, decodeWordRSUV_eval_padBinCodeTerm, binWordToNat_padBinWord h]

private theorem fullS12_eqSubst_rename_succ {Ax : ∀ ctx, BussForm ctx → Prop} {c : Nat}
    (F : BussForm (c + 1)) (u : PV1Term false c) :
    FullS12ProofAx Ax [.eq (.var 0) (u.rename Fin.succ), F] [(F.subst (substOne u)).rename Fin.succ] := by
  have h := (fullS12_eqSubst_any (Ax := Ax) (F.rename (liftRen Fin.succ)) (.var 0) (u.rename Fin.succ)).1
  have hL : (F.rename (liftRen Fin.succ)).subst (substOne (.var 0)) = F := by
    rw [bussForm_subst_rename]
    refine (congrArg (fun σ => F.subst σ) ?_).trans (bussForm_subst_var F)
    funext j; cases j using Fin.cases <;> rfl
  have hR : (F.rename (liftRen Fin.succ)).subst (substOne (u.rename Fin.succ)) =
      (F.subst (substOne u)).rename Fin.succ := by
    rw [bussForm_subst_rename, ← bussForm_subst_of_rename, bussForm_subst_comp]
    congr 1; funext j; rw [pv1Term_subst_of_rename]; cases j using Fin.cases <;> rfl
  rwa [hL, hR] at h

/-- Bidirectional unique-witness collapse for `.exStr Z t (.and G_Z body)` in `FullS12ProofAx S12RsuvAx`. -/
theorem s12_uniqueExStr_iff {ctx : Nat} {Γ₀ : List (BussForm ctx)}
    (hΓ₀ : ∀ g ∈ Γ₀, IsSigma0b g = true)
    (B : RSUVBind ctx) (Z : Nat) (t : NumTerm) (G_Z body : SOForm) (u_Z : PV1Term false ctx)
    (huniq : FullS12ProofAx S12RsuvAx
      (rsuvToSingle (B.pushStr Z) G_Z ::
        .conj (.le oneTerm (.var 0)) (.eq (bitLenTerm (halfTerm (.var 0)))
          (bitLenTerm ((rsuvCarrier B t).rename Fin.succ))) ::
        Γ₀.map (·.rename Fin.succ))
      [.eq (.var 0) (u_Z.rename Fin.succ)])
    (hwit_sem : ∀ env : Fin ctx → Nat, (∀ g ∈ Γ₀, evalSigma0b env g = true) →
      1 ≤ evalTermPure env u_Z ∧
      bitLen (evalTermPure env u_Z / 2) = t.eval (B.toNumEnv env) (B.toStrEnv env))
    (hwit_G : FullS12ProofAx S12RsuvAx Γ₀ [rsuvToSingle (setStrBind B Z u_Z) G_Z]) :
    FullS12ProofAx S12RsuvAx
      (rsuvToSingle B (.exStr Z t (.and G_Z body)) :: Γ₀)
      [rsuvToSingle (setStrBind B Z u_Z) body] ∧
    FullS12ProofAx S12RsuvAx
      (rsuvToSingle (setStrBind B Z u_Z) body :: Γ₀)
      [rsuvToSingle B (.exStr Z t (.and G_Z body))] := by
  let ct := rsuvCarrier B t
  let guardZ : BussForm (ctx + 1) :=
    .conj (.le oneTerm (.var 0)) (.eq (bitLenTerm (halfTerm (.var 0))) (bitLenTerm (ct.rename Fin.succ)))
  have hsub_body : (rsuvToSingle (B.pushStr Z) body).subst (substOne u_Z) =
      rsuvToSingle (setStrBind B Z u_Z) body := by
    rw [rsuvToSingle_subst, pushStr_substOne]
  have hsub_G : (rsuvToSingle (B.pushStr Z) G_Z).subst (substOne u_Z) =
      rsuvToSingle (setStrBind B Z u_Z) G_Z := by
    rw [rsuvToSingle_subst, pushStr_substOne]
  constructor
  · have heq := fullS12_eqSubst_rename_succ (Ax := S12RsuvAx) (rsuvToSingle (B.pushStr Z) body) u_Z
    rw [hsub_body] at heq
    have hin : FullS12ProofAx S12RsuvAx
        (.le (.var 0) ((rsuvSmashTerm twoPV1Term (s1Term ct)).rename Fin.succ) ::
          BussForm.conj guardZ (.conj (rsuvToSingle (B.pushStr Z) G_Z) (rsuvToSingle (B.pushStr Z) body)) ::
          Γ₀.map (·.rename Fin.succ))
        [(rsuvToSingle (setStrBind B Z u_Z) body).rename Fin.succ] := by
      refine .weaken (fun g mg => by
          rcases List.mem_cons.mp mg with rfl | mg1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mg1)) (fun _ m => m) ?_
      refine .conjL (.weaken (fun g mg => by
          rcases List.mem_cons.mp mg with rfl | mg1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp mg1 with rfl | mg2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mg2)) (fun _ m => m) (.conjL ?_))
      exact .cut (.eq (.var 0) (u_Z.rename Fin.succ))
        (fullS12_wknR1 (.weaken (fun g mg => by
            rcases List.mem_cons.mp mg with rfl | mg1
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp mg1 with rfl | mg2
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mg2)))
          (fun _ m => m) huniq))
        (.weaken (fun g mg => by
            rcases List.mem_cons.mp mg with rfl | mg1
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp mg1 with rfl | mg2
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
              · exact False.elim (List.not_mem_nil mg2))
          (fun _ m => m) heq)
    exact .exBL hin
  · have hbd : FullS12ProofAx S12RsuvAx (rsuvToSingle (setStrBind B Z u_Z) body :: Γ₀)
        [.le u_Z (rsuvSmashTerm twoPV1Term (s1Term ct)),
         rsuvToSingle B (.exStr Z t (.and G_Z body))] :=
      .weaken (fun _ m => List.mem_cons_of_mem _ m) (fun _ m => m)
        (s12Rsuv_s0_1 hΓ₀ rfl fun env hall => by
          obtain ⟨hpos, hlen⟩ := hwit_sem env hall
          rw [evalSigma0b, decide_eq_true_eq, evalTermPure_rsuvSmashTerm,
            ← encodeWordRSUV_decodeWordRSUV hpos]
          exact encodeWordRSUV_le_smash_two_s1 _ _
            (by rw [length_decodeWordRSUV, hlen]; exact (bitLen_eval_rsuvCarrier B env t).symm))
    have hgd : FullS12ProofAx S12RsuvAx (rsuvToSingle (setStrBind B Z u_Z) body :: Γ₀)
        [guardZ.subst (substOne u_Z), rsuvToSingle B (.exStr Z t (.and G_Z body))] :=
      .weaken (fun _ m => List.mem_cons_of_mem _ m) (fun _ m => m)
        (s12Rsuv_s0_1 hΓ₀ (by rw [isSigma0b_subst]; rfl) fun env hall => by
          obtain ⟨hpos, hlen⟩ := hwit_sem env hall
          apply (evalSigma0b_iff_sat env (by rw [isSigma0b_subst]; rfl)).mpr
          rw [sat_subst, evalTermPure_substOne_cons]
          refine ⟨hpos, ?_⟩
          have hh : evalTermPure (consEnv (evalTermPure env u_Z) env) (halfTerm (.var 0)) =
              evalTermPure env u_Z / 2 := rfl
          rw [Sat, evalTermPure_bitLenTerm, hh, evalTermPure_bitLenTerm,
            evalTermPure_rename_succ, bitLen_eval_rsuvCarrier]
          exact hlen)
    have hbody_sub : (BussForm.conj guardZ (.conj (rsuvToSingle (B.pushStr Z) G_Z)
        (rsuvToSingle (B.pushStr Z) body))).subst (substOne u_Z) =
        .conj (guardZ.subst (substOne u_Z))
          (.conj (rsuvToSingle (setStrBind B Z u_Z) G_Z) (rsuvToSingle (setStrBind B Z u_Z) body)) := by
      dsimp only [BussForm.subst]; rw [hsub_G, hsub_body]
    have hconj : FullS12ProofAx S12RsuvAx (rsuvToSingle (setStrBind B Z u_Z) body :: Γ₀)
        [(BussForm.conj guardZ (.conj (rsuvToSingle (B.pushStr Z) G_Z)
          (rsuvToSingle (B.pushStr Z) body))).subst (substOne u_Z),
         rsuvToSingle B (.exStr Z t (.and G_Z body))] := by
      rw [hbody_sub]
      exact .conjR hgd (.conjR
        (fullS12_wknR1 (.weaken (fun _ m => List.mem_cons_of_mem _ m) (fun _ m => m) hwit_G))
        (.ax List.mem_cons_self List.mem_cons_self))
    exact .weaken (fun _ m => m)
      (fun d md => (List.mem_cons.mp md).elim (fun e => e ▸ List.mem_cons_self)
        (fun m' => (List.mem_cons.mp m').elim (fun e => e ▸ List.mem_cons_self)
          (fun m'' => False.elim (List.not_mem_nil m''))))
      (FullS12ProofAx.exBR u_Z hbd hconj)

/-- Specialization of `s12_uniqueExStr_iff` when `G_Z = .s0 α` uniquely determines `w = decodeWordRSUV u_Z`. -/
theorem s12_exStr_s0_iff {ctx : Nat} {Γ₀ : List (BussForm ctx)}
    (hΓ₀ : ∀ g ∈ Γ₀, IsSigma0b g = true)
    (B : RSUVBind ctx) (Z : Nat) (t : NumTerm) (α : SigmaB0Form) (body : SOForm) (u_Z : PV1Term false ctx)
    (hspec : ∀ env : Fin ctx → Nat, (∀ g ∈ Γ₀, evalSigma0b env g = true) →
      let n := t.eval (B.toNumEnv env) (B.toStrEnv env)
      let w0 := decodeWordRSUV (evalTermPure env u_Z)
      1 ≤ evalTermPure env u_Z ∧ bitLen (evalTermPure env u_Z / 2) = n ∧
      satSigmaB0 (B.toNumEnv env) (updateEnv (B.toStrEnv env) Z w0) α = true ∧
      (∀ w : Word, w.length = n →
        satSigmaB0 (B.toNumEnv env) (updateEnv (B.toStrEnv env) Z w) α = true → w = w0)) :
    FullS12ProofAx S12RsuvAx
      (rsuvToSingle B (.exStr Z t (.and (.s0 α) body)) :: Γ₀)
      [rsuvToSingle (setStrBind B Z u_Z) body] ∧
    FullS12ProofAx S12RsuvAx
      (rsuvToSingle (setStrBind B Z u_Z) body :: Γ₀)
      [rsuvToSingle B (.exStr Z t (.and (.s0 α) body))] := by
  refine s12_uniqueExStr_iff hΓ₀ B Z t (.s0 α) body u_Z ?_
    (fun env hall => ⟨(hspec env hall).1, (hspec env hall).2.1⟩) ?_
  · refine s12Rsuv_s0_1 (fun g mg => by
        rcases List.mem_cons.mp mg with rfl | mg1
        · exact isSigma0b_rsuvToSingle0 _ α
        · rcases List.mem_cons.mp mg1 with rfl | mg2
          · rfl
          · obtain ⟨γ, mγ, rfl⟩ := List.mem_map.mp mg2; rw [isSigma0b_rename]; exact hΓ₀ γ mγ)
      rfl fun ρ' hall => ?_
    let y := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
    have hr : ρ' = consEnv y env := by funext i; cases i using Fin.cases <;> rfl
    have hΓ₀_ev : ∀ g ∈ Γ₀, evalSigma0b env g = true := fun g mg => by
      have hm := hall (g.rename Fin.succ)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem mg)))
      rwa [hr, evalSigma0b_rename] at hm
    obtain ⟨hu1, _, _, huniq_w⟩ := hspec env hΓ₀_ev
    have hgd := (evalSigma0b_iff_sat ρ' rfl).mp (hall _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [hr] at hgd; obtain ⟨hy1, hylen⟩ := hgd
    have hh0 : evalTermPure (consEnv y env) (halfTerm (.var 0)) = y / 2 := rfl
    rw [Sat, evalTermPure_bitLenTerm, hh0, evalTermPure_bitLenTerm,
      evalTermPure_rename_succ, bitLen_eval_rsuvCarrier] at hylen
    have hα_ev := (evalSigma0b_iff_sat ρ' (isSigma0b_rsuvToSingle0 _ α)).mp (hall _ List.mem_cons_self)
    rw [hr, rsuvToSingle0_sat_iff, (B.pushStr_envs env Z y).1, (B.pushStr_envs env Z y).2] at hα_ev
    have hw_eq := huniq_w (decodeWordRSUV y) (by rw [length_decodeWordRSUV]; exact hylen) hα_ev
    have hy1' : 1 ≤ y := hy1
    have hy_eq : y = evalTermPure env u_Z := by
      rw [← encodeWordRSUV_decodeWordRSUV hy1', hw_eq, encodeWordRSUV_decodeWordRSUV hu1]
    rw [hr]
    change decide (y = evalTermPure (consEnv y env) (u_Z.rename Fin.succ)) = true
    rw [evalTermPure_rename_succ]; exact decide_eq_true hy_eq
  · refine s12Rsuv_s0_1 hΓ₀ (isSigma0b_rsuvToSingle0 _ α) fun env hall => ?_
    apply (evalSigma0b_iff_sat env (isSigma0b_rsuvToSingle0 _ α)).mpr
    rw [rsuvToSingle0_sat_iff, (setStrBind_envs B Z u_Z env).1, (setStrBind_envs B Z u_Z env).2]
    exact (hspec env hall).2.2.1

/-- Bidirectional unique-witness collapse for `.bEx v b (.and (.s0 α) body)` in `FullS12ProofAx S12RsuvAx`. -/
theorem s12_bEx_s0_iff {ctx : Nat} {Γ₀ : List (BussForm ctx)}
    (hΓ₀ : ∀ g ∈ Γ₀, IsSigma0b g = true)
    (B : RSUVBind ctx) (v : Nat) (b : NumTerm) (α : SigmaB0Form) (body : SOForm) (vt : PV1Term false ctx)
    (hspec : ∀ env : Fin ctx → Nat, (∀ g ∈ Γ₀, evalSigma0b env g = true) →
      let nb := b.eval (B.toNumEnv env) (B.toStrEnv env)
      let val := evalTermPure env vt
      val < nb ∧
      satSigmaB0 (updateEnv (B.toNumEnv env) v val) (B.toStrEnv env) α = true ∧
      (∀ y < nb, satSigmaB0 (updateEnv (B.toNumEnv env) v y) (B.toStrEnv env) α = true → y = val)) :
    FullS12ProofAx S12RsuvAx
      (rsuvToSingle B (.bEx v b (.and (.s0 α) body)) :: Γ₀)
      [rsuvToSingle (setNumBind B v (shlCarrierTerm (rsuvCarrier B b) vt)) body] ∧
    FullS12ProofAx S12RsuvAx
      (rsuvToSingle (setNumBind B v (shlCarrierTerm (rsuvCarrier B b) vt)) body :: Γ₀)
      [rsuvToSingle B (.bEx v b (.and (.s0 α) body))] := by
  let cb := rsuvCarrier B b
  let B' := setNumBind B v (shlCarrierTerm cb vt)
  have hsub_body : (rsuvToSingle (B.pushNum v cb) body).subst (substOne vt) = rsuvToSingle B' body := by
    rw [rsuvToSingle_subst, pushNum_substOne]
  have hsub_α : (rsuvToSingle0 (B.pushNum v cb) α).subst (substOne vt) = rsuvToSingle0 B' α := by
    rw [rsuvToSingle0_subst, pushNum_substOne]
  constructor
  · have heq := fullS12_eqSubst_rename_succ (Ax := S12RsuvAx) (rsuvToSingle (B.pushNum v cb) body) vt
    rw [hsub_body] at heq
    have huniq : FullS12ProofAx S12RsuvAx
        (.le (rsuvSuccTerm (.var 0)) (bitLenTerm (cb.rename Fin.succ)) ::
          rsuvToSingle0 (B.pushNum v cb) α :: Γ₀.map (·.rename Fin.succ))
        [.eq (.var 0) (vt.rename Fin.succ)] := by
      refine s12Rsuv_s0_1 (fun g mg => by
          rcases List.mem_cons.mp mg with rfl | mg1
          · rfl
          · rcases List.mem_cons.mp mg1 with rfl | mg2
            · exact isSigma0b_rsuvToSingle0 _ α
            · obtain ⟨γ, mγ, rfl⟩ := List.mem_map.mp mg2; rw [isSigma0b_rename]; exact hΓ₀ γ mγ)
        rfl fun ρ' hall => ?_
      let y := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
      have hr : ρ' = consEnv y env := by funext i; cases i using Fin.cases <;> rfl
      have hΓ₀_ev : ∀ g ∈ Γ₀, evalSigma0b env g = true := fun g mg => by
        have hm := hall (g.rename Fin.succ)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem mg)))
        rwa [hr, evalSigma0b_rename] at hm
      have hlt_ev := (evalSigma0b_iff_sat ρ' rfl).mp (hall _ List.mem_cons_self)
      rw [hr, Sat, evalTermPure_rsuvSuccTerm, evalTermPure_bitLenTerm,
        evalTermPure_rename_succ, bitLen_eval_rsuvCarrier] at hlt_ev
      have hy_lt : y < b.eval (B.toNumEnv env) (B.toStrEnv env) := hlt_ev
      have hle_cb : y ≤ bitLen (evalTermPure env cb) :=
        Nat.le_of_lt (by rwa [bitLen_eval_rsuvCarrier])
      have hα_ev := (evalSigma0b_iff_sat ρ' (isSigma0b_rsuvToSingle0 _ α)).mp
        (hall _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rw [hr, rsuvToSingle0_sat_iff, (B.pushNum_envs env v y cb hle_cb).1,
        (B.pushNum_envs env v y cb hle_cb).2] at hα_ev
      have hy_eq := (hspec env hΓ₀_ev).2.2 y hy_lt hα_ev
      rw [hr, evalSigma0b, decide_eq_true_eq, evalTermPure_rename_succ]; exact hy_eq
    refine .exSharpL (.weaken (fun g mg => by
        rcases List.mem_cons.mp mg with rfl | mg1
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mg1)) (fun _ m => m) (.conjL ?_))
    refine .weaken (fun g mg => by
        rcases List.mem_cons.mp mg with rfl | mg1
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp mg1 with rfl | mg2
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mg2)) (fun _ m => m) (.conjL ?_)
    exact .cut (.eq (.var 0) (vt.rename Fin.succ))
      (fullS12_wknR1 (.weaken (fun g mg => by
          rcases List.mem_cons.mp mg with rfl | mg1
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp mg1 with rfl | mg2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mg2)))
        (fun _ m => m) huniq))
      (.weaken (fun g mg => by
          rcases List.mem_cons.mp mg with rfl | mg1
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp mg1 with rfl | mg2
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · exact False.elim (List.not_mem_nil mg2)) (fun _ m => m) heq)
  · have hbd : FullS12ProofAx S12RsuvAx (rsuvToSingle B' body :: Γ₀)
        [.le vt (bitLenTerm cb), rsuvToSingle B (.bEx v b (.and (.s0 α) body))] :=
      .weaken (fun _ m => List.mem_cons_of_mem _ m) (fun _ m => m)
        (s12Rsuv_s0_1 hΓ₀ rfl fun env hall => by
          rw [evalSigma0b, decide_eq_true_eq, evalTermPure_bitLenTerm, bitLen_eval_rsuvCarrier]
          exact Nat.le_of_lt (hspec env hall).1)
    have hgd : FullS12ProofAx S12RsuvAx (rsuvToSingle B' body :: Γ₀)
        [((BussForm.le (rsuvSuccTerm (.var 0)) (bitLenTerm (cb.rename Fin.succ))).subst (substOne vt)),
         rsuvToSingle B (.bEx v b (.and (.s0 α) body))] :=
      .weaken (fun _ m => List.mem_cons_of_mem _ m) (fun _ m => m)
        (s12Rsuv_s0_1 hΓ₀ (by rw [isSigma0b_subst]; rfl) fun env hall => by
          apply (evalSigma0b_iff_sat env (by rw [isSigma0b_subst]; rfl)).mpr
          rw [sat_subst, evalTermPure_substOne_cons, Sat, evalTermPure_rsuvSuccTerm,
            evalTermPure_bitLenTerm, evalTermPure_rename_succ, bitLen_eval_rsuvCarrier]
          exact (hspec env hall).1)
    have hα_wit : FullS12ProofAx S12RsuvAx Γ₀ [rsuvToSingle0 B' α] := by
      refine s12Rsuv_s0_1 hΓ₀ (isSigma0b_rsuvToSingle0 B' α) fun env hall => ?_
      apply (evalSigma0b_iff_sat env (isSigma0b_rsuvToSingle0 B' α)).mpr
      rw [rsuvToSingle0_sat_iff, (setNumBind_envs B v _ env).1, (setNumBind_envs B v _ env).2,
        bitLen_evalTermPure_shlCarrierTerm, bitLen_eval_rsuvCarrier,
        Nat.min_eq_left (Nat.le_of_lt (hspec env hall).1)]
      exact (hspec env hall).2.1
    have hbody_sub : (BussForm.conj (.le (rsuvSuccTerm (.var 0)) (bitLenTerm (cb.rename Fin.succ)))
        (.conj (rsuvToSingle0 (B.pushNum v cb) α) (rsuvToSingle (B.pushNum v cb) body))).subst (substOne vt) =
        .conj ((BussForm.le (rsuvSuccTerm (.var 0)) (bitLenTerm (cb.rename Fin.succ))).subst (substOne vt))
          (.conj (rsuvToSingle0 B' α) (rsuvToSingle B' body)) := by
      dsimp only [BussForm.subst]; rw [hsub_α, hsub_body]
    have hconj : FullS12ProofAx S12RsuvAx (rsuvToSingle B' body :: Γ₀)
        [(BussForm.conj (.le (rsuvSuccTerm (.var 0)) (bitLenTerm (cb.rename Fin.succ)))
          (.conj (rsuvToSingle0 (B.pushNum v cb) α) (rsuvToSingle (B.pushNum v cb) body))).subst (substOne vt),
         rsuvToSingle B (.bEx v b (.and (.s0 α) body))] := by
      rw [hbody_sub]
      exact .conjR hgd (.conjR
        (fullS12_wknR1 (.weaken (fun _ m => List.mem_cons_of_mem _ m) (fun _ m => m) hα_wit))
        (.ax List.mem_cons_self List.mem_cons_self))
    exact .weaken (fun _ m => m)
      (fun d md => (List.mem_cons.mp md).elim (fun e => e ▸ List.mem_cons_self)
        (fun m' => (List.mem_cons.mp m').elim (fun e => e ▸ List.mem_cons_self)
          (fun m'' => False.elim (List.not_mem_nil m''))))
      (FullS12ProofAx.exSharpR vt hbd hconj)

end PNP.RSUVIsomorphism
