/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Sel82PositiveReducibilityCore

/-!
# Selman (1982) `P`-Selective Positive Collapse & Unconditional `E`-Separations

This module formalizes Flagship Theorems 2 and 3 of Alan L. Selman,
*"Analogues of semirecursive sets and effective reducibilities to the study of NP complexity"*,
*Information and Control* **52**(1):36–51, 1982 (`doi:10.1016/s0019-9958(82)80084-3`), built on
`PNP.Sel82PositiveReducibilityCore`:

1. **Lexicographic Left Cuts, Dual Selectors & Monotone Formulas (`Section 1`):**
   - Proves total-order laws for `lexLe` (`lexLe_antisymm`, `lexLe_trans`, `lexLe_total`) and
     constructs `P`-selective left cuts `leftCut α` (`isPSelective_leftCut`, `leftCut_probe`).
   - Defines the dual selector `dualSel sel u v` and proves exact unconditional Boolean gate
     identities `selector_or_eq` (`B (sel u v) = (B u || B v)`) and `dualSel_and_eq`
     (`B (dualSel sel u v) = (B u && B v)`) for every `P`-selective set `B`.
   - Defines constant-free monotone `{AND, OR}` formulas (`PosFormula`) and constant-bearing
     monotone formulas (`PosFormulaConst`), their RPN stack encodings (`encodePosFormula`,
     `evalSelectorRPN`), and proves `PolyFn (evalSelectorRPN sel)` with linear stack-length
     conservation (`stkW.length + remLen ≤ |input|`).
2. **Flagship Theorem 2 — Positive Collapse onto `≤_m^p` on `P`-Selective Sets (`Section 2`):**
   - Proves `sel82_disj_red_pselective_to_m_nonempty`, `sel82_disj_red_pselective_to_m`,
     `sel82_conj_red_pselective_to_m_nonempty`, `sel82_conj_red_pselective_to_m`, the
     unconditional equivalence `sel82_pos_formula_pselective_to_m`
     (`IsPSelective B → (PolyPosFormulaRed A B ↔ PolyManyOneRed A B)`), the nontrivial
     constant-bearing equivalence `sel82_pos_formula_const_pselective_to_m`, the classic
     self-complementation collapse `sel82_pselective_self_compl_m_imp_inP`
     (`IsPSelective B → Bᶜ ≤_m^p B → B ∈ P`), and the unified Flagship Theorem 2
     `sel82_pos_tt_collapses_to_m_on_pselective`.
3. **Flagship Theorem 3 — Unconditional Separations in `E = DTIME(2^{O(n)})` (`Section 3`):**
   - Builds a sparse tower diagonalization harness (`tower`, `pow2Capped`, `fstWord (natToWord k)`
     padding) running inside `InE` via `simProg`.
   - Constructs:
     - `diagLeftCut ∈ InE \ InP` (`IsPSelective`), separating `≤_m^p = ≤_{pos-formula}^p` from
       `≤_T^p` on `E`;
     - `diagPosSep ∈ InE` with `diagPosSepᶜ ≤_T^p diagPosSep` yet `¬ PolyPosTuringRed
       (compLang diagPosSep) diagPosSep`, separating `≤_pos^p ⊊ ≤_T^p` on `E`;
     - `(diagDisjA, diagDisjB)` in `InE` with nonempty 2-query `PolyDisjRed diagDisjA diagDisjB`
       yet `¬ PolyManyOneRed diagDisjA diagDisjB` (and De Morgan dual separating `≤_m^p ⊊ ≤_c^p`
       on `E`, plus `¬ IsPSelective diagDisjB`).
   - Bundles all separations into `sel82_unconditional_e_separations`.
-/

set_option autoImplicit false

namespace PNP.Sel82

/-! ## Section 1: `lexLe` Total Order, Left Cuts, Dual Selectors & Monotone Formulas -/

/-- Antisymmetry of `lexLe`. -/
theorem lexLe_antisymm : ∀ {u v : Word}, lexLe u v = true → lexLe v u = true → u = v
  | [], [], _, _ => rfl
  | [], _ :: _, _, h2 => by simp [lexLe] at h2
  | _ :: _, [], h1, _ => by simp [lexLe] at h1
  | a :: as, b :: bs, h1, h2 => by
      simp only [lexLe] at h1 h2
      cases a <;> cases b <;> simp at h1 h2
      · exact congrArg (false :: ·) (lexLe_antisymm h1 h2)
      · exact congrArg (true :: ·) (lexLe_antisymm h1 h2)

/-- Transitivity of `lexLe`. -/
theorem lexLe_trans : ∀ {u v w : Word}, lexLe u v = true → lexLe v w = true → lexLe u w = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by simp [lexLe] at h1
  | _ :: _, _ :: _, [], _, h2 => by simp [lexLe] at h2
  | a :: as, b :: bs, c :: cs, h1, h2 => by
      simp only [lexLe] at h1 h2 ⊢
      cases a <;> cases b <;> cases c <;> simp at h1 h2 ⊢
      · exact lexLe_trans h1 h2
      · exact lexLe_trans h1 h2

/-- Totality of `lexLe`: for every two words `u, v`, either `lexLe u v` or `lexLe v u`. -/
theorem lexLe_total : ∀ u v : Word, lexLe u v = true ∨ lexLe v u = true
  | [], _ => Or.inl rfl
  | _ :: _, [] => Or.inr rfl
  | a :: as, b :: bs => by
      cases a <;> cases b
      · simpa [lexLe] using lexLe_total as bs
      · exact Or.inl (by simp [lexLe])
      · exact Or.inr (by simp [lexLe])
      · simpa [lexLe] using lexLe_total as bs

/-- If `lexLe u v = false`, then `lexLe v u = true`. -/
theorem lexLe_eq_false_implies {u v : Word} (h : lexLe u v = false) : lexLe v u = true := by
  rcases lexLe_total u v with h1 | h2
  · rw [h] at h1; cases h1
  · exact h2

/-- Lexicographic minimum of two words. -/
def minLex (u v : Word) : Word := if lexLe u v then u else v

/-- Lexicographic maximum of two words. -/
def maxLex (u v : Word) : Word := if lexLe u v then v else u

/-- `minLex` is computable in `PolyFn`. -/
theorem polyFn_minLex : PolyFn (fun w => minLex (fstWord w) (sndWord w)) :=
  polyFn_of_eq
    (polyFn_ite (polyFn_lexLe (polyFn_fst polyFn_id) (polyFn_snd polyFn_id))
      (polyFn_fst polyFn_id) (polyFn_snd polyFn_id))
    (fun w => by simp [minLex])

/-- Prefix of length `n` of an infinite bit sequence `α : Nat → Bool` starting at index `k`. -/
def prefixFrom (α : Nat → Bool) : Nat → Nat → Word
  | _, 0 => []
  | k, n + 1 => α k :: prefixFrom α (k + 1) n

/-- Length of `prefixFrom α k n` is `n`. -/
@[simp] theorem prefixFrom_length (α : Nat → Bool) (k n : Nat) :
    (prefixFrom α k n).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [prefixFrom, ih]

/-- `prefixFrom α k (n + 1)` appends `α (k + n)` to `prefixFrom α k n`. -/
theorem prefixFrom_succ_append (α : Nat → Bool) (k n : Nat) :
    prefixFrom α k (n + 1) = prefixFrom α k n ++ [α (k + n)] := by
  induction n generalizing k with
  | zero => simp [prefixFrom]
  | succ n ih =>
      conv_lhs => rw [prefixFrom]
      conv_rhs => rw [prefixFrom]
      rw [List.cons_append, ih (k + 1), show k + 1 + n = k + (n + 1) by omega]

/-- `prefixFrom α k n` depends only on values of `α` at indices `< k + n`. -/
theorem prefixFrom_congr {α β : Nat → Bool} (k n : Nat)
    (h : ∀ i, k ≤ i → i < k + n → α i = β i) :
    prefixFrom α k n = prefixFrom β k n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
      simp only [prefixFrom]
      rw [h k (le_refl _) (by omega),
        ih (k + 1) (fun i h1 h2 => h i (by omega) (by omega))]

/-- Left-cut language determined by an infinite bit sequence `α : Nat → Bool`:
`w ∈ leftCut α ↔ lexLe w (prefixFrom α 0 w.length) = true`. -/
def leftCut (α : Nat → Bool) (w : Word) : Bool :=
  lexLe w (prefixFrom α 0 w.length)

/-- Downward closure of `leftCut α` under `lexLe` (generalized to starting index `k`). -/
theorem leftCut_downward_from (α : Nat → Bool) :
    ∀ (u v : Word) (k : Nat),
      lexLe u v = true →
      lexLe v (prefixFrom α k v.length) = true →
      lexLe u (prefixFrom α k u.length) = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, huv, _ => by simp [lexLe] at huv
  | a :: as, b :: bs, k, huv, hv => by
      simp only [List.length_cons, prefixFrom, lexLe] at huv hv ⊢
      cases a <;> cases b <;> cases hα : α k <;> simp [hα] at huv hv ⊢
      · exact leftCut_downward_from α as bs (k + 1) huv hv
      · exact leftCut_downward_from α as bs (k + 1) huv hv

/-- Downward closure of `leftCut α` under `lexLe`. -/
theorem leftCut_downward (α : Nat → Bool) {u v : Word}
    (huv : lexLe u v = true) (hv : leftCut α v = true) : leftCut α u = true :=
  leftCut_downward_from α u v 0 huv hv

/-- Every left-cut language `leftCut α` is `P`-selective via the selector `minLex`. -/
theorem isPSelective_leftCut (α : Nat → Bool) : IsPSelective (leftCut α) := by
  refine ⟨minLex, polyFn_minLex, fun x y => ?_⟩
  cases h : lexLe x y with
  | true =>
      refine ⟨Or.inl (by simp [minLex, h]), ?_⟩
      rintro (hx | hy)
      · simpa [minLex, h] using hx
      · simpa [minLex, h] using leftCut_downward α h hy
  | false =>
      have hyx := lexLe_eq_false_implies h
      refine ⟨Or.inr (by simp [minLex, h]), ?_⟩
      rintro (hx | hy)
      · simpa [minLex, h] using leftCut_downward α hyx hx
      · simpa [minLex, h] using hy

/-- Evaluating `leftCut α` on the length-`(n + 1)` probe `prefixFrom α 0 n ++ [true]` recovers
exactly the `n`-th bit `α n`. -/
theorem leftCut_probe (α : Nat → Bool) (n : Nat) :
    leftCut α (prefixFrom α 0 n ++ [true]) = α n := by
  have hlen : (prefixFrom α 0 n ++ [true]).length = n + 1 := by simp
  simp only [leftCut, hlen]
  have hpre : prefixFrom α 0 (n + 1) = prefixFrom α 0 n ++ [α n] := by
    simpa using prefixFrom_succ_append α 0 n
  rw [hpre]
  have hApp : ∀ (p : Word) (b : Bool), lexLe (p ++ [true]) (p ++ [b]) = b := by
    intro p b; induction p with
    | nil => cases b <;> rfl
    | cons c cs ih => simp [lexLe, ih]
  exact hApp (prefixFrom α 0 n) (α n)

/-- Dual selector: picks the element of `{u, v}` NOT chosen by `sel u v` (breaking ties to `v`
when `u = v`, so `dualSel sel u v ∈ {u, v}` unconditionally). -/
def dualSel (sel : Word → Word → Word) (u v : Word) : Word :=
  if sel u v == u then v else u

/-- `dualSel sel u v` always belongs to `{u, v}`. -/
theorem dualSel_mem (sel : Word → Word → Word) (u v : Word) :
    dualSel sel u v = u ∨ dualSel sel u v = v := by
  unfold dualSel; split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Exact unconditional disjunction identity for any selector of `B`:
`B (sel u v) = (B u || B v)`. -/
theorem selector_or_eq {B : Lang} {sel : Word → Word → Word}
    (hsel : IsSelector B sel) (u v : Word) :
    B (sel u v) = (B u || B v) := by
  obtain ⟨hmem, hpick⟩ := hsel u v
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true]
  constructor
  · intro h
    rcases hmem with hu | hv
    · rw [hu] at h; exact Or.inl h
    · rw [hv] at h; exact Or.inr h
  · exact hpick

/-- Exact unconditional conjunction identity for the dual selector of `B`:
`B (dualSel sel u v) = (B u && B v)`. -/
theorem dualSel_and_eq {B : Lang} {sel : Word → Word → Word}
    (hsel : IsSelector B sel) (u v : Word) :
    B (dualSel sel u v) = (B u && B v) := by
  obtain ⟨hmem, hpick⟩ := hsel u v
  unfold dualSel
  cases hBu : B u <;> cases hBv : B v
  · split_ifs <;> assumption
  · have hS : B (sel u v) = true := hpick (Or.inr hBv)
    have hNe : sel u v ≠ u := by intro heq; rw [heq] at hS; rw [hBu] at hS; cases hS
    have hEq : (sel u v == u) = false := beq_false_of_ne hNe
    simp [hEq, hBu]
  · have hS : B (sel u v) = true := hpick (Or.inl hBu)
    have hNe : sel u v ≠ v := by intro heq; rw [heq] at hS; rw [hBv] at hS; cases hS
    have hEq : sel u v = u := by rcases hmem with h1 | h2; exact h1; exact absurd h2 hNe
    simp [hEq, hBv]
  · split_ifs <;> assumption

/-- If `sel` is computable in `PolyFn`, then `dualSel sel` is computable in `PolyFn`. -/
theorem polyFn_dualSel {sel : Word → Word → Word}
    (hsel : PolyFn (fun w => sel (fstWord w) (sndWord w))) :
    PolyFn (fun w => dualSel sel (fstWord w) (sndWord w)) :=
  polyFn_of_eq
    (polyFn_ite (polyFn_eqWord hsel (polyFn_fst polyFn_id))
      (polyFn_snd polyFn_id) (polyFn_fst polyFn_id))
    (fun w => by simp [dualSel])

/-- Constant-free monotone Boolean formula over query words `{AND, OR}`. -/
inductive PosFormula : Type where
  | query (q : Word)
  | conj (φ₁ φ₂ : PosFormula)
  | disj (φ₁ φ₂ : PosFormula)
  deriving DecidableEq, Repr

/-- Exact Boolean evaluation of a constant-free monotone formula `PosFormula` against oracle `B`. -/
def evalPosFormula (B : Lang) : PosFormula → Bool
  | .query q => B q
  | .conj φ₁ φ₂ => evalPosFormula B φ₁ && evalPosFormula B φ₂
  | .disj φ₁ φ₂ => evalPosFormula B φ₁ || evalPosFormula B φ₂

/-- Monotonicity of `evalPosFormula` in the oracle (`O₁ ⊆ O₂`). -/
theorem evalPosFormula_mono {O₁ O₂ : Lang} (hle : OracleLe O₁ O₂) (φ : PosFormula) :
    evalPosFormula O₁ φ = true → evalPosFormula O₂ φ = true := by
  induction φ with
  | query q => exact hle q
  | conj φ₁ φ₂ ih1 ih2 =>
      simp only [evalPosFormula, Bool.and_eq_true]
      rintro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | disj φ₁ φ₂ ih1 ih2 =>
      simp only [evalPosFormula, Bool.or_eq_true]
      rintro (h1 | h2)
      · exact Or.inl (ih1 h1)
      · exact Or.inr (ih2 h2)

/-- Recursive selector-tree collapse of a `PosFormula` to a single representative query word. -/
def evalSelectorTree (sel : Word → Word → Word) : PosFormula → Word
  | .query q => q
  | .conj φ₁ φ₂ => dualSel sel (evalSelectorTree sel φ₁) (evalSelectorTree sel φ₂)
  | .disj φ₁ φ₂ => sel (evalSelectorTree sel φ₁) (evalSelectorTree sel φ₂)

/-- Exact soundness of `evalSelectorTree` for any selector of `B`:
`B (evalSelectorTree sel φ) = evalPosFormula B φ`. -/
theorem evalSelectorTree_sound {B : Lang} {sel : Word → Word → Word}
    (hsel : IsSelector B sel) (φ : PosFormula) :
    B (evalSelectorTree sel φ) = evalPosFormula B φ := by
  induction φ with
  | query q => rfl
  | conj φ₁ φ₂ ih1 ih2 =>
      simp only [evalSelectorTree, evalPosFormula, dualSel_and_eq hsel, ih1, ih2]
  | disj φ₁ φ₂ ih1 ih2 =>
      simp only [evalSelectorTree, evalPosFormula, selector_or_eq hsel, ih1, ih2]

/-- Reverse-Polish-Notation (RPN) instruction token for linear-space encoding of `PosFormula`. -/
inductive PosToken : Type where
  | pushQ (q : Word)
  | opAnd
  | opOr
  deriving DecidableEq, Repr

/-- Encodes a `PosToken` as a binary word (`false :: q` for queries, `[true, false]` for `AND`,
`[true, true]` for `OR`). -/
def encodePosToken : PosToken → Word
  | .pushQ q => false :: q
  | .opAnd => [true, false]
  | .opOr => [true, true]

/-- Postorder RPN linearization of a `PosFormula`. -/
def toRPN : PosFormula → List PosToken
  | .query q => [.pushQ q]
  | .conj φ₁ φ₂ => toRPN φ₁ ++ toRPN φ₂ ++ [.opAnd]
  | .disj φ₁ φ₂ => toRPN φ₁ ++ toRPN φ₂ ++ [.opOr]

/-- Canonical binary-word encoding of a `PosFormula` as an encoded word list of RPN tokens. -/
def encodePosFormula (φ : PosFormula) : Word :=
  encodeWordList ((toRPN φ).map encodePosToken)

/-- Single RPN stack step using selector `sel` (for `OR`) and `dualSel sel` (for `AND`). -/
def rpnStep (sel : Word → Word → Word) (stk : List Word) (tok : Word) : List Word :=
  match tok with
  | false :: q => q :: stk
  | [true, false] =>
      match stk with
      | b :: a :: rest => dualSel sel a b :: rest
      | _ => stk
  | [true, true] =>
      match stk with
      | b :: a :: rest => sel a b :: rest
      | _ => stk
  | _ => stk

/-- Evaluates an RPN-encoded `PosFormula` to a single representative query word via `rpnStep`. -/
def evalSelectorRPN (sel : Word → Word → Word) (w : Word) : Word :=
  ((decodeWordList w).foldl (rpnStep sel) []).headD []

/-- Structural RPN stack invariant for `toRPN φ`: pushing onto an arbitrary stack `stk` leaves
`evalSelectorTree sel φ :: stk`. -/
theorem rpnFold_toRPN (sel : Word → Word → Word) (φ : PosFormula) (stk : List Word) :
    ((toRPN φ).map encodePosToken).foldl (rpnStep sel) stk = evalSelectorTree sel φ :: stk := by
  induction φ generalizing stk with
  | query q => rfl
  | conj φ₁ φ₂ ih1 ih2 =>
      simp only [toRPN, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
        List.foldl_cons, List.foldl_nil, ih1, ih2, encodePosToken, rpnStep, evalSelectorTree]
  | disj φ₁ φ₂ ih1 ih2 =>
      simp only [toRPN, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
        List.foldl_cons, List.foldl_nil, ih1, ih2, encodePosToken, rpnStep, evalSelectorTree]

/-- On every encoded `PosFormula`, `evalSelectorRPN` agrees identically with `evalSelectorTree`. -/
theorem evalSelectorRPN_encodePosFormula (sel : Word → Word → Word) (φ : PosFormula) :
    evalSelectorRPN sel (encodePosFormula φ) = evalSelectorTree sel φ := by
  simp [evalSelectorRPN, encodePosFormula, decodeWordList_encodeWordList, rpnFold_toRPN]

/-- Encoded-stack step mirroring `rpnStep` directly on `encodeWordList`-represented stacks. -/
def rpnStepEnc (sel : Word → Word → Word) (stkW tok : Word) : Word :=
  if tok.isEmpty then stkW
  else if !(match tok with | b :: _ => b | [] => false) then
    pairWord tok.tail stkW
  else if tok == [true, false] then
    if stkW == pairWord (fstWord stkW) (sndWord stkW) then
      let b := fstWord stkW
      let r1 := sndWord stkW
      if r1 == pairWord (fstWord r1) (sndWord r1) then
        pairWord (dualSel sel (fstWord r1) b) (sndWord r1)
      else stkW
    else stkW
  else if tok == [true, true] then
    if stkW == pairWord (fstWord stkW) (sndWord stkW) then
      let b := fstWord stkW
      let r1 := sndWord stkW
      if r1 == pairWord (fstWord r1) (sndWord r1) then
        pairWord (sel (fstWord r1) b) (sndWord r1)
      else stkW
    else stkW
  else stkW

/-- `rpnStepEnc` commutes with `encodeWordList` on every stack and token. -/
theorem rpnStepEnc_encodeWordList (sel : Word → Word → Word) (stk : List Word) (tok : Word) :
    rpnStepEnc sel (encodeWordList stk) tok = encodeWordList (rpnStep sel stk tok) := by
  cases tok with
  | nil => simp [rpnStepEnc, rpnStep]
  | cons b tl =>
      cases b with
      | false =>
          simp [rpnStepEnc, rpnStep]
      | true =>
          by_cases hF : (true :: tl) = [true, false]
          · rw [hF]
            cases stk with
            | nil =>
                have hne : ([] : Word) ≠ pairWord (fstWord []) (sndWord []) := by
                  intro heq; have := congrArg List.length heq; simp at this
                simp [rpnStepEnc, rpnStep, encodeWordList, beq_false_of_ne hne]
            | cons x xs =>
                cases xs with
                | nil =>
                    have hne : ([] : Word) ≠ pairWord (fstWord []) (sndWord []) := by
                      intro heq; have := congrArg List.length heq; simp at this
                    simp [rpnStepEnc, rpnStep, encodeWordList, beq_false_of_ne hne]
                | cons y ys =>
                    simp [rpnStepEnc, rpnStep, encodeWordList]
          · by_cases hT : (true :: tl) = [true, true]
            · rw [hT]
              cases stk with
              | nil =>
                  have hne : ([] : Word) ≠ pairWord (fstWord []) (sndWord []) := by
                    intro heq; have := congrArg List.length heq; simp at this
                  simp [rpnStepEnc, rpnStep, encodeWordList, beq_false_of_ne hne]
              | cons x xs =>
                  cases xs with
                  | nil =>
                      have hne : ([] : Word) ≠ pairWord (fstWord []) (sndWord []) := by
                        intro heq; have := congrArg List.length heq; simp at this
                      simp [rpnStepEnc, rpnStep, encodeWordList, beq_false_of_ne hne]
                  | cons y ys =>
                      simp [rpnStepEnc, rpnStep, encodeWordList]
            · have hFb : ((true :: tl) == [true, false]) = false := beq_false_of_ne hF
              have hTb : ((true :: tl) == [true, true]) = false := beq_false_of_ne hT
              cases tl with
              | nil => simp [rpnStepEnc, rpnStep, hFb, hTb]
              | cons b2 tl2 =>
                  cases b2 <;> cases tl2 <;> simp [rpnStepEnc, rpnStep, hFb, hTb] at hF hT ⊢

/-- `evalSelectorRPN sel` is computable in `PolyFn` whenever `sel` is a `PolyFn` selector (using
the exact stack-length invariant `stkW.length + remLen ≤ x.length`). -/
theorem polyFn_evalSelectorRPN {B : Lang} {sel : Word → Word → Word}
    (hselFn : PolyFn (fun w => sel (fstWord w) (sndWord w))) (hsel : IsSelector B sel) :
    PolyFn (evalSelectorRPN sel) := by
  have hDualFn := polyFn_dualSel hselFn
  have hStepFn : PolyFn (fun w => rpnStepEnc sel (sndWord (sndWord w)) (fstWord (sndWord w))) := by
    let tokFn : Word → Word := fun w => fstWord (sndWord w)
    let stkFn : Word → Word := fun w => sndWord (sndWord w)
    have hTok : PolyFn tokFn := polyFn_fst (polyFn_snd polyFn_id)
    have hStk : PolyFn stkFn := polyFn_snd (polyFn_snd polyFn_id)
    have hTail : PolyFn (fun w => (tokFn w).tail) :=
      polyFn_of_eq (polyFn_unary .tailW hTok) (fun _ => rfl)
    have hHead : PolyFn (fun w => [match tokFn w with | b :: _ => b | [] => false]) :=
      polyFn_of_eq (polyFn_toBoolWord (polyFn_unary .headBit hTok))
        (fun w => by cases tokFn w <;> simp [evalUnaryOp])
    have hIsPairStk : PolyFn (fun w =>
        [stkFn w == pairWord (fstWord (stkFn w)) (sndWord (stkFn w))]) :=
      polyFn_eqWord hStk (polyFn_pair (polyFn_fst hStk) (polyFn_snd hStk))
    have hR1 : PolyFn (fun w => sndWord (stkFn w)) := polyFn_snd hStk
    have hIsPairR1 : PolyFn (fun w =>
        [sndWord (stkFn w) == pairWord (fstWord (sndWord (stkFn w))) (sndWord (sndWord (stkFn w)))]) :=
      polyFn_eqWord hR1 (polyFn_pair (polyFn_fst hR1) (polyFn_snd hR1))
    have hAndBr : PolyFn (fun w =>
        if wordToBool [stkFn w == pairWord (fstWord (stkFn w)) (sndWord (stkFn w))] then
          if wordToBool [sndWord (stkFn w) ==
              pairWord (fstWord (sndWord (stkFn w))) (sndWord (sndWord (stkFn w)))] then
            pairWord (dualSel sel (fstWord (sndWord (stkFn w))) (fstWord (stkFn w)))
              (sndWord (sndWord (stkFn w)))
          else stkFn w
        else stkFn w) :=
      polyFn_ite hIsPairStk
        (polyFn_ite hIsPairR1
          (polyFn_pair
            (polyFn_of_eq (polyFn_comp hDualFn (polyFn_pair (polyFn_fst hR1) (polyFn_fst hStk)))
              (fun _ => by simp))
            (polyFn_snd hR1))
          hStk)
        hStk
    have hOrBr : PolyFn (fun w =>
        if wordToBool [stkFn w == pairWord (fstWord (stkFn w)) (sndWord (stkFn w))] then
          if wordToBool [sndWord (stkFn w) ==
              pairWord (fstWord (sndWord (stkFn w))) (sndWord (sndWord (stkFn w)))] then
            pairWord (sel (fstWord (sndWord (stkFn w))) (fstWord (stkFn w)))
              (sndWord (sndWord (stkFn w)))
          else stkFn w
        else stkFn w) :=
      polyFn_ite hIsPairStk
        (polyFn_ite hIsPairR1
          (polyFn_pair
            (polyFn_of_eq (polyFn_comp hselFn (polyFn_pair (polyFn_fst hR1) (polyFn_fst hStk)))
              (fun _ => by simp))
            (polyFn_snd hR1))
          hStk)
        hStk
    have hFull :=
      polyFn_ite (polyFn_of_eq (polyFn_unary .isNil hTok) (fun _ => rfl))
        hStk
        (polyFn_ite (polyFn_notBool hHead)
          (polyFn_pair hTail hStk)
          (polyFn_ite (polyFn_eqWord hTok (polyFn_const [true, false]))
            hAndBr
            (polyFn_ite (polyFn_eqWord hTok (polyFn_const [true, true])) hOrBr hStk)))
    exact polyFn_of_eq hFull (fun w => by
      simp [rpnStepEnc, tokFn, stkFn, evalUnaryOp])
  have hStepLen : ∀ (stkW tok : Word),
      (rpnStepEnc sel stkW tok).length ≤ stkW.length + 2 * tok.length := by
    intro stkW tok
    unfold rpnStepEnc
    split_ifs with h1 h2 h3 h4 h5 h6
    · omega
    · cases tok with
      | nil => simp at h1
      | cons b tl => simp [pairWord_length]; omega
    · dsimp only; split_ifs with h4b
      · simp only [beq_iff_eq] at h4 h4b
        have hlen1 : stkW.length = 2 * (fstWord stkW).length + (sndWord stkW).length + 1 := by
          conv_lhs => rw [h4]; simp [pairWord_length]
        have hlen2 : (sndWord stkW).length =
            2 * (fstWord (sndWord stkW)).length + (sndWord (sndWord stkW)).length + 1 := by
          conv_lhs => rw [h4b]; simp [pairWord_length]
        rcases dualSel_mem sel (fstWord (sndWord stkW)) (fstWord stkW) with heq | heq <;>
          (rw [heq]; simp [pairWord_length]; omega)
      · omega
    · omega
    · dsimp only; split_ifs with h6b
      · simp only [beq_iff_eq] at h6 h6b
        have hlen1 : stkW.length = 2 * (fstWord stkW).length + (sndWord stkW).length + 1 := by
          conv_lhs => rw [h6]; simp [pairWord_length]
        have hlen2 : (sndWord stkW).length =
            2 * (fstWord (sndWord stkW)).length + (sndWord (sndWord stkW)).length + 1 := by
          conv_lhs => rw [h6b]; simp [pairWord_length]
        rcases (hsel (fstWord (sndWord stkW)) (fstWord stkW)).1 with heq | heq <;>
          (rw [heq]; simp [pairWord_length]; omega)
      · omega
    · omega
    · omega
  have hFold := polyFn_wordList_fold_idx
    (step := fun _ tok stkW => rpnStepEnc sel stkW tok)
    (P := fun x _ remLen stkW => stkW.length + remLen ≤ x.length) (cA := 1)
    polyFn_id (polyFn_const []) hStepFn
    (fun x => ⟨by simp, by simp [polyBound]⟩)
    (fun x k remLen u rest stkW hrem _ hP => by
      have hsl := hStepLen stkW u
      have h1 : (rpnStepEnc sel stkW u).length + rest.length ≤ x.length := by omega
      exact ⟨h1, by have := le_polyBound_one x.length; omega⟩)
  have hHead := polyFn_fst hFold
  have hEq : ∀ (toks : List Word) (stk : List Word),
      toks.foldl (rpnStepEnc sel) (encodeWordList stk) =
        encodeWordList (toks.foldl (rpnStep sel) stk) := by
    intro toks; induction toks with
    | nil => intro stk; rfl
    | cons t ts ih =>
        intro stk; simp only [List.foldl_cons, rpnStepEnc_encodeWordList, ih]
  refine polyFn_of_eq hHead (fun x => ?_)
  have hfoldEq := hEq (decodeWordList x) []
  simp only [encodeWordList] at hfoldEq
  rw [hfoldEq]
  unfold evalSelectorRPN
  cases (decodeWordList x).foldl (rpnStep sel) [] with
  | nil => rfl
  | cons u us => simp [encodeWordList]

/-- Polynomial-time constant-free positive-formula reducibility (`A ≤_{pos-formula}^p B`). -/
def PolyPosFormulaRed (A B : Lang) : Prop :=
  ∃ f : Word → PosFormula,
    PolyFn (fun x => encodePosFormula (f x)) ∧
    ∀ x : Word, A x = evalPosFormula B (f x)

/-- Constant-bearing monotone Boolean formula (`{false, true, query, AND, OR}`). -/
inductive PosFormulaConst : Type where
  | constB (b : Bool)
  | query (q : Word)
  | conj (φ₁ φ₂ : PosFormulaConst)
  | disj (φ₁ φ₂ : PosFormulaConst)
  deriving DecidableEq, Repr

/-- Exact evaluation of a constant-bearing monotone formula against oracle `B`. -/
def evalPosFormulaConst (B : Lang) : PosFormulaConst → Bool
  | .constB b => b
  | .query q => B q
  | .conj φ₁ φ₂ => evalPosFormulaConst B φ₁ && evalPosFormulaConst B φ₂
  | .disj φ₁ φ₂ => evalPosFormulaConst B φ₁ || evalPosFormulaConst B φ₂

/-- Replaces `constB false ↦ query w₀` and `constB true ↦ query w₁` in a `PosFormulaConst`,
yielding a constant-free `PosFormula`. -/
def substConstPosFormula (w₀ w₁ : Word) : PosFormulaConst → PosFormula
  | .constB false => .query w₀
  | .constB true => .query w₁
  | .query q => .query q
  | .conj φ₁ φ₂ => .conj (substConstPosFormula w₀ w₁ φ₁) (substConstPosFormula w₀ w₁ φ₂)
  | .disj φ₁ φ₂ => .disj (substConstPosFormula w₀ w₁ φ₁) (substConstPosFormula w₀ w₁ φ₂)

/-- Soundness of `substConstPosFormula` when `B w₀ = false` and `B w₁ = true`. -/
theorem evalPosFormula_substConst {B : Lang} {w₀ w₁ : Word}
    (h0 : B w₀ = false) (h1 : B w₁ = true) (φ : PosFormulaConst) :
    evalPosFormula B (substConstPosFormula w₀ w₁ φ) = evalPosFormulaConst B φ := by
  induction φ with
  | constB b => cases b <;> simp [substConstPosFormula, evalPosFormula, evalPosFormulaConst, h0, h1]
  | query q => rfl
  | conj φ₁ φ₂ ih1 ih2 => simp [substConstPosFormula, evalPosFormula, evalPosFormulaConst, ih1, ih2]
  | disj φ₁ φ₂ ih1 ih2 => simp [substConstPosFormula, evalPosFormula, evalPosFormulaConst, ih1, ih2]

/-- RPN token for `PosFormulaConst` (`[true, false, false]` for `false`, `[true, false, true]`
for `true`). -/
def encodePosFormulaConst (φ : PosFormulaConst) : Word :=
  encodeWordList (go φ)
where
  go : PosFormulaConst → List Word
    | .constB false => [[true, false, false]]
    | .constB true => [[true, false, true]]
    | .query q => [false :: q]
    | .conj φ₁ φ₂ => go φ₁ ++ go φ₂ ++ [[true, false]]
    | .disj φ₁ φ₂ => go φ₁ ++ go φ₂ ++ [[true, true]]

/-- Polynomial-time constant-bearing monotone-formula reducibility. -/
def PolyPosFormulaConstRed (A B : Lang) : Prop :=
  ∃ f : Word → PosFormulaConst,
    PolyFn (fun x => encodePosFormulaConst (f x)) ∧
    ∀ x : Word, A x = evalPosFormulaConst B (f x)

/-- Token-level substitution mapping `[true, false, false] ↦ false :: w₀` and
`[true, false, true] ↦ false :: w₁`. -/
theorem encodePosFormula_substConst_map (w₀ w₁ : Word) (φ : PosFormulaConst) :
    encodePosFormula (substConstPosFormula w₀ w₁ φ) =
      encodeWordList ((decodeWordList (encodePosFormulaConst φ)).map (fun tok =>
        if tok == [true, false, false] then false :: w₀
        else if tok == [true, false, true] then false :: w₁
        else tok)) := by
  simp only [encodePosFormula, encodePosFormulaConst, decodeWordList_encodeWordList]
  congr 1
  induction φ with
  | constB b => cases b <;> rfl
  | query q => simp [substConstPosFormula, toRPN, encodePosToken, encodePosFormulaConst.go]
  | conj φ₁ φ₂ ih1 ih2 =>
      simp [substConstPosFormula, toRPN, encodePosToken, encodePosFormulaConst.go, ih1, ih2]
  | disj φ₁ φ₂ ih1 ih2 =>
      simp [substConstPosFormula, toRPN, encodePosToken, encodePosFormulaConst.go, ih1, ih2]

/-- `≤_m^p ⊆ ≤_{pos-formula}^p`. -/
theorem polyManyOneRed_imp_posFormula {A B : Lang} (h : PolyManyOneRed A B) :
    PolyPosFormulaRed A B := by
  rcases h with ⟨f, hf, hEq⟩
  refine ⟨fun x => .query (f x), ?_, fun x => hEq x⟩
  have hEnc : PolyFn (fun x => pairWord (false :: f x) []) :=
    polyFn_pair (polyFn_of_eq (polyFn_unary (.consBit false) hf) (fun _ => rfl)) (polyFn_const [])
  exact polyFn_of_eq hEnc (fun x => by simp [encodePosFormula, toRPN, encodePosToken, encodeWordList])

/-- Ordered list of query words appearing in a `PosFormula` (left-to-right). -/
def queriesOf : PosFormula → List Word
  | .query q => [q]
  | .conj φ₁ φ₂ => queriesOf φ₁ ++ queriesOf φ₂
  | .disj φ₁ φ₂ => queriesOf φ₁ ++ queriesOf φ₂

/-- Evaluates a `PosFormula` against an explicit bit vector `v` matching `queriesOf φ` in order,
returning `(resultBit, remainingBits)`. -/
def evalPosFormulaBits : PosFormula → List Bool → Bool × List Bool
  | .query _, b :: bs => (b, bs)
  | .query _, [] => (false, [])
  | .conj φ₁ φ₂, bs =>
      let (b1, bs1) := evalPosFormulaBits φ₁ bs
      let (b2, bs2) := evalPosFormulaBits φ₂ bs1
      (b1 && b2, bs2)
  | .disj φ₁ φ₂, bs =>
      let (b1, bs1) := evalPosFormulaBits φ₁ bs
      let (b2, bs2) := evalPosFormulaBits φ₂ bs1
      (b1 || b2, bs2)

/-- `evalPosFormulaBits` consumes exactly `(queriesOf φ).length` bits and agrees with
`evalPosFormula B φ` on `(queriesOf φ).map B ++ rest`. -/
theorem evalPosFormulaBits_map (B : Lang) (φ : PosFormula) (rest : List Bool) :
    evalPosFormulaBits φ ((queriesOf φ).map B ++ rest) = (evalPosFormula B φ, rest) := by
  induction φ generalizing rest with
  | query q => rfl
  | conj φ₁ φ₂ ih1 ih2 =>
      simp only [queriesOf, List.map_append, List.append_assoc, evalPosFormulaBits, ih1, ih2,
        evalPosFormula]
  | disj φ₁ φ₂ ih1 ih2 =>
      simp only [queriesOf, List.map_append, List.append_assoc, evalPosFormulaBits, ih1, ih2,
        evalPosFormula]

/-- Monotonicity of `evalPosFormulaBits` under pointwise `BitwiseLe`. -/
theorem evalPosFormulaBits_mono (φ : PosFormula) :
    ∀ {v1 v2 : List Bool}, BitwiseLe v1 v2 →
      ((evalPosFormulaBits φ v1).1 = true → (evalPosFormulaBits φ v2).1 = true) ∧
      BitwiseLe (evalPosFormulaBits φ v1).2 (evalPosFormulaBits φ v2).2 := by
  induction φ with
  | query q =>
      intro v1 v2 hle
      cases hle with
      | nil => exact ⟨fun h => h, List.Forall₂.nil⟩
      | cons hab htl => exact ⟨hab, htl⟩
  | conj φ₁ φ₂ ih1 ih2 =>
      intro v1 v2 hle
      obtain ⟨h1b, h1r⟩ := ih1 hle
      obtain ⟨h2b, h2r⟩ := ih2 h1r
      refine ⟨fun h => ?_, h2r⟩
      simp only [evalPosFormulaBits, Bool.and_eq_true] at h ⊢
      exact ⟨h1b h.1, h2b h.2⟩
  | disj φ₁ φ₂ ih1 ih2 =>
      intro v1 v2 hle
      obtain ⟨h1b, h1r⟩ := ih1 hle
      obtain ⟨h2b, h2r⟩ := ih2 h1r
      refine ⟨fun h => ?_, h2r⟩
      simp only [evalPosFormulaBits, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inl (h1b h)
      · exact Or.inr (h2b h)

/-- Single bit-vector RPN stack step for evaluating a `PosFormula` inside `PolyPosTTRed`. -/
def evalRPNBitsStep (st tok : Word) : Word :=
  let stk := fstWord st
  let bits := sndWord st
  if tok.isEmpty then st
  else if !(match tok with | b :: _ => b | [] => false) then
    pairWord ((match bits with | b :: _ => b | [] => false) :: stk) bits.tail
  else if tok == [true, false] then
    match stk with
    | b2 :: b1 :: rest => pairWord ((b1 && b2) :: rest) bits
    | _ => st
  else if tok == [true, true] then
    match stk with
    | b2 :: b1 :: rest => pairWord ((b1 || b2) :: rest) bits
    | _ => st
  else st

/-- Structural RPN bit-vector evaluation matches `evalPosFormulaBits`. -/
theorem foldl_evalRPNBitsStep_toRPN (φ : PosFormula) (stk bits : Word) :
    ((toRPN φ).map encodePosToken).foldl evalRPNBitsStep (pairWord stk bits) =
      pairWord ((evalPosFormulaBits φ bits).1 :: stk) (evalPosFormulaBits φ bits).2 := by
  induction φ generalizing stk bits with
  | query q =>
      cases bits <;> simp [toRPN, encodePosToken, evalRPNBitsStep, evalPosFormulaBits]
  | conj φ₁ φ₂ ih1 ih2 =>
      simp only [toRPN, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
        List.foldl_cons, List.foldl_nil, ih1, ih2, encodePosToken, evalRPNBitsStep,
        fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        Bool.not_true, beq_self_eq_true, evalPosFormulaBits]
  | disj φ₁ φ₂ ih1 ih2 =>
      simp only [toRPN, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
        List.foldl_cons, List.foldl_nil, ih1, ih2, encodePosToken, evalRPNBitsStep,
        fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        Bool.not_true, beq_self_eq_true, evalPosFormulaBits]
      rfl

/-- `≤_{pos-formula}^p ⊆ ≤_{pos-tt}^p`. -/
theorem polyPosFormulaRed_imp_posTT {A B : Lang} (h : PolyPosFormulaRed A B) :
    PolyPosTTRed A B := by
  rcases h with ⟨f, hf, hEq⟩
  let extractQ : Word → Word := fun w =>
    encodeWordList ((decodeWordList w).foldl (fun acc tok =>
      match tok with | false :: q => q :: acc | _ => acc) []).reverse
  have hExtractQ : PolyFn extractQ := by
    let qStep : Word → Word → Word := fun acc tok =>
      if tok.isEmpty then acc
      else if !(match tok with | b :: _ => b | [] => false) then pairWord tok.tail acc
      else acc
    have hStep : PolyFn (fun w => qStep (sndWord (sndWord w)) (fstWord (sndWord w))) := by
      have hTok : PolyFn (fun w => fstWord (sndWord w)) := polyFn_fst (polyFn_snd polyFn_id)
      have hAcc : PolyFn (fun w => sndWord (sndWord w)) := polyFn_snd (polyFn_snd polyFn_id)
      have hHead : PolyFn (fun w => [match fstWord (sndWord w) with | b :: _ => b | [] => false]) :=
        polyFn_of_eq (polyFn_toBoolWord (polyFn_unary .headBit hTok))
          (fun w => by cases fstWord (sndWord w) <;> simp [evalUnaryOp])
      exact polyFn_of_eq
        (polyFn_ite (polyFn_of_eq (polyFn_unary .isNil hTok) (fun _ => rfl)) hAcc
          (polyFn_ite (polyFn_notBool hHead)
            (polyFn_pair (polyFn_of_eq (polyFn_unary .tailW hTok) (fun _ => rfl)) hAcc)
            hAcc))
        (fun _ => by simp [qStep, evalUnaryOp])
    have hFold := polyFn_wordList_fold_idx
      (step := fun _ tok acc => qStep acc tok)
      (P := fun x _ remLen acc => acc.length + remLen ≤ x.length) (cA := 1)
      polyFn_id (polyFn_const []) hStep
      (fun x => ⟨by simp, by simp [polyBound]⟩)
      (fun x k remLen u rest acc hrem _ hP => by
        have hlen : (qStep acc u).length ≤ acc.length + 2 * u.length := by
          dsimp only [qStep]; split_ifs with h1 h2
          · omega
          · cases u with | nil => simp at h1 | cons b tl => simp [pairWord_length]; omega
          · omega
        exact ⟨by omega, by have := le_polyBound_one x.length; omega⟩)
    have hRev := polyFn_wordList_rev hFold
    refine polyFn_of_eq hRev (fun w => ?_)
    have hRun : ∀ (toks acc : List Word),
        toks.foldl qStep (encodeWordList acc) =
          encodeWordList (toks.foldl (fun a tok =>
            match tok with | false :: q => q :: a | _ => a) acc) := by
      intro toks; induction toks with
      | nil => intro acc; rfl
      | cons t ts ih =>
          intro acc; cases t with
          | nil => simpa [qStep] using ih acc
          | cons b tl =>
              cases b with
              | false =>
                  have he : encodeWordList (tl :: acc) = pairWord tl (encodeWordList acc) := rfl
                  simp only [List.foldl_cons, qStep, List.isEmpty_cons, Bool.false_eq_true,
                    ↓reduceIte, Bool.not_false, List.tail_cons, ← he, ih]
              | true => simpa [qStep] using ih acc
    have hEq1 := hRun (decodeWordList w) []
    simp only [encodeWordList] at hEq1
    dsimp only [extractQ]; rw [hEq1, decodeWordList_encodeWordList]
  have hExtractForm : ∀ φ : PosFormula,
      decodeWordList (extractQ (encodePosFormula φ)) = queriesOf φ := by
    intro φ
    have hAcc : ∀ (ψ : PosFormula) (acc : List Word),
        ((toRPN ψ).map encodePosToken).foldl
          (fun a tok => match tok with | false :: q => q :: a | _ => a) acc =
          (queriesOf ψ).reverse ++ acc := by
      intro ψ; induction ψ with
      | query q => intro acc; rfl
      | conj ψ₁ ψ₂ ih1 ih2 =>
          intro acc
          simp only [toRPN, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
            List.foldl_cons, List.foldl_nil, ih1, ih2, encodePosToken, queriesOf,
            List.reverse_append, List.append_assoc]
      | disj ψ₁ ψ₂ ih1 ih2 =>
          intro acc
          simp only [toRPN, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
            List.foldl_cons, List.foldl_nil, ih1, ih2, encodePosToken, queriesOf,
            List.reverse_append, List.append_assoc]
    simp [extractQ, encodePosFormula, decodeWordList_encodeWordList, hAcc]
  let ev : Word → Word := fun p =>
    let rpnW := encodePosFormula (f (fstWord p))
    let bits := sndWord p
    let st := (decodeWordList rpnW).foldl evalRPNBitsStep (pairWord [] bits)
    [wordToBool (fstWord st)]
  have hStepBits : PolyFn (fun w => evalRPNBitsStep (sndWord (sndWord w)) (fstWord (sndWord w))) := by
    let tokFn : Word → Word := fun w => fstWord (sndWord w)
    let stFn : Word → Word := fun w => sndWord (sndWord w)
    let stkFn : Word → Word := fun w => fstWord (stFn w)
    let bitsFn : Word → Word := fun w => sndWord (stFn w)
    have hTok : PolyFn tokFn := polyFn_fst (polyFn_snd polyFn_id)
    have hSt : PolyFn stFn := polyFn_snd (polyFn_snd polyFn_id)
    have hStk : PolyFn stkFn := polyFn_fst hSt
    have hBits : PolyFn bitsFn := polyFn_snd hSt
    have hHeadTok : PolyFn (fun w => [match tokFn w with | b :: _ => b | [] => false]) :=
      polyFn_of_eq (polyFn_toBoolWord (polyFn_unary .headBit hTok))
        (fun w => by cases tokFn w <;> simp [evalUnaryOp])
    have hPushBr : PolyFn (fun w =>
        pairWord ((match bitsFn w with | b :: _ => b | [] => false) :: stkFn w) (bitsFn w).tail) := by
      have hHeadB : PolyFn (fun w => [match bitsFn w with | b :: _ => b | [] => false]) :=
        polyFn_of_eq (polyFn_toBoolWord (polyFn_unary .headBit hBits))
          (fun w => by cases bitsFn w <;> simp [evalUnaryOp])
      have hConsStk : PolyFn (fun w =>
          (match bitsFn w with | b :: _ => b | [] => false) :: stkFn w) :=
        polyFn_of_eq (polyFn_append hHeadB hStk) (fun _ => rfl)
      exact polyFn_pair hConsStk (polyFn_of_eq (polyFn_unary .tailW hBits) (fun _ => rfl))
    have hHas2 : PolyFn (fun w => [!(stkFn w).isEmpty && !(stkFn w).tail.isEmpty]) :=
      polyFn_andBool (polyFn_notBool (polyFn_of_eq (polyFn_unary .isNil hStk) (fun _ => rfl)))
        (polyFn_notBool (polyFn_of_eq (polyFn_unary .isNil
          (polyFn_of_eq (polyFn_unary .tailW hStk) (fun _ => rfl))) (fun _ => rfl)))
    have hB2 : PolyFn (fun w => [match stkFn w with | b :: _ => b | [] => false]) :=
      polyFn_of_eq (polyFn_toBoolWord (polyFn_unary .headBit hStk))
        (fun w => by cases stkFn w <;> simp [evalUnaryOp])
    have hB1 : PolyFn (fun w => [match (stkFn w).tail with | b :: _ => b | [] => false]) :=
      polyFn_of_eq (polyFn_toBoolWord (polyFn_unary .headBit
        (polyFn_of_eq (polyFn_unary .tailW hStk) (fun _ => rfl))))
        (fun w => by cases h : (stkFn w).tail <;> simp [evalUnaryOp, h])
    have hRest : PolyFn (fun w => (stkFn w).tail.tail) :=
      polyFn_of_eq (polyFn_unary .tailW (polyFn_of_eq (polyFn_unary .tailW hStk) (fun _ => rfl)))
        (fun _ => rfl)
    have hAndBr : PolyFn (fun w =>
        if !(stkFn w).isEmpty && !(stkFn w).tail.isEmpty then
          pairWord ([(match (stkFn w).tail with | b :: _ => b | [] => false) &&
              (match stkFn w with | b :: _ => b | [] => false)] ++ (stkFn w).tail.tail) (bitsFn w)
        else stFn w) :=
      polyFn_of_eq
        (polyFn_ite hHas2
          (polyFn_pair (polyFn_append (polyFn_andBool hB1 hB2) hRest) hBits) hSt)
        (fun _ => by simp)
    have hOrBr : PolyFn (fun w =>
        if !(stkFn w).isEmpty && !(stkFn w).tail.isEmpty then
          pairWord ([(match (stkFn w).tail with | b :: _ => b | [] => false) ||
              (match stkFn w with | b :: _ => b | [] => false)] ++ (stkFn w).tail.tail) (bitsFn w)
        else stFn w) :=
      polyFn_of_eq
        (polyFn_ite hHas2
          (polyFn_pair (polyFn_append (polyFn_orBool hB1 hB2) hRest) hBits) hSt)
        (fun _ => by simp)
    have hFull :=
      polyFn_ite (polyFn_of_eq (polyFn_unary .isNil hTok) (fun _ => rfl)) hSt
        (polyFn_ite (polyFn_notBool hHeadTok) hPushBr
          (polyFn_ite (polyFn_eqWord hTok (polyFn_const [true, false])) hAndBr
            (polyFn_ite (polyFn_eqWord hTok (polyFn_const [true, true])) hOrBr hSt)))
    refine polyFn_of_eq hFull (fun w => ?_)
    have hAndEq : ∀ s st bits : Word,
        (if (!s.isEmpty && !s.tail.isEmpty) = true then
          pairWord ([(match s.tail with | b :: _ => b | [] => false) &&
              (match s with | b :: _ => b | [] => false)] ++ s.tail.tail) bits
        else st) =
        match s with | b2 :: b1 :: rest => pairWord ((b1 && b2) :: rest) bits | _ => st := by
      intro s st bits; cases s with | nil => rfl | cons b2 tl => cases tl <;> rfl
    have hOrEq : ∀ s st bits : Word,
        (if (!s.isEmpty && !s.tail.isEmpty) = true then
          pairWord ([(match s.tail with | b :: _ => b | [] => false) ||
              (match s with | b :: _ => b | [] => false)] ++ s.tail.tail) bits
        else st) =
        match s with | b2 :: b1 :: rest => pairWord ((b1 || b2) :: rest) bits | _ => st := by
      intro s st bits; cases s with | nil => rfl | cons b2 tl => cases tl <;> rfl
    dsimp only [evalRPNBitsStep, tokFn, stFn, stkFn, bitsFn, evalUnaryOp]
    simp only [wordToBool_singleton, hAndEq, hOrEq]
  have hEv : PolyFn ev := by
    have hRpn : PolyFn (fun p => encodePosFormula (f (fstWord p))) :=
      polyFn_comp hf (polyFn_fst polyFn_id)
    obtain ⟨cR, hcR⟩ := polyFn_length_bound hRpn
    obtain ⟨c1, hc1⟩ := polyBound_add_le cR cR
    obtain ⟨c2, hc2⟩ := polyBound_add_le c1 1
    obtain ⟨cA, hcA⟩ := polyBound_add_le c2 2
    have hFold := polyFn_wordList_fold_idx
      (step := fun _ tok st => evalRPNBitsStep st tok)
      (P := fun p k _ st => st = pairWord (fstWord st) (sndWord st) ∧
        (fstWord st).length ≤ k ∧ (sndWord st).length ≤ (sndWord p).length)
      (cA := cA)
      hRpn (polyFn_pair (polyFn_const []) (polyFn_snd polyFn_id)) hStepBits
      (fun p => by
        refine ⟨⟨by simp, by simp, by simp⟩, ?_⟩
        have hs := sndWord_length_le p; have h1 := le_polyBound_one p.length
        have := hc1 p.length; have := hc2 p.length; have := hcA p.length
        have := const_le_polyBound 2 p.length
        simp [pairWord_length]; omega)
      (fun p k remLen u rest st hrem hsum hP => by
        rcases hP with ⟨hstEq, hstk, hbits⟩
        have hkR : k + 1 ≤ (encodePosFormula (f (fstWord p))).length := by omega
        have hSt' : evalRPNBitsStep st u =
            pairWord (fstWord (evalRPNBitsStep st u)) (sndWord (evalRPNBitsStep st u)) ∧
            (fstWord (evalRPNBitsStep st u)).length ≤ k + 1 ∧
            (sndWord (evalRPNBitsStep st u)).length ≤ (sndWord p).length := by
          have hGoal : ∀ r : Word, r = evalRPNBitsStep st u →
              r = pairWord (fstWord r) (sndWord r) ∧
              (fstWord r).length ≤ k + 1 ∧ (sndWord r).length ≤ (sndWord p).length := by
            intro r hr; rw [hr]; unfold evalRPNBitsStep; dsimp only
            split_ifs
            · exact ⟨hstEq, by omega, hbits⟩
            · refine ⟨by simp, by simp; omega, ?_⟩
              simp only [sndWord_pairWord]
              cases hs : sndWord st with
              | nil => simp
              | cons _ tl => rw [hs] at hbits; simp at hbits ⊢; omega
            · cases hst : fstWord st with
              | nil => exact ⟨hstEq, by rw [hst]; simp, hbits⟩
              | cons b2 tl => cases tl with
                | nil => exact ⟨hstEq, by rw [hst]; simp, hbits⟩
                | cons b1 rest' =>
                    rw [hst] at hstk; simp at hstk
                    exact ⟨by simp, by simp; omega, by simp; omega⟩
            · cases hst : fstWord st with
              | nil => exact ⟨hstEq, by rw [hst]; simp, hbits⟩
              | cons b2 tl => cases tl with
                | nil => exact ⟨hstEq, by rw [hst]; simp, hbits⟩
                | cons b1 rest' =>
                    rw [hst] at hstk; simp at hstk
                    exact ⟨by simp, by simp; omega, by simp; omega⟩
            · exact ⟨hstEq, by omega, hbits⟩
          exact hGoal _ rfl
        have hLen' : (evalRPNBitsStep st u).length ≤ polyBound cA p.length := by
          have hr := hcR p; have hs := sndWord_length_le p; have h1 := le_polyBound_one p.length
          have := hc1 p.length; have := hc2 p.length; have := hcA p.length
          have := const_le_polyBound 2 p.length
          rw [hSt'.1, pairWord_length]; omega
        exact ⟨hSt', hLen'⟩)
    exact polyFn_toBoolWord (polyFn_fst hFold)
  refine ⟨fun x => extractQ (encodePosFormula (f x)), ev, polyFn_comp hExtractQ hf, hEv, ?_, ?_⟩
  · intro x v1 v2 _ hle hAcc
    simp only [ev, fstWord_pairWord, sndWord_pairWord, encodePosFormula,
      decodeWordList_encodeWordList, foldl_evalRPNBitsStep_toRPN, wordToBool_singleton] at hAcc ⊢
    exact (evalPosFormulaBits_mono (f x) hle).1 hAcc
  · intro x
    rw [hEq x, hExtractForm (f x)]
    have hm := evalPosFormulaBits_map B (f x) []
    simp only [List.append_nil] at hm
    simp [ev, encodePosFormula, decodeWordList_encodeWordList, foldl_evalRPNBitsStep_toRPN, hm]

/-! ## Section 2: Flagship Theorem 2 — Positive Collapse onto `≤_m^p` on `P`-Selective Sets -/

/-- Left-associated selector fold `foldSel sel acc qs` preserving `B` disjunction. -/
def foldSel (sel : Word → Word → Word) (init : Word) (qs : List Word) : Word :=
  qs.foldl sel init

/-- Exact disjunction identity for `foldSel`. -/
theorem foldSel_sound {B : Lang} {sel : Word → Word → Word} (hsel : IsSelector B sel)
    (init : Word) (qs : List Word) :
    B (foldSel sel init qs) = (B init || qs.any B) := by
  induction qs generalizing init with
  | nil => simp [foldSel]
  | cons q qs ih =>
      unfold foldSel at ih ⊢
      simp only [List.foldl_cons, List.any_cons]
      rw [ih (sel init q), selector_or_eq hsel, Bool.or_assoc]

/-- Left-associated dual-selector fold `foldDualSel sel acc qs` preserving `B` conjunction. -/
def foldDualSel (sel : Word → Word → Word) (init : Word) (qs : List Word) : Word :=
  qs.foldl (dualSel sel) init

/-- Exact conjunction identity for `foldDualSel`. -/
theorem foldDualSel_sound {B : Lang} {sel : Word → Word → Word} (hsel : IsSelector B sel)
    (init : Word) (qs : List Word) :
    B (foldDualSel sel init qs) = (B init && qs.all B) := by
  induction qs generalizing init with
  | nil => simp [foldDualSel]
  | cons q qs ih =>
      unfold foldDualSel at ih ⊢
      simp only [List.foldl_cons, List.all_cons]
      rw [ih (dualSel sel init q), dualSel_and_eq hsel, Bool.and_assoc]

/-- `foldSel sel` over a `PolyFn` list starting from a `PolyFn` initializer is in `PolyFn`
(since `sel u v ∈ {u, v}` keeps the accumulator length bounded by `max |init| |list|`). -/
theorem polyFn_foldSel {B : Lang} {sel : Word → Word → Word} {flist finit : Word → Word}
    (hselFn : PolyFn (fun w => sel (fstWord w) (sndWord w))) (hsel : IsSelector B sel)
    (hlist : PolyFn flist) (hinit : PolyFn finit) :
    PolyFn (fun x => foldSel sel (finit x) (decodeWordList (flist x))) := by
  obtain ⟨cL, hcL⟩ := polyFn_length_bound hlist
  obtain ⟨cI, hcI⟩ := polyFn_length_bound hinit
  let cA := max cL cI
  have hStep : PolyFn (fun w => sel (sndWord (sndWord w)) (fstWord (sndWord w))) :=
    polyFn_of_eq
      (polyFn_comp hselFn (polyFn_pair (polyFn_snd (polyFn_snd polyFn_id))
        (polyFn_fst (polyFn_snd polyFn_id))))
      (fun _ => by simp)
  exact polyFn_wordList_fold
    (step := fun _ q acc => sel acc q)
    (P := fun x acc => acc.length ≤ polyBound cA x.length) (cA := cA)
    hlist hinit hStep
    (fun x => by
      have h := le_trans (hcI x) (polyBound_mono_c (Nat.le_max_right cL cI) x.length)
      exact ⟨h, h⟩)
    (fun x u acc hacc hu => by
      have huB : u.length ≤ polyBound cA x.length :=
        le_trans hu (le_trans (hcL x) (polyBound_mono_c (Nat.le_max_left cL cI) x.length))
      rcases (hsel acc u).1 with heq | heq <;> (rw [heq]; exact ⟨by omega, by omega⟩))

/-- `foldDualSel sel` over a `PolyFn` list starting from a `PolyFn` initializer is in `PolyFn`. -/
theorem polyFn_foldDualSel {sel : Word → Word → Word} {flist finit : Word → Word}
    (hselFn : PolyFn (fun w => sel (fstWord w) (sndWord w)))
    (hlist : PolyFn flist) (hinit : PolyFn finit) :
    PolyFn (fun x => foldDualSel sel (finit x) (decodeWordList (flist x))) := by
  obtain ⟨cL, hcL⟩ := polyFn_length_bound hlist
  obtain ⟨cI, hcI⟩ := polyFn_length_bound hinit
  let cA := max cL cI
  have hDualFn := polyFn_dualSel hselFn
  have hStep : PolyFn (fun w => dualSel sel (sndWord (sndWord w)) (fstWord (sndWord w))) :=
    polyFn_of_eq
      (polyFn_comp hDualFn (polyFn_pair (polyFn_snd (polyFn_snd polyFn_id))
        (polyFn_fst (polyFn_snd polyFn_id))))
      (fun _ => by simp)
  exact polyFn_wordList_fold
    (step := fun _ q acc => dualSel sel acc q)
    (P := fun x acc => acc.length ≤ polyBound cA x.length) (cA := cA)
    hlist hinit hStep
    (fun x => by
      have h := le_trans (hcI x) (polyBound_mono_c (Nat.le_max_right cL cI) x.length)
      exact ⟨h, h⟩)
    (fun x u acc hacc hu => by
      have huB : u.length ≤ polyBound cA x.length :=
        le_trans hu (le_trans (hcL x) (polyBound_mono_c (Nat.le_max_left cL cI) x.length))
      rcases dualSel_mem sel acc u with heq | heq <;> (rw [heq]; exact ⟨by omega, by omega⟩))

/-- `decodeWordListAux f w` is independent of fuel once `w.length ≤ f`. -/
theorem decodeWordListAux_eq_of_ge :
    ∀ (w : Word) {f1 f2 : Nat}, w.length ≤ f1 → w.length ≤ f2 →
      decodeWordListAux f1 w = decodeWordListAux f2 w := by
  intro w
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
      intro f1 f2 hf1 hf2
      cases hu : unpairWord w with
      | none =>
          cases f1 <;> cases f2 <;> simp [decodeWordListAux, hu]
      | some pr =>
          rcases pr with ⟨a, b⟩
          have hw := unpairWord_sound hu
          have hwl : w.length = 2 * a.length + b.length + 1 := by rw [hw, pairWord_length]
          cases f1 with | zero => omega | succ g1 =>
          cases f2 with | zero => omega | succ g2 =>
            simp only [decodeWordListAux, hu, List.cons.injEq, true_and]
            exact ih b.length (by omega) b rfl (by omega) (by omega)

/-- Nonempty `decodeWordList w = q :: qs` splits via `fstWord w = q` and
`decodeWordList (sndWord w) = qs`. -/
theorem decodeWordList_cons_split {w q : Word} {qs : List Word}
    (hdec : decodeWordList w = q :: qs) :
    fstWord w = q ∧ decodeWordList (sndWord w) = qs := by
  unfold decodeWordList at hdec
  cases hu : unpairWord w with
  | none =>
      have h0 : decodeWordListAux w.length w = [] := by
        cases hl : w.length with
        | zero => rfl
        | succ n => simp [decodeWordListAux, hu]
      rw [h0] at hdec; cases hdec
  | some pr =>
      rcases pr with ⟨a, b⟩
      have hlen : w.length = 2 * a.length + b.length + 1 := by
        have hpr := unpairWord_sound hu; rw [hpr, pairWord_length]
      have hstep : decodeWordListAux w.length w = a :: decodeWordListAux (w.length - 1) b := by
        cases hl : w.length with
        | zero => omega
        | succ n => simp [decodeWordListAux, hu]
      rw [hstep] at hdec
      simp only [List.cons.injEq] at hdec
      rcases hdec with ⟨rfl, rfl⟩
      have hFuelEq : decodeWordListAux (w.length - 1) b = decodeWordList b :=
        decodeWordListAux_eq_of_ge b (by omega) (le_refl _)
      exact ⟨by simp [fstWord, hu], by simp [sndWord, hu, hFuelEq]⟩

/-- Nonempty disjunctive truth-table reductions to a `P`-selective set collapse unconditionally
to `≤_m^p`. -/
theorem sel82_disj_red_pselective_to_m_nonempty {A B : Lang} (hPS : IsPSelective B)
    (hRed : ∃ qf : Word → Word, PolyFn qf ∧ (∀ x, decodeWordList (qf x) ≠ []) ∧
      ∀ x, A x = (decodeWordList (qf x)).any B) :
    PolyManyOneRed A B := by
  rcases hPS with ⟨sel, hselFn, hsel⟩
  rcases hRed with ⟨qf, hqf, hne, hEq⟩
  refine ⟨fun x => foldSel sel (fstWord (qf x)) (decodeWordList (sndWord (qf x))),
    polyFn_foldSel hselFn hsel (polyFn_snd hqf) (polyFn_fst hqf), fun x => ?_⟩
  rw [hEq x]
  have hneX := hne x
  cases hdec : decodeWordList (qf x) with
  | nil => exact absurd hdec hneX
  | cons q qs =>
      obtain ⟨hFst, hSnd⟩ := decodeWordList_cons_split hdec
      dsimp only; rw [hFst, hSnd, foldSel_sound hsel, List.any_cons]

/-- General disjunctive truth-table reductions to a `P`-selective set `B` with at least one
non-member `B w₀ = false` collapse to `≤_m^p`. -/
theorem sel82_disj_red_pselective_to_m {A B : Lang} (hPS : IsPSelective B)
    (hNonFull : ∃ w₀ : Word, B w₀ = false) (hRed : PolyDisjRed A B) :
    PolyManyOneRed A B := by
  rcases hPS with ⟨sel, hselFn, hsel⟩
  rcases hNonFull with ⟨w₀, hw₀⟩
  rcases hRed with ⟨qf, hqf, hEq⟩
  refine ⟨fun x => foldSel sel w₀ (decodeWordList (qf x)),
    polyFn_foldSel hselFn hsel hqf (polyFn_const w₀), fun x => ?_⟩
  rw [hEq x, foldSel_sound hsel, hw₀, Bool.false_or]

/-- Nonempty conjunctive truth-table reductions to a `P`-selective set collapse unconditionally
to `≤_m^p`. -/
theorem sel82_conj_red_pselective_to_m_nonempty {A B : Lang} (hPS : IsPSelective B)
    (hRed : ∃ qf : Word → Word, PolyFn qf ∧ (∀ x, decodeWordList (qf x) ≠ []) ∧
      ∀ x, A x = (decodeWordList (qf x)).all B) :
    PolyManyOneRed A B := by
  rcases hPS with ⟨sel, hselFn, hsel⟩
  rcases hRed with ⟨qf, hqf, hne, hEq⟩
  refine ⟨fun x => foldDualSel sel (fstWord (qf x)) (decodeWordList (sndWord (qf x))),
    polyFn_foldDualSel hselFn (polyFn_snd hqf) (polyFn_fst hqf), fun x => ?_⟩
  rw [hEq x]
  have hneX := hne x
  cases hdec : decodeWordList (qf x) with
  | nil => exact absurd hdec hneX
  | cons q qs =>
      obtain ⟨hFst, hSnd⟩ := decodeWordList_cons_split hdec
      dsimp only; rw [hFst, hSnd, foldDualSel_sound hsel, List.all_cons]

/-- General conjunctive truth-table reductions to a `P`-selective set `B` with at least one
member `B w₁ = true` collapse to `≤_m^p`. -/
theorem sel82_conj_red_pselective_to_m {A B : Lang} (hPS : IsPSelective B)
    (hNonEmpty : ∃ w₁ : Word, B w₁ = true) (hRed : PolyConjRed A B) :
    PolyManyOneRed A B := by
  rcases hPS with ⟨sel, hselFn, hsel⟩
  rcases hNonEmpty with ⟨w₁, hw₁⟩
  rcases hRed with ⟨qf, hqf, hEq⟩
  refine ⟨fun x => foldDualSel sel w₁ (decodeWordList (qf x)),
    polyFn_foldDualSel hselFn hqf (polyFn_const w₁), fun x => ?_⟩
  rw [hEq x, foldDualSel_sound hsel, hw₁, Bool.true_and]

/-- **Unconditional Monotone-Formula Collapse on `P`-Selective Sets:** for EVERY `P`-selective
set `B` (including `∅` and `Σ*`), constant-free monotone `{AND, OR}` formula reducibility
collapses identically onto many-one reducibility (`A ≤_{pos-formula}^p B ↔ A ≤_m^p B`). -/
theorem sel82_pos_formula_pselective_to_m {A B : Lang} (hPS : IsPSelective B) :
    PolyPosFormulaRed A B ↔ PolyManyOneRed A B := by
  constructor
  · intro hRed
    rcases hPS with ⟨sel, hselFn, hsel⟩
    rcases hRed with ⟨f, hf, hEq⟩
    refine ⟨fun x => evalSelectorRPN sel (encodePosFormula (f x)),
      polyFn_comp (polyFn_evalSelectorRPN hselFn hsel) hf, fun x => ?_⟩
    dsimp only
    rw [hEq x, evalSelectorRPN_encodePosFormula, evalSelectorTree_sound hsel]
  · exact polyManyOneRed_imp_posFormula

/-- Constant-bearing monotone-formula reducibility collapses onto `≤_m^p` for every nontrivial
`P`-selective set `B` (`∃ w₀ w₁, B w₀ = false ∧ B w₁ = true`). -/
theorem sel82_pos_formula_const_pselective_to_m {A B : Lang} (hPS : IsPSelective B)
    (hNontriv : ∃ w₀ w₁ : Word, B w₀ = false ∧ B w₁ = true) :
    PolyPosFormulaConstRed A B ↔ PolyManyOneRed A B := by
  rcases hNontriv with ⟨w₀, w₁, h0, h1⟩
  constructor
  · intro hRed
    rcases hRed with ⟨f, hf, hEq⟩
    have hPos : PolyPosFormulaRed A B := by
      refine ⟨fun x => substConstPosFormula w₀ w₁ (f x), ?_, fun x => ?_⟩
      · have hMapFn : PolyFn (fun u =>
            encodeWordList ((decodeWordList u).map (fun tok =>
              if tok == [true, false, false] then false :: w₀
              else if tok == [true, false, true] then false :: w₁
              else tok)).reverse) := by
          let cG := max (w₀.length + 2) (w₁.length + 2)
          have hG : PolyFn (fun w =>
              if sndWord w == [true, false, false] then false :: w₀
              else if sndWord w == [true, false, true] then false :: w₁
              else sndWord w) :=
            polyFn_of_eq
              (polyFn_ite (polyFn_eqWord (polyFn_snd polyFn_id) (polyFn_const [true, false, false]))
                (polyFn_const (false :: w₀))
                (polyFn_ite (polyFn_eqWord (polyFn_snd polyFn_id) (polyFn_const [true, false, true]))
                  (polyFn_const (false :: w₁)) (polyFn_snd polyFn_id)))
              (fun _ => by simp)
          exact polyFn_wordList_mapRev (g := fun _ tok =>
            if tok == [true, false, false] then false :: w₀
            else if tok == [true, false, true] then false :: w₁
            else tok) (cG := max 1 cG) polyFn_id hG (fun u e he => by
              split_ifs
              · have hc := const_le_polyBound (max 1 cG) u.length
                simp; omega
              · have hc := const_le_polyBound (max 1 cG) u.length
                simp; omega
              · exact le_trans he (le_trans (le_polyBound_one u.length)
                  (polyBound_mono_c (Nat.le_max_left 1 cG) u.length)))
        have hRev := polyFn_wordList_rev (polyFn_comp hMapFn hf)
        refine polyFn_of_eq hRev (fun x => ?_)
        simp [decodeWordList_encodeWordList, encodePosFormula_substConst_map]
      · rw [hEq x, evalPosFormula_substConst h0 h1]
    exact (sel82_pos_formula_pselective_to_m hPS).mp hPos
  · intro hM
    rcases hM with ⟨f, hf, hEq⟩
    refine ⟨fun x => .query (f x), ?_, fun x => hEq x⟩
    have hEnc : PolyFn (fun x => pairWord (false :: f x) []) :=
      polyFn_pair (polyFn_of_eq (polyFn_unary (.consBit false) hf) (fun _ => rfl)) (polyFn_const [])
    exact polyFn_of_eq hEnc (fun x => by simp [encodePosFormulaConst, encodePosFormulaConst.go,
      encodeWordList])

/-- **Selman (1979/1982) Self-Complementation Lemma:** if `B` is `P`-selective and
`Bᶜ ≤_m^p B`, then `B ∈ P` (decided directly by `x ↦ (sel x (f x) == x)`). -/
theorem sel82_pselective_self_compl_m_imp_inP {B : Lang}
    (hPS : IsPSelective B) (hCompl : PolyManyOneRed (compLang B) B) : InP B := by
  rcases hPS with ⟨sel, hselFn, hsel⟩
  rcases hCompl with ⟨f, hf, hEq⟩
  let dec : Word → Word := fun x => [sel x (f x) == x]
  have hDec : PolyFn dec :=
    polyFn_eqWord (polyFn_of_eq (polyFn_comp hselFn (polyFn_pair polyFn_id hf)) (fun _ => by simp))
      polyFn_id
  refine ⟨dec, hDec, fun x => ?_⟩
  simp only [dec, wordToBool_singleton]
  have hOpp : B (f x) = !B x := by
    have := hEq x; simp only [compLang] at this; exact this.symm
  obtain ⟨hmem, hpick⟩ := hsel x (f x)
  cases hBx : B x with
  | true =>
      have hBfx : B (f x) = false := by simp [hOpp, hBx]
      have hSelT : B (sel x (f x)) = true := hpick (Or.inl hBx)
      have hNe : sel x (f x) ≠ f x := by intro h; rw [h, hBfx] at hSelT; cases hSelT
      have hIsX : sel x (f x) = x := by rcases hmem with h1 | h2; exact h1; exact absurd h2 hNe
      simp [hIsX]
  | false =>
      have hBfx : B (f x) = true := by simp [hOpp, hBx]
      have hSelT : B (sel x (f x)) = true := hpick (Or.inr hBfx)
      have hNe : sel x (f x) ≠ x := by intro h; rw [h, hBx] at hSelT; cases hSelT
      simp [beq_false_of_ne hNe]

/-- **Flagship Theorem 2 (Selman 1982 — Positive Collapse on `P`-Selective Sets):**
for every `P`-selective language `B`, constant-free monotone formula reducibility collapses
unconditionally onto `≤_m^p`, disjunctive and conjunctive reducibilities collapse onto `≤_m^p`
(unconditionally for nonempty query lists, and globally whenever `B` is nontrivial), constant-bearing
monotone formulas collapse onto `≤_m^p` for nontrivial `B`, and any `B ∉ P` satisfies
`Bᶜ ≤_T^p B` yet `¬ (Bᶜ ≤_m^p B)` and `¬ (Bᶜ ≤_{pos-formula}^p B)`. -/
theorem sel82_pos_tt_collapses_to_m_on_pselective {B : Lang} (hPS : IsPSelective B) :
    (∀ A : Lang, PolyPosFormulaRed A B ↔ PolyManyOneRed A B) ∧
    (∀ A : Lang, (∃ w₀, B w₀ = false) → (PolyDisjRed A B ↔ PolyManyOneRed A B)) ∧
    (∀ A : Lang, (∃ w₁, B w₁ = true) → (PolyConjRed A B ↔ PolyManyOneRed A B)) ∧
    (∀ A : Lang, (∃ w₀ w₁, B w₀ = false ∧ B w₁ = true) →
      (PolyPosFormulaConstRed A B ↔ PolyManyOneRed A B)) ∧
    (¬ InP B →
      PolyTuringRed (compLang B) B ∧
      ¬ PolyManyOneRed (compLang B) B ∧
      ¬ PolyPosFormulaRed (compLang B) B) := by
  refine ⟨fun A => sel82_pos_formula_pselective_to_m hPS,
    fun A h0 => ⟨sel82_disj_red_pselective_to_m hPS h0, polyManyOneRed_imp_disj⟩,
    fun A h1 => ⟨sel82_conj_red_pselective_to_m hPS h1, polyManyOneRed_imp_conj⟩,
    fun A hnt => sel82_pos_formula_const_pselective_to_m hPS hnt,
    fun hNotP => ⟨compLang_polyTuringRed_self B,
      fun hM => hNotP (sel82_pselective_self_compl_m_imp_inP hPS hM),
      fun hPF => hNotP (sel82_pselective_self_compl_m_imp_inP hPS
        ((sel82_pos_formula_pselective_to_m hPS).mp hPF))⟩⟩

/-! ## Section 3: Flagship Theorem 3 — Unconditional `E`-Separations via Sparse Tower Diagonalization -/

/-- Rapidly growing sparse stage-length tower: `tower 0 = 4`, `tower (k + 1) = 2 ^ tower k`. -/
def tower : Nat → Nat
  | 0 => 4
  | k + 1 => 2 ^ tower k

/-- Every tower level is at least `4`. -/
theorem tower_ge_four : ∀ k : Nat, 4 ≤ tower k
  | 0 => le_refl 4
  | k + 1 => by
      have ih := tower_ge_four k
      have h1 : 2 ^ 4 ≤ 2 ^ tower k := Nat.pow_le_pow_right (by omega) ih
      simp only [tower]; omega

/-- `tower` is strictly increasing. -/
theorem tower_strictMono (k : Nat) : tower k < tower (k + 1) := by
  simp only [tower]; exact Nat.lt_two_pow_self

/-- `tower` is strictly monotone in its index. -/
theorem tower_lt_of_lt {i j : Nat} (h : i < j) : tower i < tower j := by
  induction h with
  | refl => exact tower_strictMono i
  | step _ ih => exact lt_trans ih (tower_strictMono _)

/-- `tower` is injective. -/
theorem tower_inj {i j : Nat} (h : tower i = tower j) : i = j := by
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · exact absurd h (Nat.ne_of_lt (tower_lt_of_lt hlt))
  · exact heq
  · exact absurd h.symm (Nat.ne_of_lt (tower_lt_of_lt hgt))

/-- Linear lower bound `k + 4 ≤ tower k`. -/
theorem tower_ge_add : ∀ k : Nat, k + 4 ≤ tower k
  | 0 => le_refl 4
  | k + 1 => by
      have ih := tower_ge_add k
      have hlt := tower_strictMono k
      omega

/-- For `t ≥ 4`, `3 * t + 3 ≤ 2 ^ t`. -/
theorem three_mul_add_three_le_pow2 : ∀ {t : Nat}, 4 ≤ t → 3 * t + 3 ≤ 2 ^ t := by
  intro t ht
  induction t with
  | zero => omega
  | succ n ih =>
      by_cases h4 : n = 3
      · subst h4; decide
      · have ih' := ih (by omega)
        rw [Nat.pow_succ]; omega

/-- No-interference separation between consecutive tower stages:
`tower k + 2 + 2 ^ (tower k / 2) < tower (k + 1)`. -/
theorem stage_no_interference (k : Nat) :
    tower k + 2 + 2 ^ (tower k / 2) < tower (k + 1) := by
  have ht := tower_ge_four k
  set t := tower k
  have hhalf : t / 2 ≤ t - 2 := by omega
  have h1 : 2 ^ (t / 2) ≤ 2 ^ (t - 2) := Nat.pow_le_pow_right (by omega) hhalf
  have h2 : t + 2 < 2 ^ (t - 1) := by
    by_cases h4 : t = 4
    · rw [h4]; decide
    · have h3 := three_mul_add_three_le_pow2 (by omega : 4 ≤ t - 1)
      omega
  have hpow : 2 ^ (t - 1) + 2 ^ (t - 2) < 2 ^ t := by
    have hsplit : 2 ^ t = 2 ^ (t - 1) + 2 ^ (t - 1) := by
      have ht1 : t = (t - 1) + 1 := by omega
      calc 2 ^ t = 2 ^ ((t - 1) + 1) := by rw [← ht1]
        _ = 2 ^ (t - 1) * 2 := Nat.pow_succ 2 (t - 1)
        _ = 2 ^ (t - 1) + 2 ^ (t - 1) := by omega
    have hlt : 2 ^ (t - 2) < 2 ^ (t - 1) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  change t + 2 + 2 ^ (t / 2) < 2 ^ t
  omega

/-- For `q ≥ 5`, `q * q < 2 ^ q`. -/
theorem sq_lt_two_pow : ∀ {q : Nat}, 5 ≤ q → q * q < 2 ^ q := by
  intro q hq
  induction q with
  | zero => omega
  | succ n ih =>
      by_cases h5 : n = 4
      · subst h5; decide
      · have ih' := ih (by omega)
        rw [Nat.pow_succ]
        nlinarith

/-- Half-exponential budget `2 ^ (n / 2)` eventually dominates `2 * n + polyBound c (n + 2) + 8`. -/
theorem exists_pow_half_dominates (c : Nat) :
    ∃ N₀ : Nat, ∀ n ≥ N₀, 2 * n + polyBound c (n + 2) + 8 < 2 ^ (n / 2) := by
  let d := 2 * (c + 3)
  let Q := max (d + 3) 5
  refine ⟨d * Q, fun n hn => ?_⟩
  let q := n / d
  have hqGe : Q ≤ q := by
    have h1 : d * Q / d ≤ n / d := Nat.div_le_div_right hn
    have h2 : d * Q / d = Q := Nat.mul_div_right Q (by dsimp [d]; omega)
    omega
  have hq5 : 5 ≤ q := le_trans (Nat.le_max_right _ _) hqGe
  have hqd : d + 3 ≤ q := le_trans (Nat.le_max_left _ _) hqGe
  have hsq : q * q < 2 ^ q := sq_lt_two_pow hq5
  have hdiv : n < d * (q + 1) := by
    have hda : d * q + n % d = n := Nat.div_add_mod n d
    have hmod := Nat.mod_lt n (show 0 < d by dsimp [d]; omega)
    have hmul : d * (q + 1) = d * q + d := by ring
    omega
  have hn3 : n + 3 < 2 ^ q := by
    have : d * (q + 1) + 3 ≤ q * q := by nlinarith
    omega
  have hpowC : (n + 3) ^ c ≤ (2 ^ q) ^ c := Nat.pow_le_pow_left (Nat.le_of_lt hn3) c
  have hbase : 2 ^ q ≥ 32 := by
    have : 2 ^ 5 ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq5
    omega
  have hpoly : polyBound c (n + 2) ≤ (2 ^ q) ^ c + 2 ^ q := by
    unfold polyBound
    have h3eq : n + 2 + 1 = n + 3 := rfl
    rw [h3eq]
    have hqlt : q < 2 ^ q := Nat.lt_two_pow_self
    have hc : c < 2 ^ q := by dsimp [d] at hqd; omega
    omega
  have hsum : 2 * n + polyBound c (n + 2) + 8 < (2 ^ q) ^ (c + 2) := by
    have h1 : (2 ^ q) ^ c ≤ (2 ^ q) ^ (c + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ q ≤ (2 ^ q) ^ (c + 1) := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < 2 ^ q) (by omega : 1 ≤ c + 1)
    have h3 : (2 ^ q) ^ (c + 2) = (2 ^ q) ^ (c + 1) * 2 ^ q := Nat.pow_succ (2 ^ q) (c + 1)
    nlinarith
  have hleHalf : q * (c + 2) ≤ n / 2 := by
    have hdq : d * q ≤ n := Nat.mul_div_le n d
    have h2q : 2 * (q * (c + 2)) ≤ d * q := by dsimp [d]; nlinarith
    omega
  have hpowHalf : (2 ^ q) ^ (c + 2) ≤ 2 ^ (n / 2) := by
    rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by omega) hleHalf
  omega

/-- Lower bound `w.length ≤ wordToNat w` for bijective base-2 coding. -/
theorem word_length_le_wordToNat : ∀ w : Word, w.length ≤ wordToNat w
  | [] => le_refl 0
  | b :: bs => by
      have ih := word_length_le_wordToNat bs
      cases b <;> simp [wordToNat] <;> omega

/-- Every program `p` and bound `c` is enumerated at a tower stage `k` where
`fstWord (natToWord k) = encodeProg p` and `2 * tower k + polyBound c (tower k + 2) + 8 < 2 ^ (tower k / 2)`. -/
theorem exists_stage_for_prog (p : OracleProg) (c : Nat) :
    ∃ k : Nat,
      fstWord (natToWord k) = encodeProg p ∧
      2 * tower k + polyBound c (tower k + 2) + 8 < 2 ^ (tower k / 2) := by
  obtain ⟨N₀, hN₀⟩ := exists_pow_half_dominates c
  let k := wordToNat (pairWord (encodeProg p) (List.replicate N₀ false))
  have hkEq : natToWord k = pairWord (encodeProg p) (List.replicate N₀ false) :=
    natToWord_wordToNat _
  have hkGe : N₀ ≤ k := by
    have h1 := word_length_le_wordToNat (pairWord (encodeProg p) (List.replicate N₀ false))
    simp only [pairWord_length, List.length_replicate] at h1
    omega
  have htGe : N₀ ≤ tower k := le_trans hkGe (le_trans (by omega) (tower_ge_add k))
  exact ⟨k, by rw [hkEq, fstWord_pairWord], hN₀ (tower k) htGe⟩

/-- Halves the length of a word, returning `List.replicate (w.length / 2) false`. -/
def halfWord (w : Word) : Word := List.replicate (w.length / 2) false

/-- `halfWord` is computable in `PolyFn`. -/
theorem polyFn_halfWord : PolyFn halfWord := by
  let step : Word → Bool → Word → Word := fun _ _ st =>
    if wordToBool (fstWord st) then pairWord [false] (false :: sndWord st)
    else pairWord [true] (sndWord st)
  have hStep : PolyFn (fun w => step (fstWord w) (wordToBool (fstWord (sndWord w))) (sndWord (sndWord w))) := by
    have hSt : PolyFn (fun w => sndWord (sndWord w)) := polyFn_snd (polyFn_snd polyFn_id)
    have hF := polyFn_ite (polyFn_fst hSt)
      (polyFn_pair (polyFn_const [false])
        (polyFn_of_eq (polyFn_unary (.consBit false) (polyFn_snd hSt)) (fun _ => rfl)))
      (polyFn_pair (polyFn_const [true]) (polyFn_snd hSt))
    exact polyFn_of_eq hF (fun _ => by simp [step, evalUnaryOp])
  obtain ⟨cA, hcA⟩ := polyBound_add_le 1 4
  have hFold := polyFn_loopFold_idx
    (step := step) (P := fun _ k st => (fstWord st).length = 1 ∧ (sndWord st).length ≤ k) (cA := cA)
    polyFn_id (polyFn_const (pairWord [false] [])) hStep
    (fun x => by
      have := hcA x.length; have := const_le_polyBound 4 x.length
      exact ⟨⟨rfl, by simp⟩, by simp [pairWord_length]; omega⟩)
    (fun x k _ st hk hst => by
      have := hcA x.length; have := le_polyBound_one x.length; have := const_le_polyBound 4 x.length
      dsimp only [step]; split_ifs
      · exact ⟨⟨by simp, by simp; omega⟩, by simp [pairWord_length]; omega⟩
      · exact ⟨⟨by simp, by simp; omega⟩, by simp [pairWord_length]; omega⟩)
  have hInv : ∀ (u : Word) (f : Bool) (acc : Word),
      u.foldl (fun st b => step [] b st) (pairWord [f] acc) =
        pairWord [if u.length % 2 = 0 then f else !f]
          (List.replicate ((u.length + if f then 1 else 0) / 2) false ++ acc) := by
    intro u; induction u with
    | nil => intro f acc; cases f <;> simp
    | cons b us ih =>
        intro f acc
        rw [List.foldl_cons, List.length_cons]
        cases f with
        | false =>
            have hstep : step [] b (pairWord [false] acc) = pairWord [true] acc := by
              simp [step]
            rw [hstep, ih true acc]
            congr 1
            · by_cases h : us.length % 2 = 0
              · have h1 : (us.length + 1) % 2 ≠ 0 := by omega
                simp [h, h1]
              · have h1 : (us.length + 1) % 2 = 0 := by omega
                simp [h, h1]
        | true =>
            have hstep : step [] b (pairWord [true] acc) =
                pairWord [false] (false :: acc) := by
              simp [step]
            rw [hstep, ih false (false :: acc)]
            congr 1
            · by_cases h : us.length % 2 = 0
              · have h1 : (us.length + 1) % 2 ≠ 0 := by omega
                simp [h, h1]
              · have h1 : (us.length + 1) % 2 = 0 := by omega
                simp [h, h1]
            · rw [show false :: acc = [false] ++ acc from rfl, ← List.append_assoc,
                ← List.replicate_succ']
              congr 1; simp; omega
  have hSnd := polyFn_snd hFold
  refine polyFn_of_eq hSnd (fun x => ?_)
  have hEq : x.foldl (fun st b => step x b st) (pairWord [false] []) =
      x.foldl (fun st b => step [] b st) (pairWord [false] []) := rfl
  rw [hEq, hInv]
  simp [halfWord]

/-- Produces `List.replicate w.length true`. -/
def onesOfLen (w : Word) : Word := List.replicate w.length true

/-- `onesOfLen` is computable in `PolyFn`. -/
theorem polyFn_onesOfLen : PolyFn onesOfLen := by
  have hStep : PolyFn (fun w => true :: sndWord (sndWord w)) :=
    polyFn_of_eq (polyFn_unary (.consBit true) (polyFn_snd (polyFn_snd polyFn_id))) (fun _ => rfl)
  have hFold := polyFn_loopFold_idx
    (step := fun _ _ acc => true :: acc) (P := fun _ k acc => acc.length = k) (cA := 1)
    polyFn_id (polyFn_const []) hStep
    (fun _ => ⟨rfl, by simp⟩)
    (fun x k _ acc hk hacc => ⟨by simp [hacc], by have := le_polyBound_one x.length; simp [hacc]; omega⟩)
  have hEq : ∀ (u acc : Word), u.foldl (fun a _ => true :: a) acc = List.replicate u.length true ++ acc := by
    intro u; induction u with
    | nil => intro acc; simp
    | cons _ us ih =>
        intro acc; simp only [List.foldl_cons, List.length_cons, ih]
        rw [show true :: acc = [true] ++ acc from rfl, ← List.append_assoc, ← List.replicate_succ']
  exact polyFn_of_eq hFold (fun x => by simp [onesOfLen, hEq])

/-- Capped power-of-two unary word: computes a word of exact length
`min (2 ^ cur.length) (cap.length + 1)`. -/
def pow2Capped (cap cur : Word) : Word :=
  cur.foldl (fun acc _ => let dbl := acc ++ acc; if dbl.length ≤ cap.length then dbl else false :: cap)
    [false]

/-- Exact length specification of `pow2Capped`. -/
theorem pow2Capped_length (cap cur : Word) :
    (pow2Capped cap cur).length = min (2 ^ cur.length) (cap.length + 1) := by
  unfold pow2Capped
  have hgen : ∀ (u acc : Word), acc.length ≤ cap.length + 1 →
      (u.foldl (fun a _ => let dbl := a ++ a; if dbl.length ≤ cap.length then dbl else false :: cap) acc).length =
        min (acc.length * 2 ^ u.length) (cap.length + 1) := by
    intro u; induction u with
    | nil => intro acc h; simp; omega
    | cons _ us ih =>
        intro acc h
        simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
        split_ifs with hle
        · rw [ih (acc ++ acc) (by simp at hle ⊢; omega)]
          simp only [List.length_append]
          have : (acc.length + acc.length) * 2 ^ us.length = acc.length * (2 ^ us.length * 2) := by ring
          rw [this]
        · rw [ih (false :: cap) (by simp)]
          simp only [List.length_cons]
          have hpow : 1 ≤ 2 ^ us.length := Nat.one_le_pow _ 2 (by omega)
          have h1 : cap.length + 1 ≤ (cap.length + 1) * 2 ^ us.length :=
            Nat.le_mul_of_pos_right _ (by omega)
          have h2 : cap.length + 1 ≤ acc.length * (2 ^ us.length * 2) := by
            simp only [List.length_append] at hle
            have : 2 * acc.length ≤ acc.length * (2 ^ us.length * 2) := by nlinarith
            omega
          omega
  simpa using hgen cur [false] (by simp)

/-- `pow2Capped (fstWord w) (sndWord w)` is computable in `PolyFn`. -/
theorem polyFn_pow2Capped : PolyFn (fun w => pow2Capped (fstWord w) (sndWord w)) := by
  let step : Word → Bool → Word → Word := fun w _ acc =>
    let dbl := acc ++ acc
    if dbl.length ≤ (fstWord w).length then dbl else false :: fstWord w
  have hStep : PolyFn (fun z => step (fstWord z) (wordToBool (fstWord (sndWord z))) (sndWord (sndWord z))) := by
    have hCap : PolyFn (fun z => fstWord (fstWord z)) := polyFn_fst (polyFn_fst polyFn_id)
    have hAcc : PolyFn (fun z => sndWord (sndWord z)) := polyFn_snd (polyFn_snd polyFn_id)
    have hDbl : PolyFn (fun z => sndWord (sndWord z) ++ sndWord (sndWord z)) := polyFn_append hAcc hAcc
    have hF := polyFn_ite (polyFn_lenLe hDbl hCap) hDbl
      (polyFn_of_eq (polyFn_unary (.consBit false) hCap) (fun _ => rfl))
    exact polyFn_of_eq hF (fun _ => by simp [step, evalUnaryOp])
  obtain ⟨cA, hcA⟩ := polyBound_add_le 1 1
  have hFold := polyFn_loopFold
    (step := step) (P := fun w acc => acc.length ≤ (fstWord w).length + 1) (cA := cA)
    (polyFn_snd polyFn_id) (polyFn_const [false]) hStep
    (fun w => by
      have := hcA w.length; have := polyBound_pos 1 w.length
      exact ⟨by simp, by simp; omega⟩)
    (fun w _ acc hacc => by
      have hfw := fstWord_length_le w; have h1 := le_polyBound_one w.length
      have := hcA w.length; have := polyBound_pos 1 w.length
      dsimp only [step]; split_ifs with hle
      · exact ⟨by omega, by omega⟩
      · exact ⟨by simp, by simp; omega⟩)
  exact polyFn_of_eq hFold (fun _ => rfl)

/-- Five-bit summary extracted from a single bounded `simProg` invocation inside an `InE` loop. -/
def simSummary (code arg tbl bud q0 q1 : Word) : Word :=
  match evalProg (tableOracle tbl) (decodeProg code) [arg] (wordToNat bud) with
  | some (out, _, _) => [true, wordToBool out, out == q0, out == q1, tableOracle tbl out]
  | none => [false, false, [] == q0, [] == q1, tableOracle tbl []]

/-- `polyBound c (a * (n + 1))` is bounded by `expBound e n` for some `e`. -/
theorem polyBound_linear_le_expBound (c a : Nat) :
    ∃ e : Nat, ∀ n : Nat, polyBound c (a * (n + 1)) ≤ expBound e n := by
  obtain ⟨e0, he0⟩ := polyBound_le_expBound c
  refine ⟨e0 * (a + 1), fun n => ?_⟩
  have h1 := he0 (a * (n + 1))
  unfold expBound at h1 ⊢
  refine le_trans h1 (Nat.pow_le_pow_right (by omega) ?_)
  have : e0 * (a * (n + 1) + 1) ≤ e0 * (a + 1) * (n + 1) := by
    have : a * (n + 1) + 1 ≤ (a + 1) * (n + 1) := by nlinarith
    calc e0 * (a * (n + 1) + 1) ≤ e0 * ((a + 1) * (n + 1)) := Nat.mul_le_mul_left e0 this
      _ = e0 * (a + 1) * (n + 1) := by ring
  exact this

private def querySelfCode : Word := encodeProg (.oracleQuery (.var 0))

private theorem evalProg_querySelfCode (tblW outW : Word) :
    evalProg (tableOracle tblW) (decodeProg querySelfCode) [outW] 2 =
      some ([tableOracle tblW outW], 2, [outW]) := by
  dsimp [querySelfCode]; rw [decodeProg_encodeProg]; simp [evalProg]

attribute [irreducible] querySelfCode

private theorem oracleFree_mapVars (f : Nat → Nat) :
    ∀ p : OracleProg, oracleFree p = true → oracleFree (mapVars f p) = true
  | .var _, _ => rfl
  | .const _, _ => rfl
  | .unary _ e, h => oracleFree_mapVars f e h
  | .binary _ e1 e2, h => by
      simp only [mapVars, oracleFree, Bool.and_eq_true] at h ⊢
      exact ⟨oracleFree_mapVars f e1 h.1, oracleFree_mapVars f e2 h.2⟩
  | .ite c t fb, h => by
      simp only [mapVars, oracleFree, Bool.and_eq_true] at h ⊢
      exact ⟨⟨oracleFree_mapVars f c h.1.1, oracleFree_mapVars f t h.1.2⟩,
        oracleFree_mapVars f fb h.2⟩
  | .letE v b, h => by
      simp only [mapVars, oracleFree, Bool.and_eq_true] at h ⊢
      exact ⟨oracleFree_mapVars f v h.1, oracleFree_mapVars _ b h.2⟩
  | .loopBits l i s, h => by
      simp only [mapVars, oracleFree, Bool.and_eq_true] at h ⊢
      exact ⟨⟨oracleFree_mapVars f l h.1.1, oracleFree_mapVars f i h.1.2⟩,
        oracleFree_mapVars _ s h.2⟩
  | .oracleQuery _, h => by simp [oracleFree] at h
  | .simProg cE aE tE bE, h => by
      simp only [mapVars, oracleFree, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨oracleFree_mapVars f cE h.1.1.1, oracleFree_mapVars f aE h.1.1.2⟩,
        oracleFree_mapVars f tE h.1.2⟩, oracleFree_mapVars f bE h.2⟩

private theorem evalProg_letE_of {O : Lang} {v body : OracleProg} {env : List Word}
    {vv vb : Word} {f sv sb : Nat} (hf : 1 ≤ f) (hle : sv + sb + 1 ≤ f)
    (hv : evalProg O v env (f - 1) = some (vv, sv, []))
    (hb : evalProg O body (vv :: env) (f - 1 - sv) = some (vb, sb, [])) :
    evalProg O (.letE v body) env f = some (vb, sv + sb + 1, []) := by
  obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le hf
  rw [hg, Nat.add_comm 1 g] at hv hb ⊢
  simp only [Nat.add_sub_cancel] at hv hb
  simp only [evalProg, hv, hb, List.append_nil]
  have hle' : sv + sb + 1 ≤ g + 1 := by omega
  simp [hle']

private def simLoopStepProg (pCode pArg pTbl pBud pQ0 pQ1 pPost : OracleProg) : OracleProg :=
  .letE (.binary .pairW (.var 2) (.var 1))
    (.letE (.simProg pCode pArg pTbl pBud)
      (.letE (.unary .sndW (.var 0))
        (.letE (.unary .fstW (.var 1))
          (.letE (.ite (.var 1) (.const [true]) (.const [false]))
            (.letE (.binary .eqWord (.var 2) (mapVars (· + 4) pQ0))
              (.letE (.binary .eqWord (.var 3) (mapVars (· + 5) pQ1))
                (.letE (.unary .sndW
                    (.simProg (.const querySelfCode) (.var 4) (mapVars (· + 6) pTbl) (.const [true])))
                  (.letE (.binary .pairW (.var 7)
                      (.binary .appendW (.var 4)
                        (.binary .appendW (.var 3)
                          (.binary .appendW (.var 2)
                            (.binary .appendW (.var 1) (.var 0))))))
                    pPost))))))))

private theorem evalProg_binary_of {O : Lang} {op : BinOp} {e1 e2 : OracleProg} {env : List Word}
    {v1 v2 : Word} {f s1 s2 : Nat}
    (h1 : evalProg O e1 env (f - 1) = some (v1, s1, []))
    (h2 : evalProg O e2 env (f - 1 - s1) = some (v2, s2, []))
    (hf : 1 ≤ f) (hle : s1 + s2 + binOpCost op v1 v2 + 1 ≤ f) :
    evalProg O (.binary op e1 e2) env f =
      some (evalBinOp op v1 v2, s1 + s2 + binOpCost op v1 v2 + 1, []) := by
  obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le hf
  rw [hg, Nat.add_comm 1 g] at h1 h2 ⊢
  simp only [Nat.add_sub_cancel] at h1 h2
  simp only [evalProg, h1, h2, List.append_nil]
  have hle' : s1 + s2 + binOpCost op v1 v2 + 1 ≤ g + 1 := by omega
  simp [hle']

private theorem evalProg_unary_of {O : Lang} {op : UnaryOp} {e : OracleProg} {env : List Word}
    {v : Word} {f s : Nat}
    (h1 : evalProg O e env (f - 1) = some (v, s, []))
    (hf : 1 ≤ f) (hle : s + unaryOpCost op v + 1 ≤ f) :
    evalProg O (.unary op e) env f =
      some (evalUnaryOp op v, s + unaryOpCost op v + 1, []) := by
  obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le hf
  rw [hg, Nat.add_comm 1 g] at h1 ⊢
  simp only [Nat.add_sub_cancel] at h1
  simp only [evalProg, h1]
  have hle' : s + unaryOpCost op v + 1 ≤ g + 1 := by omega
  simp [hle']

private theorem evalProg_var_of {O : Lang} {i f : Nat} {env : List Word} (hf : 1 ≤ f) :
    evalProg O (.var i) env f = some (env.getD i [], 1, []) := by
  obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le hf
  rw [hg, Nat.add_comm 1 g]; simp [evalProg]

private theorem evalProg_pack5 {e4 e3 e2 e1 e0 u1 u2 w : Word} {tail : List Word} {f : Nat}
    (h4 : e4.length = 1) (h3 : e3.length = 1) (h2 : e2.length = 1)
    (h1 : e1.length = 1) (h0 : e0.length = 1) (hf : 2 * w.length + 64 ≤ f) :
    ∃ sp, sp ≤ 2 * w.length + 64 ∧
      evalProg emptyOracle
        (.binary .pairW (.var 7)
          (.binary .appendW (.var 4)
            (.binary .appendW (.var 3)
              (.binary .appendW (.var 2)
                (.binary .appendW (.var 1) (.var 0))))))
        (e0 :: e1 :: e2 :: e3 :: e4 :: u1 :: u2 :: w :: tail) f =
        some (pairWord w (e4 ++ e3 ++ e2 ++ e1 ++ e0), sp, []) := by
  set env := e0 :: e1 :: e2 :: e3 :: e4 :: u1 :: u2 :: w :: tail
  have ha1 := evalProg_binary_of (O := emptyOracle) (op := .appendW) (env := env)
    (f := f - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1)
    (evalProg_var_of (i := 1) (by omega)) (evalProg_var_of (i := 0) (by omega))
    (by omega) (by simp [env, binOpCost, h1, h0]; omega)
  simp only [env, List.getD_cons_zero, List.getD_cons_succ, evalBinOp, binOpCost, h1, h0] at ha1
  have ha2 := evalProg_binary_of (O := emptyOracle) (op := .appendW) (env := env)
    (f := f - 1 - 1 - 1 - 1 - 1 - 1)
    (evalProg_var_of (i := 2) (by omega)) ha1
    (by omega) (by simp [env, binOpCost, h2, h1, h0]; omega)
  simp only [env, List.getD_cons_zero, List.getD_cons_succ, evalBinOp, binOpCost,
    List.length_append, h2, h1, h0] at ha2
  have ha3 := evalProg_binary_of (O := emptyOracle) (op := .appendW) (env := env)
    (f := f - 1 - 1 - 1 - 1)
    (evalProg_var_of (i := 3) (by omega)) ha2
    (by omega) (by simp [env, binOpCost, h3, h2, h1, h0]; omega)
  simp only [env, List.getD_cons_zero, List.getD_cons_succ, evalBinOp, binOpCost,
    List.length_append, h3, h2, h1, h0] at ha3
  have ha4 := evalProg_binary_of (O := emptyOracle) (op := .appendW) (env := env)
    (f := f - 1 - 1)
    (evalProg_var_of (i := 4) (by omega)) ha3
    (by omega) (by simp [env, binOpCost, h4, h3, h2, h1, h0]; omega)
  simp only [env, List.getD_cons_zero, List.getD_cons_succ, evalBinOp, binOpCost,
    List.length_append, h4, h3, h2, h1, h0] at ha4
  have hp := evalProg_binary_of (O := emptyOracle) (op := .pairW) (env := env) (f := f)
    (evalProg_var_of (i := 7) (by omega)) ha4
    (by omega) (by simp [env, binOpCost, h4, h3, h2, h1, h0]; omega)
  simp only [env, List.getD_cons_zero, List.getD_cons_succ, evalBinOp, binOpCost,
    List.length_append, h4, h3, h2, h1, h0] at hp
  have hp' : evalProg emptyOracle
      (.binary .pairW (.var 7)
        (.binary .appendW (.var 4)
          (.binary .appendW (.var 3)
            (.binary .appendW (.var 2)
              (.binary .appendW (.var 1) (.var 0))))))
      env f =
      some (pairWord w (e4 ++ e3 ++ e2 ++ e1 ++ e0),
        1 + (1 + (1 + (1 + (1 + 1 + (1 + 1) + 1) + (1 + (1 + 1)) + 1) +
          (1 + (1 + (1 + 1))) + 1) + (1 + (1 + (1 + (1 + 1)))) + 1) +
          (2 * w.length + (1 + (1 + (1 + (1 + 1))))) + 1, []) := by
    simpa [List.append_assoc] using hp
  exact ⟨_, by omega, hp'⟩

private theorem evalProg_queryTbl_step {pTbl : OracleProg} {tblW outW : Word} {sTbl bTbl : Nat}
    {e0 e1 e2 e3 e5 w : Word} {tail : List Word} {f : Nat}
    (hsLe : sTbl ≤ bTbl)
    (hTbl : ∀ g, bTbl ≤ g →
      evalProg emptyOracle (mapVars (· + 6) pTbl)
        (e0 :: e1 :: e2 :: e3 :: outW :: e5 :: w :: tail) g = some (tblW, sTbl, []))
    (hf : 4 * querySelfCode.length + 4 * tblW.length + bTbl + 32 ≤ f) :
    ∃ sq, sq ≤ 2 * querySelfCode.length + 3 * tblW.length + bTbl + 20 ∧
      evalProg emptyOracle
        (.unary .sndW (.simProg (.const querySelfCode) (.var 4) (mapVars (· + 6) pTbl) (.const [true])))
        (e0 :: e1 :: e2 :: e3 :: outW :: e5 :: w :: tail) f =
        some ([tableOracle tblW outW], sq, []) := by
  set env := e0 :: e1 :: e2 :: e3 :: outW :: e5 :: w :: tail
  have hSim : ∃ sS, sS ≤ 2 * querySelfCode.length + 3 * tblW.length + bTbl + 15 ∧
      evalProg emptyOracle
        (.simProg (.const querySelfCode) (.var 4) (mapVars (· + 6) pTbl) (.const [true]))
        env (f - 1) = some (pairWord [true] [tableOracle tblW outW], sS, []) := by
    obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le (show 1 ≤ f - 1 by omega)
    rw [hg, Nat.add_comm 1 g]
    simp only [evalProg]
    have hConst1 : evalProg emptyOracle (.const querySelfCode) env g =
        some (querySelfCode, querySelfCode.length + 1, []) := by
      obtain ⟨g', hg'⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g by omega)
      rw [hg', Nat.add_comm 1 g']; simp [evalProg, show querySelfCode.length + 1 ≤ g' + 1 by omega]
    have hVar4 : evalProg emptyOracle (.var 4) env (g - (querySelfCode.length + 1)) =
        some (outW, 1, []) := by
      simpa [env] using evalProg_var_of (O := emptyOracle) (env := env) (i := 4)
        (f := g - (querySelfCode.length + 1)) (by omega)
    have hTblEv := hTbl (g - (querySelfCode.length + 1) - 1) (by omega)
    have hConst2 : evalProg emptyOracle (.const [true]) env
        (g - (querySelfCode.length + 1) - 1 - sTbl) = some ([true], 2, []) := by
      obtain ⟨g', hg'⟩ := Nat.exists_eq_add_of_le
        (show 2 ≤ g - (querySelfCode.length + 1) - 1 - sTbl by omega)
      rw [hg', show 2 + g' = (g' + 1) + 1 by omega]; simp [evalProg]
    rw [hConst1]; dsimp only
    rw [hVar4]; dsimp only
    rw [hTblEv]; dsimp only
    rw [hConst2]; dsimp only
    have hbud2 : wordToNat [true] = 2 := by decide
    rw [hbud2]
    have hc1 : 2 + (querySelfCode.length + tblW.length + 5) + 2 * (tblW.length + 1) ≤
        g - (querySelfCode.length + 1 + 1 + sTbl + 2) := by omega
    have hc2 : querySelfCode.length + 1 + 1 + sTbl + 2 +
        (2 + (querySelfCode.length + tblW.length + 5) + 2 * (tblW.length + 1)) + 1 ≤ g + 1 := by omega
    simp only [hc1, hc2, ↓reduceDIte, ↓reduceIte, List.append_nil, evalProg_querySelfCode]
    exact ⟨_, by omega, rfl⟩
  obtain ⟨sS, hsS, hSimEv⟩ := hSim
  have hu := evalProg_unary_of (op := .sndW) hSimEv (by omega)
    (by simp [unaryOpCost, pairWord_length]; omega)
  simp only [evalUnaryOp, unaryOpCost, sndWord_pairWord, pairWord_length, List.length_singleton] at hu
  exact ⟨_, by omega, hu⟩

private theorem expBound_step_dominates (ePoly W qLen n : Nat) :
    64 * (expBound ePoly n * expBound ePoly n) +
      64 * (expBound ePoly n * 2 ^ n) +
      64 * ((W + qLen + 10) * (n + 1)) ≤
      expBound (ePoly + ePoly + qLen + W + 20) n := by
  let eStep := ePoly + ePoly + qLen + W + 20
  set K := (eStep - 2) * (n + 1)
  have hK1 : 64 * (expBound ePoly n * expBound ePoly n) ≤ 2 ^ K := by
    have h1 : 64 * (expBound ePoly n * expBound ePoly n) =
        2 ^ (6 + (ePoly + ePoly) * (n + 1)) := by
      unfold expBound
      rw [show (64 : Nat) = 2 ^ 6 by decide, ← Nat.pow_add, ← Nat.pow_add]
      congr 1; ring
    rw [h1]; refine Nat.pow_le_pow_right (by omega) ?_
    have : 6 + (ePoly + ePoly) * (n + 1) ≤ (ePoly + ePoly + 6) * (n + 1) := by nlinarith
    exact le_trans this (Nat.mul_le_mul_right (n + 1) (by dsimp [eStep]; omega))
  have hK2 : 64 * (expBound ePoly n * 2 ^ n) ≤ 2 ^ K := by
    have h1 : 64 * (expBound ePoly n * 2 ^ n) = 2 ^ (6 + ePoly * (n + 1) + n) := by
      unfold expBound
      rw [show (64 : Nat) = 2 ^ 6 by decide, ← Nat.pow_add, ← Nat.pow_add]
      congr 1; ring
    rw [h1]; refine Nat.pow_le_pow_right (by omega) ?_
    have : 6 + ePoly * (n + 1) + n ≤ (ePoly + 7) * (n + 1) := by nlinarith
    exact le_trans this (Nat.mul_le_mul_right (n + 1) (by dsimp [eStep]; omega))
  have hK3 : 64 * ((W + qLen + 10) * (n + 1)) ≤ 2 ^ K := by
    have ha : W + qLen + 10 ≤ 2 ^ (W + qLen + 10) := Nat.le_of_lt Nat.lt_two_pow_self
    have hb : n + 1 ≤ 2 ^ (n + 1) := Nat.le_of_lt Nat.lt_two_pow_self
    have h1 : 64 * ((W + qLen + 10) * (n + 1)) ≤
        2 ^ (6 + (W + qLen + 10) + (n + 1)) := by
      rw [Nat.pow_add, Nat.pow_add, show (2 ^ 6 : Nat) = 64 by decide, ← Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 64 ha) hb
    refine le_trans h1 (Nat.pow_le_pow_right (by omega) ?_)
    have : 6 + (W + qLen + 10) + (n + 1) ≤ (W + qLen + 18) * (n + 1) := by nlinarith
    exact le_trans this (Nat.mul_le_mul_right (n + 1) (by dsimp [eStep]; omega))
  have hSum : 2 ^ K + 2 ^ K + 2 ^ K ≤ 2 ^ (K + 2) := by rw [Nat.pow_add]; omega
  have hK2le : 2 ^ (K + 2) ≤ expBound eStep n := by
    unfold expBound; refine Nat.pow_le_pow_right (by omega) ?_
    dsimp [K]
    have hmul : (eStep - 2) * (n + 1) + 2 * (n + 1) = eStep * (n + 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by dsimp [eStep]; omega)]
    omega
  linarith only [hK1, hK2, hK3, hSum, hK2le]

private theorem evalProg_simLoopStepProg
    {codeF argF tblF budF q0F q1F postF : Word → Word}
    {pCode pArg pTbl pBud pQ0 pQ1 pPost : OracleProg}
    {cCode cArg cTbl cBud cQ0 cQ1 cPost C ePoly : Nat}
    (hclCode : closedAt 1 pCode = true) (hclArg : closedAt 1 pArg = true)
    (hclTbl : closedAt 1 pTbl = true) (hclBud : closedAt 1 pBud = true)
    (hclQ0 : closedAt 1 pQ0 = true) (hclQ1 : closedAt 1 pQ1 = true)
    (hclPost : closedAt 1 pPost = true)
    (hevCode : ∀ w, ∃ s, evalProg emptyOracle pCode [w] (polyBound cCode w.length) = some (codeF w, s, []))
    (hevArg : ∀ w, ∃ s, evalProg emptyOracle pArg [w] (polyBound cArg w.length) = some (argF w, s, []))
    (hevTbl : ∀ w, ∃ s, evalProg emptyOracle pTbl [w] (polyBound cTbl w.length) = some (tblF w, s, []))
    (hevBud : ∀ w, ∃ s, evalProg emptyOracle pBud [w] (polyBound cBud w.length) = some (budF w, s, []))
    (hevQ0 : ∀ w, ∃ s, evalProg emptyOracle pQ0 [w] (polyBound cQ0 w.length) = some (q0F w, s, []))
    (hevQ1 : ∀ w, ∃ s, evalProg emptyOracle pQ1 [w] (polyBound cQ1 w.length) = some (q1F w, s, []))
    (hevPost : ∀ w, ∃ s, evalProg emptyOracle pPost [w] (polyBound cPost w.length) = some (postF w, s, []))
    (x acc : Word) (b : Bool) (hacc : acc.length ≤ C * (x.length + 1))
    (hBudN : wordToNat (budF (pairWord x acc)) ≤ 2 ^ x.length)
    (hEcode : polyBound cCode (pairWord x acc).length ≤ expBound ePoly x.length)
    (hEarg : polyBound cArg (pairWord x acc).length ≤ expBound ePoly x.length)
    (hEtbl : polyBound cTbl (pairWord x acc).length ≤ expBound ePoly x.length)
    (hEbud : polyBound cBud (pairWord x acc).length ≤ expBound ePoly x.length)
    (hEq0 : polyBound cQ0 (pairWord x acc).length ≤ expBound ePoly x.length)
    (hEq1 : polyBound cQ1 (pairWord x acc).length ≤ expBound ePoly x.length)
    (hLcode : (codeF (pairWord x acc)).length ≤ expBound ePoly x.length)
    (hLarg : (argF (pairWord x acc)).length ≤ expBound ePoly x.length)
    (hLtbl : (tblF (pairWord x acc)).length ≤ expBound ePoly x.length)
    (hLq0 : (q0F (pairWord x acc)).length ≤ expBound ePoly x.length)
    (hLq1 : (q1F (pairWord x acc)).length ≤ expBound ePoly x.length)
    (hEpost : polyBound cPost (pairWord (pairWord x acc)
      (simSummary (codeF (pairWord x acc)) (argF (pairWord x acc)) (tblF (pairWord x acc))
        (budF (pairWord x acc)) (q0F (pairWord x acc)) (q1F (pairWord x acc)))).length ≤
      expBound ePoly x.length) :
    let F := expBound (ePoly + ePoly + querySelfCode.length + (C + 2) + 20) x.length
    ∃ s, s ≤ F ∧
      evalProg emptyOracle (simLoopStepProg pCode pArg pTbl pBud pQ0 pQ1 pPost)
        ([b] :: acc :: [x]) F =
        some (postF (pairWord (pairWord x acc)
          (simSummary (codeF (pairWord x acc)) (argF (pairWord x acc)) (tblF (pairWord x acc))
            (budF (pairWord x acc)) (q0F (pairWord x acc)) (q1F (pairWord x acc)))), s, []) := by
  intro F
  set w := pairWord x acc
  set n := x.length
  let W := C + 2
  have hwLen : w.length ≤ W * (n + 1) := by dsimp [w, W, n]; rw [pairWord_length]; nlinarith
  have hAccLe : acc.length ≤ W * (n + 1) := by dsimp [W, n]; nlinarith
  have hEpos : 1 ≤ expBound ePoly n := Nat.one_le_pow _ 2 (by omega)
  have hEstepBig : 64 * (expBound ePoly n * expBound ePoly n) +
      64 * (expBound ePoly n * 2 ^ n) +
      64 * ((W + querySelfCode.length + 10) * (n + 1)) ≤ F :=
    expBound_step_dominates ePoly W querySelfCode.length n
  obtain ⟨sCode, hevCode'⟩ := hevCode w
  obtain ⟨sArg, hevArg'⟩ := hevArg w
  obtain ⟨sTbl, hevTbl'⟩ := hevTbl w
  obtain ⟨sBud, hevBud'⟩ := hevBud w
  obtain ⟨sQ0, hevQ0'⟩ := hevQ0 w
  obtain ⟨sQ1, hevQ1'⟩ := hevQ1 w
  have hsCodeB := evalProg_steps_le hevCode'
  have hsArgB := evalProg_steps_le hevArg'
  have hsTblB := evalProg_steps_le hevTbl'
  have hsBudB := evalProg_steps_le hevBud'
  have hsQ0B := evalProg_steps_le hevQ0'
  have hsQ1B := evalProg_steps_le hevQ1'
  set simRes := match evalProg (tableOracle (tblF w)) (decodeProg (codeF w))
      [argF w] (wordToNat (budF w)) with
    | some (out, _, _) => pairWord [true] out
    | none => pairWord [false] []
  set outW := sndWord simRes
  set b0W := fstWord simRes
  have hOutLen : outW.length ≤ (argF w).length + wordToNat (budF w) := by
    dsimp [outW, simRes]
    cases hSim : evalProg (tableOracle (tblF w)) (decodeProg (codeF w))
        [argF w] (wordToNat (budF w)) with
    | none => simp
    | some r =>
        rcases r with ⟨o, so, qo⟩
        simp only [sndWord_pairWord]
        have h1 := evalProg_output_length_le hSim
        have h2 := evalProg_steps_le hSim
        simp only [envMaxLen_cons, envMaxLen_nil, Nat.max_zero] at h1
        omega
  have hSimResLen : simRes.length ≤ outW.length + 3 := by
    dsimp [outW, simRes]
    cases evalProg (tableOracle (tblF w)) (decodeProg (codeF w))
        [argF w] (wordToNat (budF w)) with
    | none => simp [pairWord_length]
    | some _ => simp [pairWord_length]; omega
  have hSumEq : b0W ++ [wordToBool outW] ++ [outW == q0F w] ++ [outW == q1F w] ++
      [tableOracle (tblF w) outW] =
      simSummary (codeF w) (argF w) (tblF w) (budF w) (q0F w) (q1F w) := by
    dsimp [b0W, outW, simRes, simSummary]
    cases evalProg (tableOracle (tblF w)) (decodeProg (codeF w))
        [argF w] (wordToNat (budF w)) with
    | none => simp
    | some r => rcases r with ⟨o, so, qo⟩; simp
  have hB0Len : b0W.length = 1 := by
    dsimp [b0W, simRes]
    cases evalProg (tableOracle (tblF w)) (decodeProg (codeF w))
        [argF w] (wordToNat (budF w)) <;> simp
  set sumW := simSummary (codeF w) (argF w) (tblF w) (budF w) (q0F w) (q1F w)
  set postIn := pairWord w sumW
  obtain ⟨sPost, hevPost'⟩ := hevPost postIn
  have hsPostB := evalProg_steps_le hevPost'
  -- Lift sub-evaluations into extended environments.
  have hevCodeE : ∀ f, polyBound cCode w.length ≤ f →
      evalProg emptyOracle pCode (w :: [b] :: acc :: [x]) f = some (codeF w, sCode, []) := by
    intro f hf; have h1 := evalProg_fuel_mono hf hevCode'
    simpa [List.singleton_append] using
      (evalProg_closedAt f emptyOracle pCode [w] ([b] :: acc :: [x]) hclCode).trans h1
  have hevArgE : ∀ f, polyBound cArg w.length ≤ f →
      evalProg emptyOracle pArg (w :: [b] :: acc :: [x]) f = some (argF w, sArg, []) := by
    intro f hf; have h1 := evalProg_fuel_mono hf hevArg'
    simpa [List.singleton_append] using
      (evalProg_closedAt f emptyOracle pArg [w] ([b] :: acc :: [x]) hclArg).trans h1
  have hevTblE : ∀ f, polyBound cTbl w.length ≤ f →
      evalProg emptyOracle pTbl (w :: [b] :: acc :: [x]) f = some (tblF w, sTbl, []) := by
    intro f hf; have h1 := evalProg_fuel_mono hf hevTbl'
    simpa [List.singleton_append] using
      (evalProg_closedAt f emptyOracle pTbl [w] ([b] :: acc :: [x]) hclTbl).trans h1
  have hevBudE : ∀ f, polyBound cBud w.length ≤ f →
      evalProg emptyOracle pBud (w :: [b] :: acc :: [x]) f = some (budF w, sBud, []) := by
    intro f hf; have h1 := evalProg_fuel_mono hf hevBud'
    simpa [List.singleton_append] using
      (evalProg_closedAt f emptyOracle pBud [w] ([b] :: acc :: [x]) hclBud).trans h1
  have hevQ0E : ∀ (e0 e1 e2 e3 : Word) (f : Nat), polyBound cQ0 w.length ≤ f →
      evalProg emptyOracle (mapVars (· + 4) pQ0) (e0 :: e1 :: e2 :: e3 :: w :: [b] :: acc :: [x]) f =
        some (q0F w, sQ0, []) := by
    intro e0 e1 e2 e3 f hf
    rw [evalProg_mapVars (f := (· + 4)) (env1 := w :: [b] :: acc :: [x]) (fun _ => rfl)]
    have h1 := evalProg_fuel_mono hf hevQ0'
    simpa [List.singleton_append] using
      (evalProg_closedAt f emptyOracle pQ0 [w] ([b] :: acc :: [x]) hclQ0).trans h1
  have hevQ1E : ∀ (e0 e1 e2 e3 e4 : Word) (f : Nat), polyBound cQ1 w.length ≤ f →
      evalProg emptyOracle (mapVars (· + 5) pQ1)
        (e0 :: e1 :: e2 :: e3 :: e4 :: w :: [b] :: acc :: [x]) f = some (q1F w, sQ1, []) := by
    intro e0 e1 e2 e3 e4 f hf
    rw [evalProg_mapVars (f := (· + 5)) (env1 := w :: [b] :: acc :: [x]) (fun _ => rfl)]
    have h1 := evalProg_fuel_mono hf hevQ1'
    simpa [List.singleton_append] using
      (evalProg_closedAt f emptyOracle pQ1 [w] ([b] :: acc :: [x]) hclQ1).trans h1
  have hevTbl6E : ∀ (e0 e1 e2 e3 e4 e5 : Word) (f : Nat), polyBound cTbl w.length ≤ f →
      evalProg emptyOracle (mapVars (· + 6) pTbl)
        (e0 :: e1 :: e2 :: e3 :: e4 :: e5 :: w :: [b] :: acc :: [x]) f = some (tblF w, sTbl, []) := by
    intro e0 e1 e2 e3 e4 e5 f hf
    rw [evalProg_mapVars (f := (· + 6)) (env1 := w :: [b] :: acc :: [x]) (fun _ => rfl)]
    exact hevTblE f hf
  have hevPostE : ∀ (extra : List Word) (f : Nat), polyBound cPost postIn.length ≤ f →
      evalProg emptyOracle pPost (postIn :: extra) f = some (postF postIn, sPost, []) := by
    intro extra f hf; have h1 := evalProg_fuel_mono hf hevPost'
    simpa [List.singleton_append] using
      (evalProg_closedAt f emptyOracle pPost [postIn] extra hclPost).trans h1
  set s0 := 1 + 1 + (2 * n + acc.length) + 1
  set s1 := (sCode + sArg + sTbl + sBud) +
    (wordToNat (budF w) + ((codeF w).length + (tblF w).length + 5) +
      wordToNat (budF w) * ((tblF w).length + 1)) + 1
  set s2 := 1 + simRes.length + 1
  set s3 := 1 + simRes.length + 1
  set s4 := 1 + 2 + 1
  set s5 := 1 + sQ0 + (outW.length + (q0F w).length) + 1
  set s6 := 1 + sQ1 + (outW.length + (q1F w).length) + 1
  have hCostMainSim : wordToNat (budF w) + ((codeF w).length + (tblF w).length + 5) +
      wordToNat (budF w) * ((tblF w).length + 1) ≤
      expBound ePoly n * 2 ^ n + 2 * expBound ePoly n + 2 * 2 ^ n + 5 := by
    have hmul : wordToNat (budF w) * ((tblF w).length + 1) ≤ 2 ^ n * (expBound ePoly n + 1) :=
      Nat.mul_le_mul hBudN (by omega)
    have hmulEq : 2 ^ n * (expBound ePoly n + 1) = expBound ePoly n * 2 ^ n + 2 ^ n := by ring
    omega
  have hE1 : expBound ePoly n ≤ expBound ePoly n * expBound ePoly n :=
    Nat.le_mul_of_pos_right _ (by omega)
  have h21 : 2 ^ n ≤ expBound ePoly n * 2 ^ n := Nat.le_mul_of_pos_left _ (by omega)
  have hBudTot : s0 + s1 + s2 + s3 + s4 + s5 + s6 +
      polyBound cCode w.length + polyBound cArg w.length +
      polyBound cTbl w.length + polyBound cBud w.length +
      polyBound cQ0 w.length + polyBound cQ1 w.length +
      polyBound cPost postIn.length +
      (4 * querySelfCode.length + 4 * (tblF w).length + sTbl + 32) +
      (2 * w.length + 64) + sPost + 64 ≤ F := by
    have hT1 : W * (n + 1) ≤ (W + querySelfCode.length + 10) * (n + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hT2 : querySelfCode.length ≤ (W + querySelfCode.length + 10) * (n + 1) := by
      have : querySelfCode.length ≤ (W + querySelfCode.length + 10) * 1 := by omega
      exact le_trans this (Nat.mul_le_mul_left _ (by omega))
    have hT3 : 10 * (n + 1) ≤ (W + querySelfCode.length + 10) * (n + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hnW : n ≤ W * (n + 1) :=
      le_trans (by omega : n ≤ 1 * (n + 1)) (Nat.mul_le_mul_right _ (by dsimp [W]; omega))
    have hS0 : s0 ≤ 4 * ((W + querySelfCode.length + 10) * (n + 1)) := by dsimp [s0]; omega
    have hS1 : s1 ≤ 6 * (expBound ePoly n * expBound ePoly n) + 3 * (expBound ePoly n * 2 ^ n) + 6 := by
      dsimp [s1]; omega
    have hOutB : outW.length ≤ expBound ePoly n * expBound ePoly n + expBound ePoly n * 2 ^ n := by omega
    have hS23 : s2 + s3 ≤ 2 * (expBound ePoly n * expBound ePoly n) + 2 * (expBound ePoly n * 2 ^ n) + 10 := by
      dsimp [s2, s3]; omega
    have hS56 : s5 + s6 ≤ 6 * (expBound ePoly n * expBound ePoly n) + 2 * (expBound ePoly n * 2 ^ n) + 4 := by
      dsimp [s5, s6]; omega
    have hRest : polyBound cCode w.length + polyBound cArg w.length +
        polyBound cTbl w.length + polyBound cBud w.length +
        polyBound cQ0 w.length + polyBound cQ1 w.length +
        polyBound cPost postIn.length +
        (4 * querySelfCode.length + 4 * (tblF w).length + sTbl + 32) +
        (2 * w.length + 64) + sPost + 64 + s4 ≤
        13 * (expBound ePoly n * expBound ePoly n) +
        24 * ((W + querySelfCode.length + 10) * (n + 1)) := by
      dsimp [s4]
      clear * - hEcode hEarg hEtbl hEbud hEq0 hEq1 hEpost hLtbl hsTblB hsPostB hwLen hT1 hT2 hT3 hE1
      omega
    have hSumNat : ∀ (a0 a1 a23 a56 ar EE E2 T F' : Nat),
        a0 ≤ 4 * T →
        a1 ≤ 6 * EE + 3 * E2 + 6 →
        a23 ≤ 2 * EE + 2 * E2 + 10 →
        a56 ≤ 6 * EE + 2 * E2 + 4 →
        ar ≤ 13 * EE + 24 * T →
        10 ≤ T →
        64 * EE + 64 * E2 + 64 * T ≤ F' →
        a0 + a1 + a23 + a56 + ar ≤ F' := by intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; omega
    have hTge : 10 ≤ (W + querySelfCode.length + 10) * (n + 1) := by clear * - hT3; omega
    have hAll := hSumNat s0 s1 (s2 + s3) (s5 + s6)
      (polyBound cCode w.length + polyBound cArg w.length +
        polyBound cTbl w.length + polyBound cBud w.length +
        polyBound cQ0 w.length + polyBound cQ1 w.length +
        polyBound cPost postIn.length +
        (4 * querySelfCode.length + 4 * (tblF w).length + sTbl + 32) +
        (2 * w.length + 64) + sPost + 64 + s4)
      (expBound ePoly n * expBound ePoly n) (expBound ePoly n * 2 ^ n)
      ((W + querySelfCode.length + 10) * (n + 1)) F
      hS0 hS1 hS23 hS56 hRest hTge hEstepBig
    have hEqSum : s0 + s1 + s2 + s3 + s4 + s5 + s6 +
        polyBound cCode w.length + polyBound cArg w.length +
        polyBound cTbl w.length + polyBound cBud w.length +
        polyBound cQ0 w.length + polyBound cQ1 w.length +
        polyBound cPost postIn.length +
        (4 * querySelfCode.length + 4 * (tblF w).length + sTbl + 32) +
        (2 * w.length + 64) + sPost + 64 =
        s0 + s1 + (s2 + s3) + (s5 + s6) +
        (polyBound cCode w.length + polyBound cArg w.length +
          polyBound cTbl w.length + polyBound cBud w.length +
          polyBound cQ0 w.length + polyBound cQ1 w.length +
          polyBound cPost postIn.length +
          (4 * querySelfCode.length + 4 * (tblF w).length + sTbl + 32) +
          (2 * w.length + 64) + sPost + 64 + s4) := by ring
    rw [hEqSum]; exact hAll
  have hEv0 : evalProg emptyOracle (.binary .pairW (.var 2) (.var 1)) ([b] :: acc :: [x]) (F - 1) =
      some (w, s0, []) := by
    have h := evalProg_binary_of (O := emptyOracle) (op := .pairW) (env := [b] :: acc :: [x])
      (f := F - 1)
      (evalProg_var_of (i := 2) (by clear * - hBudTot; omega))
      (evalProg_var_of (i := 1) (by clear * - hBudTot; omega))
      (by clear * - hBudTot; omega) (by simp [binOpCost]; dsimp [s0, n] at hBudTot; clear * - hBudTot; omega)
    simpa [evalBinOp, binOpCost, w, s0, n] using h
  have hEv1 : ∀ f, s1 + polyBound cCode w.length + polyBound cArg w.length +
      polyBound cTbl w.length + polyBound cBud w.length + 10 ≤ f →
      evalProg emptyOracle (.simProg pCode pArg pTbl pBud)
        (w :: [b] :: acc :: [x]) f = some (simRes, s1, []) := by
    intro f hf
    obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le (show 1 ≤ f by clear * - hf; omega)
    rw [hg, Nat.add_comm 1 g]
    simp only [evalProg]
    have hs1Def : s1 = (sCode + sArg + sTbl + sBud) +
        (wordToNat (budF w) + ((codeF w).length + (tblF w).length + 5) +
          wordToNat (budF w) * ((tblF w).length + 1)) + 1 := rfl
    have h1 := hevCodeE g (by clear * - hf hg hs1Def; omega)
    have h2 := hevArgE (g - sCode) (by clear * - hf hg hs1Def; omega)
    have h3 := hevTblE (g - sCode - sArg) (by clear * - hf hg hs1Def; omega)
    have h4 := hevBudE (g - sCode - sArg - sTbl) (by clear * - hf hg hs1Def; omega)
    rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]; dsimp only; rw [h4]; dsimp only
    have hc1 : wordToNat (budF w) + ((codeF w).length + (tblF w).length + 5) +
        wordToNat (budF w) * ((tblF w).length + 1) ≤ g - (sCode + sArg + sTbl + sBud) := by
      clear * - hf hg hs1Def; omega
    have hc2 : s1 ≤ g + 1 := by clear * - hf hg; omega
    simp only [hc1, ↓reduceDIte, List.append_nil]
    simp only [← hs1Def, hc2, ↓reduceIte]; rfl
  have hEv2 : ∀ f, s2 + 2 ≤ f →
      evalProg emptyOracle (.unary .sndW (.var 0))
        (simRes :: w :: [b] :: acc :: [x]) f = some (outW, s2, []) := by
    intro f hf
    have h := evalProg_unary_of (O := emptyOracle) (op := .sndW)
      (env := simRes :: w :: [b] :: acc :: [x]) (f := f)
      (evalProg_var_of (i := 0) (by omega)) (by omega)
      (by simp [unaryOpCost]; dsimp [s2] at hf; omega)
    simpa [evalUnaryOp, unaryOpCost, outW, s2] using h
  have hEv3 : ∀ f, s3 + 2 ≤ f →
      evalProg emptyOracle (.unary .fstW (.var 1))
        (outW :: simRes :: w :: [b] :: acc :: [x]) f = some (b0W, s3, []) := by
    intro f hf
    have h := evalProg_unary_of (O := emptyOracle) (op := .fstW)
      (env := outW :: simRes :: w :: [b] :: acc :: [x]) (f := f)
      (evalProg_var_of (i := 1) (by omega)) (by omega)
      (by simp [unaryOpCost]; dsimp [s3] at hf; omega)
    simpa [evalUnaryOp, unaryOpCost, b0W, s3] using h
  have hEv4 : ∀ f, s4 + 4 ≤ f →
      evalProg emptyOracle (.ite (.var 1) (.const [true]) (.const [false]))
        (b0W :: outW :: simRes :: w :: [b] :: acc :: [x]) f =
        some ([wordToBool outW], s4, []) := by
    intro f hf
    obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le (show 4 ≤ f by dsimp [s4] at hf; omega)
    rw [hg, show 4 + g = (((g + 1) + 1) + 1) + 1 by omega]
    simp only [evalProg, List.getD_cons_zero, List.getD_cons_succ]
    have hbr : evalProg emptyOracle (if wordToBool outW then .const [true] else .const [false])
        (b0W :: outW :: simRes :: w :: [b] :: acc :: [x]) (g + 1 + 1 + 1 - 1) =
        some ([wordToBool outW], 2, []) := by cases wordToBool outW <;> simp [evalProg]
    rw [hbr]; simp [show s4 ≤ g + 1 + 1 + 1 + 1 by dsimp [s4]; omega, s4]
  have hEv5 : ∀ f, s5 + polyBound cQ0 w.length + 4 ≤ f →
      evalProg emptyOracle (.binary .eqWord (.var 2) (mapVars (· + 4) pQ0))
        ([wordToBool outW] :: b0W :: outW :: simRes :: w :: [b] :: acc :: [x]) f =
        some ([outW == q0F w], s5, []) := by
    intro f hf
    have h := evalProg_binary_of (O := emptyOracle) (op := .eqWord)
      (env := [wordToBool outW] :: b0W :: outW :: simRes :: w :: [b] :: acc :: [x]) (f := f)
      (evalProg_var_of (i := 2) (by omega))
      (hevQ0E _ _ _ _ (f - 1 - 1) (by omega))
      (by omega) (by simp [binOpCost]; dsimp [s5] at hf; omega)
    simpa [evalBinOp, binOpCost, s5] using h
  have hEv6 : ∀ f, s6 + polyBound cQ1 w.length + 4 ≤ f →
      evalProg emptyOracle (.binary .eqWord (.var 3) (mapVars (· + 5) pQ1))
        ([outW == q0F w] :: [wordToBool outW] :: b0W :: outW :: simRes :: w :: [b] :: acc :: [x]) f =
        some ([outW == q1F w], s6, []) := by
    intro f hf
    have h := evalProg_binary_of (O := emptyOracle) (op := .eqWord)
      (env := [outW == q0F w] :: [wordToBool outW] :: b0W :: outW :: simRes :: w :: [b] :: acc :: [x])
      (f := f)
      (evalProg_var_of (i := 3) (by omega))
      (hevQ1E _ _ _ _ _ (f - 1 - 1) (by omega))
      (by omega) (by simp [binOpCost]; dsimp [s6] at hf; omega)
    simpa [evalBinOp, binOpCost, s6] using h
  have hChain : ∀ (A0 A1 A2 A3 A4 A5 A6 P0 P1 PT PB PQ0 PQ1 PP Q7 P8 SP F' : Nat),
      A0 + A1 + A2 + A3 + A4 + A5 + A6 + P0 + P1 + PT + PB + PQ0 + PQ1 + PP + Q7 + P8 + SP + 64 ≤ F' →
      A0 = s0 → A1 = s1 → A2 = s2 → A3 = s3 → A4 = s4 → A5 = s5 → A6 = s6 →
      P0 = polyBound cCode w.length → P1 = polyBound cArg w.length →
      PT = polyBound cTbl w.length → PB = polyBound cBud w.length →
      PQ0 = polyBound cQ0 w.length → PQ1 = polyBound cQ1 w.length →
      PP = polyBound cPost postIn.length →
      Q7 = 4 * querySelfCode.length + 4 * (tblF w).length + sTbl + 32 →
      P8 = 2 * w.length + 64 → SP = sPost → F' = F →
      ∃ s, s ≤ F' ∧ evalProg emptyOracle (simLoopStepProg pCode pArg pTbl pBud pQ0 pQ1 pPost)
        ([b] :: acc :: [x]) F' = some (postF postIn, s, []) := by
    intro A0 A1 A2 A3 A4 A5 A6 P0 P1 PT PB PQ0 PQ1 PP Q7 P8 SP F' hTot
      hA0 hA1 hA2 hA3 hA4 hA5 hA6 hP0 hP1 hPT hPB hPQ0 hPQ1 hPP hQ7 hP8 hSP hF'
    set f1 := F' - 1 - A0
    set f2 := f1 - 1 - A1
    set f3 := f2 - 1 - A2
    set f4 := f3 - 1 - A3
    set f5 := f4 - 1 - A4
    set f6 := f5 - 1 - A5
    set f7 := f6 - 1 - A6
    have hf1B : A1 + A2 + A3 + A4 + A5 + A6 + P0 + P1 + PT + PB + PQ0 + PQ1 + PP + Q7 + P8 + SP + 60 ≤ f1 := by
      dsimp [f1]; clear * - hTot; omega
    have hf2B : A2 + A3 + A4 + A5 + A6 + PT + PQ0 + PQ1 + PP + Q7 + P8 + SP + 56 ≤ f2 := by
      dsimp [f2]; clear * - hf1B; omega
    have hf3B : A3 + A4 + A5 + A6 + PT + PQ0 + PQ1 + PP + Q7 + P8 + SP + 52 ≤ f3 := by
      dsimp [f3]; clear * - hf2B; omega
    have hf4B : A4 + A5 + A6 + PT + PQ0 + PQ1 + PP + Q7 + P8 + SP + 48 ≤ f4 := by
      dsimp [f4]; clear * - hf3B; omega
    have hf5B : A5 + A6 + PT + PQ0 + PQ1 + PP + Q7 + P8 + SP + 44 ≤ f5 := by
      dsimp [f5]; clear * - hf4B; omega
    have hf6B : A6 + PT + PQ1 + PP + Q7 + P8 + SP + 40 ≤ f6 := by
      dsimp [f6]; clear * - hf5B; omega
    have hf7B : PT + PP + Q7 + P8 + SP + 36 ≤ f7 := by
      dsimp [f7]; clear * - hf6B; omega
    have hEv0' : evalProg emptyOracle (.binary .pairW (.var 2) (.var 1)) ([b] :: acc :: [x]) (F' - 1) =
        some (w, A0, []) := by rw [hF', hA0]; exact hEv0
    have hEv1' : evalProg emptyOracle (.simProg pCode pArg pTbl pBud) (w :: [b] :: acc :: [x]) (f1 - 1) =
        some (simRes, A1, []) := by
      rw [hA1]; exact hEv1 (f1 - 1) (by rw [← hA1, ← hP0, ← hP1, ← hPT, ← hPB]; clear * - hf1B; omega)
    have hEv2' : evalProg emptyOracle (.unary .sndW (.var 0)) (simRes :: w :: [b] :: acc :: [x]) (f2 - 1) =
        some (outW, A2, []) := by
      rw [hA2]; exact hEv2 (f2 - 1) (by rw [← hA2]; clear * - hf2B; omega)
    have hEv3' : evalProg emptyOracle (.unary .fstW (.var 1)) (outW :: simRes :: w :: [b] :: acc :: [x]) (f3 - 1) =
        some (b0W, A3, []) := by
      rw [hA3]; exact hEv3 (f3 - 1) (by rw [← hA3]; clear * - hf3B; omega)
    have hEv4' : evalProg emptyOracle (.ite (.var 1) (.const [true]) (.const [false]))
        (b0W :: outW :: simRes :: w :: [b] :: acc :: [x]) (f4 - 1) = some ([wordToBool outW], A4, []) := by
      rw [hA4]; exact hEv4 (f4 - 1) (by rw [← hA4]; clear * - hf4B; omega)
    have hEv5' : evalProg emptyOracle (.binary .eqWord (.var 2) (mapVars (· + 4) pQ0))
        ([wordToBool outW] :: b0W :: outW :: simRes :: w :: [b] :: acc :: [x]) (f5 - 1) =
        some ([outW == q0F w], A5, []) := by
      rw [hA5]; exact hEv5 (f5 - 1) (by rw [← hA5, ← hPQ0]; clear * - hf5B; omega)
    have hEv6' : evalProg emptyOracle (.binary .eqWord (.var 3) (mapVars (· + 5) pQ1))
        ([outW == q0F w] :: [wordToBool outW] :: b0W :: outW :: simRes :: w :: [b] :: acc :: [x]) (f6 - 1) =
        some ([outW == q1F w], A6, []) := by
      rw [hA6]; exact hEv6 (f6 - 1) (by rw [← hA6, ← hPQ1]; clear * - hf6B; omega)
    obtain ⟨s7, hs7, hEv7⟩ := evalProg_queryTbl_step
      (bTbl := polyBound cTbl w.length)
      (e0 := [outW == q1F w]) (e1 := [outW == q0F w]) (e2 := [wordToBool outW]) (e3 := b0W)
      (outW := outW) (e5 := simRes) (w := w) (tail := [b] :: acc :: [x]) (f := f7 - 1)
      hsTblB
      (fun g hg => hevTbl6E _ _ _ _ _ _ g hg)
      (by
        have hq : 4 * querySelfCode.length + 4 * (tblF w).length + polyBound cTbl w.length + 32 ≤ Q7 + PT := by
          rw [hQ7, hPT]; omega
        clear * - hf7B hq; omega)
    have hs7Q : s7 ≤ Q7 + PT := by rw [hQ7, hPT]; clear * - hs7; omega
    set f8 := f7 - 1 - s7
    have hf8B : PP + P8 + SP + 12 ≤ f8 := by dsimp [f8]; clear * - hf7B hs7Q; omega
    obtain ⟨s8, hs8, hEv8⟩ := evalProg_pack5 (e4 := b0W) (e3 := [wordToBool outW])
      (e2 := [outW == q0F w]) (e1 := [outW == q1F w]) (e0 := [tableOracle (tblF w) outW])
      (w := w) (u1 := outW) (u2 := simRes) (tail := [b] :: acc :: [x]) (f := f8 - 1)
      hB0Len rfl rfl rfl rfl (by rw [← hP8]; clear * - hf8B; omega)
    have hs8P : s8 ≤ P8 := by rw [hP8]; exact hs8
    have hPI : pairWord w (b0W ++ [wordToBool outW] ++ [outW == q0F w] ++
        [outW == q1F w] ++ [tableOracle (tblF w) outW]) = postIn := by
      dsimp [postIn, sumW]; rw [hSumEq]
    rw [hPI] at hEv8
    have hEv9 : evalProg emptyOracle pPost
        (postIn :: [tableOracle (tblF w) outW] :: [outW == q1F w] :: [outW == q0F w] ::
          [wordToBool outW] :: b0W :: outW :: simRes :: w :: [b] :: acc :: [x])
        (f8 - 1 - s8) = some (postF postIn, SP, []) := by
      rw [hSP]; exact hevPostE _ (f8 - 1 - s8) (by rw [← hPP]; clear * - hf8B hs8P; omega)
    have hL8 := evalProg_letE_of (by clear * - hf8B; omega) (by clear * - hf8B hs8P; omega) hEv8 hEv9
    have hL7 := evalProg_letE_of (by clear * - hf7B; omega) (by clear * - hf7B hs7Q hs8P; omega) hEv7 hL8
    have hL6 := evalProg_letE_of (by clear * - hf6B; omega) (by clear * - hf6B hs7Q hs8P; omega) hEv6' hL7
    have hL5 := evalProg_letE_of (by clear * - hf5B; omega) (by clear * - hf5B hs7Q hs8P; omega) hEv5' hL6
    have hL4 := evalProg_letE_of (by clear * - hf4B; omega) (by clear * - hf4B hs7Q hs8P; omega) hEv4' hL5
    have hL3 := evalProg_letE_of (by clear * - hf3B; omega) (by clear * - hf3B hs7Q hs8P; omega) hEv3' hL4
    have hL2 := evalProg_letE_of (by clear * - hf2B; omega) (by clear * - hf2B hs7Q hs8P; omega) hEv2' hL3
    have hL1 := evalProg_letE_of (by clear * - hf1B; omega) (by clear * - hf1B hs7Q hs8P; omega) hEv1' hL2
    have hL0 := evalProg_letE_of (by clear * - hTot; omega)
      (by clear * - hTot hs7Q hs8P; omega) hEv0' hL1
    exact ⟨_, by clear * - hTot hs7Q hs8P; omega, hL0⟩
  exact hChain s0 s1 s2 s3 s4 s5 s6 (polyBound cCode w.length) (polyBound cArg w.length)
    (polyBound cTbl w.length) (polyBound cBud w.length) (polyBound cQ0 w.length)
    (polyBound cQ1 w.length) (polyBound cPost postIn.length)
    (4 * querySelfCode.length + 4 * (tblF w).length + sTbl + 32) (2 * w.length + 64) sPost F
    hBudTot rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- Reusable `InE` diagonalization engine: iterating a step that performs one `simProg` call with
budget `≤ 2 ^ |x|`, summarizes the outcome in `5` bits (`simSummary`), and updates a linear-size
state `acc` (`|acc| ≤ C * (|x| + 1)`) via a `PolyFn` post-processor decides `L` in `InE`. -/
theorem inE_of_simLoop {L : Lang}
    {initF codeF argF tblF budF q0F q1F postF finF : Word → Word} (C : Nat)
    (hInit : PolyFn initF) (hCode : PolyFn codeF) (hArg : PolyFn argF) (hTbl : PolyFn tblF)
    (hBud : PolyFn budF) (hQ0 : PolyFn q0F) (hQ1 : PolyFn q1F) (hPost : PolyFn postF)
    (hFin : PolyFn finF)
    (hInitLen : ∀ x, (initF x).length ≤ C * (x.length + 1))
    (hBudLe : ∀ x acc, acc.length ≤ C * (x.length + 1) →
      wordToNat (budF (pairWord x acc)) ≤ 2 ^ x.length)
    (hStepLen : ∀ x acc, acc.length ≤ C * (x.length + 1) →
      let w := pairWord x acc
      (postF (pairWord w (simSummary (codeF w) (argF w) (tblF w) (budF w) (q0F w) (q1F w)))).length ≤
        C * (x.length + 1))
    (hDec : ∀ x,
      let stepFn := fun acc =>
        let w := pairWord x acc
        postF (pairWord w (simSummary (codeF w) (argF w) (tblF w) (budF w) (q0F w) (q1F w)))
      wordToBool (finF (pairWord x (Nat.iterate stepFn x.length (initF x)))) = L x) :
    InE L := by
  rcases hInit with ⟨pInit, cInit, hofInit, hclInit, hevInit⟩
  rcases hCode with ⟨pCode, cCode, hofCode, hclCode, hevCode⟩
  rcases hArg with ⟨pArg, cArg, hofArg, hclArg, hevArg⟩
  rcases hTbl with ⟨pTbl, cTbl, hofTbl, hclTbl, hevTbl⟩
  rcases hBud with ⟨pBud, cBud, hofBud, hclBud, hevBud⟩
  rcases hQ0 with ⟨pQ0, cQ0, hofQ0, hclQ0, hevQ0⟩
  rcases hQ1 with ⟨pQ1, cQ1, hofQ1, hclQ1, hevQ1⟩
  rcases hPost with ⟨pPost, cPost, hofPost, hclPost, hevPost⟩
  rcases hFin with ⟨pFin, cFin, hofFin, hclFin, hevFin⟩
  obtain ⟨cCodeL, hcCodeL⟩ := polyFn_length_bound ⟨pCode, cCode, hofCode, hclCode, hevCode⟩
  obtain ⟨cArgL, hcArgL⟩ := polyFn_length_bound ⟨pArg, cArg, hofArg, hclArg, hevArg⟩
  obtain ⟨cTblL, hcTblL⟩ := polyFn_length_bound ⟨pTbl, cTbl, hofTbl, hclTbl, hevTbl⟩
  obtain ⟨cQ0L, hcQ0L⟩ := polyFn_length_bound ⟨pQ0, cQ0, hofQ0, hclQ0, hevQ0⟩
  obtain ⟨cQ1L, hcQ1L⟩ := polyFn_length_bound ⟨pQ1, cQ1, hofQ1, hclQ1, hevQ1⟩
  let pStep := simLoopStepProg pCode pArg pTbl pBud pQ0 pQ1 pPost
  let pMain : OracleProg :=
    .letE (.loopBits (.var 0) pInit pStep)
      (.letE (.binary .pairW (.var 1) (.var 0)) pFin)
  have hofMain : oracleFree pMain = true := by
    simp [pMain, pStep, simLoopStepProg, oracleFree, hofInit, hofCode, hofArg, hofTbl, hofBud,
      hofPost, hofFin, oracleFree_mapVars _ _ hofQ0, oracleFree_mapVars _ _ hofQ1,
      oracleFree_mapVars _ _ hofTbl]
  have hclStep : closedAt 3 pStep = true := by
    have hc1 := closedAt_mono (d₂ := 4) (by omega) pCode hclCode
    have hc2 := closedAt_mono (d₂ := 4) (by omega) pArg hclArg
    have hc3 := closedAt_mono (d₂ := 4) (by omega) pTbl hclTbl
    have hc4 := closedAt_mono (d₂ := 4) (by omega) pBud hclBud
    have hc5 := closedAt_mapVars (f := (· + 4)) (k := 1) (k' := 8) pQ0 (fun i hi => by omega) hclQ0
    have hc6 := closedAt_mapVars (f := (· + 5)) (k := 1) (k' := 9) pQ1 (fun i hi => by omega) hclQ1
    have hc7 := closedAt_mapVars (f := (· + 6)) (k := 1) (k' := 10) pTbl (fun i hi => by omega) hclTbl
    have hc8 := closedAt_mono (d₂ := 12) (by omega) pPost hclPost
    simp [pStep, simLoopStepProg, closedAt, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8]
  have hclMain : closedAt 1 pMain = true := by
    have hcf := closedAt_mono (d₂ := 3) (by omega) pFin hclFin
    simp [pMain, closedAt, hclInit, hclStep, hcf]
  let W := C + 2
  let cPoly := cCode + cArg + cTbl + cBud + cQ0 + cQ1 +
    cCodeL + cArgL + cTblL + cQ0L + cQ1L + cInit + cPost + cFin
  obtain ⟨ePoly, hePoly⟩ := polyBound_linear_le_expBound cPoly (2 * W + 10)
  let eStep := ePoly + ePoly + querySelfCode.length + W + 20
  let eTot := eStep + 7
  have hPolyLe : ∀ (c' n m : Nat), c' ≤ cPoly → m ≤ (2 * W + 10) * (n + 1) →
      polyBound c' m ≤ expBound ePoly n := fun c' n m hc' hm =>
    le_trans (polyBound_mono_c hc' m) (le_trans (polyBound_mono_n cPoly hm) (hePoly n))
  have hStepEval : ∀ (x acc : Word) (b : Bool), acc.length ≤ C * (x.length + 1) →
      ∃ s, s ≤ expBound eStep x.length ∧
        evalProg emptyOracle pStep ([b] :: acc :: [x]) (expBound eStep x.length) =
          some (postF (pairWord (pairWord x acc)
            (simSummary (codeF (pairWord x acc)) (argF (pairWord x acc)) (tblF (pairWord x acc))
              (budF (pairWord x acc)) (q0F (pairWord x acc)) (q1F (pairWord x acc)))), s, []) := by
    intro x acc b hacc
    set w := pairWord x acc
    have hwSmall : w.length ≤ (2 * W + 10) * (x.length + 1) := by
      dsimp [w, W]; rw [pairWord_length]; nlinarith
    have hSumLen : (simSummary (codeF w) (argF w) (tblF w) (budF w) (q0F w) (q1F w)).length = 5 := by
      unfold simSummary
      cases evalProg (tableOracle (tblF w)) (decodeProg (codeF w)) [argF w] (wordToNat (budF w)) <;> simp
    have hPostInLen : (pairWord w (simSummary (codeF w) (argF w) (tblF w) (budF w) (q0F w) (q1F w))).length ≤
        (2 * W + 10) * (x.length + 1) := by
      rw [pairWord_length, hSumLen]; dsimp [w, W]; rw [pairWord_length]; nlinarith
    exact evalProg_simLoopStepProg hclCode hclArg hclTbl hclBud hclQ0 hclQ1 hclPost
      hevCode hevArg hevTbl hevBud hevQ0 hevQ1 hevPost x acc b hacc (hBudLe x acc hacc)
      (hPolyLe cCode x.length w.length (by dsimp [cPoly]; omega) hwSmall)
      (hPolyLe cArg x.length w.length (by dsimp [cPoly]; omega) hwSmall)
      (hPolyLe cTbl x.length w.length (by dsimp [cPoly]; omega) hwSmall)
      (hPolyLe cBud x.length w.length (by dsimp [cPoly]; omega) hwSmall)
      (hPolyLe cQ0 x.length w.length (by dsimp [cPoly]; omega) hwSmall)
      (hPolyLe cQ1 x.length w.length (by dsimp [cPoly]; omega) hwSmall)
      (le_trans (hcCodeL w) (hPolyLe cCodeL x.length w.length (by dsimp [cPoly]; omega) hwSmall))
      (le_trans (hcArgL w) (hPolyLe cArgL x.length w.length (by dsimp [cPoly]; omega) hwSmall))
      (le_trans (hcTblL w) (hPolyLe cTblL x.length w.length (by dsimp [cPoly]; omega) hwSmall))
      (le_trans (hcQ0L w) (hPolyLe cQ0L x.length w.length (by dsimp [cPoly]; omega) hwSmall))
      (le_trans (hcQ1L w) (hPolyLe cQ1L x.length w.length (by dsimp [cPoly]; omega) hwSmall))
      (hPolyLe cPost x.length _ (by dsimp [cPoly]; omega) hPostInLen)
  -- Evaluate `pMain` within `expBound eTot x.length`.
  refine ⟨pMain, eTot, hofMain, hclMain, fun x => ?_⟩
  let stepFn : Word → Word := fun acc =>
    let w := pairWord x acc
    postF (pairWord w (simSummary (codeF w) (argF w) (tblF w) (budF w) (q0F w) (q1F w)))
  obtain ⟨sLoop, qsLoop, hsLoopB, hevLoop⟩ := evalLoop_bound_idx
    (A := emptyOracle) (step := pStep) (env := [x]) (f := fun acc _ => stepFn acc)
    (B := expBound eStep x.length) (N := x.length)
    (P := fun _ acc => acc.length ≤ C * (x.length + 1))
    (fun _ b acc _ hacc => by
      refine ⟨hStepLen x acc hacc, ?_⟩
      obtain ⟨s, hs, hev⟩ := hStepEval x acc b hacc
      exact ⟨s, [], hs, hev⟩)
    x (initF x) 0 (by omega) (hInitLen x)
  have hFoldIter : ∀ (u a : Word), u.foldl (fun acc _ => stepFn acc) a = Nat.iterate stepFn u.length a := by
    intro u; induction u with
    | nil => intro a; rfl
    | cons _ us ih => intro a; simp only [List.foldl_cons, List.length_cons, ih, Function.iterate_succ_apply]
  rw [hFoldIter] at hevLoop
  have hqsLoop : qsLoop = [] := by
    have hStepOF : oracleFree pStep = true := by
      simp [pStep, simLoopStepProg, oracleFree, hofCode, hofArg, hofTbl, hofBud, hofPost,
        oracleFree_mapVars _ _ hofQ0, oracleFree_mapVars _ _ hofQ1, oracleFree_mapVars _ _ hofTbl]
    have hLoopOF : oracleFree (.loopBits (.var 0) pInit pStep) = true := by
      simp [oracleFree, hofInit, hStepOF]
    obtain ⟨sI, hEvI⟩ := hevInit x
    have hSI := evalProg_steps_le hEvI
    set F0 := 1 + polyBound cInit x.length + (x.length * (expBound eStep x.length + 1) + 1) + 10
    have h0 : evalProg emptyOracle (.loopBits (.var 0) pInit pStep) [x] F0 =
        some (Nat.iterate stepFn x.length (initF x), 1 + sI + sLoop + 1, qsLoop) := by
      obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le (show 2 ≤ F0 by omega)
      rw [hg, show 2 + g = (g + 1) + 1 by omega]
      simp only [evalProg, List.getD_cons_zero]
      rw [evalProg_fuel_mono (f₂ := g + 1 - 1) (by omega) hEvI]; dsimp only
      rw [evalLoop_fuel_mono (f₂ := g + 1 - 1 - sI) (by omega) hevLoop]; dsimp only
      simp [show 1 + sI + sLoop + 1 ≤ g + 1 + 1 by omega]
    exact evalProg_oracleFree_queries _ _ _ _ _ _ _ hLoopOF h0
  subst hqsLoop
  set finalAcc := Nat.iterate stepFn x.length (initF x)
  have hFinalLen : finalAcc.length ≤ C * (x.length + 1) := by
    have hIterLen : ∀ k, (Nat.iterate stepFn k (initF x)).length ≤ C * (x.length + 1) := by
      intro k; induction k with
      | zero => exact hInitLen x
      | succ k ih => simpa [Function.iterate_succ_apply'] using hStepLen x _ ih
    exact hIterLen x.length
  obtain ⟨sInit, hevInit'⟩ := hevInit x
  have hsInitB := evalProg_steps_le hevInit'
  have hEinit : polyBound cInit x.length ≤ expBound ePoly x.length :=
    hPolyLe cInit x.length x.length (by dsimp [cPoly]; omega) (by nlinarith)
  set finIn := pairWord x finalAcc
  have hFinInLen : finIn.length ≤ (2 * W + 10) * (x.length + 1) := by
    dsimp [finIn, W]; rw [pairWord_length]; nlinarith
  obtain ⟨sFin, hevFin'⟩ := hevFin finIn
  have hsFinB := evalProg_steps_le hevFin'
  have hEfin : polyBound cFin finIn.length ≤ expBound ePoly x.length :=
    hPolyLe cFin x.length finIn.length (by dsimp [cPoly]; omega) hFinInLen
  have hEpolyLeStep : expBound ePoly x.length ≤ expBound eStep x.length := by
    unfold expBound
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by dsimp [eStep]; omega))
  set FTot := expBound eTot x.length
  have hFTotBig : (x.length + 8) * (expBound eStep x.length + 1) + 4 * finIn.length + 32 ≤ FTot := by
    have hFinBound : 4 * finIn.length + 32 ≤ 4 * expBound eStep x.length := by
      have hfa : 4 * (2 * W + 10) * (x.length + 1) + 32 ≤ expBound eStep x.length := by
        have hwa : 4 * (2 * W + 10) + 32 ≤ 2 ^ (W + 12) := by
          have hpow : 8 * (W + 9) ≤ 2 ^ (W + 12) := by
            rw [show W + 12 = 3 + (W + 9) by omega, Nat.pow_add, show (2 ^ 3 : Nat) = 8 by decide]
            exact Nat.mul_le_mul_left 8 (Nat.le_of_lt Nat.lt_two_pow_self)
          omega
        have hnb : x.length + 1 ≤ 2 ^ (x.length + 1) := Nat.le_of_lt Nat.lt_two_pow_self
        have hm : 4 * (2 * W + 10) * (x.length + 1) + 32 ≤
            (4 * (2 * W + 10) + 32) * (x.length + 1) := by nlinarith
        refine le_trans hm (le_trans (Nat.mul_le_mul hwa hnb) ?_)
        rw [← Nat.pow_add]; unfold expBound
        refine Nat.pow_le_pow_right (by omega) ?_
        have : W + 12 + (x.length + 1) ≤ (W + 13) * (x.length + 1) := by nlinarith
        exact le_trans this (Nat.mul_le_mul_right _ (by dsimp [eStep]; omega))
      nlinarith
    have hEstepPos : 1 ≤ expBound eStep x.length := Nat.one_le_pow _ 2 (by omega)
    have hMainMul : (x.length + 12) * (expBound eStep x.length + 1) ≤ FTot := by
      have hA : x.length + 12 ≤ 2 ^ (5 * (x.length + 1)) := by
        have h2 : x.length + 12 ≤ 16 * 2 ^ (x.length + 1) := by
          have := Nat.le_of_lt (Nat.lt_two_pow_self (n := x.length + 1)); nlinarith
        have h3 : 16 * 2 ^ (x.length + 1) = 2 ^ (4 + (x.length + 1)) := by
          rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_add]
        have h4 : 2 ^ (4 + (x.length + 1)) ≤ 2 ^ (5 * (x.length + 1)) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hB : expBound eStep x.length + 1 ≤ 2 * expBound eStep x.length := by omega
      have hProd : 2 ^ (5 * (x.length + 1)) * (2 * expBound eStep x.length) ≤ FTot := by
        unfold FTot expBound
        rw [show 2 * 2 ^ (eStep * (x.length + 1)) = 2 ^ (1 + eStep * (x.length + 1)) by
              rw [Nat.pow_add, Nat.pow_one], ← Nat.pow_add]
        refine Nat.pow_le_pow_right (by omega) ?_
        dsimp [eTot]; nlinarith
      exact le_trans (Nat.mul_le_mul hA hB) hProd
    nlinarith
  have hMulExp : (x.length + 8) * (expBound eStep x.length + 1) =
      x.length * (expBound eStep x.length + 1) + 8 * expBound eStep x.length + 8 := by ring
  have hEvLoopProg : evalProg emptyOracle (.loopBits (.var 0) pInit pStep) [x] (FTot - 1) =
      some (finalAcc, 1 + sInit + sLoop + 1, []) := by
    obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le (show 2 ≤ FTot - 1 by omega)
    rw [hg, show 2 + g = (g + 1) + 1 by omega]
    simp only [evalProg, List.getD_cons_zero]
    rw [evalProg_fuel_mono (f₂ := g + 1 - 1) (by omega) hevInit']; dsimp only
    rw [evalLoop_fuel_mono (f₂ := g + 1 - 1 - sInit) (by omega) hevLoop]; dsimp only
    simp [show 1 + sInit + sLoop + 1 ≤ g + 1 + 1 by omega]
  set fTail := FTot - 1 - (1 + sInit + sLoop + 1)
  have hEvPairFin : evalProg emptyOracle (.binary .pairW (.var 1) (.var 0)) (finalAcc :: [x])
      (fTail - 1) = some (finIn, 1 + 1 + (2 * x.length + finalAcc.length) + 1, []) := by
    have hfl : finalAcc.length ≤ finIn.length := by dsimp [finIn]; rw [pairWord_length]; omega
    have hxl : x.length ≤ finIn.length := by dsimp [finIn]; rw [pairWord_length]; omega
    have h := evalProg_binary_of (O := emptyOracle) (op := .pairW) (env := finalAcc :: [x])
      (f := fTail - 1)
      (evalProg_var_of (i := 1) (by omega)) (evalProg_var_of (i := 0) (by omega))
      (by omega) (by simp [binOpCost]; omega)
    simpa [evalBinOp, binOpCost, finIn] using h
  have hEvFin' : evalProg emptyOracle pFin (finIn :: finalAcc :: [x])
      (fTail - 1 - (1 + 1 + (2 * x.length + finalAcc.length) + 1)) = some (finF finIn, sFin, []) := by
    have hfl : finalAcc.length ≤ finIn.length := by dsimp [finIn]; rw [pairWord_length]; omega
    have hxl : x.length ≤ finIn.length := by dsimp [finIn]; rw [pairWord_length]; omega
    have h1 := evalProg_fuel_mono
      (f₂ := fTail - 1 - (1 + 1 + (2 * x.length + finalAcc.length) + 1)) (by omega) hevFin'
    simpa [List.singleton_append] using
      (evalProg_closedAt _ emptyOracle pFin [finIn] (finalAcc :: [x]) hclFin).trans h1
  have hBody := evalProg_letE_of (by omega) (by
    have hfl : finalAcc.length ≤ finIn.length := by dsimp [finIn]; rw [pairWord_length]; omega
    have hxl : x.length ≤ finIn.length := by dsimp [finIn]; rw [pairWord_length]; omega
    omega) hEvPairFin hEvFin'
  have hTop := evalProg_letE_of (by omega) (by
    have hfl : finalAcc.length ≤ finIn.length := by dsimp [finIn]; rw [pairWord_length]; omega
    have hxl : x.length ≤ finIn.length := by dsimp [finIn]; rw [pairWord_length]; omega
    omega) hEvLoopProg hBody
  exact ⟨finF finIn, _, hTop, hDec x⟩

/-- Produces `List.replicate w.length false`. -/
def zerosOfLen (w : Word) : Word := List.replicate w.length false

/-- `zerosOfLen` is computable in `PolyFn`. -/
theorem polyFn_zerosOfLen : PolyFn zerosOfLen := by
  have hStep : PolyFn (fun w => false :: sndWord (sndWord w)) :=
    polyFn_of_eq (polyFn_unary (.consBit false) (polyFn_snd (polyFn_snd polyFn_id))) (fun _ => rfl)
  have hFold := polyFn_loopFold_idx
    (step := fun _ _ acc => false :: acc) (P := fun _ k acc => acc.length = k) (cA := 1)
    polyFn_id (polyFn_const []) hStep
    (fun _ => ⟨rfl, by simp⟩)
    (fun x k _ acc hk hacc => ⟨by simp [hacc], by have := le_polyBound_one x.length; simp [hacc]; omega⟩)
  have hEq : ∀ (u acc : Word), u.foldl (fun a _ => false :: a) acc = List.replicate u.length false ++ acc := by
    intro u; induction u with
    | nil => intro acc; simp
    | cons _ us ih =>
        intro acc; simp only [List.foldl_cons, List.length_cons, ih]
        rw [show false :: acc = [false] ++ acc from rfl, ← List.append_assoc, ← List.replicate_succ']
  exact polyFn_of_eq hFold (fun x => by simp [zerosOfLen, hEq])

/-- On an all-`false` cap `zerosOfLen x`, `pow2Capped` produces an all-`false` word of exact length
`min (2 ^ cur.length) (x.length + 1)`. -/
theorem pow2Capped_zerosOfLen (x cur : Word) :
    pow2Capped (zerosOfLen x) cur = List.replicate (min (2 ^ cur.length) (x.length + 1)) false := by
  unfold pow2Capped
  have hgen : ∀ (u : Word) (a : Nat), a ≤ x.length + 1 →
      u.foldl (fun acc _ => let dbl := acc ++ acc;
        if dbl.length ≤ (zerosOfLen x).length then dbl else false :: zerosOfLen x)
        (List.replicate a false) =
        List.replicate (min (a * 2 ^ u.length) (x.length + 1)) false := by
    intro u; induction u with
    | nil => intro a ha; simp [Nat.min_eq_left ha]
    | cons _ us ih =>
        intro a ha
        simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
        have hzl : (zerosOfLen x).length = x.length := by simp [zerosOfLen]
        by_cases hle : a + a ≤ x.length
        · have hcond : (List.replicate a false ++ List.replicate a false).length ≤ (zerosOfLen x).length := by
            simp [hzl, hle]
          simp only [hcond, ↓reduceIte]
          have happ : List.replicate a false ++ List.replicate a false = List.replicate (a + a) false := by
            rw [← List.replicate_add]
          rw [happ, ih (a + a) (by omega)]
          congr 1; congr 1; ring
        · have hcond : ¬(List.replicate a false ++ List.replicate a false).length ≤ (zerosOfLen x).length := by
            simp [hzl, hle]
          simp only [hcond, ↓reduceIte]
          have hcons : false :: zerosOfLen x = List.replicate (x.length + 1) false := by
            simp [zerosOfLen, List.replicate_succ]
          have hStep : List.foldl (fun acc _ => let dbl := acc ++ acc;
            if dbl.length ≤ (zerosOfLen x).length then dbl else false :: zerosOfLen x)
            (false :: zerosOfLen x) us =
            List.foldl (fun acc _ => let dbl := acc ++ acc;
              if dbl.length ≤ (zerosOfLen x).length then dbl else false :: zerosOfLen x)
              (List.replicate (x.length + 1) false) us := by rw [hcons]
          rw [hStep, ih (x.length + 1) (le_refl _)]
          congr 1
          have hpow : 1 ≤ 2 ^ us.length := Nat.one_le_pow _ 2 (by omega)
          have h1 : x.length + 1 ≤ (x.length + 1) * 2 ^ us.length := Nat.le_mul_of_pos_right _ (by omega)
          have h2 : x.length + 1 ≤ a * (2 ^ us.length * 2) := by nlinarith
          omega
  simpa using hgen cur 1 (by omega)

/-- Pads `w` on the right with `false` bits up to `target.length`. -/
def padZerosTo (w target : Word) : Word := w ++ List.replicate (target.length - w.length) false

/-- `padZerosTo (fstWord z) (sndWord z)` is computable in `PolyFn`. -/
theorem polyFn_padZerosTo : PolyFn (fun z => padZerosTo (fstWord z) (sndWord z)) := by
  have hTailStep : PolyFn (fun u => (sndWord (sndWord u)).tail) :=
    polyFn_of_eq (polyFn_unary .tailW (polyFn_snd (polyFn_snd polyFn_id))) (fun _ => rfl)
  have hDrop : PolyFn (fun z => (fstWord z).foldl (fun acc _ => acc.tail) (zerosOfLen (sndWord z))) := by
    refine polyFn_loopFold
      (step := fun _ _ acc => acc.tail) (P := fun z acc => acc.length ≤ (sndWord z).length) (cA := 1)
      (polyFn_fst polyFn_id) (polyFn_comp polyFn_zerosOfLen (polyFn_snd polyFn_id)) hTailStep
      (fun z => by
        have h1 := sndWord_length_le z; have h2 := le_polyBound_one z.length
        exact ⟨by simp [zerosOfLen], by simp [zerosOfLen]; omega⟩)
      (fun z _ acc hacc => by
        have h1 := sndWord_length_le z; have h2 := le_polyBound_one z.length
        exact ⟨by simp; omega, by simp; omega⟩)
  have hDropEq : ∀ (v : Word) (m : Nat),
      v.foldl (fun acc _ => acc.tail) (List.replicate m false) = List.replicate (m - v.length) false := by
    intro v; induction v with
    | nil => intro m; simp
    | cons _ vs ih =>
        intro m; simp only [List.foldl_cons, List.length_cons]
        cases m with
        | zero => simpa using ih 0
        | succ k => simpa [List.replicate_succ, Nat.sub_sub, Nat.add_comm] using ih k
  exact polyFn_of_eq (polyFn_append (polyFn_fst polyFn_id) hDrop)
    (fun z => by simp [padZerosTo, zerosOfLen, hDropEq])

/-- `tableOracle (fstWord z) (sndWord z)` is computable as a 1-bit `PolyFn`. -/
theorem polyFn_tableOracle_mem : PolyFn (fun z => [tableOracle (fstWord z) (sndWord z)]) := by
  have hPred : PolyFn (fun u => [!(sndWord u == sndWord (fstWord u))]) :=
    polyFn_of_eq (polyFn_notBool (polyFn_eqWord (polyFn_snd polyFn_id) (polyFn_snd (polyFn_fst polyFn_id))))
      (fun _ => rfl)
  have hAll := polyFn_wordList_all (pred := fun z u => !(u == sndWord z)) (polyFn_fst polyFn_id) hPred
  refine polyFn_of_eq (polyFn_notBool hAll) (fun z => ?_)
  simp [tableOracle, List.any_eq_not_all_not]

/-- Auxiliary bounded search returning the first stage index `k` with `bound ≤ tower k`. -/
def stageCountAux (bound : Nat) : Nat → Nat → Nat
  | 0, k => k
  | fuel + 1, k => if tower k < bound then stageCountAux bound fuel (k + 1) else k

/-- Number of tower stages strictly below `bound`: the unique `m` such that `tower j < bound`
for all `j < m` and `bound ≤ tower m`. -/
def stageCount (bound : Nat) : Nat := stageCountAux bound bound 0

private theorem stageCountAux_spec (bound : Nat) :
    ∀ (fuel k : Nat), bound ≤ k + fuel + 4 →
      let m := stageCountAux bound fuel k
      k ≤ m ∧ m ≤ k + fuel ∧ (∀ j, k ≤ j → j < m → tower j < bound) ∧ bound ≤ tower m := by
  intro fuel
  induction fuel with
  | zero =>
      intro k hle
      have ht := tower_ge_add k
      simp only [stageCountAux]
      exact ⟨le_refl k, le_refl k, fun j hj1 hj2 => by omega, by omega⟩
  | succ f ih =>
      intro k hle
      unfold stageCountAux
      split_ifs with hlt
      · obtain ⟨hm1, hm2, hm3, hm4⟩ := ih (k + 1) (by omega)
        refine ⟨by omega, by omega, fun j hj1 hj2 => ?_, hm4⟩
        by_cases hjk : j = k
        · subst hjk; exact hlt
        · exact hm3 j (by omega) hj2
      · exact ⟨le_refl k, by omega, fun j hj1 hj2 => by omega, by omega⟩

/-- `stageCount bound` satisfies `tower j < bound` for all `j < stageCount bound` and
`bound ≤ tower (stageCount bound)`. -/
theorem stageCount_spec (bound : Nat) :
    (∀ j < stageCount bound, tower j < bound) ∧ bound ≤ tower (stageCount bound) := by
  have h := stageCountAux_spec bound bound 0 (by omega)
  exact ⟨fun j hj => h.2.2.1 j (Nat.zero_le j) hj, h.2.2.2⟩

/-- Whenever `bound ≤ n + 1`, the number of tower stages strictly below `bound` satisfies
`stageCount bound ≤ n`. -/
theorem stageCount_le_of_le_succ {bound n : Nat} (hb : bound ≤ n + 1) :
    stageCount bound ≤ n := by
  by_contra hgt
  have hlt : n < stageCount bound := by omega
  have h1 := (stageCount_spec bound).1 n hlt
  have h2 := tower_ge_add n
  omega

/-- Generic `Nat.iterate` invariant for tower-staged loops: if `stepFn` advances `stateAt k` to
`stateAt (k + 1)` whenever `k < stageCount bound` and fixes `stateAt (stageCount bound)`, then
`n ≥ stageCount bound` iterations starting from `stateAt 0` terminate at `stateAt (stageCount bound)`. -/
theorem iterate_tower_stage {α : Type} {stepFn : α → α} {stateAt : Nat → α} {bound : Nat}
    (hAdv : ∀ k < stageCount bound, stepFn (stateAt k) = stateAt (k + 1))
    (hFix : stepFn (stateAt (stageCount bound)) = stateAt (stageCount bound)) :
    ∀ t : Nat, Nat.iterate stepFn t (stateAt 0) = stateAt (min t (stageCount bound)) := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Function.iterate_succ_apply', ih]
      by_cases hlt : t < stageCount bound
      · rw [Nat.min_eq_left (Nat.le_of_lt hlt), Nat.min_eq_left (by omega : t + 1 ≤ stageCount bound)]
        exact hAdv t hlt
      · rw [Nat.min_eq_right (by omega : stageCount bound ≤ t),
            Nat.min_eq_right (by omega : stageCount bound ≤ t + 1)]
        exact hFix

/-! ### Diagonalization 1: `diagLeftCut ∈ InE`, `IsPSelective diagLeftCut`, `¬ InP diagLeftCut` -/

/-- Recursive prefix construction of the diagonal real `diagAlpha`: `diagCutBits k` has exact
length `tower k` and places the diagonalizing bit against program `decodeProg (fstWord (natToWord k))`
at coordinate `tower k`. -/
def diagCutBits : Nat → Word
  | 0 => List.replicate 4 false
  | k + 1 =>
      let prev := diagCutBits k
      let code := fstWord (natToWord k)
      let b := match evalProg emptyOracle (decodeProg code) [prev ++ [true]] (2 ^ (tower k / 2)) with
        | some (out, _, _) => !wordToBool out
        | none => true
      prev ++ [b] ++ List.replicate (tower (k + 1) - (tower k + 1)) false

/-- Exact length `(diagCutBits k).length = tower k`. -/
theorem diagCutBits_length : ∀ k : Nat, (diagCutBits k).length = tower k
  | 0 => rfl
  | k + 1 => by
      have ih := diagCutBits_length k
      have hlt := tower_strictMono k
      simp only [diagCutBits, List.length_append, List.length_singleton, List.length_replicate, ih]
      omega

/-- Prefix consistency: `(diagCutBits (k + 1)).take (tower k) = diagCutBits k`. -/
theorem diagCutBits_take_succ (k : Nat) : (diagCutBits (k + 1)).take (tower k) = diagCutBits k := by
  simp only [diagCutBits, List.append_assoc, List.take_append_of_le_length
    (by rw [diagCutBits_length] : tower k ≤ (diagCutBits k).length),
    List.take_of_length_le (by rw [diagCutBits_length] : (diagCutBits k).length ≤ tower k)]

/-- Prefix consistency across arbitrary stages `k ≤ m`. -/
theorem diagCutBits_take_le {k m : Nat} (hkm : k ≤ m) :
    (diagCutBits m).take (tower k) = diagCutBits k := by
  induction m with
  | zero =>
      have hk : k = 0 := by omega
      subst hk; simp [diagCutBits, tower]
  | succ m ih =>
      by_cases h : k = m + 1
      · subst h; exact List.take_of_length_le (by rw [diagCutBits_length])
      · have hle : k ≤ m := by omega
        have ht : tower k ≤ tower m := by
          rcases Nat.eq_or_lt_of_le hle with rfl | hlt
          · exact le_refl _
          · exact Nat.le_of_lt (tower_lt_of_lt hlt)
        rw [← ih hle, ← diagCutBits_take_succ m, List.take_take, Nat.min_eq_left ht]

/-- Diagonal infinite bit sequence `diagAlpha : Nat → Bool` extracted from `diagCutBits`. -/
def diagAlpha (i : Nat) : Bool := (diagCutBits (i + 1)).getD i false

/-- For every stage `k` and index `i < tower k`, `diagAlpha i = (diagCutBits k).getD i false`. -/
theorem diagAlpha_eq_getD {k i : Nat} (hi : i < tower k) :
    diagAlpha i = (diagCutBits k).getD i false := by
  have hi_le : i < tower (i + 1) := by have := tower_ge_add (i + 1); omega
  unfold diagAlpha
  rcases le_total (i + 1) k with hle | hle
  · have htake := diagCutBits_take_le hle
    have h1 : (diagCutBits (i + 1)).getD i false =
        ((diagCutBits k).take (tower (i + 1))).getD i false := by rw [htake]
    rw [h1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi_le]
  · have htake := diagCutBits_take_le hle
    have h1 : (diagCutBits k).getD i false =
        ((diagCutBits (i + 1)).take (tower k)).getD i false := by rw [htake]
    rw [h1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]

/-- Every `m`-bit prefix of `diagAlpha` with `m ≤ tower k` equals `(diagCutBits k).take m`. -/
theorem prefixFrom_diagAlpha_eq_take {k m : Nat} (hm : m ≤ tower k) :
    prefixFrom diagAlpha 0 m = (diagCutBits k).take m := by
  induction m with
  | zero => simp [prefixFrom]
  | succ m ih =>
      rw [prefixFrom_succ_append, ih (by omega), Nat.zero_add, diagAlpha_eq_getD (k := k) (by omega)]
      have hlen : m < (diagCutBits k).length := by rw [diagCutBits_length]; omega
      rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]; rfl

/-- Exact diagonalization bit at coordinate `tower k`. -/
theorem diagAlpha_at_tower (k : Nat) :
    diagAlpha (tower k) =
      match evalProg emptyOracle (decodeProg (fstWord (natToWord k)))
          [diagCutBits k ++ [true]] (2 ^ (tower k / 2)) with
      | some (out, _, _) => !wordToBool out
      | none => true := by
  rw [diagAlpha_eq_getD (k := k + 1) (tower_strictMono k)]
  simp only [diagCutBits, List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by rw [diagCutBits_length]), diagCutBits_length, Nat.sub_self]
  rfl

/-- Concrete `P`-selective diagonal language in `E \ P`. -/
def diagLeftCut : Lang := leftCut diagAlpha

/-- `diagLeftCut` is `P`-selective (via the `minLex` selector of `leftCut`). -/
theorem diagLeftCut_isPSelective : IsPSelective diagLeftCut :=
  isPSelective_leftCut diagAlpha

/-- `diagLeftCut` does not belong to `P`. -/
theorem diagLeftCut_not_inP : ¬ InP diagLeftCut := by
  rintro ⟨f, ⟨p, c, hof, hcl, hev⟩, hdec⟩
  obtain ⟨k, hcode, hdom⟩ := exists_stage_for_prog p c
  set w := diagCutBits k ++ [true]
  have hwLen : w.length = tower k + 1 := by simp [w, diagCutBits_length]
  obtain ⟨s, hs⟩ := hev w
  have hfuel : polyBound c w.length ≤ 2 ^ (tower k / 2) := by
    have h1 : polyBound c w.length ≤ polyBound c (tower k + 2) :=
      polyBound_mono_n c (by omega)
    omega
  have hev' := evalProg_fuel_mono hfuel hs
  have hbit := diagAlpha_at_tower k
  rw [hcode, decodeProg_encodeProg, hev'] at hbit
  have hprobe : diagLeftCut w = diagAlpha (tower k) := by
    have hpref : diagCutBits k = prefixFrom diagAlpha 0 (tower k) := by
      rw [prefixFrom_diagAlpha_eq_take (k := k) (le_refl _)]
      exact (List.take_of_length_le (by rw [diagCutBits_length])).symm
    dsimp [diagLeftCut, w]; rw [hpref]; exact leftCut_probe diagAlpha (tower k)
  have hcontr := hdec w
  rw [hprobe, hbit] at hcontr
  cases hfb : wordToBool (f w) <;> simp [hfb] at hcontr

/-- `diagLeftCut` belongs to `E = DTIME(2^{O(n)})`. -/
theorem diagLeftCut_inE : InE diagLeftCut := by
  let initF : Word → Word := fun x =>
    pairWord (List.replicate 4 false)
      (pairWord [] (if x.length ≤ 4 then zerosOfLen x else List.replicate 4 false))
  let codeF : Word → Word := fun w => fstWord (fstWord (sndWord (sndWord w)))
  let argF : Word → Word := fun w => sndWord (sndWord (sndWord w)) ++ [true]
  let tblF : Word → Word := fun _ => []
  let budF : Word → Word := fun w =>
    let x := fstWord w; let cur := fstWord (sndWord w)
    if (false :: cur).length ≤ x.length then succWord (halfWord cur) else []
  let okCond : Word → Bool := fun w =>
    let x := fstWord w; let acc := sndWord w
    let cur := fstWord acc; let kW := fstWord (sndWord acc); let pref := sndWord (sndWord acc)
    decide ((false :: cur).length ≤ x.length) &&
      decide (kW.length ≤ x.length) && decide (pref.length ≤ x.length)
  let postFG : Word → Word := fun u =>
    let w := fstWord u; let sum := sndWord u
    let x := fstWord w; let acc := sndWord w
    let cur := fstWord acc; let kW := fstWord (sndWord acc); let pref := sndWord (sndWord acc)
    if okCond w then
      let b := !(wordToBool sum && wordToBool sum.tail)
      let nextLen := pow2Capped (zerosOfLen x) cur
      let target := if nextLen.length ≤ x.length then nextLen else zerosOfLen x
      pairWord nextLen (pairWord (succWord kW) (padZerosTo (pref ++ [b]) target))
    else acc
  let finF : Word → Word := fun w => [lexLe (fstWord w) (sndWord (sndWord (sndWord w)))]
  have hInit : PolyFn initF := by
    refine polyFn_pair (polyFn_const (List.replicate 4 false))
      (polyFn_pair (polyFn_const []) ?_)
    have h := polyFn_ite (polyFn_lenLe polyFn_id (polyFn_const (List.replicate 4 false)))
      polyFn_zerosOfLen (polyFn_const (List.replicate 4 false))
    exact polyFn_of_eq h (fun _ => by simp)
  have hCode : PolyFn codeF := polyFn_fst (polyFn_fst (polyFn_snd (polyFn_snd polyFn_id)))
  have hArg : PolyFn argF :=
    polyFn_append (polyFn_snd (polyFn_snd (polyFn_snd polyFn_id))) (polyFn_const [true])
  have hTbl : PolyFn tblF := polyFn_const []
  have hBud : PolyFn budF := by
    have hX := polyFn_fst polyFn_id
    have hCur := polyFn_fst (polyFn_snd polyFn_id)
    have hFCur : PolyFn (fun w => false :: fstWord (sndWord w)) :=
      polyFn_of_eq (polyFn_unary (.consBit false) hCur) (fun _ => rfl)
    have h := polyFn_ite (polyFn_lenLe hFCur hX)
      (polyFn_unary .succW (polyFn_comp polyFn_halfWord hCur)) (polyFn_const [])
    exact polyFn_of_eq h (fun _ => by simp [budF, evalUnaryOp])
  have hOk : PolyFn (fun u => [okCond (fstWord u)]) := by
    have hW := polyFn_fst polyFn_id
    have hX := polyFn_fst hW; have hAcc := polyFn_snd hW
    have hCur := polyFn_fst hAcc; have hKW := polyFn_fst (polyFn_snd hAcc)
    have hPref := polyFn_snd (polyFn_snd hAcc)
    have hFCur : PolyFn (fun u => false :: fstWord (sndWord (fstWord u))) :=
      polyFn_of_eq (polyFn_unary (.consBit false) hCur) (fun _ => rfl)
    exact polyFn_of_eq (polyFn_andBool (polyFn_andBool (polyFn_lenLe hFCur hX) (polyFn_lenLe hKW hX))
      (polyFn_lenLe hPref hX)) (fun _ => by simp [okCond])
  have hPostG : PolyFn postFG := by
    have hW := polyFn_fst polyFn_id; have hSum := polyFn_snd polyFn_id
    have hX := polyFn_fst hW; have hAcc := polyFn_snd hW
    have hCur := polyFn_fst hAcc; have hKW := polyFn_fst (polyFn_snd hAcc)
    have hPref := polyFn_snd (polyFn_snd hAcc)
    have hSumTail := polyFn_of_eq (polyFn_unary .tailW hSum) (fun _ => rfl)
    have hBit := polyFn_notBool (polyFn_andBool (polyFn_toBoolWord hSum) (polyFn_toBoolWord hSumTail))
    have hNextLen := polyFn_comp polyFn_pow2Capped (polyFn_pair (polyFn_comp polyFn_zerosOfLen hX) hCur)
    have hTarget := polyFn_ite (polyFn_lenLe hNextLen hX) hNextLen (polyFn_comp polyFn_zerosOfLen hX)
    have hNewPref := polyFn_comp polyFn_padZerosTo (polyFn_pair (polyFn_append hPref hBit) hTarget)
    have hBr := polyFn_pair hNextLen (polyFn_pair (polyFn_unary .succW hKW) hNewPref)
    exact polyFn_of_eq (polyFn_ite hOk hBr hAcc) (fun _ => by simp [postFG, evalUnaryOp])
  have hFin : PolyFn finF :=
    polyFn_lexLe (polyFn_fst polyFn_id) (polyFn_snd (polyFn_snd (polyFn_snd polyFn_id)))
  refine inE_of_simLoop (C := 16) (initF := initF) (codeF := codeF) (argF := argF)
    (tblF := tblF) (budF := budF) (q0F := fun _ => []) (q1F := fun _ => [])
    (postF := postFG) (finF := finF)
    hInit hCode hArg hTbl hBud (polyFn_const []) (polyFn_const []) hPostG hFin ?_ ?_ ?_ ?_
  · intro x; dsimp [initF]; split_ifs <;> simp [pairWord_length, zerosOfLen] <;> omega
  · intro x acc _
    dsimp [budF]; simp only [fstWord_pairWord, sndWord_pairWord]; split_ifs with hlt
    · have hlt' : (fstWord acc).length < x.length := by omega
      have h1 : wordToNat (succWord (halfWord (fstWord acc))) = 2 ^ ((fstWord acc).length / 2) := by
        simpa [halfWord] using wordToNat_succ_replicate_false ((fstWord acc).length / 2)
      rw [h1]; exact Nat.pow_le_pow_right (by omega) (by omega)
    · simp [wordToNat]
  · intro x acc hacc
    set w := pairWord x acc
    set sW := simSummary (codeF w) (argF w) (tblF w) (budF w) [] []
    change (postFG (pairWord w sW)).length ≤ 16 * (x.length + 1)
    dsimp only [postFG, okCond, w]; simp only [fstWord_pairWord, sndWord_pairWord]
    by_cases hok : (decide ((false :: fstWord acc).length ≤ x.length) &&
        decide ((fstWord (sndWord acc)).length ≤ x.length) &&
        decide ((sndWord (sndWord acc)).length ≤ x.length)) = true
    · simp only [hok, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_cons] at hok
      have hnl : (pow2Capped (zerosOfLen x) (fstWord acc)).length ≤ x.length + 1 := by
        rw [pow2Capped_length, show (zerosOfLen x).length = x.length by simp [zerosOfLen]]; omega
      have hsk : (succWord (fstWord (sndWord acc))).length ≤ x.length + 1 := by
        have := succWord_length_le (fstWord (sndWord acc)); omega
      have htl : (if (pow2Capped (zerosOfLen x) (fstWord acc)).length ≤ x.length
          then pow2Capped (zerosOfLen x) (fstWord acc) else zerosOfLen x).length ≤ x.length := by
        split_ifs with hlt
        · exact hlt
        · simp [zerosOfLen]
      have hpl : (padZerosTo (sndWord (sndWord acc) ++
          [!(wordToBool sW && wordToBool sW.tail)])
          (if (pow2Capped (zerosOfLen x) (fstWord acc)).length ≤ x.length
            then pow2Capped (zerosOfLen x) (fstWord acc) else zerosOfLen x)).length ≤ x.length + 1 := by
        simp only [padZerosTo, List.length_append, List.length_singleton, List.length_replicate]; omega
      simp only [pairWord_length]; omega
    · simp only [hok, Bool.false_eq_true, ↓reduceIte]
      exact hacc
  · intro x
    let stepFn : Word → Word := fun acc =>
      let w := pairWord x acc
      postFG (pairWord w (simSummary (codeF w) (argF w) (tblF w) (budF w) [] []))
    let stateAt : Nat → Word
      | 0 => initF x
      | k + 1 =>
          pairWord (List.replicate (min (tower (k + 1)) (x.length + 1)) false)
            (pairWord (natToWord (k + 1)) ((diagCutBits (k + 1)).take (min (tower (k + 1)) x.length)))
    have hStateLt : ∀ k < stageCount x.length,
        stateAt k = pairWord (List.replicate (tower k) false) (pairWord (natToWord k) (diagCutBits k)) := by
      intro k hk
      have htk : tower k < x.length := (stageCount_spec x.length).1 k hk
      cases k with
      | zero =>
          have hgt : ¬x.length ≤ 4 := by have : tower 0 = 4 := rfl; omega
          simp [stateAt, initF, hgt, diagCutBits, tower, natToWord]
      | succ k' =>
          have h1 : min (tower (k' + 1)) (x.length + 1) = tower (k' + 1) := by omega
          have h2 : min (tower (k' + 1)) x.length = tower (k' + 1) := by omega
          simp only [stateAt, h1, h2]
          rw [List.take_of_length_le (by rw [diagCutBits_length])]
    have hAdv : ∀ k < stageCount x.length, stepFn (stateAt k) = stateAt (k + 1) := by
      intro k hk
      have htk : tower k < x.length := (stageCount_spec x.length).1 k hk
      rw [hStateLt k hk]
      have hkLen : (natToWord k).length ≤ x.length := by
        have h1 := word_length_le_wordToNat (natToWord k)
        rw [wordToNat_natToWord] at h1
        have h2 := tower_ge_add k; omega
      have hok : okCond (pairWord x (pairWord (List.replicate (tower k) false)
          (pairWord (natToWord k) (diagCutBits k)))) = true := by
        simp [okCond, diagCutBits_length, hkLen, show tower k + 1 ≤ x.length by omega,
          show tower k ≤ x.length by omega]
      have hbudEq : budF (pairWord x (pairWord (List.replicate (tower k) false)
          (pairWord (natToWord k) (diagCutBits k)))) = succWord (halfWord (List.replicate (tower k) false)) := by
        simp [budF, show tower k + 1 ≤ x.length by omega]
      have hbudNat : wordToNat (succWord (halfWord (List.replicate (tower k) false))) = 2 ^ (tower k / 2) := by
        simpa [halfWord] using wordToNat_succ_replicate_false (tower k / 2)
      have hnextLen : pow2Capped (zerosOfLen x) (List.replicate (tower k) false) =
          List.replicate (min (tower (k + 1)) (x.length + 1)) false := by
        rw [pow2Capped_zerosOfLen, List.length_replicate]; rfl
      set sW := simSummary (fstWord (natToWord k)) (diagCutBits k ++ [true]) []
          (succWord (halfWord (List.replicate (tower k) false))) [] []
      have hbitEq : (!(wordToBool sW && wordToBool sW.tail)) =
          match evalProg emptyOracle (decodeProg (fstWord (natToWord k)))
              [diagCutBits k ++ [true]] (2 ^ (tower k / 2)) with
          | some (out, _, _) => !wordToBool out
          | none => true := by
        dsimp only [sW, simSummary]; rw [hbudNat, tableOracle_nil]
        cases evalProg emptyOracle (decodeProg (fstWord (natToWord k)))
            [diagCutBits k ++ [true]] (2 ^ (tower k / 2)) with
        | none => rfl
        | some r => rcases r with ⟨out, _, _⟩; cases out with | nil => rfl | cons b _ => cases b <;> rfl
      have hpadEq : padZerosTo (diagCutBits k ++ [!(wordToBool sW && wordToBool sW.tail)])
          (if (List.replicate (min (tower (k + 1)) (x.length + 1)) false).length ≤ x.length
            then List.replicate (min (tower (k + 1)) (x.length + 1)) false else zerosOfLen x) =
          (diagCutBits (k + 1)).take (min (tower (k + 1)) x.length) := by
        rw [hbitEq]
        set b := match evalProg emptyOracle (decodeProg (fstWord (natToWord k)))
            [diagCutBits k ++ [true]] (2 ^ (tower k / 2)) with
          | some (out, _, _) => !wordToBool out
          | none => true
        have htLen : (if (List.replicate (min (tower (k + 1)) (x.length + 1)) false).length ≤ x.length
            then List.replicate (min (tower (k + 1)) (x.length + 1)) false else zerosOfLen x).length =
            min (tower (k + 1)) x.length := by
          split_ifs with hlt <;> simp [zerosOfLen] at hlt ⊢ <;> omega
        unfold padZerosTo; rw [htLen]
        have hlt := tower_strictMono k
        have hle1 : tower k + 1 ≤ min (tower (k + 1)) x.length := by omega
        have hRHS : (diagCutBits (k + 1)).take (min (tower (k + 1)) x.length) =
            (diagCutBits k ++ [b]) ++
              List.replicate (min (tower (k + 1)) x.length - (tower k + 1)) false := by
          change ((diagCutBits k ++ [b]) ++
              List.replicate (tower (k + 1) - (tower k + 1)) false).take
              (min (tower (k + 1)) x.length) = _
          rw [List.take_append, List.take_of_length_le (by simp [diagCutBits_length]; omega),
            List.take_replicate, List.length_append, diagCutBits_length, List.length_singleton,
            Nat.min_eq_left (by omega)]
        rw [hRHS, List.length_append, diagCutBits_length, List.length_singleton]
      dsimp only [stepFn, postFG, codeF, argF, tblF]
      simp only [fstWord_pairWord, sndWord_pairWord, hok, ↓reduceIte, hbudEq, hnextLen,
        ← natToWord_succ]
      change pairWord (List.replicate (min (tower (k + 1)) (x.length + 1)) false)
          (pairWord (natToWord (k + 1)) (padZerosTo (diagCutBits k ++ [!(wordToBool sW && wordToBool sW.tail)]) _)) =
        stateAt (k + 1)
      rw [hpadEq]
    have hFix : stepFn (stateAt (stageCount x.length)) = stateAt (stageCount x.length) := by
      have hge := (stageCount_spec x.length).2
      have hokF : okCond (pairWord x (stateAt (stageCount x.length))) = false := by
        cases hsc : stageCount x.length with
        | zero =>
            rw [hsc] at hge; have : tower 0 = 4 := rfl
            simp [stateAt, initF, okCond, show ¬4 + 1 ≤ x.length by omega]
        | succ k' =>
            rw [hsc] at hge
            simp [stateAt, okCond, show ¬min (tower (k' + 1)) (x.length + 1) + 1 ≤ x.length by omega]
      dsimp only [stepFn, postFG]; simp [hokF]
    have hIter := iterate_tower_stage hAdv hFix x.length
    have hMin : min x.length (stageCount x.length) = stageCount x.length :=
      Nat.min_eq_right (stageCount_le_of_le_succ (by omega))
    change wordToBool (finF (pairWord x (Nat.iterate stepFn x.length (stateAt 0)))) = diagLeftCut x
    rw [hIter, hMin]
    have hPrefFinal : sndWord (sndWord (stateAt (stageCount x.length))) =
        prefixFrom diagAlpha 0 x.length := by
      have hge := (stageCount_spec x.length).2
      rw [prefixFrom_diagAlpha_eq_take (k := stageCount x.length) hge]
      cases hsc : stageCount x.length with
      | zero =>
          rw [hsc] at hge; have hx4 : x.length ≤ 4 := hge
          simp only [stateAt, initF, hx4, ↓reduceIte, sndWord_pairWord, zerosOfLen, diagCutBits,
            List.take_replicate, Nat.min_eq_left hx4]
      | succ k' =>
          rw [hsc] at hge
          simp [stateAt, Nat.min_eq_right hge]
    simp [finF, hPrefFinal, diagLeftCut, leftCut]

/-- Unconditional `E`-level separation: `diagLeftCutᶜ ≤_T^p diagLeftCut`, yet neither
`diagLeftCutᶜ ≤_{pos-formula}^p diagLeftCut` nor `diagLeftCutᶜ ≤_m^p diagLeftCut` holds. -/
theorem diagLeftCut_separates_posFormula_from_turing :
    PolyTuringRed (compLang diagLeftCut) diagLeftCut ∧
    ¬ PolyPosFormulaRed (compLang diagLeftCut) diagLeftCut ∧
    ¬ PolyManyOneRed (compLang diagLeftCut) diagLeftCut := by
  refine ⟨compLang_polyTuringRed_self diagLeftCut, ?_, ?_⟩
  · intro hPosF
    have hM := (sel82_pos_formula_pselective_to_m diagLeftCut_isPSelective).mp hPosF
    exact diagLeftCut_not_inP (sel82_pselective_self_compl_m_imp_inP diagLeftCut_isPSelective hM)
  · intro hM
    exact diagLeftCut_not_inP (sel82_pselective_self_compl_m_imp_inP diagLeftCut_isPSelective hM)


end PNP.Sel82
