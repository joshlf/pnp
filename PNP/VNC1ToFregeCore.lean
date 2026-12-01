/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SecondOrderBoundedArithCalculi
import PNP.SecondOrderBoundedArithWitnessingV1
import PNP.FregeTreeAndDepthCore
import PNP.FregeTreeAndLogDepthEquiv

/-!
# Cook–Nguyen `VNC¹` to `NC¹`-Frege (`DAGFrege`) Core: Balanced Translation & `BFV`

This module constructs the balanced logarithmic-depth propositional infrastructure for the
Cook–Nguyen (2010, Chapter IX §4) translation from `VNC¹ = V⁰ + BFV` (`SecondOrderProof .vnc1`)
into polynomial-size, `O(log n)`-depth `NC¹`-Frege (`DAGFregeProof` over `BForm`):

1. **Additive-Size, Depth-Tracked `DAGFrege` Combinators (`Section 1`):**
   - `dagMP`, `dagAx`, `dagOfTree`, `dagId`, `dagWeaken`, `dagSyl`, `dagAndI`, `dagAndIUnder`,
     `dagOrE`, `dagCaseSplit`, `dagContra`, `dagIffIntro`, `dagIffRefl`, `dagIffSymm`,
     `dagIffTrans`, `dagCongNeg`, `dagCongAnd`, `dagCongOr`, `dagCongImp`, `dagCongIff`,
     `dagIteTrue`, `dagIteFalse`, and `dagIffOfCases`.
   - Split-in-half balanced conjunction `bBigAnd` alongside `balOr` (from
     `PNP.FregeTreeAndLogDepthEquiv`), with logarithmic-depth introduction, projection,
     elimination, congruence, and full structural sequent rule `dagStruct` on
     `bSeqForm Γ Δ := .imp (bBigAnd Γ) (balOr Δ)`.
2. **Multi-String Logarithmic-Depth `BForm` Translation (`Section 2`):**
   - `bformTranslate ρ E φ : BForm` translates bounded quantifiers via `bBigAnd` and `balOr`,
     achieving exact semantic agreement (`bEval_bformTranslate_eq_satSigmaB0`), logarithmic depth
     `D + c * log₂(B) + d` (`bDepth_bformTranslate_le`), and polynomial size `B ^ e * S`
     (`bSize_bformTranslate_le`).
   - Syntactic substitution/renaming laws (`bformTranslate_substNum`, `bformTranslate_renameStr`,
     `bformTranslate_updateStr_unused`), propositional environment congruence
     (`bform_env_congr`), and `Σ^B_0`-definable string substitution (`bformStrOfDef`,
     `bform_substStr_imp`).
3. **Balanced `O(log n)`-Depth `BFV` Witness & `DAGFrege` Derivation (`Section 3`):**
   - Unfolds any `BFVSpec` over `H = Nat.log2 a + 1` tree levels into balanced `BForm` bit trees
     (`bformBFVNode`, `bformCompileBFV`), and proves `dag_derives_bfvForm`: `DAGFrege` derives
     `⟦bfvForm spec Y⟧_{ρ, E[Y ↦ bformCompileBFV]}` in polynomial size and `O(log B)` depth!
-/

namespace PNP.VNC1ToFregeTranslation

open PNP.PigeonholeTreeResolution hiding Word
open PNP.SecondOrderBoundedArith
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth

/-! ## Section 1: Additive-Size, Depth-Tracked `DAGFrege` Combinators -/

private theorem le_maxL {x a b : Nat} (h : x ≤ a) : x ≤ max a b :=
  Nat.le_trans h (Nat.le_max_left a b)

private theorem le_maxR {x a b : Nat} (h : x ≤ b) : x ≤ max a b :=
  Nat.le_trans h (Nat.le_max_right a b)

private theorem add_le_maxL {a b c d : Nat} (h : max a b + c ≤ d) : a + c ≤ d :=
  Nat.le_trans (Nat.add_le_add_right (Nat.le_max_left a b) c) h

private theorem add_le_maxR {a b c d : Nat} (h : max a b + c ≤ d) : b + c ≤ d :=
  Nat.le_trans (Nat.add_le_add_right (Nat.le_max_right a b) c) h

private theorem le_add3_1 {a b c : Nat} : a ≤ a + b + c :=
  Nat.le_trans (Nat.le_add_right a b) (Nat.le_add_right _ c)

private theorem le_add3_2 {a b c : Nat} : b ≤ a + b + c :=
  Nat.le_trans (Nat.le_add_left b a) (Nat.le_add_right _ c)

private theorem le_add3_3 {a b c : Nat} : c ≤ a + b + c :=
  Nat.le_add_left c (a + b)

private theorem le_add4_1 {a b c d : Nat} : a ≤ a + b + c + d :=
  Nat.le_trans le_add3_1 (Nat.le_add_right _ d)

private theorem le_add4_2 {a b c d : Nat} : b ≤ a + b + c + d :=
  Nat.le_trans le_add3_2 (Nat.le_add_right _ d)

private theorem le_add4_3 {a b c d : Nat} : c ≤ a + b + c + d :=
  Nat.le_trans le_add3_3 (Nat.le_add_right _ d)

private theorem le_add4_4 {a b c d : Nat} : d ≤ a + b + c + d :=
  Nat.le_add_left d (a + b + c)

private theorem max3_le_iff {a b c d : Nat} (ha : a ≤ d) (hb : b ≤ d) (hc : c ≤ d) :
    max a (max b c) ≤ d :=
  Nat.max_le.mpr ⟨ha, Nat.max_le.mpr ⟨hb, hc⟩⟩

private theorem add_max_le {a b c d : Nat} (h1 : a + c ≤ d) (h2 : b + c ≤ d) :
    max a b + c ≤ d := by omega

private theorem half_lt_self {n : Nat} (h : 2 ≤ n) : n / 2 < n :=
  Nat.div_lt_self (Nat.lt_of_lt_of_le Nat.zero_lt_two h) (Nat.le_refl 2)

private theorem one_le_half {n : Nat} (h : 2 ≤ n) : 1 ≤ n / 2 :=
  Nat.div_pos h Nat.zero_lt_two

private theorem one_le_sub_half {n : Nat} (h : 2 ≤ n) : 1 ≤ n - n / 2 :=
  Nat.sub_pos_of_lt (half_lt_self h)

private theorem half_le_pow {n k : Nat} (h : n ≤ 2 ^ (k + 1)) : n / 2 ≤ 2 ^ k := by
  rw [Nat.pow_succ, Nat.mul_comm] at h; exact Nat.div_le_of_le_mul h

private theorem sub_half_le_pow {n k : Nat} (h : n ≤ 2 ^ (k + 1)) : n - n / 2 ≤ 2 ^ k := by
  rw [Nat.pow_succ] at h; omega

private theorem len_le_pow_succ_log2 {l : List BForm} (hne : l.length ≠ 0) :
    l.length ≤ 2 ^ (Nat.log2 l.length + 1) :=
  Nat.le_of_lt ((Nat.log2_lt hne).mp (Nat.lt_succ_self _))

private theorem list_half_ne_nil {α : Type} (a b : α) (rest : List α) :
    (a :: b :: rest).take ((a :: b :: rest).length / 2) ≠ [] ∧
    (a :: b :: rest).drop ((a :: b :: rest).length / 2) ≠ [] := by
  let l := a :: b :: rest
  have h2 : 2 ≤ l.length := Nat.le_add_left 2 rest.length
  constructor <;> intro he <;> have hlen := congrArg List.length he
  · rw [List.length_take, Nat.min_eq_left (Nat.div_le_self _ _)] at hlen
    exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_half h2)) (Nat.le_of_eq hlen)
  · rw [List.length_drop] at hlen
    exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_sub_half h2)) (Nat.le_of_eq hlen)

/-- Exact total AST node count across a list of `BForm` formulas. -/
def bSumSize : List BForm → Nat
  | [] => 0
  | φ :: l => φ.bSize + bSumSize l

/-- Exact maximum connective depth across a list of `BForm` formulas (`0` on `[]`). -/
def bMaxDepth : List BForm → Nat
  | [] => 0
  | φ :: l => max φ.bDepth (bMaxDepth l)

/-- `bSumSize` distributes over list append. -/
theorem bSumSize_append (l₁ l₂ : List BForm) :
    bSumSize (l₁ ++ l₂) = bSumSize l₁ + bSumSize l₂ := by
  induction l₁ with
  | nil => simp [bSumSize]
  | cons a l ih => simp only [List.cons_append, bSumSize, ih, Nat.add_assoc]

/-- `bMaxDepth` distributes over list append as `max`. -/
theorem bMaxDepth_append (l₁ l₂ : List BForm) :
    bMaxDepth (l₁ ++ l₂) = max (bMaxDepth l₁) (bMaxDepth l₂) := by
  induction l₁ with
  | nil => simp [bMaxDepth]
  | cons a l ih => simp only [List.cons_append, bMaxDepth, ih, Nat.max_assoc]

/-- Every member's `bSize` is bounded by `bSumSize`. -/
theorem bSize_le_bSumSize_of_mem {l : List BForm} {φ : BForm} (h : φ ∈ l) :
    φ.bSize ≤ bSumSize l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
      rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih h') (Nat.le_add_left _ _)

/-- Every member's `bDepth` is bounded by `bMaxDepth`. -/
theorem bDepth_le_bMaxDepth_of_mem {l : List BForm} {φ : BForm} (h : φ ∈ l) :
    φ.bDepth ≤ bMaxDepth l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
      rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h') (Nat.le_max_right _ _)

/-- `bMaxDepth l ≤ D` iff every element has `bDepth ≤ D`. -/
theorem bMaxDepth_le_iff {l : List BForm} {D : Nat} :
    bMaxDepth l ≤ D ↔ ∀ φ ∈ l, φ.bDepth ≤ D := by
  induction l with
  | nil => simp [bMaxDepth]
  | cons a l ih =>
      simp only [bMaxDepth, Nat.max_le, List.mem_cons, forall_eq_or_imp, ih]

/-- Uniform upper bound on `bSumSize l` from a pointwise size bound `S`. -/
theorem bSumSize_le_length_mul (S : Nat) :
    ∀ l : List BForm, (∀ φ ∈ l, φ.bSize ≤ S) → bSumSize l ≤ l.length * S
  | [], _ => Nat.zero_le _
  | a :: l, h => by
      have ha := h a List.mem_cons_self
      have hl := bSumSize_le_length_mul S l (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [bSumSize, List.length_cons, Nat.add_mul, Nat.one_mul]
      exact Nat.add_comm _ _ ▸ Nat.add_le_add hl ha

/-- `bSumSize l` is at least `l.length` (since every `BForm` has `bSize ≥ 1`). -/
theorem length_le_bSumSize : ∀ l : List BForm, l.length ≤ bSumSize l
  | [] => Nat.le_refl 0
  | a :: l => by
      simp only [bSumSize, List.length_cons]
      exact Nat.add_comm a.bSize (bSumSize l) ▸ Nat.add_le_add (length_le_bSumSize l) a.bSize_pos

/-- Split-in-half balanced conjunction over a list of binary formulas. -/
def bBigAnd : List BForm → BForm
  | [] => .top
  | [φ] => φ
  | φ :: ψ :: rest =>
      let l := φ :: ψ :: rest
      .and (bBigAnd (l.take (l.length / 2))) (bBigAnd (l.drop (l.length / 2)))
termination_by l => l.length
decreasing_by
  · rw [List.length_take, Nat.min_eq_left (Nat.div_le_self _ _)]
    exact half_lt_self (Nat.le_add_left 2 rest.length)
  · rw [List.length_drop]
    exact Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two (Nat.le_add_left 2 rest.length))
      (one_le_half (Nat.le_add_left 2 rest.length))

/-- Exact Boolean evaluation of `bBigAnd l`: `true` iff every element evaluates to `true`. -/
theorem bEval_bBigAnd (ρ : Nat → Bool) : ∀ l : List BForm,
    (bBigAnd l).bEval ρ = l.all (fun φ => φ.bEval ρ)
  | [] => by simp [bBigAnd, BForm.bEval]
  | [φ] => by simp [bBigAnd]
  | φ :: ψ :: rest => by
      let l := φ :: ψ :: rest
      have hlen : 2 ≤ l.length := by simp [l]
      rw [bBigAnd.eq_def]; dsimp only [BForm.bEval]
      rw [bEval_bBigAnd ρ (l.take (l.length / 2)), bEval_bBigAnd ρ (l.drop (l.length / 2))]
      have hsplit : l = l.take (l.length / 2) ++ l.drop (l.length / 2) := (List.take_append_drop _ _).symm
      conv => rhs; rw [show (φ :: ψ :: rest) = l from rfl, hsplit, List.all_append]
termination_by l => l.length
decreasing_by
  · rw [List.length_take, Nat.min_eq_left (Nat.div_le_self _ _)]
    exact half_lt_self (Nat.le_add_left 2 rest.length)
  · rw [List.length_drop]
    exact Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two (Nat.le_add_left 2 rest.length))
      (one_le_half (Nat.le_add_left 2 rest.length))

/-- Exact size bound for nonempty `bBigAnd l`: `(bBigAnd l).bSize + 1 ≤ 2 * bSumSize l`. -/
theorem bSize_bBigAnd_add_one_le : ∀ l : List BForm, l ≠ [] →
    (bBigAnd l).bSize + 1 ≤ 2 * bSumSize l
  | [], h => (h rfl).elim
  | [φ], _ => by
      simp only [bBigAnd, bSumSize, Nat.add_zero, Nat.two_mul]
      exact Nat.add_le_add_left φ.bSize_pos _
  | φ :: ψ :: rest, _ => by
      let l := φ :: ψ :: rest
      have ⟨hne1, hne2⟩ := list_half_ne_nil φ ψ rest
      have h1 := bSize_bBigAnd_add_one_le (l.take (l.length / 2)) hne1
      have h2 := bSize_bBigAnd_add_one_le (l.drop (l.length / 2)) hne2
      have hsplit : bSumSize l = bSumSize (l.take (l.length / 2)) + bSumSize (l.drop (l.length / 2)) := by
        rw [← bSumSize_append, List.take_append_drop]
      rw [bBigAnd.eq_def]; dsimp only [BForm.bSize]
      rw [hsplit, Nat.mul_add]
      have hsum : (bBigAnd (l.take (l.length / 2))).bSize + (bBigAnd (l.drop (l.length / 2))).bSize + 1 + 1 =
          ((bBigAnd (l.take (l.length / 2))).bSize + 1) + ((bBigAnd (l.drop (l.length / 2))).bSize + 1) := by
        ac_rfl
      rw [hsum]; exact Nat.add_le_add h1 h2
termination_by l => l.length
decreasing_by
  · rw [List.length_take, Nat.min_eq_left (Nat.div_le_self _ _)]
    exact half_lt_self (Nat.le_add_left 2 rest.length)
  · rw [List.length_drop]
    exact Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two (Nat.le_add_left 2 rest.length))
      (one_le_half (Nat.le_add_left 2 rest.length))

/-- Uniform size bound for `bBigAnd l`: `(bBigAnd l).bSize ≤ 2 * bSumSize l + 1`. -/
theorem bSize_bBigAnd_le (l : List BForm) : (bBigAnd l).bSize ≤ 2 * bSumSize l + 1 := by
  cases l with
  | nil => simp [bBigAnd, BForm.bSize]
  | cons a l =>
      exact Nat.le_trans (Nat.le_succ _)
        (Nat.le_trans (bSize_bBigAnd_add_one_le (a :: l) (List.cons_ne_nil _ _)) (Nat.le_succ _))

/-- Exact size bound for nonempty `balOr l`: `(balOr l).bSize + 1 ≤ 2 * bSumSize l`. -/
theorem bSize_balOr_add_one_le : ∀ l : List BForm, l ≠ [] →
    (balOr l).bSize + 1 ≤ 2 * bSumSize l
  | [], h => (h rfl).elim
  | [φ], _ => by
      simp only [balOr, bSumSize, Nat.add_zero, Nat.two_mul]
      exact Nat.add_le_add_left φ.bSize_pos _
  | φ :: ψ :: rest, _ => by
      let l := φ :: ψ :: rest
      have ⟨hne1, hne2⟩ := list_half_ne_nil φ ψ rest
      have h1 := bSize_balOr_add_one_le (l.take (l.length / 2)) hne1
      have h2 := bSize_balOr_add_one_le (l.drop (l.length / 2)) hne2
      have hsplit : bSumSize l = bSumSize (l.take (l.length / 2)) + bSumSize (l.drop (l.length / 2)) := by
        rw [← bSumSize_append, List.take_append_drop]
      rw [balOr.eq_def]; dsimp only [BForm.bSize]
      rw [hsplit, Nat.mul_add]
      have hsum : (balOr (l.take (l.length / 2))).bSize + (balOr (l.drop (l.length / 2))).bSize + 1 + 1 =
          ((balOr (l.take (l.length / 2))).bSize + 1) + ((balOr (l.drop (l.length / 2))).bSize + 1) := by
        ac_rfl
      rw [hsum]; exact Nat.add_le_add h1 h2
termination_by l => l.length
decreasing_by
  · rw [List.length_take, Nat.min_eq_left (Nat.div_le_self _ _)]
    exact half_lt_self (Nat.le_add_left 2 rest.length)
  · rw [List.length_drop]
    exact Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two (Nat.le_add_left 2 rest.length))
      (one_le_half (Nat.le_add_left 2 rest.length))

/-- Uniform size bound for `balOr l`: `(balOr l).bSize ≤ 2 * bSumSize l + 1`. -/
theorem bSize_balOr_le (l : List BForm) : (balOr l).bSize ≤ 2 * bSumSize l + 1 := by
  cases l with
  | nil => simp [balOr, BForm.bSize]
  | cons a l =>
      exact Nat.le_trans (Nat.le_succ _)
        (Nat.le_trans (bSize_balOr_add_one_le (a :: l) (List.cons_ne_nil _ _)) (Nat.le_succ _))

private theorem bDepth_bBigAnd_pow : ∀ (k : Nat) (l : List BForm) (D : Nat),
    l.length ≤ 2 ^ k → (∀ φ ∈ l, φ.bDepth ≤ D) → (bBigAnd l).bDepth ≤ k + D
  | 0, [], _, _, _ | _ + 1, [], _, _, _ => by simp [bBigAnd, BForm.bDepth]
  | 0, [φ], D, _, h => by simpa [bBigAnd] using h φ List.mem_cons_self
  | 0, _ :: _ :: _, _, hlen, _ => by simp at hlen
  | k + 1, [φ], D, _, h => by
      simp only [bBigAnd]
      exact Nat.le_trans (h φ List.mem_cons_self) (Nat.le_add_left D (k + 1))
  | k + 1, φ :: ψ :: rest, D, hlen, h => by
      let l := φ :: ψ :: rest
      have h1 : (l.take (l.length / 2)).length ≤ 2 ^ k := by
        rw [List.length_take, Nat.min_eq_left (Nat.div_le_self _ _)]; exact half_le_pow hlen
      have h2 : (l.drop (l.length / 2)).length ≤ 2 ^ k := by
        rw [List.length_drop]; exact sub_half_le_pow hlen
      have ih1 := bDepth_bBigAnd_pow k (l.take (l.length / 2)) D h1
        (fun x hx => h x (List.mem_of_mem_take hx))
      have ih2 := bDepth_bBigAnd_pow k (l.drop (l.length / 2)) D h2
        (fun x hx => h x (List.mem_of_mem_drop hx))
      rw [bBigAnd.eq_def]; dsimp only [BForm.bDepth]; dsimp only [l] at ih1 ih2
      exact Nat.add_right_comm k D 1 ▸ Nat.add_le_add_right (Nat.max_le.mpr ⟨ih1, ih2⟩) 1

/-- Logarithmic depth bound for `bBigAnd l`:
`(bBigAnd l).bDepth ≤ Nat.log2 l.length + D + 1`. -/
theorem bDepth_bBigAnd_le (l : List BForm) (D : Nat) (h : ∀ φ ∈ l, φ.bDepth ≤ D) :
    (bBigAnd l).bDepth ≤ Nat.log2 l.length + D + 1 := by
  by_cases h0 : l.length = 0
  · cases l with
    | nil => simp [bBigAnd, BForm.bDepth]
    | cons _ _ => simp at h0
  · exact Nat.add_right_comm (Nat.log2 l.length) 1 D ▸
      bDepth_bBigAnd_pow (Nat.log2 l.length + 1) l D (len_le_pow_succ_log2 h0) h

/-- Additive-size Modus Ponens on `DAGFregeProof`: combines `p₁ : ⊢ φ → ψ` and `p₂ : ⊢ φ` into
`⊢ ψ` with `dagSize = p₁.dagSize + p₂.dagSize + ψ.bSize` and
`dagMaxDepth = max (max p₁.dagMaxDepth p₂.dagMaxDepth) ψ.bDepth`. -/
def dagMP {φ ψ : BForm} (p₁ : DAGFregeProof (.imp φ ψ)) (p₂ : DAGFregeProof φ) :
    DAGFregeProof ψ := by
  let r₁ := DAGBuilder.empty.appendProof p₁
  let r₂ := r₁.1.appendProof p₂
  have h1 : GetElem?.getElem? (r₂.1.steps.map DAGStep.formula) r₁.2 = some (.imp φ ψ) := by
    dsimp only [r₂, DAGBuilder.appendProof]
    rw [List.map_append]
    exact getElem?_append_preserve _ _ (DAGBuilder.empty.appendProof_getElem? p₁)
  have h2 : GetElem?.getElem? (r₂.1.steps.map DAGStep.formula) r₂.2 = some φ :=
    r₁.1.appendProof_getElem? p₂
  let r₃ := r₂.1.pushMP r₁.2 r₂.2 φ ψ h1 h2
  have hne : r₃.1.steps ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hlast : (r₃.1.steps.getLast hne).formula = ψ := by
    dsimp only [r₃, DAGBuilder.pushMP]
    rw [List.getLast_append_singleton]; rfl
  exact r₃.1.toProof hne hlast

/-- Exact symbol-size law for `dagMP`: strictly additive (`p₁.dagSize + p₂.dagSize + ψ.bSize`). -/
theorem dagMP_size {φ ψ : BForm} (p₁ : DAGFregeProof (.imp φ ψ)) (p₂ : DAGFregeProof φ) :
    (dagMP p₁ p₂).dagSize = p₁.dagSize + p₂.dagSize + ψ.bSize := by
  dsimp only [dagMP, DAGBuilder.toProof, DAGBuilder.pushMP, DAGFregeProof.dagSize,
    DAGFregeProof.lines]
  rw [List.map_append, List.map_append, List.sum_append]
  have hsz2 : ((DAGBuilder.empty.appendProof p₁).1.appendProof p₂).1.size =
      p₁.dagSize + p₂.dagSize := by
    rw [DAGBuilder.appendProof_size, DAGBuilder.appendProof_size]
    simp [DAGBuilder.empty, DAGBuilder.size]
  dsimp only [DAGBuilder.size] at hsz2
  rw [hsz2]; simp [DAGStep.formula, DAGFregeProof.dagSize, DAGFregeProof.lines, List.map_map]

/-- Exact maximum formula-depth law for `dagMP`. -/
theorem dagMP_depth {φ ψ : BForm} (p₁ : DAGFregeProof (.imp φ ψ)) (p₂ : DAGFregeProof φ) :
    (dagMP p₁ p₂).dagMaxDepth = max (max p₁.dagMaxDepth p₂.dagMaxDepth) ψ.bDepth := by
  dsimp only [dagMP, DAGBuilder.toProof, DAGBuilder.pushMP, DAGFregeProof.dagMaxDepth,
    DAGFregeProof.lines]
  rw [List.map_append, List.foldl_append]
  have hd2 : ((DAGBuilder.empty.appendProof p₁).1.appendProof p₂).1.maxDepth =
      max p₁.dagMaxDepth p₂.dagMaxDepth := by
    rw [DAGBuilder.appendProof_maxDepth, DAGBuilder.appendProof_maxDepth]
    simp [DAGBuilder.empty, DAGBuilder.maxDepth]
  dsimp only [DAGBuilder.maxDepth] at hd2
  rw [hd2]; simp [DAGStep.formula, DAGFregeProof.dagMaxDepth, DAGFregeProof.lines]

/-- Single-axiom `DAGFregeProof`. -/
def dagAx (a : FregeAxiom) : DAGFregeProof a.formula :=
  treeToDAGFrege (.ax a)

/-- Size of `dagAx a` equals `a.formula.bSize`. -/
theorem dagAx_size (a : FregeAxiom) : (dagAx a).dagSize = a.formula.bSize :=
  treeToDAGFrege_size (.ax a)

/-- Depth of `dagAx a` equals `a.formula.bDepth`. -/
theorem dagAx_depth (a : FregeAxiom) : (dagAx a).dagMaxDepth = a.formula.bDepth :=
  treeToDAGFrege_maxDepth (.ax a)

/-- Sequent encoding `Γ ⇒ Δ` as the balanced binary implication `bBigAnd Γ → balOr Δ`. -/
def bSeqForm (Γ Δ : List BForm) : BForm :=
  .imp (bBigAnd Γ) (balOr Δ)

/-- Budgeted `DAGFrege` derivability: there exists a `DAGFregeProof φ` with maximum formula depth
`≤ d` and total symbol size `≤ s`. -/
def DAGDerives (d s : Nat) (φ : BForm) : Prop :=
  ∃ π : DAGFregeProof φ, π.dagMaxDepth ≤ d ∧ π.dagSize ≤ s

/-- Monotonicity of `DAGDerives` in depth `d` and size `s`. -/
theorem DAGDerives.mono {d d' s s' : Nat} {φ : BForm} (h : DAGDerives d s φ)
    (hd : d ≤ d') (hs : s ≤ s') : DAGDerives d' s' φ :=
  let ⟨π, h1, h2⟩ := h; ⟨π, Nat.le_trans h1 hd, Nat.le_trans h2 hs⟩

/-- Lift a `TreeFregeProof φ` into `DAGDerives d s φ`. -/
theorem DAGDerives.ofTree {d s : Nat} {φ : BForm} (τ : TreeFregeProof φ)
    (hd : τ.treeMaxDepth ≤ d) (hs : τ.treeSize ≤ s) : DAGDerives d s φ :=
  ⟨treeToDAGFrege τ, (treeToDAGFrege_maxDepth τ).symm ▸ hd, (treeToDAGFrege_size τ).symm ▸ hs⟩

/-- Single axiom rule in `DAGDerives`. -/
theorem DAGDerives.ax {d s : Nat} (a : FregeAxiom)
    (hd : a.formula.bDepth ≤ d) (hs : a.formula.bSize ≤ s) : DAGDerives d s a.formula :=
  ⟨dagAx a, (dagAx_depth a).symm ▸ hd, (dagAx_size a).symm ▸ hs⟩

/-- Additive Modus Ponens in `DAGDerives` (automatic depth preservation because
`ψ.bDepth ≤ (φ.imp ψ).bDepth ≤ p₁.dagMaxDepth ≤ d`). -/
theorem DAGDerives.mp {d s₁ s₂ : Nat} {φ ψ : BForm}
    (h₁ : DAGDerives d s₁ (.imp φ ψ)) (h₂ : DAGDerives d s₂ φ) :
    DAGDerives d (s₁ + s₂ + ψ.bSize) ψ := by
  obtain ⟨p₁, hd1, hs1⟩ := h₁
  obtain ⟨p₂, hd2, hs2⟩ := h₂
  have hψd : ψ.bDepth ≤ d := by
    have hpos := list_length_pos_of_ne_nil p₁.nonempty
    have hlt : p₁.steps.length - 1 < p₁.steps.length := Nat.sub_lt hpos Nat.zero_lt_one
    have h1 := p₁.bDepth_le_dagMaxDepth hlt
    rw [← List.getLast_eq_getElem p₁.nonempty, p₁.concl_eq] at h1
    dsimp only [BForm.bDepth] at h1
    exact Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _)) (Nat.le_trans h1 hd1)
  refine ⟨dagMP p₁ p₂, ?_, ?_⟩
  · rw [dagMP_depth]; exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hd1, hd2⟩, hψd⟩
  · rw [dagMP_size]; exact Nat.add_le_add_right (Nat.add_le_add hs1 hs2) _

private theorem axTop_der (d : Nat) : DAGDerives d 1 .top :=
  DAGDerives.ax .axTop (Nat.zero_le d) (Nat.le_refl 1)

private theorem axBotE_der {d : Nat} (Q : BForm) (hd : Q.bDepth + 1 ≤ d) :
    DAGDerives d (Q.bSize + 2) (.imp .bot Q) :=
  DAGDerives.ax (.axBotE Q)
    (by dsimp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by dsimp only [FregeAxiom.formula, BForm.bSize]; omega)

private theorem axK_der {d : Nat} (A B : BForm) (hd : max A.bDepth B.bDepth + 2 ≤ d) :
    DAGDerives d (2 * A.bSize + B.bSize + 2) (.imp A (.imp B A)) :=
  DAGDerives.ax (.axK A B)
    (by dsimp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by dsimp only [FregeAxiom.formula, BForm.bSize]; omega)

private theorem axS_der {d : Nat} (A B C : BForm) (hd : max A.bDepth (max B.bDepth C.bDepth) + 3 ≤ d) :
    DAGDerives d (3 * A.bSize + 2 * B.bSize + 2 * C.bSize + 6)
      (.imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C))) :=
  DAGDerives.ax (.axS A B C)
    (by dsimp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by dsimp only [FregeAxiom.formula, BForm.bSize]; omega)

private theorem axAndI_der {d : Nat} (A B : BForm) (hd : max A.bDepth B.bDepth + 3 ≤ d) :
    DAGDerives d (2 * A.bSize + 2 * B.bSize + 3) (.imp A (.imp B (.and A B))) :=
  DAGDerives.ax (.axAndI A B)
    (by dsimp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by dsimp only [FregeAxiom.formula, BForm.bSize]; omega)

private theorem axAndEL_der {d : Nat} (A B : BForm) (hd : max A.bDepth B.bDepth + 2 ≤ d) :
    DAGDerives d (2 * A.bSize + B.bSize + 2) (.imp (.and A B) A) :=
  DAGDerives.ax (.axAndEL A B)
    (by dsimp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by dsimp only [FregeAxiom.formula, BForm.bSize]; omega)

private theorem axAndER_der {d : Nat} (A B : BForm) (hd : max A.bDepth B.bDepth + 2 ≤ d) :
    DAGDerives d (A.bSize + 2 * B.bSize + 2) (.imp (.and A B) B) :=
  DAGDerives.ax (.axAndER A B)
    (by dsimp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by dsimp only [FregeAxiom.formula, BForm.bSize]; omega)

private theorem axOrIL_der {d : Nat} (A B : BForm) (hd : max A.bDepth B.bDepth + 2 ≤ d) :
    DAGDerives d (2 * A.bSize + B.bSize + 2) (.imp A (.or A B)) :=
  DAGDerives.ax (.axOrIL A B)
    (by dsimp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by dsimp only [FregeAxiom.formula, BForm.bSize]; omega)

private theorem axOrIR_der {d : Nat} (A B : BForm) (hd : max A.bDepth B.bDepth + 2 ≤ d) :
    DAGDerives d (A.bSize + 2 * B.bSize + 2) (.imp B (.or A B)) :=
  DAGDerives.ax (.axOrIR A B)
    (by dsimp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by dsimp only [FregeAxiom.formula, BForm.bSize]; omega)

private theorem axOrE_der {d : Nat} (A B Q : BForm) (hd : max A.bDepth (max B.bDepth Q.bDepth) + 4 ≤ d) :
    DAGDerives d (2 * A.bSize + 2 * B.bSize + 3 * Q.bSize + 6)
      (.imp (.imp A Q) (.imp (.imp B Q) (.imp (.or A B) Q))) :=
  DAGDerives.ax (.axOrE A B Q)
    (by dsimp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by dsimp only [FregeAxiom.formula, BForm.bSize]; omega)

private theorem axNegE_der {d : Nat} (A : BForm) (hd : A.bDepth + 3 ≤ d) :
    DAGDerives d (2 * A.bSize + 4) (.imp (.neg A) (.imp A .bot)) :=
  DAGDerives.ax (.axNegE A)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)

private theorem axNegI_der {d : Nat} (A : BForm) (hd : A.bDepth + 2 ≤ d) :
    DAGDerives d (2 * A.bSize + 4) (.imp (.imp A .bot) (.neg A)) :=
  DAGDerives.ax (.axNegI A)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)

private theorem axDNE_der {d : Nat} (A : BForm) (hd : A.bDepth + 3 ≤ d) :
    DAGDerives d (2 * A.bSize + 4) (.imp (.neg (.neg A)) A) :=
  DAGDerives.ax (.axDNE A)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)

/-- Identity schema `⊢ φ → φ` in `DAGDerives`. -/
theorem dag_id {d : Nat} (φ : BForm) (hd : φ.bDepth + 4 ≤ d) :
    DAGDerives d (25 * φ.bSize + 20) (.imp φ φ) :=
  DAGDerives.ofTree (tfId φ) (Nat.le_trans (tfId_depth φ) hd) (tfId_size φ)

/-- Closed syllogism schema `⊢ (B → C) → ((A → B) → (A → C))`. -/
private def tfImpSyl (A B C : BForm) :
    TreeFregeProof (.imp (.imp B C) (.imp (.imp A B) (.imp A C))) :=
  tfSyl (.ax (.axK (.imp B C) A)) (.ax (.axS A B C))

private theorem tfImpSyl_bounds (A B C : BForm) :
    (tfImpSyl A B C).treeMaxDepth ≤ max A.bDepth (max B.bDepth C.bDepth) + 8 ∧
    (tfImpSyl A B C).treeSize ≤ 80 * (A.bSize + B.bSize + C.bSize) + 120 := by
  dsimp only [tfImpSyl]
  have hd := tfSyl_depth (.ax (.axK (.imp B C) A)) (.ax (.axS A B C))
  have hs := tfSyl_size (.ax (.axK (.imp B C) A)) (.ax (.axS A B C))
  simp only [TreeFregeProof.treeMaxDepth, TreeFregeProof.treeSize, FregeAxiom.formula,
    BForm.bDepth, BForm.bSize] at hd hs
  exact ⟨by omega, by omega⟩

/-- Additive implication transitivity (`A → B`, `B → C` ⇒ `A → C`) in `DAGDerives`. -/
theorem dag_syl {d s₁ s₂ : Nat} {A B C : BForm}
    (h₁ : DAGDerives d s₁ (.imp A B)) (h₂ : DAGDerives d s₂ (.imp B C))
    (hd : max A.bDepth (max B.bDepth C.bDepth) + 8 ≤ d) :
    DAGDerives d (s₁ + s₂ + 90 * (A.bSize + B.bSize + C.bSize) + 130) (.imp A C) := by
  have ⟨hdt, hst⟩ := tfImpSyl_bounds A B C
  have ht : DAGDerives d (80 * (A.bSize + B.bSize + C.bSize) + 120)
      (.imp (.imp B C) (.imp (.imp A B) (.imp A C))) :=
    DAGDerives.ofTree (tfImpSyl A B C) (Nat.le_trans hdt hd) hst
  have hmid := (ht.mp h₂).mp h₁
  refine hmid.mono (Nat.le_refl d) ?_
  dsimp only [BForm.bSize]
  have hle : 80 * (A.bSize + B.bSize + C.bSize) + 120 + s₂ +
      (A.bSize + B.bSize + 1 + (A.bSize + C.bSize + 1) + 1) +
      s₁ + (A.bSize + C.bSize + 1) ≤ s₁ + s₂ + 90 * (A.bSize + B.bSize + C.bSize) + 130 := by
    clear * -; omega
  exact hle

/-- Weakening under implication (`⊢ ψ` ⇒ `⊢ φ → ψ`) in `DAGDerives`. -/
theorem dag_weaken {d s : Nat} (φ : BForm) {ψ : BForm} (h : DAGDerives d s ψ)
    (hd : max φ.bDepth ψ.bDepth + 2 ≤ d) :
    DAGDerives d (s + 4 * (φ.bSize + ψ.bSize) + 4) (.imp φ ψ) := by
  have hax := axK_der (d := d) ψ φ (Nat.max_comm φ.bDepth ψ.bDepth ▸ hd)
  refine (hax.mp h).mono (Nat.le_refl d) ?_
  dsimp only [BForm.bSize]
  have h1 : 2 * ψ.bSize + φ.bSize + 2 + s + (φ.bSize + ψ.bSize + 1) =
      s + (2 * φ.bSize + 3 * ψ.bSize + 3) := by
    simp only [Nat.succ_mul, Nat.zero_mul]; ac_rfl
  have h2 : 2 * φ.bSize + 3 * ψ.bSize + 3 ≤ 4 * (φ.bSize + ψ.bSize) + 4 := by clear * -; omega
  rw [h1, Nat.add_assoc s]; exact Nat.add_le_add_left h2 s

/-- Closed 2-premise application under context `H`: given `⊢ P → Q → R`, `⊢ H → P`, and
`⊢ H → Q`, derives `⊢ H → R` with strictly additive size `s₀ + s₁ + s₂ + O(size)`. -/
theorem dag_apply2_under {d s₀ s₁ s₂ : Nat} {H P Q R : BForm}
    (h₀ : DAGDerives d s₀ (.imp P (.imp Q R)))
    (h₁ : DAGDerives d s₁ (.imp H P))
    (h₂ : DAGDerives d s₂ (.imp H Q))
    (hd : max H.bDepth (max P.bDepth (max Q.bDepth R.bDepth)) + 10 ≤ d) :
    DAGDerives d (s₀ + s₁ + s₂ + 120 * (H.bSize + P.bSize + Q.bSize + R.bSize) + 280)
      (.imp H R) := by
  have h1' := dag_syl h₁ h₀ (by dsimp only [BForm.bDepth]; omega)
  have hS := axS_der (d := d) H Q R (by omega)
  refine ((hS.mp h1').mp h₂).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; clear * -; omega

/-- Closed premise-swap schema `⊢ (A → B → C) → (B → A → C)`. -/
private def tfImpFlip (A B C : BForm) :
    TreeFregeProof (.imp (.imp A (.imp B C)) (.imp B (.imp A C))) :=
  tfSyl (.ax (.axS A B C)) (.mp (tfFlip (tfImpSyl B (.imp A B) (.imp A C))) (.ax (.axK B A)))

private theorem tfImpFlip_bounds (A B C : BForm) :
    (tfImpFlip A B C).treeMaxDepth ≤ max A.bDepth (max B.bDepth C.bDepth) + 28 ∧
    (tfImpFlip A B C).treeSize ≤ 2400 * (A.bSize + B.bSize + C.bSize) + 3200 := by
  dsimp only [tfImpFlip]
  set p0 := tfImpSyl B (.imp A B) (.imp A C)
  set pf := tfFlip p0
  set pm := TreeFregeProof.mp pf (.ax (.axK B A))
  have ⟨hd0, hs0⟩ := tfImpSyl_bounds B (.imp A B) (.imp A C)
  change p0.treeMaxDepth ≤ _ at hd0
  change p0.treeSize ≤ _ at hs0
  have hdf := tfFlip_depth p0
  have hsf := tfFlip_size p0
  change pf.treeMaxDepth ≤ _ at hdf
  change pf.treeSize ≤ _ at hsf
  have hdm : pm.treeMaxDepth ≤ max (max pf.treeMaxDepth (max A.bDepth B.bDepth + 2))
      (max A.bDepth (max B.bDepth C.bDepth) + 5) := by
    dsimp only [pm, TreeFregeProof.treeMaxDepth, FregeAxiom.formula, BForm.bDepth]; omega
  have hsm : pm.treeSize ≤ pf.treeSize + 2 * B.bSize + A.bSize + 2 +
      (3 * A.bSize + 2 * B.bSize + 2 * C.bSize + 6) := by
    dsimp only [pm, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega
  have hds := tfSyl_depth (.ax (.axS A B C)) pm
  have hss := tfSyl_size (.ax (.axS A B C)) pm
  simp only [TreeFregeProof.treeMaxDepth, TreeFregeProof.treeSize, FregeAxiom.formula,
    BForm.bDepth, BForm.bSize] at hd0 hs0 hdf hsf hds hss
  exact ⟨by clear * - hd0 hdf hdm hds; omega, by clear * - hs0 hsf hsm hss; omega⟩

/-- Premise flip (`⊢ A → B → C` ⇒ `⊢ B → A → C`) in `DAGDerives`. -/
theorem dag_flip {d s : Nat} {A B C : BForm} (h : DAGDerives d s (.imp A (.imp B C)))
    (hd : max A.bDepth (max B.bDepth C.bDepth) + 28 ≤ d) :
    DAGDerives d (s + 2410 * (A.bSize + B.bSize + C.bSize) + 3220) (.imp B (.imp A C)) := by
  have ⟨hdt, hst⟩ := tfImpFlip_bounds A B C
  have ht := DAGDerives.ofTree (tfImpFlip A B C) (Nat.le_trans hdt hd) hst
  refine (ht.mp h).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; clear * -; omega

/-- Additive conjunction introduction under context `H` (`H → A`, `H → B` ⇒ `H → A ∧ B`). -/
theorem dag_andI_under {d s₁ s₂ : Nat} {H A B : BForm}
    (h₁ : DAGDerives d s₁ (.imp H A)) (h₂ : DAGDerives d s₂ (.imp H B))
    (hd : max H.bDepth (max A.bDepth B.bDepth) + 12 ≤ d) :
    DAGDerives d (s₁ + s₂ + 420 * (H.bSize + A.bSize + B.bSize) + 520) (.imp H (.and A B)) := by
  have hax := axAndI_der (d := d) A B (by omega)
  have h1' := dag_syl h₁ hax (by dsimp only [BForm.bDepth]; omega)
  have hS := axS_der (d := d) H B (.and A B) (by dsimp only [BForm.bDepth]; omega)
  refine ((hS.mp h1').mp h₂).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; clear * -; omega

/-- Additive unconditional conjunction introduction (`A`, `B` ⇒ `A ∧ B`). -/
theorem dag_andI {d s₁ s₂ : Nat} {A B : BForm}
    (h₁ : DAGDerives d s₁ A) (h₂ : DAGDerives d s₂ B)
    (hd : max A.bDepth B.bDepth + 3 ≤ d) :
    DAGDerives d (s₁ + s₂ + 10 * (A.bSize + B.bSize) + 10) (.and A B) := by
  have hax := axAndI_der (d := d) A B hd
  refine ((hax.mp h₁).mp h₂).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; clear * -; omega

/-- Additive disjunction elimination (`A → Q`, `B → Q` ⇒ `A ∨ B → Q`). -/
theorem dag_orE {d s₁ s₂ : Nat} {A B Q : BForm}
    (h₁ : DAGDerives d s₁ (.imp A Q)) (h₂ : DAGDerives d s₂ (.imp B Q))
    (hd : max A.bDepth (max B.bDepth Q.bDepth) + 4 ≤ d) :
    DAGDerives d (s₁ + s₂ + 12 * (A.bSize + B.bSize + Q.bSize) + 16) (.imp (.or A B) Q) := by
  have hax := axOrE_der (d := d) A B Q hd
  refine ((hax.mp h₁).mp h₂).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; clear * -; omega

/-- Additive curried disjunction elimination under context `H`
(`H → A → Q`, `H → B → Q` ⇒ `H → (A ∨ B) → Q`). -/
theorem dag_orE_under {d s₁ s₂ : Nat} {H A B Q : BForm}
    (h₁ : DAGDerives d s₁ (.imp H (.imp A Q))) (h₂ : DAGDerives d s₂ (.imp H (.imp B Q)))
    (hd : max H.bDepth (max A.bDepth (max B.bDepth Q.bDepth)) + 30 ≤ d) :
    DAGDerives d (s₁ + s₂ + 12000 * (H.bSize + A.bSize + B.bSize + Q.bSize) + 18000)
      (.imp H (.imp (.or A B) Q)) := by
  have hf1 := dag_flip h₁ (by omega)
  have hf2 := dag_flip h₂ (by omega)
  have hor := dag_orE hf1 hf2 (by simp only [BForm.bDepth]; omega)
  have hback := dag_flip hor (by simp only [BForm.bDepth]; omega)
  refine hback.mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; clear * -; omega

/-- Currying (`A ∧ B → C` ⇒ `A → B → C`) in `DAGDerives`. -/
theorem dag_curry {d s : Nat} {A B C : BForm} (h : DAGDerives d s (.imp (.and A B) C))
    (hd : max A.bDepth (max B.bDepth C.bDepth) + 12 ≤ d) :
    DAGDerives d (s + 700 * (A.bSize + B.bSize + C.bSize) + 1000) (.imp A (.imp B C)) := by
  have ⟨hdt, hst⟩ := tfImpSyl_bounds B (.and A B) C
  have hsyl := (DAGDerives.ofTree (tfImpSyl B (.and A B) C)
    (by simp only [BForm.bDepth] at hdt; omega) hst).mp h
  have hfin := dag_syl (axAndI_der (d := d) A B (by omega)) hsyl (by simp only [BForm.bDepth]; omega)
  refine hfin.mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; clear * -; omega

/-- Uncurrying (`A → B → C` ⇒ `A ∧ B → C`) in `DAGDerives`. -/
theorem dag_uncurry {d s : Nat} {A B C : BForm} (h : DAGDerives d s (.imp A (.imp B C)))
    (hd : max A.bDepth (max B.bDepth C.bDepth) + 12 ≤ d) :
    DAGDerives d (s + 400 * (A.bSize + B.bSize + C.bSize) + 600) (.imp (.and A B) C) := by
  have hEL := axAndEL_der (d := d) A B (by omega)
  have hER := axAndER_der (d := d) A B (by omega)
  have h1 := dag_syl hEL h (by simp only [BForm.bDepth]; omega)
  have hS := axS_der (d := d) (.and A B) B C (by simp only [BForm.bDepth]; omega)
  refine ((hS.mp h1).mp hER).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; clear * -; omega

/-- Contraposition (`A → B` ⇒ `¬B → ¬A`) in `DAGDerives`. -/
theorem dag_contra {d s : Nat} {A B : BForm} (h : DAGDerives d s (.imp A B))
    (hd : max A.bDepth B.bDepth + 30 ≤ d) :
    DAGDerives d (s + 11000 * (A.bSize + B.bSize) + 18000) (.imp (.neg B) (.neg A)) := by
  have hnegE := dag_flip (axNegE_der (d := d) B (by omega)) (by simp only [BForm.bDepth]; omega)
  have h1 := dag_syl h hnegE (by simp only [BForm.bDepth]; omega)
  have h2 := dag_flip h1 (by simp only [BForm.bDepth]; omega)
  have h3 := dag_syl h2 (axNegI_der (d := d) A (by omega)) (by simp only [BForm.bDepth]; omega)
  refine h3.mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; clear * -; omega

/-- Classical case split (`φ → ψ`, `¬φ → ψ` ⇒ `ψ`) in `DAGDerives`. -/
theorem dag_caseSplit {d s₁ s₂ : Nat} {φ ψ : BForm}
    (h₁ : DAGDerives d s₁ (.imp φ ψ)) (h₂ : DAGDerives d s₂ (.imp (.neg φ) ψ))
    (hd : max φ.bDepth ψ.bDepth + 30 ≤ d) :
    DAGDerives d (s₁ + s₂ + 13000 * (φ.bSize + ψ.bSize) + 22000) ψ := by
  have hnegE_ψ := axNegE_der (d := d) ψ (by omega)
  have h3 := dag_contra h₁ hd
  have h4 := dag_syl h3 h₂ (by simp only [BForm.bDepth]; omega)
  have hS := axS_der (d := d) (.neg ψ) ψ .bot (by simp only [BForm.bDepth]; omega)
  have hbot := (hS.mp hnegE_ψ).mp h4
  have hnn := (axNegI_der (d := d) (.neg ψ) (by simp only [BForm.bDepth]; omega)).mp hbot
  have hfin := (axDNE_der (d := d) ψ (by omega)).mp hnn
  refine hfin.mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; clear * -; omega

/-- Biconditional introduction (`A → B`, `B → A` ⇒ `A ↔ B`) in `DAGDerives`. -/
theorem dag_iff_intro {d s₁ s₂ : Nat} {A B : BForm}
    (h₁ : DAGDerives d s₁ (.imp A B)) (h₂ : DAGDerives d s₂ (.imp B A))
    (hd : max A.bDepth B.bDepth + 4 ≤ d) :
    DAGDerives d (s₁ + s₂ + 20 * (A.bSize + B.bSize) + 40) (A.iff B) := by
  refine (dag_andI h₁ h₂ (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; clear * -; omega

/-- Left projection of biconditional (`A ↔ B` ⇒ `A → B`) in `DAGDerives`. -/
theorem dag_iff_mp {d s : Nat} {A B : BForm} (h : DAGDerives d s (A.iff B))
    (hd : max A.bDepth B.bDepth + 4 ≤ d) :
    DAGDerives d (s + 4 * (A.bSize + B.bSize) + 8) (.imp A B) := by
  have hax := axAndEL_der (d := d) (.imp A B) (.imp B A) (by simp only [BForm.bDepth]; omega)
  refine (hax.mp h).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; omega

/-- Right projection of biconditional (`A ↔ B` ⇒ `B → A`) in `DAGDerives`. -/
theorem dag_iff_mpr {d s : Nat} {A B : BForm} (h : DAGDerives d s (A.iff B))
    (hd : max A.bDepth B.bDepth + 4 ≤ d) :
    DAGDerives d (s + 4 * (A.bSize + B.bSize) + 8) (.imp B A) := by
  have hax := axAndER_der (d := d) (.imp A B) (.imp B A) (by simp only [BForm.bDepth]; omega)
  refine (hax.mp h).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; omega

/-- Reflexivity of biconditional (`⊢ φ ↔ φ`) in `DAGDerives`. -/
theorem dag_iff_refl {d : Nat} (φ : BForm) (hd : φ.bDepth + 4 ≤ d) :
    DAGDerives d (70 * φ.bSize + 60) (φ.iff φ) :=
  DAGDerives.ofTree (tfIffRefl φ) (Nat.le_trans (tfIffRefl_depth φ) hd) (tfIffRefl_size φ)

/-- Symmetry of biconditional (`A ↔ B` ⇒ `B ↔ A`) in `DAGDerives`. -/
theorem dag_iff_symm {d s : Nat} {A B : BForm} (h : DAGDerives d s (A.iff B))
    (hd : max A.bDepth B.bDepth + 7 ≤ d) :
    DAGDerives d (s + 160 * (A.bSize + B.bSize) + 260) (B.iff A) := by
  have hcomm := DAGDerives.ofTree (d := d) (tfAndComm (.imp A B) (.imp B A))
    (Nat.le_trans (tfAndComm_depth (.imp A B) (.imp B A)) (by simp only [BForm.bDepth]; omega))
    (tfAndComm_size (.imp A B) (.imp B A))
  refine (hcomm.mp h).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; omega

/-! ### 1.1: Automated Truth-Table `DAGFrege` Tautology Compiler (`BSchema`) -/

/-- Propositional tautology schema over atomic metavariables `0, 1, …` for one-line compilation
of any fixed-arity classical propositional tautology into `DAGDerives`. -/
inductive BSchema where
  | atom (i : Nat)
  | top
  | bot
  | neg (a : BSchema)
  | and (a b : BSchema)
  | or (a b : BSchema)
  | imp (a b : BSchema)
  deriving DecidableEq, Repr

/-- Biconditional abbreviation in `BSchema`. -/
def BSchema.iff (a b : BSchema) : BSchema := .and (.imp a b) (.imp b a)

/-- Conditional selection `ite(c, t, f)` in `BSchema`. -/
def BSchema.ite (c t f : BSchema) : BSchema := .or (.and c t) (.and (.neg c) f)

/-- Instantiate a `BSchema` with `BForm` atoms `env`. -/
def BSchema.toBForm (env : Nat → BForm) : BSchema → BForm
  | .atom i => env i
  | .top => .top
  | .bot => .bot
  | .neg a => .neg (a.toBForm env)
  | .and a b => .and (a.toBForm env) (b.toBForm env)
  | .or a b => .or (a.toBForm env) (b.toBForm env)
  | .imp a b => .imp (a.toBForm env) (b.toBForm env)

/-- Boolean evaluation of a `BSchema` under valuation `v : Nat → Bool`. -/
def BSchema.eval (v : Nat → Bool) : BSchema → Bool
  | .atom i => v i
  | .top => true
  | .bot => false
  | .neg a => !(a.eval v)
  | .and a b => a.eval v && b.eval v
  | .or a b => a.eval v || b.eval v
  | .imp a b => !(a.eval v) || b.eval v

/-- AST size of a `BSchema`. -/
def BSchema.sSize : BSchema → Nat
  | .atom _ | .top | .bot => 1
  | .neg a => a.sSize + 1
  | .and a b | .or a b | .imp a b => a.sSize + b.sSize + 1

/-- Connective depth of a `BSchema`. -/
def BSchema.sDepth : BSchema → Nat
  | .atom _ | .top | .bot => 0
  | .neg a => a.sDepth + 1
  | .and a b | .or a b | .imp a b => max a.sDepth b.sDepth + 1

/-- Maximum atom size bound for `BSchema.toBForm`. -/
theorem BSchema.bSize_toBForm_le (env : Nat → BForm) (S : Nat) (hS : 1 ≤ S)
    (henv : ∀ i, (env i).bSize ≤ S) :
    ∀ s : BSchema, (s.toBForm env).bSize ≤ s.sSize * S
  | .atom i => by simp only [toBForm, sSize, Nat.one_mul]; exact henv i
  | .top | .bot => by simp only [toBForm, sSize, BForm.bSize, Nat.one_mul]; exact hS
  | .neg a => by
      have ih := bSize_toBForm_le env S hS henv a
      simp only [toBForm, sSize, BForm.bSize, Nat.add_mul, Nat.one_mul]; omega
  | .and a b | .or a b | .imp a b => by
      have iha := bSize_toBForm_le env S hS henv a
      have ihb := bSize_toBForm_le env S hS henv b
      simp only [toBForm, sSize, BForm.bSize, Nat.add_mul, Nat.one_mul]; omega

/-- Depth bound for `BSchema.toBForm`. -/
theorem BSchema.bDepth_toBForm_le (env : Nat → BForm) (D : Nat)
    (henv : ∀ i, (env i).bDepth ≤ D) :
    ∀ s : BSchema, (s.toBForm env).bDepth ≤ D + s.sDepth
  | .atom i => by simp only [toBForm, sDepth, Nat.add_zero]; exact henv i
  | .top | .bot => Nat.zero_le _
  | .neg a => by
      have ih := bDepth_toBForm_le env D henv a
      simp only [toBForm, sDepth, BForm.bDepth]; omega
  | .and a b | .or a b | .imp a b => by
      have iha := bDepth_toBForm_le env D henv a
      have ihb := bDepth_toBForm_le env D henv b
      simp only [toBForm, sDepth, BForm.bDepth]; omega

private theorem dag_neg_bot {d : Nat} (hd : 5 ≤ d) : DAGDerives d 60 (.neg .bot) := by
  have h1 := dag_id (d := d) .bot (Nat.le_trans (by decide) hd)
  have h2 := axNegI_der (d := d) .bot (Nat.le_trans (by decide) hd)
  exact (h2.mp h1).mono (Nat.le_refl d) (by decide)

private theorem dag_dni {d : Nat} (A : BForm) (hd : A.bDepth + 32 ≤ d) :
    DAGDerives d (8000 * A.bSize + 12000) (.imp A (.neg (.neg A))) := by
  have h1 := axNegE_der (d := d) A (by omega)
  have h2 := dag_flip h1 (by simp only [BForm.bDepth]; omega)
  have h3 := dag_syl h2 (axNegI_der (d := d) (.neg A) (by simp only [BForm.bDepth]; omega))
    (by simp only [BForm.bDepth]; omega)
  refine h3.mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; clear * -; omega

private theorem dag_neg_imp_of_pos_neg {d s₁ s₂ : Nat} {H A B : BForm}
    (h₁ : DAGDerives d s₁ (.imp H A)) (h₂ : DAGDerives d s₂ (.imp H (.neg B)))
    (hd : max H.bDepth (max A.bDepth B.bDepth) + 36 ≤ d) :
    DAGDerives d (s₁ + s₂ + 24000 * (H.bSize + A.bSize + B.bSize) + 32000)
      (.imp H (.neg (.imp A B))) := by
  have hnegE := axNegE_der (d := d) B (by omega)
  have hnb := dag_syl h₂ hnegE (by simp only [BForm.bDepth]; omega)
  have ⟨hds, hss⟩ := tfImpSyl_bounds A B .bot
  have hsylB := DAGDerives.ofTree (d := d) (tfImpSyl A B .bot)
    (by simp only [BForm.bDepth] at hds; omega)
    (by simp only [BForm.bSize] at hss; exact hss)
  have hH_ab_aBot := dag_syl hnb hsylB (by simp only [BForm.bDepth]; omega)
  have hflip1 := dag_flip hH_ab_aBot (by simp only [BForm.bDepth]; omega)
  have hS := axS_der (d := d) H A .bot (by simp only [BForm.bDepth]; omega)
  have h1 := dag_syl hflip1 hS (by simp only [BForm.bDepth]; omega)
  have h2 := (dag_flip h1 (by simp only [BForm.bDepth]; omega)).mp h₁
  have h3 := dag_flip h2 (by simp only [BForm.bDepth]; omega)
  have h4 := dag_syl h3 (axNegI_der (d := d) (.imp A B) (by simp only [BForm.bDepth]; omega))
    (by simp only [BForm.bDepth]; omega)
  refine h4.mono (Nat.le_refl d) ?_
  have hH := H.bSize_pos; have hA := A.bSize_pos; have hB := B.bSize_pos
  simp only [BForm.bSize]; clear * - hH hA hB; omega

private theorem dag_neg_or_of_neg_neg {d s₁ s₂ : Nat} {H A B : BForm}
    (h₁ : DAGDerives d s₁ (.imp H (.neg A))) (h₂ : DAGDerives d s₂ (.imp H (.neg B)))
    (hd : max H.bDepth (max A.bDepth B.bDepth) + 36 ≤ d) :
    DAGDerives d (s₁ + s₂ + 18000 * (H.bSize + A.bSize + B.bSize) + 32000)
      (.imp H (.neg (.or A B))) := by
  have ha := dag_syl h₁ (axNegE_der (d := d) A (by omega)) (by simp only [BForm.bDepth]; omega)
  have hb := dag_syl h₂ (axNegE_der (d := d) B (by omega)) (by simp only [BForm.bDepth]; omega)
  have horE := axOrE_der (d := d) A B .bot (by simp only [BForm.bDepth]; omega)
  have hor := dag_apply2_under horE ha hb (by simp only [BForm.bDepth]; omega)
  have hfin := dag_syl hor (axNegI_der (d := d) (.or A B) (by simp only [BForm.bDepth]; omega))
    (by simp only [BForm.bDepth]; omega)
  refine hfin.mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; clear * -; omega

/-- Check that all atom indices appearing in a `BSchema` are strictly below `k`. -/
def BSchema.atomsLt (k : Nat) : BSchema → Bool
  | .atom i => decide (i < k)
  | .top | .bot => true
  | .neg a => a.atomsLt k
  | .and a b | .or a b | .imp a b => a.atomsLt k && b.atomsLt k

/-- Explicit depth padding for compiling a `BSchema` tautology over `< k` atoms. -/
def bschemaDepthPad (k : Nat) (s : BSchema) : Nat :=
  max (k + 2) s.sDepth + 48

/-- Explicit size multiplier for compiling a `BSchema` tautology over `< k` atoms. -/
def bschemaSizeMul (k sSize : Nat) : Nat → Nat
  | 0 => sSize * ((k + 1) * (1000 * (k + 1) + 1000) + 32000 * (3 * (k + 1) + sSize) + 40000)
  | m + 1 => 2 * bschemaSizeMul k sSize m + 80000 * (k + sSize + 6)

private theorem bschema_budget_un_step (sa sA hS S s1 : Nat)
    (h1 : s1 ≤ sa * (sA + 32000 * (hS + sa * S) + 40000)) (_h1S : 1 ≤ S) :
    s1 + 26000 * (hS + sa * S) + 34000 ≤
      (sa + 1) * (sA + 32000 * (hS + (sa + 1) * S) + 40000) := by
  have hpa : sa * (sA + 32000 * (hS + sa * S) + 40000) ≤
      sa * (sA + 32000 * (hS + (sa + 1) * S) + 40000) :=
    Nat.mul_le_mul_left sa (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right S (Nat.le_succ sa)) hS)) _) _)
  have htail : 26000 * (hS + sa * S) + 34000 ≤ sA + 32000 * (hS + (sa + 1) * S) + 40000 := by
    have hm : 26000 * (hS + sa * S) ≤ 32000 * (hS + (sa + 1) * S) :=
      Nat.mul_le_mul (by decide) (Nat.add_le_add_left (Nat.mul_le_mul_right S (Nat.le_succ sa)) hS)
    exact Nat.le_trans (Nat.add_le_add hm (by decide : 34000 ≤ 40000))
      (Nat.add_le_add_right (Nat.le_add_left _ sA) 40000)
  rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc s1]
  exact Nat.add_le_add (Nat.le_trans h1 hpa) htail

private theorem bschema_budget_bin_step (sa sb sA hS S s1 s2 : Nat)
    (h1 : s1 ≤ sa * (sA + 32000 * (hS + sa * S) + 40000))
    (h2 : s2 ≤ sb * (sA + 32000 * (hS + sb * S) + 40000)) (_h1S : 1 ≤ S) :
    s1 + s2 + 26000 * (hS + sa * S + sb * S) + 34000 ≤
      (sa + sb + 1) * (sA + 32000 * (hS + (sa + sb + 1) * S) + 40000) := by
  have hpa : s1 ≤ sa * (sA + 32000 * (hS + (sa + sb + 1) * S) + 40000) :=
    Nat.le_trans h1 (Nat.mul_le_mul_left sa (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right S le_add3_1) hS)) _) _))
  have hpb : s2 ≤ sb * (sA + 32000 * (hS + (sa + sb + 1) * S) + 40000) :=
    Nat.le_trans h2 (Nat.mul_le_mul_left sb (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right S le_add3_2) hS)) _) _))
  have hS_exp : (sa + sb + 1) * S = sa * S + sb * S + S := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  have htail : 26000 * (hS + sa * S + sb * S) + 34000 ≤
      sA + 32000 * (hS + (sa + sb + 1) * S) + 40000 := by
    rw [hS_exp]
    have hm : 26000 * (hS + sa * S + sb * S) ≤ 32000 * (hS + (sa * S + sb * S + S)) :=
      Nat.mul_le_mul (by decide) (by rw [Nat.add_assoc hS]; exact Nat.add_le_add_left (Nat.le_add_right _ S) hS)
    exact Nat.le_trans (Nat.add_le_add hm (by decide : 34000 ≤ 40000))
      (Nat.add_le_add_right (Nat.le_add_left _ sA) 40000)
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.add_assoc (s1 + s2)]
  exact Nat.add_le_add (Nat.add_le_add hpa hpb) htail

/-- Single-valuation evaluation of any `BSchema` inside `DAGDerives`: if every atom `i < k` is
decided under context `H` according to `v i`, then `s.toBForm env` is decided under `H` according
to `s.eval v`, with depth `≤ max H.bDepth (D + s.sDepth) + 40` and size linear in `H.bSize + S`. -/
theorem dag_eval_bschema (k : Nat) (env : Nat → BForm) (v : Nat → Bool) (H : BForm)
    (D S d sAtom : Nat) (hS : 1 ≤ S)
    (hD : ∀ i, (env i).bDepth ≤ D) (hSz : ∀ i, (env i).bSize ≤ S)
    (hatom : ∀ i, i < k → DAGDerives d sAtom (.imp H (if v i then env i else .neg (env i)))) :
    ∀ s : BSchema, s.atomsLt k = true → max H.bDepth (D + s.sDepth) + 40 ≤ d →
      DAGDerives d (s.sSize * (sAtom + 32000 * (H.bSize + s.sSize * S) + 40000))
        (.imp H (if s.eval v then s.toBForm env else .neg (s.toBForm env)))
  | .atom i, hlt, _ =>
      (hatom i (by simpa [BSchema.atomsLt] using hlt)).mono (Nat.le_refl d)
        (by simp only [BSchema.sSize, Nat.one_mul]
            exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  | .top, _, hd => by
      dsimp only [BSchema.sDepth] at hd
      have h1 := dag_weaken H (axTop_der d) (by simp only [BForm.bDepth]; omega)
      refine h1.mono (Nat.le_refl d) ?_
      simp only [BSchema.sSize, BForm.bSize, Nat.one_mul]; omega
  | .bot, _, hd => by
      dsimp only [BSchema.sDepth] at hd
      have h1 := dag_weaken H (dag_neg_bot (d := d) (by omega)) (by simp only [BForm.bDepth]; omega)
      refine h1.mono (Nat.le_refl d) ?_
      simp only [BSchema.sSize, BForm.bSize, Nat.one_mul]; omega
  | .neg a, hlt, hd => by
      dsimp only [BSchema.sDepth] at hd
      have hda := a.bDepth_toBForm_le env D hD
      have hsa := a.bSize_toBForm_le env S hS hSz
      have iha := dag_eval_bschema k env v H D S d sAtom hS hD hSz hatom a hlt (by omega)
      have hbud := bschema_budget_un_step a.sSize sAtom H.bSize S
        (a.sSize * (sAtom + 32000 * (H.bSize + a.sSize * S) + 40000)) (Nat.le_refl _) hS
      dsimp only [BSchema.sSize]
      cases hv : a.eval v
      · simp only [BSchema.eval, hv, Bool.not_false, ↓reduceIte, BSchema.toBForm] at iha ⊢
        exact iha.mono (Nat.le_refl d)
          (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hbud)
      · simp only [BSchema.eval, hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          BSchema.toBForm] at iha ⊢
        have hdni := dag_dni (d := d) (a.toBForm env) (by omega)
        have h1 := dag_syl iha hdni (by simp only [BForm.bDepth]; omega)
        refine h1.mono (Nat.le_refl d) (Nat.le_trans ?_ hbud)
        simp only [BForm.bSize]; clear * - hsa hS; omega
  | .and a b, hlt, hd => by
      dsimp only [BSchema.sDepth] at hd
      have hlt' : a.atomsLt k = true ∧ b.atomsLt k = true := by
        simpa [BSchema.atomsLt, Bool.and_eq_true] using hlt
      have hda := a.bDepth_toBForm_le env D hD; have hdb := b.bDepth_toBForm_le env D hD
      have hsa := a.bSize_toBForm_le env S hS hSz; have hsb := b.bSize_toBForm_le env S hS hSz
      have iha := dag_eval_bschema k env v H D S d sAtom hS hD hSz hatom a hlt'.1 (by omega)
      have ihb := dag_eval_bschema k env v H D S d sAtom hS hD hSz hatom b hlt'.2 (by omega)
      dsimp only [BSchema.sSize]
      cases hva : a.eval v
      · simp only [BSchema.eval, hva, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          BSchema.toBForm] at iha ⊢
        have hEL := axAndEL_der (d := d) (a.toBForm env) (b.toBForm env) (by omega)
        have h1 := dag_syl iha (dag_contra hEL (by simp only [BForm.bDepth]; omega))
          (by simp only [BForm.bDepth]; omega)
        refine h1.mono (Nat.le_refl d) (Nat.le_trans ?_ (bschema_budget_bin_step a.sSize b.sSize
          sAtom H.bSize S _ 0 (Nat.le_refl _) (Nat.zero_le _) hS))
        simp only [BForm.bSize]; clear * - hsa hsb hS; omega
      · cases hvb : b.eval v <;>
          simp only [BSchema.eval, hva, hvb, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            BSchema.toBForm] at iha ihb ⊢
        · have hER := axAndER_der (d := d) (a.toBForm env) (b.toBForm env) (by omega)
          have h1 := dag_syl ihb (dag_contra hER (by simp only [BForm.bDepth]; omega))
            (by simp only [BForm.bDepth]; omega)
          refine h1.mono (Nat.le_refl d) (Nat.le_trans ?_ (bschema_budget_bin_step a.sSize b.sSize
            sAtom H.bSize S 0 _ (Nat.zero_le _) (Nat.le_refl _) hS))
          simp only [BForm.bSize]; clear * - hsa hsb hS; omega
        · have h1 := dag_andI_under iha ihb (by omega)
          refine h1.mono (Nat.le_refl d) (Nat.le_trans ?_ (bschema_budget_bin_step a.sSize b.sSize
            sAtom H.bSize S _ _ (Nat.le_refl _) (Nat.le_refl _) hS))
          clear * - hsa hsb hS; omega
  | .or a b, hlt, hd => by
      dsimp only [BSchema.sDepth] at hd
      have hlt' : a.atomsLt k = true ∧ b.atomsLt k = true := by
        simpa [BSchema.atomsLt, Bool.and_eq_true] using hlt
      have hda := a.bDepth_toBForm_le env D hD; have hdb := b.bDepth_toBForm_le env D hD
      have hsa := a.bSize_toBForm_le env S hS hSz; have hsb := b.bSize_toBForm_le env S hS hSz
      have iha := dag_eval_bschema k env v H D S d sAtom hS hD hSz hatom a hlt'.1 (by omega)
      have ihb := dag_eval_bschema k env v H D S d sAtom hS hD hSz hatom b hlt'.2 (by omega)
      dsimp only [BSchema.sSize]
      cases hva : a.eval v
      · cases hvb : b.eval v <;>
          simp only [BSchema.eval, hva, hvb, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
            BSchema.toBForm] at iha ihb ⊢
        · have h1 := dag_neg_or_of_neg_neg iha ihb (by omega)
          refine h1.mono (Nat.le_refl d) (Nat.le_trans ?_ (bschema_budget_bin_step a.sSize b.sSize
            sAtom H.bSize S _ _ (Nat.le_refl _) (Nat.le_refl _) hS))
          clear * - hsa hsb hS; omega
        · have hIR := axOrIR_der (d := d) (a.toBForm env) (b.toBForm env) (by omega)
          have h1 := dag_syl ihb hIR (by simp only [BForm.bDepth]; omega)
          refine h1.mono (Nat.le_refl d) (Nat.le_trans ?_ (bschema_budget_bin_step a.sSize b.sSize
            sAtom H.bSize S 0 _ (Nat.zero_le _) (Nat.le_refl _) hS))
          simp only [BForm.bSize]; clear * - hsa hsb hS; omega
      · simp only [BSchema.eval, hva, Bool.true_or, ↓reduceIte, BSchema.toBForm] at iha ⊢
        have hIL := axOrIL_der (d := d) (a.toBForm env) (b.toBForm env) (by omega)
        have h1 := dag_syl iha hIL (by simp only [BForm.bDepth]; omega)
        refine h1.mono (Nat.le_refl d) (Nat.le_trans ?_ (bschema_budget_bin_step a.sSize b.sSize
          sAtom H.bSize S _ 0 (Nat.le_refl _) (Nat.zero_le _) hS))
        simp only [BForm.bSize]; clear * - hsa hsb hS; omega
  | .imp a b, hlt, hd => by
      dsimp only [BSchema.sDepth] at hd
      have hlt' : a.atomsLt k = true ∧ b.atomsLt k = true := by
        simpa [BSchema.atomsLt, Bool.and_eq_true] using hlt
      have hda := a.bDepth_toBForm_le env D hD; have hdb := b.bDepth_toBForm_le env D hD
      have hsa := a.bSize_toBForm_le env S hS hSz; have hsb := b.bSize_toBForm_le env S hS hSz
      have iha := dag_eval_bschema k env v H D S d sAtom hS hD hSz hatom a hlt'.1 (by omega)
      have ihb := dag_eval_bschema k env v H D S d sAtom hS hD hSz hatom b hlt'.2 (by omega)
      dsimp only [BSchema.sSize]
      cases hvb : b.eval v
      · cases hva : a.eval v <;>
          simp only [BSchema.eval, hva, hvb, Bool.not_false, Bool.not_true, Bool.true_or,
            Bool.false_or, Bool.false_eq_true, ↓reduceIte, BSchema.toBForm] at iha ihb ⊢
        · have hnef := DAGDerives.ofTree (d := d) (tfNegExFalso (a.toBForm env) (b.toBForm env))
            (Nat.le_trans (tfNegExFalso_depth _ _) (by omega)) (tfNegExFalso_size _ _)
          have h1 := dag_syl iha hnef (by simp only [BForm.bDepth]; omega)
          refine h1.mono (Nat.le_refl d) (Nat.le_trans ?_ (bschema_budget_bin_step a.sSize b.sSize
            sAtom H.bSize S _ 0 (Nat.le_refl _) (Nat.zero_le _) hS))
          simp only [BForm.bSize]; clear * - hsa hsb hS; omega
        · have h1 := dag_neg_imp_of_pos_neg iha ihb (by omega)
          refine h1.mono (Nat.le_refl d) (Nat.le_trans ?_ (bschema_budget_bin_step a.sSize b.sSize
            sAtom H.bSize S _ _ (Nat.le_refl _) (Nat.le_refl _) hS))
          clear * - hsa hsb hS; omega
      · simp only [BSchema.eval, hvb, Bool.or_true, ↓reduceIte, BSchema.toBForm] at ihb ⊢
        have hK := axK_der (d := d) (b.toBForm env) (a.toBForm env) (by omega)
        have h1 := dag_syl ihb hK (by simp only [BForm.bDepth]; omega)
        refine h1.mono (Nat.le_refl d) (Nat.le_trans ?_ (bschema_budget_bin_step a.sSize b.sSize
          sAtom H.bSize S 0 _ (Nat.zero_le _) (Nat.le_refl _) hS))
        simp only [BForm.bSize]; clear * - hsa hsb hS; omega

private theorem bschema_hat_step {d sA k m D S : Nat} {H : BForm} {env : Nat → BForm}
    {v : Nat → Bool} (_hS : 1 ≤ S) (hD : ∀ i, (env i).bDepth ≤ D) (hSz : ∀ i, (env i).bSize ≤ S)
    (hHD : H.bDepth ≤ D + (k - (m + 1)) + 1)
    (hHS : H.bSize ≤ 3 * ((k + 1) * S))
    (hsA : sA + 900 * ((k + 1) * S) + 900 ≤ (k - m + 1) * (1000 * ((k + 1) * S) + 1000))
    (hpad : D + k + 40 ≤ d)
    (hat : ∀ i, m + 1 ≤ i → i < k → DAGDerives d sA (.imp H (if v i then env i else .neg (env i))))
    (bVal : Bool) :
    ∀ i, m ≤ i → i < k →
      DAGDerives d ((k - m + 1) * (1000 * ((k + 1) * S) + 1000))
        (.imp (.and H (if bVal then env m else .neg (env m)))
          (if (if i = m then bVal else v i) then env i else .neg (env i))) := by
  intro i hi hik
  let litB := if bVal then env m else .neg (env m)
  let v' : Nat → Bool := fun i => if i = m then bVal else v i
  change DAGDerives d ((k - m + 1) * (1000 * ((k + 1) * S) + 1000))
    (.imp (.and H litB) (if v' i then env i else .neg (env i)))
  have h1S : S ≤ (k + 1) * S := Nat.le_mul_of_pos_left S (Nat.succ_pos k)
  have hkpos : 1000 * ((k + 1) * S) + 1000 ≤ (k - m + 1) * (1000 * ((k + 1) * S) + 1000) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hAD : (env m).bDepth ≤ D := hD m
  have hAS : (env m).bSize ≤ S := hSz m
  have hlitD : litB.bDepth ≤ D + 1 := by
    cases bVal <;> simp only [litB, BForm.bDepth, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hlitS : litB.bSize ≤ S + 1 := by
    cases bVal <;> simp only [litB, BForm.bSize, Bool.false_eq_true, ↓reduceIte] <;> omega
  by_cases him : i = m
  · subst him; simp only [v', ↓reduceIte]
    have hER := axAndER_der (d := d) H litB (by omega)
    refine hER.mono (Nat.le_refl d) ?_
    cases bVal <;> simp only [litB, BForm.bSize, Bool.false_eq_true, ↓reduceIte] <;>
      clear * - h1S hAS hHS hkpos <;> omega
  · have hge : m + 1 ≤ i := Nat.lt_of_le_of_ne hi (Ne.symm him)
    have hv : v' i = v i := by simp only [v', him, ↓reduceIte]
    rw [hv]
    have hEL := axAndEL_der (d := d) H litB (by omega)
    have hiD : (env i).bDepth ≤ D := hD i
    have hiS : (env i).bSize ≤ S := hSz i
    have h1 := dag_syl hEL (hat i hge hik) (by
      cases v i <;> simp only [↓reduceIte, Bool.false_eq_true, BForm.bDepth] <;> omega)
    refine h1.mono (Nat.le_refl d) ?_
    cases v i <;> simp only [↓reduceIte, Bool.false_eq_true, BForm.bSize] <;>
      clear * - h1S hAS hlitS hiS hHS hsA <;> omega

private theorem bschema_taut_base_arith (k sS S sA hS_sz : Nat) (h1S : 1 ≤ S)
    (hHS : hS_sz ≤ (k + 1) * (S + 2))
    (hsA : sA ≤ (k + 1) * (1000 * ((k + 1) * S) + 1000)) :
    sA + 32000 * (hS_sz + sS * S) + 40000 ≤
      ((k + 1) * (1000 * (k + 1) + 1000) + 32000 * (3 * (k + 1) + sS) + 40000) * S := by
  have h1 : 1000 * ((k + 1) * S) + 1000 ≤ (1000 * (k + 1) + 1000) * S := by
    rw [Nat.add_mul (1000 * (k + 1)) 1000 S, Nat.mul_assoc 1000 (k + 1) S]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right 1000 h1S) _
  have h2 : sA ≤ (k + 1) * (1000 * (k + 1) + 1000) * S := by
    have hm := Nat.mul_le_mul_left (k + 1) h1
    rw [← Nat.mul_assoc (k + 1)] at hm; exact Nat.le_trans hsA hm
  have h3 : hS_sz ≤ 3 * (k + 1) * S := by
    have hm := Nat.mul_le_mul_left (k + 1) (by omega : S + 2 ≤ 3 * S)
    rw [Nat.mul_left_comm (k + 1) 3 S, ← Nat.mul_assoc 3 (k + 1) S] at hm
    exact Nat.le_trans hHS hm
  have h32 : 32000 * (3 * (k + 1) + sS) * S =
      32000 * (3 * (k + 1) * S) + 32000 * (sS * S) := by
    rw [Nat.mul_add 32000, Nat.add_mul, Nat.mul_assoc 32000, Nat.mul_assoc 32000]
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_add 32000 hS_sz, h32]
  clear * - h1S h2 h3; omega

private theorem bschema_taut_step_arith (M k sS S sA sH sF : Nat)
    (h1S : 1 ≤ S) (hA : sA ≤ S) (hH : sH ≤ 3 * (k * S) + 3 * S) (hF : sF ≤ sS * S) :
    M + 700 * (sH + sA + sF) + 1000 + 2410 * (sH + sA + sF) + 3220 +
      (M + 700 * (sH + (sA + 1) + sF) + 1000 + 2410 * (sH + (sA + 1) + sF) + 3220) +
      13000 * (sA + (sH + sF + 1)) + 22000 ≤
    2 * M + (80000 * (k * S) + 80000 * (sS * S) + 480000 * S) := by
  omega

/-- Recursive case-splitting helper for `dag_bschema_taut`: resolves the first `m ≤ k` atoms of
`s` given context `H` deciding all atoms in `[m, k)`. -/
private theorem dag_bschema_taut_aux (k : Nat) (s : BSchema) (hlt : s.atomsLt k = true)
    (htaut : ∀ v : Nat → Bool, s.eval v = true) :
    ∀ (m : Nat), m ≤ k → ∀ (env : Nat → BForm) (D S d : Nat) (H : BForm)
      (v : Nat → Bool) (sA : Nat), 1 ≤ S →
      (∀ i, (env i).bDepth ≤ D) → (∀ i, (env i).bSize ≤ S) →
      H.bDepth ≤ D + (k - m) + 1 → H.bSize ≤ (k - m + 1) * (S + 2) →
      sA ≤ (k - m + 1) * (1000 * ((k + 1) * S) + 1000) →
      (∀ i, m ≤ i → i < k → DAGDerives d sA (.imp H (if v i then env i else .neg (env i)))) →
      D + bschemaDepthPad k s ≤ d →
      DAGDerives d (bschemaSizeMul k s.sSize m * S) (.imp H (s.toBForm env))
  | 0, _, env, D, S, d, H, v, sA, hS, hD, hSz, hHD, hHS, hsA, hat, hd => by
      have h1 := dag_eval_bschema k env v H D S d sA hS hD hSz
        (fun i hik => hat i (Nat.zero_le i) hik) s hlt
        (by dsimp only [bschemaDepthPad] at hd; omega)
      rw [htaut v] at h1; simp only [↓reduceIte] at h1
      refine h1.mono (Nat.le_refl d) ?_
      rw [Nat.sub_zero] at hHS hsA
      have hfin := Nat.mul_le_mul_left s.sSize
        (bschema_taut_base_arith k s.sSize S sA H.bSize hS hHS hsA)
      dsimp only [bschemaSizeMul]
      rwa [← Nat.mul_assoc] at hfin
  | m + 1, hm, env, D, S, d, H, v, sA, hS, hD, hSz, hHD, hHS, hsA, hat, hd => by
      let A := env m
      have hAD : A.bDepth ≤ D := hD m
      have hAS : A.bSize ≤ S := hSz m
      have hSD := s.bDepth_toBForm_le env D hD
      have hSS := s.bSize_toBForm_le env S hS hSz
      have hkm : k - m = k - (m + 1) + 1 := by omega
      let HT := BForm.and H A
      let HF := BForm.and H (.neg A)
      have hHTD : HT.bDepth ≤ D + (k - m) + 1 := by dsimp only [HT, BForm.bDepth]; omega
      have hHFD : HF.bDepth ≤ D + (k - m) + 1 := by dsimp only [HF, BForm.bDepth]; omega
      have hHTS : HT.bSize ≤ (k - m + 1) * (S + 2) := by
        dsimp only [HT, BForm.bSize]; rw [hkm, Nat.add_assoc, Nat.add_mul, Nat.one_mul]; omega
      have hHFS : HF.bSize ≤ (k - m + 1) * (S + 2) := by
        dsimp only [HF, BForm.bSize]; rw [hkm, Nat.add_assoc, Nat.add_mul, Nat.one_mul]; omega
      have hHS_lin : H.bSize ≤ 3 * ((k + 1) * S) := by
        have h0 : (k - (m + 1) + 1) * (S + 2) ≤ (k + 1) * (3 * S) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : (k + 1) * (3 * S) = 3 * ((k + 1) * S) := by rw [Nat.mul_left_comm]
        omega
      let sA' := (k - m + 1) * (1000 * ((k + 1) * S) + 1000)
      have hsA_step : sA + 900 * ((k + 1) * S) + 900 ≤ sA' := by
        have hexp : sA' = (k - (m + 1) + 1) * (1000 * ((k + 1) * S) + 1000) +
            (1000 * ((k + 1) * S) + 1000) := by
          dsimp only [sA']; rw [hkm, Nat.add_mul, Nat.one_mul]
        clear * - hsA hexp; omega
      have hpad : D + bschemaDepthPad k s ≤ d := hd
      have hd_pad : D + max (k + 2) s.sDepth + 48 ≤ d := hd
      have hd_k40 : D + k + 40 ≤ d := by omega
      have hatT := bschema_hat_step hS hD hSz hHD hHS_lin hsA_step hd_k40 hat true
      have hatF := bschema_hat_step hS hD hSz hHD hHS_lin hsA_step hd_k40 hat false
      have hT := dag_bschema_taut_aux k s hlt htaut m (by omega) env D S d HT _ sA'
        hS hD hSz hHTD hHTS (Nat.le_refl sA') hatT hpad
      have hF := dag_bschema_taut_aux k s hlt htaut m (by omega) env D S d HF _ sA'
        hS hD hSz hHFD hHFS (Nat.le_refl sA') hatF hpad
      have hTc := dag_flip (dag_curry hT (by omega)) (by omega)
      have hFc := dag_flip (dag_curry hF (by simp only [BForm.bDepth]; omega))
        (by simp only [BForm.bDepth]; omega)
      have hfin := dag_caseSplit hTc hFc (by simp only [BForm.bDepth]; omega)
      refine hfin.mono (Nat.le_refl d) ?_
      dsimp only [bschemaSizeMul]
      have h2m : (2 * bschemaSizeMul k s.sSize m + 80000 * (k + s.sSize + 6)) * S =
          2 * (bschemaSizeMul k s.sSize m * S) +
            (80000 * (k * S) + 80000 * (s.sSize * S) + 480000 * S) := by
        rw [Nat.add_mul, Nat.mul_assoc 2, Nat.mul_add 80000, Nat.mul_add 80000,
          Nat.add_mul, Nat.add_mul, Nat.mul_assoc 80000 k S, Nat.mul_assoc 80000 s.sSize S]
      have hH_exp : 3 * ((k + 1) * S) = 3 * (k * S) + 3 * S := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
      rw [h2m]; rw [hH_exp] at hHS_lin
      simp only [BForm.bSize]
      exact bschema_taut_step_arith (bschemaSizeMul k s.sSize m * S) k s.sSize S A.bSize H.bSize
        (s.toBForm env).bSize hS hAS hHS_lin hSS

/-- Automated, choice-free propositional tautology compiler `dag_bschema_taut`: any `BSchema`
tautology over atoms `< k` compiles constructively into `DAGDerives` with depth
`D + bschemaDepthPad k s` and size `bschemaSizeMul k s.sSize k * S + s.sSize * S + 20`. -/
theorem dag_bschema_taut (k : Nat) (s : BSchema) (hlt : s.atomsLt k = true)
    (htaut : ∀ v : Nat → Bool, s.eval v = true)
    (env : Nat → BForm) (D S d : Nat) (hS : 1 ≤ S)
    (hD : ∀ i, (env i).bDepth ≤ D) (hSz : ∀ i, (env i).bSize ≤ S)
    (hd : D + bschemaDepthPad k s ≤ d) :
    DAGDerives d (bschemaSizeMul k s.sSize k * S + s.sSize * S + 20) (s.toBForm env) := by
  have htop := dag_bschema_taut_aux k s hlt htaut k (Nat.le_refl k) env D S d .top
    (fun _ => false) 0 hS hD hSz (by simp only [BForm.bDepth]; omega)
    (by simp only [BForm.bSize, Nat.sub_self]; omega) (Nat.zero_le _)
    (fun i hi hik => absurd hi (Nat.not_le.mpr hik)) hd
  have hax := axTop_der d
  have hSS := s.bSize_toBForm_le env S hS hSz
  exact (htop.mp hax).mono (Nat.le_refl d)
    (by rw [Nat.add_assoc (bschemaSizeMul k s.sSize k * S) 1]
        exact Nat.add_le_add_left (Nat.add_comm 1 _ ▸ Nat.add_le_add hSS (by decide : 1 ≤ 20)) _)

/-! ### 1.2: Schematic Rules, Congruence, `ite`, and Balanced `bBigAnd`/`balOr` Calculus -/

/-- List-indexed metavariable environment for `BSchema.toBForm`. -/
def bformEnvOf (fs : List BForm) (i : Nat) : BForm :=
  fs.getD i .bot

/-- Monotone uniform size multiplier covering all fixed-arity `BSchema` rules with `≤ 4` atoms
and AST size `≤ 48`. -/
def cDAGRule : Nat :=
  bschemaSizeMul 4 48 4 + 2000

private theorem bschemaSizeMul_mono : ∀ {k₁ k₂ n₁ n₂ m₁ m₂ : Nat},
    k₁ ≤ k₂ → n₁ ≤ n₂ → m₁ ≤ m₂ →
    bschemaSizeMul k₁ n₁ m₁ ≤ bschemaSizeMul k₂ n₂ m₂
  | k₁, k₂, n₁, n₂, 0, 0, hk, hn, _ => by
      dsimp only [bschemaSizeMul]
      refine Nat.mul_le_mul hn ?_
      have h1 : (k₁ + 1) * (1000 * (k₁ + 1) + 1000) ≤ (k₂ + 1) * (1000 * (k₂ + 1) + 1000) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
  | k₁, k₂, n₁, n₂, 0, m₂ + 1, hk, hn, _ => by
      have ih := bschemaSizeMul_mono hk hn (Nat.zero_le m₂)
      change bschemaSizeMul k₁ n₁ 0 ≤ 2 * bschemaSizeMul k₂ n₂ m₂ + 80000 * (k₂ + n₂ + 6)
      omega
  | _, _, _, _, m₁ + 1, 0, _, _, hm => by omega
  | k₁, k₂, n₁, n₂, m₁ + 1, m₂ + 1, hk, hn, hm => by
      have ih := bschemaSizeMul_mono hk hn (by omega : m₁ ≤ m₂)
      dsimp only [bschemaSizeMul]; omega

/-- Decidable tautology checker for `BSchema` formulas over atoms `{0, 1, 2, 3}`. -/
def BSchema.isTaut4 (s : BSchema) : Bool :=
  (List.range 16).all (fun m => s.eval (fun i => (m / 2 ^ i) % 2 == 1))

private theorem BSchema.eval_congr_lt4 (s : BSchema) (hlt : s.atomsLt 4 = true)
    (v₁ v₂ : Nat → Bool) (h : ∀ i < 4, v₁ i = v₂ i) : s.eval v₁ = s.eval v₂ := by
  induction s with
  | atom i =>
      simp only [BSchema.atomsLt, decide_eq_true_eq] at hlt
      exact h i hlt
  | bot => rfl
  | top => rfl
  | neg a iha => simp only [BSchema.eval, iha hlt]
  | and a b iha ihb =>
      simp only [BSchema.atomsLt, Bool.and_eq_true] at hlt
      simp only [BSchema.eval, iha hlt.1, ihb hlt.2]
  | or a b iha ihb =>
      simp only [BSchema.atomsLt, Bool.and_eq_true] at hlt
      simp only [BSchema.eval, iha hlt.1, ihb hlt.2]
  | imp a b iha ihb =>
      simp only [BSchema.atomsLt, Bool.and_eq_true] at hlt
      simp only [BSchema.eval, iha hlt.1, ihb hlt.2]

/-- Soundness of `BSchema.isTaut4`: every valuation satisfies `s`. -/
theorem BSchema.eval_eq_true_of_isTaut4 (s : BSchema) (hlt : s.atomsLt 4 = true)
    (ht : s.isTaut4 = true) (v : Nat → Bool) : s.eval v = true := by
  let b (i : Nat) : Nat := if v i then 1 else 0
  let m : Nat := b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3
  have hm : m < 16 := by
    have h0 : b 0 ≤ 1 := by dsimp [b]; split <;> omega
    have h1 : b 1 ≤ 1 := by dsimp [b]; split <;> omega
    have h2 : b 2 ≤ 1 := by dsimp [b]; split <;> omega
    have h3 : b 3 ≤ 1 := by dsimp [b]; split <;> omega
    omega
  have hev := List.all_eq_true.mp ht m (List.mem_range.mpr hm)
  rw [s.eval_congr_lt4 hlt v (fun i => (m / 2 ^ i) % 2 == 1)]
  · exact hev
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;>
      cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3 <;>
      simp [m, b, h0, h1, h2, h3]

/-- Generic schematic tautology rule over `≤ 4` atoms (`s.sSize ≤ 48`, `s.sDepth ≤ 12`). -/
theorem dag_rule4 (s : BSchema) (hlt : s.atomsLt 4 = true)
    (hsz : s.sSize ≤ 48) (hdep : s.sDepth ≤ 12)
    (htaut : s.isTaut4 = true)
    (fs : List BForm) (D S d : Nat) (hS : 1 ≤ S)
    (hD : ∀ φ ∈ fs, φ.bDepth ≤ D) (hSz : ∀ φ ∈ fs, φ.bSize ≤ S)
    (hd : D + 60 ≤ d) :
    DAGDerives d (cDAGRule * S) (s.toBForm (bformEnvOf fs)) := by
  have henvD : ∀ i, (bformEnvOf fs i).bDepth ≤ D := fun i => by
    dsimp only [bformEnvOf]
    by_cases hi : i < fs.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hD _ (List.getElem_mem hi)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      exact Nat.zero_le D
  have henvS : ∀ i, (bformEnvOf fs i).bSize ≤ S := fun i => by
    dsimp only [bformEnvOf]
    by_cases hi : i < fs.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hSz _ (List.getElem_mem hi)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      exact hS
  have h1 := dag_bschema_taut 4 s hlt (s.eval_eq_true_of_isTaut4 hlt htaut)
    (bformEnvOf fs) D S d hS henvD henvS (by dsimp only [bschemaDepthPad]; omega)
  refine h1.mono (Nat.le_refl d) ?_
  have hm := bschemaSizeMul_mono (Nat.le_refl 4) hsz (Nat.le_refl 4)
  have hmS := Nat.mul_le_mul_right S hm
  have hsS : s.sSize * S + 20 ≤ 2000 * S := by
    have := Nat.mul_le_mul_right S hsz; omega
  dsimp only [cDAGRule]; rw [Nat.add_mul]; omega

/-- Helper: `cDAGRule` is at least `2000`. -/
theorem cDAGRule_ge_2000 : 2000 ≤ cDAGRule := by
  dsimp only [cDAGRule]; omega

/-- Helper: `bSumSize [a, b]` equals `a.bSize + b.bSize`. -/
private theorem env_list2_bounds (A B : BForm) :
    (∀ φ ∈ [A, B], φ.bDepth ≤ max A.bDepth B.bDepth) ∧
    (∀ φ ∈ [A, B], φ.bSize ≤ A.bSize + B.bSize) :=
  ⟨fun _ h => (List.mem_cons.mp h).elim (· ▸ Nat.le_max_left _ _) fun h1 =>
      (List.mem_cons.mp h1).elim (· ▸ Nat.le_max_right _ _) fun h0 => (List.not_mem_nil h0).elim,
   fun _ h => (List.mem_cons.mp h).elim (· ▸ Nat.le_add_right _ _) fun h1 =>
      (List.mem_cons.mp h1).elim (· ▸ Nat.le_add_left _ _) fun h0 => (List.not_mem_nil h0).elim⟩

private theorem env_list3_bounds (A B C : BForm) :
    (∀ φ ∈ [A, B, C], φ.bDepth ≤ max A.bDepth (max B.bDepth C.bDepth)) ∧
    (∀ φ ∈ [A, B, C], φ.bSize ≤ A.bSize + B.bSize + C.bSize) :=
  ⟨fun _ h => by
      rcases List.mem_cons.mp h with rfl | h1
      · exact Nat.le_max_left _ _
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact le_maxR (Nat.le_max_left _ _)
        · rcases List.mem_cons.mp h2 with rfl | h0
          · exact le_maxR (Nat.le_max_right _ _)
          · exact False.elim (List.not_mem_nil h0),
   fun _ h => by
      rcases List.mem_cons.mp h with rfl | h1
      · exact le_add3_1
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact le_add3_2
        · rcases List.mem_cons.mp h2 with rfl | h0
          · exact le_add3_3
          · exact False.elim (List.not_mem_nil h0)⟩

private theorem env_list4_bounds (A B C E : BForm) :
    (∀ φ ∈ [A, B, C, E], φ.bDepth ≤ max (max A.bDepth B.bDepth) (max C.bDepth E.bDepth)) ∧
    (∀ φ ∈ [A, B, C, E], φ.bSize ≤ A.bSize + B.bSize + C.bSize + E.bSize) :=
  ⟨fun _ h => by
      rcases List.mem_cons.mp h with rfl | h1
      · exact le_maxL (Nat.le_max_left _ _)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact le_maxL (Nat.le_max_right _ _)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact le_maxR (Nat.le_max_left _ _)
          · rcases List.mem_cons.mp h3 with rfl | h0
            · exact le_maxR (Nat.le_max_right _ _)
            · exact False.elim (List.not_mem_nil h0),
   fun _ h => by
      rcases List.mem_cons.mp h with rfl | h1
      · exact le_add4_1
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact le_add4_2
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact le_add4_3
          · rcases List.mem_cons.mp h3 with rfl | h0
            · exact le_add4_4
            · exact False.elim (List.not_mem_nil h0)⟩

private theorem dag_rule4_u {d s₁ S D : Nat} (s : BSchema) (hlt : s.atomsLt 4 = true)
    (hsz : s.sSize ≤ 48) (hdep : s.sDepth ≤ 12) (htaut : s.isTaut4 = true)
    (fs : List BForm) (hS : 1 ≤ S) (hbD : ∀ φ ∈ fs, φ.bDepth ≤ D) (hbS : ∀ φ ∈ fs, φ.bSize ≤ S)
    {P R : BForm} (h₁ : DAGDerives d s₁ P) (ht : s.toBForm (bformEnvOf fs) = .imp P R)
    (hR : R.bSize ≤ 20 * S + 20) (hd : D + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * S + 20) R := by
  have hrule := dag_rule4 s hlt hsz hdep htaut fs D S d hS hbD hbS hd
  rw [ht] at hrule
  refine (hrule.mp h₁).mono (Nat.le_refl d) ?_
  calc cDAGRule * S + s₁ + R.bSize = s₁ + cDAGRule * S + R.bSize := by ac_rfl
    _ ≤ s₁ + cDAGRule * S + (20 * S + 20) := Nat.add_le_add_left hR _
    _ = s₁ + (cDAGRule + 20) * S + 20 := by rw [Nat.add_mul]; ac_rfl

private theorem dag_rule4_b {d s₁ s₂ S D : Nat} (s : BSchema) (hlt : s.atomsLt 4 = true)
    (hsz : s.sSize ≤ 48) (hdep : s.sDepth ≤ 12) (htaut : s.isTaut4 = true)
    (fs : List BForm) (hS : 1 ≤ S) (hbD : ∀ φ ∈ fs, φ.bDepth ≤ D) (hbS : ∀ φ ∈ fs, φ.bSize ≤ S)
    {P Q R : BForm} (h₁ : DAGDerives d s₁ P) (h₂ : DAGDerives d s₂ Q)
    (ht : s.toBForm (bformEnvOf fs) = .imp P (.imp Q R))
    (hQR : (BForm.imp Q R).bSize + R.bSize ≤ 20 * S + 20) (hd : D + 60 ≤ d) :
    DAGDerives d (s₁ + s₂ + (cDAGRule + 20) * S + 20) R := by
  have hrule := dag_rule4 s hlt hsz hdep htaut fs D S d hS hbD hbS hd
  rw [ht] at hrule
  refine ((hrule.mp h₁).mp h₂).mono (Nat.le_refl d) ?_
  calc cDAGRule * S + s₁ + (BForm.imp Q R).bSize + s₂ + R.bSize
      = s₁ + s₂ + cDAGRule * S + ((BForm.imp Q R).bSize + R.bSize) := by ac_rfl
    _ ≤ s₁ + s₂ + cDAGRule * S + (20 * S + 20) := Nat.add_le_add_left hQR _
    _ = s₁ + s₂ + (cDAGRule + 20) * S + 20 := by rw [Nat.add_mul]; ac_rfl

/-- Additive biconditional transitivity (`A ↔ B`, `B ↔ C` ⇒ `A ↔ C`) in `DAGDerives`. -/
theorem dag_iff_trans {d s₁ s₂ : Nat} {A B C : BForm}
    (h₁ : DAGDerives d s₁ (A.iff B)) (h₂ : DAGDerives d s₂ (B.iff C))
    (hd : max A.bDepth (max B.bDepth C.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + s₂ + (cDAGRule + 20) * (A.bSize + B.bSize + C.bSize) + 20) (A.iff C) := by
  let s : BSchema := .imp (.iff (.atom 0) (.atom 1)) (.imp (.iff (.atom 1) (.atom 2)) (.iff (.atom 0) (.atom 2)))
  have ⟨hbD, hbS⟩ := env_list3_bounds A B C
  exact dag_rule4_b s rfl (by decide) (by decide) (by decide) [A, B, C]
    (Nat.le_trans A.bSize_pos le_add3_1) hbD hbS h₁ h₂ rfl
    (by simp only [BForm.iff, BForm.bSize]; omega) hd

/-- Additive negation congruence (`A ↔ B` ⇒ `¬A ↔ ¬B`) in `DAGDerives`. -/
theorem dag_cong_neg {d s₁ : Nat} {A B : BForm} (h₁ : DAGDerives d s₁ (A.iff B))
    (hd : max A.bDepth B.bDepth + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * (A.bSize + B.bSize) + 20)
      (BForm.iff (.neg A) (.neg B)) := by
  let s : BSchema := .imp (.iff (.atom 0) (.atom 1)) (.iff (.neg (.atom 0)) (.neg (.atom 1)))
  have ⟨hbD, hbS⟩ := env_list2_bounds A B
  exact dag_rule4_u s rfl (by decide) (by decide) (by decide) [A, B]
    (Nat.le_trans A.bSize_pos (Nat.le_add_right _ _)) hbD hbS h₁ rfl
    (by simp only [BForm.iff, BForm.bSize]; omega) hd

/-- Additive conjunction congruence (`A₁ ↔ A₂`, `B₁ ↔ B₂` ⇒ `A₁ ∧ B₁ ↔ A₂ ∧ B₂`) in `DAGDerives`. -/
theorem dag_cong_and {d s₁ s₂ : Nat} {A₁ A₂ B₁ B₂ : BForm}
    (h₁ : DAGDerives d s₁ (A₁.iff A₂)) (h₂ : DAGDerives d s₂ (B₁.iff B₂))
    (hd : max (max A₁.bDepth A₂.bDepth) (max B₁.bDepth B₂.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + s₂ + (cDAGRule + 20) * (A₁.bSize + A₂.bSize + B₁.bSize + B₂.bSize) + 20)
      (BForm.iff (.and A₁ B₁) (.and A₂ B₂)) := by
  let s : BSchema := .imp (.iff (.atom 0) (.atom 1))
    (.imp (.iff (.atom 2) (.atom 3)) (.iff (.and (.atom 0) (.atom 2)) (.and (.atom 1) (.atom 3))))
  have ⟨hbD, hbS⟩ := env_list4_bounds A₁ A₂ B₁ B₂
  exact dag_rule4_b s rfl (by decide) (by decide) (by decide) [A₁, A₂, B₁, B₂]
    (Nat.le_trans A₁.bSize_pos le_add4_1) hbD hbS h₁ h₂ rfl
    (by simp only [BForm.iff, BForm.bSize]; omega) hd

/-- Additive disjunction congruence (`A₁ ↔ A₂`, `B₁ ↔ B₂` ⇒ `A₁ ∨ B₁ ↔ A₂ ∨ B₂`) in `DAGDerives`. -/
theorem dag_cong_or {d s₁ s₂ : Nat} {A₁ A₂ B₁ B₂ : BForm}
    (h₁ : DAGDerives d s₁ (A₁.iff A₂)) (h₂ : DAGDerives d s₂ (B₁.iff B₂))
    (hd : max (max A₁.bDepth A₂.bDepth) (max B₁.bDepth B₂.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + s₂ + (cDAGRule + 20) * (A₁.bSize + A₂.bSize + B₁.bSize + B₂.bSize) + 20)
      (BForm.iff (.or A₁ B₁) (.or A₂ B₂)) := by
  let s : BSchema := .imp (.iff (.atom 0) (.atom 1))
    (.imp (.iff (.atom 2) (.atom 3)) (.iff (.or (.atom 0) (.atom 2)) (.or (.atom 1) (.atom 3))))
  have ⟨hbD, hbS⟩ := env_list4_bounds A₁ A₂ B₁ B₂
  exact dag_rule4_b s rfl (by decide) (by decide) (by decide) [A₁, A₂, B₁, B₂]
    (Nat.le_trans A₁.bSize_pos le_add4_1) hbD hbS h₁ h₂ rfl
    (by simp only [BForm.iff, BForm.bSize]; omega) hd

/-- Additive implication congruence (`A₁ ↔ A₂`, `B₁ ↔ B₂` ⇒ `(A₁ → B₁) ↔ (A₂ → B₂)`). -/
theorem dag_cong_imp {d s₁ s₂ : Nat} {A₁ A₂ B₁ B₂ : BForm}
    (h₁ : DAGDerives d s₁ (A₁.iff A₂)) (h₂ : DAGDerives d s₂ (B₁.iff B₂))
    (hd : max (max A₁.bDepth A₂.bDepth) (max B₁.bDepth B₂.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + s₂ + (cDAGRule + 20) * (A₁.bSize + A₂.bSize + B₁.bSize + B₂.bSize) + 20)
      (BForm.iff (.imp A₁ B₁) (.imp A₂ B₂)) := by
  let s : BSchema := .imp (.iff (.atom 0) (.atom 1))
    (.imp (.iff (.atom 2) (.atom 3)) (.iff (.imp (.atom 0) (.atom 2)) (.imp (.atom 1) (.atom 3))))
  have ⟨hbD, hbS⟩ := env_list4_bounds A₁ A₂ B₁ B₂
  exact dag_rule4_b s rfl (by decide) (by decide) (by decide) [A₁, A₂, B₁, B₂]
    (Nat.le_trans A₁.bSize_pos le_add4_1) hbD hbS h₁ h₂ rfl
    (by simp only [BForm.iff, BForm.bSize]; omega) hd

/-- Additive biconditional congruence (`A₁ ↔ A₂`, `B₁ ↔ B₂` ⇒ `(A₁ ↔ B₁) ↔ (A₂ ↔ B₂)`). -/
theorem dag_cong_iff {d s₁ s₂ : Nat} {A₁ A₂ B₁ B₂ : BForm}
    (h₁ : DAGDerives d s₁ (A₁.iff A₂)) (h₂ : DAGDerives d s₂ (B₁.iff B₂))
    (hd : max (max A₁.bDepth A₂.bDepth) (max B₁.bDepth B₂.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + s₂ + (cDAGRule + 20) * (A₁.bSize + A₂.bSize + B₁.bSize + B₂.bSize) + 20)
      ((A₁.iff B₁).iff (A₂.iff B₂)) := by
  let s : BSchema := .imp (.iff (.atom 0) (.atom 1))
    (.imp (.iff (.atom 2) (.atom 3)) (.iff (.iff (.atom 0) (.atom 2)) (.iff (.atom 1) (.atom 3))))
  have ⟨hbD, hbS⟩ := env_list4_bounds A₁ A₂ B₁ B₂
  exact dag_rule4_b s rfl (by decide) (by decide) (by decide) [A₁, A₂, B₁, B₂]
    (Nat.le_trans A₁.bSize_pos le_add4_1) hbD hbS h₁ h₂ rfl
    (by have hA1 := A₁.bSize_pos; have hA2 := A₂.bSize_pos
        have hB1 := B₁.bSize_pos; have hB2 := B₂.bSize_pos
        simp only [BForm.iff, BForm.bSize]; clear * - hA1 hA2 hB1 hB2; omega) hd

/-- Conditional selection true branch: `⊢ C → (iteForm C T F ↔ T)`. -/
theorem dag_ite_true {d : Nat} (C T F : BForm)
    (hd : max C.bDepth (max T.bDepth F.bDepth) + 60 ≤ d) :
    DAGDerives d (cDAGRule * (C.bSize + T.bSize + F.bSize)) (.imp C ((iteForm C T F).iff T)) := by
  let s : BSchema := .imp (.atom 0) (.iff (.ite (.atom 0) (.atom 1) (.atom 2)) (.atom 1))
  have ⟨hbD, hbS⟩ := env_list3_bounds C T F
  exact dag_rule4 s rfl (by decide) (by decide) (by decide) [C, T, F] _ _ d
    (Nat.le_trans C.bSize_pos le_add3_1) hbD hbS hd

/-- Conditional selection false branch: `⊢ ¬C → (iteForm C T F ↔ F)`. -/
theorem dag_ite_false {d : Nat} (C T F : BForm)
    (hd : max C.bDepth (max T.bDepth F.bDepth) + 60 ≤ d) :
    DAGDerives d (cDAGRule * (C.bSize + T.bSize + F.bSize))
      (.imp (.neg C) ((iteForm C T F).iff F)) := by
  let s : BSchema := .imp (.neg (.atom 0)) (.iff (.ite (.atom 0) (.atom 1) (.atom 2)) (.atom 2))
  have ⟨hbD, hbS⟩ := env_list3_bounds C T F
  exact dag_rule4 s rfl (by decide) (by decide) (by decide) [C, T, F] _ _ d
    (Nat.le_trans C.bSize_pos le_add3_1) hbD hbS hd

/-- Constant absorption `A ↔ ⊤` ⇒ `A ∧ B ↔ B`. -/
theorem dag_and_top_left {d s₁ : Nat} {A B : BForm} (h₁ : DAGDerives d s₁ (A.iff .top))
    (hd : max A.bDepth B.bDepth + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * (A.bSize + B.bSize) + 20) ((BForm.and A B).iff B) := by
  let s : BSchema := .imp (.iff (.atom 0) .top) (.iff (.and (.atom 0) (.atom 1)) (.atom 1))
  have ⟨hbD, hbS⟩ := env_list2_bounds A B
  exact dag_rule4_u s rfl (by decide) (by decide) (by decide) [A, B]
    (Nat.le_trans A.bSize_pos (Nat.le_add_right _ _)) hbD hbS h₁ rfl
    (by simp only [BForm.iff, BForm.bSize]; omega) hd

/-- Constant absorption `A ↔ ⊥` ⇒ `A ∧ B ↔ ⊥`. -/
theorem dag_and_bot_left {d s₁ : Nat} {A B : BForm} (h₁ : DAGDerives d s₁ (A.iff .bot))
    (hd : max A.bDepth B.bDepth + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * (A.bSize + B.bSize) + 20) ((BForm.and A B).iff .bot) := by
  let s : BSchema := .imp (.iff (.atom 0) .bot) (.iff (.and (.atom 0) (.atom 1)) .bot)
  have ⟨hbD, hbS⟩ := env_list2_bounds A B
  exact dag_rule4_u s rfl (by decide) (by decide) (by decide) [A, B]
    (Nat.le_trans A.bSize_pos (Nat.le_add_right _ _)) hbD hbS h₁ rfl
    (by simp only [BForm.iff, BForm.bSize]; omega) hd

/-- Constant absorption `B ↔ ⊥` ⇒ `A ∧ B ↔ ⊥`. -/
theorem dag_and_bot_right {d s₁ : Nat} {A B : BForm} (h₁ : DAGDerives d s₁ (B.iff .bot))
    (hd : max A.bDepth B.bDepth + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * (A.bSize + B.bSize) + 20) ((BForm.and A B).iff .bot) := by
  let s : BSchema := .imp (.iff (.atom 1) .bot) (.iff (.and (.atom 0) (.atom 1)) .bot)
  have ⟨hbD, hbS⟩ := env_list2_bounds A B
  exact dag_rule4_u s rfl (by decide) (by decide) (by decide) [A, B]
    (Nat.le_trans A.bSize_pos (Nat.le_add_right _ _)) hbD hbS h₁ rfl
    (by simp only [BForm.iff, BForm.bSize]; omega) hd

/-- Constant absorption `A ↔ ⊥` ⇒ `A ∨ B ↔ B`. -/
theorem dag_or_bot_left {d s₁ : Nat} {A B : BForm} (h₁ : DAGDerives d s₁ (A.iff .bot))
    (hd : max A.bDepth B.bDepth + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * (A.bSize + B.bSize) + 20) ((BForm.or A B).iff B) := by
  let s : BSchema := .imp (.iff (.atom 0) .bot) (.iff (.or (.atom 0) (.atom 1)) (.atom 1))
  have ⟨hbD, hbS⟩ := env_list2_bounds A B
  exact dag_rule4_u s rfl (by decide) (by decide) (by decide) [A, B]
    (Nat.le_trans A.bSize_pos (Nat.le_add_right _ _)) hbD hbS h₁ rfl
    (by simp only [BForm.iff, BForm.bSize]; omega) hd

/-- Constant absorption `B ↔ ⊥` ⇒ `A ∨ B ↔ A`. -/
theorem dag_or_bot_right {d s₁ : Nat} {A B : BForm} (h₁ : DAGDerives d s₁ (B.iff .bot))
    (hd : max A.bDepth B.bDepth + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * (A.bSize + B.bSize) + 20) ((BForm.or A B).iff A) := by
  let s : BSchema := .imp (.iff (.atom 1) .bot) (.iff (.or (.atom 0) (.atom 1)) (.atom 0))
  have ⟨hbD, hbS⟩ := env_list2_bounds A B
  exact dag_rule4_u s rfl (by decide) (by decide) (by decide) [A, B]
    (Nat.le_trans A.bSize_pos (Nat.le_add_right _ _)) hbD hbS h₁ rfl
    (by simp only [BForm.iff, BForm.bSize]; omega) hd

/-- Constant `¬⊤ ↔ ⊥` and `¬⊥ ↔ ⊤` in `DAGDerives`. -/
theorem dag_neg_top_iff_bot {d : Nat} (hd : 60 ≤ d) :
    DAGDerives d cDAGRule (BForm.iff (.neg .top) .bot) := by
  let s : BSchema := .iff (.neg .top) .bot
  have ht := dag_rule4 s rfl (by decide) (by decide) (by decide) [] 0 1 d (Nat.le_refl 1)
    (fun _ h => by cases h) (fun _ h => by cases h) hd
  simpa only [s, BSchema.iff, BSchema.toBForm, BForm.iff, Nat.mul_one] using ht

/-- Constant `¬⊥ ↔ ⊤` in `DAGDerives`. -/
theorem dag_neg_bot_iff_top {d : Nat} (hd : 60 ≤ d) :
    DAGDerives d cDAGRule (BForm.iff (.neg .bot) .top) := by
  let s : BSchema := .iff (.neg .bot) .top
  have ht := dag_rule4 s rfl (by decide) (by decide) (by decide) [] 0 1 d (Nat.le_refl 1)
    (fun _ h => by cases h) (fun _ h => by cases h) hd
  simpa only [s, BSchema.iff, BSchema.toBForm, BForm.iff, Nat.mul_one] using ht

/-- Constant `⊤ ↔ ⊤`, `⊥ ↔ ⊥`, `⊤ → A ↔ A`, `⊥ → A ↔ ⊤` helper: lift `A ↔ B` onto the LHS of an
implication (`A ↔ B`, `A → C` ⇒ `B → C`). -/
theorem dag_imp_of_iff_left {d s₁ s₂ : Nat} {A B C : BForm}
    (h₁ : DAGDerives d s₁ (A.iff B)) (h₂ : DAGDerives d s₂ (.imp A C))
    (hd : max A.bDepth (max B.bDepth C.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + s₂ + (cDAGRule + 20) * (A.bSize + B.bSize + C.bSize) + 20) (.imp B C) := by
  let s : BSchema := .imp (.iff (.atom 0) (.atom 1)) (.imp (.imp (.atom 0) (.atom 2)) (.imp (.atom 1) (.atom 2)))
  have ⟨hbD, hbS⟩ := env_list3_bounds A B C
  exact dag_rule4_b s rfl (by decide) (by decide) (by decide) [A, B, C]
    (Nat.le_trans A.bSize_pos le_add3_1) hbD hbS h₁ h₂ rfl
    (by simp only [BForm.bSize]; omega) hd

/-- Lift `A ↔ B` onto the RHS of an implication (`A ↔ B`, `C → A` ⇒ `C → B`). -/
theorem dag_imp_of_iff_right {d s₁ s₂ : Nat} {A B C : BForm}
    (h₁ : DAGDerives d s₁ (A.iff B)) (h₂ : DAGDerives d s₂ (.imp C A))
    (hd : max A.bDepth (max B.bDepth C.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + s₂ + (cDAGRule + 20) * (A.bSize + B.bSize + C.bSize) + 20) (.imp C B) := by
  let s : BSchema := .imp (.iff (.atom 0) (.atom 1)) (.imp (.imp (.atom 2) (.atom 0)) (.imp (.atom 2) (.atom 1)))
  have ⟨hbD, hbS⟩ := env_list3_bounds A B C
  exact dag_rule4_b s rfl (by decide) (by decide) (by decide) [A, B, C]
    (Nat.le_trans A.bSize_pos le_add3_1) hbD hbS h₁ h₂ rfl
    (by simp only [BForm.bSize]; omega) hd

/-- Core Gentzen cut rule on binary sequent representations:
`H → φ ∨ D`, `φ ∧ H → D` ⇒ `H → D`. -/
theorem dag_seq_cut_core {d s₁ s₂ : Nat} {H φ D : BForm}
    (h₁ : DAGDerives d s₁ (.imp H (.or φ D))) (h₂ : DAGDerives d s₂ (.imp (.and φ H) D))
    (hd : max H.bDepth (max φ.bDepth D.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + s₂ + (cDAGRule + 20) * (H.bSize + φ.bSize + D.bSize) + 20) (.imp H D) := by
  let s : BSchema := .imp (.imp (.atom 0) (.or (.atom 1) (.atom 2)))
    (.imp (.imp (.and (.atom 1) (.atom 0)) (.atom 2)) (.imp (.atom 0) (.atom 2)))
  have ⟨hbD, hbS⟩ := env_list3_bounds H φ D
  exact dag_rule4_b s rfl (by decide) (by decide) (by decide) [H, φ, D]
    (Nat.le_trans H.bSize_pos le_add3_1) hbD hbS h₁ h₂ rfl
    (by simp only [BForm.bSize]; omega) hd

/-- Core Gentzen `negL` rule (`H → φ ∨ D` ⇒ `¬φ ∧ H → D`). -/
theorem dag_seq_negL_core {d s₁ : Nat} {H φ D : BForm}
    (h₁ : DAGDerives d s₁ (.imp H (.or φ D)))
    (hd : max H.bDepth (max φ.bDepth D.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * (H.bSize + φ.bSize + D.bSize) + 20)
      (.imp (.and (.neg φ) H) D) := by
  let s : BSchema := .imp (.imp (.atom 0) (.or (.atom 1) (.atom 2)))
    (.imp (.and (.neg (.atom 1)) (.atom 0)) (.atom 2))
  have ⟨hbD, hbS⟩ := env_list3_bounds H φ D
  exact dag_rule4_u s rfl (by decide) (by decide) (by decide) [H, φ, D]
    (Nat.le_trans H.bSize_pos le_add3_1) hbD hbS h₁ rfl
    (by simp only [BForm.bSize]; omega) hd

/-- Core Gentzen `negR` rule (`φ ∧ H → D` ⇒ `H → ¬φ ∨ D`). -/
theorem dag_seq_negR_core {d s₁ : Nat} {H φ D : BForm}
    (h₁ : DAGDerives d s₁ (.imp (.and φ H) D))
    (hd : max H.bDepth (max φ.bDepth D.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * (H.bSize + φ.bSize + D.bSize) + 20)
      (.imp H (.or (.neg φ) D)) := by
  let s : BSchema := .imp (.imp (.and (.atom 1) (.atom 0)) (.atom 2))
    (.imp (.atom 0) (.or (.neg (.atom 1)) (.atom 2)))
  have ⟨hbD, hbS⟩ := env_list3_bounds H φ D
  exact dag_rule4_u s rfl (by decide) (by decide) (by decide) [H, φ, D]
    (Nat.le_trans H.bSize_pos le_add3_1) hbD hbS h₁ rfl
    (by simp only [BForm.bSize]; omega) hd

/-- Core Gentzen `andL1` rule (`A ∧ H → D` ⇒ `(A ∧ B) ∧ H → D`). -/
theorem dag_seq_andL1_core {d s₁ : Nat} {H A B D : BForm}
    (h₁ : DAGDerives d s₁ (.imp (.and A H) D))
    (hd : max (max H.bDepth A.bDepth) (max B.bDepth D.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * (H.bSize + A.bSize + B.bSize + D.bSize) + 20)
      (.imp (.and (.and A B) H) D) := by
  let s : BSchema := .imp (.imp (.and (.atom 1) (.atom 0)) (.atom 3))
    (.imp (.and (.and (.atom 1) (.atom 2)) (.atom 0)) (.atom 3))
  have ⟨hbD, hbS⟩ := env_list4_bounds H A B D
  exact dag_rule4_u s rfl (by decide) (by decide) (by decide) [H, A, B, D]
    (Nat.le_trans H.bSize_pos le_add4_1) hbD hbS h₁ rfl
    (by simp only [BForm.bSize]; omega) hd

/-- Core Gentzen `andL2` rule (`B ∧ H → D` ⇒ `(A ∧ B) ∧ H → D`). -/
theorem dag_seq_andL2_core {d s₁ : Nat} {H A B D : BForm}
    (h₁ : DAGDerives d s₁ (.imp (.and B H) D))
    (hd : max (max H.bDepth A.bDepth) (max B.bDepth D.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * (H.bSize + A.bSize + B.bSize + D.bSize) + 20)
      (.imp (.and (.and A B) H) D) := by
  let s : BSchema := .imp (.imp (.and (.atom 2) (.atom 0)) (.atom 3))
    (.imp (.and (.and (.atom 1) (.atom 2)) (.atom 0)) (.atom 3))
  have ⟨hbD, hbS⟩ := env_list4_bounds H A B D
  exact dag_rule4_u s rfl (by decide) (by decide) (by decide) [H, A, B, D]
    (Nat.le_trans H.bSize_pos le_add4_1) hbD hbS h₁ rfl
    (by simp only [BForm.bSize]; omega) hd

/-- Core Gentzen `andR` rule (`H → A ∨ D`, `H → B ∨ D` ⇒ `H → (A ∧ B) ∨ D`). -/
theorem dag_seq_andR_core {d s₁ s₂ : Nat} {H A B D : BForm}
    (h₁ : DAGDerives d s₁ (.imp H (.or A D))) (h₂ : DAGDerives d s₂ (.imp H (.or B D)))
    (hd : max (max H.bDepth A.bDepth) (max B.bDepth D.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + s₂ + (cDAGRule + 20) * (H.bSize + A.bSize + B.bSize + D.bSize) + 20)
      (.imp H (.or (.and A B) D)) := by
  let s : BSchema := .imp (.imp (.atom 0) (.or (.atom 1) (.atom 3)))
    (.imp (.imp (.atom 0) (.or (.atom 2) (.atom 3)))
      (.imp (.atom 0) (.or (.and (.atom 1) (.atom 2)) (.atom 3))))
  have ⟨hbD, hbS⟩ := env_list4_bounds H A B D
  exact dag_rule4_b s rfl (by decide) (by decide) (by decide) [H, A, B, D]
    (Nat.le_trans H.bSize_pos le_add4_1) hbD hbS h₁ h₂ rfl
    (by simp only [BForm.bSize]; omega) hd

/-- Core Gentzen `orL` rule (`A ∧ H → D`, `B ∧ H → D` ⇒ `(A ∨ B) ∧ H → D`). -/
theorem dag_seq_orL_core {d s₁ s₂ : Nat} {H A B D : BForm}
    (h₁ : DAGDerives d s₁ (.imp (.and A H) D)) (h₂ : DAGDerives d s₂ (.imp (.and B H) D))
    (hd : max (max H.bDepth A.bDepth) (max B.bDepth D.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + s₂ + (cDAGRule + 20) * (H.bSize + A.bSize + B.bSize + D.bSize) + 20)
      (.imp (.and (.or A B) H) D) := by
  let s : BSchema := .imp (.imp (.and (.atom 1) (.atom 0)) (.atom 3))
    (.imp (.imp (.and (.atom 2) (.atom 0)) (.atom 3))
      (.imp (.and (.or (.atom 1) (.atom 2)) (.atom 0)) (.atom 3)))
  have ⟨hbD, hbS⟩ := env_list4_bounds H A B D
  exact dag_rule4_b s rfl (by decide) (by decide) (by decide) [H, A, B, D]
    (Nat.le_trans H.bSize_pos le_add4_1) hbD hbS h₁ h₂ rfl
    (by simp only [BForm.bSize]; omega) hd

/-- Core Gentzen `orR1` rule (`H → A ∨ D` ⇒ `H → (A ∨ B) ∨ D`). -/
theorem dag_seq_orR1_core {d s₁ : Nat} {H A B D : BForm}
    (h₁ : DAGDerives d s₁ (.imp H (.or A D)))
    (hd : max (max H.bDepth A.bDepth) (max B.bDepth D.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * (H.bSize + A.bSize + B.bSize + D.bSize) + 20)
      (.imp H (.or (.or A B) D)) := by
  let s : BSchema := .imp (.imp (.atom 0) (.or (.atom 1) (.atom 3)))
    (.imp (.atom 0) (.or (.or (.atom 1) (.atom 2)) (.atom 3)))
  have ⟨hbD, hbS⟩ := env_list4_bounds H A B D
  exact dag_rule4_u s rfl (by decide) (by decide) (by decide) [H, A, B, D]
    (Nat.le_trans H.bSize_pos le_add4_1) hbD hbS h₁ rfl
    (by simp only [BForm.bSize]; omega) hd

/-- Core Gentzen `orR2` rule (`H → B ∨ D` ⇒ `H → (A ∨ B) ∨ D`). -/
theorem dag_seq_orR2_core {d s₁ : Nat} {H A B D : BForm}
    (h₁ : DAGDerives d s₁ (.imp H (.or B D)))
    (hd : max (max H.bDepth A.bDepth) (max B.bDepth D.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * (H.bSize + A.bSize + B.bSize + D.bSize) + 20)
      (.imp H (.or (.or A B) D)) := by
  let s : BSchema := .imp (.imp (.atom 0) (.or (.atom 2) (.atom 3)))
    (.imp (.atom 0) (.or (.or (.atom 1) (.atom 2)) (.atom 3)))
  have ⟨hbD, hbS⟩ := env_list4_bounds H A B D
  exact dag_rule4_u s rfl (by decide) (by decide) (by decide) [H, A, B, D]
    (Nat.le_trans H.bSize_pos le_add4_1) hbD hbS h₁ rfl
    (by simp only [BForm.bSize]; omega) hd

private def balOp (isAnd : Bool) (l : List BForm) : BForm :=
  if isAnd then bBigAnd l else balOr l

private theorem bDepth_balOr_pow_le : ∀ (k D : Nat) (l : List BForm),
    l.length ≤ 2 ^ k → (∀ φ ∈ l, φ.bDepth ≤ D) → (balOr l).bDepth ≤ k + D
  | 0, _, [], _, _ => by rw [balOr.eq_def]; exact Nat.zero_le _
  | 0, _, [φ], _, hD => by
      rw [balOr.eq_def]; exact Nat.le_trans (hD φ List.mem_cons_self) (Nat.le_add_left _ _)
  | 0, _, _ :: _ :: _, hlen, _ => by simp at hlen
  | k + 1, _, [], _, _ => by rw [balOr.eq_def]; exact Nat.zero_le _
  | k + 1, _, [φ], _, hD => by
      rw [balOr.eq_def]; exact Nat.le_trans (hD φ List.mem_cons_self) (Nat.le_add_left _ _)
  | k + 1, D, a :: b :: rest, hlen, hD => by
      let l := a :: b :: rest
      have hl1 : (l.take (l.length / 2)).length ≤ 2 ^ k := by
        rw [List.length_take]; exact Nat.le_trans (Nat.min_le_left _ _) (half_le_pow hlen)
      have hl2 : (l.drop (l.length / 2)).length ≤ 2 ^ k := by
        rw [List.length_drop]; exact sub_half_le_pow hlen
      have ih1 := bDepth_balOr_pow_le k D (l.take (l.length / 2)) hl1
        (fun φ hφ => hD φ (List.mem_of_mem_take hφ))
      have ih2 := bDepth_balOr_pow_le k D (l.drop (l.length / 2)) hl2
        (fun φ hφ => hD φ (List.mem_of_mem_drop hφ))
      rw [balOr.eq_def]; dsimp only [BForm.bDepth]
      rw [Nat.add_assoc, Nat.add_comm 1 D, ← Nat.add_assoc]
      exact Nat.add_le_add_right (Nat.max_le.mpr ⟨ih1, ih2⟩) 1

private theorem bDepth_balOp_pow_le (isAnd : Bool) (k D : Nat) (l : List BForm)
    (hl : l.length ≤ 2 ^ k) (hD : ∀ φ ∈ l, φ.bDepth ≤ D) : (balOp isAnd l).bDepth ≤ k + D := by
  cases isAnd
  · exact bDepth_balOr_pow_le k D l hl hD
  · exact bDepth_bBigAnd_pow k l D hl hD

private theorem bSize_balOp_le (isAnd : Bool) (l : List BForm) :
    (balOp isAnd l).bSize ≤ 2 * bSumSize l + 1 := by
  cases isAnd
  · exact bSize_balOr_le l
  · exact bSize_bBigAnd_le l

private def balMemGoal (isAnd : Bool) (l : List BForm) (φ : BForm) : BForm :=
  if isAnd then .imp (bBigAnd l) φ else .imp φ (balOr l)

private theorem balOp_mem_size_comb {ihs sa sb s1 s2 sA sB sφ sL k : Nat}
    (hsum : s1 + s2 = sL) (hih : ihs ≤ 600 * (k + 1) * (s1 + 1))
    (hax : sa ≤ 2 * sA + 2 * sB + 2) (hsb : sb ≤ sA + sB)
    (hA : sA ≤ 2 * s1 + 1) (hB : sB ≤ 2 * s2 + 1) (hφ : sφ ≤ sL) :
    sa + ihs + 90 * (sA + sB + 1 + sb + sφ) + 130 ≤ 600 * (k + 1 + 1) * (sL + 1) := by
  have hm1 : ihs ≤ 600 * (k + 1) * (sL + 1) :=
    Nat.le_trans hih (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hsum ▸ Nat.le_add_right s1 s2) 1))
  have hexp : 600 * (k + 1 + 1) * (sL + 1) =
      600 * (k + 1) * (sL + 1) + 600 * (sL + 1) := by
    rw [Nat.mul_add 600 (k + 1) 1, Nat.mul_one, Nat.add_mul]
  rw [hexp]
  have hrest : sa + 90 * (sA + sB + 1 + sb + sφ) + 130 ≤ 600 * (sL + 1) := by omega
  have hre : sa + ihs + 90 * (sA + sB + 1 + sb + sφ) + 130 =
      ihs + (sa + 90 * (sA + sB + 1 + sb + sφ) + 130) := by ac_rfl
  rw [hre]; exact Nat.add_le_add hm1 hrest

private theorem dag_balOp_mem_single {isAnd : Bool} {k d : Nat} {ψ φ : BForm}
    (hEq : φ = ψ) (hd : bMaxDepth [ψ] + k + 12 ≤ d) :
    DAGDerives d (600 * (k + 1) * (bSumSize [ψ] + 1)) (balMemGoal isAnd [ψ] φ) := by
  subst hEq
  have hd1 : φ.bDepth ≤ bMaxDepth [φ] := bDepth_le_bMaxDepth_of_mem List.mem_cons_self
  have hid := dag_id (d := d) φ (by clear * - hd1 hd; omega)
  have hmul : 600 * (bSumSize [φ] + 1) ≤ 600 * (k + 1) * (bSumSize [φ] + 1) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 600 (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  cases isAnd <;> simp only [balMemGoal, bBigAnd.eq_def, balOr.eq_def] <;>
    exact hid.mono (Nat.le_refl d) (by simp only [bSumSize, Nat.add_zero] at hmul ⊢; omega)

private theorem dag_balOp_mem_pow (isAnd : Bool) : ∀ (k d : Nat) (l : List BForm) (φ : BForm),
    l.length ≤ 2 ^ k → φ ∈ l → bMaxDepth l + k + 12 ≤ d →
    DAGDerives d (600 * (k + 1) * (bSumSize l + 1)) (balMemGoal isAnd l φ)
  | 0, _, [], _, _, hmem, _ => by cases hmem
  | 0, _, [ψ], _, _, hmem, hd => dag_balOp_mem_single (List.mem_singleton.mp hmem) hd
  | 0, _, _ :: _ :: _, _, hlen, _, _ => by simp at hlen
  | k + 1, _, [], _, _, hmem, _ => by cases hmem
  | k + 1, _, [ψ], _, _, hmem, hd => dag_balOp_mem_single (List.mem_singleton.mp hmem) hd
  | k + 1, d, a :: b :: rest, φ, hlen, hmem, hd => by
      let l := a :: b :: rest
      change bMaxDepth l + (k + 1) + 12 ≤ d at hd
      let l₁ := l.take (l.length / 2)
      let l₂ := l.drop (l.length / 2)
      have hlen1 : l₁.length ≤ 2 ^ k := by
        dsimp only [l₁]; rw [List.length_take]; exact Nat.le_trans (Nat.min_le_left _ _) (half_le_pow hlen)
      have hlen2 : l₂.length ≤ 2 ^ k := by
        dsimp only [l₂]; rw [List.length_drop]; exact sub_half_le_pow hlen
      have hsum : bSumSize l = bSumSize l₁ + bSumSize l₂ := by
        rw [← bSumSize_append]; exact congrArg bSumSize (List.take_append_drop _ _).symm
      have hd1 : bMaxDepth l₁ ≤ bMaxDepth l :=
        bMaxDepth_le_iff.mpr fun x hx => bDepth_le_bMaxDepth_of_mem (List.mem_of_mem_take hx)
      have hd2 : bMaxDepth l₂ ≤ bMaxDepth l :=
        bMaxDepth_le_iff.mpr fun x hx => bDepth_le_bMaxDepth_of_mem (List.mem_of_mem_drop hx)
      have hD1 : (balOp isAnd l₁).bDepth ≤ k + bMaxDepth l :=
        bDepth_balOp_pow_le isAnd k (bMaxDepth l) l₁ hlen1
          (fun x hx => Nat.le_trans (bDepth_le_bMaxDepth_of_mem hx) hd1)
      have hD2 : (balOp isAnd l₂).bDepth ≤ k + bMaxDepth l :=
        bDepth_balOp_pow_le isAnd k (bMaxDepth l) l₂ hlen2
          (fun x hx => Nat.le_trans (bDepth_le_bMaxDepth_of_mem hx) hd2)
      have hDmax : max (balOp isAnd l₁).bDepth (balOp isAnd l₂).bDepth ≤ k + bMaxDepth l :=
        Nat.max_le.mpr ⟨hD1, hD2⟩
      have hS1 : (balOp isAnd l₁).bSize ≤ 2 * bSumSize l₁ + 1 := bSize_balOp_le isAnd l₁
      have hS2 : (balOp isAnd l₂).bSize ≤ 2 * bSumSize l₂ + 1 := bSize_balOp_le isAnd l₂
      have hφD : φ.bDepth ≤ bMaxDepth l := bDepth_le_bMaxDepth_of_mem hmem
      have hφS : φ.bSize ≤ bSumSize l := bSize_le_bSumSize_of_mem hmem
      have hsplit : φ ∈ l₁ ∨ φ ∈ l₂ :=
        List.mem_append.mp ((List.take_append_drop (l.length / 2) l).symm ▸ hmem)
      have hdk1 : bMaxDepth l₁ + k + 12 ≤ d :=
        Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hd1 (Nat.le_succ k)) 12) hd
      have hdk2 : bMaxDepth l₂ + k + 12 ≤ d :=
        Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hd2 (Nat.le_succ k)) 12) hd
      have hd_ax : max (balOp isAnd l₁).bDepth (balOp isAnd l₂).bDepth + 2 ≤ d := by
        clear * - hDmax hd; omega
      have hkb : ∀ {A B : Nat}, A ≤ k + bMaxDepth l → B ≤ k + bMaxDepth l + 1 →
          max B (max A φ.bDepth) + 8 ≤ d := fun hA hB => by
        clear * - hA hB hφD hd; omega
      have hkb_r : ∀ {A B : Nat}, A ≤ k + bMaxDepth l → B ≤ k + bMaxDepth l + 1 →
          max φ.bDepth (max A B) + 8 ≤ d := fun hA hB => by
        clear * - hA hB hφD hd; omega
      cases isAnd
      · simp only [balOp, Bool.false_eq_true, ↓reduceIte] at hD1 hD2 hDmax hS1 hS2 hd_ax
        simp only [balMemGoal] at *
        rw [balOr.eq_def]
        rcases hsplit with h1 | h2
        · have hres := dag_syl (dag_balOp_mem_pow false k d l₁ φ hlen1 h1 hdk1)
            (axOrIL_der (d := d) (balOr l₁) (balOr l₂) hd_ax) (hkb_r hD1 (Nat.add_le_add_right hDmax 1))
          refine hres.mono (Nat.le_refl d) ?_
          change _ ≤ 600 * (k + 1 + 1) * (bSumSize l + 1)
          dsimp only [BForm.bSize]
          rw [Nat.add_comm (600 * (k + 1) * (bSumSize l₁ + 1)),
            show φ.bSize + (balOr l₁).bSize + ((balOr l₁).bSize + (balOr l₂).bSize + 1) =
              (balOr l₁).bSize + (balOr l₂).bSize + 1 + (balOr l₁).bSize + φ.bSize by ac_rfl]
          exact balOp_mem_size_comb hsum.symm (Nat.le_refl _)
            (Nat.add_le_add_right (Nat.add_le_add (Nat.le_refl _) (Nat.le_mul_of_pos_left _ Nat.zero_lt_two)) 2)
            (Nat.le_add_right _ _) hS1 hS2 hφS
        · have hres := dag_syl (dag_balOp_mem_pow false k d l₂ φ hlen2 h2 hdk2)
            (axOrIR_der (d := d) (balOr l₁) (balOr l₂) hd_ax) (hkb_r hD2 (Nat.add_le_add_right hDmax 1))
          refine hres.mono (Nat.le_refl d) ?_
          change _ ≤ 600 * (k + 1 + 1) * (bSumSize l + 1)
          dsimp only [BForm.bSize]
          rw [Nat.add_comm (600 * (k + 1) * (bSumSize l₂ + 1)),
            show (balOr l₁).bSize + 2 * (balOr l₂).bSize + 2 =
              2 * (balOr l₂).bSize + (balOr l₁).bSize + 2 by ac_rfl,
            show φ.bSize + (balOr l₂).bSize + ((balOr l₁).bSize + (balOr l₂).bSize + 1) =
              (balOr l₂).bSize + (balOr l₁).bSize + 1 + (balOr l₂).bSize + φ.bSize by ac_rfl]
          exact balOp_mem_size_comb (Nat.add_comm _ _ ▸ hsum.symm) (Nat.le_refl _)
            (Nat.add_le_add_right (Nat.add_le_add (Nat.le_refl _) (Nat.le_mul_of_pos_left _ Nat.zero_lt_two)) 2)
            (Nat.le_add_right _ _) hS2 hS1 hφS
      · simp only [balOp, ↓reduceIte] at hD1 hD2 hDmax hS1 hS2 hd_ax
        simp only [balMemGoal] at *
        rw [bBigAnd.eq_def]
        rcases hsplit with h1 | h2
        · have hres := dag_syl (axAndEL_der (d := d) (bBigAnd l₁) (bBigAnd l₂) hd_ax)
            (dag_balOp_mem_pow true k d l₁ φ hlen1 h1 hdk1) (hkb hD1 (Nat.add_le_add_right hDmax 1))
          refine hres.mono (Nat.le_refl d) ?_
          change _ ≤ 600 * (k + 1 + 1) * (bSumSize l + 1)
          dsimp only [BForm.bSize]
          exact balOp_mem_size_comb hsum.symm (Nat.le_refl _)
            (Nat.add_le_add_right (Nat.add_le_add (Nat.le_refl _) (Nat.le_mul_of_pos_left _ Nat.zero_lt_two)) 2)
            (Nat.le_add_right _ _) hS1 hS2 hφS
        · have hres := dag_syl (axAndER_der (d := d) (bBigAnd l₁) (bBigAnd l₂) hd_ax)
            (dag_balOp_mem_pow true k d l₂ φ hlen2 h2 hdk2) (hkb hD2 (Nat.add_le_add_right hDmax 1))
          refine hres.mono (Nat.le_refl d) ?_
          change _ ≤ 600 * (k + 1 + 1) * (bSumSize l + 1)
          dsimp only [BForm.bSize]
          rw [show (bBigAnd l₁).bSize + 2 * (bBigAnd l₂).bSize + 2 =
              2 * (bBigAnd l₂).bSize + (bBigAnd l₁).bSize + 2 by ac_rfl,
            show (bBigAnd l₁).bSize + (bBigAnd l₂).bSize + 1 =
              (bBigAnd l₂).bSize + (bBigAnd l₁).bSize + 1 by ac_rfl]
          exact balOp_mem_size_comb (Nat.add_comm _ _ ▸ hsum.symm) (Nat.le_refl _)
            (Nat.add_le_add_right (Nat.add_le_add (Nat.le_refl _) (Nat.le_mul_of_pos_left _ Nat.zero_lt_two)) 2)
            (Nat.le_add_right _ _) hS2 hS1 hφS

/-- Balanced conjunction projection: for any `φ ∈ l`, `DAGFrege` derives `bBigAnd l → φ` in
logarithmic depth `bMaxDepth l + Nat.log2 l.length + 14` and `O(log |l| · sumSize l)` size. -/
theorem dag_bBigAnd_proj {d : Nat} (l : List BForm) (φ : BForm) (hmem : φ ∈ l)
    (hd : bMaxDepth l + Nat.log2 l.length + 14 ≤ d) :
    DAGDerives d (600 * (Nat.log2 l.length + 2) * (bSumSize l + 1)) (.imp (bBigAnd l) φ) := by
  have hne : l.length ≠ 0 := by cases l with | nil => cases hmem | cons _ _ => exact Nat.succ_ne_zero _
  exact dag_balOp_mem_pow true (Nat.log2 l.length + 1) d l φ (len_le_pow_succ_log2 hne) hmem (by omega)

private theorem bin_tree_count_eq {n₁ n₂ : Nat} (h1 : 1 ≤ n₁) (h2 : 1 ≤ n₂) :
    (2 * n₁ - 1) + (2 * n₂ - 1) + 1 = 2 * (n₁ + n₂) - 1 := by omega

private theorem bin_tree_sum_le {n₁ n₂ S₁ S₂ C : Nat} (h1 : 1 ≤ n₁) (h2 : 1 ≤ n₂) :
    C * n₁ * S₁ + C * n₂ * S₂ + C * (S₁ + S₂) ≤ C * (n₁ + n₂) * (S₁ + S₂) := by
  have hcross : C * (S₁ + S₂) ≤ C * n₁ * S₂ + C * n₂ * S₁ := by
    have ha := Nat.mul_le_mul_right S₂ (Nat.le_mul_of_pos_right C h1)
    have hb := Nat.mul_le_mul_right S₁ (Nat.le_mul_of_pos_right C h2)
    rw [Nat.mul_add, Nat.add_comm (C * n₁ * S₂)]; exact Nat.add_le_add hb ha
  have hexp : C * (n₁ + n₂) * (S₁ + S₂) =
      C * n₁ * S₁ + C * n₁ * S₂ + (C * n₂ * S₁ + C * n₂ * S₂) := by
    simp only [Nat.mul_add, Nat.add_mul]; ac_rfl
  rw [hexp]
  have hre : C * n₁ * S₁ + C * n₂ * S₂ + C * (S₁ + S₂) ≤
      C * n₁ * S₁ + C * n₂ * S₂ + (C * n₁ * S₂ + C * n₂ * S₁) := Nat.add_le_add_left hcross _
  have hre2 : C * n₁ * S₁ + C * n₂ * S₂ + (C * n₁ * S₂ + C * n₂ * S₁) =
      C * n₁ * S₁ + C * n₁ * S₂ + (C * n₂ * S₁ + C * n₂ * S₂) := by ac_rfl
  exact hre2 ▸ hre

private theorem bin_tree_comb {n₁ n₂ n s₀ K c1 c2 s1 s2 S cK : Nat}
    (h1 : 1 ≤ n₁) (h2 : 1 ≤ n₂) (hn : n₁ + n₂ = n) (hs : S = s1 + s2)
    (hc : c1 + c2 ≤ K + cK * (s1 + s2)) :
    (n₁ * s₀ + (2 * n₁ - 1) * K + cK * n₁ * s1) +
    (n₂ * s₀ + (2 * n₂ - 1) * K + cK * n₂ * s2) + c1 + c2 ≤
    n * s₀ + (2 * n - 1) * K + cK * n * S := by
  have hs0 : n₁ * s₀ + n₂ * s₀ = n * s₀ := by rw [← Nat.add_mul, hn]
  have hK : (2 * n₁ - 1) * K + (2 * n₂ - 1) * K + K = (2 * n - 1) * K := by
    rw [← Nat.add_mul, ← Nat.add_one_mul, bin_tree_count_eq h1 h2, hn]
  have hS : cK * n₁ * s1 + cK * n₂ * s2 + cK * (s1 + s2) ≤ cK * n * S := by
    rw [← hn, hs]; exact bin_tree_sum_le h1 h2
  have hlhs : (n₁ * s₀ + (2 * n₁ - 1) * K + cK * n₁ * s1) +
      (n₂ * s₀ + (2 * n₂ - 1) * K + cK * n₂ * s2) + c1 + c2 =
      (n₁ * s₀ + n₂ * s₀) + ((2 * n₁ - 1) * K + (2 * n₂ - 1) * K) +
      (cK * n₁ * s1 + cK * n₂ * s2) + (c1 + c2) := by ac_rfl
  rw [hlhs, hs0]
  have hstep := Nat.add_le_add_left hc
    ((n * s₀) + ((2 * n₁ - 1) * K + (2 * n₂ - 1) * K) + (cK * n₁ * s1 + cK * n₂ * s2))
  have hrhs1 : n * s₀ + ((2 * n₁ - 1) * K + (2 * n₂ - 1) * K) + (cK * n₁ * s1 + cK * n₂ * s2) +
      (K + cK * (s1 + s2)) =
      n * s₀ + ((2 * n₁ - 1) * K + (2 * n₂ - 1) * K + K) +
      (cK * n₁ * s1 + cK * n₂ * s2 + cK * (s1 + s2)) := by ac_rfl
  rw [hrhs1, hK] at hstep
  exact Nat.le_trans hstep (Nat.add_le_add_left hS _)

private theorem dag_bBigAnd_intro_pow : ∀ (k d s₀ : Nat) (H : BForm) (l : List BForm),
    1 ≤ l.length → l.length ≤ 2 ^ k →
    (∀ i < l.length, DAGDerives d s₀ (.imp H (l.getD i .top))) →
    max H.bDepth (bMaxDepth l + k) + 16 ≤ d →
    DAGDerives d (l.length * s₀ + (2 * l.length - 1) * (1000 * H.bSize + 2000) +
        1000 * l.length * bSumSize l) (.imp H (bBigAnd l))
  | 0, _, _, _, [], hpos, _, _, _ => by simp at hpos
  | 0, d, s₀, H, [φ], _, _, hall, _ => by
      have h0 := hall 0 Nat.zero_lt_one
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at h0
      rw [bBigAnd.eq_def]
      exact h0.mono (Nat.le_refl d)
        (by rw [List.length_singleton, Nat.one_mul, Nat.add_assoc]; exact Nat.le_add_right _ _)
  | 0, _, _, _, _ :: _ :: _, _, hlen, _, _ => by simp at hlen
  | k + 1, _, _, _, [], hpos, _, _, _ => by simp at hpos
  | k + 1, d, s₀, H, [φ], _, _, hall, _ => by
      have h0 := hall 0 Nat.zero_lt_one
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at h0
      rw [bBigAnd.eq_def]
      exact h0.mono (Nat.le_refl d)
        (by rw [List.length_singleton, Nat.one_mul, Nat.add_assoc]; exact Nat.le_add_right _ _)
  | k + 1, d, s₀, H, a :: b :: rest, _, hlen, hall, hd => by
      let l := a :: b :: rest
      let half := l.length / 2
      let l₁ := l.take half
      let l₂ := l.drop half
      have h2 : 2 ≤ l.length := Nat.le_add_left 2 rest.length
      have hn1 : l₁.length = half := List.length_take_of_le (Nat.div_le_self _ _)
      have hn2 : l₂.length = l.length - half := List.length_drop
      have hpos1 : 1 ≤ l₁.length := hn1 ▸ one_le_half h2
      have hpos2 : 1 ≤ l₂.length := hn2 ▸ one_le_sub_half h2
      have hn_sum : l₁.length + l₂.length = l.length := by
        rw [hn1, hn2]; exact Nat.add_sub_of_le (Nat.div_le_self _ _)
      have hlen1 : l₁.length ≤ 2 ^ k := hn1 ▸ half_le_pow hlen
      have hlen2 : l₂.length ≤ 2 ^ k := hn2 ▸ sub_half_le_pow hlen
      have hsum : bSumSize l = bSumSize l₁ + bSumSize l₂ := by
        rw [← bSumSize_append]; exact congrArg bSumSize (List.take_append_drop _ _).symm
      have hd1 : bMaxDepth l₁ ≤ bMaxDepth l :=
        bMaxDepth_le_iff.mpr fun x hx => bDepth_le_bMaxDepth_of_mem (List.mem_of_mem_take hx)
      have hd2 : bMaxDepth l₂ ≤ bMaxDepth l :=
        bMaxDepth_le_iff.mpr fun x hx => bDepth_le_bMaxDepth_of_mem (List.mem_of_mem_drop hx)
      have hall1 : ∀ i < l₁.length, DAGDerives d s₀ (.imp H (l₁.getD i .top)) := fun i hi => by
        have hi' : i < half := hn1 ▸ hi
        have hlt : i < l.length := Nat.lt_of_lt_of_le hi' (Nat.div_le_self _ _)
        have heq : l₁.getD i .top = l.getD i .top := by
          dsimp only [l₁]
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi']
        rw [heq]; exact hall i hlt
      have hall2 : ∀ i < l₂.length, DAGDerives d s₀ (.imp H (l₂.getD i .top)) := fun i hi => by
        have hlt : half + i < l.length := by
          rw [hn2] at hi; exact Nat.add_lt_of_lt_sub' hi
        have heq : l₂.getD i .top = l.getD (half + i) .top := by
          dsimp only [l₂]
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
        rw [heq]; exact hall (half + i) hlt
      have ih1 := dag_bBigAnd_intro_pow k d s₀ H l₁ hpos1 hlen1 hall1 (Nat.le_trans (Nat.add_le_add_right
        (Nat.max_le.mpr ⟨Nat.le_max_left _ _, le_maxR (Nat.add_le_add hd1 (Nat.le_succ _))⟩) 16) hd)
      have ih2 := dag_bBigAnd_intro_pow k d s₀ H l₂ hpos2 hlen2 hall2 (Nat.le_trans (Nat.add_le_add_right
        (Nat.max_le.mpr ⟨Nat.le_max_left _ _, le_maxR (Nat.add_le_add hd2 (Nat.le_succ _))⟩) 16) hd)
      have hD1 : (bBigAnd l₁).bDepth ≤ k + bMaxDepth l :=
        bDepth_bBigAnd_pow k l₁ (bMaxDepth l) hlen1
          (fun x hx => Nat.le_trans (bDepth_le_bMaxDepth_of_mem hx) hd1)
      have hD2 : (bBigAnd l₂).bDepth ≤ k + bMaxDepth l :=
        bDepth_bBigAnd_pow k l₂ (bMaxDepth l) hlen2
          (fun x hx => Nat.le_trans (bDepth_le_bMaxDepth_of_mem hx) hd2)
      have hS1 : (bBigAnd l₁).bSize ≤ 2 * bSumSize l₁ + 1 := bSize_bBigAnd_le l₁
      have hS2 : (bBigAnd l₂).bSize ≤ 2 * bSumSize l₂ + 1 := bSize_bBigAnd_le l₂
      have hd_and : max H.bDepth (max (bBigAnd l₁).bDepth (bBigAnd l₂).bDepth) + 12 ≤ d := by
        have hdk1 : max (bBigAnd l₁).bDepth (bBigAnd l₂).bDepth ≤ bMaxDepth l + (k + 1) := by
          rw [Nat.add_comm (bMaxDepth l) (k + 1)]
          exact Nat.max_le.mpr ⟨Nat.le_trans hD1 (Nat.add_le_add_right (Nat.le_succ k) _),
            Nat.le_trans hD2 (Nat.add_le_add_right (Nat.le_succ k) _)⟩
        exact Nat.le_trans (Nat.add_le_add (Nat.max_le.mpr ⟨Nat.le_max_left _ _, le_maxR hdk1⟩)
          (by decide : 12 ≤ 16)) hd
      rw [bBigAnd.eq_def]
      refine (dag_andI_under ih1 ih2 hd_and).mono (Nat.le_refl d) ?_
      have hc : 420 * (H.bSize + (bBigAnd l₁).bSize + (bBigAnd l₂).bSize) + 520 ≤
          (1000 * H.bSize + 2000) + 1000 * (bSumSize l₁ + bSumSize l₂) := by omega
      exact bin_tree_comb hpos1 hpos2 hn_sum hsum
        (c1 := 420 * (H.bSize + (bBigAnd l₁).bSize + (bBigAnd l₂).bSize)) (c2 := 520) (cK := 1000) hc

/-- Balanced conjunction introduction under context `H`: given `H → l[i]` for every `i < l.length`,
derives `H → bBigAnd l` in logarithmic depth `max H.bDepth (bMaxDepth l + Nat.log2 l.length + 1) + 16`
and additive polynomial size. -/
theorem dag_bBigAnd_intro {d s₀ : Nat} (H : BForm) (l : List BForm)
    (hall : ∀ i < l.length, DAGDerives d s₀ (.imp H (l.getD i .top)))
    (hd : max H.bDepth (bMaxDepth l + Nat.log2 l.length + 1) + 16 ≤ d) :
    DAGDerives d (l.length * s₀ + (2 * l.length + 1) * (1000 * H.bSize + 2000) +
        1000 * l.length * bSumSize l) (.imp H (bBigAnd l)) := by
  cases l with
  | nil =>
      rw [bBigAnd.eq_def]
      have hax := axTop_der d
      refine (dag_weaken H hax (by simp only [BForm.bDepth]; omega)).mono
        (Nat.le_refl d) ?_
      simp only [BForm.bSize, List.length_nil, bSumSize]; omega
  | cons a rest =>
      let l := a :: rest
      have hne : l.length ≠ 0 := Nat.succ_ne_zero _
      have h1 := dag_bBigAnd_intro_pow (Nat.log2 l.length + 1) d s₀ H l (Nat.succ_pos _)
        (len_le_pow_succ_log2 hne) hall hd
      change DAGDerives d _ (.imp H (bBigAnd l))
      refine h1.mono (Nat.le_refl d) ?_
      have hm := Nat.mul_le_mul_right (1000 * H.bSize + 2000)
        (Nat.le_trans (Nat.sub_le (2 * l.length) 1) (Nat.le_add_right (2 * l.length) 1))
      exact Nat.add_le_add_right (Nat.add_le_add_left hm _) _

/-- Balanced disjunction introduction: for any `φ ∈ l`, `DAGFrege` derives `φ → balOr l` in
logarithmic depth `bMaxDepth l + Nat.log2 l.length + 14` and `O(log |l| · sumSize l)` size. -/
theorem dag_balOr_intro {d : Nat} (l : List BForm) (φ : BForm) (hmem : φ ∈ l)
    (hd : bMaxDepth l + Nat.log2 l.length + 14 ≤ d) :
    DAGDerives d (600 * (Nat.log2 l.length + 2) * (bSumSize l + 1)) (.imp φ (balOr l)) := by
  have hne : l.length ≠ 0 := by cases l with | nil => cases hmem | cons _ _ => exact Nat.succ_ne_zero _
  exact dag_balOp_mem_pow false (Nat.log2 l.length + 1) d l φ (len_le_pow_succ_log2 hne) hmem
    (by omega)

private theorem dag_balOr_elim_pow : ∀ (k d s₀ : Nat) (l : List BForm) (Q : BForm),
    1 ≤ l.length → l.length ≤ 2 ^ k →
    (∀ i < l.length, DAGDerives d s₀ (.imp (l.getD i .bot) Q)) →
    max Q.bDepth (bMaxDepth l + k + 1) + 8 ≤ d →
    DAGDerives d (l.length * s₀ + (2 * l.length - 1) * (100 * Q.bSize + 100) +
        100 * l.length * bSumSize l) (.imp (balOr l) Q)
  | 0, _, _, [], _, hpos, _, _, _ => by simp at hpos
  | 0, d, s₀, [φ], Q, _, _, hall, _ => by
      have h0 := hall 0 Nat.zero_lt_one
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at h0
      rw [balOr.eq_def]
      exact h0.mono (Nat.le_refl d)
        (by rw [List.length_singleton, Nat.one_mul, Nat.add_assoc]; exact Nat.le_add_right _ _)
  | 0, _, _, _ :: _ :: _, _, _, hlen, _, _ => by simp at hlen
  | k + 1, _, _, [], _, hpos, _, _, _ => by simp at hpos
  | k + 1, d, s₀, [φ], Q, _, _, hall, _ => by
      have h0 := hall 0 Nat.zero_lt_one
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at h0
      rw [balOr.eq_def]
      exact h0.mono (Nat.le_refl d)
        (by rw [List.length_singleton, Nat.one_mul, Nat.add_assoc]; exact Nat.le_add_right _ _)
  | k + 1, d, s₀, a :: b :: rest, Q, _, hlen, hall, hd => by
      let l := a :: b :: rest
      let half := l.length / 2
      let l₁ := l.take half
      let l₂ := l.drop half
      have h2 : 2 ≤ l.length := Nat.le_add_left 2 rest.length
      have hn1 : l₁.length = half := List.length_take_of_le (Nat.div_le_self _ _)
      have hn2 : l₂.length = l.length - half := List.length_drop
      have hpos1 : 1 ≤ l₁.length := hn1 ▸ one_le_half h2
      have hpos2 : 1 ≤ l₂.length := hn2 ▸ one_le_sub_half h2
      have hn_sum : l₁.length + l₂.length = l.length := by
        rw [hn1, hn2]; exact Nat.add_sub_of_le (Nat.div_le_self _ _)
      have hlen1 : l₁.length ≤ 2 ^ k := hn1 ▸ half_le_pow hlen
      have hlen2 : l₂.length ≤ 2 ^ k := hn2 ▸ sub_half_le_pow hlen
      have hsum : bSumSize l = bSumSize l₁ + bSumSize l₂ := by
        rw [← bSumSize_append]; exact congrArg bSumSize (List.take_append_drop _ _).symm
      have hd1 : bMaxDepth l₁ ≤ bMaxDepth l :=
        bMaxDepth_le_iff.mpr fun x hx => bDepth_le_bMaxDepth_of_mem (List.mem_of_mem_take hx)
      have hd2 : bMaxDepth l₂ ≤ bMaxDepth l :=
        bMaxDepth_le_iff.mpr fun x hx => bDepth_le_bMaxDepth_of_mem (List.mem_of_mem_drop hx)
      have hall1 : ∀ i < l₁.length, DAGDerives d s₀ (.imp (l₁.getD i .bot) Q) := fun i hi => by
        have hi' : i < half := hn1 ▸ hi
        have hlt : i < l.length := Nat.lt_of_lt_of_le hi' (Nat.div_le_self _ _)
        have heq : l₁.getD i .bot = l.getD i .bot := by
          dsimp only [l₁]
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi']
        rw [heq]; exact hall i hlt
      have hall2 : ∀ i < l₂.length, DAGDerives d s₀ (.imp (l₂.getD i .bot) Q) := fun i hi => by
        have hlt : half + i < l.length := by
          rw [hn2] at hi; exact Nat.add_lt_of_lt_sub' hi
        have heq : l₂.getD i .bot = l.getD (half + i) .bot := by
          dsimp only [l₂]
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
        rw [heq]; exact hall (half + i) hlt
      have hdk1 : max Q.bDepth (bMaxDepth l₁ + k + 1) + 8 ≤ d :=
        Nat.le_trans (Nat.add_le_add_right (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
          le_maxR (Nat.add_le_add_right (Nat.add_le_add hd1 (Nat.le_succ k)) 1)⟩) 8) hd
      have hdk2 : max Q.bDepth (bMaxDepth l₂ + k + 1) + 8 ≤ d :=
        Nat.le_trans (Nat.add_le_add_right (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
          le_maxR (Nat.add_le_add_right (Nat.add_le_add hd2 (Nat.le_succ k)) 1)⟩) 8) hd
      have ih1 := dag_balOr_elim_pow k d s₀ l₁ Q hpos1 hlen1 hall1 hdk1
      have ih2 := dag_balOr_elim_pow k d s₀ l₂ Q hpos2 hlen2 hall2 hdk2
      have hD1 : (balOr l₁).bDepth ≤ k + bMaxDepth l :=
        bDepth_balOr_pow_le k (bMaxDepth l) l₁ hlen1
          (fun x hx => Nat.le_trans (bDepth_le_bMaxDepth_of_mem hx) hd1)
      have hD2 : (balOr l₂).bDepth ≤ k + bMaxDepth l :=
        bDepth_balOr_pow_le k (bMaxDepth l) l₂ hlen2
          (fun x hx => Nat.le_trans (bDepth_le_bMaxDepth_of_mem hx) hd2)
      have hS1 : (balOr l₁).bSize ≤ 2 * bSumSize l₁ + 1 := bSize_balOr_le l₁
      have hS2 : (balOr l₂).bSize ≤ 2 * bSumSize l₂ + 1 := bSize_balOr_le l₂
      have hd_or : max (balOr l₁).bDepth (max (balOr l₂).bDepth Q.bDepth) + 4 ≤ d := by
        have hm2 : max (balOr l₁).bDepth (max (balOr l₂).bDepth Q.bDepth) ≤
            max Q.bDepth (bMaxDepth l + (k + 1) + 1) := by
          have hk1 : k + bMaxDepth l ≤ bMaxDepth l + (k + 1) := by rw [Nat.add_comm k]; exact Nat.le_succ _
          exact Nat.max_le.mpr ⟨le_maxR (Nat.le_trans (Nat.le_trans hD1 hk1) (Nat.le_succ _)),
            Nat.max_le.mpr ⟨le_maxR (Nat.le_trans (Nat.le_trans hD2 hk1) (Nat.le_succ _)),
              Nat.le_max_left _ _⟩⟩
        exact Nat.le_trans (Nat.add_le_add hm2 (by decide : 4 ≤ 8)) hd
      rw [balOr.eq_def]
      refine (dag_orE ih1 ih2 hd_or).mono (Nat.le_refl d) ?_
      have hc : 12 * ((balOr l₁).bSize + (balOr l₂).bSize + Q.bSize) + 16 ≤
          (100 * Q.bSize + 100) + 100 * (bSumSize l₁ + bSumSize l₂) := by omega
      exact bin_tree_comb hpos1 hpos2 hn_sum hsum
        (c1 := 12 * ((balOr l₁).bSize + (balOr l₂).bSize + Q.bSize)) (c2 := 16) (cK := 100) hc

/-- Balanced disjunction elimination: given `l[i] → Q` for every `i < l.length`, derives
`balOr l → Q` in logarithmic depth and additive polynomial size. -/
theorem dag_balOr_elim {d s₀ : Nat} (l : List BForm) (Q : BForm)
    (hall : ∀ i < l.length, DAGDerives d s₀ (.imp (l.getD i .bot) Q))
    (hd : max Q.bDepth (bMaxDepth l + Nat.log2 l.length + 2) + 8 ≤ d) :
    DAGDerives d (l.length * s₀ + (2 * l.length + 1) * (100 * Q.bSize + 100) +
        100 * l.length * bSumSize l) (.imp (balOr l) Q) := by
  cases l with
  | nil =>
      rw [balOr.eq_def]
      exact (axBotE_der Q (add_le_maxL (Nat.le_trans (Nat.add_le_add_left (by decide) _) hd))).mono
        (Nat.le_refl d) (by simp only [List.length_nil, bSumSize]; omega)
  | cons a rest =>
      let l := a :: rest
      have hne : l.length ≠ 0 := Nat.succ_ne_zero _
      have h1 := dag_balOr_elim_pow (Nat.log2 l.length + 1) d s₀ l Q (Nat.succ_pos _)
        (len_le_pow_succ_log2 hne) hall
        (by rwa [Nat.add_assoc (bMaxDepth l), Nat.add_assoc (Nat.log2 l.length) 1 1])
      change DAGDerives d _ (.imp (balOr l) Q)
      refine h1.mono (Nat.le_refl d) ?_
      have hm := Nat.mul_le_mul_right (100 * Q.bSize + 100)
        (Nat.le_trans (Nat.sub_le (2 * l.length) 1) (Nat.le_add_right (2 * l.length) 1))
      exact Nat.add_le_add_right (Nat.add_le_add_left hm _) _

private def balDef (isAnd : Bool) : BForm :=
  if isAnd then .top else .bot

private theorem bBigAnd_split {l : List BForm} (h : 2 ≤ l.length) :
    bBigAnd l = .and (bBigAnd (l.take (l.length / 2))) (bBigAnd (l.drop (l.length / 2))) := by
  match l, h with | _ :: _ :: _, _ => exact bBigAnd.eq_def _

private theorem balOr_split {l : List BForm} (h : 2 ≤ l.length) :
    balOr l = .or (balOr (l.take (l.length / 2))) (balOr (l.drop (l.length / 2))) := by
  match l, h with | _ :: _ :: _, _ => exact balOr.eq_def _

private theorem cong_balOp_hc {cR sa1 sb1 sa2 sb2 Sa1 Sb1 Sa2 Sb2 : Nat}
    (ha1 : sa1 ≤ 2 * Sa1 + 1) (hb1 : sb1 ≤ 2 * Sb1 + 1)
    (ha2 : sa2 ≤ 2 * Sa2 + 1) (hb2 : sb2 ≤ 2 * Sb2 + 1) :
    (cR + 20) * (sa1 + sb1 + sa2 + sb2) + 20 ≤
    (4 * (cR + 20) + 100) + 4 * (cR + 20) * ((Sa1 + Sb1) + (Sa2 + Sb2)) := by
  have h1 : sa1 + sb1 + sa2 + sb2 ≤ 4 * ((Sa1 + Sb1) + (Sa2 + Sb2)) + 4 := by
    have h2 : 2 * Sa1 + 1 + (2 * Sb1 + 1) + (2 * Sa2 + 1) + (2 * Sb2 + 1) ≤
        4 * ((Sa1 + Sb1) + (Sa2 + Sb2)) + 4 := by omega
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha1 hb1) ha2) hb2) h2
  calc (cR + 20) * (sa1 + sb1 + sa2 + sb2) + 20
      ≤ (cR + 20) * (4 * ((Sa1 + Sb1) + (Sa2 + Sb2)) + 4) + 20 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ h1) 20
    _ = (4 * (cR + 20) + 20) + 4 * (cR + 20) * ((Sa1 + Sb1) + (Sa2 + Sb2)) := by
        rw [Nat.mul_add, Nat.mul_comm (cR + 20) 4, Nat.mul_left_comm (cR + 20) 4]; ac_rfl
    _ ≤ (4 * (cR + 20) + 100) + 4 * (cR + 20) * ((Sa1 + Sb1) + (Sa2 + Sb2)) :=
        Nat.add_le_add_right (Nat.add_le_add_left (by decide) _) _

private theorem dag_cong_balOp_pow (isAnd : Bool) : ∀ (k d s₀ : Nat) (l₁ l₂ : List BForm),
    1 ≤ l₁.length → l₁.length = l₂.length → l₁.length ≤ 2 ^ k →
    (∀ i < l₁.length, DAGDerives d s₀ ((l₁.getD i (balDef isAnd)).iff (l₂.getD i (balDef isAnd)))) →
    max (bMaxDepth l₁) (bMaxDepth l₂) + k + 64 ≤ d →
    DAGDerives d (l₁.length * s₀ +
        (2 * l₁.length - 1) * (4 * (cDAGRule + 20) + 100) +
        4 * (cDAGRule + 20) * l₁.length * (bSumSize l₁ + bSumSize l₂))
      ((balOp isAnd l₁).iff (balOp isAnd l₂))
  | 0, _, _, [], _, hpos, _, _, _, _ => by simp at hpos
  | 0, d, s₀, [a], l₂, _, hlenEq, _, hall, _ => by
      rcases l₂ with _ | ⟨b, _ | _⟩ <;> try simp at hlenEq
      have h0 := hall 0 Nat.zero_lt_one
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at h0
      cases isAnd <;> simp only [balOp, bBigAnd.eq_def, balOr.eq_def] <;>
        exact h0.mono (Nat.le_refl d)
          (by rw [List.length_singleton, Nat.one_mul, Nat.add_assoc]; exact Nat.le_add_right _ _)
  | 0, _, _, _ :: _ :: _, _, _, _, hlen, _, _ => by simp at hlen
  | k + 1, _, _, [], _, hpos, _, _, _, _ => by simp at hpos
  | k + 1, d, s₀, [a], l₂, _, hlenEq, _, hall, _ => by
      rcases l₂ with _ | ⟨b, _ | _⟩ <;> try simp at hlenEq
      have h0 := hall 0 Nat.zero_lt_one
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at h0
      cases isAnd <;> simp only [balOp, bBigAnd.eq_def, balOr.eq_def] <;>
        exact h0.mono (Nat.le_refl d)
          (by rw [List.length_singleton, Nat.one_mul, Nat.add_assoc]; exact Nat.le_add_right _ _)
  | k + 1, d, s₀, a :: b :: rest, l₂, _, hlenEq, hlen, hall, hd => by
      let l₁ := a :: b :: rest
      have h2 : 2 ≤ l₁.length := Nat.le_add_left 2 rest.length
      have hl₂_eq : l₂.length = l₁.length := hlenEq.symm
      let half := l₁.length / 2
      let a₁ := l₁.take half; let a₂ := l₁.drop half
      let b₁ := l₂.take half; let b₂ := l₂.drop half
      have ha1_len : a₁.length = half := List.length_take_of_le (Nat.div_le_self _ _)
      have ha2_len : a₂.length = l₁.length - half := List.length_drop
      have hb1_len : b₁.length = half := List.length_take_of_le (hl₂_eq ▸ Nat.div_le_self _ _)
      have hb2_len : b₂.length = l₁.length - half := by rw [List.length_drop, hl₂_eq]
      have hpos1 : 1 ≤ a₁.length := ha1_len ▸ one_le_half h2
      have hpos2 : 1 ≤ a₂.length := ha2_len ▸ one_le_sub_half h2
      have hn_sum : a₁.length + a₂.length = l₁.length := by
        rw [ha1_len, ha2_len]; exact Nat.add_sub_of_le (Nat.div_le_self _ _)
      have hlen1 : a₁.length ≤ 2 ^ k := ha1_len ▸ half_le_pow hlen
      have hlen2 : a₂.length ≤ 2 ^ k := ha2_len ▸ sub_half_le_pow hlen
      have heq1 : a₁.length = b₁.length := ha1_len.trans hb1_len.symm
      have heq2 : a₂.length = b₂.length := ha2_len.trans hb2_len.symm
      have hsum1 : bSumSize l₁ = bSumSize a₁ + bSumSize a₂ := by
        rw [← bSumSize_append]; exact congrArg bSumSize (List.take_append_drop _ _).symm
      have hsum2 : bSumSize l₂ = bSumSize b₁ + bSumSize b₂ := by
        rw [← bSumSize_append]; exact congrArg bSumSize (List.take_append_drop _ _).symm
      have hsum_pair : bSumSize l₁ + bSumSize l₂ =
          (bSumSize a₁ + bSumSize b₁) + (bSumSize a₂ + bSumSize b₂) := by
        rw [hsum1, hsum2]; ac_rfl
      have hd_a1 : bMaxDepth a₁ ≤ bMaxDepth l₁ :=
        bMaxDepth_le_iff.mpr fun x hx => bDepth_le_bMaxDepth_of_mem (List.mem_of_mem_take hx)
      have hd_a2 : bMaxDepth a₂ ≤ bMaxDepth l₁ :=
        bMaxDepth_le_iff.mpr fun x hx => bDepth_le_bMaxDepth_of_mem (List.mem_of_mem_drop hx)
      have hd_b1 : bMaxDepth b₁ ≤ bMaxDepth l₂ :=
        bMaxDepth_le_iff.mpr fun x hx => bDepth_le_bMaxDepth_of_mem (List.mem_of_mem_take hx)
      have hd_b2 : bMaxDepth b₂ ≤ bMaxDepth l₂ :=
        bMaxDepth_le_iff.mpr fun x hx => bDepth_le_bMaxDepth_of_mem (List.mem_of_mem_drop hx)
      have hall1 : ∀ i < a₁.length,
          DAGDerives d s₀ ((a₁.getD i (balDef isAnd)).iff (b₁.getD i (balDef isAnd))) := fun i hi => by
        have hi' : i < half := ha1_len ▸ hi
        have hlt : i < l₁.length := Nat.lt_of_lt_of_le hi' (Nat.div_le_self _ _)
        have he1 : a₁.getD i (balDef isAnd) = l₁.getD i (balDef isAnd) := by
          dsimp only [a₁]; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_take_of_lt hi']
        have he2 : b₁.getD i (balDef isAnd) = l₂.getD i (balDef isAnd) := by
          dsimp only [b₁]; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_take_of_lt hi']
        rw [he1, he2]; exact hall i hlt
      have hall2 : ∀ i < a₂.length,
          DAGDerives d s₀ ((a₂.getD i (balDef isAnd)).iff (b₂.getD i (balDef isAnd))) := fun i hi => by
        have hlt : half + i < l₁.length := by rw [ha2_len] at hi; exact Nat.add_lt_of_lt_sub' hi
        have he1 : a₂.getD i (balDef isAnd) = l₁.getD (half + i) (balDef isAnd) := by
          dsimp only [a₂]; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
        have he2 : b₂.getD i (balDef isAnd) = l₂.getD (half + i) (balDef isAnd) := by
          dsimp only [b₂]; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
        rw [he1, he2]; exact hall (half + i) hlt
      have hd_sub1 : max (bMaxDepth a₁) (bMaxDepth b₁) + k + 64 ≤ d :=
        Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add
          (Nat.max_le.mpr ⟨le_maxL hd_a1, le_maxR hd_b1⟩) (Nat.le_succ k)) 64) hd
      have hd_sub2 : max (bMaxDepth a₂) (bMaxDepth b₂) + k + 64 ≤ d :=
        Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add
          (Nat.max_le.mpr ⟨le_maxL hd_a2, le_maxR hd_b2⟩) (Nat.le_succ k)) 64) hd
      have ih1 := dag_cong_balOp_pow isAnd k d s₀ a₁ b₁ hpos1 heq1 hlen1 hall1 hd_sub1
      have ih2 := dag_cong_balOp_pow isAnd k d s₀ a₂ b₂ hpos2 heq2 hlen2 hall2 hd_sub2
      have hDa1 : (balOp isAnd a₁).bDepth ≤ k + bMaxDepth l₁ :=
        bDepth_balOp_pow_le isAnd k (bMaxDepth l₁) a₁ hlen1
          (fun x hx => Nat.le_trans (bDepth_le_bMaxDepth_of_mem hx) hd_a1)
      have hDa2 : (balOp isAnd a₂).bDepth ≤ k + bMaxDepth l₁ :=
        bDepth_balOp_pow_le isAnd k (bMaxDepth l₁) a₂ hlen2
          (fun x hx => Nat.le_trans (bDepth_le_bMaxDepth_of_mem hx) hd_a2)
      have hDb1 : (balOp isAnd b₁).bDepth ≤ k + bMaxDepth l₂ :=
        bDepth_balOp_pow_le isAnd k (bMaxDepth l₂) b₁ (heq1 ▸ hlen1)
          (fun x hx => Nat.le_trans (bDepth_le_bMaxDepth_of_mem hx) hd_b1)
      have hDb2 : (balOp isAnd b₂).bDepth ≤ k + bMaxDepth l₂ :=
        bDepth_balOp_pow_le isAnd k (bMaxDepth l₂) b₂ (heq2 ▸ hlen2)
          (fun x hx => Nat.le_trans (bDepth_le_bMaxDepth_of_mem hx) hd_b2)
      have hD_cong : max (max (balOp isAnd a₁).bDepth (balOp isAnd b₁).bDepth)
          (max (balOp isAnd a₂).bDepth (balOp isAnd b₂).bDepth) + 60 ≤ d := by
        have hk : k + max (bMaxDepth l₁) (bMaxDepth l₂) + 60 ≤
            max (bMaxDepth l₁) (bMaxDepth l₂) + (k + 1) + 64 := by
          rw [Nat.add_comm k (max (bMaxDepth l₁) (bMaxDepth l₂))]
          exact Nat.add_le_add (Nat.add_le_add_left (Nat.le_succ k) _) (by decide)
        have hM : max (max (balOp isAnd a₁).bDepth (balOp isAnd b₁).bDepth)
            (max (balOp isAnd a₂).bDepth (balOp isAnd b₂).bDepth) ≤
            k + max (bMaxDepth l₁) (bMaxDepth l₂) :=
          Nat.max_le.mpr
            ⟨Nat.max_le.mpr ⟨Nat.le_trans hDa1 (Nat.add_le_add_left (Nat.le_max_left _ _) k),
               Nat.le_trans hDb1 (Nat.add_le_add_left (Nat.le_max_right _ _) k)⟩,
             Nat.max_le.mpr ⟨Nat.le_trans hDa2 (Nat.add_le_add_left (Nat.le_max_left _ _) k),
               Nat.le_trans hDb2 (Nat.add_le_add_left (Nat.le_max_right _ _) k)⟩⟩
        exact Nat.le_trans (Nat.add_le_add_right hM 60) (Nat.le_trans hk hd)
      have hSa1 : (balOp isAnd a₁).bSize ≤ 2 * bSumSize a₁ + 1 := bSize_balOp_le isAnd a₁
      have hSa2 : (balOp isAnd a₂).bSize ≤ 2 * bSumSize a₂ + 1 := bSize_balOp_le isAnd a₂
      have hSb1 : (balOp isAnd b₁).bSize ≤ 2 * bSumSize b₁ + 1 := bSize_balOp_le isAnd b₁
      have hSb2 : (balOp isAnd b₂).bSize ≤ 2 * bSumSize b₂ + 1 := bSize_balOp_le isAnd b₂
      have hc := cong_balOp_hc hSa1 hSb1 hSa2 hSb2 (cR := cDAGRule)
      have hl₂_2 : 2 ≤ l₂.length := hl₂_eq ▸ h2
      cases isAnd
      · simp only [balOp, Bool.false_eq_true, ↓reduceIte] at ih1 ih2 hD_cong hc ⊢
        rw [balOr_split h2, balOr_split hl₂_2]
        have heq_b : l₂.length / 2 = half := by rw [hl₂_eq]
        change DAGDerives d _ ((BForm.or (balOr a₁) (balOr a₂)).iff
          (.or (balOr (l₂.take (l₂.length / 2))) (balOr (l₂.drop (l₂.length / 2)))))
        rw [heq_b]
        refine (dag_cong_or ih1 ih2 hD_cong).mono (Nat.le_refl d) ?_
        exact bin_tree_comb hpos1 hpos2 hn_sum hsum_pair hc
      · simp only [balOp, ↓reduceIte] at ih1 ih2 hD_cong hc ⊢
        rw [bBigAnd_split h2, bBigAnd_split hl₂_2]
        have heq_b : l₂.length / 2 = half := by rw [hl₂_eq]
        change DAGDerives d _ ((BForm.and (bBigAnd a₁) (bBigAnd a₂)).iff
          (.and (bBigAnd (l₂.take (l₂.length / 2))) (bBigAnd (l₂.drop (l₂.length / 2)))))
        rw [heq_b]
        refine (dag_cong_and ih1 ih2 hD_cong).mono (Nat.le_refl d) ?_
        exact bin_tree_comb hpos1 hpos2 hn_sum hsum_pair hc

/-- Balanced conjunction congruence: pointwise `l₁[i] ↔ l₂[i]` lifts to `bBigAnd l₁ ↔ bBigAnd l₂`
in logarithmic depth and additive polynomial size. -/
theorem dag_cong_bBigAnd {d s₀ : Nat} {l₁ l₂ : List BForm}
    (hlen : l₁.length = l₂.length)
    (hall : ∀ i < l₁.length, DAGDerives d s₀ ((l₁.getD i .top).iff (l₂.getD i .top)))
    (hd : max (bMaxDepth l₁) (bMaxDepth l₂) + Nat.log2 l₁.length + 65 ≤ d) :
    DAGDerives d (l₁.length * s₀ +
        (2 * l₁.length + 1) * (4 * (cDAGRule + 20) + 100) +
        4 * (cDAGRule + 20) * l₁.length * (bSumSize l₁ + bSumSize l₂))
      ((bBigAnd l₁).iff (bBigAnd l₂)) := by
  cases l₁ with
  | nil =>
      cases l₂ with
      | nil =>
          simp only [bBigAnd]
          refine (dag_iff_refl (d := d) .top (Nat.le_trans (by decide) hd)).mono (Nat.le_refl d) ?_
          have hc := cDAGRule_ge_2000; simp only [BForm.bSize, List.length_nil, bSumSize]; omega
      | cons _ _ => simp at hlen
  | cons a rest =>
      let l₁ := a :: rest
      change max (bMaxDepth l₁) (bMaxDepth l₂) + Nat.log2 l₁.length + 65 ≤ d at hd
      have hne : l₁.length ≠ 0 := Nat.succ_ne_zero _
      have h1 := dag_cong_balOp_pow true (Nat.log2 l₁.length + 1) d s₀ l₁ l₂ (Nat.succ_pos _) hlen
        (len_le_pow_succ_log2 hne) hall (by omega)
      change DAGDerives d _ ((bBigAnd l₁).iff (bBigAnd l₂))
      refine h1.mono (Nat.le_refl d) ?_
      have hm := Nat.mul_le_mul_right (4 * (cDAGRule + 20) + 100)
        (Nat.le_trans (Nat.sub_le (2 * l₁.length) 1) (Nat.le_add_right (2 * l₁.length) 1))
      exact Nat.add_le_add_right (Nat.add_le_add_left hm _) _

/-- Balanced disjunction congruence: pointwise `l₁[i] ↔ l₂[i]` lifts to `balOr l₁ ↔ balOr l₂`
in logarithmic depth and additive polynomial size. -/
theorem dag_cong_balOr {d s₀ : Nat} {l₁ l₂ : List BForm}
    (hlen : l₁.length = l₂.length)
    (hall : ∀ i < l₁.length, DAGDerives d s₀ ((l₁.getD i .bot).iff (l₂.getD i .bot)))
    (hd : max (bMaxDepth l₁) (bMaxDepth l₂) + Nat.log2 l₁.length + 66 ≤ d) :
    DAGDerives d (l₁.length * s₀ +
        (2 * l₁.length + 1) * (4 * (cDAGRule + 20) + 100) +
        4 * (cDAGRule + 20) * l₁.length * (bSumSize l₁ + bSumSize l₂))
      ((balOr l₁).iff (balOr l₂)) := by
  cases l₁ with
  | nil =>
      cases l₂ with
      | nil =>
          simp only [balOr]
          refine (dag_iff_refl (d := d) .bot (Nat.le_trans (by decide) hd)).mono (Nat.le_refl d) ?_
          have hc := cDAGRule_ge_2000; simp only [BForm.bSize, List.length_nil, bSumSize]; omega
      | cons _ _ => simp at hlen
  | cons a rest =>
      let l₁ := a :: rest
      change max (bMaxDepth l₁) (bMaxDepth l₂) + Nat.log2 l₁.length + 66 ≤ d at hd
      have hne : l₁.length ≠ 0 := Nat.succ_ne_zero _
      have h1 := dag_cong_balOp_pow false (Nat.log2 l₁.length + 1) d s₀ l₁ l₂ (Nat.succ_pos _) hlen
        (len_le_pow_succ_log2 hne) hall (by omega)
      change DAGDerives d _ ((balOr l₁).iff (balOr l₂))
      refine h1.mono (Nat.le_refl d) ?_
      have hm := Nat.mul_le_mul_right (4 * (cDAGRule + 20) + 100)
        (Nat.le_trans (Nat.sub_le (2 * l₁.length) 1) (Nat.le_add_right (2 * l₁.length) 1))
      exact Nat.add_le_add_right (Nat.add_le_add_left hm _) _

private theorem cons_arith_combine {a b c d e f g h K : Nat}
    (hA : a ≤ 1200 * K) (hB : b ≤ 600 * K) (hC : c ≤ 6000 * K) (hD : d ≤ 6000 * K)
    (hE : e ≤ 1000 * K) (hF : f ≤ 1000 * K) (hG : g ≤ 600 * K) (hH : h ≤ 2000 * K) :
    a + (b + c + d) + (e + f + g) + h ≤ 20000 * K := by
  have h1 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hA (Nat.add_le_add (Nat.add_le_add hB hC) hD))
    (Nat.add_le_add (Nat.add_le_add hE hF) hG)) hH
  simp only [← Nat.add_mul] at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul_right K (by decide))

private theorem bBigAnd_cons_arith (len lg lg1 sφ sΓ sB sBC : Nat)
    (hlg : lg ≤ len) (hlg1 : lg1 ≤ len + 1)
    (hsB : sB ≤ 2 * sΓ + 1) (hsBC : sBC ≤ 2 * (sφ + sΓ) + 1) :
    600 * (lg1 + 2) * (sφ + sΓ + 1) +
      (len * (600 * (lg1 + 2) * (sφ + sΓ + 1)) +
        (2 * len + 1) * (1000 * sBC + 2000) + 1000 * len * sΓ) +
      420 * (sBC + sφ + sB) + 520 +
      ((len + 1) * (600 * (lg + 2) * (sΓ + 1) + 600 * (sφ + sΓ + 2)) +
        (2 * (len + 1) + 1) * (1000 * (sφ + sB + 1) + 2000) + 1000 * (len + 1) * (sφ + sΓ)) +
      20 * (sBC + (sφ + sB + 1)) + 40 ≤
    20000 * (len + 3) * (len + 3) * (sφ + sΓ + 2) := by
  have hn1 : 1 ≤ len + 3 := Nat.le_add_left 1 _
  have hnn : len + 3 ≤ (len + 3) * (len + 3) := Nat.le_mul_self _
  have h1M : sφ + sΓ + 2 ≤ (len + 3) * (sφ + sΓ + 2) := Nat.le_mul_of_pos_left _ hn1
  have hnM : (len + 3) * (sφ + sΓ + 2) ≤ (len + 3) * (len + 3) * (sφ + sΓ + 2) :=
    Nat.mul_le_mul_right _ hnn
  have hA : (len + 1) * (600 * (lg + 2) * (sΓ + 1) + 600 * (sφ + sΓ + 2)) ≤
      1200 * ((len + 3) * (len + 3) * (sφ + sΓ + 2)) := by
    have h1 : 600 * (lg + 2) * (sΓ + 1) ≤ 600 * ((len + 3) * (sφ + sΓ + 2)) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 600 (Nat.mul_le_mul (by omega) (by omega))
    have h2 : 600 * (lg + 2) * (sΓ + 1) + 600 * (sφ + sΓ + 2) ≤
        1200 * ((len + 3) * (sφ + sΓ + 2)) := by
      have := Nat.add_le_add h1 (Nat.mul_le_mul_left 600 h1M)
      rw [← Nat.add_mul] at this; exact this
    calc (len + 1) * (600 * (lg + 2) * (sΓ + 1) + 600 * (sφ + sΓ + 2))
        ≤ (len + 3) * (1200 * ((len + 3) * (sφ + sΓ + 2))) := Nat.mul_le_mul (by omega) h2
      _ = 1200 * ((len + 3) * (len + 3) * (sφ + sΓ + 2)) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
  have hB : len * (600 * (lg1 + 2) * (sφ + sΓ + 1)) ≤
      600 * ((len + 3) * (len + 3) * (sφ + sΓ + 2)) := by
    have h1 : 600 * (lg1 + 2) * (sφ + sΓ + 1) ≤ 600 * ((len + 3) * (sφ + sΓ + 2)) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 600 (Nat.mul_le_mul (by omega) (by omega))
    calc len * (600 * (lg1 + 2) * (sφ + sΓ + 1))
        ≤ (len + 3) * (600 * ((len + 3) * (sφ + sΓ + 2))) := Nat.mul_le_mul (by omega) h1
      _ = 600 * ((len + 3) * (len + 3) * (sφ + sΓ + 2)) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
  have hC : (2 * (len + 1) + 1) * (1000 * (sφ + sB + 1) + 2000) ≤
      6000 * ((len + 3) * (sφ + sΓ + 2)) := by
    calc (2 * (len + 1) + 1) * (1000 * (sφ + sB + 1) + 2000)
        ≤ 2 * (len + 3) * (3000 * (sφ + sΓ + 2)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 6000 * ((len + 3) * (sφ + sΓ + 2)) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (len + 3) 3000, ← Nat.mul_assoc]
  have hD : (2 * len + 1) * (1000 * sBC + 2000) ≤ 6000 * ((len + 3) * (sφ + sΓ + 2)) := by
    calc (2 * len + 1) * (1000 * sBC + 2000)
        ≤ 2 * (len + 3) * (3000 * (sφ + sΓ + 2)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 6000 * ((len + 3) * (sφ + sΓ + 2)) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (len + 3) 3000, ← Nat.mul_assoc]
  have hE : 1000 * (len + 1) * (sφ + sΓ) ≤ 1000 * ((len + 3) * (sφ + sΓ + 2)) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 1000 (Nat.mul_le_mul (by omega) (by omega))
  have hF : 1000 * len * sΓ ≤ 1000 * ((len + 3) * (sφ + sΓ + 2)) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 1000 (Nat.mul_le_mul (by omega) (by omega))
  have hG : 600 * (lg1 + 2) * (sφ + sΓ + 1) ≤ 600 * ((len + 3) * (sφ + sΓ + 2)) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 600 (Nat.mul_le_mul (by omega) (by omega))
  have hH : 420 * (sBC + sφ + sB) + 520 + 20 * (sBC + (sφ + sB + 1)) + 40 ≤
      2000 * (sφ + sΓ + 2) := by omega
  have hfin : 20000 * (len + 3) * (len + 3) * (sφ + sΓ + 2) =
      20000 * ((len + 3) * (len + 3) * (sφ + sΓ + 2)) := by
    rw [Nat.mul_assoc 20000 (len + 3) (len + 3), Nat.mul_assoc 20000 _ (sφ + sΓ + 2)]
  rw [hfin]
  have hcomb := cons_arith_combine hA hB
    (Nat.le_trans hC (Nat.mul_le_mul_left _ hnM)) (Nat.le_trans hD (Nat.mul_le_mul_left _ hnM))
    (Nat.le_trans hE (Nat.mul_le_mul_left _ hnM)) (Nat.le_trans hF (Nat.mul_le_mul_left _ hnM))
    (Nat.le_trans hG (Nat.mul_le_mul_left _ hnM)) (Nat.le_trans hH (Nat.mul_le_mul_left _ (Nat.le_trans h1M hnM)))
  calc _ = ((len + 1) * (600 * (lg + 2) * (sΓ + 1) + 600 * (sφ + sΓ + 2))) +
            ((len * (600 * (lg1 + 2) * (sφ + sΓ + 1)) +
              (2 * (len + 1) + 1) * (1000 * (sφ + sB + 1) + 2000)) +
              (2 * len + 1) * (1000 * sBC + 2000)) +
            ((1000 * (len + 1) * (sφ + sΓ) + 1000 * len * sΓ) +
              600 * (lg1 + 2) * (sφ + sΓ + 1)) +
            (420 * (sBC + sφ + sB) + 520 + 20 * (sBC + (sφ + sB + 1)) + 40) := by ac_rfl
    _ ≤ _ := hcomb

/-- Head decomposition of `bBigAnd`: `⊢ bBigAnd (φ :: Γ) ↔ φ ∧ bBigAnd Γ`. -/
theorem dag_bBigAnd_cons_iff {d : Nat} (φ : BForm) (Γ : List BForm)
    (hd : max φ.bDepth (bMaxDepth Γ) + Nat.log2 (Γ.length + 1) + 24 ≤ d) :
    DAGDerives d (20000 * (Γ.length + 3) * (Γ.length + 3) * (φ.bSize + bSumSize Γ + 2))
      ((bBigAnd (φ :: Γ)).iff (.and φ (bBigAnd Γ))) := by
  have hd_cons : bMaxDepth (φ :: Γ) = max φ.bDepth (bMaxDepth Γ) := rfl
  have hs_cons : bSumSize (φ :: Γ) = φ.bSize + bSumSize Γ := rfl
  have hD_big : (bBigAnd Γ).bDepth ≤ Nat.log2 Γ.length + bMaxDepth Γ + 1 :=
    bDepth_bBigAnd_le Γ (bMaxDepth Γ) (fun x hx => bDepth_le_bMaxDepth_of_mem hx)
  have hD_bigC : (bBigAnd (φ :: Γ)).bDepth ≤ Nat.log2 (Γ.length + 1) + bMaxDepth (φ :: Γ) + 1 := by
    have := bDepth_bBigAnd_le (φ :: Γ) (bMaxDepth (φ :: Γ)) (fun x hx => bDepth_le_bMaxDepth_of_mem hx)
    simpa only [List.length_cons] using this
  have hS_big : (bBigAnd Γ).bSize ≤ 2 * bSumSize Γ + 1 := bSize_bBigAnd_le Γ
  have hS_bigC : (bBigAnd (φ :: Γ)).bSize ≤ 2 * (φ.bSize + bSumSize Γ) + 1 := by
    simpa [hs_cons] using bSize_bBigAnd_le (φ :: Γ)
  have hlog_le : Nat.log2 Γ.length ≤ Nat.log2 (Γ.length + 1) := nat_log2_mono (by omega)
  have hfwd_φ := dag_bBigAnd_proj (d := d) (φ :: Γ) φ List.mem_cons_self (by simp [hd_cons]; omega)
  have hfwd_Γ := dag_bBigAnd_intro (bBigAnd (φ :: Γ)) Γ
    (s₀ := 600 * (Nat.log2 (Γ.length + 1) + 2) * (φ.bSize + bSumSize Γ + 1))
    (fun i hi => by
      have hmem : Γ.getD i .top ∈ φ :: Γ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.mem_cons_of_mem _ (List.getElem_mem hi)
      simpa only [List.length_cons, hs_cons] using
        dag_bBigAnd_proj (d := d) (φ :: Γ) (Γ.getD i .top) hmem (by simp [hd_cons]; omega))
    (by omega)
  have hfwd := dag_andI_under hfwd_φ hfwd_Γ (by omega)
  have hbwd := dag_bBigAnd_intro (.and φ (bBigAnd Γ)) (φ :: Γ)
    (s₀ := 600 * (Nat.log2 Γ.length + 2) * (bSumSize Γ + 1) +
      600 * (φ.bSize + bSumSize Γ + 2))
    (fun i hi => by
      cases i with
      | zero =>
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
          exact (DAGDerives.ax (.axAndEL φ (bBigAnd Γ)) (d := d)
            (s := 2 * φ.bSize + (bBigAnd Γ).bSize + 2)
            (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
            (by simp only [FregeAxiom.formula, BForm.bSize]; omega)).mono (Nat.le_refl d) (by omega)
      | succ j =>
          have hj : j < Γ.length := by simp at hi; omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_eq_getElem hj,
            Option.getD_some]
          have hER := DAGDerives.ax (.axAndER φ (bBigAnd Γ)) (d := d)
            (s := φ.bSize + 2 * (bBigAnd Γ).bSize + 2)
            (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
            (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
          have hpr := dag_bBigAnd_proj (d := d) Γ Γ[j] (List.getElem_mem hj) (by omega)
          have hDj : Γ[j].bDepth ≤ bMaxDepth Γ := bDepth_le_bMaxDepth_of_mem (List.getElem_mem hj)
          have hSj : Γ[j].bSize ≤ bSumSize Γ := bSize_le_bSumSize_of_mem (List.getElem_mem hj)
          exact (dag_syl hER hpr (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d)
            (by simp only [BForm.bSize]; omega))
    (by simp only [List.length_cons, hd_cons, BForm.bDepth]; omega)
  refine (dag_iff_intro hfwd hbwd (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d) ?_
  have hle := bBigAnd_cons_arith Γ.length (Nat.log2 Γ.length) (Nat.log2 (Γ.length + 1))
    φ.bSize (bSumSize Γ) (bBigAnd Γ).bSize (bBigAnd (φ :: Γ)).bSize
    (Nat.log2_le_self _) (Nat.log2_le_self _) hS_big hS_bigC
  simp only [List.length_cons, hs_cons, BForm.bSize]
  clear * - hle; omega

private theorem balOr_cons_step (A B1 B2 C1 C2 D E F1 F2 G1 G2 H1 H2 I : Nat)
    (hB : B1 ≤ B2) (hC : C1 ≤ C2) (hF : F1 ≤ F2) (hG : G1 ≤ G2) (hH : H1 ≤ H2) :
    A + B1 + C1 + (D + (E + F1 + G1) + H1) + I ≤
    D + (E + F2 + G2) + H2 + (A + B2 + C2) + I := by
  omega

private theorem balOr_cons_arith (len lg lg1 sφ sΔ sB sBC : Nat)
    (hlg : lg ≤ len) (hlg1 : lg1 ≤ len + 1)
    (hsB : sB ≤ 2 * sΔ + 1) (hsBC : sBC ≤ 2 * (sφ + sΔ) + 1) :
    (len + 1) * (600 * (lg + 2) * (sΔ + 1) + 600 * (sφ + sΔ + 2)) +
      (2 * (len + 1) + 1) * (100 * (sφ + sB + 1) + 100) + 100 * (len + 1) * (sφ + sΔ) +
      (600 * (lg1 + 2) * (sφ + sΔ + 1) +
        (len * (600 * (lg1 + 2) * (sφ + sΔ + 1)) +
          (2 * len + 1) * (100 * sBC + 100) + 100 * len * sΔ) +
        60 * (sφ + sB + sBC) + 60) +
      20 * (sBC + (sφ + sB + 1)) + 40 ≤
    20000 * (len + 3) * (len + 3) * (sφ + sΔ + 2) := by
  have h1 : (2 * (len + 1) + 1) * (100 * (sφ + sB + 1) + 100) ≤
      (2 * (len + 1) + 1) * (1000 * (sφ + sB + 1) + 2000) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ (by decide)) (by decide))
  have h2 : 100 * (len + 1) * (sφ + sΔ) ≤ 1000 * (len + 1) * (sφ + sΔ) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have h3 : (2 * len + 1) * (100 * sBC + 100) ≤ (2 * len + 1) * (1000 * sBC + 2000) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ (by decide)) (by decide))
  have h4 : 100 * len * sΔ ≤ 1000 * len * sΔ :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have h5 : 60 * (sφ + sB + sBC) + 60 ≤ 420 * (sBC + sφ + sB) + 520 := by
    rw [show sφ + sB + sBC = sBC + sφ + sB by ac_rfl]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by decide)) (by decide)
  have hbig := bBigAnd_cons_arith len lg lg1 sφ sΔ sB sBC hlg hlg1 hsB hsBC
  rw [Nat.add_assoc _ (420 * (sBC + sφ + sB)) 520,
    Nat.add_assoc _ (20 * (sBC + (sφ + sB + 1))) 40] at hbig
  rw [Nat.add_assoc _ (20 * (sBC + (sφ + sB + 1))) 40]
  exact Nat.le_trans (balOr_cons_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5) hbig

/-- Head decomposition of `balOr`: `⊢ balOr (φ :: Δ) ↔ φ ∨ balOr Δ`. -/
theorem dag_balOr_cons_iff {d : Nat} (φ : BForm) (Δ : List BForm)
    (hd : max φ.bDepth (bMaxDepth Δ) + Nat.log2 (Δ.length + 1) + 24 ≤ d) :
    DAGDerives d (20000 * (Δ.length + 3) * (Δ.length + 3) * (φ.bSize + bSumSize Δ + 2))
      ((balOr (φ :: Δ)).iff (.or φ (balOr Δ))) := by
  have hd_cons : bMaxDepth (φ :: Δ) = max φ.bDepth (bMaxDepth Δ) := rfl
  have hs_cons : bSumSize (φ :: Δ) = φ.bSize + bSumSize Δ := rfl
  have hD_big : (balOr Δ).bDepth ≤ Nat.log2 Δ.length + bMaxDepth Δ + 1 :=
    bDepth_balOr_le Δ (bMaxDepth Δ) (fun x hx => bDepth_le_bMaxDepth_of_mem hx)
  have hD_bigC : (balOr (φ :: Δ)).bDepth ≤ Nat.log2 (Δ.length + 1) + bMaxDepth (φ :: Δ) + 1 := by
    have := bDepth_balOr_le (φ :: Δ) (bMaxDepth (φ :: Δ)) (fun x hx => bDepth_le_bMaxDepth_of_mem hx)
    simpa only [List.length_cons] using this
  have hS_big : (balOr Δ).bSize ≤ 2 * bSumSize Δ + 1 := bSize_balOr_le Δ
  have hS_bigC : (balOr (φ :: Δ)).bSize ≤ 2 * (φ.bSize + bSumSize Δ) + 1 := by
    simpa [hs_cons] using bSize_balOr_le (φ :: Δ)
  have hlog_le : Nat.log2 Δ.length ≤ Nat.log2 (Δ.length + 1) := nat_log2_mono (by omega)
  have hfwd := dag_balOr_elim (φ :: Δ) (.or φ (balOr Δ))
    (s₀ := 600 * (Nat.log2 Δ.length + 2) * (bSumSize Δ + 1) +
      600 * (φ.bSize + bSumSize Δ + 2))
    (fun i hi => by
      cases i with
      | zero =>
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
          exact (DAGDerives.ax (.axOrIL φ (balOr Δ)) (d := d)
            (s := 2 * φ.bSize + (balOr Δ).bSize + 2)
            (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
            (by simp only [FregeAxiom.formula, BForm.bSize]; omega)).mono (Nat.le_refl d) (by omega)
      | succ j =>
          have hj : j < Δ.length := by simp at hi; omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_eq_getElem hj,
            Option.getD_some]
          have hin := dag_balOr_intro (d := d) Δ Δ[j] (List.getElem_mem hj) (by omega)
          have hIR := DAGDerives.ax (.axOrIR φ (balOr Δ)) (d := d)
            (s := φ.bSize + 2 * (balOr Δ).bSize + 2)
            (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
            (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
          have hDj : Δ[j].bDepth ≤ bMaxDepth Δ := bDepth_le_bMaxDepth_of_mem (List.getElem_mem hj)
          have hSj : Δ[j].bSize ≤ bSumSize Δ := bSize_le_bSumSize_of_mem (List.getElem_mem hj)
          exact (dag_syl hin hIR (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d)
            (by simp only [BForm.bSize]; omega))
    (by simp only [List.length_cons, hd_cons, BForm.bDepth]; omega)
  have hbwd_φ := dag_balOr_intro (d := d) (φ :: Δ) φ List.mem_cons_self (by simp [hd_cons]; omega)
  have hbwd_Δ := dag_balOr_elim Δ (balOr (φ :: Δ))
    (s₀ := 600 * (Nat.log2 (Δ.length + 1) + 2) * (φ.bSize + bSumSize Δ + 1))
    (fun i hi => by
      have hmem : Δ.getD i .bot ∈ φ :: Δ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.mem_cons_of_mem _ (List.getElem_mem hi)
      simpa only [List.length_cons, hs_cons] using
        dag_balOr_intro (d := d) (φ :: Δ) (Δ.getD i .bot) hmem (by simp [hd_cons]; omega))
    (by omega)
  have hbwd := dag_orE hbwd_φ hbwd_Δ (by omega)
  refine (dag_iff_intro hfwd hbwd (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d) ?_
  have hle := balOr_cons_arith Δ.length (Nat.log2 Δ.length) (Nat.log2 (Δ.length + 1))
    φ.bSize (bSumSize Δ) (balOr Δ).bSize (balOr (φ :: Δ)).bSize
    (Nat.log2_le_self _) (Nat.log2_le_self _) hS_big hS_bigC
  simp only [List.length_cons, hs_cons, BForm.bSize]
  clear * - hle; omega

/-- Structural sequent weakening/permutation/contraction rule on `bSeqForm`:
if `Γ₁ ⊆ Γ₂` and `Δ₁ ⊆ Δ₂`, then `bSeqForm Γ₁ Δ₁` yields `bSeqForm Γ₂ Δ₂`. -/
theorem dag_struct {d s : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List BForm}
    (h : DAGDerives d s (bSeqForm Γ₁ Δ₁))
    (hΓ : ∀ φ ∈ Γ₁, φ ∈ Γ₂) (hΔ : ∀ φ ∈ Δ₁, φ ∈ Δ₂)
    (hd : max (max (bMaxDepth Γ₁) (bMaxDepth Γ₂)) (max (bMaxDepth Δ₁) (bMaxDepth Δ₂)) +
      max (max (Nat.log2 Γ₁.length) (Nat.log2 Γ₂.length))
        (max (Nat.log2 Δ₁.length) (Nat.log2 Δ₂.length)) + 24 ≤ d) :
    DAGDerives d (s + 4000 * (Γ₁.length + Γ₂.length + Δ₁.length + Δ₂.length + 4) *
        (Γ₁.length + Γ₂.length + Δ₁.length + Δ₂.length + 4) *
        (bSumSize Γ₁ + bSumSize Γ₂ + bSumSize Δ₁ + bSumSize Δ₂ + 4))
      (bSeqForm Γ₂ Δ₂) := by
  have hD_G1 := bDepth_bBigAnd_le Γ₁ (bMaxDepth Γ₁) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hD_G2 := bDepth_bBigAnd_le Γ₂ (bMaxDepth Γ₂) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hD_D1 := bDepth_balOr_le Δ₁ (bMaxDepth Δ₁) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hD_D2 := bDepth_balOr_le Δ₂ (bMaxDepth Δ₂) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hS_G1 := bSize_bBigAnd_le Γ₁; have hS_G2 := bSize_bBigAnd_le Γ₂
  have hS_D1 := bSize_balOr_le Δ₁; have hS_D2 := bSize_balOr_le Δ₂
  have hlogG2 : Nat.log2 Γ₂.length ≤ Γ₂.length := Nat.log2_le_self _
  have hlogD2 : Nat.log2 Δ₂.length ≤ Δ₂.length := Nat.log2_le_self _
  have hL := dag_bBigAnd_intro (bBigAnd Γ₂) Γ₁
    (s₀ := 600 * (Nat.log2 Γ₂.length + 2) * (bSumSize Γ₂ + 1))
    (fun i hi => by
      have hm : Γ₁.getD i .top ∈ Γ₂ := hΓ _ (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi)
      exact dag_bBigAnd_proj (d := d) Γ₂ _ hm (by omega))
    (by omega)
  have hR := dag_balOr_elim Δ₁ (balOr Δ₂)
    (s₀ := 600 * (Nat.log2 Δ₂.length + 2) * (bSumSize Δ₂ + 1))
    (fun i hi => by
      have hm : Δ₁.getD i .bot ∈ Δ₂ := hΔ _ (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi)
      exact dag_balOr_intro (d := d) Δ₂ _ hm (by omega))
    (by omega)
  have h1 := dag_syl hL h (by omega)
  have h2 := dag_syl h1 hR (by omega)
  refine h2.mono (Nat.le_refl d) ?_
  clear hL hR h1 h2 h
  let N := Γ₁.length + Γ₂.length + Δ₁.length + Δ₂.length + 4
  let M := bSumSize Γ₁ + bSumSize Γ₂ + bSumSize Δ₁ + bSumSize Δ₂ + 4
  have hp1 : Γ₁.length * (600 * (Nat.log2 Γ₂.length + 2) * (bSumSize Γ₂ + 1)) ≤ 600 * (N * N * M) := by
    have ha : 600 * (Nat.log2 Γ₂.length + 2) * (bSumSize Γ₂ + 1) ≤ 600 * (N * M) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 600 (Nat.mul_le_mul (by omega) (by omega))
    calc Γ₁.length * (600 * (Nat.log2 Γ₂.length + 2) * (bSumSize Γ₂ + 1))
        ≤ N * (600 * (N * M)) := Nat.mul_le_mul (by omega) ha
      _ = 600 * (N * N * M) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
  have hp2 : Δ₁.length * (600 * (Nat.log2 Δ₂.length + 2) * (bSumSize Δ₂ + 1)) ≤ 600 * (N * N * M) := by
    have ha : 600 * (Nat.log2 Δ₂.length + 2) * (bSumSize Δ₂ + 1) ≤ 600 * (N * M) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 600 (Nat.mul_le_mul (by omega) (by omega))
    calc Δ₁.length * (600 * (Nat.log2 Δ₂.length + 2) * (bSumSize Δ₂ + 1))
        ≤ N * (600 * (N * M)) := Nat.mul_le_mul (by omega) ha
      _ = 600 * (N * N * M) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
  have hp3 : (2 * Γ₁.length + 1) * (1000 * (bBigAnd Γ₂).bSize + 2000) ≤ 6000 * (N * M) := by
    calc (2 * Γ₁.length + 1) * (1000 * (bBigAnd Γ₂).bSize + 2000)
        ≤ 2 * N * (3000 * M) := Nat.mul_le_mul (by omega) (by omega)
      _ = 6000 * (N * M) := by rw [Nat.mul_assoc, Nat.mul_left_comm N 3000, ← Nat.mul_assoc]
  have hp4 : 1000 * Γ₁.length * bSumSize Γ₁ ≤ 1000 * (N * M) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 1000 (Nat.mul_le_mul (by omega) (by omega))
  have hp5' : (2 * Δ₁.length + 1) * (100 * (balOr Δ₂).bSize + 100) ≤ 600 * (N * M) := by
    calc (2 * Δ₁.length + 1) * (100 * (balOr Δ₂).bSize + 100)
        ≤ 2 * N * (300 * M) := Nat.mul_le_mul (by omega) (by omega)
      _ = 600 * (N * M) := by rw [Nat.mul_assoc, Nat.mul_left_comm N 300, ← Nat.mul_assoc]
  have hp6 : 100 * Δ₁.length * bSumSize Δ₁ ≤ 100 * (N * M) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 100 (Nat.mul_le_mul (by omega) (by omega))
  have hp7 : 90 * ((bBigAnd Γ₂).bSize + (bBigAnd Γ₁).bSize + (balOr Δ₁).bSize) + 130 +
      (90 * ((bBigAnd Γ₂).bSize + (balOr Δ₁).bSize + (balOr Δ₂).bSize) + 130) ≤ 1000 * M := by omega
  have h4N : 4 * (N * M) ≤ N * N * M := by
    calc 4 * (N * M) ≤ N * (N * M) := Nat.mul_le_mul_right (N * M) (by omega)
      _ = N * N * M := (Nat.mul_assoc N N M).symm
  have h16M : 16 * M ≤ N * N * M := by
    have h16 : 16 ≤ N * N := by
      have := Nat.mul_le_mul (show 4 ≤ N by omega) (show 4 ≤ N by omega); omega
    exact Nat.mul_le_mul_right M h16
  have hNM_le : 7700 * (N * M) ≤ 2000 * (N * N * M) := by
    have h1 : 7700 * (N * M) ≤ 2000 * (4 * (N * M)) := by
      rw [← Nat.mul_assoc 2000 4 (N * M)]; exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_trans h1 (Nat.mul_le_mul_left 2000 h4N)
  have hM_le : 1000 * M ≤ 100 * (N * N * M) := by
    have h1 : 1000 * M ≤ 100 * (16 * M) := by
      rw [← Nat.mul_assoc 100 16 M]; exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_trans h1 (Nat.mul_le_mul_left 100 h16M)
  have hfin : 4000 * N * N * M = 4000 * (N * N * M) := by
    rw [Nat.mul_assoc 4000 N N, Nat.mul_assoc 4000 (N * N) M]
  change _ ≤ s + 4000 * N * N * M
  rw [hfin]
  have hp3' : (2 * Γ₁.length + 1) * (1000 * (bBigAnd Γ₂).bSize + 2000) +
      1000 * Γ₁.length * bSumSize Γ₁ +
      (2 * Δ₁.length + 1) * (100 * (balOr Δ₂).bSize + 100) +
      100 * Δ₁.length * bSumSize Δ₁ ≤ 2000 * (N * N * M) :=
    Nat.le_trans (by clear * - hp3 hp4 hp5' hp6; omega) hNM_le
  have hp7' : 90 * ((bBigAnd Γ₂).bSize + (bBigAnd Γ₁).bSize + (balOr Δ₁).bSize) + 130 +
      (90 * ((bBigAnd Γ₂).bSize + (balOr Δ₁).bSize + (balOr Δ₂).bSize) + 130) ≤
      100 * (N * N * M) := Nat.le_trans hp7 hM_le
  have hsum : ∀ (a b c d K : Nat), a ≤ 600 * K → b ≤ 600 * K → c ≤ 2000 * K → d ≤ 100 * K →
      s + (a + b + c + d) ≤ s + 4000 * K := fun a b c d K ha hb hc hd => by omega
  have hcomb := hsum _ _ _ _ (N * N * M) hp1 hp2 hp3' hp7'
  calc _ = s + (Γ₁.length * (600 * (Nat.log2 Γ₂.length + 2) * (bSumSize Γ₂ + 1)) +
                Δ₁.length * (600 * (Nat.log2 Δ₂.length + 2) * (bSumSize Δ₂ + 1)) +
                ((2 * Γ₁.length + 1) * (1000 * (bBigAnd Γ₂).bSize + 2000) +
                  1000 * Γ₁.length * bSumSize Γ₁ +
                  (2 * Δ₁.length + 1) * (100 * (balOr Δ₂).bSize + 100) +
                  100 * Δ₁.length * bSumSize Δ₁) +
                (90 * ((bBigAnd Γ₂).bSize + (bBigAnd Γ₁).bSize + (balOr Δ₁).bSize) + 130 +
                  (90 * ((bBigAnd Γ₂).bSize + (balOr Δ₁).bSize + (balOr Δ₂).bSize) + 130))) := by
          ac_rfl
    _ ≤ s + 4000 * (N * N * M) := hcomb

/-- If every entry of `l` is provably equivalent to `⊤`, then `bBigAnd l ↔ ⊤`. -/
theorem dag_bBigAnd_all_top {d s₀ : Nat} (l : List BForm)
    (hall : ∀ i < l.length, DAGDerives d s₀ ((l.getD i .top).iff .top))
    (hd : bMaxDepth l + Nat.log2 l.length + 24 ≤ d) :
    DAGDerives d (l.length * (s₀ + 60) + (2 * l.length + 1) * 3000 + 1100 * l.length * bSumSize l +
        100 * bSumSize l + 200)
      ((bBigAnd l).iff .top) := by
  have hD := bDepth_bBigAnd_le l (bMaxDepth l) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hS := bSize_bBigAnd_le l
  have hfwd := dag_weaken (bBigAnd l) (DAGDerives.ax .axTop (d := d) (s := 1) (Nat.zero_le d) (Nat.le_refl 1))
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
  have hbwd := dag_bBigAnd_intro .top l (s₀ := s₀ + 10 * bSumSize l + 60)
    (fun i hi => by
      have hi_mem : l.getD i .top ∈ l := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi
      have hSi := bSize_le_bSumSize_of_mem hi_mem
      have hDi := bDepth_le_bMaxDepth_of_mem hi_mem
      exact (dag_iff_mpr (hall i hi) (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d)
        (by simp only [BForm.bSize]; omega))
    (by simp only [BForm.bDepth]; omega)
  refine (dag_iff_intro hfwd hbwd (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)).mono
    (Nat.le_refl d) ?_
  have hmul : l.length * (s₀ + 10 * bSumSize l + 60) =
      l.length * (s₀ + 60) + 10 * l.length * bSumSize l := by
    rw [show s₀ + 10 * bSumSize l + 60 = (s₀ + 60) + 10 * bSumSize l by omega,
      Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm l.length 10]
  have h1100 : 10 * l.length * bSumSize l + 1000 * l.length * bSumSize l ≤
      1100 * l.length * bSumSize l := by
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  simp only [FregeAxiom.formula, BForm.bSize] at *
  clear hfwd hbwd; omega

/-- If some entry `i₀ < l.length` is provably equivalent to `⊥`, then `bBigAnd l ↔ ⊥`. -/
theorem dag_bBigAnd_has_bot {d s₀ : Nat} (l : List BForm) (i₀ : Nat) (hi₀ : i₀ < l.length)
    (hbot : DAGDerives d s₀ ((l.getD i₀ .top).iff .bot))
    (hd : bMaxDepth l + Nat.log2 l.length + 24 ≤ d) :
    DAGDerives d (s₀ + 600 * (Nat.log2 l.length + 2) * (bSumSize l + 1) + 500 * bSumSize l + 800)
      ((bBigAnd l).iff .bot) := by
  have hmem : l.getD i₀ .top ∈ l := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₀, Option.getD_some]
    exact List.getElem_mem hi₀
  have hD := bDepth_bBigAnd_le l (bMaxDepth l) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hS := bSize_bBigAnd_le l
  have hDi := bDepth_le_bMaxDepth_of_mem hmem
  have hSi := bSize_le_bSumSize_of_mem hmem
  have hpr := dag_bBigAnd_proj (d := d) l (l.getD i₀ .top) hmem (by omega)
  have hmp := dag_iff_mp hbot (by simp only [BForm.bDepth]; omega)
  have hfwd := dag_syl hpr hmp (by simp only [BForm.bDepth]; omega)
  have hbwd := DAGDerives.ax (.axBotE (bBigAnd l)) (d := d) (s := (bBigAnd l).bSize + 2)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
  refine (dag_iff_intro hfwd hbwd (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize]; clear hfwd hbwd hpr hmp; omega

/-- If every entry of `l` is provably equivalent to `⊥`, then `balOr l ↔ ⊥`. -/
theorem dag_balOr_all_bot {d s₀ : Nat} (l : List BForm)
    (hall : ∀ i < l.length, DAGDerives d s₀ ((l.getD i .bot).iff .bot))
    (hd : bMaxDepth l + Nat.log2 l.length + 24 ≤ d) :
    DAGDerives d (l.length * (s₀ + 60) + (2 * l.length + 1) * 200 + 120 * l.length * bSumSize l +
        100 * bSumSize l + 200)
      ((balOr l).iff .bot) := by
  have hD := bDepth_balOr_le l (bMaxDepth l) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hS := bSize_balOr_le l
  have hfwd := dag_balOr_elim l .bot (s₀ := s₀ + 10 * bSumSize l + 60)
    (fun i hi => by
      have hi_mem : l.getD i .bot ∈ l := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi
      have hSi := bSize_le_bSumSize_of_mem hi_mem
      have hDi := bDepth_le_bMaxDepth_of_mem hi_mem
      exact (dag_iff_mp (hall i hi) (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d)
        (by simp only [BForm.bSize]; omega))
    (by simp only [BForm.bDepth]; omega)
  have hbwd := DAGDerives.ax (.axBotE (balOr l)) (d := d) (s := (balOr l).bSize + 2)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
  refine (dag_iff_intro hfwd hbwd (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d) ?_
  have hmul : l.length * (s₀ + 10 * bSumSize l + 60) =
      l.length * (s₀ + 60) + 10 * l.length * bSumSize l := by
    rw [show s₀ + 10 * bSumSize l + 60 = (s₀ + 60) + 10 * bSumSize l by omega,
      Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm l.length 10]
  have h120 : 10 * l.length * bSumSize l + 100 * l.length * bSumSize l ≤
      120 * l.length * bSumSize l := by
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  simp only [BForm.bSize]; clear hfwd hbwd; omega

/-- Unique-active-entry collapsing for `balOr`: if entry `i₀ < l.length` satisfies `l[i₀] ↔ T` and
all other entries `i ≠ i₀` satisfy `l[i] ↔ ⊥`, then `balOr l ↔ T`. -/
theorem dag_balOr_unique_entry {d s₀ : Nat} (l : List BForm) (T : BForm) (i₀ : Nat)
    (hi₀ : i₀ < l.length)
    (hact : DAGDerives d s₀ ((l.getD i₀ .bot).iff T))
    (hother : ∀ i < l.length, i ≠ i₀ → DAGDerives d s₀ ((l.getD i .bot).iff .bot))
    (hd : max T.bDepth (bMaxDepth l) + Nat.log2 l.length + 24 ≤ d) :
    DAGDerives d ((l.length + 1) * (s₀ + 400 * (bSumSize l + T.bSize) + 400) +
        (2 * l.length + 1) * (100 * T.bSize + 100) + 100 * l.length * bSumSize l +
        600 * (Nat.log2 l.length + 2) * (bSumSize l + 1))
      ((balOr l).iff T) := by
  have hD := bDepth_balOr_le l (bMaxDepth l) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hS := bSize_balOr_le l
  have hmem0 : l.getD i₀ .bot ∈ l := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₀, Option.getD_some]
    exact List.getElem_mem hi₀
  have hD0 := bDepth_le_bMaxDepth_of_mem hmem0
  have hS0 := bSize_le_bSumSize_of_mem hmem0
  have hfwd := dag_balOr_elim l T (s₀ := s₀ + 200 * (bSumSize l + T.bSize) + 300)
    (fun i hi => by
      have hmi : l.getD i .bot ∈ l := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi
      have hDi := bDepth_le_bMaxDepth_of_mem hmi
      have hSi := bSize_le_bSumSize_of_mem hmi
      by_cases heq : i = i₀
      · subst heq
        exact (dag_iff_mp hact (by omega)).mono (Nat.le_refl d) (by omega)
      · have hmp := dag_iff_mp (hother i hi heq) (by simp only [BForm.bDepth]; omega)
        have hbotE := DAGDerives.ax (.axBotE T) (d := d) (s := T.bSize + 2)
          (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
          (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
        exact (dag_syl hmp hbotE (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d)
          (by simp only [BForm.bSize]; omega))
    (by omega)
  have hmpr := dag_iff_mpr hact (by omega)
  have hin := dag_balOr_intro (d := d) l (l.getD i₀ .bot) hmem0 (by omega)
  have hbwd := dag_syl hmpr hin (by omega)
  refine (dag_iff_intro hfwd hbwd (by omega)).mono (Nat.le_refl d) ?_
  have hmul : (l.length + 1) * (s₀ + 400 * (bSumSize l + T.bSize) + 400) =
      l.length * (s₀ + 400 * (bSumSize l + T.bSize) + 400) +
        (s₀ + 400 * (bSumSize l + T.bSize) + 400) := by
    rw [Nat.add_mul, Nat.one_mul]
  have hle_l : l.length * (s₀ + 200 * (bSumSize l + T.bSize) + 300) ≤
      l.length * (s₀ + 400 * (bSumSize l + T.bSize) + 400) :=
    Nat.mul_le_mul_left _ (by omega)
  have htail : (s₀ + 4 * ((l.getD i₀ .bot).bSize + T.bSize) + 8) +
      90 * (T.bSize + (l.getD i₀ .bot).bSize + (balOr l).bSize) + 130 +
      20 * ((balOr l).bSize + T.bSize) + 40 ≤
      s₀ + 400 * (bSumSize l + T.bSize) + 400 := by
    clear * - hS hS0; omega
  rw [hmul]
  have hcomb : ∀ (A A' B C D E E' : Nat), A ≤ A' → E ≤ E' →
      (A + B + C) + (E + D) ≤ (A' + E') + B + C + D := fun _ _ _ _ _ _ _ h1 h2 => by omega
  have hres := hcomb _ _
    ((2 * l.length + 1) * (100 * T.bSize + 100))
    (100 * l.length * bSumSize l)
    (600 * (Nat.log2 l.length + 2) * (bSumSize l + 1))
    _ _ hle_l htail
  calc _ = (l.length * (s₀ + 200 * (bSumSize l + T.bSize) + 300) +
              (2 * l.length + 1) * (100 * T.bSize + 100) + 100 * l.length * bSumSize l) +
            (((s₀ + 4 * ((l.getD i₀ .bot).bSize + T.bSize) + 8) +
                90 * (T.bSize + (l.getD i₀ .bot).bSize + (balOr l).bSize) + 130 +
                20 * ((balOr l).bSize + T.bSize) + 40) +
              600 * (Nat.log2 l.length + 2) * (bSumSize l + 1)) := by ac_rfl
    _ ≤ _ := hres

/-- Contextual negation congruence under guard `H`: `H → (A ↔ B)` ⇒ `H → (¬A ↔ ¬B)`. -/
theorem dag_cong_neg_under {d s₁ : Nat} {H A B : BForm}
    (h₁ : DAGDerives d s₁ (.imp H (A.iff B)))
    (hd : max H.bDepth (max A.bDepth B.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * (H.bSize + A.bSize + B.bSize) + 20)
      (.imp H (BForm.iff (.neg A) (.neg B))) := by
  let s : BSchema := .imp (.imp (.atom 0) (.iff (.atom 1) (.atom 2)))
    (.imp (.atom 0) (.iff (.neg (.atom 1)) (.neg (.atom 2))))
  have ⟨hbD, hbS⟩ := env_list3_bounds H A B
  exact dag_rule4_u s rfl (by decide) (by decide) (by decide) [H, A, B]
    (Nat.le_trans H.bSize_pos le_add3_1) hbD hbS h₁ rfl
    (by simp only [BForm.iff, BForm.bSize]; omega) hd

private def congAndSchema : BSchema :=
  .imp (.and (.iff (.atom 0) (.atom 1)) (.iff (.atom 2) (.atom 3)))
    (.iff (.and (.atom 0) (.atom 2)) (.and (.atom 1) (.atom 3)))

private def congOrSchema : BSchema :=
  .imp (.and (.iff (.atom 0) (.atom 1)) (.iff (.atom 2) (.atom 3)))
    (.iff (.or (.atom 0) (.atom 2)) (.or (.atom 1) (.atom 3)))

private theorem congAndSchema_taut :
    congAndSchema.atomsLt 4 = true ∧ congAndSchema.sSize ≤ 48 ∧
    congAndSchema.sDepth ≤ 12 ∧ congAndSchema.isTaut4 = true :=
  ⟨rfl, by decide, by decide, by decide⟩

private theorem congOrSchema_taut :
    congOrSchema.atomsLt 4 = true ∧ congOrSchema.sSize ≤ 48 ∧
    congOrSchema.sDepth ≤ 12 ∧ congOrSchema.isTaut4 = true :=
  ⟨rfl, by decide, by decide, by decide⟩

private theorem dag_cong_bin_rule (isAnd : Bool) {d : Nat} (A₁ A₂ B₁ B₂ : BForm)
    (hd : max (max A₁.bDepth A₂.bDepth) (max B₁.bDepth B₂.bDepth) + 60 ≤ d) :
    DAGDerives d (cDAGRule * (A₁.bSize + A₂.bSize + B₁.bSize + B₂.bSize))
      (.imp (.and (A₁.iff A₂) (B₁.iff B₂))
        (if isAnd then BForm.iff (.and A₁ B₁) (.and A₂ B₂) else BForm.iff (.or A₁ B₁) (.or A₂ B₂))) := by
  have ⟨hbD, hbS⟩ := env_list4_bounds A₁ A₂ B₁ B₂
  have hS : 1 ≤ A₁.bSize + A₂.bSize + B₁.bSize + B₂.bSize := Nat.le_trans A₁.bSize_pos le_add4_1
  cases isAnd
  · have ⟨hlt, hsz, hdep, htaut⟩ := congOrSchema_taut
    have hrule := dag_rule4 congOrSchema hlt hsz hdep htaut [A₁, A₂, B₁, B₂] _ _ d hS hbD hbS hd
    have ht : congOrSchema.toBForm (bformEnvOf [A₁, A₂, B₁, B₂]) =
        .imp (.and (A₁.iff A₂) (B₁.iff B₂)) (BForm.iff (.or A₁ B₁) (.or A₂ B₂)) := rfl
    rw [ht] at hrule; exact hrule
  · have ⟨hlt, hsz, hdep, htaut⟩ := congAndSchema_taut
    have hrule := dag_rule4 congAndSchema hlt hsz hdep htaut [A₁, A₂, B₁, B₂] _ _ d hS hbD hbS hd
    have ht : congAndSchema.toBForm (bformEnvOf [A₁, A₂, B₁, B₂]) =
        .imp (.and (A₁.iff A₂) (B₁.iff B₂)) (BForm.iff (.and A₁ B₁) (.and A₂ B₂)) := rfl
    rw [ht] at hrule; exact hrule

private theorem bDepth_iff_eq (A B : BForm) : (A.iff B).bDepth = max A.bDepth B.bDepth + 2 := by
  simp only [BForm.iff, BForm.bDepth]; omega

private theorem dag_cong_bin_size_comb (s₁ s₂ cR h a1 a2 b1 b2 sa12 sb12 sab : Nat)
    (hA : sa12 ≤ 2 * a1 + 2 * a2 + 3) (hB : sb12 ≤ 2 * b1 + 2 * b2 + 3)
    (hR : sab ≤ 2 * (a1 + b1 + 1) + 2 * (a2 + b2 + 1) + 3) :
    s₁ + s₂ + 420 * (h + sa12 + sb12) + 520 + cR * (a1 + a2 + b1 + b2) +
      90 * (h + (sa12 + sb12 + 1) + sab) + 130 ≤
    s₁ + s₂ + (cR + 2000) * (h + a1 + a2 + b1 + b2) + 5000 := by
  have hc : cR * (a1 + a2 + b1 + b2) ≤ cR * (h + a1 + a2 + b1 + b2) :=
    Nat.mul_le_mul_left cR (by omega)
  have hle : 420 * (h + sa12 + sb12) + 520 + 90 * (h + (sa12 + sb12 + 1) + sab) + 130 ≤
      2000 * (h + a1 + a2 + b1 + b2) + 5000 := by omega
  rw [Nat.add_mul cR 2000]
  have hsum : s₁ + s₂ + 420 * (h + sa12 + sb12) + 520 + cR * (a1 + a2 + b1 + b2) +
        90 * (h + (sa12 + sb12 + 1) + sab) + 130 =
      (s₁ + s₂) + cR * (a1 + a2 + b1 + b2) +
        (420 * (h + sa12 + sb12) + 520 + 90 * (h + (sa12 + sb12 + 1) + sab) + 130) := by ac_rfl
  have hrhs : (s₁ + s₂) + cR * (h + a1 + a2 + b1 + b2) +
        (2000 * (h + a1 + a2 + b1 + b2) + 5000) =
      s₁ + s₂ + (cR * (h + a1 + a2 + b1 + b2) + 2000 * (h + a1 + a2 + b1 + b2)) + 5000 := by ac_rfl
  rw [hsum, ← hrhs]
  exact Nat.add_le_add (Nat.add_le_add_left hc _) hle

private theorem dag_cong_bin_under {d s₁ s₂ : Nat} {H A₁ A₂ B₁ B₂ : BForm} (isAnd : Bool)
    (h₁ : DAGDerives d s₁ (.imp H (A₁.iff A₂)))
    (h₂ : DAGDerives d s₂ (.imp H (B₁.iff B₂)))
    (hd : max H.bDepth (max (max A₁.bDepth A₂.bDepth) (max B₁.bDepth B₂.bDepth)) + 64 ≤ d) :
    DAGDerives d (s₁ + s₂ + (cDAGRule + 2000) * (H.bSize + A₁.bSize + A₂.bSize + B₁.bSize + B₂.bSize) + 5000)
      (.imp H (if isAnd then BForm.iff (.and A₁ B₁) (.and A₂ B₂) else BForm.iff (.or A₁ B₁) (.or A₂ B₂))) := by
  have hd_le : H.bDepth + 64 ≤ d ∧ A₁.bDepth + 64 ≤ d ∧ A₂.bDepth + 64 ≤ d ∧
      B₁.bDepth + 64 ≤ d ∧ B₂.bDepth + 64 ≤ d := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact Nat.le_trans (Nat.add_le_add_right (by omega) 64) hd
  rcases hd_le with ⟨hHd, hA1d, hA2d, hB1d, hB2d⟩
  have h12 := dag_andI_under h₁ h₂ (by
    rw [bDepth_iff_eq, bDepth_iff_eq]; clear * - hHd hA1d hA2d hB1d hB2d; omega)
  have ht := dag_cong_bin_rule (d := d) isAnd A₁ A₂ B₁ B₂ (by
    clear * - hA1d hA2d hB1d hB2d; omega)
  have hd_syl : ∀ (X : BForm), X.bDepth ≤ max (max A₁.bDepth A₂.bDepth) (max B₁.bDepth B₂.bDepth) + 4 →
      max H.bDepth (max ((A₁.iff A₂).and (B₁.iff B₂)).bDepth X.bDepth) + 8 ≤ d := fun X hX => by
    dsimp only [BForm.bDepth]; rw [bDepth_iff_eq, bDepth_iff_eq]
    clear * - hHd hA1d hA2d hB1d hB2d hX; omega
  have hA : (A₁.iff A₂).bSize ≤ 2 * A₁.bSize + 2 * A₂.bSize + 3 := by
    simp only [BForm.iff, BForm.bSize]; clear * -; omega
  have hB : (B₁.iff B₂).bSize ≤ 2 * B₁.bSize + 2 * B₂.bSize + 3 := by
    simp only [BForm.iff, BForm.bSize]; clear * -; omega
  cases isAnd
  · simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢
    refine (dag_syl h12 ht (hd_syl _ (by
      rw [bDepth_iff_eq]; dsimp only [BForm.bDepth]; clear * -; omega))).mono
      (Nat.le_refl d) (by
        dsimp only [BForm.bSize]
        exact dag_cong_bin_size_comb s₁ s₂ cDAGRule H.bSize A₁.bSize A₂.bSize B₁.bSize B₂.bSize
          (A₁.iff A₂).bSize (B₁.iff B₂).bSize ((A₁.or B₁).iff (A₂.or B₂)).bSize hA hB
          (by simp only [BForm.iff, BForm.bSize]; clear * -; omega))
  · simp only [↓reduceIte] at ht ⊢
    refine (dag_syl h12 ht (hd_syl _ (by
      rw [bDepth_iff_eq]; dsimp only [BForm.bDepth]; clear * -; omega))).mono
      (Nat.le_refl d) (by
        dsimp only [BForm.bSize]
        exact dag_cong_bin_size_comb s₁ s₂ cDAGRule H.bSize A₁.bSize A₂.bSize B₁.bSize B₂.bSize
          (A₁.iff A₂).bSize (B₁.iff B₂).bSize ((A₁.and B₁).iff (A₂.and B₂)).bSize hA hB
          (by simp only [BForm.iff, BForm.bSize]; clear * -; omega))

/-- Contextual conjunction congruence under guard `H`:
`H → (A₁ ↔ A₂)` and `H → (B₁ ↔ B₂)` ⇒ `H → (A₁ ∧ B₁ ↔ A₂ ∧ B₂)`. -/
theorem dag_cong_and_under {d s₁ s₂ : Nat} {H A₁ A₂ B₁ B₂ : BForm}
    (h₁ : DAGDerives d s₁ (.imp H (A₁.iff A₂)))
    (h₂ : DAGDerives d s₂ (.imp H (B₁.iff B₂)))
    (hd : max H.bDepth (max (max A₁.bDepth A₂.bDepth) (max B₁.bDepth B₂.bDepth)) + 64 ≤ d) :
    DAGDerives d (s₁ + s₂ + (cDAGRule + 2000) * (H.bSize + A₁.bSize + A₂.bSize + B₁.bSize + B₂.bSize) + 5000)
      (.imp H (BForm.iff (.and A₁ B₁) (.and A₂ B₂))) :=
  dag_cong_bin_under true h₁ h₂ hd

/-- Contextual disjunction congruence under guard `H`:
`H → (A₁ ↔ A₂)` and `H → (B₁ ↔ B₂)` ⇒ `H → (A₁ ∨ B₁ ↔ A₂ ∨ B₂)`. -/
theorem dag_cong_or_under {d s₁ s₂ : Nat} {H A₁ A₂ B₁ B₂ : BForm}
    (h₁ : DAGDerives d s₁ (.imp H (A₁.iff A₂)))
    (h₂ : DAGDerives d s₂ (.imp H (B₁.iff B₂)))
    (hd : max H.bDepth (max (max A₁.bDepth A₂.bDepth) (max B₁.bDepth B₂.bDepth)) + 64 ≤ d) :
    DAGDerives d (s₁ + s₂ + (cDAGRule + 2000) * (H.bSize + A₁.bSize + A₂.bSize + B₁.bSize + B₂.bSize) + 5000)
      (.imp H (BForm.iff (.or A₁ B₁) (.or A₂ B₂))) :=
  dag_cong_bin_under false h₁ h₂ hd

private theorem cong_under_combine {X Y Z W C C' k₁ k₂ k₃ : Nat}
    (h1 : X = W) (h2 : Y ≤ Z + k₁) (h3 : C ≤ C') (hk : k₁ + k₂ ≤ k₃) :
    X + Y + C + k₂ ≤ W + Z + C' + k₃ := by omega

private theorem cong_under_step_le {s₀ hin_b hin_t cR sH sa sb sP M sBit : Nat}
    (h1 : hin_b ≤ hin_t) (h2 : sH + sa + sb + sP ≤ M) (hM : 1 ≤ M)
    (hbit : sBit = s₀ + hin_t + (cR + 200) * M) :
    s₀ + hin_b + (cR + 20) * (sH + sa + sb + sP) + 20 ≤ sBit := by
  rw [hbit]
  have hcr : (cR + 20) * (sH + sa + sb + sP) + 20 ≤ (cR + 200) * M := by
    have hc := Nat.mul_le_mul_left (cR + 20) h2
    have h20 : (cR + 20) * M + 20 ≤ (cR + 200) * M := by
      have hm : 20 ≤ 180 * M := Nat.le_trans (by decide) (Nat.mul_le_mul_left 180 hM)
      have h200 : cR + 200 = (cR + 20) + 180 := by omega
      rw [h200, Nat.add_mul (cR + 20) 180 M]
      exact Nat.add_le_add_left hm _
    exact Nat.le_trans (Nat.add_le_add_right hc 20) h20
  have hre : s₀ + hin_b + ((cR + 20) * (sH + sa + sb + sP) + 20) =
      s₀ + hin_b + (cR + 20) * (sH + sa + sb + sP) + 20 := by ac_rfl
  rw [← hre]; exact Nat.add_le_add (Nat.add_le_add_left h1 s₀) hcr

private theorem cong_under_dir_le {n sBit K cK c1 C1 C2 C3 koff : Nat}
    (h1 : K ≤ C1) (h2 : cK ≤ C2) (h3 : c1 ≤ 3 * C3) :
    n * sBit + (2 * n + 1) * K + cK + koff * c1 + 1000 ≤
    n * sBit + (2 * n + 1) * C1 + C2 + koff * (3 * C3) + 1000 := by
  have h1' := Nat.mul_le_mul_left (2 * n + 1) h1
  have h3' := Nat.mul_le_mul_left koff h3
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left h1' _) h2) h3') _

/-- Contextual conjunction congruence under guard `H`: pointwise `H → (l₁[i] ↔ l₂[i])` lifts to
`H → (bBigAnd l₁ ↔ bBigAnd l₂)` in logarithmic depth and additive polynomial size. -/
theorem dag_cong_bBigAnd_under {d s₀ : Nat} {H : BForm} {l₁ l₂ : List BForm}
    (hlen : l₁.length = l₂.length)
    (hall : ∀ i < l₁.length, DAGDerives d s₀ (.imp H ((l₁.getD i .top).iff (l₂.getD i .top))))
    (hd : max H.bDepth (max (bMaxDepth l₁) (bMaxDepth l₂) + Nat.log2 l₁.length + 1) + 66 ≤ d) :
    DAGDerives d (2 * l₁.length * (s₀ + 600 * (Nat.log2 l₁.length + 2) * (bSumSize l₁ + bSumSize l₂ + 2) +
          (cDAGRule + 200) * (H.bSize + 3 * (bSumSize l₁ + bSumSize l₂) + 4)) +
        12000 * (2 * l₁.length + 1) * (H.bSize + 3 * (bSumSize l₁ + bSumSize l₂) + 4) +
        4000 * l₁.length * (bSumSize l₁ + bSumSize l₂) + 8000)
      (.imp H ((bBigAnd l₁).iff (bBigAnd l₂))) := by
  have hD1 := bDepth_bBigAnd_le l₁ (bMaxDepth l₁) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hD2 := bDepth_bBigAnd_le l₂ (bMaxDepth l₂) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hS1 := bSize_bBigAnd_le l₁; have hS2 := bSize_bBigAnd_le l₂
  let M := H.bSize + 3 * (bSumSize l₁ + bSumSize l₂) + 4
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  let sBit := s₀ + 600 * (Nat.log2 l₁.length + 2) * (bSumSize l₁ + bSumSize l₂ + 2) +
    (cDAGRule + 200) * M
  have hdir : ∀ (a b : List BForm) (flip : Bool), a.length = b.length →
      bMaxDepth a ≤ max (bMaxDepth l₁) (bMaxDepth l₂) →
      bMaxDepth b ≤ max (bMaxDepth l₁) (bMaxDepth l₂) →
      bSumSize a + bSumSize b = bSumSize l₁ + bSumSize l₂ →
      a.length = l₁.length →
      (∀ i < a.length, DAGDerives d s₀ (.imp H (if flip then (b.getD i .top).iff (a.getD i .top)
        else (a.getD i .top).iff (b.getD i .top)))) →
      DAGDerives d (l₁.length * sBit + (2 * l₁.length + 1) * (1000 * M + 2000) +
          1000 * l₁.length * (bSumSize l₁ + bSumSize l₂) + 700 * (3 * M) + 1000)
        (.imp H (.imp (bBigAnd a) (bBigAnd b))) := fun a b flip hab hDa hDb hSab haL hpt => by
    have hDa_big := bDepth_bBigAnd_le a (bMaxDepth a) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    have hDb_big := bDepth_bBigAnd_le b (bMaxDepth b) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    rw [haL] at hDa_big
    rw [← hab, haL] at hDb_big
    have hSa_big := bSize_bBigAnd_le a; have hSb_big := bSize_bBigAnd_le b
    let sFwd : BSchema := .imp (.imp (.atom 0) (.iff (.atom 1) (.atom 2)))
      (.imp (.imp (.atom 3) (.atom 1)) (.imp (.and (.atom 0) (.atom 3)) (.atom 2)))
    let sBwd : BSchema := .imp (.imp (.atom 0) (.iff (.atom 2) (.atom 1)))
      (.imp (.imp (.atom 3) (.atom 1)) (.imp (.and (.atom 0) (.atom 3)) (.atom 2)))
    have hbody := dag_bBigAnd_intro (d := d) (.and H (bBigAnd a)) b (s₀ := sBit)
      (fun i hi => by
        have hia : i < a.length := by omega
        have hma : a.getD i .top ∈ a := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hia, Option.getD_some]
          exact List.getElem_mem hia
        have hmb : b.getD i .top ∈ b := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          exact List.getElem_mem hi
        have hDai := bDepth_le_bMaxDepth_of_mem hma; have hDbi := bDepth_le_bMaxDepth_of_mem hmb
        have hSai := bSize_le_bSumSize_of_mem hma; have hSbi := bSize_le_bSumSize_of_mem hmb
        have hpr := dag_bBigAnd_proj (d := d) a (a.getD i .top) hma (by rw [haL]; omega)
        have hiff := hpt i hia
        have ⟨hbD, hbS⟩ := env_list4_bounds H (a.getD i .top) (b.getD i .top) (bBigAnd a)
        have hSp : 1 ≤ H.bSize + (a.getD i .top).bSize + (b.getD i .top).bSize + (bBigAnd a).bSize :=
          Nat.le_trans H.bSize_pos le_add4_1
        have hS_le : H.bSize + (a.getD i .top).bSize + (b.getD i .top).bSize + (bBigAnd a).bSize ≤ M := by
          dsimp only [M]; omega
        have hpr_le : 600 * (Nat.log2 a.length + 2) * (bSumSize a + 1) ≤
            600 * (Nat.log2 l₁.length + 2) * (bSumSize l₁ + bSumSize l₂ + 2) := by
          rw [haL]; exact Nat.mul_le_mul_left _ (by omega)
        have hd_rl : max (max H.bDepth (a.getD i .top).bDepth)
            (max (b.getD i .top).bDepth (bBigAnd a).bDepth) + 60 ≤ d := by omega
        have hstep := by
          cases flip
          · simp only [Bool.false_eq_true, ↓reduceIte] at hiff
            exact dag_rule4_b sFwd rfl (by decide) (by decide) (by decide)
              [H, a.getD i .top, b.getD i .top, bBigAnd a] hSp hbD hbS hiff hpr rfl
              (by simp only [BSchema.toBForm, bformEnvOf, List.getD_eq_getElem?_getD,
                    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                    BForm.bSize]; clear * -; omega) hd_rl
          · simp only [↓reduceIte] at hiff
            exact dag_rule4_b sBwd rfl (by decide) (by decide) (by decide)
              [H, a.getD i .top, b.getD i .top, bBigAnd a] hSp hbD hbS hiff hpr rfl
              (by simp only [BSchema.toBForm, bformEnvOf, List.getD_eq_getElem?_getD,
                    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                    BForm.bSize]; clear * -; omega) hd_rl
        exact hstep.mono (Nat.le_refl d) (cong_under_step_le hpr_le hS_le hM1 rfl))
      (by rw [← hab, haL]; simp only [BForm.bDepth]; omega)
    have hcur := dag_curry hbody (by omega)
    have hbL : b.length = l₁.length := hab.symm.trans haL
    refine hcur.mono (Nat.le_refl d) ?_
    rw [hbL]
    have h1 : 1000 * (BForm.and H (bBigAnd a)).bSize + 2000 ≤ 1000 * M + 2000 := by
      dsimp only [M]; simp only [BForm.bSize]; omega
    have h2 : 1000 * l₁.length * bSumSize b ≤ 1000 * l₁.length * (bSumSize l₁ + bSumSize l₂) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : H.bSize + (bBigAnd a).bSize + (bBigAnd b).bSize ≤ 3 * M := by dsimp only [M]; omega
    exact cong_under_dir_le h1 h2 h3
  have h12 := hdir l₁ l₂ false hlen (Nat.le_max_left _ _) (Nat.le_max_right _ _) rfl rfl hall
  have h21 := hdir l₂ l₁ true hlen.symm (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    (Nat.add_comm _ _) hlen.symm (fun i hi => hall i (by omega))
  rw [← hlen] at hD2
  refine (dag_andI_under h12 h21 (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d) ?_
  clear h12 h21 hdir
  have h2s : l₁.length * sBit + l₁.length * sBit = 2 * l₁.length * sBit := by
    rw [← Nat.two_mul, Nat.mul_assoc]
  have hc : M ≤ (2 * l₁.length + 1) * M := Nat.le_mul_of_pos_left M (by omega)
  have h1 : 1000 * M + 2000 ≤ 2000 * M := by dsimp only [M]; omega
  have ha : (2 * l₁.length + 1) * (1000 * M + 2000) ≤ 2000 * (2 * l₁.length + 1) * M := by
    calc (2 * l₁.length + 1) * (1000 * M + 2000)
        ≤ (2 * l₁.length + 1) * (2000 * M) := Nat.mul_le_mul_left _ h1
      _ = 2000 * (2 * l₁.length + 1) * M := by rw [Nat.mul_left_comm, ← Nat.mul_assoc]
  have hb : 420 * (H.bSize + ((bBigAnd l₁).imp (bBigAnd l₂)).bSize +
      ((bBigAnd l₂).imp (bBigAnd l₁)).bSize) + 700 * (3 * M) + 700 * (3 * M) ≤
      8000 * (2 * l₁.length + 1) * M + 5000 := by
    have h0 : H.bSize + (bBigAnd l₁).bSize + (bBigAnd l₂).bSize ≤ M := by dsimp only [M]; omega
    have h0' : 420 * (H.bSize + ((bBigAnd l₁).imp (bBigAnd l₂)).bSize +
        ((bBigAnd l₂).imp (bBigAnd l₁)).bSize) + 700 * (3 * M) + 700 * (3 * M) ≤
        8000 * M + 5000 := by
      have har : ∀ (sH s1 s2 m : Nat), sH + s1 + s2 ≤ m →
          420 * (sH + (s1 + s2 + 1) + (s2 + s1 + 1)) + 700 * (3 * m) + 700 * (3 * m) ≤
          8000 * m + 5000 := fun _ _ _ _ h => by omega
      simpa only [BForm.bSize] using har H.bSize (bBigAnd l₁).bSize (bBigAnd l₂).bSize M h0
    have hd1 : 8000 * M ≤ 8000 * (2 * l₁.length + 1) * M := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 8000 hc
    exact Nat.le_trans h0' (Nat.add_le_add_right hd1 5000)
  have h4000 : 1000 * l₁.length * (bSumSize l₁ + bSumSize l₂) +
      1000 * l₁.length * (bSumSize l₁ + bSumSize l₂) ≤
      4000 * l₁.length * (bSumSize l₁ + bSumSize l₂) := by
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have h12000 : 2000 * (2 * l₁.length + 1) * M + 2000 * (2 * l₁.length + 1) * M +
      8000 * (2 * l₁.length + 1) * M ≤ 12000 * (2 * l₁.length + 1) * M := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
  have hB : (2 * l₁.length + 1) * (1000 * M + 2000) + (2 * l₁.length + 1) * (1000 * M + 2000) +
      (420 * (H.bSize + ((bBigAnd l₁).imp (bBigAnd l₂)).bSize +
        ((bBigAnd l₂).imp (bBigAnd l₁)).bSize) + 700 * (3 * M) + 700 * (3 * M)) ≤
      12000 * (2 * l₁.length + 1) * M + 5000 :=
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add ha ha) hb)
      (by have h := h12000; rw [← Nat.add_assoc]; exact Nat.add_le_add_right h 5000)
  have hres := cong_under_combine h2s hB h4000 (k₂ := 1000 + 1000 + 520) (k₃ := 8000) (by decide)
  change _ ≤ 2 * l₁.length * sBit + 12000 * (2 * l₁.length + 1) * M +
    4000 * l₁.length * (bSumSize l₁ + bSumSize l₂) + 8000
  calc _ = (l₁.length * sBit + l₁.length * sBit) +
            ((2 * l₁.length + 1) * (1000 * M + 2000) + (2 * l₁.length + 1) * (1000 * M + 2000) +
              (420 * (H.bSize + ((bBigAnd l₁).imp (bBigAnd l₂)).bSize +
                ((bBigAnd l₂).imp (bBigAnd l₁)).bSize) + 700 * (3 * M) + 700 * (3 * M))) +
            (1000 * l₁.length * (bSumSize l₁ + bSumSize l₂) +
              1000 * l₁.length * (bSumSize l₁ + bSumSize l₂)) + (1000 + 1000 + 520) := by ac_rfl
    _ ≤ _ := hres

/-- Contextual disjunction congruence under guard `H`: pointwise `H → (l₁[i] ↔ l₂[i])` lifts to
`H → (balOr l₁ ↔ balOr l₂)` in logarithmic depth and additive polynomial size. -/
theorem dag_cong_balOr_under {d s₀ : Nat} {H : BForm} {l₁ l₂ : List BForm}
    (hlen : l₁.length = l₂.length)
    (hall : ∀ i < l₁.length, DAGDerives d s₀ (.imp H ((l₁.getD i .bot).iff (l₂.getD i .bot))))
    (hd : max H.bDepth (max (bMaxDepth l₁) (bMaxDepth l₂) + Nat.log2 l₁.length + 2) + 66 ≤ d) :
    DAGDerives d (2 * l₁.length * (s₀ + 600 * (Nat.log2 l₁.length + 2) * (bSumSize l₁ + bSumSize l₂ + 2) +
          (cDAGRule + 200) * (H.bSize + 3 * (bSumSize l₁ + bSumSize l₂) + 4)) +
        20000 * (2 * l₁.length + 1) * (H.bSize + 3 * (bSumSize l₁ + bSumSize l₂) + 4) +
        4000 * l₁.length * (bSumSize l₁ + bSumSize l₂) + 12000)
      (.imp H ((balOr l₁).iff (balOr l₂))) := by
  have hD1 := bDepth_balOr_le l₁ (bMaxDepth l₁) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hD2 := bDepth_balOr_le l₂ (bMaxDepth l₂) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hS1 := bSize_balOr_le l₁; have hS2 := bSize_balOr_le l₂
  let M := H.bSize + 3 * (bSumSize l₁ + bSumSize l₂) + 4
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  let sBit := s₀ + 600 * (Nat.log2 l₁.length + 2) * (bSumSize l₁ + bSumSize l₂ + 2) +
    (cDAGRule + 200) * M
  have hdir : ∀ (a b : List BForm) (flip : Bool), a.length = b.length →
      bMaxDepth a ≤ max (bMaxDepth l₁) (bMaxDepth l₂) →
      bMaxDepth b ≤ max (bMaxDepth l₁) (bMaxDepth l₂) →
      bSumSize a + bSumSize b = bSumSize l₁ + bSumSize l₂ →
      a.length = l₁.length →
      (∀ i < a.length, DAGDerives d s₀ (.imp H (if flip then (b.getD i .bot).iff (a.getD i .bot)
        else (a.getD i .bot).iff (b.getD i .bot)))) →
      DAGDerives d (l₁.length * sBit + (2 * l₁.length + 1) * (100 * M + 100) +
          100 * l₁.length * (bSumSize l₁ + bSumSize l₂) + 2410 * (3 * M) + 3220)
        (.imp H (.imp (balOr a) (balOr b))) := fun a b flip hab hDa hDb hSab haL hpt => by
    have hDa_big := bDepth_balOr_le a (bMaxDepth a) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    have hDb_big := bDepth_balOr_le b (bMaxDepth b) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    rw [haL] at hDa_big
    rw [← hab, haL] at hDb_big
    have hSa_big := bSize_balOr_le a; have hSb_big := bSize_balOr_le b
    let sFwd : BSchema := .imp (.imp (.atom 0) (.iff (.atom 1) (.atom 2)))
      (.imp (.imp (.atom 2) (.atom 3)) (.imp (.atom 1) (.imp (.atom 0) (.atom 3))))
    let sBwd : BSchema := .imp (.imp (.atom 0) (.iff (.atom 2) (.atom 1)))
      (.imp (.imp (.atom 2) (.atom 3)) (.imp (.atom 1) (.imp (.atom 0) (.atom 3))))
    have hbody := dag_balOr_elim (d := d) a (.imp H (balOr b)) (s₀ := sBit)
      (fun i hi => by
        have hib : i < b.length := by omega
        have hma : a.getD i .bot ∈ a := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          exact List.getElem_mem hi
        have hmb : b.getD i .bot ∈ b := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hib, Option.getD_some]
          exact List.getElem_mem hib
        have hDai := bDepth_le_bMaxDepth_of_mem hma; have hDbi := bDepth_le_bMaxDepth_of_mem hmb
        have hSai := bSize_le_bSumSize_of_mem hma; have hSbi := bSize_le_bSumSize_of_mem hmb
        have hin := dag_balOr_intro (d := d) b (b.getD i .bot) hmb (by rw [← hab, haL]; omega)
        have hiff := hpt i hi
        have ⟨hbD, hbS⟩ := env_list4_bounds H (a.getD i .bot) (b.getD i .bot) (balOr b)
        have hSp : 1 ≤ H.bSize + (a.getD i .bot).bSize + (b.getD i .bot).bSize + (balOr b).bSize :=
          Nat.le_trans H.bSize_pos le_add4_1
        have hS_le : H.bSize + (a.getD i .bot).bSize + (b.getD i .bot).bSize + (balOr b).bSize ≤ M := by
          dsimp only [M]; omega
        have hin_le : 600 * (Nat.log2 b.length + 2) * (bSumSize b + 1) ≤
            600 * (Nat.log2 l₁.length + 2) * (bSumSize l₁ + bSumSize l₂ + 2) := by
          rw [← hab, haL]; exact Nat.mul_le_mul_left _ (by omega)
        have hd_rl : max (max H.bDepth (a.getD i .bot).bDepth)
            (max (b.getD i .bot).bDepth (balOr b).bDepth) + 60 ≤ d := by omega
        have hstep := by
          cases flip
          · simp only [Bool.false_eq_true, ↓reduceIte] at hiff
            exact dag_rule4_b sFwd rfl (by decide) (by decide) (by decide)
              [H, a.getD i .bot, b.getD i .bot, balOr b] hSp hbD hbS hiff hin rfl
              (by simp only [BSchema.toBForm, bformEnvOf, List.getD_eq_getElem?_getD,
                    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                    BForm.bSize]; clear * -; omega) hd_rl
          · simp only [↓reduceIte] at hiff
            exact dag_rule4_b sBwd rfl (by decide) (by decide) (by decide)
              [H, a.getD i .bot, b.getD i .bot, balOr b] hSp hbD hbS hiff hin rfl
              (by simp only [BSchema.toBForm, bformEnvOf, List.getD_eq_getElem?_getD,
                    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                    BForm.bSize]; clear * -; omega) hd_rl
        exact hstep.mono (Nat.le_refl d) (cong_under_step_le hin_le hS_le hM1 rfl))
      (by rw [haL]; simp only [BForm.bDepth]; omega)
    have hfl := dag_flip hbody (by omega)
    refine hfl.mono (Nat.le_refl d) ?_
    rw [haL]
    have h1 : 100 * (BForm.imp H (balOr b)).bSize + 100 ≤ 100 * M + 100 := by
      dsimp only [M]; simp only [BForm.bSize]; omega
    have h2 : 100 * l₁.length * bSumSize a ≤ 100 * l₁.length * (bSumSize l₁ + bSumSize l₂) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : (balOr a).bSize + H.bSize + (balOr b).bSize ≤ 3 * M := by dsimp only [M]; omega
    have h1' := Nat.mul_le_mul_left (2 * l₁.length + 1) h1
    have h3' := Nat.mul_le_mul_left 2410 h3
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left h1' _) h2) h3') (by decide)
  have h12 := hdir l₁ l₂ false hlen (Nat.le_max_left _ _) (Nat.le_max_right _ _) rfl rfl hall
  have h21 := hdir l₂ l₁ true hlen.symm (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    (Nat.add_comm _ _) hlen.symm (fun i hi => hall i (by omega))
  rw [← hlen] at hD2
  refine (dag_andI_under h12 h21 (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d) ?_
  clear h12 h21 hdir
  have h2s : l₁.length * sBit + l₁.length * sBit = 2 * l₁.length * sBit := by
    rw [← Nat.two_mul, Nat.mul_assoc]
  have hc : M ≤ (2 * l₁.length + 1) * M := Nat.le_mul_of_pos_left M (by omega)
  have h1 : 100 * M + 100 ≤ 200 * M := by omega
  have ha : (2 * l₁.length + 1) * (100 * M + 100) ≤ 200 * (2 * l₁.length + 1) * M := by
    calc (2 * l₁.length + 1) * (100 * M + 100)
        ≤ (2 * l₁.length + 1) * (200 * M) := Nat.mul_le_mul_left _ h1
      _ = 200 * (2 * l₁.length + 1) * M := by rw [Nat.mul_left_comm, ← Nat.mul_assoc]
  have hb : 420 * (H.bSize + ((balOr l₁).imp (balOr l₂)).bSize +
      ((balOr l₂).imp (balOr l₁)).bSize) + 2410 * (3 * M) + 2410 * (3 * M) ≤
      19000 * (2 * l₁.length + 1) * M + 2000 := by
    have h0 : H.bSize + (balOr l₁).bSize + (balOr l₂).bSize ≤ M := by dsimp only [M]; omega
    have h0' : 420 * (H.bSize + ((balOr l₁).imp (balOr l₂)).bSize +
        ((balOr l₂).imp (balOr l₁)).bSize) + 2410 * (3 * M) + 2410 * (3 * M) ≤
        19000 * M + 2000 := by
      have har : ∀ (sH s1 s2 m : Nat), sH + s1 + s2 ≤ m →
          420 * (sH + (s1 + s2 + 1) + (s2 + s1 + 1)) + 2410 * (3 * m) + 2410 * (3 * m) ≤
          19000 * m + 2000 := fun _ _ _ _ h => by omega
      simpa only [BForm.bSize] using har H.bSize (balOr l₁).bSize (balOr l₂).bSize M h0
    have hd1 : 19000 * M ≤ 19000 * (2 * l₁.length + 1) * M := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 19000 hc
    exact Nat.le_trans h0' (Nat.add_le_add_right hd1 2000)
  have h4000 : 100 * l₁.length * (bSumSize l₁ + bSumSize l₂) +
      100 * l₁.length * (bSumSize l₁ + bSumSize l₂) ≤
      4000 * l₁.length * (bSumSize l₁ + bSumSize l₂) := by
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have h20000 : 200 * (2 * l₁.length + 1) * M + 200 * (2 * l₁.length + 1) * M +
      19000 * (2 * l₁.length + 1) * M ≤ 20000 * (2 * l₁.length + 1) * M := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have hB : (2 * l₁.length + 1) * (100 * M + 100) + (2 * l₁.length + 1) * (100 * M + 100) +
      (420 * (H.bSize + ((balOr l₁).imp (balOr l₂)).bSize +
        ((balOr l₂).imp (balOr l₁)).bSize) + 2410 * (3 * M) + 2410 * (3 * M)) ≤
      20000 * (2 * l₁.length + 1) * M + 2000 :=
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add ha ha) hb)
      (by have h := h20000; rw [← Nat.add_assoc]; exact Nat.add_le_add_right h 2000)
  have hres := cong_under_combine h2s hB h4000 (k₂ := 3220 + 3220 + 520) (k₃ := 12000) (by decide)
  change _ ≤ 2 * l₁.length * sBit + 20000 * (2 * l₁.length + 1) * M +
    4000 * l₁.length * (bSumSize l₁ + bSumSize l₂) + 12000
  calc _ = (l₁.length * sBit + l₁.length * sBit) +
            ((2 * l₁.length + 1) * (100 * M + 100) + (2 * l₁.length + 1) * (100 * M + 100) +
              (420 * (H.bSize + ((balOr l₁).imp (balOr l₂)).bSize +
                ((balOr l₂).imp (balOr l₁)).bSize) + 2410 * (3 * M) + 2410 * (3 * M))) +
            (100 * l₁.length * (bSumSize l₁ + bSumSize l₂) +
              100 * l₁.length * (bSumSize l₁ + bSumSize l₂)) + (3220 + 3220 + 520) := by ac_rfl
    _ ≤ _ := hres

end PNP.VNC1ToFregeTranslation
