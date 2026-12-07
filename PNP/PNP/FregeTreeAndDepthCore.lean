/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Binary Propositional Formulas, DAG vs. Tree-Like Frege, and Krajíček's `TreeFrege ≡_p DAGFrege`

This module formalizes binary propositional formulas (`BForm`), exact formula size and depth
(`bSize`, `bDepth`), line-based DAG Frege proofs (`DAGFregeProof`), and tree-like Frege proofs
(`TreeFregeProof`), and establishes Krajíček's (1994/1995, Theorem 4.4.8) polynomial equivalence
between tree-like and DAG Frege (`TreeFrege ≡_p DAGFrege`) constructively without
`Classical.choice`.

## Main Components

1. **Binary Propositional Formulas (`Section 1`):**
   - `BForm` over `{var, bot, top, neg, and, or, imp}` with exact node-count `bSize ≥ 1`,
     connective depth `bDepth`, Boolean semantics `bEval`, biconditional `iff`, and
     if-then-else `iteForm`.
2. **Hilbert-Style Frege System: `TreeFregeProof` & `DAGFregeProof` (`Section 2`):**
   - Complete 13-schema Hilbert Frege axiom basis `FregeAxiom` with soundness (`FregeAxiom.eval_true`).
   - Tree-like Frege proofs `TreeFregeProof φ` (zero line reuse; every subproof counted afresh in
     `treeSize`) and DAG Frege proofs `DAGFregeProof φ` (arbitrary line reuse via Modus Ponens),
     together with `treeFrege_sound`, `dagFrege_sound`, an incremental `DAGBuilder`, and the
     linear-size forward simulation `dagFrege_p_simulates_treeFrege`.
3. **Constructive Tree-Like Hilbert Frege Toolkit (`Section 3`):**
   - Directly typed `TreeFregeProof` combinators (`tfId`, `tfSyl`, `tfMP_under`, `tfAndI_under`,
     `tfCaseSplit`, `tfIff*`, `tfCong*`, and `iteForm` case-split/composition/congruence algebra)
     carrying explicit linear `treeSize` and additive `O(1)` `treeMaxDepth` bounds.
4. **Binary-Counter Balanced Conjunction `BalForest` & `balAnd` (`Section 4`):**
   - Balanced conjunction forest `BalForest` and `balAnd : List BForm → BForm` with logarithmic
     depth overhead `≤ 2 * Nat.log2 (L.length + 1) + maxDepth L + 2`, linear formula size
     `≤ 2 * ∑ bSize + 1`, and `O(log |L| · S)` tree-like projection (`treeFrege_balAnd_proj`) and
     incremental extension (`treeFrege_balAnd_intro`).
5. **Krajíček (1994) Theorem 4.4.8 (`Section 5`):**
   - Explicit compiler `dagToTreeFrege : DAGFregeProof φ → TreeFregeProof φ` maintaining a single
     tree-like proof of the balanced prefix conjunction `P_k` using each `P_{k-1}` exactly once,
     proving `treeFrege_p_simulates_dagFrege` (`treeSize ≤ C * (dagSize + 1) ^ 3`),
     `dagToTreeFrege_depth_le` (preserving `O(log S)` depth), and `treeFrege_p_equiv_dagFrege`.
-/

namespace PNP.FregeTreeAndDepth

/-! ## Section 1: Binary Propositional Formulas (`BForm`), Exact Size, Depth & Semantics -/

/-- Binary propositional formulas over variables, constants `⊥`/`⊤`, negation, conjunction,
disjunction, and implication. -/
inductive BForm where
  | var (n : Nat)
  | bot
  | top
  | neg (φ : BForm)
  | and (φ ψ : BForm)
  | or (φ ψ : BForm)
  | imp (φ ψ : BForm)
  deriving DecidableEq, Repr

/-- Exact AST node count of a binary propositional formula (`≥ 1`). -/
def BForm.bSize : BForm → Nat
  | .var _ => 1
  | .bot => 1
  | .top => 1
  | .neg φ => φ.bSize + 1
  | .and φ ψ => φ.bSize + ψ.bSize + 1
  | .or φ ψ => φ.bSize + ψ.bSize + 1
  | .imp φ ψ => φ.bSize + ψ.bSize + 1

/-- Exact connective nesting depth of a binary propositional formula (`0` on atoms). -/
def BForm.bDepth : BForm → Nat
  | .var _ => 0
  | .bot => 0
  | .top => 0
  | .neg φ => φ.bDepth + 1
  | .and φ ψ => max φ.bDepth ψ.bDepth + 1
  | .or φ ψ => max φ.bDepth ψ.bDepth + 1
  | .imp φ ψ => max φ.bDepth ψ.bDepth + 1

/-- Standard Boolean truth evaluation of a `BForm` under truth assignment `ρ`. -/
def BForm.bEval (ρ : Nat → Bool) : BForm → Bool
  | .var n => ρ n
  | .bot => false
  | .top => true
  | .neg φ => !(φ.bEval ρ)
  | .and φ ψ => (φ.bEval ρ) && (ψ.bEval ρ)
  | .or φ ψ => (φ.bEval ρ) || (ψ.bEval ρ)
  | .imp φ ψ => (!(φ.bEval ρ)) || (ψ.bEval ρ)
open Nat (le_trans le_refl add_le_add add_le_add_right add_le_add_left
  mul_le_mul_left mul_le_mul_right mul_le_mul le_max_left le_max_right le_succ)
private theorem nl {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h
private theorem max_le_of {a b d : Nat} (ha : a ≤ d) (hb : b ≤ d) : max a b ≤ d :=
  Nat.max_le.mpr ⟨ha, hb⟩
private theorem max_add_le_of {a b c d : Nat} (ha : a + c ≤ d) (hb : b + c ≤ d) :
    max a b + c ≤ d := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.max_eq_right h]; exact hb
  · rw [Nat.max_eq_left h]; exact ha
private theorem le_max_l {a b c : Nat} (h : a ≤ b) : a ≤ max b c :=
  le_trans h (le_max_left b c)
private theorem le_max_r {a b c : Nat} (h : a ≤ c) : a ≤ max b c :=
  le_trans h (le_max_right b c)
private theorem add_le_m {a d k n m : Nat}
    (ha : a ≤ d) (hk : Nat.ble k n = true) (hm : d + n ≤ m) : a + k ≤ m :=
  le_trans (add_le_add ha (nl hk)) hm
private abbrev DB (a k M : Nat) := ∀ {j : Nat} (_ : Nat.ble j k = true := by rfl), a + j ≤ M
private theorem db_m {a d k M : Nat} (ha : a ≤ d) (hm : d + k ≤ M) : DB a k M :=
  @fun {_} hj => add_le_m ha hj hm
private theorem elim0_3 {a b c k : Nat} (g : Nat)
    (h : ∀ M, DB a k M → DB b k M → DB c k M → g ≤ M) : g ≤ max a (max b c) + k :=
  h _ (@db_m _ _ _ _ (le_max_left _ _) (le_refl _)) (@db_m _ _ _ _ (le_max_r (le_max_left _ _)) (le_refl _))
    (@db_m _ _ _ _ (le_max_r (le_max_right _ _)) (le_refl _))
private theorem elim2 {p a b k : Nat} (g : Nat)
    (h : ∀ M, p ≤ M → DB a k M → DB b k M → g ≤ M) : g ≤ max p (max a b + k) :=
  h _ (le_max_left _ _) (@db_m _ _ _ _ (le_max_left _ _) (le_max_right _ _))
    (@db_m _ _ _ _ (le_max_right _ _) (le_max_right _ _))
private theorem elim2_2 {p1 p2 a b k : Nat} (g : Nat)
    (h : ∀ M, p1 ≤ M → p2 ≤ M → DB a k M → DB b k M → g ≤ M) :
    g ≤ max (max p1 p2) (max a b + k) :=
  h _ (le_max_l (le_max_left _ _)) (le_max_l (le_max_right _ _))
    (@db_m _ _ _ _ (le_max_left _ _) (le_max_right _ _))
    (@db_m _ _ _ _ (le_max_right _ _) (le_max_right _ _))
private theorem elim3 {p a b c k : Nat} (g : Nat)
    (h : ∀ M, p ≤ M → DB a k M → DB b k M → DB c k M → g ≤ M) :
    g ≤ max p (max a (max b c) + k) :=
  h _ (le_max_left _ _) (@db_m _ _ _ _ (le_max_left _ _) (le_max_right _ _))
    (@db_m _ _ _ _ (le_max_r (le_max_left _ _)) (le_max_right _ _))
    (@db_m _ _ _ _ (le_max_r (le_max_right _ _)) (le_max_right _ _))
private theorem elim2_3 {p1 p2 a b c k : Nat} (g : Nat)
    (h : ∀ M, p1 ≤ M → p2 ≤ M → DB a k M → DB b k M → DB c k M → g ≤ M) :
    g ≤ max (max p1 p2) (max a (max b c) + k) :=
  h _ (le_max_l (le_max_left _ _)) (le_max_l (le_max_right _ _))
    (@db_m _ _ _ _ (le_max_left _ _) (le_max_right _ _))
    (@db_m _ _ _ _ (le_max_r (le_max_left _ _)) (le_max_right _ _))
    (@db_m _ _ _ _ (le_max_r (le_max_right _ _)) (le_max_right _ _))
private theorem elim2_4 {p1 p2 a b c d k : Nat} (g : Nat)
    (h : ∀ M, p1 ≤ M → p2 ≤ M → DB a k M → DB b k M → DB c k M → DB d k M → g ≤ M) :
    g ≤ max (max p1 p2) (max (max a b) (max c d) + k) :=
  h _ (le_max_l (le_max_left _ _)) (le_max_l (le_max_right _ _))
    (@db_m _ _ _ _ (le_max_l (le_max_left _ _)) (le_max_right _ _))
    (@db_m _ _ _ _ (le_max_l (le_max_right _ _)) (le_max_right _ _))
    (@db_m _ _ _ _ (le_max_r (le_max_left _ _)) (le_max_right _ _))
    (@db_m _ _ _ _ (le_max_r (le_max_right _ _)) (le_max_right _ _))
private theorem d_sub {a k n M : Nat} (hk : Nat.ble k n = true) (h : a + n ≤ M) : a + k ≤ M :=
  le_trans (add_le_add_left (nl hk) a) h
private theorem d_neg {φ : BForm} {k M : Nat} (h : φ.bDepth + (k + 1) ≤ M) :
    φ.neg.bDepth + k ≤ M :=
  ((Nat.add_right_comm φ.bDepth 1 k).trans (Nat.add_assoc φ.bDepth k 1)) ▸ h
private theorem d_and {φ ψ : BForm} {k M : Nat}
    (h1 : φ.bDepth + (k + 1) ≤ M) (h2 : ψ.bDepth + (k + 1) ≤ M) :
    (φ.and ψ).bDepth + k ≤ M :=
  ((Nat.add_right_comm _ 1 k).trans (Nat.add_assoc _ k 1)) ▸ max_add_le_of h1 h2
private theorem d_or {φ ψ : BForm} {k M : Nat}
    (h1 : φ.bDepth + (k + 1) ≤ M) (h2 : ψ.bDepth + (k + 1) ≤ M) :
    (φ.or ψ).bDepth + k ≤ M :=
  ((Nat.add_right_comm _ 1 k).trans (Nat.add_assoc _ k 1)) ▸ max_add_le_of h1 h2
private theorem d_imp {φ ψ : BForm} {k M : Nat}
    (h1 : φ.bDepth + (k + 1) ≤ M) (h2 : ψ.bDepth + (k + 1) ≤ M) :
    (φ.imp ψ).bDepth + k ≤ M :=
  ((Nat.add_right_comm _ 1 k).trans (Nat.add_assoc _ k 1)) ▸ max_add_le_of h1 h2
private theorem d_imp0 {φ ψ : BForm} {M : Nat} (h1 : φ.bDepth + 1 ≤ M) (h2 : ψ.bDepth + 1 ≤ M) :
    (φ.imp ψ).bDepth ≤ M := d_imp (k := 0) h1 h2

/-- Every binary propositional formula has strictly positive size `1 ≤ φ.bSize`. -/
theorem BForm.bSize_pos : ∀ φ : BForm, 1 ≤ φ.bSize
  | .var _ | .bot | .top => le_refl 1
  | .neg _ | .and _ _ | .or _ _ | .imp _ _ => Nat.le_add_left 1 _

/-- The connective depth of every `BForm` is strictly less than its AST node count. -/
theorem BForm.bDepth_lt_bSize : ∀ φ : BForm, φ.bDepth < φ.bSize
  | .var _ | .bot | .top => Nat.zero_lt_one
  | .neg φ => Nat.succ_lt_succ φ.bDepth_lt_bSize
  | .and φ ψ | .or φ ψ | .imp φ ψ => Nat.succ_lt_succ (Nat.max_lt.mpr
        ⟨Nat.lt_of_lt_of_le φ.bDepth_lt_bSize (Nat.le_add_right _ _),
         Nat.lt_of_lt_of_le ψ.bDepth_lt_bSize (Nat.le_add_left _ _)⟩)

/-- Biconditional `(φ → ψ) ∧ (ψ → φ)`. -/
def BForm.iff (φ ψ : BForm) : BForm :=
  .and (.imp φ ψ) (.imp ψ φ)

/-- Boolean evaluation of `φ.iff ψ` agrees with `φ.bEval ρ == ψ.bEval ρ`. -/
theorem BForm.bEval_iff (ρ : Nat → Bool) (φ ψ : BForm) :
    (φ.iff ψ).bEval ρ = (φ.bEval ρ == ψ.bEval ρ) := by
  dsimp only [BForm.iff, BForm.bEval]
  cases φ.bEval ρ <;> cases ψ.bEval ρ <;> rfl

/-- Exact size of `φ.iff ψ`. -/
theorem BForm.bSize_iff (φ ψ : BForm) :
    (φ.iff ψ).bSize = 2 * φ.bSize + 2 * ψ.bSize + 3 := by
  dsimp only [BForm.iff, BForm.bSize]; simp +arith only

/-- Exact depth of `φ.iff ψ`. -/
theorem BForm.bDepth_iff (φ ψ : BForm) :
    (φ.iff ψ).bDepth = max φ.bDepth ψ.bDepth + 2 := by
  dsimp only [BForm.iff, BForm.bDepth]
  rw [Nat.max_comm ψ.bDepth φ.bDepth, Nat.max_self]

/-- Conditional selector formula `(c ∧ t) ∨ (¬c ∧ f)`. -/
def iteForm (c t f : BForm) : BForm :=
  .or (.and c t) (.and (.neg c) f)

/-- Boolean evaluation of `iteForm c t f` selects `t` when `c` is true and `f` when `c` is false. -/
theorem bEval_iteForm (ρ : Nat → Bool) (c t f : BForm) :
    (iteForm c t f).bEval ρ = if c.bEval ρ then t.bEval ρ else f.bEval ρ := by
  dsimp only [iteForm, BForm.bEval]
  cases c.bEval ρ <;> cases t.bEval ρ <;> cases f.bEval ρ <;> rfl

/-- Exact size of `iteForm c t f`. -/
theorem bSize_iteForm (c t f : BForm) :
    (iteForm c t f).bSize = 2 * c.bSize + t.bSize + f.bSize + 4 := by
  dsimp only [iteForm, BForm.bSize]; simp +arith only
private theorem d_ite {c t f : BForm} {k M : Nat}
    (hc : c.bDepth + (k + 3) ≤ M) (ht : t.bDepth + (k + 2) ≤ M)
    (hf : f.bDepth + (k + 2) ≤ M) : (iteForm c t f).bDepth + k ≤ M :=
  d_or (d_and (le_trans (add_le_add_left (le_succ _) c.bDepth) hc) ht) (d_and (d_neg hc) hf)

/-- Upper bound on the depth of `iteForm c t f`. -/
theorem bDepth_iteForm_le (c t f : BForm) :
    (iteForm c t f).bDepth ≤ max c.bDepth (max t.bDepth f.bDepth) + 3 :=
  d_ite (k := 0) (add_le_add_right (le_max_left _ _) 3)
    (le_trans (add_le_add_right (le_max_r (le_max_left _ _)) 2) (le_succ _))
    (le_trans (add_le_add_right (le_max_r (le_max_right _ _)) 2) (le_succ _))

/-- Semantic validity (tautology) of a `BForm`. -/
def BForm.IsTautology (φ : BForm) : Prop :=
  ∀ ρ : Nat → Bool, φ.bEval ρ = true

/-! ## Section 2: Hilbert Frege Axioms, `TreeFregeProof`, and `DAGFregeProof` -/

/-- Complete 13-schema Hilbert-style classical propositional Frege axiom basis over `BForm`. -/
inductive FregeAxiom where
  | axK (φ ψ : BForm)
  | axS (φ ψ χ : BForm)
  | axTop
  | axBotE (φ : BForm)
  | axNegI (φ : BForm)
  | axNegE (φ : BForm)
  | axDNE (φ : BForm)
  | axAndI (φ ψ : BForm)
  | axAndEL (φ ψ : BForm)
  | axAndER (φ ψ : BForm)
  | axOrIL (φ ψ : BForm)
  | axOrIR (φ ψ : BForm)
  | axOrE (φ ψ χ : BForm)
  deriving DecidableEq, Repr

/-- Formula instance denoted by a `FregeAxiom`. -/
def FregeAxiom.formula : FregeAxiom → BForm
  | .axK φ ψ => .imp φ (.imp ψ φ)
  | .axS φ ψ χ => .imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ))
  | .axTop => .top
  | .axBotE φ => .imp .bot φ
  | .axNegI φ => .imp (.imp φ .bot) (.neg φ)
  | .axNegE φ => .imp (.neg φ) (.imp φ .bot)
  | .axDNE φ => .imp (.neg (.neg φ)) φ
  | .axAndI φ ψ => .imp φ (.imp ψ (.and φ ψ))
  | .axAndEL φ ψ => .imp (.and φ ψ) φ
  | .axAndER φ ψ => .imp (.and φ ψ) ψ
  | .axOrIL φ ψ => .imp φ (.or φ ψ)
  | .axOrIR φ ψ => .imp ψ (.or φ ψ)
  | .axOrE φ ψ χ => .imp (.imp φ χ) (.imp (.imp ψ χ) (.imp (.or φ ψ) χ))

/-- Every Hilbert Frege axiom instance evaluates to `true` under every truth assignment. -/
theorem FregeAxiom.eval_true (a : FregeAxiom) (ρ : Nat → Bool) :
    a.formula.bEval ρ = true := by
  cases a with
  | axTop => rfl
  | axBotE φ | axNegI φ | axNegE φ | axDNE φ =>
      dsimp only [FregeAxiom.formula, BForm.bEval]; cases φ.bEval ρ <;> rfl
  | axK φ ψ | axAndI φ ψ | axAndEL φ ψ | axAndER φ ψ | axOrIL φ ψ | axOrIR φ ψ =>
      dsimp only [FregeAxiom.formula, BForm.bEval]; cases φ.bEval ρ <;> cases ψ.bEval ρ <;> rfl
  | axS φ ψ χ | axOrE φ ψ χ =>
      dsimp only [FregeAxiom.formula, BForm.bEval]
      cases φ.bEval ρ <;> cases ψ.bEval ρ <;> cases χ.bEval ρ <;> rfl

/-- Tree-like Frege derivation (`TreeFrege`): every subproof is an independent subtree with zero
line reuse. -/
inductive TreeFregeProof : BForm → Type where
  | ax (a : FregeAxiom) : TreeFregeProof a.formula
  | mp {φ ψ : BForm} (π₁ : TreeFregeProof (.imp φ ψ)) (π₂ : TreeFregeProof φ) :
      TreeFregeProof ψ

/-- Total symbol size of a `TreeFregeProof`: sum of `bSize` over every node in the proof tree. -/
def TreeFregeProof.treeSize : {φ : BForm} → TreeFregeProof φ → Nat
  | _, .ax a => a.formula.bSize
  | ψ, .mp π₁ π₂ => ψ.bSize + π₁.treeSize + π₂.treeSize

/-- Maximum formula depth appearing anywhere in a `TreeFregeProof`. -/
def TreeFregeProof.treeMaxDepth : {φ : BForm} → TreeFregeProof φ → Nat
  | _, .ax a => a.formula.bDepth
  | ψ, .mp π₁ π₂ => max ψ.bDepth (max π₁.treeMaxDepth π₂.treeMaxDepth)
private theorem d_axK {φ ψ : BForm} {M : Nat} (h1 : φ.bDepth + 2 ≤ M) (h2 : ψ.bDepth + 2 ≤ M) :
    (TreeFregeProof.ax (.axK φ ψ)).treeMaxDepth ≤ M := d_imp (d_sub (k := 1) rfl h1) (d_imp h2 h1)
private theorem d_axS {φ ψ χ : BForm} {M : Nat}
    (h1 : φ.bDepth + 3 ≤ M) (h2 : ψ.bDepth + 3 ≤ M) (h3 : χ.bDepth + 3 ≤ M) :
    (TreeFregeProof.ax (.axS φ ψ χ)).treeMaxDepth ≤ M :=
  d_imp (d_imp (d_sub (k := 2) rfl h1) (d_imp h2 h3)) (d_imp (d_imp h1 h2) (d_imp h1 h3))
private theorem d_bot_k {a k M : Nat} (h : a + k ≤ M) : BForm.bot.bDepth + k ≤ M :=
  (Nat.zero_add k).symm ▸ le_trans (Nat.le_add_left k a) h
private theorem d_axNegE {φ : BForm} {M : Nat} (h1 : φ.bDepth + 2 ≤ M) :
    (TreeFregeProof.ax (.axNegE φ)).treeMaxDepth ≤ M := d_imp (d_neg h1) (d_imp h1 (d_bot_k h1))
private theorem d_mp {φ ψ : BForm} {p₁ : TreeFregeProof (.imp φ ψ)} {p₂ : TreeFregeProof φ}
    {M : Nat} (hψ : ψ.bDepth ≤ M) (hp1 : p₁.treeMaxDepth ≤ M) (hp2 : p₂.treeMaxDepth ≤ M) :
    (TreeFregeProof.mp p₁ p₂).treeMaxDepth ≤ M := max_le_of hψ (max_le_of hp1 hp2)
private theorem d_axAndI {φ ψ : BForm} {M : Nat} (h1 : φ.bDepth + 3 ≤ M) (h2 : ψ.bDepth + 3 ≤ M) :
    (TreeFregeProof.ax (.axAndI φ ψ)).treeMaxDepth ≤ M :=
  d_imp (d_sub (k := 1) rfl h1) (d_imp (d_sub (k := 2) rfl h2) (d_and h1 h2))
private theorem d_axAndEL {φ ψ : BForm} {M : Nat} (h1 : φ.bDepth + 2 ≤ M) (h2 : ψ.bDepth + 2 ≤ M) :
    (TreeFregeProof.ax (.axAndEL φ ψ)).treeMaxDepth ≤ M := d_imp (d_and h1 h2) (d_sub (k := 1) rfl h1)
private theorem d_axAndER {φ ψ : BForm} {M : Nat} (h1 : φ.bDepth + 2 ≤ M) (h2 : ψ.bDepth + 2 ≤ M) :
    (TreeFregeProof.ax (.axAndER φ ψ)).treeMaxDepth ≤ M := d_imp (d_and h1 h2) (d_sub (k := 1) rfl h2)

/-- Every `TreeFregeProof φ` has `treeSize ≥ φ.bSize`. -/
theorem TreeFregeProof.bSize_le_treeSize : {φ : BForm} → (π : TreeFregeProof φ) →
    φ.bSize ≤ π.treeSize
  | _, .ax _ => le_refl _
  | _, .mp _ _ => le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

/-- Every `TreeFregeProof φ` has `treeMaxDepth ≥ φ.bDepth`. -/
theorem TreeFregeProof.bDepth_le_treeMaxDepth : {φ : BForm} → (π : TreeFregeProof φ) →
    φ.bDepth ≤ π.treeMaxDepth
  | _, .ax _ => le_refl _
  | _, .mp _ _ => le_max_left _ _

/-- Soundness of tree-like Frege: every derivable formula is a tautology. -/
theorem treeFrege_sound : {φ : BForm} → TreeFregeProof φ → φ.IsTautology
  | _, .ax a, ρ => a.eval_true ρ
  | _, .mp π₁ π₂, ρ => by
      have h1 := treeFrege_sound π₁ ρ
      have h2 := treeFrege_sound π₂ ρ
      dsimp only [BForm.bEval] at h1
      rw [h2] at h1
      simpa using h1

/-- Single proof line in a line-based DAG Frege derivation (`DAGFrege`). -/
inductive DAGStep where
  | ax (a : FregeAxiom)
  | mp (impIdx antIdx : Nat) (concl : BForm)
  deriving DecidableEq, Repr

/-- Formula derived by a `DAGStep`. -/
def DAGStep.formula : DAGStep → BForm
  | .ax a => a.formula
  | .mp _ _ concl => concl

/-- Decidable local validity of a `DAGStep` relative to the prefix of earlier derived lines. -/
def DAGStep.isValid (prev : List BForm) : DAGStep → Bool
  | .ax _ => true
  | .mp i j concl => match prev[i]?, prev[j]? with
      | some (.imp ant c), some ant' => decide (ant = ant' ∧ c = concl)
      | _, _ => false

/-- Soundness of a single valid `DAGStep` given that every prior line evaluates to `true`. -/
theorem DAGStep.isValid_sound (prev : List BForm) (s : DAGStep) (ρ : Nat → Bool)
    (hprev : ∀ ψ ∈ prev, ψ.bEval ρ = true) (hv : s.isValid prev = true) :
    s.formula.bEval ρ = true := by
  cases s with
  | ax a => exact a.eval_true ρ
  | mp i j concl =>
      dsimp only [DAGStep.isValid] at hv
      split at hv
      · rename_i ant c ant' hi hj
        simp only [decide_eq_true_eq] at hv; obtain ⟨rfl, rfl⟩ := hv
        have hf := hprev (.imp ant c) (List.mem_of_getElem? hi)
        dsimp only [BForm.bEval] at hf; rw [hprev ant (List.mem_of_getElem? hj)] at hf
        simpa [DAGStep.formula] using hf
      · simp at hv

/-- Prefix validity predicate for a list of `DAGStep` lines. -/
def DAGStepsValid (steps : List DAGStep) : Prop :=
  ∀ (k : Nat) (hk : k < steps.length), (steps[k]).isValid ((steps.take k).map DAGStep.formula) = true

/-- Line-based DAG Frege proof of `φ` allowing arbitrary reuse of any earlier line. -/
structure DAGFregeProof (φ : BForm) where
  steps : List DAGStep
  nonempty : steps ≠ []
  valid : DAGStepsValid steps
  concl_eq : (steps.getLast nonempty).formula = φ

/-- Sequence of derived formulas in a `DAGFregeProof`. -/
def DAGFregeProof.lines {φ : BForm} (π : DAGFregeProof φ) : List BForm :=
  π.steps.map DAGStep.formula

/-- Total symbol size of a `DAGFregeProof`: sum of `bSize` across all lines. -/
def DAGFregeProof.dagSize {φ : BForm} (π : DAGFregeProof φ) : Nat :=
  (π.lines.map BForm.bSize).sum

/-- Maximum formula depth across all lines of a `DAGFregeProof`. -/
def DAGFregeProof.dagMaxDepth {φ : BForm} (π : DAGFregeProof φ) : Nat :=
  π.lines.foldl (fun acc ψ => max acc ψ.bDepth) 0

/-- Helper: every line in a `DAGStepsValid` sequence evaluates to `true`. -/
theorem dagStepsValid_eval_true (steps : List DAGStep) (hv : DAGStepsValid steps) (ρ : Nat → Bool) :
    ∀ (k : Nat) (hk : k < steps.length), (steps[k]).formula.bEval ρ = true := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro hk
      refine DAGStep.isValid_sound _ _ ρ (fun ψ hψ => ?_) (hv k hk)
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hψ
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hs
      have hmk : m < k := Nat.lt_of_lt_of_le hm (by rw [List.length_take]; exact Nat.min_le_left _ _)
      rw [List.getElem_take]; exact ih m hmk (Nat.lt_trans hmk hk)

/-- Helper: a non-empty list has positive length. -/
theorem list_length_pos_of_ne_nil {α : Type} {l : List α} (hne : l ≠ []) : 0 < l.length := by
  cases l with
  | nil => exact absurd rfl hne
  | cons _ _ => exact Nat.succ_pos _

/-- Helper: every element of a `List Nat` is bounded by `l.sum`. -/
theorem nat_le_sum_of_mem : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.sum
  | [], _, h => by cases h
  | y :: ys, x, h => by
      simp only [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact Nat.le_add_right _ _
      · exact le_trans (nat_le_sum_of_mem hmem) (Nat.le_add_left _ _)

/-- Helper: `(l.map f).take k = (l.take k).map f`. -/
theorem list_take_map {α β : Type} (f : α → β) :
    ∀ (k : Nat) (l : List α), (l.map f).take k = (l.take k).map f
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, x :: xs => by simp only [List.map_cons, List.take_succ_cons, list_take_map f k xs]

/-- Helper: monotonicity of `Nat.log2`. -/
theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · have hb : b ≠ 0 := Nat.ne_zero_of_lt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero ha) h)
    exact (Nat.le_log2 hb).mpr (le_trans (Nat.log2_self_le ha) h)

/-- Soundness of DAG Frege: every DAG-provable formula is a tautology. -/
theorem dagFrege_sound {φ : BForm} (π : DAGFregeProof φ) : φ.IsTautology := by
  intro ρ
  have hlt := Nat.sub_lt (list_length_pos_of_ne_nil π.nonempty) Nat.zero_lt_one
  have hlast := dagStepsValid_eval_true π.steps π.valid ρ _ hlt
  rwa [← List.getLast_eq_getElem π.nonempty, π.concl_eq] at hlast

/-- Every `DAGFregeProof` has `dagSize ≥ π.steps.length` (since each formula has `bSize ≥ 1`). -/
theorem DAGFregeProof.length_le_dagSize {φ : BForm} (π : DAGFregeProof φ) :
    π.steps.length ≤ π.dagSize := by
  dsimp only [DAGFregeProof.dagSize, DAGFregeProof.lines]
  induction π.steps with
  | nil => exact le_refl 0
  | cons s r ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      exact Nat.add_comm _ _ ▸ add_le_add s.formula.bSize_pos ih

/-- Foldl-max monotonicity helper. -/
theorem foldl_max_ge_init (l : List BForm) (init : Nat) :
    init ≤ l.foldl (fun acc ψ => max acc ψ.bDepth) init := by
  induction l generalizing init with
  | nil => exact le_refl init
  | cons x xs ih =>
      simp only [List.foldl_cons]
      exact le_trans (le_max_left init x.bDepth) (ih (max init x.bDepth))

/-- Foldl-max shift identity: `foldl max init l = max init (foldl max 0 l)`. -/
theorem foldl_max_eq_max_init (l : List BForm) (init : Nat) :
    l.foldl (fun acc ψ => max acc ψ.bDepth) init =
      max init (l.foldl (fun acc ψ => max acc ψ.bDepth) 0) := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_max]
      rw [ih (max init x.bDepth), ih x.bDepth, Nat.max_assoc]

/-- Foldl-max upper bound from a uniform bound on all elements. -/
theorem foldl_max_le_of_forall (l : List BForm) (init B : Nat) (hinit : init ≤ B)
    (hl : ∀ ψ ∈ l, ψ.bDepth ≤ B) :
    l.foldl (fun acc ψ => max acc ψ.bDepth) init ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
      simp only [List.foldl_cons]
      apply ih
      · exact Nat.max_le.mpr ⟨hinit, hl x (List.mem_cons_self ..)⟩
      · intro ψ hψ; exact hl ψ (List.mem_cons_of_mem x hψ)

/-- Every element's depth is bounded by `foldl max 0`. -/
theorem bDepth_le_foldl_max (l : List BForm) {ψ : BForm} (hψ : ψ ∈ l) :
    ψ.bDepth ≤ l.foldl (fun acc x => max acc x.bDepth) 0 := by
  induction l with
  | nil => cases hψ
  | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [foldl_max_eq_max_init]
      rcases List.mem_cons.mp hψ with rfl | hmem
      · exact le_max_left _ _
      · exact le_trans (ih hmem) (le_max_right _ _)

/-- Every line in a `DAGFregeProof` has depth `≤ π.dagMaxDepth`. -/
theorem DAGFregeProof.bDepth_le_dagMaxDepth {φ : BForm} (π : DAGFregeProof φ)
    {k : Nat} (hk : k < π.steps.length) :
    (π.steps[k]).formula.bDepth ≤ π.dagMaxDepth := by
  apply bDepth_le_foldl_max
  exact List.mem_map.mpr ⟨π.steps[k], List.getElem_mem hk, rfl⟩

/-- Every line in a `DAGFregeProof` has size `≤ π.dagSize`. -/
theorem DAGFregeProof.line_bSize_le_dagSize {φ : BForm} (π : DAGFregeProof φ)
    {k : Nat} (hk : k < π.steps.length) :
    (π.steps[k]).formula.bSize ≤ π.dagSize := by
  dsimp only [DAGFregeProof.dagSize, DAGFregeProof.lines]
  have hmem : (π.steps[k]).formula.bSize ∈ ((π.steps.map DAGStep.formula).map BForm.bSize) :=
    List.mem_map.mpr ⟨(π.steps[k]).formula, List.mem_map.mpr ⟨π.steps[k], List.getElem_mem hk, rfl⟩, rfl⟩
  exact nat_le_sum_of_mem hmem

/-- Shift all Modus Ponens line indices in a `DAGStep` by `offset`. -/
def DAGStep.shift (offset : Nat) : DAGStep → DAGStep
  | .ax a => .ax a
  | .mp i j c => .mp (i + offset) (j + offset) c

/-- Shifting a `DAGStep` preserves its derived formula. -/
@[simp] theorem DAGStep.shift_formula (offset : Nat) (s : DAGStep) :
    (s.shift offset).formula = s.formula := by
  cases s <;> rfl

/-- Appending a single valid step preserves `DAGStepsValid`. -/
theorem dagStepsValid_snoc (steps : List DAGStep) (s : DAGStep)
    (hv : DAGStepsValid steps)
    (hs : s.isValid (steps.map DAGStep.formula) = true) :
    DAGStepsValid (steps ++ [s]) := by
  intro k hk
  rw [List.length_append, List.length_singleton] at hk
  by_cases hlt : k < steps.length
  · rw [List.getElem_append_left hlt, List.take_append_of_le_length (Nat.le_of_lt hlt)]
    exact hv k hlt
  · have hkeq : k = steps.length := Nat.eq_of_le_of_lt_succ (Nat.le_of_not_lt hlt) hk
    subst hkeq
    rw [List.getElem_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    rw [List.take_left]
    exact hs

/-- Concatenating a valid prefix `steps₁` with a shifted valid sequence `steps₂` preserves
`DAGStepsValid`. -/
theorem dagStepsValid_append_shift (steps₁ steps₂ : List DAGStep)
    (hv₁ : DAGStepsValid steps₁) (hv₂ : DAGStepsValid steps₂) :
    DAGStepsValid (steps₁ ++ steps₂.map (DAGStep.shift steps₁.length)) := by
  intro k hk
  rw [List.length_append, List.length_map] at hk
  by_cases hlt : k < steps₁.length
  · rw [List.getElem_append_left hlt, List.take_append_of_le_length (Nat.le_of_lt hlt)]
    exact hv₁ k hlt
  · have hge : steps₁.length ≤ k := Nat.le_of_not_lt hlt
    have hm : k - steps₁.length < steps₂.length := Nat.sub_lt_left_of_lt_add hge hk
    rw [List.getElem_append_right hge, List.getElem_map]
    have htake : ((steps₁ ++ steps₂.map (DAGStep.shift steps₁.length)).take k).map DAGStep.formula =
        steps₁.map DAGStep.formula ++ (steps₂.take (k - steps₁.length)).map DAGStep.formula := by
      rw [List.take_append, List.take_of_length_le hge, List.map_append, list_take_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro s _
      exact DAGStep.shift_formula steps₁.length s
    rw [htake]
    have hs := hv₂ (k - steps₁.length) hm
    cases hst : steps₂[k - steps₁.length] with
    | ax a => rfl
    | mp i j c =>
        rw [hst] at hs
        dsimp only [DAGStep.shift, DAGStep.isValid] at hs ⊢
        have get_r (n : Nat) : (steps₁.map DAGStep.formula ++
            (steps₂.take (k - steps₁.length)).map DAGStep.formula)[n + steps₁.length]? =
            ((steps₂.take (k - steps₁.length)).map DAGStep.formula)[n]? := by
          rw [List.getElem?_append_right (by simp)]; simp
        rw [get_r i, get_r j]; exact hs

/-- Incremental builder for constructing `DAGFregeProof`s while maintaining validity. -/
structure DAGBuilder where
  steps : List DAGStep
  valid : DAGStepsValid steps

/-- Empty `DAGBuilder`. -/
def DAGBuilder.empty : DAGBuilder :=
  ⟨[], fun _ hk => absurd hk (Nat.not_lt_zero _)⟩

/-- Total symbol size of all lines accumulated in a `DAGBuilder`. -/
def DAGBuilder.size (B : DAGBuilder) : Nat :=
  ((B.steps.map DAGStep.formula).map BForm.bSize).sum

/-- Maximum formula depth across all lines accumulated in a `DAGBuilder`. -/
def DAGBuilder.maxDepth (B : DAGBuilder) : Nat :=
  (B.steps.map DAGStep.formula).foldl (fun acc ψ => max acc ψ.bDepth) 0

/-- Append an axiom step to a `DAGBuilder`, returning the updated builder and its new line index. -/
def DAGBuilder.pushAx (B : DAGBuilder) (a : FregeAxiom) : DAGBuilder × Nat :=
  (⟨B.steps ++ [.ax a], dagStepsValid_snoc B.steps (.ax a) B.valid rfl⟩, B.steps.length)

/-- Append a Modus Ponens step to a `DAGBuilder`, given proofs that line `i` holds `ant → concl`
and line `j` holds `ant`. -/
def DAGBuilder.pushMP (B : DAGBuilder) (i j : Nat) (ant concl : BForm)
    (hform_i : (B.steps.map DAGStep.formula)[i]? = some (.imp ant concl))
    (hform_j : (B.steps.map DAGStep.formula)[j]? = some ant) : DAGBuilder × Nat :=
  have hval : (DAGStep.mp i j concl).isValid (B.steps.map DAGStep.formula) = true := by
    dsimp only [DAGStep.isValid]
    rw [hform_i, hform_j]
    simp
  (⟨B.steps ++ [.mp i j concl], dagStepsValid_snoc B.steps (.mp i j concl) B.valid hval⟩, B.steps.length)

/-- Lookup of the line just pushed by `pushAx`. -/
theorem DAGBuilder.pushAx_getElem? (B : DAGBuilder) (a : FregeAxiom) :
    ((B.pushAx a).1.steps.map DAGStep.formula)[(B.pushAx a).2]? = some a.formula := by
  simp [DAGBuilder.pushAx, DAGStep.formula]

/-- Lookup of the line just pushed by `pushMP`. -/
theorem DAGBuilder.pushMP_getElem? (B : DAGBuilder) (i j : Nat) (ant concl : BForm)
    (hform_i : (B.steps.map DAGStep.formula)[i]? = some (.imp ant concl))
    (hform_j : (B.steps.map DAGStep.formula)[j]? = some ant) :
    ((B.pushMP i j ant concl hform_i hform_j).1.steps.map
      DAGStep.formula)[(B.pushMP i j ant concl hform_i hform_j).2]? = some concl := by
  simp [DAGBuilder.pushMP, DAGStep.formula]

/-- Prior line indices remain unchanged after appending new steps to a `DAGBuilder`. -/
theorem getElem?_append_preserve {α : Type} (l₁ l₂ : List α) {k : Nat} {x : α}
    (hk : l₁[k]? = some x) : (l₁ ++ l₂)[k]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]; exact hk

/-- Append an entire `DAGFregeProof` into a `DAGBuilder`, returning the updated builder and the
line index of its conclusion. -/
def DAGBuilder.appendProof {φ : BForm} (B : DAGBuilder) (π : DAGFregeProof φ) :
    DAGBuilder × Nat :=
  (⟨B.steps ++ π.steps.map (DAGStep.shift B.steps.length),
    dagStepsValid_append_shift B.steps π.steps B.valid π.valid⟩,
   B.steps.length + π.steps.length - 1)

/-- The index returned by `DAGBuilder.appendProof` holds the conclusion `φ`. -/
theorem DAGBuilder.appendProof_getElem? {φ : BForm} (B : DAGBuilder) (π : DAGFregeProof φ) :
    ((B.appendProof π).1.steps.map DAGStep.formula)[(B.appendProof π).2]? = some φ := by
  dsimp only [DAGBuilder.appendProof]
  have hpos := list_length_pos_of_ne_nil π.nonempty
  rw [List.map_append, List.getElem?_append_right (by simp; exact Nat.le_sub_of_add_le (add_le_add_left hpos _)),
    List.length_map, List.map_map, Nat.add_sub_assoc hpos, Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem (by simp; exact Nat.sub_lt hpos Nat.zero_lt_one), List.getElem_map]
  simp only [Function.comp_apply, DAGStep.shift_formula]
  rw [← List.getLast_eq_getElem π.nonempty, π.concl_eq]

/-- Size addition law for `DAGBuilder.appendProof`. -/
theorem DAGBuilder.appendProof_size {φ : BForm} (B : DAGBuilder) (π : DAGFregeProof φ) :
    (B.appendProof π).1.size = B.size + π.dagSize := by
  simp only [DAGBuilder.appendProof, DAGBuilder.size, DAGFregeProof.dagSize, DAGFregeProof.lines,
    List.map_append, List.sum_append, List.map_map, Function.comp_def, DAGStep.shift_formula]

/-- Depth bound for `DAGBuilder.appendProof`. -/
theorem DAGBuilder.appendProof_maxDepth {φ : BForm} (B : DAGBuilder) (π : DAGFregeProof φ) :
    (B.appendProof π).1.maxDepth = max B.maxDepth π.dagMaxDepth := by
  simp only [DAGBuilder.appendProof, DAGBuilder.maxDepth, DAGFregeProof.dagMaxDepth,
    DAGFregeProof.lines, List.map_append, List.foldl_append, List.map_map, Function.comp_def,
    DAGStep.shift_formula]
  rw [foldl_max_eq_max_init]

/-- Convert a `TreeFregeProof φ` directly into a `DAGFregeProof φ` by post-order traversal. -/
def treeToDAGFrege : {φ : BForm} → TreeFregeProof φ → DAGFregeProof φ
  | _, .ax a => ⟨[.ax a], List.cons_ne_nil _ _, fun _ hk => by cases Nat.lt_one_iff.mp hk; rfl, rfl⟩
  | ψ, .mp (φ := φ) π₁ π₂ =>
      let d₁ := treeToDAGFrege π₁
      let d₂ := treeToDAGFrege π₂
      let off := d₁.steps.length
      let idx₁ := off - 1
      let idx₂ := off + d₂.steps.length - 1
      let prefixSteps := d₁.steps ++ d₂.steps.map (DAGStep.shift off)
      let hvPrefix : DAGStepsValid prefixSteps :=
        dagStepsValid_append_shift d₁.steps d₂.steps d₁.valid d₂.valid
      have hpos₁ : 0 < d₁.steps.length := list_length_pos_of_ne_nil d₁.nonempty
      have hpos₂ : 0 < d₂.steps.length := list_length_pos_of_ne_nil d₂.nonempty
      have h1 : (prefixSteps.map DAGStep.formula)[idx₁]? = some (.imp φ ψ) := by
        have hi := Nat.sub_lt hpos₁ Nat.zero_lt_one
        simp only [prefixSteps, idx₁, off, List.map_append]
        rw [List.getElem?_append_left (by simp [hi]), List.getElem?_eq_getElem (by simp [hi]),
          List.getElem_map, ← List.getLast_eq_getElem d₁.nonempty, d₁.concl_eq]
      have h2 : (prefixSteps.map DAGStep.formula)[idx₂]? = some φ := by
        have hi := Nat.sub_lt hpos₂ Nat.zero_lt_one
        simp only [prefixSteps, idx₂, off, List.map_append]
        rw [List.getElem?_append_right (by simp; exact Nat.le_sub_of_add_le (add_le_add_left hpos₂ _)),
          List.length_map, List.map_map, Nat.add_sub_assoc hpos₂, Nat.add_sub_cancel_left,
          List.getElem?_eq_getElem (by simp [hi]), List.getElem_map]
        simp only [Function.comp_apply, DAGStep.shift_formula]
        rw [← List.getLast_eq_getElem d₂.nonempty, d₂.concl_eq]
      have hmp : (DAGStep.mp idx₁ idx₂ ψ).isValid (prefixSteps.map DAGStep.formula) = true := by
        dsimp only [DAGStep.isValid]; rw [h1, h2]; simp
      ⟨prefixSteps ++ [.mp idx₁ idx₂ ψ], by simp,
        dagStepsValid_snoc prefixSteps (.mp idx₁ idx₂ ψ) hvPrefix hmp, by simp [DAGStep.formula]⟩

/-- Exact size preservation of `treeToDAGFrege`: `dagSize (treeToDAGFrege π) = π.treeSize`. -/
theorem treeToDAGFrege_size : {φ : BForm} → (π : TreeFregeProof φ) →
    (treeToDAGFrege π).dagSize = π.treeSize
  | _, .ax a => by
      simp [treeToDAGFrege, DAGFregeProof.dagSize, DAGFregeProof.lines, DAGStep.formula,
        TreeFregeProof.treeSize]
  | ψ, .mp π₁ π₂ => by
      have ih1 := treeToDAGFrege_size π₁; have ih2 := treeToDAGFrege_size π₂
      simp only [treeToDAGFrege, DAGFregeProof.dagSize, DAGFregeProof.lines,
        TreeFregeProof.treeSize, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.map_map, Function.comp_def,
        DAGStep.shift_formula] at ih1 ih2 ⊢
      rw [ih1, ih2]; simp [DAGStep.formula]; simp +arith only

/-- Exact depth preservation of `treeToDAGFrege`:
`dagMaxDepth (treeToDAGFrege π) = π.treeMaxDepth`. -/
theorem treeToDAGFrege_maxDepth : {φ : BForm} → (π : TreeFregeProof φ) →
    (treeToDAGFrege π).dagMaxDepth = π.treeMaxDepth
  | _, .ax a => by
      simp [treeToDAGFrege, DAGFregeProof.dagMaxDepth, DAGFregeProof.lines, DAGStep.formula,
        TreeFregeProof.treeMaxDepth]
  | ψ, .mp π₁ π₂ => by
      have ih1 := treeToDAGFrege_maxDepth π₁; have ih2 := treeToDAGFrege_maxDepth π₂
      simp only [treeToDAGFrege, DAGFregeProof.dagMaxDepth, DAGFregeProof.lines,
        TreeFregeProof.treeMaxDepth, List.map_append, List.foldl_append, List.map_cons,
        List.map_nil, List.foldl_cons, List.foldl_nil, List.map_map, Function.comp_def,
        DAGStep.shift_formula] at ih1 ih2 ⊢
      rw [foldl_max_eq_max_init, ih1, ih2, Nat.max_comm]; simp only [DAGStep.formula]

/-- **Forward `p`-simulation (`DAGFrege ≤_p TreeFrege`):** every tree-like Frege proof compiles
in linear size (`dagSize = treeSize`) and identical depth (`dagMaxDepth = treeMaxDepth`) to a
DAG Frege proof. -/
theorem dagFrege_p_simulates_treeFrege {φ : BForm} (π : TreeFregeProof φ) :
    ∃ π' : DAGFregeProof φ, π'.dagSize ≤ π.treeSize ∧ π'.dagMaxDepth ≤ π.treeMaxDepth :=
  ⟨treeToDAGFrege π, Nat.le_of_eq (treeToDAGFrege_size π), Nat.le_of_eq (treeToDAGFrege_maxDepth π)⟩

/-- Convert a non-empty `DAGBuilder` whose last step derives `φ` into a `DAGFregeProof φ`. -/
def DAGBuilder.toProof (B : DAGBuilder) (hne : B.steps ≠ []) {φ : BForm}
    (hlast : (B.steps.getLast hne).formula = φ) : DAGFregeProof φ :=
  ⟨B.steps, hne, B.valid, hlast⟩

/-- Embed a `TreeFregeProof φ` directly into a `DAGBuilder`. -/
def DAGBuilder.embedTree {φ : BForm} (B : DAGBuilder) (π : TreeFregeProof φ) :
    DAGBuilder × Nat :=
  B.appendProof (treeToDAGFrege π)

/-- The line index returned by `DAGBuilder.embedTree` holds `φ`. -/
theorem DAGBuilder.embedTree_getElem? {φ : BForm} (B : DAGBuilder) (π : TreeFregeProof φ) :
    ((B.embedTree π).1.steps.map DAGStep.formula)[(B.embedTree π).2]? = some φ :=
  B.appendProof_getElem? (treeToDAGFrege π)

/-- Size law for `DAGBuilder.embedTree`. -/
theorem DAGBuilder.embedTree_size {φ : BForm} (B : DAGBuilder) (π : TreeFregeProof φ) :
    (B.embedTree π).1.size = B.size + π.treeSize := by
  rw [DAGBuilder.embedTree, B.appendProof_size, treeToDAGFrege_size]

/-- Depth law for `DAGBuilder.embedTree`. -/
theorem DAGBuilder.embedTree_maxDepth {φ : BForm} (B : DAGBuilder) (π : TreeFregeProof φ) :
    (B.embedTree π).1.maxDepth = max B.maxDepth π.treeMaxDepth := by
  rw [DAGBuilder.embedTree, B.appendProof_maxDepth, treeToDAGFrege_maxDepth]

/-! ## Section 3: Constructive Tree-Like Hilbert Frege Toolkit -/

/-- Tree-like proof of identity `φ → φ` via `S (K φ (φ → φ)) (K φ φ)`. -/
def tfId (φ : BForm) : TreeFregeProof (.imp φ φ) :=
  .mp (.mp (.ax (.axS φ (.imp φ φ) φ)) (.ax (.axK φ (.imp φ φ)))) (.ax (.axK φ φ))

/-- Exact size bound for `tfId φ`. -/
theorem tfId_size (φ : BForm) : (tfId φ).treeSize ≤ 25 * φ.bSize + 20 := by
  dsimp only [tfId, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]
  simp +arith only

/-- Exact depth bound for `tfId φ`. -/
theorem tfId_depth (φ : BForm) : (tfId φ).treeMaxDepth ≤ φ.bDepth + 4 :=
  have h4 : DB φ.bDepth 4 (φ.bDepth + 4) := @db_m _ _ _ _ (le_refl _) (le_refl _)
  d_mp (d_imp0 h4 h4) (d_mp (d_imp0 (d_imp h4 (d_imp h4 h4)) (d_imp h4 h4))
    (d_axS h4 (d_imp h4 h4) h4) (d_axK h4 (d_imp h4 h4))) (d_axK h4 h4)

attribute [irreducible] tfId

/-- Weakening under an assumption: from `⊢ ψ`, derive `⊢ φ → ψ`. -/
def tfWeaken (φ : BForm) {ψ : BForm} (π : TreeFregeProof ψ) : TreeFregeProof (.imp φ ψ) :=
  .mp (.ax (.axK ψ φ)) π

/-- Size bound for `tfWeaken`. -/
theorem tfWeaken_size (φ : BForm) {ψ : BForm} (π : TreeFregeProof ψ) :
    (tfWeaken φ π).treeSize ≤ π.treeSize + 2 * φ.bSize + 3 * ψ.bSize + 3 := by
  dsimp only [tfWeaken, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; simp +arith only
private theorem weaken_sz {φ ψ : BForm} {p : TreeFregeProof ψ} {B : Nat} (hp : p.treeSize ≤ B) :
    (tfWeaken φ p).treeSize ≤ B + 2 * φ.bSize + 3 * ψ.bSize + 3 :=
  le_trans (tfWeaken_size φ p) (add_le_add_right (add_le_add_right (add_le_add_right hp _) _) _)

/-- Depth bound for `tfWeaken`. -/
theorem tfWeaken_depth (φ : BForm) {ψ : BForm} (π : TreeFregeProof ψ) :
    (tfWeaken φ π).treeMaxDepth ≤ max π.treeMaxDepth (max φ.bDepth ψ.bDepth + 2) :=
  elim2 _ fun _ hπ hφ hψ => d_mp (d_imp0 hφ hψ) (d_axK hψ hφ) hπ
private theorem weaken_d {φ ψ : BForm} {p : TreeFregeProof ψ} {M : Nat}
    (hp : p.treeMaxDepth ≤ M) (h1 : φ.bDepth + 2 ≤ M) (h2 : ψ.bDepth + 2 ≤ M) :
    (tfWeaken φ p).treeMaxDepth ≤ M :=
  le_trans (tfWeaken_depth φ p) (max_le_of hp (max_add_le_of h1 h2))

attribute [irreducible] tfWeaken

/-- Modus Ponens under a shared premise `Γ`: from `⊢ Γ → (φ → ψ)` and `⊢ Γ → φ`, derive
`⊢ Γ → ψ`. -/
def tfMP_under {Γ φ ψ : BForm}
    (π₁ : TreeFregeProof (.imp Γ (.imp φ ψ)))
    (π₂ : TreeFregeProof (.imp Γ φ)) : TreeFregeProof (.imp Γ ψ) :=
  .mp (.mp (.ax (.axS Γ φ ψ)) π₁) π₂

/-- Size bound for `tfMP_under`. -/
theorem tfMP_under_size {Γ φ ψ : BForm}
    (π₁ : TreeFregeProof (.imp Γ (.imp φ ψ)))
    (π₂ : TreeFregeProof (.imp Γ φ)) :
    (tfMP_under π₁ π₂).treeSize ≤
      π₁.treeSize + π₂.treeSize + 6 * Γ.bSize + 4 * φ.bSize + 4 * ψ.bSize + 10 := by
  dsimp only [tfMP_under, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; simp +arith only
private theorem mp_under_sz {Γ φ ψ : BForm} {p₁ : TreeFregeProof (.imp Γ (.imp φ ψ))}
    {p₂ : TreeFregeProof (.imp Γ φ)} {A B : Nat} (h1 : p₁.treeSize ≤ A) (h2 : p₂.treeSize ≤ B) :
    (tfMP_under p₁ p₂).treeSize ≤ A + B + 6 * Γ.bSize + 4 * φ.bSize + 4 * ψ.bSize + 10 :=
  le_trans (tfMP_under_size p₁ p₂) (add_le_add_right (add_le_add_right
    (add_le_add_right (add_le_add_right (add_le_add h1 h2) _) _) _) _)

/-- Depth bound for `tfMP_under`. -/
theorem tfMP_under_depth {Γ φ ψ : BForm}
    (π₁ : TreeFregeProof (.imp Γ (.imp φ ψ)))
    (π₂ : TreeFregeProof (.imp Γ φ)) :
    (tfMP_under π₁ π₂).treeMaxDepth ≤
      max (max π₁.treeMaxDepth π₂.treeMaxDepth) (max Γ.bDepth (max φ.bDepth ψ.bDepth) + 3) :=
  elim2_3 _ fun _ hp1 hp2 hΓ hφ hψ => d_mp (d_imp0 hΓ hψ)
      (d_mp (d_imp0 (d_imp hΓ hφ) (d_imp hΓ hψ)) (d_axS hΓ hφ hψ) hp1) hp2
private theorem mp_under_d {Γ φ ψ : BForm}
    {p₁ : TreeFregeProof (.imp Γ (.imp φ ψ))} {p₂ : TreeFregeProof (.imp Γ φ)} {M : Nat}
    (hp1 : p₁.treeMaxDepth ≤ M) (hp2 : p₂.treeMaxDepth ≤ M)
    (h1 : Γ.bDepth + 3 ≤ M) (h2 : φ.bDepth + 3 ≤ M) (h3 : ψ.bDepth + 3 ≤ M) :
    (tfMP_under p₁ p₂).treeMaxDepth ≤ M :=
  le_trans (tfMP_under_depth p₁ p₂) (max_le_of (max_le_of hp1 hp2) (max_add_le_of h1 (max_add_le_of h2 h3)))

attribute [irreducible] tfMP_under

/-- Syllogism (implication composition): from `⊢ φ → ψ` and `⊢ ψ → χ`, derive `⊢ φ → χ`. -/
def tfSyl {φ ψ χ : BForm}
    (π₁ : TreeFregeProof (.imp φ ψ))
    (π₂ : TreeFregeProof (.imp ψ χ)) : TreeFregeProof (.imp φ χ) :=
  tfMP_under (tfWeaken φ π₂) π₁

/-- Size bound for `tfSyl`. -/
theorem tfSyl_size {φ ψ χ : BForm}
    (π₁ : TreeFregeProof (.imp φ ψ))
    (π₂ : TreeFregeProof (.imp ψ χ)) :
    (tfSyl π₁ π₂).treeSize ≤ π₁.treeSize + π₂.treeSize + 8 * φ.bSize + 7 * ψ.bSize + 7 * χ.bSize + 16 := by
  dsimp only [tfSyl]
  refine le_trans (mp_under_sz (weaken_sz (le_refl _)) (le_refl _)) ?_
  simp +arith only [BForm.bSize, Nat.mul_add]
private theorem syl_sz {φ ψ χ : BForm} {p₁ : TreeFregeProof (.imp φ ψ)}
    {p₂ : TreeFregeProof (.imp ψ χ)} {A B : Nat} (h1 : p₁.treeSize ≤ A) (h2 : p₂.treeSize ≤ B) :
    (tfSyl p₁ p₂).treeSize ≤ A + B + 8 * φ.bSize + 7 * ψ.bSize + 7 * χ.bSize + 16 :=
  le_trans (tfSyl_size p₁ p₂) (add_le_add_right (add_le_add_right
    (add_le_add_right (add_le_add_right (add_le_add h1 h2) _) _) _) _)

/-- Depth bound for `tfSyl`. -/
theorem tfSyl_depth {φ ψ χ : BForm}
    (π₁ : TreeFregeProof (.imp φ ψ))
    (π₂ : TreeFregeProof (.imp ψ χ)) :
    (tfSyl π₁ π₂).treeMaxDepth ≤
      max (max π₁.treeMaxDepth π₂.treeMaxDepth) (max φ.bDepth (max ψ.bDepth χ.bDepth) + 3) :=
  elim2_3 _ fun _ hp1 hp2 hφ hψ hχ => mp_under_d (weaken_d hp2 hφ (d_imp hψ hχ)) hp1 hφ hψ hχ
private theorem syl_d {φ ψ χ : BForm}
    {p₁ : TreeFregeProof (.imp φ ψ)} {p₂ : TreeFregeProof (.imp ψ χ)} {M : Nat}
    (hp1 : p₁.treeMaxDepth ≤ M) (hp2 : p₂.treeMaxDepth ≤ M)
    (h1 : φ.bDepth + 3 ≤ M) (h2 : ψ.bDepth + 3 ≤ M) (h3 : χ.bDepth + 3 ≤ M) :
    (tfSyl p₁ p₂).treeMaxDepth ≤ M :=
  le_trans (tfSyl_depth p₁ p₂) (max_le_of (max_le_of hp1 hp2) (max_add_le_of h1 (max_add_le_of h2 h3)))

attribute [irreducible] tfSyl

/-- Conjunction introduction under a premise: from `⊢ Γ → φ` and `⊢ Γ → ψ`, derive `⊢ Γ → (φ ∧ ψ)`. -/
def tfAndI_under {Γ φ ψ : BForm}
    (π₁ : TreeFregeProof (.imp Γ φ))
    (π₂ : TreeFregeProof (.imp Γ ψ)) : TreeFregeProof (.imp Γ (.and φ ψ)) :=
  tfMP_under (tfSyl π₁ (.ax (.axAndI φ ψ))) π₂

/-- Size bound for `tfAndI_under`. -/
theorem tfAndI_under_size {Γ φ ψ : BForm}
    (π₁ : TreeFregeProof (.imp Γ φ))
    (π₂ : TreeFregeProof (.imp Γ ψ)) :
    (tfAndI_under π₁ π₂).treeSize ≤
      π₁.treeSize + π₂.treeSize + 15 * Γ.bSize + 24 * φ.bSize + 28 * ψ.bSize + 60 := by
  dsimp only [tfAndI_under]
  refine le_trans (mp_under_sz (tfSyl_size _ _) (le_refl _)) ?_
  simp +arith only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize, Nat.mul_add]
private theorem andI_under_sz {Γ φ ψ : BForm} {p₁ : TreeFregeProof (.imp Γ φ)}
    {p₂ : TreeFregeProof (.imp Γ ψ)} {A B : Nat} (h1 : p₁.treeSize ≤ A) (h2 : p₂.treeSize ≤ B) :
    (tfAndI_under p₁ p₂).treeSize ≤ A + B + 15 * Γ.bSize + 24 * φ.bSize + 28 * ψ.bSize + 60 :=
  le_trans (tfAndI_under_size p₁ p₂) (add_le_add_right (add_le_add_right
    (add_le_add_right (add_le_add_right (add_le_add h1 h2) _) _) _) _)

/-- Depth bound for `tfAndI_under`. -/
theorem tfAndI_under_depth {Γ φ ψ : BForm}
    (π₁ : TreeFregeProof (.imp Γ φ))
    (π₂ : TreeFregeProof (.imp Γ ψ)) :
    (tfAndI_under π₁ π₂).treeMaxDepth ≤
      max (max π₁.treeMaxDepth π₂.treeMaxDepth) (max Γ.bDepth (max φ.bDepth ψ.bDepth) + 5) :=
  elim2_3 _ fun _ hp1 hp2 hΓ hφ hψ => mp_under_d (syl_d hp1 (d_axAndI hφ hψ)
      hΓ hφ (d_imp hψ (d_and hφ hψ)))
      hp2 hΓ hψ (d_and hφ hψ)
private theorem andI_under_d {Γ φ ψ : BForm}
    {p₁ : TreeFregeProof (.imp Γ φ)} {p₂ : TreeFregeProof (.imp Γ ψ)} {M : Nat}
    (hp1 : p₁.treeMaxDepth ≤ M) (hp2 : p₂.treeMaxDepth ≤ M)
    (h1 : Γ.bDepth + 5 ≤ M) (h2 : φ.bDepth + 5 ≤ M) (h3 : ψ.bDepth + 5 ≤ M) :
    (tfAndI_under p₁ p₂).treeMaxDepth ≤ M :=
  le_trans (tfAndI_under_depth p₁ p₂)
    (max_le_of (max_le_of hp1 hp2) (max_add_le_of h1 (max_add_le_of h2 h3)))

attribute [irreducible] tfAndI_under

/-- Direct conjunction introduction: from `⊢ φ` and `⊢ ψ`, derive `⊢ φ ∧ ψ`. -/
def tfAndI {φ ψ : BForm} (π₁ : TreeFregeProof φ) (π₂ : TreeFregeProof ψ) :
    TreeFregeProof (.and φ ψ) :=
  .mp (.mp (.ax (.axAndI φ ψ)) π₁) π₂

/-- Size bound for `tfAndI`. -/
theorem tfAndI_size {φ ψ : BForm} (π₁ : TreeFregeProof φ) (π₂ : TreeFregeProof ψ) :
    (tfAndI π₁ π₂).treeSize ≤ π₁.treeSize + π₂.treeSize + 4 * φ.bSize + 5 * ψ.bSize + 6 := by
  dsimp only [tfAndI, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; simp +arith only

/-- Depth bound for `tfAndI`. -/
theorem tfAndI_depth {φ ψ : BForm} (π₁ : TreeFregeProof φ) (π₂ : TreeFregeProof ψ) :
    (tfAndI π₁ π₂).treeMaxDepth ≤ max (max π₁.treeMaxDepth π₂.treeMaxDepth) (max φ.bDepth ψ.bDepth + 3) :=
  elim2_2 _ fun _ hp1 hp2 hφ hψ =>
    d_mp (d_and (k := 0) hφ hψ) (d_mp (d_imp0 hψ (d_and hφ hψ)) (d_axAndI hφ hψ) hp1) hp2

attribute [irreducible] tfAndI

/-- Conjunction commutativity: `⊢ (φ ∧ ψ) → (ψ ∧ φ)`. -/
def tfAndComm (φ ψ : BForm) : TreeFregeProof (.imp (.and φ ψ) (.and ψ φ)) :=
  tfAndI_under (.ax (.axAndER φ ψ)) (.ax (.axAndEL φ ψ))

/-- Size bound for `tfAndComm`. -/
theorem tfAndComm_size (φ ψ : BForm) :
    (tfAndComm φ ψ).treeSize ≤ 70 * φ.bSize + 70 * ψ.bSize + 100 := by
  dsimp only [tfAndComm]
  refine le_trans (tfAndI_under_size (.ax (.axAndER φ ψ)) (.ax (.axAndEL φ ψ))) ?_
  simp +arith only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]

/-- Depth bound for `tfAndComm`. -/
theorem tfAndComm_depth (φ ψ : BForm) :
    (tfAndComm φ ψ).treeMaxDepth ≤ max φ.bDepth ψ.bDepth + 6 :=
  have hφ : DB φ.bDepth 6 (max φ.bDepth ψ.bDepth + 6) := @db_m _ _ _ _ (le_max_left _ _) (le_refl _)
  have hψ : DB ψ.bDepth 6 (max φ.bDepth ψ.bDepth + 6) := @db_m _ _ _ _ (le_max_right _ _) (le_refl _)
  andI_under_d (d_axAndER hφ hψ) (d_axAndEL hφ hψ) (d_and hφ hψ) hψ hφ
private theorem andComm_d {φ ψ : BForm} {M : Nat}
    (h1 : φ.bDepth + 6 ≤ M) (h2 : ψ.bDepth + 6 ≤ M) : (tfAndComm φ ψ).treeMaxDepth ≤ M :=
  le_trans (tfAndComm_depth φ ψ) (max_add_le_of h1 h2)

attribute [irreducible] tfAndComm

/-- Conjunction rotation for binary-counter carry: `⊢ ((t ∧ r) ∧ x) → (r ∧ (t ∧ x))`. -/
def tfAndRotate (t r x : BForm) :
    TreeFregeProof (.imp (.and (.and t r) x) (.and r (.and t x))) :=
  let h_tr := TreeFregeProof.ax (.axAndEL (.and t r) x)
  let h_t := tfSyl h_tr (.ax (.axAndEL t r))
  let h_r := tfSyl h_tr (.ax (.axAndER t r))
  let h_x := TreeFregeProof.ax (.axAndER (.and t r) x)
  tfAndI_under h_r (tfAndI_under h_t h_x)

/-- Size bound for `tfAndRotate`. -/
theorem tfAndRotate_size (t r x : BForm) :
    (tfAndRotate t r x).treeSize ≤ 200 * (t.bSize + r.bSize + x.bSize) + 350 := by
  dsimp only [tfAndRotate]
  refine le_trans (andI_under_sz (tfSyl_size _ _)
    (andI_under_sz (tfSyl_size _ _) (le_refl _))) ?_
  simp +arith only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize, Nat.mul_add]

/-- Depth bound for `tfAndRotate`. -/
theorem tfAndRotate_depth (t r x : BForm) :
    (tfAndRotate t r x).treeMaxDepth ≤ max t.bDepth (max r.bDepth x.bDepth) + 8 :=
  elim0_3 _ fun _ ht hr hx =>
    have hEL := d_axAndEL (d_and ht hr) hx
    have ht' := syl_d hEL (d_axAndEL ht hr) (d_and (d_and ht hr) hx) (d_and ht hr) ht
    have hr' := syl_d hEL (d_axAndER ht hr) (d_and (d_and ht hr) hx) (d_and ht hr) hr
    have htx := andI_under_d ht' (d_axAndER (d_and ht hr) hx) (d_and (d_and ht hr) hx) ht hx
    andI_under_d hr' htx (d_and (d_and ht hr) hx) hr (d_and ht hx)

attribute [irreducible] tfAndRotate

/-- Curry: from `⊢ (φ ∧ ψ) → χ`, derive `⊢ φ → (ψ → χ)`. -/
def tfCurry {φ ψ χ : BForm} (π : TreeFregeProof (.imp (.and φ ψ) χ)) :
    TreeFregeProof (.imp φ (.imp ψ χ)) :=
  -- `φ → ((ψ → (φ ∧ ψ)) → (ψ → χ))` from `tfWeaken φ (tfWeaken ψ π)` composed with `axS ψ (φ ∧ ψ) χ`,
  -- then apply `tfMP_under` with `axAndI φ ψ : φ → (ψ → (φ ∧ ψ))`!
  let h1 : TreeFregeProof (.imp φ (.imp ψ (.and φ ψ))) := .ax (.axAndI φ ψ)
  let h2 : TreeFregeProof (.imp φ (.imp (.imp ψ (.and φ ψ)) (.imp ψ χ))) :=
    tfSyl (tfWeaken φ (tfWeaken ψ π)) (.ax (.axS ψ (.and φ ψ) χ))
  tfMP_under h2 h1

/-- Uncurry: from `⊢ φ → (ψ → χ)`, derive `⊢ (φ ∧ ψ) → χ`. -/
def tfUncurry {φ ψ χ : BForm} (π : TreeFregeProof (.imp φ (.imp ψ χ))) :
    TreeFregeProof (.imp (.and φ ψ) χ) :=
  tfMP_under (tfSyl (.ax (.axAndEL φ ψ)) π) (.ax (.axAndER φ ψ))

/-- Flip premises: from `⊢ φ → (ψ → χ)`, derive `⊢ ψ → (φ → χ)`. -/
def tfFlip {φ ψ χ : BForm} (π : TreeFregeProof (.imp φ (.imp ψ χ))) :
    TreeFregeProof (.imp ψ (.imp φ χ)) :=
  tfCurry (tfSyl (tfAndComm ψ φ) (tfUncurry π))

/-- Size bound for `tfUncurry`. -/
theorem tfUncurry_size {φ ψ χ : BForm} (π : TreeFregeProof (.imp φ (.imp ψ χ))) :
    (tfUncurry π).treeSize ≤ π.treeSize + 30 * (φ.bSize + ψ.bSize + χ.bSize) + 60 := by
  dsimp only [tfUncurry]
  refine le_trans (mp_under_sz (tfSyl_size _ _) (le_refl _)) ?_
  simp +arith only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize, Nat.mul_add]
private theorem uncurry_sz {φ ψ χ : BForm} {p : TreeFregeProof (.imp φ (.imp ψ χ))} {B : Nat}
    (hp : p.treeSize ≤ B) :
    (tfUncurry p).treeSize ≤ B + 30 * (φ.bSize + ψ.bSize + χ.bSize) + 60 :=
  le_trans (tfUncurry_size p) (add_le_add_right (add_le_add_right hp _) _)

/-- Depth bound for `tfUncurry`. -/
theorem tfUncurry_depth {φ ψ χ : BForm} (π : TreeFregeProof (.imp φ (.imp ψ χ))) :
    (tfUncurry π).treeMaxDepth ≤ max π.treeMaxDepth (max φ.bDepth (max ψ.bDepth χ.bDepth) + 4) :=
  elim3 _ fun _ hπ hφ hψ hχ => mp_under_d (syl_d (d_axAndEL hφ hψ) hπ
      (d_and hφ hψ) hφ (d_imp hψ hχ))
      (d_axAndER hφ hψ) (d_and hφ hψ) hψ hχ
private theorem uncurry_d {φ ψ χ : BForm} {p : TreeFregeProof (.imp φ (.imp ψ χ))} {M : Nat}
    (hp : p.treeMaxDepth ≤ M) (h1 : φ.bDepth + 4 ≤ M) (h2 : ψ.bDepth + 4 ≤ M)
    (h3 : χ.bDepth + 4 ≤ M) : (tfUncurry p).treeMaxDepth ≤ M :=
  le_trans (tfUncurry_depth p) (max_le_of hp (max_add_le_of h1 (max_add_le_of h2 h3)))

attribute [irreducible] tfUncurry

/-- Size bound for `tfCurry`. -/
theorem tfCurry_size {φ ψ χ : BForm} (π : TreeFregeProof (.imp (.and φ ψ) χ)) :
    (tfCurry π).treeSize ≤ π.treeSize + 80 * (φ.bSize + ψ.bSize + χ.bSize) + 120 := by
  dsimp only [tfCurry]
  refine le_trans (mp_under_sz (syl_sz (weaken_sz (weaken_sz (le_refl _))) (le_refl _))
    (le_refl _)) ?_
  simp +arith only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize, Nat.mul_add]
private theorem curry_sz {φ ψ χ : BForm} {p : TreeFregeProof (.imp (.and φ ψ) χ)} {B : Nat}
    (hp : p.treeSize ≤ B) :
    (tfCurry p).treeSize ≤ B + 80 * (φ.bSize + ψ.bSize + χ.bSize) + 120 :=
  le_trans (tfCurry_size p) (add_le_add_right (add_le_add_right hp _) _)

/-- Depth bound for `tfCurry`. -/
theorem tfCurry_depth {φ ψ χ : BForm} (π : TreeFregeProof (.imp (.and φ ψ) χ)) :
    (tfCurry π).treeMaxDepth ≤ max π.treeMaxDepth (max φ.bDepth (max ψ.bDepth χ.bDepth) + 7) :=
  elim3 _ fun _ hπ hφ hψ hχ =>
    have hw1 := weaken_d hπ hψ (d_imp (d_and hφ hψ) hχ)
    have hw2 := weaken_d hw1 hφ (d_imp hψ (d_imp (d_and hφ hψ) hχ))
    have hs := syl_d hw2 (d_axS hψ (d_and hφ hψ) hχ) hφ (d_imp hψ (d_imp (d_and hφ hψ) hχ))
      (d_imp (d_imp hψ (d_and hφ hψ)) (d_imp hψ hχ))
    mp_under_d hs (d_axAndI hφ hψ) hφ (d_imp hψ (d_and hφ hψ)) (d_imp hψ hχ)
private theorem curry_d {φ ψ χ : BForm} {p : TreeFregeProof (.imp (.and φ ψ) χ)} {M : Nat}
    (hp : p.treeMaxDepth ≤ M) (h1 : φ.bDepth + 7 ≤ M) (h2 : ψ.bDepth + 7 ≤ M)
    (h3 : χ.bDepth + 7 ≤ M) : (tfCurry p).treeMaxDepth ≤ M :=
  le_trans (tfCurry_depth p) (max_le_of hp (max_add_le_of h1 (max_add_le_of h2 h3)))

attribute [irreducible] tfCurry

/-- Size bound for `tfFlip`. -/
theorem tfFlip_size {φ ψ χ : BForm} (π : TreeFregeProof (.imp φ (.imp ψ χ))) :
    (tfFlip π).treeSize ≤ π.treeSize + 240 * (φ.bSize + ψ.bSize + χ.bSize) + 360 := by
  dsimp only [tfFlip]
  refine le_trans (curry_sz (syl_sz (tfAndComm_size ψ φ) (tfUncurry_size _))) ?_
  simp +arith only [BForm.bSize, Nat.mul_add]
private theorem flip_sz {φ ψ χ : BForm} {p : TreeFregeProof (.imp φ (.imp ψ χ))} {B : Nat}
    (hp : p.treeSize ≤ B) :
    (tfFlip p).treeSize ≤ B + 240 * (φ.bSize + ψ.bSize + χ.bSize) + 360 :=
  le_trans (tfFlip_size p) (add_le_add_right (add_le_add_right hp _) _)

/-- Depth bound for `tfFlip`. -/
theorem tfFlip_depth {φ ψ χ : BForm} (π : TreeFregeProof (.imp φ (.imp ψ χ))) :
    (tfFlip π).treeMaxDepth ≤ max π.treeMaxDepth (max φ.bDepth (max ψ.bDepth χ.bDepth) + 7) :=
  elim3 _ fun _ hπ hφ hψ hχ => curry_d (syl_d (andComm_d hψ hφ) (uncurry_d hπ hφ hψ hχ)
      (d_and hψ hφ) (d_and hφ hψ) hχ) hψ hφ hχ
private theorem flip_d {φ ψ χ : BForm} {p : TreeFregeProof (.imp φ (.imp ψ χ))} {M : Nat}
    (hp : p.treeMaxDepth ≤ M) (h1 : φ.bDepth + 7 ≤ M) (h2 : ψ.bDepth + 7 ≤ M)
    (h3 : χ.bDepth + 7 ≤ M) : (tfFlip p).treeMaxDepth ≤ M :=
  le_trans (tfFlip_depth p) (max_le_of hp (max_add_le_of h1 (max_add_le_of h2 h3)))

attribute [irreducible] tfFlip

/-- Contraposition: from `⊢ φ → ψ`, derive `⊢ ¬ψ → ¬φ`. -/
def tfContra {φ ψ : BForm} (π : TreeFregeProof (.imp φ ψ)) :
    TreeFregeProof (.imp (.neg ψ) (.neg φ)) :=
  let h1 : TreeFregeProof (.imp (.neg ψ) (.imp φ .bot)) :=
    tfFlip (tfSyl π (tfFlip (.ax (.axNegE ψ))))
  tfSyl h1 (.ax (.axNegI φ))

/-- Size bound for `tfContra`. -/
theorem tfContra_size {φ ψ : BForm} (π : TreeFregeProof (.imp φ ψ)) :
    (tfContra π).treeSize ≤ π.treeSize + 800 * (φ.bSize + ψ.bSize) + 1800 := by
  dsimp only [tfContra]
  refine le_trans (syl_sz (flip_sz (syl_sz (le_refl _) (flip_sz (le_refl _)))) (le_refl _)) ?_
  simp +arith only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize, Nat.mul_add]
private theorem contra_sz {φ ψ : BForm} {p : TreeFregeProof (.imp φ ψ)} {B : Nat}
    (hp : p.treeSize ≤ B) : (tfContra p).treeSize ≤ B + 800 * (φ.bSize + ψ.bSize) + 1800 :=
  le_trans (tfContra_size p) (add_le_add_right (add_le_add_right hp _) _)

/-- Depth bound for `tfContra`. -/
theorem tfContra_depth {φ ψ : BForm} (π : TreeFregeProof (.imp φ ψ)) :
    (tfContra π).treeMaxDepth ≤ max π.treeMaxDepth (max φ.bDepth ψ.bDepth + 10) :=
  elim2 _ fun _ hπ hφ hψ =>
    have hf1 := flip_d (d_axNegE hψ) (d_neg hψ) hψ (d_bot_k hψ)
    have hs1 := syl_d hπ hf1 hφ hψ (d_imp (d_neg hψ) (d_bot_k hψ))
    have hf2 := flip_d hs1 hφ (d_neg hψ) (d_bot_k hψ)
    syl_d hf2 (by exact d_imp (k := 0) (d_imp hφ (d_bot_k hφ)) (d_neg hφ))
      (d_neg hψ) (d_imp hφ (d_bot_k hφ)) (d_neg hφ)
private theorem contra_d {φ ψ : BForm} {p : TreeFregeProof (.imp φ ψ)} {M : Nat}
    (hp : p.treeMaxDepth ≤ M) (h1 : φ.bDepth + 10 ≤ M) (h2 : ψ.bDepth + 10 ≤ M) :
    (tfContra p).treeMaxDepth ≤ M :=
  le_trans (tfContra_depth p) (max_le_of hp (max_add_le_of h1 h2))

attribute [irreducible] tfContra

/-- Classical proof by cases: from `⊢ φ → ψ` and `⊢ ¬φ → ψ`, derive `⊢ ψ`. -/
def tfCaseSplit {φ ψ : BForm}
    (π₁ : TreeFregeProof (.imp φ ψ))
    (π₂ : TreeFregeProof (.imp (.neg φ) ψ)) : TreeFregeProof ψ :=
  let h1 : TreeFregeProof (.imp (.neg ψ) (.neg φ)) := tfContra π₁
  let h2 : TreeFregeProof (.imp (.neg ψ) ψ) := tfSyl h1 π₂
  let h3 : TreeFregeProof (.imp (.neg ψ) .bot) := tfMP_under (.ax (.axNegE ψ)) h2
  let h4 : TreeFregeProof (.neg (.neg ψ)) := .mp (.ax (.axNegI (.neg ψ))) h3
  .mp (.ax (.axDNE ψ)) h4

/-- Size bound for `tfCaseSplit`. -/
theorem tfCaseSplit_size {φ ψ : BForm}
    (π₁ : TreeFregeProof (.imp φ ψ))
    (π₂ : TreeFregeProof (.imp (.neg φ) ψ)) :
    (tfCaseSplit π₁ π₂).treeSize ≤ π₁.treeSize + π₂.treeSize + 900 * (φ.bSize + ψ.bSize) + 2000 := by
  dsimp only [tfCaseSplit, TreeFregeProof.treeSize]
  refine le_trans (add_le_add_left (add_le_add_left
    (mp_under_sz (le_refl _) (syl_sz (tfContra_size _) (le_refl _))) _) _) ?_
  simp +arith only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize, Nat.mul_add]

/-- Depth bound for `tfCaseSplit`. -/
theorem tfCaseSplit_depth {φ ψ : BForm}
    (π₁ : TreeFregeProof (.imp φ ψ))
    (π₂ : TreeFregeProof (.imp (.neg φ) ψ)) :
    (tfCaseSplit π₁ π₂).treeMaxDepth ≤
      max (max π₁.treeMaxDepth π₂.treeMaxDepth) (max φ.bDepth ψ.bDepth + 10) :=
  elim2_2 _ fun _ hp1 hp2 hφ hψ =>
    have h1 := contra_d hp1 hφ hψ
    have h2 := syl_d h1 hp2 (d_neg hψ) (d_neg hφ) hψ
    have h3 := mp_under_d (d_axNegE hψ) h2 (d_neg hψ) hψ (d_bot_k hψ)
    have h4 := d_mp (d_neg (k := 0) (d_neg hψ))
      (by exact d_imp (k := 0) (d_imp (d_neg hψ) (d_bot_k (d_neg hψ))) (d_neg (d_neg hψ))) h3
    d_mp (hψ (j := 0)) (d_imp (k := 0) (d_neg (d_neg hψ)) hψ) h4

attribute [irreducible] tfCaseSplit

/-- Explosion from `φ` and `¬φ`: `⊢ ¬φ → (φ → ψ)`. -/
def tfNegExFalso (φ ψ : BForm) : TreeFregeProof (.imp (.neg φ) (.imp φ ψ)) :=
  tfCurry (tfSyl (tfUncurry (.ax (.axNegE φ))) (.ax (.axBotE ψ)))

/-- Size bound for `tfNegExFalso`. -/
theorem tfNegExFalso_size (φ ψ : BForm) :
    (tfNegExFalso φ ψ).treeSize ≤ 250 * (φ.bSize + ψ.bSize) + 450 := by
  dsimp only [tfNegExFalso]
  refine le_trans (curry_sz (syl_sz (tfUncurry_size _) (le_refl _))) ?_
  simp +arith only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize, Nat.mul_add]

/-- Depth bound for `tfNegExFalso`. -/
theorem tfNegExFalso_depth (φ ψ : BForm) :
    (tfNegExFalso φ ψ).treeMaxDepth ≤ max φ.bDepth ψ.bDepth + 9 :=
  have hφ : DB φ.bDepth 9 (max φ.bDepth ψ.bDepth + 9) := @db_m _ _ _ _ (le_max_left _ _) (le_refl _)
  have hψ : DB ψ.bDepth 9 (max φ.bDepth ψ.bDepth + 9) := @db_m _ _ _ _ (le_max_right _ _) (le_refl _)
  have hu := uncurry_d (d_axNegE hφ) (d_neg hφ) hφ (d_bot_k hφ)
  have hs := syl_d hu (show (TreeFregeProof.ax (.axBotE ψ)).treeMaxDepth ≤ _ from
      d_imp (k := 0) (d_bot_k hψ) hψ) (d_and (d_neg hφ) hφ) (d_bot_k hφ) hψ
  curry_d hs (d_neg hφ) hφ hψ
private theorem negExFalso_d {φ ψ : BForm} {M : Nat}
    (h1 : φ.bDepth + 9 ≤ M) (h2 : ψ.bDepth + 9 ≤ M) : (tfNegExFalso φ ψ).treeMaxDepth ≤ M :=
  le_trans (tfNegExFalso_depth φ ψ) (max_add_le_of h1 h2)

attribute [irreducible] tfNegExFalso

/-- Disjunction elimination applied to two implications: from `⊢ φ → χ` and `⊢ ψ → χ`, derive
`⊢ (φ ∨ ψ) → χ`. -/
def tfOrE {φ ψ χ : BForm}
    (π₁ : TreeFregeProof (.imp φ χ))
    (π₂ : TreeFregeProof (.imp ψ χ)) : TreeFregeProof (.imp (.or φ ψ) χ) :=
  .mp (.mp (.ax (.axOrE φ ψ χ)) π₁) π₂

/-- Size bound for `tfOrE`. -/
theorem tfOrE_size {φ ψ χ : BForm}
    (π₁ : TreeFregeProof (.imp φ χ))
    (π₂ : TreeFregeProof (.imp ψ χ)) :
    (tfOrE π₁ π₂).treeSize ≤ π₁.treeSize + π₂.treeSize + 6 * φ.bSize + 6 * ψ.bSize + 8 * χ.bSize + 15 := by
  dsimp only [tfOrE, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; simp +arith only
private theorem orE_sz {φ ψ χ : BForm} {p₁ : TreeFregeProof (.imp φ χ)}
    {p₂ : TreeFregeProof (.imp ψ χ)} {A B : Nat} (h1 : p₁.treeSize ≤ A) (h2 : p₂.treeSize ≤ B) :
    (tfOrE p₁ p₂).treeSize ≤ A + B + 6 * φ.bSize + 6 * ψ.bSize + 8 * χ.bSize + 15 :=
  le_trans (tfOrE_size p₁ p₂) (add_le_add_right (add_le_add_right
    (add_le_add_right (add_le_add_right (add_le_add h1 h2) _) _) _) _)

/-- Depth bound for `tfOrE`. -/
theorem tfOrE_depth {φ ψ χ : BForm}
    (π₁ : TreeFregeProof (.imp φ χ))
    (π₂ : TreeFregeProof (.imp ψ χ)) :
    (tfOrE π₁ π₂).treeMaxDepth ≤
      max (max π₁.treeMaxDepth π₂.treeMaxDepth) (max φ.bDepth (max ψ.bDepth χ.bDepth) + 4) :=
  elim2_3 _ fun _ hp1 hp2 hφ hψ hχ => d_mp (d_imp0 (d_or hφ hψ) hχ)
      (d_mp (d_imp0 (d_imp hψ hχ) (d_imp (d_or hφ hψ) hχ))
        (d_imp (k := 0) (d_imp hφ hχ) (d_imp (d_imp hψ hχ) (d_imp (d_or hφ hψ) hχ))) hp1) hp2
private theorem orE_d {φ ψ χ : BForm}
    {p₁ : TreeFregeProof (.imp φ χ)} {p₂ : TreeFregeProof (.imp ψ χ)} {M : Nat}
    (hp1 : p₁.treeMaxDepth ≤ M) (hp2 : p₂.treeMaxDepth ≤ M)
    (h1 : φ.bDepth + 4 ≤ M) (h2 : ψ.bDepth + 4 ≤ M) (h3 : χ.bDepth + 4 ≤ M) :
    (tfOrE p₁ p₂).treeMaxDepth ≤ M :=
  le_trans (tfOrE_depth p₁ p₂) (max_le_of (max_le_of hp1 hp2) (max_add_le_of h1 (max_add_le_of h2 h3)))

attribute [irreducible] tfOrE

/-- Biconditional introduction: from `⊢ φ → ψ` and `⊢ ψ → φ`, derive `⊢ φ ↔ ψ`. -/
def tfIffIntro {φ ψ : BForm}
    (π₁ : TreeFregeProof (.imp φ ψ))
    (π₂ : TreeFregeProof (.imp ψ φ)) : TreeFregeProof (φ.iff ψ) :=
  tfAndI π₁ π₂

/-- Biconditional forward elimination: from `⊢ φ ↔ ψ`, derive `⊢ φ → ψ`. -/
def tfIffMP {φ ψ : BForm} (π : TreeFregeProof (φ.iff ψ)) : TreeFregeProof (.imp φ ψ) :=
  .mp (.ax (.axAndEL (.imp φ ψ) (.imp ψ φ))) π

/-- Biconditional backward elimination: from `⊢ φ ↔ ψ`, derive `⊢ ψ → φ`. -/
def tfIffMPR {φ ψ : BForm} (π : TreeFregeProof (φ.iff ψ)) : TreeFregeProof (.imp ψ φ) :=
  .mp (.ax (.axAndER (.imp φ ψ) (.imp ψ φ))) π

/-- Reflexivity of biconditional: `⊢ φ ↔ φ`. -/
def tfIffRefl (φ : BForm) : TreeFregeProof (φ.iff φ) :=
  tfIffIntro (tfId φ) (tfId φ)

/-- Symmetry of biconditional: from `⊢ φ ↔ ψ`, derive `⊢ ψ ↔ φ`. -/
def tfIffSymm {φ ψ : BForm} (π : TreeFregeProof (φ.iff ψ)) : TreeFregeProof (ψ.iff φ) :=
  .mp (tfAndComm (.imp φ ψ) (.imp ψ φ)) π

/-- Transitivity of biconditional: from `⊢ φ ↔ ψ` and `⊢ ψ ↔ χ`, derive `⊢ φ ↔ χ`. -/
def tfIffTrans {φ ψ χ : BForm}
    (π₁ : TreeFregeProof (φ.iff ψ))
    (π₂ : TreeFregeProof (ψ.iff χ)) : TreeFregeProof (φ.iff χ) :=
  tfIffIntro (tfSyl (tfIffMP π₁) (tfIffMP π₂)) (tfSyl (tfIffMPR π₂) (tfIffMPR π₁))

/-- Size bound for `tfIffIntro`. -/
theorem tfIffIntro_size {φ ψ : BForm}
    (π₁ : TreeFregeProof (.imp φ ψ)) (π₂ : TreeFregeProof (.imp ψ φ)) :
    (tfIffIntro π₁ π₂).treeSize ≤ π₁.treeSize + π₂.treeSize + 9 * (φ.bSize + ψ.bSize) + 15 := by
  dsimp only [tfIffIntro, BForm.iff]
  refine le_trans (tfAndI_size π₁ π₂) ?_; simp +arith only [BForm.bSize, Nat.mul_add]
private theorem iffIntro_sz {φ ψ : BForm} {p₁ : TreeFregeProof (.imp φ ψ)}
    {p₂ : TreeFregeProof (.imp ψ φ)} {A B : Nat} (h1 : p₁.treeSize ≤ A) (h2 : p₂.treeSize ≤ B) :
    (tfIffIntro p₁ p₂).treeSize ≤ A + B + 9 * (φ.bSize + ψ.bSize) + 15 :=
  le_trans (tfIffIntro_size p₁ p₂) (add_le_add_right (add_le_add_right (add_le_add h1 h2) _) _)

/-- Depth bound for `tfIffIntro`. -/
theorem tfIffIntro_depth {φ ψ : BForm}
    (π₁ : TreeFregeProof (.imp φ ψ)) (π₂ : TreeFregeProof (.imp ψ φ)) :
    (tfIffIntro π₁ π₂).treeMaxDepth ≤
      max (max π₁.treeMaxDepth π₂.treeMaxDepth) (max φ.bDepth ψ.bDepth + 4) :=
  elim2_2 _ fun _ hp1 hp2 hφ hψ => le_trans (tfAndI_depth π₁ π₂)
      (max_le_of (max_le_of hp1 hp2) (max_add_le_of (d_imp hφ hψ) (d_imp hψ hφ)))
private theorem iffIntro_d {φ ψ : BForm}
    {p₁ : TreeFregeProof (.imp φ ψ)} {p₂ : TreeFregeProof (.imp ψ φ)} {M : Nat}
    (hp1 : p₁.treeMaxDepth ≤ M) (hp2 : p₂.treeMaxDepth ≤ M)
    (h1 : φ.bDepth + 4 ≤ M) (h2 : ψ.bDepth + 4 ≤ M) : (tfIffIntro p₁ p₂).treeMaxDepth ≤ M :=
  le_trans (tfIffIntro_depth p₁ p₂) (max_le_of (max_le_of hp1 hp2) (max_add_le_of h1 h2))

/-- Size bound for `tfIffMP`. -/
theorem tfIffMP_size {φ ψ : BForm} (π : TreeFregeProof (φ.iff ψ)) :
    (tfIffMP π).treeSize ≤ π.treeSize + 4 * (φ.bSize + ψ.bSize) + 6 := by
  dsimp only [tfIffMP, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.iff, BForm.bSize]
  simp +arith only [Nat.mul_add]

/-- Depth bound for `tfIffMP`. -/
theorem tfIffMP_depth {φ ψ : BForm} (π : TreeFregeProof (φ.iff ψ)) :
    (tfIffMP π).treeMaxDepth ≤ max π.treeMaxDepth (max φ.bDepth ψ.bDepth + 3) :=
  elim2 _ fun _ hπ hφ hψ => d_mp (d_imp0 hφ hψ)
      (d_axAndEL (d_imp hφ hψ) (d_imp hψ hφ)) hπ
private theorem iffMP_d {φ ψ : BForm} {p : TreeFregeProof (φ.iff ψ)} {M : Nat}
    (hp : p.treeMaxDepth ≤ M) (h1 : φ.bDepth + 3 ≤ M) (h2 : ψ.bDepth + 3 ≤ M) :
    (tfIffMP p).treeMaxDepth ≤ M :=
  le_trans (tfIffMP_depth p) (max_le_of hp (max_add_le_of h1 h2))

/-- Size bound for `tfIffMPR`. -/
theorem tfIffMPR_size {φ ψ : BForm} (π : TreeFregeProof (φ.iff ψ)) :
    (tfIffMPR π).treeSize ≤ π.treeSize + 4 * (φ.bSize + ψ.bSize) + 6 := by
  dsimp only [tfIffMPR, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.iff, BForm.bSize]
  simp +arith only [Nat.mul_add]

/-- Depth bound for `tfIffMPR`. -/
theorem tfIffMPR_depth {φ ψ : BForm} (π : TreeFregeProof (φ.iff ψ)) :
    (tfIffMPR π).treeMaxDepth ≤ max π.treeMaxDepth (max φ.bDepth ψ.bDepth + 3) :=
  elim2 _ fun _ hπ hφ hψ => d_mp (d_imp0 hψ hφ)
      (d_axAndER (d_imp hφ hψ) (d_imp hψ hφ)) hπ
private theorem iffMPR_d {φ ψ : BForm} {p : TreeFregeProof (φ.iff ψ)} {M : Nat}
    (hp : p.treeMaxDepth ≤ M) (h1 : φ.bDepth + 3 ≤ M) (h2 : ψ.bDepth + 3 ≤ M) :
    (tfIffMPR p).treeMaxDepth ≤ M :=
  le_trans (tfIffMPR_depth p) (max_le_of hp (max_add_le_of h1 h2))

/-- Size bound for `tfIffRefl`. -/
theorem tfIffRefl_size (φ : BForm) : (tfIffRefl φ).treeSize ≤ 70 * φ.bSize + 60 := by
  dsimp only [tfIffRefl]
  refine le_trans (iffIntro_sz (tfId_size φ) (tfId_size φ)) ?_; simp +arith only [Nat.mul_add]

/-- Depth bound for `tfIffRefl`. -/
theorem tfIffRefl_depth (φ : BForm) : (tfIffRefl φ).treeMaxDepth ≤ φ.bDepth + 4 :=
  iffIntro_d (tfId_depth φ) (tfId_depth φ) (le_refl _) (le_refl _)

/-- Size bound for `tfIffSymm`. -/
theorem tfIffSymm_size {φ ψ : BForm} (π : TreeFregeProof (φ.iff ψ)) :
    (tfIffSymm π).treeSize ≤ π.treeSize + 160 * (φ.bSize + ψ.bSize) + 260 := by
  dsimp only [tfIffSymm, TreeFregeProof.treeSize]
  refine le_trans (add_le_add_right (add_le_add_left (tfAndComm_size (.imp φ ψ) (.imp ψ φ)) _) _) ?_
  dsimp only [BForm.iff, BForm.bSize]; simp +arith only [Nat.mul_add]

/-- Depth bound for `tfIffSymm`. -/
theorem tfIffSymm_depth {φ ψ : BForm} (π : TreeFregeProof (φ.iff ψ)) :
    (tfIffSymm π).treeMaxDepth ≤ max π.treeMaxDepth (max φ.bDepth ψ.bDepth + 7) :=
  elim2 _ fun _ hπ hφ hψ => d_mp (d_and (k := 0) (d_imp hψ hφ) (d_imp hφ hψ))
      (andComm_d (d_imp hφ hψ) (d_imp hψ hφ)) hπ

/-- Size bound for `tfIffTrans`. -/
theorem tfIffTrans_size {φ ψ χ : BForm}
    (π₁ : TreeFregeProof (φ.iff ψ)) (π₂ : TreeFregeProof (ψ.iff χ)) :
    (tfIffTrans π₁ π₂).treeSize ≤
      2 * π₁.treeSize + 2 * π₂.treeSize + 50 * (φ.bSize + ψ.bSize + χ.bSize) + 80 := by
  dsimp only [tfIffTrans]
  refine le_trans (iffIntro_sz (syl_sz (tfIffMP_size _) (tfIffMP_size _))
    (syl_sz (tfIffMPR_size _) (tfIffMPR_size _))) ?_
  simp +arith only [Nat.mul_add]

/-- Depth bound for `tfIffTrans`. -/
theorem tfIffTrans_depth {φ ψ χ : BForm}
    (π₁ : TreeFregeProof (φ.iff ψ)) (π₂ : TreeFregeProof (ψ.iff χ)) :
    (tfIffTrans π₁ π₂).treeMaxDepth ≤
      max (max π₁.treeMaxDepth π₂.treeMaxDepth) (max φ.bDepth (max ψ.bDepth χ.bDepth) + 4) :=
  elim2_3 _ fun _ hp1 hp2 hφ hψ hχ => iffIntro_d
      (syl_d (iffMP_d hp1 hφ hψ) (iffMP_d hp2 hψ hχ) hφ hψ hχ)
      (syl_d (iffMPR_d hp2 hψ hχ) (iffMPR_d hp1 hφ hψ) hχ hψ hφ)
      hφ hχ

attribute [irreducible] tfIffIntro tfIffMP tfIffMPR tfIffRefl tfIffSymm tfIffTrans

/-- Helper: congruence for negation under `↔`. -/
def tfCongNeg {φ₁ φ₂ : BForm} (π : TreeFregeProof (φ₁.iff φ₂)) :
    TreeFregeProof (BForm.iff (.neg φ₁) (.neg φ₂)) :=
  tfIffIntro (tfContra (tfIffMPR π)) (tfContra (tfIffMP π))

/-- Size bound for `tfCongNeg`. -/
theorem tfCongNeg_size {φ₁ φ₂ : BForm} (π : TreeFregeProof (φ₁.iff φ₂)) :
    (tfCongNeg π).treeSize ≤ 2 * π.treeSize + 1700 * (φ₁.bSize + φ₂.bSize) + 3800 := by
  dsimp only [tfCongNeg]
  refine le_trans (iffIntro_sz (contra_sz (tfIffMPR_size _)) (contra_sz (tfIffMP_size _))) ?_
  simp +arith only [BForm.bSize, Nat.mul_add]

/-- Depth bound for `tfCongNeg`. -/
theorem tfCongNeg_depth {φ₁ φ₂ : BForm} (π : TreeFregeProof (φ₁.iff φ₂)) :
    (tfCongNeg π).treeMaxDepth ≤ max π.treeMaxDepth (max φ₁.bDepth φ₂.bDepth + 10) :=
  elim2 _ fun _ hπ h1 h2 => iffIntro_d (contra_d (iffMPR_d hπ h1 h2) h2 h1)
      (contra_d (iffMP_d hπ h1 h2) h1 h2) (d_neg h1) (d_neg h2)

attribute [irreducible] tfCongNeg

/-- Monotonicity of conjunction from component implications. -/
def tfAndMono {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (.imp a₁ a₂))
    (πb : TreeFregeProof (.imp b₁ b₂)) :
    TreeFregeProof (.imp (.and a₁ b₁) (.and a₂ b₂)) :=
  tfAndI_under (tfSyl (.ax (.axAndEL a₁ b₁)) πa) (tfSyl (.ax (.axAndER a₁ b₁)) πb)

/-- Congruence for conjunction under `↔`. -/
def tfCongAnd {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (a₁.iff a₂))
    (πb : TreeFregeProof (b₁.iff b₂)) :
    TreeFregeProof (BForm.iff (.and a₁ b₁) (.and a₂ b₂)) :=
  tfIffIntro (tfAndMono (tfIffMP πa) (tfIffMP πb)) (tfAndMono (tfIffMPR πa) (tfIffMPR πb))

/-- Monotonicity of disjunction from component implications. -/
def tfOrMono {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (.imp a₁ a₂))
    (πb : TreeFregeProof (.imp b₁ b₂)) :
    TreeFregeProof (.imp (.or a₁ b₁) (.or a₂ b₂)) :=
  tfOrE (tfSyl πa (.ax (.axOrIL a₂ b₂))) (tfSyl πb (.ax (.axOrIR a₂ b₂)))

/-- Congruence for disjunction under `↔`. -/
def tfCongOr {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (a₁.iff a₂))
    (πb : TreeFregeProof (b₁.iff b₂)) :
    TreeFregeProof (BForm.iff (.or a₁ b₁) (.or a₂ b₂)) :=
  tfIffIntro (tfOrMono (tfIffMP πa) (tfIffMP πb)) (tfOrMono (tfIffMPR πa) (tfIffMPR πb))

/-- Monotonicity of implication: from `⊢ a₂ → a₁` and `⊢ b₁ → b₂`, derive
`⊢ (a₁ → b₁) → (a₂ → b₂)`. -/
def tfImpMono {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (.imp a₂ a₁))
    (πb : TreeFregeProof (.imp b₁ b₂)) :
    TreeFregeProof (.imp (.imp a₁ b₁) (.imp a₂ b₂)) :=
  -- `((a₁ → b₁) ∧ a₂) → b₂` via `AndEL` + `AndER` + `πa` + `πb`, then curry!
  let h1 : TreeFregeProof (.imp (.and (.imp a₁ b₁) a₂) (.imp a₁ b₁)) := .ax (.axAndEL _ _)
  let h2 : TreeFregeProof (.imp (.and (.imp a₁ b₁) a₂) a₁) :=
    tfSyl (.ax (.axAndER _ _)) πa
  tfCurry (tfSyl (tfMP_under h1 h2) πb)

/-- Congruence for implication under `↔`. -/
def tfCongImp {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (a₁.iff a₂))
    (πb : TreeFregeProof (b₁.iff b₂)) :
    TreeFregeProof (BForm.iff (.imp a₁ b₁) (.imp a₂ b₂)) :=
  tfIffIntro (tfImpMono (tfIffMPR πa) (tfIffMP πb)) (tfImpMono (tfIffMP πa) (tfIffMPR πb))

/-- Depth bound for `tfAndMono`. -/
theorem tfAndMono_depth {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (.imp a₁ a₂)) (πb : TreeFregeProof (.imp b₁ b₂)) :
    (tfAndMono πa πb).treeMaxDepth ≤ max (max πa.treeMaxDepth πb.treeMaxDepth)
        (max (max a₁.bDepth a₂.bDepth) (max b₁.bDepth b₂.bDepth) + 6) :=
  elim2_4 _ fun _ hpa hpb ha1 ha2 hb1 hb2 => andI_under_d
      (syl_d (d_axAndEL ha1 hb1) hpa (d_and ha1 hb1) ha1 ha2)
      (syl_d (d_axAndER ha1 hb1) hpb (d_and ha1 hb1) hb1 hb2)
      (d_and ha1 hb1) ha2 hb2

/-- Depth bound for `tfCongAnd`. -/
theorem tfCongAnd_depth {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (a₁.iff a₂)) (πb : TreeFregeProof (b₁.iff b₂)) :
    (tfCongAnd πa πb).treeMaxDepth ≤ max (max πa.treeMaxDepth πb.treeMaxDepth)
        (max (max a₁.bDepth a₂.bDepth) (max b₁.bDepth b₂.bDepth) + 6) :=
  elim2_4 _ fun _ hpa hpb ha1 ha2 hb1 hb2 => iffIntro_d
      (le_trans (tfAndMono_depth _ _) (max_le_of (max_le_of (iffMP_d hpa ha1 ha2)
        (iffMP_d hpb hb1 hb2)) (max_add_le_of (max_add_le_of ha1 ha2) (max_add_le_of hb1 hb2))))
      (le_trans (tfAndMono_depth _ _) (max_le_of (max_le_of (iffMPR_d hpa ha1 ha2)
        (iffMPR_d hpb hb1 hb2)) (max_add_le_of (max_add_le_of ha2 ha1) (max_add_le_of hb2 hb1))))
      (d_and ha1 hb1) (d_and ha2 hb2)

/-- Depth bound for `tfOrMono`. -/
theorem tfOrMono_depth {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (.imp a₁ a₂)) (πb : TreeFregeProof (.imp b₁ b₂)) :
    (tfOrMono πa πb).treeMaxDepth ≤ max (max πa.treeMaxDepth πb.treeMaxDepth)
        (max (max a₁.bDepth a₂.bDepth) (max b₁.bDepth b₂.bDepth) + 5) :=
  elim2_4 _ fun _ hpa hpb ha1 ha2 hb1 hb2 => orE_d
      (syl_d hpa (d_imp (k := 0) ha2 (d_or ha2 hb2)) ha1 ha2 (d_or ha2 hb2))
      (syl_d hpb (d_imp (k := 0) hb2 (d_or ha2 hb2)) hb1 hb2 (d_or ha2 hb2))
      ha1 hb1 (d_or ha2 hb2)

/-- Depth bound for `tfCongOr`. -/
theorem tfCongOr_depth {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (a₁.iff a₂)) (πb : TreeFregeProof (b₁.iff b₂)) :
    (tfCongOr πa πb).treeMaxDepth ≤ max (max πa.treeMaxDepth πb.treeMaxDepth)
        (max (max a₁.bDepth a₂.bDepth) (max b₁.bDepth b₂.bDepth) + 6) :=
  elim2_4 _ fun _ hpa hpb ha1 ha2 hb1 hb2 => iffIntro_d
      (le_trans (tfOrMono_depth _ _) (max_le_of (max_le_of (iffMP_d hpa ha1 ha2)
        (iffMP_d hpb hb1 hb2)) (max_add_le_of (max_add_le_of ha1 ha2) (max_add_le_of hb1 hb2))))
      (le_trans (tfOrMono_depth _ _) (max_le_of (max_le_of (iffMPR_d hpa ha1 ha2)
        (iffMPR_d hpb hb1 hb2)) (max_add_le_of (max_add_le_of ha2 ha1) (max_add_le_of hb2 hb1))))
      (d_or ha1 hb1) (d_or ha2 hb2)

/-- Depth bound for `tfImpMono`. -/
theorem tfImpMono_depth {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (.imp a₂ a₁)) (πb : TreeFregeProof (.imp b₁ b₂)) :
    (tfImpMono πa πb).treeMaxDepth ≤ max (max πa.treeMaxDepth πb.treeMaxDepth)
        (max (max a₁.bDepth a₂.bDepth) (max b₁.bDepth b₂.bDepth) + 8) :=
  elim2_4 _ fun _ hpa hpb ha1 ha2 hb1 hb2 =>
    have hs1 := syl_d (d_axAndER (d_imp ha1 hb1) ha2) hpa (d_and (d_imp ha1 hb1) ha2) ha2 ha1
    have hm1 := mp_under_d (d_axAndEL (d_imp ha1 hb1) ha2) hs1 (d_and (d_imp ha1 hb1) ha2) ha1 hb1
    have hs2 := syl_d hm1 hpb (d_and (d_imp ha1 hb1) ha2) hb1 hb2
    curry_d hs2 (d_imp ha1 hb1) ha2 hb2

/-- Depth bound for `tfCongImp`. -/
theorem tfCongImp_depth {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (a₁.iff a₂)) (πb : TreeFregeProof (b₁.iff b₂)) :
    (tfCongImp πa πb).treeMaxDepth ≤ max (max πa.treeMaxDepth πb.treeMaxDepth)
        (max (max a₁.bDepth a₂.bDepth) (max b₁.bDepth b₂.bDepth) + 8) :=
  elim2_4 _ fun _ hpa hpb ha1 ha2 hb1 hb2 => iffIntro_d
      (le_trans (tfImpMono_depth _ _) (max_le_of (max_le_of (iffMPR_d hpa ha1 ha2)
        (iffMP_d hpb hb1 hb2)) (max_add_le_of (max_add_le_of ha1 ha2) (max_add_le_of hb1 hb2))))
      (le_trans (tfImpMono_depth _ _) (max_le_of (max_le_of (iffMP_d hpa ha1 ha2)
        (iffMPR_d hpb hb1 hb2)) (max_add_le_of (max_add_le_of ha2 ha1) (max_add_le_of hb2 hb1))))
      (d_imp ha1 hb1) (d_imp ha2 hb2)

/-- Size bound for `tfAndMono`. -/
theorem tfAndMono_size {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (.imp a₁ a₂)) (πb : TreeFregeProof (.imp b₁ b₂)) :
    (tfAndMono πa πb).treeSize ≤
      πa.treeSize + πb.treeSize + 90 * (a₁.bSize + a₂.bSize + b₁.bSize + b₂.bSize) + 140 := by
  dsimp only [tfAndMono]
  refine le_trans (andI_under_sz (tfSyl_size _ _)
    (tfSyl_size _ _)) ?_
  simp +arith only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize, Nat.mul_add]

/-- Size bound for `tfCongAnd`. -/
theorem tfCongAnd_size {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (a₁.iff a₂)) (πb : TreeFregeProof (b₁.iff b₂)) :
    (tfCongAnd πa πb).treeSize ≤ 2 * πa.treeSize + 2 * πb.treeSize +
        250 * (a₁.bSize + a₂.bSize + b₁.bSize + b₂.bSize) + 400 := by
  dsimp only [tfCongAnd]
  refine le_trans (iffIntro_sz (le_trans (tfAndMono_size _ _) (add_le_add_right (add_le_add_right
      (add_le_add (tfIffMP_size _) (tfIffMP_size _)) _) _))
    (le_trans (tfAndMono_size _ _) (add_le_add_right (add_le_add_right
      (add_le_add (tfIffMPR_size _) (tfIffMPR_size _)) _) _))) ?_
  simp +arith only [BForm.bSize, Nat.mul_add]

/-- Size bound for `tfOrMono`. -/
theorem tfOrMono_size {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (.imp a₁ a₂)) (πb : TreeFregeProof (.imp b₁ b₂)) :
    (tfOrMono πa πb).treeSize ≤
      πa.treeSize + πb.treeSize + 90 * (a₁.bSize + a₂.bSize + b₁.bSize + b₂.bSize) + 140 := by
  dsimp only [tfOrMono]
  refine le_trans (orE_sz (tfSyl_size _ _) (tfSyl_size _ _)) ?_
  simp +arith only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize, Nat.mul_add]

/-- Size bound for `tfCongOr`. -/
theorem tfCongOr_size {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (a₁.iff a₂)) (πb : TreeFregeProof (b₁.iff b₂)) :
    (tfCongOr πa πb).treeSize ≤ 2 * πa.treeSize + 2 * πb.treeSize +
        250 * (a₁.bSize + a₂.bSize + b₁.bSize + b₂.bSize) + 400 := by
  dsimp only [tfCongOr]
  refine le_trans (iffIntro_sz (le_trans (tfOrMono_size _ _) (add_le_add_right (add_le_add_right
      (add_le_add (tfIffMP_size _) (tfIffMP_size _)) _) _))
    (le_trans (tfOrMono_size _ _) (add_le_add_right (add_le_add_right
      (add_le_add (tfIffMPR_size _) (tfIffMPR_size _)) _) _))) ?_
  simp +arith only [BForm.bSize, Nat.mul_add]

/-- Size bound for `tfImpMono`. -/
theorem tfImpMono_size {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (.imp a₂ a₁)) (πb : TreeFregeProof (.imp b₁ b₂)) :
    (tfImpMono πa πb).treeSize ≤
      πa.treeSize + πb.treeSize + 220 * (a₁.bSize + a₂.bSize + b₁.bSize + b₂.bSize) + 340 := by
  dsimp only [tfImpMono]
  refine le_trans (curry_sz (syl_sz (mp_under_sz (le_refl _)
    (tfSyl_size _ _)) (le_refl _))) ?_
  simp +arith only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize, Nat.mul_add]

/-- Size bound for `tfCongImp`. -/
theorem tfCongImp_size {a₁ a₂ b₁ b₂ : BForm}
    (πa : TreeFregeProof (a₁.iff a₂)) (πb : TreeFregeProof (b₁.iff b₂)) :
    (tfCongImp πa πb).treeSize ≤ 2 * πa.treeSize + 2 * πb.treeSize +
        500 * (a₁.bSize + a₂.bSize + b₁.bSize + b₂.bSize) + 800 := by
  dsimp only [tfCongImp]
  refine le_trans (iffIntro_sz (le_trans (tfImpMono_size _ _) (add_le_add_right (add_le_add_right
      (add_le_add (tfIffMPR_size _) (tfIffMP_size _)) _) _))
    (le_trans (tfImpMono_size _ _) (add_le_add_right (add_le_add_right
      (add_le_add (tfIffMP_size _) (tfIffMPR_size _)) _) _))) ?_
  simp +arith only [BForm.bSize, Nat.mul_add]

attribute [irreducible] tfAndMono tfCongAnd tfOrMono tfCongOr tfImpMono tfCongImp

/-- Under `c`, `iteForm c t f → t`. -/
def tfIteTrueFwd (c t f : BForm) : TreeFregeProof (.imp c (.imp (iteForm c t f) t)) :=
  let hL : TreeFregeProof (.imp (.and c t) (.imp c t)) :=
    tfCurry (tfSyl (.ax (.axAndEL _ _)) (.ax (.axAndER c t)))
  let hR : TreeFregeProof (.imp (.and (.neg c) f) (.imp c t)) :=
    tfSyl (.ax (.axAndEL (.neg c) f)) (tfNegExFalso c t)
  tfFlip (tfOrE hL hR)

/-- Under `c`, `t → iteForm c t f`. -/
def tfIteTrueBwd (c t f : BForm) : TreeFregeProof (.imp c (.imp t (iteForm c t f))) :=
  tfCurry (tfSyl (tfId (.and c t)) (.ax (.axOrIL (.and c t) (.and (.neg c) f))))

/-- Under `¬c`, `iteForm c t f → f`. -/
def tfIteFalseFwd (c t f : BForm) : TreeFregeProof (.imp (.neg c) (.imp (iteForm c t f) f)) :=
  let hL : TreeFregeProof (.imp (.and c t) (.imp (.neg c) f)) :=
    tfFlip (tfCurry (tfSyl (tfAndI_under (.ax (.axAndEL (.neg c) (.and c t)))
      (tfSyl (.ax (.axAndER (.neg c) (.and c t))) (.ax (.axAndEL c t))))
      (tfUncurry (tfNegExFalso c f))))
  let hR : TreeFregeProof (.imp (.and (.neg c) f) (.imp (.neg c) f)) :=
    tfCurry (tfSyl (.ax (.axAndEL _ _)) (.ax (.axAndER (.neg c) f)))
  tfFlip (tfOrE hL hR)

/-- Under `¬c`, `f → iteForm c t f`. -/
def tfIteFalseBwd (c t f : BForm) : TreeFregeProof (.imp (.neg c) (.imp f (iteForm c t f))) :=
  tfCurry (tfSyl (tfId (.and (.neg c) f)) (.ax (.axOrIR (.and c t) (.and (.neg c) f))))

/-- Conditional biconditional introduction by case split on `c`:
from `⊢ c → (a → t)`, `⊢ c → (t → a)`, `⊢ ¬c → (a → f)`, and `⊢ ¬c → (f → a)`,
derive `⊢ a ↔ iteForm c t f`. -/
def tfIffIteOfCases {c a t f : BForm}
    (hTF : TreeFregeProof (.imp c (.imp a t)))
    (hTB : TreeFregeProof (.imp c (.imp t a)))
    (hFF : TreeFregeProof (.imp (.neg c) (.imp a f)))
    (hFB : TreeFregeProof (.imp (.neg c) (.imp f a))) :
    TreeFregeProof (a.iff (iteForm c t f)) :=
  let fwdT : TreeFregeProof (.imp c (.imp a (iteForm c t f))) :=
    tfCurry (tfMP_under (tfSyl (.ax (.axAndEL c a)) (tfIteTrueBwd c t f)) (tfUncurry hTF))
  let fwdF : TreeFregeProof (.imp (.neg c) (.imp a (iteForm c t f))) :=
    tfCurry (tfMP_under (tfSyl (.ax (.axAndEL (.neg c) a)) (tfIteFalseBwd c t f)) (tfUncurry hFF))
  let bwdT : TreeFregeProof (.imp c (.imp (iteForm c t f) a)) :=
    tfCurry (tfMP_under (tfSyl (.ax (.axAndEL c (iteForm c t f))) hTB)
      (tfUncurry (tfIteTrueFwd c t f)))
  let bwdF : TreeFregeProof (.imp (.neg c) (.imp (iteForm c t f) a)) :=
    tfCurry (tfMP_under (tfSyl (.ax (.axAndEL (.neg c) (iteForm c t f))) hFB)
      (tfUncurry (tfIteFalseFwd c t f)))
  tfIffIntro (tfCaseSplit fwdT fwdF) (tfCaseSplit bwdT bwdF)

/-- Congruence for `iteForm c t f` under `↔`. -/
def tfCongIte {c₁ c₂ t₁ t₂ f₁ f₂ : BForm}
    (πc : TreeFregeProof (c₁.iff c₂))
    (πt : TreeFregeProof (t₁.iff t₂))
    (πf : TreeFregeProof (f₁.iff f₂)) :
    TreeFregeProof ((iteForm c₁ t₁ f₁).iff (iteForm c₂ t₂ f₂)) :=
  tfCongOr (tfCongAnd πc πt) (tfCongAnd (tfCongNeg πc) πf)

/-- Depth bound for `tfCongIte`. -/
theorem tfCongIte_depth {c₁ c₂ t₁ t₂ f₁ f₂ : BForm}
    (πc : TreeFregeProof (c₁.iff c₂))
    (πt : TreeFregeProof (t₁.iff t₂))
    (πf : TreeFregeProof (f₁.iff f₂)) :
    (tfCongIte πc πt πf).treeMaxDepth ≤ max (max πc.treeMaxDepth (max πt.treeMaxDepth πf.treeMaxDepth))
        (max (max c₁.bDepth c₂.bDepth) (max (max t₁.bDepth t₂.bDepth) (max f₁.bDepth f₂.bDepth)) + 14) := by
  let A := max (max c₁.bDepth c₂.bDepth) (max (max t₁.bDepth t₂.bDepth) (max f₁.bDepth f₂.bDepth))
  let M := max (max πc.treeMaxDepth (max πt.treeMaxDepth πf.treeMaxDepth)) (A + 14)
  have hm : ∀ x, x ≤ A → DB x 14 M := fun _ hx => @db_m _ _ _ _ hx (le_max_right _ _)
  have hc1 := @hm _ (le_max_l (le_max_left _ _))
  have hc2 := @hm _ (le_max_l (le_max_right _ _))
  have ht1 := @hm _ (le_max_r (le_max_l (le_max_left _ _)))
  have ht2 := @hm _ (le_max_r (le_max_l (le_max_right _ _)))
  have hf1 := @hm _ (le_max_r (le_max_r (le_max_left _ _)))
  have hf2 := @hm _ (le_max_r (le_max_r (le_max_right _ _)))
  have hpc : πc.treeMaxDepth ≤ M := le_max_l (le_max_left _ _)
  have hpt : πt.treeMaxDepth ≤ M := le_max_l (le_max_r (le_max_left _ _))
  have hpf : πf.treeMaxDepth ≤ M := le_max_l (le_max_r (le_max_right _ _))
  have hcn := le_trans (tfCongNeg_depth πc) (max_le_of hpc (max_add_le_of hc1 hc2))
  have ha1 := le_trans (tfCongAnd_depth πc πt) (max_le_of (max_le_of hpc hpt)
    (max_add_le_of (max_add_le_of hc1 hc2) (max_add_le_of ht1 ht2)))
  have ha2 := le_trans (tfCongAnd_depth _ πf) (max_le_of (max_le_of hcn hpf)
    (max_add_le_of (max_add_le_of (d_neg hc1) (d_neg hc2)) (max_add_le_of hf1 hf2)))
  exact le_trans (tfCongOr_depth _ _) (max_le_of (max_le_of ha1 ha2)
    (max_add_le_of (max_add_le_of (d_and hc1 ht1) (d_and hc2 ht2))
      (max_add_le_of (d_and (d_neg hc1) hf1) (d_and (d_neg hc2) hf2))))

/-- Size bound for `tfCongIte`. -/
theorem tfCongIte_size {c₁ c₂ t₁ t₂ f₁ f₂ : BForm}
    (πc : TreeFregeProof (c₁.iff c₂))
    (πt : TreeFregeProof (t₁.iff t₂))
    (πf : TreeFregeProof (f₁.iff f₂)) :
    (tfCongIte πc πt πf).treeSize ≤ 12 * πc.treeSize + 4 * πt.treeSize + 4 * πf.treeSize +
        10000 * (c₁.bSize + c₂.bSize + t₁.bSize + t₂.bSize + f₁.bSize + f₂.bSize) + 20000 := by
  dsimp only [tfCongIte, iteForm]
  refine le_trans (tfCongOr_size _ _) (le_trans (add_le_add_right (add_le_add_right
    (add_le_add (mul_le_mul_left 2 (tfCongAnd_size πc πt))
      (mul_le_mul_left 2 (le_trans (tfCongAnd_size _ πf) (add_le_add_right
        (add_le_add_right (add_le_add_right (mul_le_mul_left 2 (tfCongNeg_size πc)) _) _) _)))) _) _) ?_)
  simp +arith only [BForm.bSize, Nat.mul_add]

attribute [irreducible] tfCongIte

/-- Generic size bound for `tfIteTrueFwd`. -/
theorem tfIteTrueFwd_size (c t f : BForm) :
    (tfIteTrueFwd c t f).treeSize ≤ 1600 * (c.bSize + t.bSize + f.bSize) + 3000 := by
  dsimp only [tfIteTrueFwd, iteForm]
  refine le_trans (flip_sz (orE_sz (curry_sz (tfSyl_size _ _))
    (syl_sz (le_refl _) (tfNegExFalso_size c t)))) ?_
  simp +arith only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize, Nat.mul_add]

/-- Generic depth bound for `tfIteTrueFwd`. -/
theorem tfIteTrueFwd_depth (c t f : BForm) :
    (tfIteTrueFwd c t f).treeMaxDepth ≤ max c.bDepth (max t.bDepth f.bDepth) + 14 :=
  elim0_3 _ fun _ hc ht hf =>
    have hL0 := syl_d (d_axAndEL (d_and hc ht) hc) (d_axAndER hc ht)
      (d_and (d_and hc ht) hc) (d_and hc ht) ht
    have hL := curry_d hL0 (d_and hc ht) hc ht
    have hR := syl_d (d_axAndEL (d_neg hc) hf) (negExFalso_d hc ht)
      (d_and (d_neg hc) hf) (d_neg hc) (d_imp hc ht)
    have hO := orE_d hL hR (d_and hc ht) (d_and (d_neg hc) hf) (d_imp hc ht)
    flip_d hO (d_ite hc ht hf) hc ht

/-- Generic size bound for `tfIteTrueBwd`. -/
theorem tfIteTrueBwd_size (c t f : BForm) :
    (tfIteTrueBwd c t f).treeSize ≤ 600 * (c.bSize + t.bSize + f.bSize) + 1000 := by
  dsimp only [tfIteTrueBwd, iteForm]
  refine le_trans (curry_sz (syl_sz (tfId_size _) (le_refl _))) ?_
  simp +arith only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize, Nat.mul_add]

/-- Generic depth bound for `tfIteTrueBwd`. -/
theorem tfIteTrueBwd_depth (c t f : BForm) :
    (tfIteTrueBwd c t f).treeMaxDepth ≤ max c.bDepth (max t.bDepth f.bDepth) + 12 :=
  elim0_3 _ fun _ hc ht hf =>
    have hid := le_trans (tfId_depth (.and c t)) (d_and hc ht)
    have hs := syl_d hid (by
        exact d_imp (k := 0) (d_and hc ht) (d_or (d_and hc ht) (d_and (d_neg hc) hf)))
      (d_and hc ht) (d_and hc ht) (d_or (d_and hc ht) (d_and (d_neg hc) hf))
    curry_d hs hc ht (d_or (d_and hc ht) (d_and (d_neg hc) hf))

/-- Generic size bound for `tfIteFalseFwd`. -/
theorem tfIteFalseFwd_size (c t f : BForm) :
    (tfIteFalseFwd c t f).treeSize ≤ 3500 * (c.bSize + t.bSize + f.bSize) + 6000 := by
  dsimp only [tfIteFalseFwd, iteForm]
  refine le_trans (flip_sz (orE_sz
    (flip_sz (curry_sz (syl_sz (andI_under_sz (le_refl _) (tfSyl_size _ _))
      (uncurry_sz (tfNegExFalso_size c f)))))
    (curry_sz (tfSyl_size _ _)))) ?_
  simp +arith only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize, Nat.mul_add]

/-- Generic depth bound for `tfIteFalseFwd`. -/
theorem tfIteFalseFwd_depth (c t f : BForm) :
    (tfIteFalseFwd c t f).treeMaxDepth ≤ max c.bDepth (max t.bDepth f.bDepth) + 16 :=
  elim0_3 _ fun _ hc ht hf =>
    have hp0 := syl_d (d_axAndER (d_neg hc) (d_and hc ht)) (d_axAndEL hc ht)
      (d_and (d_neg hc) (d_and hc ht)) (d_and hc ht) hc
    have hp1 := andI_under_d (d_axAndEL (d_neg hc) (d_and hc ht)) hp0
      (d_and (d_neg hc) (d_and hc ht)) (d_neg hc) hc
    have hp1b := syl_d hp1 (uncurry_d (negExFalso_d hc hf) (d_neg hc) hc hf)
      (d_and (d_neg hc) (d_and hc ht)) (d_and (d_neg hc) hc) hf
    have hp2f := flip_d (curry_d hp1b (d_neg hc) (d_and hc ht) hf) (d_neg hc) (d_and hc ht) hf
    have hpR := curry_d (syl_d (d_axAndEL (d_and (d_neg hc) hf) (d_neg hc))
      (d_axAndER (d_neg hc) hf) (d_and (d_and (d_neg hc) hf) (d_neg hc))
      (d_and (d_neg hc) hf) hf) (d_and (d_neg hc) hf) (d_neg hc) hf
    flip_d (orE_d hp2f hpR (d_and hc ht) (d_and (d_neg hc) hf) (d_imp (d_neg hc) hf))
      (d_ite hc ht hf) (d_neg hc) hf

/-- Generic size bound for `tfIteFalseBwd`. -/
theorem tfIteFalseBwd_size (c t f : BForm) :
    (tfIteFalseBwd c t f).treeSize ≤ 600 * (c.bSize + t.bSize + f.bSize) + 1000 := by
  dsimp only [tfIteFalseBwd, iteForm]
  refine le_trans (curry_sz (syl_sz (tfId_size _) (le_refl _))) ?_
  simp +arith only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize, Nat.mul_add]

/-- Generic depth bound for `tfIteFalseBwd`. -/
theorem tfIteFalseBwd_depth (c t f : BForm) :
    (tfIteFalseBwd c t f).treeMaxDepth ≤ max c.bDepth (max t.bDepth f.bDepth) + 13 :=
  elim0_3 _ fun _ hc ht hf =>
    have hid := le_trans (tfId_depth (.and (.neg c) f)) (d_and (d_neg hc) hf)
    have hs := syl_d hid (by
        exact d_imp (k := 0) (d_and (d_neg hc) hf) (d_or (d_and hc ht) (d_and (d_neg hc) hf)))
      (d_and (d_neg hc) hf) (d_and (d_neg hc) hf) (d_or (d_and hc ht) (d_and (d_neg hc) hf))
    curry_d hs (d_neg hc) hf (d_or (d_and hc ht) (d_and (d_neg hc) hf))

attribute [irreducible] tfIteTrueFwd tfIteTrueBwd tfIteFalseFwd tfIteFalseBwd
private theorem iteArm_sz {c x y z : BForm} {p₁ : TreeFregeProof (.imp c (.imp y z))}
    {p₂ : TreeFregeProof (.imp c (.imp x y))} {A B : Nat} (h1 : p₁.treeSize ≤ A) (h2 : p₂.treeSize ≤ B) :
    (tfCurry (tfMP_under (tfSyl (.ax (.axAndEL c x)) p₁) (tfUncurry p₂))).treeSize ≤
      A + B + 140 * (c.bSize + x.bSize + y.bSize + z.bSize) + 240 := by
  refine le_trans (curry_sz (mp_under_sz (syl_sz (le_refl _) h1) (uncurry_sz h2))) ?_
  simp +arith only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize, Nat.mul_add]
private theorem tfIteArm_depth {c x y z : BForm}
    {p₁ : TreeFregeProof (.imp c (.imp y z))} {p₂ : TreeFregeProof (.imp c (.imp x y))} {M : Nat}
    (hp1 : p₁.treeMaxDepth ≤ M) (hp2 : p₂.treeMaxDepth ≤ M)
    (hc : c.bDepth + 7 ≤ M) (hx : x.bDepth + 7 ≤ M) (hy : y.bDepth + 4 ≤ M) (hz : z.bDepth + 7 ≤ M) :
    (tfCurry (tfMP_under (tfSyl (.ax (.axAndEL c x)) p₁) (tfUncurry p₂))).treeMaxDepth ≤ M :=
  have hs := syl_d (d_axAndEL (d_sub rfl hc) (d_sub rfl hx)) hp1
    (d_and (d_sub rfl hc) (d_sub rfl hx)) (d_sub rfl hc) (d_imp hy (d_sub rfl hz))
  have hu := uncurry_d hp2 (d_sub rfl hc) (d_sub rfl hx) hy
  curry_d (mp_under_d hs hu (d_and (d_sub rfl hc) (d_sub rfl hx)) (d_sub rfl hy) (d_sub rfl hz))
    hc hx hz

/-- Size bound for `tfIffIteOfCases`. -/
theorem tfIffIteOfCases_size {c a t f : BForm}
    (hTF : TreeFregeProof (.imp c (.imp a t))) (hTB : TreeFregeProof (.imp c (.imp t a)))
    (hFF : TreeFregeProof (.imp (.neg c) (.imp a f))) (hFB : TreeFregeProof (.imp (.neg c) (.imp f a))) :
    (tfIffIteOfCases hTF hTB hFF hFB).treeSize ≤ hTF.treeSize + hTB.treeSize + hFF.treeSize + hFB.treeSize +
        20000 * (c.bSize + a.bSize + t.bSize + f.bSize) + 35000 := by
  dsimp only [tfIffIteOfCases]
  refine le_trans (iffIntro_sz
    (le_trans (tfCaseSplit_size _ _) (add_le_add_right (add_le_add_right (add_le_add
      (iteArm_sz (tfIteTrueBwd_size c t f) (le_refl _))
      (iteArm_sz (tfIteFalseBwd_size c t f) (le_refl _))) _) _))
    (le_trans (tfCaseSplit_size _ _) (add_le_add_right (add_le_add_right (add_le_add
      (iteArm_sz (le_refl _) (tfIteTrueFwd_size c t f))
      (iteArm_sz (le_refl _) (tfIteFalseFwd_size c t f))) _) _))) ?_
  dsimp only [iteForm, BForm.bSize]; simp +arith only [Nat.mul_add]

/-- Depth bound for `tfIffIteOfCases`. -/
theorem tfIffIteOfCases_depth {c a t f : BForm}
    (hTF : TreeFregeProof (.imp c (.imp a t))) (hTB : TreeFregeProof (.imp c (.imp t a)))
    (hFF : TreeFregeProof (.imp (.neg c) (.imp a f))) (hFB : TreeFregeProof (.imp (.neg c) (.imp f a))) :
    (tfIffIteOfCases hTF hTB hFF hFB).treeMaxDepth ≤
      max (max (max hTF.treeMaxDepth hTB.treeMaxDepth) (max hFF.treeMaxDepth hFB.treeMaxDepth))
        (max (max c.bDepth a.bDepth) (max t.bDepth f.bDepth) + 20) := by
  let A := max (max c.bDepth a.bDepth) (max t.bDepth f.bDepth)
  let M := max (max (max hTF.treeMaxDepth hTB.treeMaxDepth) (max hFF.treeMaxDepth hFB.treeMaxDepth))
    (A + 20)
  have hm : ∀ x, x ≤ A → DB x 20 M := fun _ hx => @db_m _ _ _ _ hx (le_max_right _ _)
  have hc := @hm _ (le_max_l (le_max_left _ _)); have ha := @hm _ (le_max_l (le_max_right _ _))
  have ht := @hm _ (le_max_r (le_max_left _ _)); have hf := @hm _ (le_max_r (le_max_right _ _))
  have htb := le_trans (tfIteTrueBwd_depth c t f) (max_add_le_of hc (max_add_le_of ht hf))
  have hfb := le_trans (tfIteFalseBwd_depth c t f) (max_add_le_of hc (max_add_le_of ht hf))
  have htf := le_trans (tfIteTrueFwd_depth c t f) (max_add_le_of hc (max_add_le_of ht hf))
  have hff := le_trans (tfIteFalseFwd_depth c t f) (max_add_le_of hc (max_add_le_of ht hf))
  have hfT := tfIteArm_depth htb (le_max_l (le_max_l (le_max_left _ _))) hc ha ht (d_ite hc ht hf)
  have hfF := tfIteArm_depth hfb (le_max_l (le_max_r (le_max_left _ _))) (d_neg hc) ha hf (d_ite hc ht hf)
  have hbT := tfIteArm_depth (le_max_l (le_max_l (le_max_right _ _))) htf hc (d_ite hc ht hf) ht ha
  have hbF := tfIteArm_depth (le_max_l (le_max_r (le_max_right _ _))) hff (d_neg hc) (d_ite hc ht hf) hf ha
  have hcs1 := le_trans (tfCaseSplit_depth _ _)
    (max_le_of (max_le_of hfT hfF) (max_add_le_of hc (d_imp ha (d_ite hc ht hf))))
  have hcs2 := le_trans (tfCaseSplit_depth _ _)
    (max_le_of (max_le_of hbT hbF) (max_add_le_of hc (d_imp (d_ite hc ht hf) ha)))
  exact iffIntro_d hcs1 hcs2 ha (d_ite hc ht hf)

attribute [irreducible] tfIffIteOfCases

/-! ## Section 4: Balanced Conjunction (`BalTree`, `BalForest`, `balAnd`) -/

/-- Full binary tree of formulas representing a balanced conjunction. -/
inductive BalTree where
  | leaf (φ : BForm)
  | node (l r : BalTree)
  deriving DecidableEq, Repr

/-- Formula denoted by a `BalTree` conjunction. -/
def BalTree.toForm : BalTree → BForm
  | .leaf φ => φ
  | .node l r => .and l.toForm r.toForm

/-- Tree height of a `BalTree` (`0` for a single leaf). -/
def BalTree.height : BalTree → Nat
  | .leaf _ => 0
  | .node l r => max l.height r.height + 1

/-- List of leaf formulas held in a `BalTree`. -/
def BalTree.leaves : BalTree → List BForm
  | .leaf φ => [φ]
  | .node l r => l.leaves ++ r.leaves

/-- Sum of `bSize` across all leaves of a `BalTree`. -/
def BalTree.leafSizeSum : BalTree → Nat
  | .leaf φ => φ.bSize
  | .node l r => l.leafSizeSum + r.leafSizeSum

/-- Maximum `bDepth` across all leaves of a `BalTree`. -/
def BalTree.maxLeafDepth : BalTree → Nat
  | .leaf φ => φ.bDepth
  | .node l r => max l.maxLeafDepth r.maxLeafDepth

/-- Strict linear formula-size bound: `t.toForm.bSize + 1 ≤ 2 * t.leafSizeSum`. -/
theorem BalTree.toForm_bSize_add_one_le : ∀ t : BalTree, t.toForm.bSize + 1 ≤ 2 * t.leafSizeSum
  | .leaf φ => by
      dsimp only [BalTree.toForm, BalTree.leafSizeSum]
      exact le_trans (add_le_add_left φ.bSize_pos _) (Nat.le_of_eq (Nat.two_mul _).symm)
  | .node l r => by
      have hl := l.toForm_bSize_add_one_le
      have hr := r.toForm_bSize_add_one_le
      dsimp only [BalTree.toForm, BalTree.leafSizeSum, BForm.bSize]
      exact le_trans (by simp +arith only)
        (le_trans (add_le_add hl hr) (Nat.le_of_eq (Nat.mul_add 2 _ _).symm))

/-- Linear formula-size bound for `BalTree.toForm`: `toForm.bSize ≤ 2 * leafSizeSum`. -/
theorem BalTree.toForm_bSize_le (t : BalTree) : t.toForm.bSize ≤ 2 * t.leafSizeSum :=
  le_trans (le_succ _) t.toForm_bSize_add_one_le

/-- Exact depth bound for `BalTree.toForm`: `toForm.bDepth ≤ t.height + t.maxLeafDepth`. -/
theorem BalTree.toForm_bDepth_le : ∀ t : BalTree, t.toForm.bDepth ≤ t.height + t.maxLeafDepth
  | .leaf φ => Nat.le_add_left _ _
  | .node l r => by
      have h1 := l.toForm_bDepth_le; have h2 := r.toForm_bDepth_le
      dsimp only [BalTree.toForm, BalTree.height, BalTree.maxLeafDepth, BForm.bDepth]
      refine le_trans (add_le_add_right (max_le_of
        (le_trans h1 (add_le_add (le_max_left _ _) (le_max_left _ _)))
        (le_trans h2 (add_le_add (le_max_right _ _) (le_max_right _ _)))) 1) ?_
      exact by simp +arith only

/-- Every leaf in `t` has `bSize ≤ t.toForm.bSize`. -/
theorem BalTree.mem_bSize_le_toForm : ∀ (t : BalTree) {φ : BForm}, φ ∈ t.leaves → φ.bSize ≤ t.toForm.bSize
  | .leaf ψ, φ, h => by rw [List.mem_singleton.mp h]; exact le_refl _
  | .node l r, φ, h => by
      dsimp only [BalTree.toForm, BForm.bSize]
      rcases List.mem_append.mp h with hl | hr
      · exact le_trans (l.mem_bSize_le_toForm hl) (le_trans (Nat.le_add_right _ _) (le_succ _))
      · exact le_trans (r.mem_bSize_le_toForm hr) (le_trans (Nat.le_add_left _ _) (le_succ _))

/-- Every leaf in `t` has `bDepth ≤ t.toForm.bDepth`. -/
theorem BalTree.mem_bDepth_le_toForm : ∀ (t : BalTree) {φ : BForm}, φ ∈ t.leaves → φ.bDepth ≤ t.toForm.bDepth
  | .leaf ψ, φ, h => by rw [List.mem_singleton.mp h]; exact le_refl _
  | .node l r, φ, h => by
      dsimp only [BalTree.toForm, BForm.bDepth]
      rcases List.mem_append.mp h with hl | hr
      · exact le_trans (l.mem_bDepth_le_toForm hl) (le_trans (le_max_left _ _) (le_succ _))
      · exact le_trans (r.mem_bDepth_le_toForm hr) (le_trans (le_max_right _ _) (le_succ _))

/-- If every leaf of `t` has `bDepth ≤ B`, then `t.maxLeafDepth ≤ B`. -/
theorem BalTree.maxLeafDepth_le_of_forall : ∀ (t : BalTree) (B : Nat),
    (∀ φ ∈ t.leaves, φ.bDepth ≤ B) → t.maxLeafDepth ≤ B
  | .leaf φ, _, h => h φ (List.mem_singleton.mpr rfl)
  | .node l r, B, h => Nat.max_le.mpr
      ⟨l.maxLeafDepth_le_of_forall B (fun φ hφ => h φ (List.mem_append.mpr (Or.inl hφ))),
       r.maxLeafDepth_le_of_forall B (fun φ hφ => h φ (List.mem_append.mpr (Or.inr hφ)))⟩

/-- Tree-like projection from a `BalTree` conjunction to any leaf `φ ∈ t.leaves`. -/
def tfBalTreeProj : (t : BalTree) → (φ : BForm) → φ ∈ t.leaves → TreeFregeProof (.imp t.toForm φ)
  | .leaf ψ, φ, h => by
      have hEq : φ = ψ := List.mem_singleton.mp h
      subst hEq; exact tfId φ
  | .node l r, φ, h => if hl : φ ∈ l.leaves then
        tfSyl (.ax (.axAndEL l.toForm r.toForm)) (tfBalTreeProj l φ hl)
      else
        have hr : φ ∈ r.leaves := (List.mem_append.mp h).resolve_left hl
        tfSyl (.ax (.axAndER l.toForm r.toForm)) (tfBalTreeProj r φ hr)

/-- Tree-size bound for `tfBalTreeProj`: `O((t.height + 1) * t.toForm.bSize)`. -/
theorem tfBalTreeProj_size : ∀ (t : BalTree) (φ : BForm) (h : φ ∈ t.leaves),
    (tfBalTreeProj t φ h).treeSize ≤ (t.height + 1) * (25 * t.toForm.bSize + 20)
  | .leaf ψ, φ, h => by
      have hEq : φ = ψ := List.mem_singleton.mp h
      subst hEq; dsimp only [tfBalTreeProj, BalTree.height, BalTree.toForm]
      exact le_trans (tfId_size φ) (Nat.le_of_eq (Nat.one_mul _).symm)
  | .node l r, φ, h => by
      dsimp only [tfBalTreeProj, BalTree.height, BalTree.toForm]
      rw [Nat.add_mul, Nat.one_mul]
      split
      · rename_i hl
        have hih := le_trans (tfBalTreeProj_size l φ hl) (mul_le_mul
          (add_le_add_right (le_max_left l.height r.height) 1) (add_le_add_right (mul_le_mul_left 25
            (le_trans (Nat.le_add_right l.toForm.bSize r.toForm.bSize) (le_succ _))) 20))
        have h1 := syl_sz (p₁ := .ax (.axAndEL l.toForm r.toForm)) (le_refl _) hih
        dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 ⊢
        exact le_trans h1 (le_trans (add_le_add_right (add_le_add_left
          (mul_le_mul_left 7 (l.mem_bSize_le_toForm hl)) _) 16)
          (by simp +arith only [Nat.mul_add, Nat.succ_eq_add_one]))
      · rename_i hl
        have hr : φ ∈ r.leaves := (List.mem_append.mp h).resolve_left hl
        have hih := le_trans (tfBalTreeProj_size r φ hr) (mul_le_mul
          (add_le_add_right (le_max_right l.height r.height) 1) (add_le_add_right (mul_le_mul_left 25
            (le_trans (Nat.le_add_left r.toForm.bSize l.toForm.bSize) (le_succ _))) 20))
        have h1 := syl_sz (p₁ := .ax (.axAndER l.toForm r.toForm)) (le_refl _) hih
        dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 ⊢
        exact le_trans h1 (le_trans (add_le_add_right (add_le_add_left
          (mul_le_mul_left 7 (r.mem_bSize_le_toForm hr)) _) 16)
          (by simp +arith only [Nat.mul_add, Nat.succ_eq_add_one]))

/-- Depth bound for `tfBalTreeProj`: `≤ t.toForm.bDepth + 4`. -/
theorem tfBalTreeProj_depth : ∀ (t : BalTree) (φ : BForm) (h : φ ∈ t.leaves),
    (tfBalTreeProj t φ h).treeMaxDepth ≤ t.toForm.bDepth + 4
  | .leaf ψ, φ, h => by
      have hEq : φ = ψ := List.mem_singleton.mp h
      subst hEq; dsimp only [tfBalTreeProj, BalTree.toForm]; exact tfId_depth φ
  | .node l r, φ, h => by
      dsimp only [tfBalTreeProj, BalTree.toForm, BForm.bDepth]
      let D := max l.toForm.bDepth r.toForm.bDepth + 1
      have hlD : l.toForm.bDepth ≤ D := le_trans (le_max_left _ _) (le_succ _)
      have hrD : r.toForm.bDepth ≤ D := le_trans (le_max_right _ _) (le_succ _)
      have hlB : DB l.toForm.bDepth 4 (D + 4) := @db_m _ _ _ _ hlD (le_refl _)
      have hrB : DB r.toForm.bDepth 4 (D + 4) := @db_m _ _ _ _ hrD (le_refl _)
      split
      · rename_i hl
        exact syl_d (d_axAndEL hlB hrB)
          (le_trans (tfBalTreeProj_depth l φ hl) (add_le_add_right hlD 4))
          (d_and hlB hrB) hlB (add_le_m (le_trans (l.mem_bDepth_le_toForm hl) hlD) rfl (le_refl _))
      · rename_i hl
        have hr : φ ∈ r.leaves := (List.mem_append.mp h).resolve_left hl
        exact syl_d (d_axAndER hlB hrB)
          (le_trans (tfBalTreeProj_depth r φ hr) (add_le_add_right hrD 4))
          (d_and hlB hrB) hrB (add_le_m (le_trans (r.mem_bDepth_le_toForm hr) hrD) rfl (le_refl _))

/-- Binary-counter forest of balanced conjunction trees: slot `r` holds `none` or a complete
balanced binary tree of height `r` (`2 ^ r` leaves). -/
abbrev BalForest := List (Option BalTree)

/-- Conjunction formula denoted by a `BalForest`. -/
def forestForm : BalForest → BForm
  | [] => .top
  | none :: rest => forestForm rest
  | some t :: rest => .and t.toForm (forestForm rest)

/-- All leaf formulas stored in a `BalForest`. -/
def forestLeaves : BalForest → List BForm
  | [] => []
  | none :: rest => forestLeaves rest
  | some t :: rest => t.leaves ++ forestLeaves rest

/-- Sum of `bSize` of all leaves stored in a `BalForest`. -/
def forestLeafSizeSum : BalForest → Nat
  | [] => 0
  | none :: rest => forestLeafSizeSum rest
  | some t :: rest => t.leafSizeSum + forestLeafSizeSum rest

/-- Maximum leaf depth in a `BalForest`. -/
def forestMaxLeafDepth : BalForest → Nat
  | [] => 0
  | none :: rest => forestMaxLeafDepth rest
  | some t :: rest => max t.maxLeafDepth (forestMaxLeafDepth rest)

/-- Invariant certifying that every occupied slot `r` in a `BalForest` (starting at base rank `r`)
has exact height `r`. -/
def forestWellRanked : Nat → BalForest → Prop
  | _, [] => True
  | r, none :: rest => forestWellRanked (r + 1) rest
  | r, some t :: rest => t.height = r ∧ forestWellRanked (r + 1) rest

/-- Binary-counter carry push of a `BalTree` into a `BalForest`. -/
def forestPushTree (t : BalTree) : BalForest → BalForest
  | [] => [some t]
  | none :: rest => some t :: rest
  | some u :: rest => none :: forestPushTree (.node u t) rest

/-- Push a single formula `x` into a `BalForest` as a leaf. -/
def forestPush (x : BForm) (F : BalForest) : BalForest :=
  forestPushTree (.leaf x) F

/-- Balanced conjunction `balAnd L` of a list of formulas built via binary-counter forest pushes. -/
def balAndForest (L : List BForm) : BalForest :=
  L.foldl (fun F x => forestPush x F) []

/-- Balanced conjunction formula `balAnd L : BForm` for any list of formulas `L`. -/
def balAnd (L : List BForm) : BForm :=
  forestForm (balAndForest L)

/-- `forestPushTree` preserves `forestWellRanked` when `t.height = r`. -/
theorem forestPushTree_wellRanked : ∀ (r : Nat) (t : BalTree) (F : BalForest),
    t.height = r → forestWellRanked r F → forestWellRanked r (forestPushTree t F)
  | r, t, [], ht, _ => ⟨ht, trivial⟩
  | r, t, none :: rest, ht, hF => ⟨ht, hF⟩
  | r, t, some u :: rest, ht, ⟨hu, hrest⟩ => by
      dsimp only [forestPushTree, forestWellRanked]
      apply forestPushTree_wellRanked (r + 1) (.node u t) rest
      · dsimp only [BalTree.height]; rw [ht, hu, Nat.max_self]
      · exact hrest

/-- Membership characterization for `forestPushTree`: leaves are exactly `t.leaves` plus `F`'s. -/
theorem mem_forestLeaves_pushTree (t : BalTree) (F : BalForest) (φ : BForm) :
    φ ∈ forestLeaves (forestPushTree t F) ↔ φ ∈ t.leaves ∨ φ ∈ forestLeaves F := by
  induction F generalizing t with
  | nil => simp [forestPushTree, forestLeaves]
  | cons slot rest ih =>
      cases slot with
      | none => simp [forestPushTree, forestLeaves]
      | some u =>
          simp only [forestPushTree, forestLeaves, List.mem_append]
          rw [ih (.node u t)]
          simp only [BalTree.leaves, List.mem_append]
          constructor
          · intro h; rcases h with (h1 | h2) | h3
            · exact Or.inr (Or.inl h1)
            · exact Or.inl h2
            · exact Or.inr (Or.inr h3)
          · intro h; rcases h with h1 | (h2 | h3)
            · exact Or.inl (Or.inr h1)
            · exact Or.inl (Or.inl h2)
            · exact Or.inr h3

/-- Membership characterization for `forestPush`. -/
theorem mem_forestLeaves_push (x : BForm) (F : BalForest) (φ : BForm) :
    φ ∈ forestLeaves (forestPush x F) ↔ φ = x ∨ φ ∈ forestLeaves F := by
  dsimp only [forestPush]
  rw [mem_forestLeaves_pushTree]
  simp [BalTree.leaves]

/-- Leaf size sum after `forestPushTree`. -/
theorem forestLeafSizeSum_pushTree (t : BalTree) (F : BalForest) :
    forestLeafSizeSum (forestPushTree t F) = t.leafSizeSum + forestLeafSizeSum F := by
  induction F generalizing t with
  | nil => simp [forestPushTree, forestLeafSizeSum]
  | cons slot rest ih =>
      cases slot with
      | none => simp [forestPushTree, forestLeafSizeSum]
      | some u =>
          dsimp only [forestPushTree, forestLeafSizeSum]
          rw [ih (.node u t)]
          dsimp only [BalTree.leafSizeSum]
          simp +arith only

/-- Maximum leaf depth after `forestPushTree`. -/
theorem forestMaxLeafDepth_pushTree (t : BalTree) (F : BalForest) :
    forestMaxLeafDepth (forestPushTree t F) = max t.maxLeafDepth (forestMaxLeafDepth F) := by
  induction F generalizing t with
  | nil => simp [forestPushTree, forestMaxLeafDepth]
  | cons slot rest ih =>
      cases slot with
      | none => simp [forestPushTree, forestMaxLeafDepth]
      | some u =>
          dsimp only [forestPushTree, forestMaxLeafDepth]
          rw [ih (.node u t)]
          dsimp only [BalTree.maxLeafDepth]
          rw [Nat.max_comm u.maxLeafDepth t.maxLeafDepth, Nat.max_assoc]

/-- Linear formula size bound for `forestForm`: `bSize (forestForm F) ≤ 2 * forestLeafSizeSum F + 1`. -/
theorem bSize_forestForm_le : ∀ F : BalForest, (forestForm F).bSize ≤ 2 * forestLeafSizeSum F + 1
  | [] => by decide
  | none :: rest => bSize_forestForm_le rest
  | some t :: rest => by
      have h := add_le_add t.toForm_bSize_add_one_le (bSize_forestForm_le rest)
      dsimp only [forestForm, forestLeafSizeSum, BForm.bSize]
      exact le_trans (by simp +arith only) (le_trans h (by simp +arith only [Nat.mul_add]))

/-- Depth bound for a well-ranked `BalForest`:
`bDepth (forestForm F) ≤ r + F.length + forestMaxLeafDepth F + F.length`. -/
theorem bDepth_forestForm_le : ∀ (r : Nat) (F : BalForest),
    forestWellRanked r F →
    (forestForm F).bDepth ≤ r + 2 * F.length + forestMaxLeafDepth F
  | _, [], _ => Nat.zero_le _
  | r, none :: rest, hF => by
      have ih := bDepth_forestForm_le (r + 1) rest hF
      dsimp only [forestForm, List.length_cons, forestMaxLeafDepth]
      exact le_trans ih (by simp +arith only)
  | r, some t :: rest, ⟨ht, hrest⟩ => by
      have ih := bDepth_forestForm_le (r + 1) rest hrest
      have htd := t.toForm_bDepth_le; rw [ht] at htd
      dsimp only [forestForm, List.length_cons, forestMaxLeafDepth, BForm.bDepth]
      refine max_add_le_of ?_ ?_
      · exact le_trans (add_le_add_right (le_trans htd
          (add_le_add_left (le_max_left t.maxLeafDepth (forestMaxLeafDepth rest)) r)) 1)
          (by simp +arith only [Nat.mul_add])
      · exact le_trans (add_le_add_right (le_trans ih
          (add_le_add_left (le_max_right t.maxLeafDepth (forestMaxLeafDepth rest)) _)) 1)
          (by simp +arith only)

/-- Exact count of leaves in a `BalForest` when well-ranked. -/
def forestBinVal : Nat → BalForest → Nat
  | _, [] => 0
  | r, none :: rest => forestBinVal (r + 1) rest
  | r, some _ :: rest => 2 ^ r + forestBinVal (r + 1) rest

/-- `forestPushTree` increments `forestBinVal` by `2 ^ r`. -/
theorem forestBinVal_pushTree (r : Nat) (t : BalTree) (F : BalForest) :
    forestBinVal r (forestPushTree t F) = 2 ^ r + forestBinVal r F := by
  induction F generalizing r t with
  | nil => simp [forestPushTree, forestBinVal]
  | cons slot rest ih =>
      cases slot with
      | none => simp [forestPushTree, forestBinVal]
      | some u =>
          dsimp only [forestPushTree, forestBinVal]
          rw [ih (r + 1) (.node u t), Nat.pow_succ]
          simp +arith only [Nat.mul_two]

/-- Non-empty trailing-MSB property of `forestPushTree`: `2 ^ (r + F.length - 1) ≤ forestBinVal r F`
whenever the last slot of `F` is occupied (`some _`). -/
def forestTrimmed : BalForest → Prop
  | [] => True
  | [none] => False
  | [some _] => True
  | _ :: y :: rest => forestTrimmed (y :: rest)

/-- `forestPushTree` preserves `forestTrimmed`. -/
theorem forestPushTree_trimmed (t : BalTree) (F : BalForest) (hF : forestTrimmed F) :
    forestTrimmed (forestPushTree t F) := by
  induction F generalizing t with
  | nil => trivial
  | cons slot rest ih =>
      cases rest with
      | nil => cases slot with | none => cases hF | some _ => trivial
      | cons y ys =>
          cases slot with
          | none => exact hF
          | some u =>
              dsimp only [forestPushTree]
              have hsub := ih (.node u t) hF
              cases hpt : forestPushTree (.node u t) (y :: ys) with
              | nil => exact absurd hpt (by cases y <;> simp [forestPushTree])
              | cons _ _ => rw [hpt] at hsub; exact hsub

/-- Every trimmed non-empty `BalForest` has `2 ^ (r + F.length - 1) ≤ forestBinVal r F`. -/
theorem two_pow_length_le_forestBinVal : ∀ (r : Nat) (F : BalForest),
    forestTrimmed F → F ≠ [] → 2 ^ (r + F.length - 1) ≤ forestBinVal r F
  | r, [], _, hne => absurd rfl hne
  | r, [none], htr, _ => False.elim htr
  | r, [some _], _, _ => by
      simp only [List.length_singleton, Nat.add_sub_cancel, forestBinVal, Nat.add_zero]
      exact le_refl _
  | r, slot :: y :: ys, htr, _ => by
      have ih := two_pow_length_le_forestBinVal (r + 1) (y :: ys)
        (by cases slot <;> exact htr) (List.cons_ne_nil y ys)
      rw [show r + (slot :: y :: ys).length - 1 = r + 1 + (y :: ys).length - 1 from
        by simp only [List.length_cons]; simp +arith only]
      cases slot with
      | none => exact ih
      | some _ => dsimp only [forestBinVal]; exact le_trans ih (Nat.le_add_left _ _)

/-- Length of a `BalForest` after `k` pushes is `≤ Nat.log2 k + 1`. -/
theorem forestLength_le_log2 (F : BalForest) (htr : forestTrimmed F) :
    F.length ≤ Nat.log2 (forestBinVal 0 F) + 1 := by
  cases F with
  | nil => exact Nat.zero_le _
  | cons s rest =>
      have hle := two_pow_length_le_forestBinVal 0 (s :: rest) htr (List.cons_ne_nil _ _)
      simp only [Nat.zero_add, List.length_cons, Nat.add_sub_cancel] at hle
      have hlog := (Nat.le_log2 (Nat.ne_of_gt
        (Nat.lt_of_lt_of_le (Nat.two_pow_pos rest.length) hle))).mpr hle
      simp only [List.length_cons]; exact add_le_add_right hlog 1

/-- `balAndForest L` has `forestBinVal 0 = L.length`, is well-ranked, and is trimmed. -/
theorem balAndForest_invariants (L : List BForm) :
    forestWellRanked 0 (balAndForest L) ∧
    forestTrimmed (balAndForest L) ∧
    forestBinVal 0 (balAndForest L) = L.length ∧
    forestLeafSizeSum (balAndForest L) = (L.map BForm.bSize).sum ∧
    (∀ φ, φ ∈ forestLeaves (balAndForest L) ↔ φ ∈ L) := by
  dsimp only [balAndForest]
  have aux : ∀ (acc : BalForest) (xs : List BForm), forestWellRanked 0 acc → forestTrimmed acc →
      forestWellRanked 0 (xs.foldl (fun F x => forestPush x F) acc) ∧
      forestTrimmed (xs.foldl (fun F x => forestPush x F) acc) ∧
      forestBinVal 0 (xs.foldl (fun F x => forestPush x F) acc) = forestBinVal 0 acc + xs.length ∧
      forestLeafSizeSum (xs.foldl (fun F x => forestPush x F) acc) =
        forestLeafSizeSum acc + (xs.map BForm.bSize).sum ∧
      (∀ φ, φ ∈ forestLeaves (xs.foldl (fun F x => forestPush x F) acc) ↔
        φ ∈ forestLeaves acc ∨ φ ∈ xs) := by
    intro acc xs
    induction xs generalizing acc with
    | nil =>
        intro hw ht
        refine ⟨hw, ht, by simp, by simp, fun φ => by simp⟩
    | cons x xs ih =>
        intro hw ht
        simp only [List.foldl_cons, List.length_cons, List.map_cons, List.sum_cons]
        have hw' := forestPushTree_wellRanked 0 (.leaf x) acc rfl hw
        have ht' := forestPushTree_trimmed (.leaf x) acc ht
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih (forestPush x acc) hw' ht'
        refine ⟨h1, h2, ?_, ?_, ?_⟩
        · rw [h3]; simp [forestPush, forestBinVal_pushTree]; simp +arith only
        · rw [h4]; simp [forestPush, forestLeafSizeSum_pushTree, BalTree.leafSizeSum]; simp +arith only
        · intro φ
          rw [h5 φ, mem_forestLeaves_push, List.mem_cons]
          simp only [or_comm, or_left_comm, or_assoc]
  obtain ⟨h1, h2, h3, h4, h5⟩ := aux [] L trivial trivial
  refine ⟨h1, h2, by simpa [forestBinVal] using h3, by simpa [forestLeafSizeSum] using h4, ?_⟩
  intro φ; simpa [forestLeaves] using h5 φ

/-- Formula size bound for `balAnd L`: `bSize (balAnd L) ≤ 2 * (L.map BForm.bSize).sum + 1`. -/
theorem bSize_balAnd_le (L : List BForm) :
    (balAnd L).bSize ≤ 2 * (L.map BForm.bSize).sum + 1 := by
  dsimp only [balAnd]
  have h1 := bSize_forestForm_le (balAndForest L)
  have h2 := (balAndForest_invariants L).2.2.2.1
  rw [← h2]; exact h1

/-- Maximum depth of a list of `BForm`s. -/
def listMaxDepth (L : List BForm) : Nat :=
  L.foldl (fun acc φ => max acc φ.bDepth) 0

/-- Depth bound for `balAnd L`: `bDepth (balAnd L) ≤ 2 * Nat.log2 L.length + listMaxDepth L + 2`. -/
theorem bDepth_balAnd_le (L : List BForm) :
    (balAnd L).bDepth ≤ 2 * Nat.log2 L.length + listMaxDepth L + 2 := by
  dsimp only [balAnd]
  obtain ⟨hwr, htr, hbin, _, hmem⟩ := balAndForest_invariants L
  have hd := bDepth_forestForm_le 0 (balAndForest L) hwr
  have hlen := forestLength_le_log2 (balAndForest L) htr
  rw [hbin] at hlen
  have hmax : forestMaxLeafDepth (balAndForest L) ≤ listMaxDepth L := by
    have aux : ∀ F : BalForest, (∀ φ ∈ forestLeaves F, φ.bDepth ≤ listMaxDepth L) →
        forestMaxLeafDepth F ≤ listMaxDepth L := by
      intro F; induction F with
      | nil => intro _; exact Nat.zero_le _
      | cons s r ih => intro hF; cases s with | none => exact ih hF | some t =>
          exact Nat.max_le.mpr
            ⟨t.maxLeafDepth_le_of_forall _ fun _ h => hF _ (List.mem_append.mpr (Or.inl h)),
             ih fun _ h => hF _ (List.mem_append.mpr (Or.inr h))⟩
    exact aux _ (fun φ hφ => bDepth_le_foldl_max L ((hmem φ).mp hφ))
  exact le_trans hd (le_trans (add_le_add (add_le_add_left (mul_le_mul_left 2 hlen) 0) hmax)
    (by simp +arith only [Nat.mul_add]))

/-- Tree-like projection `⊢ forestForm F → φ` for any leaf `φ ∈ forestLeaves F`. -/
def tfForestProj : (F : BalForest) → (φ : BForm) → φ ∈ forestLeaves F →
    TreeFregeProof (.imp (forestForm F) φ)
  | [], _, h => False.elim (List.not_mem_nil h)
  | none :: rest, φ, h => tfForestProj rest φ h
  | some t :: rest, φ, h => if ht : φ ∈ t.leaves then
        tfSyl (.ax (.axAndEL t.toForm (forestForm rest))) (tfBalTreeProj t φ ht)
      else
        have hrest : φ ∈ forestLeaves rest := (List.mem_append.mp h).resolve_left ht
        tfSyl (.ax (.axAndER t.toForm (forestForm rest))) (tfForestProj rest φ hrest)

/-- Every leaf in `F` has `bSize ≤ (forestForm F).bSize`. -/
theorem mem_forestLeaves_bSize_le : ∀ (F : BalForest) {φ : BForm},
    φ ∈ forestLeaves F → φ.bSize ≤ (forestForm F).bSize
  | [], _, h => by cases h
  | none :: rest, φ, h => mem_forestLeaves_bSize_le rest h
  | some t :: rest, φ, h => by
      dsimp only [forestForm, BForm.bSize]
      rcases List.mem_append.mp h with ht | hrest
      · exact le_trans (t.mem_bSize_le_toForm ht) (le_trans (Nat.le_add_right _ _) (le_succ _))
      · exact le_trans (mem_forestLeaves_bSize_le rest hrest) (le_trans (Nat.le_add_left _ _) (le_succ _))

/-- Every leaf in `F` has `bDepth ≤ (forestForm F).bDepth`. -/
theorem mem_forestLeaves_bDepth_le : ∀ (F : BalForest) {φ : BForm},
    φ ∈ forestLeaves F → φ.bDepth ≤ (forestForm F).bDepth
  | [], _, h => by cases h
  | none :: rest, φ, h => mem_forestLeaves_bDepth_le rest h
  | some t :: rest, φ, h => by
      dsimp only [forestForm, BForm.bDepth]
      rcases List.mem_append.mp h with ht | hrest
      · exact le_trans (t.mem_bDepth_le_toForm ht) (le_trans (le_max_left _ _) (le_succ _))
      · exact le_trans (mem_forestLeaves_bDepth_le rest hrest) (le_trans (le_max_right _ _) (le_succ _))

/-- Tree-size bound for `tfForestProj` using the strictly decreasing potential
`r + 2 * F.length + 1`: `O((r + 2 * F.length + 1) * (forestForm F).bSize)`. -/
theorem tfForestProj_size : ∀ (r : Nat) (F : BalForest) (φ : BForm),
    forestWellRanked r F → (h : φ ∈ forestLeaves F) →
    (tfForestProj F φ h).treeSize ≤ (r + 2 * F.length + 1) * (35 * (forestForm F).bSize + 30)
  | _, [], _, _, h => by cases h
  | r, none :: rest, φ, hwr, h => by
      dsimp only [tfForestProj, forestForm, List.length_cons]
      exact le_trans (tfForestProj_size (r + 1) rest φ hwr h) (mul_le_mul_right _ (by simp +arith only))
  | r, some t :: rest, φ, ⟨ht_h, hrest_wr⟩, h => by
      dsimp only [tfForestProj]
      let T := t.toForm; let R := forestForm rest
      split
      · rename_i ht
        have hproj := tfBalTreeProj_size t φ ht; rw [ht_h] at hproj
        have h1 := le_trans hproj (mul_le_mul (by simp +arith only : r + 1 ≤ r + 2 * rest.length + 2)
          (by simp +arith only : 25 * T.bSize + 20 ≤ 35 * (T.bSize + R.bSize + 1) + 30))
        have h2 := syl_sz (p₁ := .ax (.axAndEL T R)) (le_refl _) h1
        dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, forestForm, List.length_cons, BForm.bSize] at h2 ⊢
        rw [show r + 2 * (rest.length + 1) + 1 = (r + 2 * rest.length + 2) + 1 from by simp +arith only,
          Nat.add_mul, Nat.one_mul]
        exact le_trans h2 (le_trans (add_le_add_right (add_le_add_left
          (mul_le_mul_left 7 (mem_forestLeaves_bSize_le (some t :: rest) h)) _) 16)
          (by dsimp only [forestForm, BForm.bSize]; simp +arith only [Nat.mul_add]))
      · rename_i ht
        have hrest : φ ∈ forestLeaves rest := (List.mem_append.mp h).resolve_left ht
        have h1 := le_trans (tfForestProj_size (r + 1) rest φ hrest_wr hrest) (mul_le_mul
          (by simp +arith only : r + 1 + 2 * rest.length + 1 ≤ r + 2 * rest.length + 2)
          (by simp +arith only : 35 * R.bSize + 30 ≤ 35 * (T.bSize + R.bSize + 1) + 30))
        have h2 := syl_sz (p₁ := .ax (.axAndER T R)) (le_refl _) h1
        dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, forestForm, List.length_cons, BForm.bSize] at h2 ⊢
        rw [show r + 2 * (rest.length + 1) + 1 = (r + 2 * rest.length + 2) + 1 from by simp +arith only,
          Nat.add_mul, Nat.one_mul]
        exact le_trans h2 (le_trans (add_le_add_right (add_le_add_left
          (mul_le_mul_left 7 (mem_forestLeaves_bSize_le rest hrest)) _) 16)
          (by simp +arith only [Nat.mul_add]))

/-- Depth bound for `tfForestProj`: `≤ (forestForm F).bDepth + 4`. -/
theorem tfForestProj_depth : ∀ (F : BalForest) (φ : BForm) (h : φ ∈ forestLeaves F),
    (tfForestProj F φ h).treeMaxDepth ≤ (forestForm F).bDepth + 4
  | [], _, h => by cases h
  | none :: rest, φ, h => tfForestProj_depth rest φ h
  | some t :: rest, φ, h => by
      dsimp only [tfForestProj, forestForm, BForm.bDepth]
      let D := max t.toForm.bDepth (forestForm rest).bDepth + 1
      have htD : t.toForm.bDepth ≤ D := le_trans (le_max_left _ _) (le_succ _)
      have hrD : (forestForm rest).bDepth ≤ D := le_trans (le_max_right _ _) (le_succ _)
      have htB : DB t.toForm.bDepth 4 (D + 4) := @db_m _ _ _ _ htD (le_refl _)
      have hrB : DB (forestForm rest).bDepth 4 (D + 4) := @db_m _ _ _ _ hrD (le_refl _)
      split
      · rename_i ht
        exact syl_d (d_axAndEL htB hrB) (le_trans (tfBalTreeProj_depth t φ ht) (add_le_add_right htD 4))
          (d_and htB hrB) htB (add_le_m (le_trans (t.mem_bDepth_le_toForm ht) htD) rfl (le_refl _))
      · rename_i ht
        have hrest : φ ∈ forestLeaves rest := (List.mem_append.mp h).resolve_left ht
        exact syl_d (d_axAndER htB hrB) (le_trans (tfForestProj_depth rest φ hrest) (add_le_add_right hrD 4))
          (d_and htB hrB) hrB
          (add_le_m (le_trans (mem_forestLeaves_bDepth_le rest hrest) hrD) rfl (le_refl _))

/-- Tree-like proof of incremental binary-counter push:
`⊢ (forestForm F ∧ t.toForm) → forestForm (forestPushTree t F)`. -/
def tfForestPushTree : (t : BalTree) → (F : BalForest) →
    TreeFregeProof (.imp (.and (forestForm F) t.toForm) (forestForm (forestPushTree t F)))
  | t, [] => tfAndComm .top t.toForm
  | t, none :: rest => tfAndComm (forestForm rest) t.toForm
  | t, some u :: rest => tfSyl (tfAndRotate u.toForm (forestForm rest) t.toForm)
        (tfForestPushTree (.node u t) rest)

/-- Formula-size invariant under `forestPushTree`:
`(forestForm (forestPushTree t F)).bSize ≤ (forestForm F).bSize + t.toForm.bSize + 1`. -/
theorem bSize_forestForm_pushTree_le (t : BalTree) (F : BalForest) :
    (forestForm (forestPushTree t F)).bSize ≤ (forestForm F).bSize + t.toForm.bSize + 1 := by
  induction F generalizing t with
  | nil => dsimp only [forestPushTree, forestForm, BForm.bSize]; simp +arith only
  | cons slot rest ih =>
      cases slot with
      | none =>
          dsimp only [forestPushTree, forestForm, BForm.bSize]
          rw [Nat.add_comm t.toForm.bSize]
          exact le_refl _
      | some u =>
          dsimp only [forestPushTree, forestForm]
          have h := ih (.node u t)
          dsimp only [BalTree.toForm, BForm.bSize] at h ⊢
          exact le_trans h (Nat.le_of_eq (by simp +arith only))

/-- Tree-size bound for `tfForestPushTree`:
`O((F.length + 1) * ((forestForm F).bSize + t.toForm.bSize))`. -/
theorem tfForestPushTree_size : ∀ (t : BalTree) (F : BalForest),
    (tfForestPushTree t F).treeSize ≤ (F.length + 1) * (250 * ((forestForm F).bSize + t.toForm.bSize) + 450)
  | t, [] => by
      dsimp only [tfForestPushTree, forestPushTree, forestForm, List.length_nil]
      exact le_trans (tfAndComm_size .top t.toForm) (by simp +arith only [BForm.bSize, Nat.mul_add])
  | t, none :: rest => by
      dsimp only [tfForestPushTree, forestPushTree, forestForm, List.length_cons]
      refine le_trans (tfAndComm_size (forestForm rest) t.toForm) (le_trans ?_
        (mul_le_mul_right _ (Nat.le_add_left 1 (rest.length + 1))))
      simp +arith only [Nat.mul_add]
  | t, some u :: rest => by
      dsimp only [tfForestPushTree]
      have ih := tfForestPushTree_size (.node u t) rest
      have hrot := tfAndRotate_size u.toForm (forestForm rest) t.toForm
      dsimp only [forestPushTree, forestForm, BalTree.toForm, BForm.bSize] at ih ⊢
      rw [show (forestForm rest).bSize + (u.toForm.bSize + t.toForm.bSize + 1) =
        u.toForm.bSize + (forestForm rest).bSize + 1 + t.toForm.bSize from by simp +arith only] at ih
      have h1 := syl_sz hrot ih
      dsimp only [forestPushTree, forestForm, BalTree.toForm, List.length_cons, BForm.bSize] at h1 ⊢
      rw [Nat.add_mul, Nat.one_mul]
      exact le_trans h1 (le_trans (add_le_add_right (add_le_add_left
        (mul_le_mul_left 7 (bSize_forestForm_pushTree_le (.node u t) rest)) _) 16)
        (by simp +arith only [BalTree.toForm, BForm.bSize, Nat.mul_add]))

/-- Helper: pushing `t` into `F` produces a forest formula at least as deep as `t.toForm`. -/
private theorem bDepth_toForm_le_forestPushTree (t : BalTree) (F : BalForest) :
    t.toForm.bDepth ≤ (forestForm (forestPushTree t F)).bDepth := by
  induction F generalizing t with
  | nil =>
      dsimp only [forestPushTree, forestForm, BForm.bDepth]
      exact le_trans (le_max_left _ _) (le_succ _)
  | cons slot rest ih =>
      cases slot with
      | none =>
          dsimp only [forestPushTree, forestForm, BForm.bDepth]
          exact le_trans (le_max_left _ _) (le_succ _)
      | some u =>
          dsimp only [forestPushTree, forestForm]
          have h := ih (.node u t)
          dsimp only [BalTree.toForm, BForm.bDepth] at h
          exact le_trans (le_trans (le_max_right _ _) (le_succ _)) h

/-- Depth bound for `tfForestPushTree`:
`≤ max (max (forestForm F).bDepth t.toForm.bDepth) (forestForm (forestPushTree t F)).bDepth + 14`. -/
theorem tfForestPushTree_depth : ∀ (t : BalTree) (F : BalForest),
    (tfForestPushTree t F).treeMaxDepth ≤ max (max (forestForm F).bDepth t.toForm.bDepth)
        (forestForm (forestPushTree t F)).bDepth + 14
  | t, [] => by
      dsimp only [tfForestPushTree, forestForm, forestPushTree, BForm.bDepth]
      have ht : t.toForm.bDepth + 6 ≤ max (max 0 t.toForm.bDepth) (max t.toForm.bDepth 0 + 1) + 14 :=
        add_le_m (le_max_l (le_max_right _ _)) rfl (le_refl _)
      exact andComm_d (d_bot_k (le_trans (Nat.le_add_left 6 t.toForm.bDepth) ht)) ht
  | t, none :: rest => by
      dsimp only [tfForestPushTree, forestForm, forestPushTree, BForm.bDepth]
      exact andComm_d (add_le_m (le_max_l (le_max_left _ _)) rfl (le_refl _))
        (add_le_m (le_max_l (le_max_right _ _)) rfl (le_refl _))
  | t, some u :: rest => by
      dsimp only [tfForestPushTree]
      have ih := tfForestPushTree_depth (.node u t) rest
      have hsub := bDepth_toForm_le_forestPushTree (.node u t) rest
      dsimp only [forestPushTree, forestForm, BalTree.toForm, BForm.bDepth] at ih hsub ⊢
      let D := max (max (max u.toForm.bDepth (forestForm rest).bDepth + 1) t.toForm.bDepth)
        (forestForm (forestPushTree (.node u t) rest)).bDepth
      have hm : ∀ x, x ≤ D → DB x 14 (D + 14) := fun _ hx => @db_m _ _ _ _ hx (le_refl _)
      have hu := @hm _ (le_trans (le_trans (le_max_left _ _) (le_succ _))
        (le_max_l (le_max_left _ _)))
      have hr := @hm _ (le_trans (le_trans (le_max_right _ _) (le_succ _))
        (le_max_l (le_max_left _ _)))
      have ht := @hm _ (le_max_l (le_max_right _ _))
      have hF' := @hm _ (le_max_right _ _)
      have hmut := @hm _ (le_trans hsub (le_max_right _ _))
      have hp := le_trans ih (max_add_le_of (max_add_le_of hr hmut) hF')
      have hrot := le_trans (tfAndRotate_depth _ _ _) (max_add_le_of hu (max_add_le_of hr ht))
      exact syl_d hrot hp (d_and (d_and hu hr) ht) (d_and hr (d_and hu ht)) hF'

attribute [irreducible] tfBalTreeProj tfForestProj tfForestPushTree

/-- Public `balAnd` projection theorem: for any `φ ∈ L`, constructs a tree-like proof
`⊢ balAnd L → φ` of size `O((Nat.log2 L.length + 1) * ∑ bSize)`. -/
def treeFrege_balAnd_proj (L : List BForm) (φ : BForm) (h : φ ∈ L) :
    TreeFregeProof (.imp (balAnd L) φ) :=
  tfForestProj (balAndForest L) φ ((balAndForest_invariants L).2.2.2.2 φ |>.mpr h)

/-- Public `balAnd` incremental introduction theorem: constructs a tree-like proof
`⊢ (balAnd L ∧ x) → balAnd (L ++ [x])`. -/
def treeFrege_balAnd_intro (L : List BForm) (x : BForm) :
    TreeFregeProof (.imp (.and (balAnd L) x) (balAnd (L ++ [x]))) := by
  have heq : balAnd (L ++ [x]) = forestForm (forestPush x (balAndForest L)) := by
    simp [balAnd, balAndForest, List.foldl_append]
  rw [heq]
  exact tfForestPushTree (.leaf x) (balAndForest L)

/-! ## Section 5: Theorem 1 — Krajíček (1994) Theorem 4.4.8 (`TreeFrege ≡_p DAGFrege`) -/

/-- State maintained across the prefix induction of Krajíček's DAG-to-Tree Frege compiler. -/
structure DagToTreeState (steps : List DAGStep) (k : Nat) where
  forest : BalForest
  proof : TreeFregeProof (forestForm forest)
  wellRanked : forestWellRanked 0 forest
  trimmed : forestTrimmed forest
  binVal_eq : forestBinVal 0 forest = k
  sizeSum_eq : forestLeafSizeSum forest = (((steps.take k).map DAGStep.formula).map BForm.bSize).sum
  maxDepth_le : forestMaxLeafDepth forest ≤
    ((steps.take k).map DAGStep.formula).foldl (fun acc ψ => max acc ψ.bDepth) 0
  mem_prefix : ∀ (j : Nat), j < k → (hj' : j < steps.length) →
    (steps[j]).formula ∈ forestLeaves forest

/-- Initial `DagToTreeState` at prefix `k = 0`: empty forest proved by `axTop`. -/
def dagToTreeInit (steps : List DAGStep) : DagToTreeState steps 0 where
  forest := []
  proof := .ax .axTop
  wellRanked := trivial
  trimmed := trivial
  binVal_eq := rfl
  sizeSum_eq := rfl
  maxDepth_le := le_refl 0
  mem_prefix := fun _ hj _ => absurd hj (Nat.not_lt_zero _)

/-- Helper: `(a * n) * (b * n) = (a * b) * n ^ 2`. -/
theorem mul_sq_assoc (a b n : Nat) : (a * n) * (b * n) = (a * b) * n ^ 2 := by
  rw [Nat.pow_two, Nat.mul_assoc, Nat.mul_left_comm n b n, ← Nat.mul_assoc]

/-- Witness for a Modus Ponens step at line `k` of a valid DAG derivation: extracts the
antecedent `ant` and membership proofs of `ant → L_k` and `ant` in the prefix forest. -/
private structure DAGMPPremises (F : BalForest) (concl : BForm) where
  ant : BForm
  memImp : (.imp ant concl) ∈ forestLeaves F
  memAnt : ant ∈ forestLeaves F

/-- Constructive extraction of Modus Ponens premises for step `k`. -/
private def extractDAGMP (steps : List DAGStep) (hv : DAGStepsValid steps) (k : Nat)
    (hk : k < steps.length) (st : DagToTreeState steps k)
    (i j : Nat) (concl : BForm) (hs : steps[k] = .mp i j concl) :
    DAGMPPremises st.forest concl := by
  have hvalid := hv k hk
  rw [hs] at hvalid; dsimp only [DAGStep.isValid] at hvalid
  have get_lt {m f} (hm : ((steps.take k).map DAGStep.formula)[m]? = some f) :
      m < k ∧ (steps[m]'(Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by
        have h := (List.getElem?_eq_some_iff.mp hm).1
        simp only [List.length_map, List.length_take] at h; exact h) (Nat.min_le_left _ _))
        (Nat.le_of_lt hk))).formula = f := by
    have h := List.getElem?_eq_some_iff.mp hm
    simp only [List.length_map, List.length_take, List.getElem_map, List.getElem_take] at h
    exact ⟨Nat.lt_of_lt_of_le h.1 (Nat.min_le_left _ _), h.2⟩
  cases hi : ((steps.take k).map DAGStep.formula)[i]? with
  | none => rw [hi] at hvalid; simp at hvalid
  | some fi =>
      rw [hi] at hvalid
      cases hj : ((steps.take k).map DAGStep.formula)[j]? with
      | none => rw [hj] at hvalid; simp at hvalid
      | some fj =>
          rw [hj] at hvalid
          cases fi with
          | imp ant c =>
              simp only [decide_eq_true_eq] at hvalid
              obtain ⟨hant, hc⟩ := hvalid
              obtain ⟨hi_lt, hi_eq⟩ := get_lt hi
              obtain ⟨hj_lt, hj_eq⟩ := get_lt hj
              exact ⟨ant,
                Eq.mp (congrArg (fun f => f ∈ forestLeaves st.forest)
                  (hi_eq.trans (congrArg (BForm.imp ant) hc)))
                  (st.mem_prefix i hi_lt (Nat.lt_trans hi_lt hk)),
                Eq.mp (congrArg (fun f => f ∈ forestLeaves st.forest) (hj_eq.trans hant.symm))
                  (st.mem_prefix j hj_lt (Nat.lt_trans hj_lt hk))⟩
          | var _ | bot | top | neg _ | and _ _ | or _ _ => simp at hvalid

/-- Helper: derive `forestForm F → s.formula` for a given step `s` with `steps[k] = s`. -/
private def dagToTreeStepImpAux (steps : List DAGStep) (hv : DAGStepsValid steps) (k : Nat)
    (hk : k < steps.length) (st : DagToTreeState steps k) :
    (s : DAGStep) → steps[k] = s → TreeFregeProof (.imp (forestForm st.forest) s.formula)
  | .ax a, _ => tfWeaken (forestForm st.forest) (.ax a)
  | .mp i j concl, hs =>
      let w := extractDAGMP steps hv k hk st i j concl hs
      tfMP_under (tfForestProj st.forest (.imp w.ant concl) w.memImp)
        (tfForestProj st.forest w.ant w.memAnt)

/-- Helper: extract the `h_imp` derivation of `forestForm F → L_k` cleanly for modularity. -/
def dagToTreeStepImp (steps : List DAGStep) (hv : DAGStepsValid steps) (k : Nat)
    (hk : k < steps.length) (st : DagToTreeState steps k) :
    TreeFregeProof (.imp (forestForm st.forest) (steps[k]).formula) :=
  dagToTreeStepImpAux steps hv k hk st steps[k] rfl

/-- Sum of formula sizes of any prefix `steps.take k` is `≤` total sum across `steps`. -/
private theorem take_dagSteps_bSize_sum_le (steps : List DAGStep) (k : Nat) :
    (((steps.take k).map DAGStep.formula).map BForm.bSize).sum ≤
      ((steps.map DAGStep.formula).map BForm.bSize).sum := by
  have h1 := congrArg (fun l => ((l.map DAGStep.formula).map BForm.bSize).sum)
    (List.take_append_drop k steps)
  simp only [List.map_append, List.sum_append] at h1
  rw [← h1]; exact Nat.le_add_right _ _

/-- Length of `steps` is `≤` sum of formula sizes across `steps`. -/
private theorem dagSteps_length_le_sum : ∀ l : List DAGStep,
    l.length ≤ ((l.map DAGStep.formula).map BForm.bSize).sum
  | [] => le_refl 0
  | x :: xs => by
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      exact le_trans (add_le_add_right (dagSteps_length_le_sum xs) 1)
        (le_trans (add_le_add_left x.formula.bSize_pos _) (Nat.le_of_eq (Nat.add_comm _ _)))
private theorem st_forest_bSize_le {steps : List DAGStep} {k : Nat} (st : DagToTreeState steps k) :
    (forestForm st.forest).bSize ≤ 2 * ((steps.map DAGStep.formula).map BForm.bSize).sum + 1 := by
  have h1 := bSize_forestForm_le st.forest
  rw [st.sizeSum_eq] at h1
  exact le_trans h1 (add_le_add_right (mul_le_mul_left 2 (take_dagSteps_bSize_sum_le steps k)) 1)
private theorem st_forest_len_le {steps : List DAGStep} {k : Nat} (hk : k < steps.length)
    (st : DagToTreeState steps k) :
    st.forest.length ≤ ((steps.map DAGStep.formula).map BForm.bSize).sum + 1 := by
  have h1 := forestLength_le_log2 st.forest st.trimmed
  rw [st.binVal_eq] at h1
  exact le_trans h1 (add_le_add_right (le_trans (Nat.log2_le_self k)
    (le_trans (Nat.le_of_lt hk) (dagSteps_length_le_sum steps))) 1)
private theorem proj_sq_bound {L B S : Nat} (hL : L ≤ S + 1) (hB : B ≤ 2 * S + 1) :
    (0 + 2 * L + 1) * (35 * B + 30) ≤ 240 * (S + 1) ^ 2 := by
  have h3 := mul_le_mul (le_trans (add_le_add_right (add_le_add_left (mul_le_mul_left 2 hL) 0) 1)
      (by simp +arith only : 0 + 2 * (S + 1) + 1 ≤ 3 * (S + 1)))
    (le_trans (add_le_add_right (mul_le_mul_left 35 hB) 30)
      (by simp +arith only : 35 * (2 * S + 1) + 30 ≤ 80 * (S + 1)))
  exact le_trans h3 (Nat.le_of_eq (mul_sq_assoc 3 80 (S + 1)))
private theorem dagToTreeStepImpAux_size_le (steps : List DAGStep) (hv : DAGStepsValid steps)
    (k : Nat) (hk : k < steps.length) (st : DagToTreeState steps k)
    (s : DAGStep) (hs : steps[k] = s) :
    let S := ((steps.map DAGStep.formula).map BForm.bSize).sum
    (dagToTreeStepImpAux steps hv k hk st s hs).treeSize ≤ 600 * (S + 1) ^ 2 := by
  intro S
  have hLk_le : s.formula.bSize ≤ S := by
    rw [← hs]
    exact nat_le_sum_of_mem
      (List.mem_map.mpr ⟨(steps[k]).formula, List.mem_map.mpr ⟨steps[k], List.getElem_mem hk, rfl⟩, rfl⟩)
  have hF_sz : (forestForm st.forest).bSize ≤ 2 * S + 1 := st_forest_bSize_le st
  have hF_len : st.forest.length ≤ S + 1 := st_forest_len_le hk st
  have hlin : S + 1 ≤ (S + 1) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right (S + 1) (Nat.succ_pos S)
  cases s with
  | ax a =>
      dsimp only [dagToTreeStepImpAux, DAGStep.formula] at hLk_le ⊢
      have hwe := tfWeaken_size (forestForm st.forest) (.ax a)
      dsimp only [TreeFregeProof.treeSize] at hwe
      exact le_trans hwe (le_trans (add_le_add_right (add_le_add (add_le_add
        hLk_le (mul_le_mul_left 2 hF_sz)) (mul_le_mul_left 3 hLk_le)) 3)
        (le_trans (by simp +arith only) (mul_le_mul_left 600 hlin)))
  | mp i j concl =>
      dsimp only [dagToTreeStepImpAux, DAGStep.formula] at hLk_le ⊢
      let w := extractDAGMP steps hv k hk st i j concl hs
      have hpm := proj_sq_bound hF_len hF_sz
      have hmp := mp_under_sz
        (le_trans (tfForestProj_size 0 st.forest (.imp w.ant concl) st.wellRanked w.memImp) hpm)
        (le_trans (tfForestProj_size 0 st.forest w.ant st.wellRanked w.memAnt) hpm)
      have hant := le_trans (mem_forestLeaves_bSize_le st.forest w.memAnt) hF_sz
      have hbody := add_le_add_right (add_le_add (add_le_add
        (add_le_add_left (mul_le_mul_left 6 hF_sz) (240 * (S + 1) ^ 2 + 240 * (S + 1) ^ 2))
        (mul_le_mul_left 4 hant)) (mul_le_mul_left 4 hLk_le)) 10
      exact le_trans hmp (le_trans hbody (le_trans (by simp +arith only [Nat.mul_add] :
          _ ≤ 480 * (S + 1) ^ 2 + 120 * (S + 1))
        (le_trans (add_le_add_left (mul_le_mul_left 120 hlin) _) (by simp +arith only))))

/-- Size bound for `dagToTreeStepImp`: `≤ 600 * (S + 1) ^ 2`. -/
theorem dagToTreeStepImp_size_le (steps : List DAGStep) (hv : DAGStepsValid steps) (k : Nat)
    (hk : k < steps.length) (st : DagToTreeState steps k) :
    let S := ((steps.map DAGStep.formula).map BForm.bSize).sum
    (dagToTreeStepImp steps hv k hk st).treeSize ≤ 600 * (S + 1) ^ 2 :=
  dagToTreeStepImpAux_size_le steps hv k hk st steps[k] rfl
private theorem dagToTreeStepImpAux_depth_le (steps : List DAGStep) (hv : DAGStepsValid steps)
    (k : Nat) (hk : k < steps.length) (st : DagToTreeState steps k)
    (s : DAGStep) (hs : steps[k] = s) :
    (dagToTreeStepImpAux steps hv k hk st s hs).treeMaxDepth ≤
      max (forestForm st.forest).bDepth s.formula.bDepth + 4 := by
  have hF : (forestForm st.forest).bDepth ≤ max (forestForm st.forest).bDepth s.formula.bDepth :=
    le_max_left _ _
  have hsD : s.formula.bDepth ≤ max (forestForm st.forest).bDepth s.formula.bDepth :=
    le_max_right _ _
  cases s with
  | ax a =>
      dsimp only [dagToTreeStepImpAux, DAGStep.formula] at hsD ⊢
      exact weaken_d (le_trans hsD (Nat.le_add_right _ 4)) (add_le_m hF rfl (le_refl _)) (add_le_m hsD rfl (le_refl _))
  | mp i j concl =>
      dsimp only [dagToTreeStepImpAux, DAGStep.formula] at hsD ⊢
      let w := extractDAGMP steps hv k hk st i j concl hs
      have hpi := le_trans (tfForestProj_depth st.forest (.imp w.ant concl) w.memImp) (add_le_add_right hF 4)
      have hpj := le_trans (tfForestProj_depth st.forest w.ant w.memAnt) (add_le_add_right hF 4)
      exact mp_under_d hpi hpj (add_le_m hF rfl (le_refl _))
        (add_le_m (le_trans (mem_forestLeaves_bDepth_le st.forest w.memAnt) hF) rfl (le_refl _))
        (add_le_m hsD rfl (le_refl _))

/-- Depth bound for `dagToTreeStepImp`:
`≤ max (forestForm st.forest).bDepth (steps[k]).formula.bDepth + 4`. -/
theorem dagToTreeStepImp_depth_le (steps : List DAGStep) (hv : DAGStepsValid steps) (k : Nat)
    (hk : k < steps.length) (st : DagToTreeState steps k) :
    (dagToTreeStepImp steps hv k hk st).treeMaxDepth ≤
      max (forestForm st.forest).bDepth (steps[k]).formula.bDepth + 4 :=
  dagToTreeStepImpAux_depth_le steps hv k hk st steps[k] rfl

attribute [irreducible] dagToTreeStepImp

/-- Clean version of `dagToTreeStep` delegating the premise-to-line step to `dagToTreeStepImp`. -/
def dagToTreeStepClean (steps : List DAGStep) (hv : DAGStepsValid steps) (k : Nat)
    (hk : k < steps.length) (st : DagToTreeState steps k) :
    DagToTreeState steps (k + 1) :=
  let Lk := (steps[k]).formula
  let F := st.forest
  let h_imp := dagToTreeStepImp steps hv k hk st
  let h_step : TreeFregeProof (.imp (forestForm F) (forestForm (forestPush Lk F))) :=
    tfSyl (tfAndI_under (tfId (forestForm F)) h_imp) (tfForestPushTree (.leaf Lk) F)
  { forest := forestPush Lk F
    proof := .mp h_step st.proof
    wellRanked := forestPushTree_wellRanked 0 (.leaf Lk) F rfl st.wellRanked
    trimmed := forestPushTree_trimmed (.leaf Lk) F st.trimmed
    binVal_eq := by
      dsimp only [forestPush]
      rw [forestBinVal_pushTree, st.binVal_eq]; simp only [Nat.pow_zero]; exact Nat.add_comm 1 k
    sizeSum_eq := by
      dsimp only [forestPush]
      rw [forestLeafSizeSum_pushTree, st.sizeSum_eq]
      dsimp only [BalTree.leafSizeSum]
      rw [List.take_succ_eq_append_getElem hk, List.map_append, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      dsimp only [Lk]; exact Nat.add_comm _ _
    maxDepth_le := by
      dsimp only [forestPush, F]
      rw [forestMaxLeafDepth_pushTree]
      dsimp only [BalTree.maxLeafDepth]
      rw [List.take_succ_eq_append_getElem hk, List.map_append, List.foldl_append]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
      dsimp only [Lk]
      exact Nat.max_le.mpr ⟨le_max_right _ _, le_trans st.maxDepth_le (le_max_left _ _)⟩
    mem_prefix := fun j hj hj' => by
      rw [mem_forestLeaves_push]
      by_cases hjk : j = k
      · subst hjk; exact Or.inl rfl
      · exact Or.inr (st.mem_prefix j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjk) hj') }

/-- Tree-size increase of one `dagToTreeStepClean`: `≤ st.proof.treeSize + 3000 * (S + 1) ^ 2`. -/
theorem dagToTreeStepClean_size_le (steps : List DAGStep) (hv : DAGStepsValid steps) (k : Nat)
    (hk : k < steps.length) (st : DagToTreeState steps k) :
    let S := ((steps.map DAGStep.formula).map BForm.bSize).sum
    (dagToTreeStepClean steps hv k hk st).proof.treeSize ≤ st.proof.treeSize + 3000 * (S + 1) ^ 2 := by
  intro S
  let F := forestForm st.forest
  let L := (steps[k]).formula
  let P := forestForm (forestPushTree (.leaf L) st.forest)
  have hLk_le : L.bSize ≤ S := nat_le_sum_of_mem
    (List.mem_map.mpr ⟨L, List.mem_map.mpr ⟨steps[k], List.getElem_mem hk, rfl⟩, rfl⟩)
  have hF_sz : F.bSize ≤ 2 * S + 1 := st_forest_bSize_le st
  have hpush_sz : P.bSize ≤ F.bSize + L.bSize + 1 :=
    bSize_forestForm_pushTree_le (.leaf L) st.forest
  have hpush_S : P.bSize ≤ 3 * S + 2 :=
    le_trans hpush_sz (le_trans (add_le_add_right (add_le_add hF_sz hLk_le) 1) (by simp +arith only))
  have hpt := tfForestPushTree_size (.leaf L) st.forest
  dsimp only [forestPush, BalTree.toForm] at hpt
  have hpt' := le_trans hpt (le_trans (mul_le_mul (le_trans (add_le_add_right (st_forest_len_le hk st) 1)
      (by simp +arith only : S + 1 + 1 ≤ 2 * (S + 1)))
    (le_trans (add_le_add_right (mul_le_mul_left 250 (add_le_add hF_sz hLk_le)) 450)
      (by simp +arith only : 250 * (2 * S + 1 + S) + 450 ≤ 800 * (S + 1))))
    (Nat.le_of_eq (mul_sq_assoc 2 800 (S + 1))))
  have hlin : S + 1 ≤ (S + 1) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right (S + 1) (Nat.succ_pos S)
  dsimp only [dagToTreeStepClean, TreeFregeProof.treeSize, forestPush]
  have hsyl := syl_sz (andI_under_sz (tfId_size F) (dagToTreeStepImp_size_le steps hv k hk st)) hpt'
  dsimp only [BForm.bSize] at hsyl
  have hrem : 8 * P.bSize + 79 * F.bSize + 35 * L.bSize + 103 ≤ 800 * (S + 1) ^ 2 :=
    le_trans (add_le_add_right (add_le_add (add_le_add (mul_le_mul_left 8 hpush_S)
      (mul_le_mul_left 79 hF_sz)) (mul_le_mul_left 35 hLk_le)) 103)
      (le_trans (by simp +arith only) (mul_le_mul_left 800 hlin))
  refine le_trans (add_le_add_right (add_le_add (le_refl _) hsyl) st.proof.treeSize) ?_
  refine le_trans (by simp +arith only [Nat.mul_add] :
    _ ≤ (8 * P.bSize + 79 * F.bSize + 35 * L.bSize + 103) + 2200 * (S + 1) ^ 2 + st.proof.treeSize) ?_
  exact le_trans (add_le_add_right (add_le_add_right hrem _) _) (by simp +arith only)
private theorem st_forest_bDepth_le {steps : List DAGStep} {k : Nat} (hk : k ≤ steps.length)
    (st : DagToTreeState steps k) :
    (forestForm st.forest).bDepth ≤ (steps.map DAGStep.formula).foldl (fun acc ψ => max acc ψ.bDepth) 0 +
        2 * Nat.log2 (steps.length + 1) + 2 := by
  have h1 := bDepth_forestForm_le 0 st.forest st.wellRanked
  have h2 := forestLength_le_log2 st.forest st.trimmed
  rw [st.binVal_eq] at h2
  have hlog := nat_log2_mono (le_trans hk (le_succ _))
  have h3 := le_trans st.maxDepth_le (foldl_max_le_of_forall _ 0 _ (Nat.zero_le _) fun ψ hψ => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hψ
    exact bDepth_le_foldl_max _ (List.mem_map.mpr ⟨s, List.mem_of_mem_take hs, rfl⟩))
  exact le_trans h1 (le_trans (add_le_add (add_le_add_left (mul_le_mul_left 2
    (le_trans h2 (add_le_add_right hlog 1))) 0) h3) (by simp +arith only))

/-- Depth bound for `dagToTreeStepClean`. -/
theorem dagToTreeStepClean_depth_le (steps : List DAGStep) (hv : DAGStepsValid steps) (k : Nat)
    (hk : k < steps.length) (st : DagToTreeState steps k) :
    let D := (steps.map DAGStep.formula).foldl (fun acc ψ => max acc ψ.bDepth) 0
    (dagToTreeStepClean steps hv k hk st).proof.treeMaxDepth ≤
      max st.proof.treeMaxDepth (D + 2 * Nat.log2 (steps.length + 1) + 18) := by
  intro D
  let B := D + 2 * Nat.log2 (steps.length + 1); let M := max st.proof.treeMaxDepth (B + 18)
  let L := (steps[k]).formula; let F := forestForm st.forest
  let P := forestForm (forestPush L st.forest)
  have hB : B + 2 + 16 ≤ M := by simp only [Nat.add_assoc]; exact le_max_right _ _
  have hF : DB F.bDepth 16 M := @db_m _ _ _ _ (st_forest_bDepth_le (Nat.le_of_lt hk) st) hB
  have hF' : DB P.bDepth 16 M := @db_m _ _ _ _ (st_forest_bDepth_le hk (dagToTreeStepClean steps hv k hk st)) hB
  have hL : DB L.bDepth 18 M := @db_m _ _ _ _ (le_trans (bDepth_le_foldl_max _
    (List.mem_map.mpr ⟨steps[k], List.getElem_mem hk, rfl⟩)) (Nat.le_add_right _ _)) (le_max_right _ _)
  have himp := le_trans (dagToTreeStepImp_depth_le steps hv k hk st) (max_add_le_of hF hL)
  have hand := andI_under_d (le_trans (tfId_depth _) hF) himp hF hF hL
  have hpt := le_trans (tfForestPushTree_depth (.leaf L) st.forest) (max_add_le_of (max_add_le_of hF hL) hF')
  have hsyl := syl_d hand hpt hF (d_and hF hL) hF'
  dsimp only [dagToTreeStepClean, TreeFregeProof.treeMaxDepth]
  exact max_le_of (hF' (j := 0)) (max_le_of hsyl (le_max_left _ _))

/-- Iterate `dagToTreeStepClean` across lines `0 .. m - 1` of a valid DAG derivation. -/
def dagToTreeRun (steps : List DAGStep) (hv : DAGStepsValid steps) :
    (m : Nat) → m ≤ steps.length → DagToTreeState steps m
  | 0, _ => dagToTreeInit steps
  | m + 1, hm => dagToTreeStepClean steps hv m (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm)
        (dagToTreeRun steps hv m (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm)))

/-- Tree-size bound after `m` prefix steps: `≤ 1 + m * (3000 * (S + 1) ^ 2)`. -/
theorem dagToTreeRun_size_le (steps : List DAGStep) (hv : DAGStepsValid steps) :
    ∀ (m : Nat) (hm : m ≤ steps.length),
      let S := ((steps.map DAGStep.formula).map BForm.bSize).sum
      (dagToTreeRun steps hv m hm).proof.treeSize ≤ 1 + m * (3000 * (S + 1) ^ 2)
  | 0, _ => by dsimp only [dagToTreeRun, dagToTreeInit, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; simp
  | m + 1, hm => by
      dsimp only [dagToTreeRun]
      have hmlt := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm
      have ih := dagToTreeRun_size_le steps hv m (Nat.le_of_lt hmlt)
      have hst := dagToTreeStepClean_size_le steps hv m hmlt (dagToTreeRun steps hv m (Nat.le_of_lt hmlt))
      dsimp only at ih hst ⊢; rw [Nat.add_mul, Nat.one_mul]
      exact le_trans hst (le_trans (add_le_add_right ih _) (Nat.le_of_eq (Nat.add_assoc _ _ _)))

/-- Depth bound after `m` prefix steps:
`≤ D + 2 * Nat.log2 (steps.length + 1) + 18`. -/
theorem dagToTreeRun_depth_le (steps : List DAGStep) (hv : DAGStepsValid steps) :
    ∀ (m : Nat) (hm : m ≤ steps.length),
      let D := (steps.map DAGStep.formula).foldl (fun acc ψ => max acc ψ.bDepth) 0
      (dagToTreeRun steps hv m hm).proof.treeMaxDepth ≤ D + 2 * Nat.log2 (steps.length + 1) + 18
  | 0, _ => Nat.zero_le _
  | m + 1, hm => by
      dsimp only [dagToTreeRun]
      have hmlt := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm
      have ih := dagToTreeRun_depth_le steps hv m (Nat.le_of_lt hmlt)
      have hst := dagToTreeStepClean_depth_le steps hv m hmlt (dagToTreeRun steps hv m (Nat.le_of_lt hmlt))
      dsimp only at ih hst ⊢; exact le_trans hst (max_le_of ih (le_refl _))

private theorem dag_last_lt {φ : BForm} (π : DAGFregeProof φ) :
    π.steps.length - 1 < π.steps.length :=
  Nat.sub_lt (list_length_pos_of_ne_nil π.nonempty) Nat.zero_lt_one

private theorem dag_last_eq {φ : BForm} (π : DAGFregeProof φ) :
    (π.steps[π.steps.length - 1]'(dag_last_lt π)).formula = φ := by
  rw [← List.getLast_eq_getElem π.nonempty, π.concl_eq]

private theorem dag_last_mem {φ : BForm} (π : DAGFregeProof φ) :
    φ ∈ forestLeaves (dagToTreeRun π.steps π.valid π.steps.length (le_refl _)).forest := by
  have h := (dagToTreeRun π.steps π.valid π.steps.length (le_refl _)).mem_prefix _
    (dag_last_lt π) (dag_last_lt π)
  rwa [dag_last_eq π] at h

/-- **Krajíček (1994) Theorem 4.4.8 Compiler (`dagToTreeFrege`):**
Transforms any `DAGFregeProof φ` into a `TreeFregeProof φ` by compiling the balanced prefix
conjunction forest `F_s` in a single tree-like pass (using each `P_{k-1}` once) and projecting
the final formula `φ`. -/
def dagToTreeFrege {φ : BForm} (π : DAGFregeProof φ) : TreeFregeProof φ :=
  .mp (tfForestProj _ φ (dag_last_mem π))
    (dagToTreeRun π.steps π.valid π.steps.length (le_refl _)).proof

/-- **Theorem 1 (Krajíček 1994, Theorem 4.4.8 — Cubic Tree-Size Bound):**
Every `DAGFregeProof φ` of symbol size `S = π.dagSize` compiles constructively into a
`TreeFregeProof φ` of tree size `≤ 3500 * (π.dagSize + 1) ^ 3`. -/
theorem treeFrege_p_simulates_dagFrege {φ : BForm} (π : DAGFregeProof φ) :
    (dagToTreeFrege π).treeSize ≤ 3500 * (π.dagSize + 1) ^ 3 := by
  dsimp only [dagToTreeFrege, TreeFregeProof.treeSize]
  let st := dagToTreeRun π.steps π.valid π.steps.length (le_refl _)
  have hlen := π.length_le_dagSize
  have hF_sz : (forestForm st.forest).bSize ≤ 2 * π.dagSize + 1 := by
    have h1 := bSize_forestForm_le st.forest
    rw [st.sizeSum_eq, List.take_length] at h1; exact h1
  have hF_len : st.forest.length ≤ π.dagSize + 1 := by
    have h1 := forestLength_le_log2 st.forest st.trimmed; rw [st.binVal_eq] at h1
    exact le_trans h1 (add_le_add_right (le_trans (Nat.log2_le_self π.steps.length) hlen) 1)
  have hsq : (π.dagSize + 1) ^ 2 ≤ (π.dagSize + 1) ^ 3 := by
    rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hlin := le_trans (by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) hsq
  have hrun_c : π.steps.length * (3000 * (π.dagSize + 1) ^ 2) ≤ 3000 * (π.dagSize + 1) ^ 3 :=
    have h2 : (π.dagSize + 1) * (3000 * (π.dagSize + 1) ^ 2) = 3000 * (π.dagSize + 1) ^ 3 := by
      rw [Nat.mul_left_comm, ← Nat.pow_succ']
    h2 ▸ mul_le_mul_right _ (le_trans hlen (le_succ _))
  refine le_trans (add_le_add (add_le_add (dag_last_eq π ▸ π.line_bSize_le_dagSize (dag_last_lt π))
    (le_trans (tfForestProj_size 0 st.forest φ st.wellRanked (dag_last_mem π)) (proj_sq_bound hF_len hF_sz)))
    (le_trans (dagToTreeRun_size_le π.steps π.valid π.steps.length (le_refl _)) (add_le_add_left hrun_c 1))) ?_
  exact le_trans (add_le_add (add_le_add (le_trans (Nat.le_add_right π.dagSize 1) hlin)
    (mul_le_mul_left 240 hsq)) (add_le_add_right (le_trans (Nat.le_add_left 1 π.dagSize) hlin)
      (3000 * (π.dagSize + 1) ^ 3))) (by simp +arith only)

/-- **Logarithmic Depth Preservation of `dagToTreeFrege`:**
`dagToTreeFrege π` adds only `2 * Nat.log2 (π.dagSize + 1) + 18` to the maximum formula depth,
so `O(log S)`-depth DAG Frege proofs compile to `O(log S)`-depth tree-like Frege proofs! -/
theorem dagToTreeFrege_depth_le {φ : BForm} (π : DAGFregeProof φ) :
    (dagToTreeFrege π).treeMaxDepth ≤ π.dagMaxDepth + 2 * Nat.log2 (π.dagSize + 1) + 18 := by
  dsimp only [dagToTreeFrege, TreeFregeProof.treeMaxDepth]
  let st := dagToTreeRun π.steps π.valid π.steps.length (le_refl _)
  have hlog : Nat.log2 (π.steps.length + 1) ≤ Nat.log2 (π.dagSize + 1) :=
    nat_log2_mono (add_le_add_right π.length_le_dagSize 1)
  have hF_d : (forestForm st.forest).bDepth ≤ π.dagMaxDepth + 2 * Nat.log2 (π.dagSize + 1) + 2 :=
    le_trans (st_forest_bDepth_le (le_refl _) st)
      (add_le_add_right (add_le_add_left (mul_le_mul_left 2 hlog) _) 2)
  let B := π.dagMaxDepth + 2 * Nat.log2 (π.dagSize + 1)
  have hproj' : (tfForestProj st.forest φ (dag_last_mem π)).treeMaxDepth ≤ B + 18 :=
    le_trans (tfForestProj_depth st.forest φ (dag_last_mem π))
      (le_trans (add_le_add_right hF_d 4) (by dsimp only [B]; simp +arith only))
  have hrun' : st.proof.treeMaxDepth ≤ B + 18 :=
    le_trans (dagToTreeRun_depth_le π.steps π.valid π.steps.length (le_refl _))
      (add_le_add_right (add_le_add_left (mul_le_mul_left 2 hlog) _) 18)
  refine max_le_of ?_ (max_le_of hproj' hrun')
  have hφ := π.bDepth_le_dagMaxDepth (dag_last_lt π)
  rw [dag_last_eq π] at hφ
  exact le_trans hφ (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 18))

/-- **Theorem 1 Synthesis (`TreeFrege ≡_p DAGFrege`, Krajíček 1994 Theorem 4.4.8):**
Tree-like Frege and DAG Frege polynomially simulate each other with explicit linear/cubic size
bounds and `O(log S)` depth overhead. -/
theorem treeFrege_p_equiv_dagFrege :
    (∀ {φ : BForm} (π : TreeFregeProof φ),
      ∃ π' : DAGFregeProof φ, π'.dagSize ≤ π.treeSize ∧ π'.dagMaxDepth ≤ π.treeMaxDepth) ∧
    (∀ {φ : BForm} (π : DAGFregeProof φ), ∃ π' : TreeFregeProof φ,
        π'.treeSize ≤ 3500 * (π.dagSize + 1) ^ 3 ∧
        π'.treeMaxDepth ≤ π.dagMaxDepth + 2 * Nat.log2 (π.dagSize + 1) + 18) :=
  ⟨fun π => dagFrege_p_simulates_treeFrege π,
   fun π => ⟨dagToTreeFrege π, treeFrege_p_simulates_dagFrege π, dagToTreeFrege_depth_le π⟩⟩

end PNP.FregeTreeAndDepth
