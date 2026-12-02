/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Propositional Deep Inference & Calculus of Structures (`KS`, `KS⁺`, `SKS`)

This module formalizes propositional deep inference in the Calculus of Structures
(Brünnler–Tiu 2001; Brünnler 2003; Bruscoli–Guglielmi 2009, *ACM TOCL* 10(2):14; Jeřábek 2009,
*J. Logic Comput.* 19(2):323–339, `doi:10.1093/logcom/exn054`). All soundness, symmetry, and
structural derivation theorems are `Classical.choice`-free (`[propext, Quot.sound]`).

## Main Components

1. **Negation Normal Form Formulas (`KSForm`) & De Morgan Dual (`KSForm.dual`):**
   - `KSForm` has constructors `tt`, `ff`, `pos v`, `neg v`, `and`, `or`, with involutive De Morgan
     duality `dual`, Boolean evaluation `eval`, AST size `size ≥ 1`, `maxVarSucc`, polarity-aware
     substitution `subst`, literal occurrence counters `occPos`/`occNeg`, and iterated conjunctions
     and disjunctions `powAnd`, `bigAnd`, `bigOr`.
2. **Single-Hole Deep Contexts (`KSCtx`):**
   - `KSCtx` permits inference rules to apply at arbitrary depth inside conjunctions and
     disjunctions, with exact additive size (`size_fill`), context composition (`fill_comp`), and
     semantic monotonicity (`eval_mono`).
3. **Calculus of Structures Fragments (`CoSFrag`) & Derivations (`CoSDeriv`):**
   - `CoSFrag.ks`: pure cut-free down-fragment `KS` (`eq`, switch `s`, medial `m`, atomic identity
     `ai↓`, atomic/unit weakening `aw↓`/`uw↓`, atomic contraction `ac↓`).
   - `CoSFrag.ksPlus`: cut-free analytic `KS⁺ = KS + ac↑` (adding atomic co-contraction `ac↑`,
     corresponding to Jeřábek's `KSg + c↑`, with zero atomic cuts `ai↑` and zero co-weakening
     `aw↑`).
   - `CoSFrag.ksUp`: cut-free `SKS` (`KS + ac↑ + aw↑ = SKS \ {ai↑}`).
   - `CoSFrag.sks`: full symmetric `SKS` adding atomic cut `ai↑ : a ∧ ¬a ⊢ ff`.
   - Concrete derivations `CoSDeriv frag A B` track `stepCount`, `maxFormSize`, and `symbolSize`,
     with choice-free semantic soundness (`cosDeriv_sound`, `ks_sound`, `ksPlus_sound`,
     `sks_sound`) and exact De Morgan symmetry of `SKS` (`sks_dual`).
4. **General Admissible Structural Rules with Explicit Polynomial Bounds:**
   - Pure `KS`: general weakening (`ks_general_weak`), general identity (`ks_general_id`), general
     contraction (`ks_general_contr`), deep context push (`ks_ctx_push_and`), deep context
     extraction (`ks_ctx_extract_or`), and duplicated identity (`ks_dup_id`).
   - `KS⁺` / `CutFreeSKS` / `SKS`: general co-contraction (`ksPlus_general_cocontr`), general
     co-weakening (`ksUp_general_coweak`), general cut (`sks_general_cut`), modus ponens
     (`sks_modus_ponens`), and constant-size compilation of `aw↑` and `ac↑` into `KS + ai↑`.
5. **Constructive Completeness (`ks_complete`, `sks_complete`):**
   - Every semantically valid `KSForm` admits a concrete pure cut-free `KSProof φ`.
-/

set_option linter.unusedSimpArgs false

namespace PNP.DeepInference

/-! ## Section 1: Negation Normal Form Formulas (`KSForm`) and De Morgan Duality -/

/-- Propositional formulas in negation normal form (NNF) for the Calculus of Structures (`KS`/`SKS`):
units `tt`/`ff`, positive and negative atoms `pos v`/`neg v`, conjunction `and`, and disjunction
`or`. -/
inductive KSForm where
  | tt
  | ff
  | pos (v : Nat)
  | neg (v : Nat)
  | and (φ ψ : KSForm)
  | or (φ ψ : KSForm)
  deriving DecidableEq, Repr, Inhabited

namespace KSForm

/-- De Morgan negation dual of a `KSForm`, exchanging `tt ↔ ff`, `pos v ↔ neg v`, and `and ↔ or`. -/
def dual : KSForm → KSForm
  | .tt => .ff
  | .ff => .tt
  | .pos v => .neg v
  | .neg v => .pos v
  | .and φ ψ => .or φ.dual ψ.dual
  | .or φ ψ => .and φ.dual ψ.dual

/-- Boolean evaluation of a `KSForm` under variable assignment `α : Nat → Bool`. -/
def eval (α : Nat → Bool) : KSForm → Bool
  | .tt => true
  | .ff => false
  | .pos v => α v
  | .neg v => !(α v)
  | .and φ ψ => φ.eval α && ψ.eval α
  | .or φ ψ => φ.eval α || ψ.eval α

/-- Syntactic AST node count of a `KSForm` (`≥ 1`). -/
def size : KSForm → Nat
  | .tt | .ff | .pos _ | .neg _ => 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .or φ ψ => φ.size + ψ.size + 1

/-- Strict upper bound on variable indices occurring in a `KSForm` (`0` if variable-free). -/
def maxVarSucc : KSForm → Nat
  | .tt | .ff => 0
  | .pos v | .neg v => v + 1
  | .and φ ψ | .or φ ψ => max φ.maxVarSucc ψ.maxVarSucc

/-- Every `KSForm` has positive size (`1 ≤ φ.size`). -/
theorem size_pos : ∀ φ : KSForm, 1 ≤ φ.size
  | .tt | .ff | .pos _ | .neg _ => Nat.le_refl 1
  | .and _ _ | .or _ _ => by dsimp only [size]; omega

/-- De Morgan duality is involutive (`φ.dual.dual = φ`). -/
@[simp] theorem dual_dual : ∀ φ : KSForm, φ.dual.dual = φ
  | .tt | .ff | .pos _ | .neg _ => rfl
  | .and φ ψ => by simp only [dual, dual_dual φ, dual_dual ψ]
  | .or φ ψ => by simp only [dual, dual_dual φ, dual_dual ψ]

/-- De Morgan duality preserves exact formula size. -/
@[simp] theorem dual_size : ∀ φ : KSForm, φ.dual.size = φ.size
  | .tt | .ff | .pos _ | .neg _ => rfl
  | .and φ ψ => by simp only [dual, size, dual_size φ, dual_size ψ]
  | .or φ ψ => by simp only [dual, size, dual_size φ, dual_size ψ]

/-- De Morgan duality preserves `maxVarSucc`. -/
@[simp] theorem dual_maxVarSucc : ∀ φ : KSForm, φ.dual.maxVarSucc = φ.maxVarSucc
  | .tt | .ff | .pos _ | .neg _ => rfl
  | .and φ ψ => by simp only [dual, maxVarSucc, dual_maxVarSucc φ, dual_maxVarSucc ψ]
  | .or φ ψ => by simp only [dual, maxVarSucc, dual_maxVarSucc φ, dual_maxVarSucc ψ]

/-- Semantic negation law for `dual`: `φ.dual.eval α = !(φ.eval α)`. -/
@[simp] theorem eval_dual (α : Nat → Bool) : ∀ φ : KSForm, φ.dual.eval α = !(φ.eval α)
  | .tt => rfl
  | .ff => rfl
  | .pos _ => rfl
  | .neg v => by simp [dual, eval]
  | .and φ ψ => by simp [dual, eval, eval_dual α φ, eval_dual α ψ]
  | .or φ ψ => by simp [dual, eval, eval_dual α φ, eval_dual α ψ]

/-- Evaluation depends only on variables strictly below `φ.maxVarSucc`. -/
theorem eval_congr_lt {α β : Nat → Bool} :
    ∀ φ : KSForm, (∀ v < φ.maxVarSucc, α v = β v) → φ.eval α = φ.eval β
  | .tt, _ | .ff, _ => rfl
  | .pos v, h => h v (Nat.lt_succ_self v)
  | .neg v, h => by simp only [eval, h v (Nat.lt_succ_self v)]
  | .and φ ψ, h => by
      simp only [eval]
      rw [eval_congr_lt φ (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_left _ _))),
          eval_congr_lt ψ (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_right _ _)))]
  | .or φ ψ, h => by
      simp only [eval]
      rw [eval_congr_lt φ (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_left _ _))),
          eval_congr_lt ψ (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_right _ _)))]

/-- Polarity-aware simultaneous substitution: replaces `pos v` by `pSub v` and `neg v` by
`nSub v`. -/
def subst (pSub nSub : Nat → KSForm) : KSForm → KSForm
  | .tt => .tt
  | .ff => .ff
  | .pos v => pSub v
  | .neg v => nSub v
  | .and φ ψ => .and (φ.subst pSub nSub) (ψ.subst pSub nSub)
  | .or φ ψ => .or (φ.subst pSub nSub) (ψ.subst pSub nSub)

/-- Size upper bound under polarity-aware substitution when every atom image has size `≤ B`. -/
theorem size_subst_le {pSub nSub : Nat → KSForm} {B : Nat} (hB : 1 ≤ B)
    (hp : ∀ v, (pSub v).size ≤ B) (hn : ∀ v, (nSub v).size ≤ B) :
    ∀ φ : KSForm, (φ.subst pSub nSub).size ≤ φ.size * B
  | .tt => by simpa [subst, size] using hB
  | .ff => by simpa [subst, size] using hB
  | .pos v => by simpa [subst, size] using hp v
  | .neg v => by simpa [subst, size] using hn v
  | .and φ ψ => by
      have h1 := size_subst_le hB hp hn φ
      have h2 := size_subst_le hB hp hn ψ
      simp only [subst, size]
      have hmul : (φ.size + ψ.size + 1) * B = φ.size * B + ψ.size * B + B := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
  | .or φ ψ => by
      have h1 := size_subst_le hB hp hn φ
      have h2 := size_subst_le hB hp hn ψ
      simp only [subst, size]
      have hmul : (φ.size + ψ.size + 1) * B = φ.size * B + ψ.size * B + B := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega

/-- Exact substitution setting a single variable `v` to Boolean constant `b` (`pos v ↦ tt/ff`,
`neg v ↦ ff/tt`). -/
def substBool (v : Nat) (b : Bool) : KSForm → KSForm :=
  subst (fun u => if u = v then (if b then .tt else .ff) else .pos u)
        (fun u => if u = v then (if b then .ff else .tt) else .neg u)

/-- Semantic evaluation of `substBool v b φ` updates `α` at `v` to `b`. -/
theorem eval_substBool (v : Nat) (b : Bool) (α : Nat → Bool) :
    ∀ φ : KSForm, (φ.substBool v b).eval α = φ.eval (fun u => if u = v then b else α u)
  | .tt => rfl
  | .ff => rfl
  | .pos u => by
      dsimp only [substBool, subst, eval]
      split
      · cases b <;> rfl
      · rfl
  | .neg u => by
      dsimp only [substBool, subst, eval]
      split
      · cases b <;> rfl
      · rfl
  | .and φ ψ => by
      have h1 := eval_substBool v b α φ
      have h2 := eval_substBool v b α ψ
      simp only [substBool, subst, eval] at h1 h2 ⊢
      rw [h1, h2]
  | .or φ ψ => by
      have h1 := eval_substBool v b α φ
      have h2 := eval_substBool v b α ψ
      simp only [substBool, subst, eval] at h1 h2 ⊢
      rw [h1, h2]

/-- `substBool` preserves exact formula size. -/
theorem size_substBool (v : Nat) (b : Bool) : ∀ φ : KSForm, (φ.substBool v b).size = φ.size
  | .tt | .ff => rfl
  | .pos u => by dsimp only [substBool, subst]; split <;> (try cases b) <;> rfl
  | .neg u => by dsimp only [substBool, subst]; split <;> (try cases b) <;> rfl
  | .and φ ψ => by
      have h1 := size_substBool v b φ
      have h2 := size_substBool v b ψ
      simp only [substBool, subst, size] at h1 h2 ⊢
      omega
  | .or φ ψ => by
      have h1 := size_substBool v b φ
      have h2 := size_substBool v b ψ
      simp only [substBool, subst, size] at h1 h2 ⊢
      omega

/-- `substBool v b` lowers `maxVarSucc` below `v` when `φ.maxVarSucc ≤ v + 1`. -/
theorem maxVarSucc_substBool_le (v : Nat) (b : Bool) :
    ∀ φ : KSForm, φ.maxVarSucc ≤ v + 1 → (φ.substBool v b).maxVarSucc ≤ v
  | .tt, _ | .ff, _ => Nat.zero_le v
  | .pos u, h => by
      dsimp only [substBool, subst, maxVarSucc] at h ⊢
      split
      · cases b <;> exact Nat.zero_le v
      · rename_i hne; dsimp only [maxVarSucc]; omega
  | .neg u, h => by
      dsimp only [substBool, subst, maxVarSucc] at h ⊢
      split
      · cases b <;> exact Nat.zero_le v
      · rename_i hne; dsimp only [maxVarSucc]; omega
  | .and φ ψ, h => by
      dsimp only [substBool, subst, maxVarSucc] at h ⊢
      exact Nat.max_le.mpr
        ⟨maxVarSucc_substBool_le v b φ (Nat.le_trans (Nat.le_max_left _ _) h),
         maxVarSucc_substBool_le v b ψ (Nat.le_trans (Nat.le_max_right _ _) h)⟩
  | .or φ ψ, h => by
      dsimp only [substBool, subst, maxVarSucc] at h ⊢
      exact Nat.max_le.mpr
        ⟨maxVarSucc_substBool_le v b φ (Nat.le_trans (Nat.le_max_left _ _) h),
         maxVarSucc_substBool_le v b ψ (Nat.le_trans (Nat.le_max_right _ _) h)⟩

/-- Number of positive occurrences `pos v` in a `KSForm`. -/
def occPos (v : Nat) : KSForm → Nat
  | .tt | .ff | .neg _ => 0
  | .pos u => if u = v then 1 else 0
  | .and φ ψ | .or φ ψ => φ.occPos v + ψ.occPos v

/-- Number of negative occurrences `neg v` in a `KSForm`. -/
def occNeg (v : Nat) : KSForm → Nat
  | .tt | .ff | .pos _ => 0
  | .neg u => if u = v then 1 else 0
  | .and φ ψ | .or φ ψ => φ.occNeg v + ψ.occNeg v

/-- Positive occurrences are bounded by formula size. -/
theorem occPos_le_size (v : Nat) : ∀ φ : KSForm, φ.occPos v ≤ φ.size
  | .tt | .ff | .neg _ => Nat.zero_le _
  | .pos u => by dsimp only [occPos, size]; split <;> omega
  | .and φ ψ | .or φ ψ => by
      have h1 := occPos_le_size v φ
      have h2 := occPos_le_size v ψ
      dsimp only [occPos, size]; omega

/-- Negative occurrences are bounded by formula size. -/
theorem occNeg_le_size (v : Nat) : ∀ φ : KSForm, φ.occNeg v ≤ φ.size
  | .tt | .ff | .pos _ => Nat.zero_le _
  | .neg u => by dsimp only [occNeg, size]; split <;> omega
  | .and φ ψ | .or φ ψ => by
      have h1 := occNeg_le_size v φ
      have h2 := occNeg_le_size v ψ
      dsimp only [occNeg, size]; omega

/-- `n`-fold right-associated conjunction `A ∧ (A ∧ ... ∧ tt)` (`powAnd A 0 = tt`). -/
def powAnd (A : KSForm) : Nat → KSForm
  | 0 => .tt
  | n + 1 => .and A (powAnd A n)

/-- Exact size of `powAnd A n`. -/
theorem size_powAnd (A : KSForm) : ∀ n : Nat, (A.powAnd n).size = n * (A.size + 1) + 1
  | 0 => by simp [powAnd, size]
  | n + 1 => by
      simp only [powAnd, size, size_powAnd A n, Nat.succ_mul]
      omega

/-- Right-associated disjunction over a list of `KSForm`s (`[] ↦ ff`). -/
def bigOr : List KSForm → KSForm
  | [] => .ff
  | φ :: rest => .or φ (bigOr rest)

/-- Right-associated conjunction over a list of `KSForm`s (`[] ↦ tt`). -/
def bigAnd : List KSForm → KSForm
  | [] => .tt
  | φ :: rest => .and φ (bigAnd rest)

/-- Evaluation of `bigOr fs` equals `fs.any (eval α)`. -/
@[simp] theorem eval_bigOr (α : Nat → Bool) : ∀ fs : List KSForm, (bigOr fs).eval α = fs.any (eval α)
  | [] => rfl
  | φ :: rest => by simp only [bigOr, eval, List.any_cons, eval_bigOr α rest]

/-- Evaluation of `bigAnd fs` equals `fs.all (eval α)`. -/
@[simp] theorem eval_bigAnd (α : Nat → Bool) : ∀ fs : List KSForm, (bigAnd fs).eval α = fs.all (eval α)
  | [] => rfl
  | φ :: rest => by simp only [bigAnd, eval, List.all_cons, eval_bigAnd α rest]

/-- Total symbol size of a list of `KSForm`s. -/
def listSize : List KSForm → Nat
  | [] => 0
  | φ :: rest => φ.size + listSize rest

/-- Size of `bigOr fs` is `listSize fs + fs.length + 1`. -/
theorem size_bigOr : ∀ fs : List KSForm, (bigOr fs).size = listSize fs + fs.length + 1
  | [] => rfl
  | φ :: rest => by simp only [bigOr, size, listSize, List.length_cons, size_bigOr rest]; omega

/-- Size of `bigAnd fs` is `listSize fs + fs.length + 1`. -/
theorem size_bigAnd : ∀ fs : List KSForm, (bigAnd fs).size = listSize fs + fs.length + 1
  | [] => rfl
  | φ :: rest => by simp only [bigAnd, size, listSize, List.length_cons, size_bigAnd rest]; omega

/-- `dual (bigOr fs) = bigAnd (fs.map dual)`. -/
theorem dual_bigOr : ∀ fs : List KSForm, (bigOr fs).dual = bigAnd (fs.map dual)
  | [] => rfl
  | φ :: rest => by simp only [bigOr, dual, List.map_cons, bigAnd, dual_bigOr rest]

/-- `dual (bigAnd fs) = bigOr (fs.map dual)`. -/
theorem dual_bigAnd : ∀ fs : List KSForm, (bigAnd fs).dual = bigOr (fs.map dual)
  | [] => rfl
  | φ :: rest => by simp only [bigAnd, dual, List.map_cons, bigOr, dual_bigAnd rest]

end KSForm

/-! ## Section 2: Single-Hole Deep Contexts (`KSCtx`) -/

/-- Single-hole deep formula contexts allowing Calculus of Structures rules to apply at arbitrary
syntactic depth inside conjunctions and disjunctions. -/
inductive KSCtx where
  | hole
  | andL (C : KSCtx) (R : KSForm)
  | andR (L : KSForm) (C : KSCtx)
  | orL (C : KSCtx) (R : KSForm)
  | orR (L : KSForm) (C : KSCtx)
  deriving DecidableEq, Repr, Inhabited

namespace KSCtx

/-- Plug a formula `φ` into the unique hole of deep context `C`. -/
@[simp] abbrev fill : KSCtx → KSForm → KSForm
  | .hole, φ => φ
  | .andL C R, φ => .and (C.fill φ) R
  | .andR L C, φ => .and L (C.fill φ)
  | .orL C R, φ => .or (C.fill φ) R
  | .orR L C, φ => .or L (C.fill φ)

/-- Composition of two deep contexts: `(C₁.comp C₂).fill φ = C₁.fill (C₂.fill φ)`. -/
def comp : KSCtx → KSCtx → KSCtx
  | .hole, C₂ => C₂
  | .andL C₁ R, C₂ => .andL (C₁.comp C₂) R
  | .andR L C₁, C₂ => .andR L (C₁.comp C₂)
  | .orL C₁ R, C₂ => .orL (C₁.comp C₂) R
  | .orR L C₁, C₂ => .orR L (C₁.comp C₂)

/-- De Morgan dual of a deep context (`(C.dual).fill φ.dual = (C.fill φ).dual`). -/
def dual : KSCtx → KSCtx
  | .hole => .hole
  | .andL C R => .orL C.dual R.dual
  | .andR L C => .orR L.dual C.dual
  | .orL C R => .andL C.dual R.dual
  | .orR L C => .andR L.dual C.dual

/-- Additive size overhead of a deep context (`0` for `hole`). -/
def size : KSCtx → Nat
  | .hole => 0
  | .andL C R => C.size + R.size + 1
  | .andR L C => L.size + C.size + 1
  | .orL C R => C.size + R.size + 1
  | .orR L C => L.size + C.size + 1

/-- Polarity-aware substitution lifted to deep contexts. -/
def subst (pSub nSub : Nat → KSForm) : KSCtx → KSCtx
  | .hole => .hole
  | .andL C R => .andL (C.subst pSub nSub) (R.subst pSub nSub)
  | .andR L C => .andR (L.subst pSub nSub) (C.subst pSub nSub)
  | .orL C R => .orL (C.subst pSub nSub) (R.subst pSub nSub)
  | .orR L C => .orR (L.subst pSub nSub) (C.subst pSub nSub)

/-- Context composition law for `fill`. -/
@[simp] theorem fill_comp (C₁ C₂ : KSCtx) (φ : KSForm) :
    (C₁.comp C₂).fill φ = C₁.fill (C₂.fill φ) := by
  induction C₁ with
  | hole => rfl
  | andL C R ih => simp only [comp, fill, ih]
  | andR L C ih => simp only [comp, fill, ih]
  | orL C R ih => simp only [comp, fill, ih]
  | orR L C ih => simp only [comp, fill, ih]

/-- Exact additive size law: `(C.fill φ).size = C.size + φ.size`. -/
@[simp] theorem size_fill (C : KSCtx) (φ : KSForm) :
    (C.fill φ).size = C.size + φ.size := by
  induction C with
  | hole => simp [fill, size]
  | andL C R ih => simp only [fill, size, KSForm.size, ih]; omega
  | andR L C ih => simp only [fill, size, KSForm.size, ih]; omega
  | orL C R ih => simp only [fill, size, KSForm.size, ih]; omega
  | orR L C ih => simp only [fill, size, KSForm.size, ih]; omega

/-- De Morgan duality commutes with context filling. -/
@[simp] theorem fill_dual (C : KSCtx) (φ : KSForm) :
    C.dual.fill φ.dual = (C.fill φ).dual := by
  induction C with
  | hole => rfl
  | andL C R ih => simp only [dual, fill, KSForm.dual, ih]
  | andR L C ih => simp only [dual, fill, KSForm.dual, ih]
  | orL C R ih => simp only [dual, fill, KSForm.dual, ih]
  | orR L C ih => simp only [dual, fill, KSForm.dual, ih]

/-- De Morgan duality preserves context size. -/
@[simp] theorem dual_size (C : KSCtx) : C.dual.size = C.size := by
  induction C with
  | hole => rfl
  | andL C R ih => simp only [dual, size, KSForm.dual_size, ih]
  | andR L C ih => simp only [dual, size, KSForm.dual_size, ih]
  | orL C R ih => simp only [dual, size, KSForm.dual_size, ih]
  | orR L C ih => simp only [dual, size, KSForm.dual_size, ih]

/-- Substitution commutes with context filling. -/
theorem fill_subst (pSub nSub : Nat → KSForm) (C : KSCtx) (φ : KSForm) :
    (C.subst pSub nSub).fill (φ.subst pSub nSub) = (C.fill φ).subst pSub nSub := by
  induction C with
  | hole => rfl
  | andL C R ih => simp only [subst, fill, KSForm.subst, ih]
  | andR L C ih => simp only [subst, fill, KSForm.subst, ih]
  | orL C R ih => simp only [subst, fill, KSForm.subst, ih]
  | orR L C ih => simp only [subst, fill, KSForm.subst, ih]

/-- Context-size upper bound under substitution. -/
theorem size_subst_le {pSub nSub : Nat → KSForm} {B : Nat} (hB : 1 ≤ B)
    (hp : ∀ v, (pSub v).size ≤ B) (hn : ∀ v, (nSub v).size ≤ B) :
    ∀ C : KSCtx, (C.subst pSub nSub).size ≤ C.size * B
  | .hole => by simp [subst, size]
  | .andL C R => by
      have h1 := size_subst_le hB hp hn C
      have h2 := KSForm.size_subst_le hB hp hn R
      simp only [subst, size]
      have hm : (C.size + R.size + 1) * B = C.size * B + R.size * B + B := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
  | .andR L C => by
      have h1 := KSForm.size_subst_le hB hp hn L
      have h2 := size_subst_le hB hp hn C
      simp only [subst, size]
      have hm : (L.size + C.size + 1) * B = L.size * B + C.size * B + B := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
  | .orL C R => by
      have h1 := size_subst_le hB hp hn C
      have h2 := KSForm.size_subst_le hB hp hn R
      simp only [subst, size]
      have hm : (C.size + R.size + 1) * B = C.size * B + R.size * B + B := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
  | .orR L C => by
      have h1 := KSForm.size_subst_le hB hp hn L
      have h2 := size_subst_le hB hp hn C
      simp only [subst, size]
      have hm : (L.size + C.size + 1) * B = L.size * B + C.size * B + B := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega

/-- Deep contexts are semantically monotone: `φ → ψ` implies `C[φ] → C[ψ]`. -/
theorem eval_mono (C : KSCtx) {φ ψ : KSForm} {α : Nat → Bool}
    (h : φ.eval α = true → ψ.eval α = true) :
    (C.fill φ).eval α = true → (C.fill ψ).eval α = true := by
  induction C with
  | hole => exact h
  | andL C R ih =>
      simp only [fill, KSForm.eval, Bool.and_eq_true]
      exact fun ⟨h1, h2⟩ => ⟨ih h1, h2⟩
  | andR L C ih =>
      simp only [fill, KSForm.eval, Bool.and_eq_true]
      exact fun ⟨h1, h2⟩ => ⟨h1, ih h2⟩
  | orL C R ih =>
      simp only [fill, KSForm.eval, Bool.or_eq_true]
      exact fun h12 => h12.elim (fun h1 => Or.inl (ih h1)) Or.inr
  | orR L C ih =>
      simp only [fill, KSForm.eval, Bool.or_eq_true]
      exact fun h12 => h12.elim Or.inl (fun h2 => Or.inr (ih h2))

end KSCtx

/-! ## Section 3: Calculus of Structures Fragments, Local Rules, and Derivations -/

/-- Fragments of the propositional Calculus of Structures ordered by inclusion:
- `ks`: pure cut-free down-fragment `KS` (`eq`, `s`, `m`, `ai↓`, `aw↓`, `uw↓`, `ac↓`),
- `ksPlus`: cut-free analytic `KS⁺ = KS + ac↑` (Jeřábek's `KSg + c↑`, zero `ai↑`, zero `aw↑`),
- `ksUp`: cut-free `SKS` (`KS + ac↑ + aw↑ = SKS \ {ai↑}`, zero `ai↑`),
- `sks`: full symmetric `SKS` adding atomic cut `ai↑ : a ∧ ¬a ⊢ ff`. -/
inductive CoSFrag where
  | ks
  | ksPlus
  | ksUp
  | sks
  deriving DecidableEq, Repr

namespace CoSFrag

/-- Fragment inclusion ordering `ks ≤ ksPlus ≤ ksUp ≤ sks`. -/
def rank : CoSFrag → Nat
  | .ks => 0
  | .ksPlus => 1
  | .ksUp => 2
  | .sks => 3

/-- Fragment inclusion predicate `f₁ ≤ f₂`. -/
abbrev le (f₁ f₂ : CoSFrag) : Prop :=
  f₁.rank ≤ f₂.rank

/-- Reflexivity of fragment inclusion. -/
theorem le_refl (f : CoSFrag) : le f f := Nat.le_refl _

/-- Transitivity of fragment inclusion. -/
theorem le_trans {f₁ f₂ f₃ : CoSFrag} (h₁ : le f₁ f₂) (h₂ : le f₂ f₃) : le f₁ f₃ :=
  Nat.le_trans h₁ h₂

end CoSFrag

/-- Local inference rules of the Calculus of Structures `SKS` (applied inside any deep context
`KSCtx`). -/
inductive CoSLocalRule where
  -- Structural equivalence (associativity, commutativity, units)
  | orComm (A B : KSForm)
  | andComm (A B : KSForm)
  | orAssocL (A B C : KSForm)
  | orAssocR (A B C : KSForm)
  | andAssocL (A B C : KSForm)
  | andAssocR (A B C : KSForm)
  | orUnitIntro (A : KSForm)
  | orUnitElim (A : KSForm)
  | andUnitIntro (A : KSForm)
  | andUnitElim (A : KSForm)
  | ttOrIntro
  | ttOrElim
  | ffAndIntro
  | ffAndElim
  -- Pure KS rules
  | switch (A B C : KSForm)
  | medial (A B C D : KSForm)
  | aiDown (v : Nat)
  | awDownPos (v : Nat)
  | awDownNeg (v : Nat)
  | uwDown
  | acDownPos (v : Nat)
  | acDownNeg (v : Nat)
  -- Atomic co-contraction (`ksPlus`, `ksUp`, `sks`)
  | acUpPos (v : Nat)
  | acUpNeg (v : Nat)
  -- Atomic co-weakening (`ksUp`, `sks`)
  | awUpPos (v : Nat)
  | awUpNeg (v : Nat)
  -- Atomic cut (`sks` only)
  | aiUp (v : Nat)
  deriving DecidableEq, Repr

namespace CoSLocalRule

/-- Premise formula of a `CoSLocalRule`. -/
@[simp] abbrev prem : CoSLocalRule → KSForm
  | .orComm A B => .or A B
  | .andComm A B => .and A B
  | .orAssocL A B C => .or (.or A B) C
  | .orAssocR A B C => .or A (.or B C)
  | .andAssocL A B C => .and (.and A B) C
  | .andAssocR A B C => .and A (.and B C)
  | .orUnitIntro A => A
  | .orUnitElim A => .or A .ff
  | .andUnitIntro A => A
  | .andUnitElim A => .and A .tt
  | .ttOrIntro => .tt
  | .ttOrElim => .or .tt .tt
  | .ffAndIntro => .ff
  | .ffAndElim => .and .ff .ff
  | .switch A B C => .and (.or A B) C
  | .medial A B C D => .or (.and A B) (.and C D)
  | .aiDown _ => .tt
  | .awDownPos _ => .ff
  | .awDownNeg _ => .ff
  | .uwDown => .ff
  | .acDownPos v => .or (.pos v) (.pos v)
  | .acDownNeg v => .or (.neg v) (.neg v)
  | .acUpPos v => .pos v
  | .acUpNeg v => .neg v
  | .awUpPos v => .pos v
  | .awUpNeg v => .neg v
  | .aiUp v => .and (.pos v) (.neg v)

/-- Conclusion formula of a `CoSLocalRule`. -/
@[simp] abbrev concl : CoSLocalRule → KSForm
  | .orComm A B => .or B A
  | .andComm A B => .and B A
  | .orAssocL A B C => .or A (.or B C)
  | .orAssocR A B C => .or (.or A B) C
  | .andAssocL A B C => .and A (.and B C)
  | .andAssocR A B C => .and (.and A B) C
  | .orUnitIntro A => .or A .ff
  | .orUnitElim A => A
  | .andUnitIntro A => .and A .tt
  | .andUnitElim A => A
  | .ttOrIntro => .or .tt .tt
  | .ttOrElim => .tt
  | .ffAndIntro => .and .ff .ff
  | .ffAndElim => .ff
  | .switch A B C => .or (.and A C) B
  | .medial A B C D => .and (.or A C) (.or B D)
  | .aiDown v => .or (.pos v) (.neg v)
  | .awDownPos v => .pos v
  | .awDownNeg v => .neg v
  | .uwDown => .tt
  | .acDownPos v => .pos v
  | .acDownNeg v => .neg v
  | .acUpPos v => .and (.pos v) (.pos v)
  | .acUpNeg v => .and (.neg v) (.neg v)
  | .awUpPos _ => .tt
  | .awUpNeg _ => .tt
  | .aiUp _ => .ff

/-- Minimal fragment required by a `CoSLocalRule`. -/
def minFrag : CoSLocalRule → CoSFrag
  | .acUpPos _ | .acUpNeg _ => .ksPlus
  | .awUpPos _ | .awUpNeg _ => .ksUp
  | .aiUp _ => .sks
  | _ => .ks

/-- Membership check: does `r` belong to fragment `frag`? -/
def inFrag (r : CoSLocalRule) (frag : CoSFrag) : Bool :=
  decide (r.minFrag.rank ≤ frag.rank)

/-- Monotonicity of `inFrag` along fragment inclusion. -/
theorem inFrag_mono {r : CoSLocalRule} {f₁ f₂ : CoSFrag} (hle : CoSFrag.le f₁ f₂)
    (h : r.inFrag f₁ = true) : r.inFrag f₂ = true := by
  simp only [inFrag, decide_eq_true_eq] at h ⊢
  exact Nat.le_trans h hle

/-- Exact De Morgan dual of every `CoSLocalRule` (`r.dual.prem = r.concl.dual` and
`r.dual.concl = r.prem.dual`, up to commutativity on `switch`/`aiDown`/`aiUp`). -/
theorem eval_sound (r : CoSLocalRule) (α : Nat → Bool) :
    r.prem.eval α = true → r.concl.eval α = true := by
  cases r with
  | orComm A B => simp [prem, concl, KSForm.eval, Bool.or_comm]
  | andComm A B => simp [prem, concl, KSForm.eval, Bool.and_comm]
  | orAssocL A B C => simp [prem, concl, KSForm.eval, Bool.or_assoc]
  | orAssocR A B C => simp [prem, concl, KSForm.eval, Bool.or_assoc]
  | andAssocL A B C => simp [prem, concl, KSForm.eval, Bool.and_assoc]
  | andAssocR A B C => simp [prem, concl, KSForm.eval, Bool.and_assoc]
  | orUnitIntro A => simp [prem, concl, KSForm.eval]
  | orUnitElim A => simp [prem, concl, KSForm.eval]
  | andUnitIntro A => simp [prem, concl, KSForm.eval]
  | andUnitElim A => simp [prem, concl, KSForm.eval]
  | ttOrIntro => simp [prem, concl, KSForm.eval]
  | ttOrElim => simp [prem, concl, KSForm.eval]
  | ffAndIntro => simp [prem, concl, KSForm.eval]
  | ffAndElim => simp [prem, concl, KSForm.eval]
  | switch A B C =>
      dsimp only [prem, concl, KSForm.eval]
      cases A.eval α <;> cases B.eval α <;> cases C.eval α <;> decide
  | medial A B C D =>
      dsimp only [prem, concl, KSForm.eval]
      cases A.eval α <;> cases B.eval α <;> cases C.eval α <;> cases D.eval α <;> decide
  | aiDown v => dsimp only [prem, concl, KSForm.eval]; cases α v <;> decide
  | awDownPos _ => simp [prem, KSForm.eval]
  | awDownNeg _ => simp [prem, KSForm.eval]
  | uwDown => simp [prem, KSForm.eval]
  | acDownPos v => dsimp only [prem, concl, KSForm.eval]; cases α v <;> decide
  | acDownNeg v => dsimp only [prem, concl, KSForm.eval]; cases α v <;> decide
  | acUpPos v => dsimp only [prem, concl, KSForm.eval]; cases α v <;> decide
  | acUpNeg v => dsimp only [prem, concl, KSForm.eval]; cases α v <;> decide
  | awUpPos _ => simp [concl, KSForm.eval]
  | awUpNeg _ => simp [concl, KSForm.eval]
  | aiUp v => dsimp only [prem, concl, KSForm.eval]; cases α v <;> decide

end CoSLocalRule

/-- Explicit Calculus of Structures derivation from `A` to `B` within fragment `frag`. Each step
applies one `CoSLocalRule` inside an arbitrary deep context `KSCtx`. -/
inductive CoSDeriv (frag : CoSFrag) : KSForm → KSForm → Type where
  | refl (A : KSForm) : CoSDeriv frag A A
  | step {A B C : KSForm} (ctx : KSCtx) (r : CoSLocalRule)
      (hfrag : r.inFrag frag = true)
      (hpre : A = ctx.fill r.prem) (hmid : B = ctx.fill r.concl)
      (rest : CoSDeriv frag B C) : CoSDeriv frag A C

/-- Pure cut-free `KS` proof of `φ` (`tt ⊢_{KS} φ`). -/
abbrev KSProof (φ : KSForm) := CoSDeriv .ks .tt φ

/-- Cut-free analytic `KS⁺ = KS + ac↑` proof of `φ` (zero `ai↑`, zero `aw↑`). -/
abbrev KSPlusProof (φ : KSForm) := CoSDeriv .ksPlus .tt φ

/-- Cut-free `SKS` (`KS + ac↑ + aw↑ = SKS \ {ai↑}`) proof of `φ` (zero `ai↑`). -/
abbrev CutFreeSKSProof (φ : KSForm) := CoSDeriv .ksUp .tt φ

/-- Full `SKS` proof of `φ` (with atomic cut `ai↑`). -/
abbrev SKSProof (φ : KSForm) := CoSDeriv .sks .tt φ

namespace CoSDeriv

/-- Number of deep-inference steps in a `CoSDeriv`. -/
@[simp] def stepCount {frag : CoSFrag} : {A B : KSForm} → CoSDeriv frag A B → Nat
  | _, _, .refl _ => 0
  | _, _, .step _ _ _ _ _ rest => rest.stepCount + 1

/-- Total symbol size (sum of AST sizes of every formula in the derivation chain). -/
def symbolSize {frag : CoSFrag} : {A B : KSForm} → CoSDeriv frag A B → Nat
  | A, _, .refl _ => A.size
  | A, _, .step _ _ _ _ _ rest => A.size + rest.symbolSize

/-- Maximum formula AST size occurring anywhere in a `CoSDeriv`. -/
@[simp] def maxFormSize {frag : CoSFrag} : {A B : KSForm} → CoSDeriv frag A B → Nat
  | A, _, .refl _ => A.size
  | A, _, .step _ _ _ _ _ rest => max A.size rest.maxFormSize

/-- Start formula size is bounded by `maxFormSize`. -/
theorem start_size_le_maxFormSize {frag : CoSFrag} {A B : KSForm} :
    (d : CoSDeriv frag A B) → A.size ≤ d.maxFormSize
  | .refl _ => Nat.le_refl _
  | .step _ _ _ _ _ _ => Nat.le_max_left _ _

/-- End formula size is bounded by `maxFormSize`. -/
theorem end_size_le_maxFormSize {frag : CoSFrag} {A B : KSForm} :
    (d : CoSDeriv frag A B) → B.size ≤ d.maxFormSize
  | .refl _ => Nat.le_refl _
  | .step _ _ _ _ _ rest => Nat.le_trans rest.end_size_le_maxFormSize (Nat.le_max_right _ _)

/-- `symbolSize` is bounded by `(stepCount + 1) * maxFormSize`. -/
theorem symbolSize_le_steps_mul_max {frag : CoSFrag} {A B : KSForm} :
    (d : CoSDeriv frag A B) → d.symbolSize ≤ (d.stepCount + 1) * d.maxFormSize
  | .refl A => by simp [symbolSize, stepCount, maxFormSize]
  | .step (A := A) _ _ _ _ _ rest => by
      have ih := rest.symbolSize_le_steps_mul_max
      have h1 : A.size ≤ max A.size rest.maxFormSize := Nat.le_max_left _ _
      have h2 : rest.maxFormSize ≤ max A.size rest.maxFormSize := Nat.le_max_right _ _
      have h3 : (rest.stepCount + 1) * rest.maxFormSize ≤
          (rest.stepCount + 1) * max A.size rest.maxFormSize :=
        Nat.mul_le_mul_left _ h2
      simp only [symbolSize, stepCount, maxFormSize]
      have hdist : (rest.stepCount + 1 + 1) * max A.size rest.maxFormSize =
          (rest.stepCount + 1) * max A.size rest.maxFormSize + max A.size rest.maxFormSize := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

/-- `stepCount + 1 ≤ symbolSize` (since every formula has size `≥ 1`). -/
theorem stepCount_succ_le_symbolSize {frag : CoSFrag} {A B : KSForm} :
    (d : CoSDeriv frag A B) → d.stepCount + 1 ≤ d.symbolSize
  | .refl A => A.size_pos
  | .step (A := A) _ _ _ _ _ rest => by
      have h1 := A.size_pos
      have h2 := rest.stepCount_succ_le_symbolSize
      simp only [stepCount, symbolSize]
      omega

/-- `maxFormSize ≤ symbolSize`. -/
theorem maxFormSize_le_symbolSize {frag : CoSFrag} {A B : KSForm} :
    (d : CoSDeriv frag A B) → d.maxFormSize ≤ d.symbolSize
  | .refl _ => Nat.le_refl _
  | .step _ _ _ _ _ rest => by
      have ih := rest.maxFormSize_le_symbolSize
      simp only [maxFormSize, symbolSize]
      exact Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_trans ih (Nat.le_add_left _ _)⟩

/-- Equality-cast derivation (`0` steps, `maxFormSize = A.size`). -/
def castEq {frag : CoSFrag} {A B : KSForm} (h : A = B) : CoSDeriv frag A B :=
  h ▸ .refl A

/-- `stepCount` of `castEq` is `0`. -/
@[simp] theorem stepCount_castEq {frag : CoSFrag} {A B : KSForm} (h : A = B) :
    (castEq (frag := frag) h).stepCount = 0 := by
  cases h; rfl

/-- `maxFormSize` of `castEq` is `A.size`. -/
@[simp] theorem maxFormSize_castEq {frag : CoSFrag} {A B : KSForm} (h : A = B) :
    (castEq (frag := frag) h).maxFormSize = A.size := by
  cases h; rfl

/-- Single-step derivation applying local rule `r` at root (`KSCtx.hole`). -/
abbrev single {frag : CoSFrag} (r : CoSLocalRule) (hfrag : r.inFrag frag = true) :
    CoSDeriv frag r.prem r.concl :=
  .step .hole r hfrag rfl rfl (.refl r.concl)

/-- `stepCount` of `single` is `1`. -/
@[simp] theorem stepCount_single {frag : CoSFrag} (r : CoSLocalRule)
    (hfrag : r.inFrag frag = true) : (single r hfrag).stepCount = 1 := rfl

/-- `maxFormSize` of `single`. -/
@[simp] theorem maxFormSize_single {frag : CoSFrag} (r : CoSLocalRule)
    (hfrag : r.inFrag frag = true) :
    (single r hfrag).maxFormSize = max r.prem.size r.concl.size := rfl

/-- Vertical composition (transitivity) of two derivations `A ⊢ B` and `B ⊢ C`. -/
@[simp] def trans {frag : CoSFrag} {A B C : KSForm} :
    CoSDeriv frag A B → CoSDeriv frag B C → CoSDeriv frag A C
  | .refl _, d₂ => d₂
  | .step ctx r hf hp hm rest, d₂ => .step ctx r hf hp hm (rest.trans d₂)

/-- `stepCount` is additive under `trans`. -/
@[simp] theorem stepCount_trans {frag : CoSFrag} {A B C : KSForm}
    (d₁ : CoSDeriv frag A B) (d₂ : CoSDeriv frag B C) :
    (d₁.trans d₂).stepCount = d₁.stepCount + d₂.stepCount := by
  induction d₁ with
  | refl _ => simp [trans, stepCount]
  | step _ _ _ _ _ rest ih => simp only [trans, stepCount, ih]; omega

/-- `maxFormSize` of `trans` is the max of the two components. -/
@[simp] theorem maxFormSize_trans {frag : CoSFrag} {A B C : KSForm}
    (d₁ : CoSDeriv frag A B) (d₂ : CoSDeriv frag B C) :
    (d₁.trans d₂).maxFormSize = max d₁.maxFormSize d₂.maxFormSize := by
  induction d₁ with
  | refl A =>
      simp only [trans, maxFormSize]
      exact (Nat.max_eq_right d₂.start_size_le_maxFormSize).symm
  | step _ _ _ _ _ rest ih =>
      simp only [trans, maxFormSize, ih, Nat.max_assoc]

/-- Lift a derivation into an arbitrary outer deep context `C : KSCtx`. -/
def inCtx {frag : CoSFrag} (C : KSCtx) {A B : KSForm} :
    CoSDeriv frag A B → CoSDeriv frag (C.fill A) (C.fill B)
  | .refl A => .refl (C.fill A)
  | .step ctx r hf hp hm rest =>
      .step (C.comp ctx) r hf (by rw [KSCtx.fill_comp, hp]) (by rw [KSCtx.fill_comp, hm])
        (rest.inCtx C)

/-- Lifting into a deep context preserves `stepCount` identically. -/
@[simp] theorem stepCount_inCtx {frag : CoSFrag} (C : KSCtx) {A B : KSForm}
    (d : CoSDeriv frag A B) : (d.inCtx C).stepCount = d.stepCount := by
  induction d with
  | refl _ => rfl
  | step _ _ _ _ _ _ ih => simp only [inCtx, stepCount, ih]

/-- Lifting into a deep context shifts `maxFormSize` by exactly `C.size`. -/
@[simp] theorem maxFormSize_inCtx {frag : CoSFrag} (C : KSCtx) {A B : KSForm} :
    (d : CoSDeriv frag A B) → (d.inCtx C).maxFormSize = C.size + d.maxFormSize
  | .refl A => by simp [inCtx, maxFormSize]
  | .step (A := A) _ _ _ _ _ rest => by
      have ih := maxFormSize_inCtx C rest
      simp only [inCtx, maxFormSize, KSCtx.size_fill, ih]
      omega

/-- Lift a derivation along fragment inclusion `f₁ ≤ f₂`. -/
def liftFrag {f₁ f₂ : CoSFrag} (hle : CoSFrag.le f₁ f₂) {A B : KSForm} :
    CoSDeriv f₁ A B → CoSDeriv f₂ A B
  | .refl A => .refl A
  | .step ctx r hf hp hm rest =>
      .step ctx r (CoSLocalRule.inFrag_mono hle hf) hp hm (rest.liftFrag hle)

/-- `liftFrag` preserves `stepCount`. -/
@[simp] theorem stepCount_liftFrag {f₁ f₂ : CoSFrag} (hle : CoSFrag.le f₁ f₂) {A B : KSForm}
    (d : CoSDeriv f₁ A B) : (d.liftFrag hle).stepCount = d.stepCount := by
  induction d with
  | refl _ => rfl
  | step _ _ _ _ _ _ ih => simp only [liftFrag, stepCount, ih]

/-- `liftFrag` preserves `maxFormSize`. -/
@[simp] theorem maxFormSize_liftFrag {f₁ f₂ : CoSFrag} (hle : CoSFrag.le f₁ f₂) {A B : KSForm}
    (d : CoSDeriv f₁ A B) : (d.liftFrag hle).maxFormSize = d.maxFormSize := by
  induction d with
  | refl _ => rfl
  | step _ _ _ _ _ _ ih => simp only [liftFrag, maxFormSize, ih]

/-- `liftFrag` preserves `symbolSize`. -/
@[simp] theorem symbolSize_liftFrag {f₁ f₂ : CoSFrag} (hle : CoSFrag.le f₁ f₂) {A B : KSForm}
    (d : CoSDeriv f₁ A B) : (d.liftFrag hle).symbolSize = d.symbolSize := by
  induction d with
  | refl _ => rfl
  | step _ _ _ _ _ _ ih => simp only [liftFrag, symbolSize, ih]

/-- **Choice-Free Semantic Soundness of All Calculus of Structures Derivations
(`cosDeriv_sound`):** every `CoSDeriv frag A B` preserves truth under every Boolean assignment. -/
theorem sound {frag : CoSFrag} {A B : KSForm} (d : CoSDeriv frag A B) (α : Nat → Bool) :
    A.eval α = true → B.eval α = true := by
  induction d with
  | refl _ => exact id
  | step ctx r _ hp hm _ ih =>
      intro hA
      apply ih
      rw [hm]
      rw [hp] at hA
      exact KSCtx.eval_mono ctx (r.eval_sound α) hA

end CoSDeriv

/-- Semantic soundness of pure cut-free `KS` proofs (`[propext, Quot.sound]`). -/
theorem ks_sound {φ : KSForm} (π : KSProof φ) (α : Nat → Bool) : φ.eval α = true :=
  π.sound α rfl

/-- Semantic soundness of cut-free analytic `KS⁺ = KS + ac↑` proofs. -/
theorem ksPlus_sound {φ : KSForm} (π : KSPlusProof φ) (α : Nat → Bool) : φ.eval α = true :=
  π.sound α rfl

/-- Semantic soundness of cut-free `SKS` (`KS + ac↑ + aw↑`) proofs. -/
theorem cutFreeSKS_sound {φ : KSForm} (π : CutFreeSKSProof φ) (α : Nat → Bool) :
    φ.eval α = true :=
  π.sound α rfl

/-- Semantic soundness of full `SKS` proofs. -/
theorem sks_sound {φ : KSForm} (π : SKSProof φ) (α : Nat → Bool) : φ.eval α = true :=
  π.sound α rfl

/-! ## Section 4: Structural Combinators, Exact Symmetry of `SKS`, and General Rules -/

/-- Helper: lift a `KS` local rule directly to any fragment `frag`. -/
abbrev ksStep {frag : CoSFrag} (r : CoSLocalRule) (hr : r.minFrag = .ks) :
    CoSDeriv frag r.prem r.concl :=
  CoSDeriv.single r (by simp [CoSLocalRule.inFrag, hr, CoSFrag.rank])

/-- Parallel conjunction congruence: derive `A₁ ∧ B₁ ⊢ A₂ ∧ B₂` from `A₁ ⊢ A₂` and `B₁ ⊢ B₂`. -/
def CoSDeriv.andCong {frag : CoSFrag} {A₁ A₂ B₁ B₂ : KSForm}
    (d₁ : CoSDeriv frag A₁ A₂) (d₂ : CoSDeriv frag B₁ B₂) :
    CoSDeriv frag (.and A₁ B₁) (.and A₂ B₂) :=
  (d₁.inCtx (.andL .hole B₁)).trans (d₂.inCtx (.andR A₂ .hole))

/-- Parallel disjunction congruence: derive `A₁ ∨ B₁ ⊢ A₂ ∨ B₂` from `A₁ ⊢ A₂` and `B₁ ⊢ B₂`. -/
def CoSDeriv.orCong {frag : CoSFrag} {A₁ A₂ B₁ B₂ : KSForm}
    (d₁ : CoSDeriv frag A₁ A₂) (d₂ : CoSDeriv frag B₁ B₂) :
    CoSDeriv frag (.or A₁ B₁) (.or A₂ B₂) :=
  (d₁.inCtx (.orL .hole B₁)).trans (d₂.inCtx (.orR A₂ .hole))

/-- Step count of `andCong`. -/
@[simp] theorem CoSDeriv.stepCount_andCong {frag : CoSFrag} {A₁ A₂ B₁ B₂ : KSForm}
    (d₁ : CoSDeriv frag A₁ A₂) (d₂ : CoSDeriv frag B₁ B₂) :
    (d₁.andCong d₂).stepCount = d₁.stepCount + d₂.stepCount := by
  simp [andCong]

/-- Step count of `orCong`. -/
@[simp] theorem CoSDeriv.stepCount_orCong {frag : CoSFrag} {A₁ A₂ B₁ B₂ : KSForm}
    (d₁ : CoSDeriv frag A₁ A₂) (d₂ : CoSDeriv frag B₁ B₂) :
    (d₁.orCong d₂).stepCount = d₁.stepCount + d₂.stepCount := by
  simp [orCong]

/-- Max formula size of `andCong`. -/
theorem CoSDeriv.maxFormSize_andCong {frag : CoSFrag} {A₁ A₂ B₁ B₂ : KSForm}
    (d₁ : CoSDeriv frag A₁ A₂) (d₂ : CoSDeriv frag B₁ B₂) :
    (d₁.andCong d₂).maxFormSize ≤ d₁.maxFormSize + d₂.maxFormSize + 1 := by
  have hB1 : B₁.size ≤ d₂.maxFormSize := d₂.start_size_le_maxFormSize
  have hA2 : A₂.size ≤ d₁.maxFormSize := d₁.end_size_le_maxFormSize
  simp only [andCong, maxFormSize_trans, maxFormSize_inCtx, KSCtx.size]
  omega

/-- Max formula size of `orCong`. -/
theorem CoSDeriv.maxFormSize_orCong {frag : CoSFrag} {A₁ A₂ B₁ B₂ : KSForm}
    (d₁ : CoSDeriv frag A₁ A₂) (d₂ : CoSDeriv frag B₁ B₂) :
    (d₁.orCong d₂).maxFormSize ≤ d₁.maxFormSize + d₂.maxFormSize + 1 := by
  have hB1 : B₁.size ≤ d₂.maxFormSize := d₂.start_size_le_maxFormSize
  have hA2 : A₂.size ≤ d₁.maxFormSize := d₁.end_size_le_maxFormSize
  simp only [orCong, maxFormSize_trans, maxFormSize_inCtx, KSCtx.size]
  omega

/-- Right-handed switch `A ∧ (B ∨ C) ⊢ (A ∧ B) ∨ C` in `3` `KS` steps. -/
def ksSwitchR {frag : CoSFrag} (A B C : KSForm) :
    CoSDeriv frag (.and A (.or B C)) (.or (.and A B) C) :=
  (ksStep (.andComm A (.or B C)) rfl).trans <|
  (ksStep (.switch B C A) rfl).trans <|
  (ksStep (.andComm B A) rfl).inCtx (.orL .hole C)

/-- Right-handed switch extracting left disjunct: `A ∧ (B ∨ C) ⊢ B ∨ (A ∧ C)` in `4` `KS` steps. -/
def ksSwitchRL {frag : CoSFrag} (A B C : KSForm) :
    CoSDeriv frag (.and A (.or B C)) (.or B (.and A C)) :=
  ((ksStep (.orComm B C) rfl).inCtx (.andR A .hole)).trans <|
  (ksSwitchR A C B).trans <|
  ksStep (.orComm (.and A C) B) rfl

/-- Left-handed switch extracting left disjunct: `(A ∨ B) ∧ C ⊢ A ∨ (B ∧ C)` in `3` `KS` steps. -/
def ksSwitchLL {frag : CoSFrag} (A B C : KSForm) :
    CoSDeriv frag (.and (.or A B) C) (.or A (.and B C)) :=
  ((ksStep (.orComm A B) rfl).inCtx (.andL .hole C)).trans <|
  (ksStep (.switch B A C) rfl).trans <|
  ksStep (.orComm (.and B C) A) rfl

/-- Exact De Morgan dual of a single `CoSLocalRule` inside `SKS` (`r.concl.dual ⊢_{SKS} r.prem.dual`)
in at most `4` steps. -/
def sksLocalRuleDual (r : CoSLocalRule) : CoSDeriv .sks r.concl.dual r.prem.dual := by
  cases r with
  | orComm A B => exact ksStep (.andComm B.dual A.dual) rfl
  | andComm A B => exact ksStep (.orComm B.dual A.dual) rfl
  | orAssocL A B C => exact ksStep (.andAssocR A.dual B.dual C.dual) rfl
  | orAssocR A B C => exact ksStep (.andAssocL A.dual B.dual C.dual) rfl
  | andAssocL A B C => exact ksStep (.orAssocR A.dual B.dual C.dual) rfl
  | andAssocR A B C => exact ksStep (.orAssocL A.dual B.dual C.dual) rfl
  | orUnitIntro A => exact ksStep (.andUnitElim A.dual) rfl
  | orUnitElim A => exact ksStep (.andUnitIntro A.dual) rfl
  | andUnitIntro A => exact ksStep (.orUnitElim A.dual) rfl
  | andUnitElim A => exact ksStep (.orUnitIntro A.dual) rfl
  | ttOrIntro => exact ksStep .ffAndElim rfl
  | ttOrElim => exact ksStep .ffAndIntro rfl
  | ffAndIntro => exact ksStep .ttOrElim rfl
  | ffAndElim => exact ksStep .ttOrIntro rfl
  | switch A B C =>
      -- `(A ∧ C) ∨ B` dualizes to `(A* ∨ C*) ∧ B*`; target is `(A* ∧ B*) ∨ C*`.
      exact ksStep (.switch A.dual C.dual B.dual) rfl
  | medial A B C D =>
      -- `(A ∨ C) ∧ (B ∨ D)` dualizes to `(A* ∧ C*) ∨ (B* ∧ D*)`; target is `(A* ∨ B*) ∧ (C* ∨ D*)`.
      exact ksStep (.medial A.dual C.dual B.dual D.dual) rfl
  | aiDown v =>
      -- `(pos v ∨ neg v).dual = neg v ∧ pos v ⊢ pos v ∧ neg v ⊢ ff`
      exact (ksStep (.andComm (.neg v) (.pos v)) rfl).trans (CoSDeriv.single (.aiUp v) rfl)
  | awDownPos v => exact CoSDeriv.single (.awUpNeg v) rfl
  | awDownNeg v => exact CoSDeriv.single (.awUpPos v) rfl
  | uwDown => exact ksStep .uwDown rfl
  | acDownPos v => exact CoSDeriv.single (.acUpNeg v) rfl
  | acDownNeg v => exact CoSDeriv.single (.acUpPos v) rfl
  | acUpPos v => exact ksStep (.acDownNeg v) rfl
  | acUpNeg v => exact ksStep (.acDownPos v) rfl
  | awUpPos v => exact ksStep (.awDownNeg v) rfl
  | awUpNeg v => exact ksStep (.awDownPos v) rfl
  | aiUp v =>
      -- `tt ⊢ pos v ∨ neg v ⊢ neg v ∨ pos v = (pos v ∧ neg v).dual`
      exact (ksStep (.aiDown v) rfl).trans (ksStep (.orComm (.pos v) (.neg v)) rfl)

/-- Step-count bound for `sksLocalRuleDual`: at most `2` steps per local rule. -/
theorem stepCount_sksLocalRuleDual (r : CoSLocalRule) :
    (sksLocalRuleDual r).stepCount ≤ 2 := by
  cases r <;> simp [sksLocalRuleDual, ksStep, CoSDeriv.single]

/-- Max-formula-size bound for `sksLocalRuleDual`. -/
theorem maxFormSize_sksLocalRuleDual (r : CoSLocalRule) :
    (sksLocalRuleDual r).maxFormSize ≤ max r.prem.size r.concl.size := by
  cases r <;>
    simp [sksLocalRuleDual, ksStep, CoSDeriv.single, CoSDeriv.maxFormSize_trans,
      KSForm.dual, KSForm.size, KSForm.dual_size] <;>
    omega

/-- **Exact Top-Down De Morgan Symmetry of `SKS` (`sks_dual`):** every `SKS` derivation `A ⊢ B`
dualizes into an `SKS` derivation `B.dual ⊢ A.dual` with at most `2 * stepCount` steps and identical
`maxFormSize`. -/
def sks_dual {A B : KSForm} : CoSDeriv .sks A B → CoSDeriv .sks B.dual A.dual
  | .refl A => .refl A.dual
  | .step (A := A) (B := M) ctx r _ hp hm rest =>
      let h1 : CoSDeriv .sks M.dual (ctx.dual.fill r.concl.dual) :=
        CoSDeriv.castEq (by rw [hm, KSCtx.fill_dual])
      let h2 := (sksLocalRuleDual r).inCtx ctx.dual
      let h3 : CoSDeriv .sks (ctx.dual.fill r.prem.dual) A.dual :=
        CoSDeriv.castEq (by rw [hp, KSCtx.fill_dual])
      (sks_dual rest).trans (h1.trans (h2.trans h3))

/-- Step-count bound for `sks_dual`. -/
theorem stepCount_sks_dual {A B : KSForm} (d : CoSDeriv .sks A B) :
    (sks_dual d).stepCount ≤ 2 * d.stepCount := by
  induction d with
  | refl _ => simp [sks_dual, CoSDeriv.stepCount]
  | step ctx r _ hp hm rest ih =>
      subst hp; subst hm
      have hloc := stepCount_sksLocalRuleDual r
      simp only [sks_dual, CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx,
        CoSDeriv.stepCount_castEq, CoSDeriv.stepCount]
      omega

/-- Max-formula-size bound for `sks_dual`. -/
theorem maxFormSize_sks_dual {A B : KSForm} (d : CoSDeriv .sks A B) :
    (sks_dual d).maxFormSize ≤ d.maxFormSize := by
  induction d with
  | refl A => simp [sks_dual, CoSDeriv.maxFormSize]
  | step ctx r _ hp hm rest ih =>
      subst hp; subst hm
      have hloc := maxFormSize_sksLocalRuleDual r
      have hr : (ctx.fill r.concl).size ≤ rest.maxFormSize := rest.start_size_le_maxFormSize
      simp only [sks_dual, CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx,
        CoSDeriv.maxFormSize_castEq, CoSDeriv.maxFormSize, KSCtx.size_fill,
        KSCtx.dual_size, KSForm.dual_size] at hr ⊢
      omega

/-! ### General Admissible Rules in Pure Cut-Free `KS` -/

/-- **General Weakening in Pure `KS` (`ks_general_weak`):** `ff ⊢_{KS} A` for every `A : KSForm`. -/
def ks_general_weak {frag : CoSFrag} : (A : KSForm) → CoSDeriv frag .ff A
  | .tt => ksStep .uwDown rfl
  | .ff => .refl .ff
  | .pos v => ksStep (.awDownPos v) rfl
  | .neg v => ksStep (.awDownNeg v) rfl
  | .and A B =>
      (ksStep .ffAndIntro rfl).trans ((ks_general_weak A).andCong (ks_general_weak B))
  | .or A B =>
      (ksStep (.orUnitIntro .ff) rfl).trans ((ks_general_weak A).orCong (ks_general_weak B))

/-- Linear step-count bound for `ks_general_weak`: `≤ 2 * A.size`. -/
theorem stepCount_ks_general_weak {frag : CoSFrag} (A : KSForm) :
    (ks_general_weak (frag := frag) A).stepCount ≤ 2 * A.size := by
  induction A with
  | tt | ff | pos _ | neg _ => simp [ks_general_weak, ksStep, KSForm.size, CoSDeriv.stepCount]
  | and A B ih1 ih2 =>
      simp only [ks_general_weak, CoSDeriv.stepCount_trans, CoSDeriv.stepCount_andCong, ksStep,
        CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]
      omega
  | or A B ih1 ih2 =>
      simp only [ks_general_weak, CoSDeriv.stepCount_trans, CoSDeriv.stepCount_orCong, ksStep,
        CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]
      omega

/-- Exact max-formula-size bound for `ks_general_weak`: `≤ A.size`. -/
theorem maxFormSize_ks_general_weak {frag : CoSFrag} (A : KSForm) :
    (ks_general_weak (frag := frag) A).maxFormSize ≤ A.size := by
  induction A with
  | tt | ff | pos _ | neg _ =>
      simp [ks_general_weak, ksStep, CoSDeriv.single, CoSDeriv.maxFormSize,
        CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]
  | and A B ih1 ih2 =>
      have h1 := CoSDeriv.maxFormSize_andCong
        (ks_general_weak (frag := frag) A) (ks_general_weak (frag := frag) B)
      have hA := A.size_pos
      have hB := B.size_pos
      simp only [ks_general_weak, CoSDeriv.maxFormSize_trans, ksStep, CoSDeriv.single, CoSDeriv.maxFormSize,
        CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size] at h1 ⊢
      omega
  | or A B ih1 ih2 =>
      have h1 := CoSDeriv.maxFormSize_orCong
        (ks_general_weak (frag := frag) A) (ks_general_weak (frag := frag) B)
      have hA := A.size_pos
      have hB := B.size_pos
      simp only [ks_general_weak, CoSDeriv.maxFormSize_trans, ksStep, CoSDeriv.single, CoSDeriv.maxFormSize,
        CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size] at h1 ⊢
      omega

/-- Disjunction weakening on the right (`A ⊢_{KS} A ∨ B`). -/
def ks_weak_orR {frag : CoSFrag} (A B : KSForm) : CoSDeriv frag A (.or A B) :=
  (ksStep (.orUnitIntro A) rfl).trans ((ks_general_weak B).inCtx (.orR A .hole))

/-- Disjunction weakening on the left (`B ⊢_{KS} A ∨ B`). -/
def ks_weak_orL {frag : CoSFrag} (A B : KSForm) : CoSDeriv frag B (.or A B) :=
  (ks_weak_orR B A).trans (ksStep (.orComm B A) rfl)

/-- Step-count bound for `ks_weak_orR`. -/
theorem stepCount_ks_weak_orR {frag : CoSFrag} (A B : KSForm) :
    (ks_weak_orR (frag := frag) A B).stepCount ≤ 2 * B.size + 1 := by
  have := stepCount_ks_general_weak (frag := frag) B
  simp only [ks_weak_orR, CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx, ksStep,
    CoSDeriv.single, CoSDeriv.stepCount]
  omega

/-- Max-formula-size bound for `ks_weak_orR`. -/
theorem maxFormSize_ks_weak_orR {frag : CoSFrag} (A B : KSForm) :
    (ks_weak_orR (frag := frag) A B).maxFormSize ≤ A.size + B.size + 1 := by
  have h1 := maxFormSize_ks_general_weak (frag := frag) B
  have hB := B.size_pos
  simp only [ks_weak_orR, CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, ksStep,
    CoSDeriv.single, CoSDeriv.maxFormSize, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size, KSCtx.size]
  omega

/-- Step-count bound for `ks_weak_orL`. -/
theorem stepCount_ks_weak_orL {frag : CoSFrag} (A B : KSForm) :
    (ks_weak_orL (frag := frag) A B).stepCount ≤ 2 * A.size + 2 := by
  have := stepCount_ks_weak_orR (frag := frag) B A
  simp only [ks_weak_orL, CoSDeriv.stepCount_trans, ksStep, CoSDeriv.single, CoSDeriv.stepCount]
  omega

/-- Max-formula-size bound for `ks_weak_orL`. -/
theorem maxFormSize_ks_weak_orL {frag : CoSFrag} (A B : KSForm) :
    (ks_weak_orL (frag := frag) A B).maxFormSize ≤ A.size + B.size + 1 := by
  have := maxFormSize_ks_weak_orR (frag := frag) B A
  simp only [ks_weak_orL, CoSDeriv.maxFormSize_trans, ksStep, CoSDeriv.single, CoSDeriv.maxFormSize,
    CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]
  omega

/-- **General Identity in Pure `KS` (`ks_general_id`):** `tt ⊢_{KS} A ∨ A.dual` for every `A`. -/
def ks_general_id {frag : CoSFrag} : (A : KSForm) → CoSDeriv frag .tt (.or A A.dual)
  | .tt => ksStep (.orUnitIntro .tt) rfl
  | .ff => (ksStep (.orUnitIntro .tt) rfl).trans (ksStep (.orComm .tt .ff) rfl)
  | .pos v => ksStep (.aiDown v) rfl
  | .neg v => (ksStep (.aiDown v) rfl).trans (ksStep (.orComm (.pos v) (.neg v)) rfl)
  | .and A B =>
      -- `tt ⊢ tt ∧ tt ⊢ (A ∨ A*) ∧ (B ∨ B*) ⊢ ((A ∨ A*) ∧ B) ∨ B* ⊢ ((A ∧ B) ∨ A*) ∨ B* ⊢ (A ∧ B) ∨ (A* ∨ B*)`
      (ksStep (.andUnitIntro .tt) rfl).trans <|
      ((ks_general_id A).andCong (ks_general_id B)).trans <|
      (ksSwitchR (.or A A.dual) B B.dual).trans <|
      ((ksStep (.switch A A.dual B) rfl).inCtx (.orL .hole B.dual)).trans <|
      ksStep (.orAssocL (.and A B) A.dual B.dual) rfl
  | .or A B =>
      -- Dual of `and`: `tt ⊢ (A ∨ A*) ∧ (B ∨ B*) ⊢ A ∨ (A* ∧ (B ∨ B*)) ⊢ A ∨ (B ∨ (A* ∧ B*))`
      -- and then `⊢ (A ∨ B) ∨ (A* ∧ B*)`.
      (ksStep (.andUnitIntro .tt) rfl).trans <|
      ((ks_general_id A).andCong (ks_general_id B)).trans <|
      (ksSwitchLL A A.dual (.or B B.dual)).trans <|
      ((ksSwitchRL A.dual B B.dual).inCtx (.orR A .hole)).trans <|
      ksStep (.orAssocR A B (.and A.dual B.dual)) rfl

/-- Linear step-count bound for `ks_general_id`: `≤ 10 * A.size`. -/
theorem stepCount_ks_general_id {frag : CoSFrag} (A : KSForm) :
    (ks_general_id (frag := frag) A).stepCount ≤ 10 * A.size := by
  induction A with
  | tt | ff | pos _ | neg _ =>
      simp [ks_general_id, ksStep, CoSDeriv.single, KSForm.size]
  | and A B ih1 ih2 =>
      simp [ks_general_id, ksSwitchR, ksStep, CoSDeriv.single, CoSDeriv.inCtx, KSForm.size]
      omega
  | or A B ih1 ih2 =>
      simp [ks_general_id, ksSwitchLL, ksSwitchRL, ksSwitchR, ksStep, CoSDeriv.single,
        CoSDeriv.inCtx, KSForm.size]
      omega

/-- Linear max-formula-size bound for `ks_general_id`: `≤ 2 * A.size + 1`. -/
theorem maxFormSize_ks_general_id {frag : CoSFrag} (A : KSForm) :
    (ks_general_id (frag := frag) A).maxFormSize ≤ 2 * A.size + 1 := by
  induction A with
  | tt | ff | pos _ | neg _ =>
      simp [ks_general_id, ksStep, CoSDeriv.single, KSForm.size, KSForm.dual]
  | and A B ih1 ih2 =>
      have hcong := CoSDeriv.maxFormSize_andCong
        (ks_general_id (frag := frag) A) (ks_general_id (frag := frag) B)
      have hA := A.size_pos
      have hB := B.size_pos
      simp [ks_general_id, ksSwitchR, ksStep, CoSDeriv.single, CoSDeriv.inCtx,
        KSForm.size, KSCtx.size] at hcong ⊢
      omega
  | or A B ih1 ih2 =>
      have hcong := CoSDeriv.maxFormSize_andCong
        (ks_general_id (frag := frag) A) (ks_general_id (frag := frag) B)
      have hA := A.size_pos
      have hB := B.size_pos
      simp [ks_general_id, ksSwitchLL, ksSwitchRL, ksSwitchR, ksStep, CoSDeriv.single,
        CoSDeriv.inCtx, KSForm.size, KSCtx.size] at hcong ⊢
      omega

/-- **General Contraction in Pure `KS` (`ks_general_contr`):** `A ∨ A ⊢_{KS} A` for every `A`,
proved constructively via medial `m` and atomic contraction `ac↓`. -/
def ks_general_contr {frag : CoSFrag} : (A : KSForm) → CoSDeriv frag (.or A A) A
  | .tt => ksStep .ttOrElim rfl
  | .ff => ksStep (.orUnitElim .ff) rfl
  | .pos v => ksStep (.acDownPos v) rfl
  | .neg v => ksStep (.acDownNeg v) rfl
  | .and A B =>
      (ksStep (.medial A B A B) rfl).trans ((ks_general_contr A).andCong (ks_general_contr B))
  | .or A B =>
      -- `(A ∨ B) ∨ (A ∨ B) ⊢ A ∨ (B ∨ (A ∨ B)) ⊢ A ∨ ((B ∨ A) ∨ B) ⊢ A ∨ ((A ∨ B) ∨ B)
      --  ⊢ A ∨ (A ∨ (B ∨ B)) ⊢ (A ∨ A) ∨ (B ∨ B) ⊢ A ∨ B`
      (ksStep (.orAssocL A B (.or A B)) rfl).trans <|
      ((ksStep (.orAssocR B A B) rfl).inCtx (.orR A .hole)).trans <|
      ((ksStep (.orComm B A) rfl).inCtx (.orR A (.orL .hole B))).trans <|
      ((ksStep (.orAssocL A B B) rfl).inCtx (.orR A .hole)).trans <|
      (ksStep (.orAssocR A A (.or B B)) rfl).trans <|
      (ks_general_contr A).orCong (ks_general_contr B)

/-- Linear step-count bound for `ks_general_contr`: `≤ 6 * A.size`. -/
theorem stepCount_ks_general_contr {frag : CoSFrag} (A : KSForm) :
    (ks_general_contr (frag := frag) A).stepCount ≤ 6 * A.size := by
  induction A with
  | tt | ff | pos _ | neg _ => simp [ks_general_contr, ksStep, CoSDeriv.stepCount, KSForm.size]
  | and A B ih1 ih2 =>
      simp only [ks_general_contr, CoSDeriv.stepCount_trans, CoSDeriv.stepCount_andCong, ksStep,
        CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]
      omega
  | or A B ih1 ih2 =>
      simp only [ks_general_contr, CoSDeriv.stepCount_trans, CoSDeriv.stepCount_orCong,
        CoSDeriv.stepCount_inCtx, ksStep, CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]
      omega

/-- Exact max-formula-size bound for `ks_general_contr`: `≤ 2 * A.size + 1`. -/
theorem maxFormSize_ks_general_contr {frag : CoSFrag} (A : KSForm) :
    (ks_general_contr (frag := frag) A).maxFormSize ≤ 2 * A.size + 1 := by
  induction A with
  | tt | ff | pos _ | neg _ =>
      simp [ks_general_contr, ksStep, CoSDeriv.single, CoSDeriv.maxFormSize,
        CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]
  | and A B ih1 ih2 =>
      have hcong := CoSDeriv.maxFormSize_andCong
        (ks_general_contr (frag := frag) A) (ks_general_contr (frag := frag) B)
      simp only [ks_general_contr, CoSDeriv.maxFormSize_trans, ksStep, CoSDeriv.single, CoSDeriv.maxFormSize,
        CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size] at hcong ⊢
      omega
  | or A B ih1 ih2 =>
      have hcong := CoSDeriv.maxFormSize_orCong
        (ks_general_contr (frag := frag) A) (ks_general_contr (frag := frag) B)
      simp only [ks_general_contr, CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx,
        ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, CoSLocalRule.prem, CoSLocalRule.concl,
        KSForm.size, KSCtx.size] at hcong ⊢
      omega

/-- Factor common disjunct `T` out of a conjunction in pure `KS`:
`(A ∨ T) ∧ (B ∨ T) ⊢_{KS} (A ∧ B) ∨ T`. -/
def ks_pull_or_and {frag : CoSFrag} (A B T : KSForm) :
    CoSDeriv frag (.and (.or A T) (.or B T)) (.or (.and A B) T) :=
  (ksStep (.switch A T (.or B T)) rfl).trans <|
  ((ksSwitchR A B T).inCtx (.orL .hole T)).trans <|
  (ksStep (.orAssocL (.and A B) T T) rfl).trans <|
  (ks_general_contr T).inCtx (.orR (.and A B) .hole)

/-- Step-count bound for `ks_pull_or_and`. -/
theorem stepCount_ks_pull_or_and {frag : CoSFrag} (A B T : KSForm) :
    (ks_pull_or_and (frag := frag) A B T).stepCount ≤ 6 * T.size + 5 := by
  have := stepCount_ks_general_contr (frag := frag) T
  simp only [ks_pull_or_and, ksSwitchR, CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx,
    ksStep, CoSDeriv.single, CoSDeriv.stepCount]
  omega

/-- Max-formula-size bound for `ks_pull_or_and`. -/
theorem maxFormSize_ks_pull_or_and {frag : CoSFrag} (A B T : KSForm) :
    (ks_pull_or_and (frag := frag) A B T).maxFormSize ≤ A.size + B.size + 2 * T.size + 3 := by
  have := maxFormSize_ks_general_contr (frag := frag) T
  simp only [ks_pull_or_and, ksSwitchR, CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx,
    ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, CoSLocalRule.prem, CoSLocalRule.concl,
    KSForm.size, KSCtx.size]
  omega

/-- Factor common disjunct `T` out of a disjunction in pure `KS`:
`(A ∨ T) ∨ (B ∨ T) ⊢_{KS} (A ∨ B) ∨ T`. -/
def ks_pull_or_or {frag : CoSFrag} (A B T : KSForm) :
    CoSDeriv frag (.or (.or A T) (.or B T)) (.or (.or A B) T) :=
  (ksStep (.orAssocL A T (.or B T)) rfl).trans <|
  ((ksStep (.orAssocR T B T) rfl).inCtx (.orR A .hole)).trans <|
  ((ksStep (.orComm T B) rfl).inCtx (.orR A (.orL .hole T))).trans <|
  ((ksStep (.orAssocL B T T) rfl).inCtx (.orR A .hole)).trans <|
  (ksStep (.orAssocR A B (.or T T)) rfl).trans <|
  (ks_general_contr T).inCtx (.orR (.or A B) .hole)

/-- Step-count bound for `ks_pull_or_or`. -/
theorem stepCount_ks_pull_or_or {frag : CoSFrag} (A B T : KSForm) :
    (ks_pull_or_or (frag := frag) A B T).stepCount ≤ 6 * T.size + 5 := by
  have := stepCount_ks_general_contr (frag := frag) T
  simp only [ks_pull_or_or, CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx,
    ksStep, CoSDeriv.single, CoSDeriv.stepCount]
  omega

/-- Max-formula-size bound for `ks_pull_or_or`. -/
theorem maxFormSize_ks_pull_or_or {frag : CoSFrag} (A B T : KSForm) :
    (ks_pull_or_or (frag := frag) A B T).maxFormSize ≤ A.size + B.size + 2 * T.size + 3 := by
  have := maxFormSize_ks_general_contr (frag := frag) T
  simp only [ks_pull_or_or, CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx,
    ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, CoSLocalRule.prem, CoSLocalRule.concl,
    KSForm.size, KSCtx.size]
  omega

/-- **Deep Context Push in Pure `KS` (`ks_ctx_push_and`):** push an outer conjunct `X` down to the
hole of any deep context `C`: `X ∧ C[tt] ⊢_{KS} C[X]` in `O(|C|)` steps. -/
def ks_ctx_push_and {frag : CoSFrag} :
    (C : KSCtx) → (X : KSForm) → CoSDeriv frag (.and X (C.fill .tt)) (C.fill X)
  | .hole, X => ksStep (.andUnitElim X) rfl
  | .andL C R, X =>
      (ksStep (.andAssocR X (C.fill .tt) R) rfl).trans <|
      (ks_ctx_push_and C X).inCtx (.andL .hole R)
  | .andR L C, X =>
      (ksStep (.andAssocR X L (C.fill .tt)) rfl).trans <|
      ((ksStep (.andComm X L) rfl).inCtx (.andL .hole (C.fill .tt))).trans <|
      (ksStep (.andAssocL L X (C.fill .tt)) rfl).trans <|
      (ks_ctx_push_and C X).inCtx (.andR L .hole)
  | .orL C R, X =>
      (ksSwitchR X (C.fill .tt) R).trans <|
      (ks_ctx_push_and C X).inCtx (.orL .hole R)
  | .orR L C, X =>
      (ksSwitchRL X L (C.fill .tt)).trans <|
      (ks_ctx_push_and C X).inCtx (.orR L .hole)

/-- Linear step-count bound for `ks_ctx_push_and`: `≤ 4 * C.size + 1`. -/
theorem stepCount_ks_ctx_push_and {frag : CoSFrag} (C : KSCtx) (X : KSForm) :
    (ks_ctx_push_and (frag := frag) C X).stepCount ≤ 4 * C.size + 1 := by
  induction C with
  | hole => simp [ks_ctx_push_and, ksStep, CoSDeriv.single, KSCtx.size]
  | andL C R ih =>
      simp [ks_ctx_push_and, ksStep, CoSDeriv.single, KSCtx.size]; omega
  | andR L C ih =>
      simp [ks_ctx_push_and, ksStep, CoSDeriv.single, CoSDeriv.inCtx, KSCtx.size]; omega
  | orL C R ih =>
      simp [ks_ctx_push_and, ksSwitchR, ksStep, CoSDeriv.single, CoSDeriv.inCtx, KSCtx.size]; omega
  | orR L C ih =>
      have := L.size_pos
      simp [ks_ctx_push_and, ksSwitchRL, ksSwitchR, ksStep, CoSDeriv.single, CoSDeriv.inCtx,
        KSCtx.size]; omega

/-- Linear max-formula-size bound for `ks_ctx_push_and`: `≤ C.size + X.size + 2`. -/
theorem maxFormSize_ks_ctx_push_and {frag : CoSFrag} (C : KSCtx) (X : KSForm) :
    (ks_ctx_push_and (frag := frag) C X).maxFormSize ≤ C.size + X.size + 2 := by
  induction C with
  | hole =>
      simp [ks_ctx_push_and, ksStep, CoSDeriv.single, KSCtx.size, KSForm.size]; omega
  | andL C R ih =>
      simp only [ks_ctx_push_and, CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, ksStep,
        CoSDeriv.single, CoSDeriv.maxFormSize, CoSLocalRule.prem, CoSLocalRule.concl,
        KSCtx.size, KSCtx.size_fill, KSForm.size]; omega
  | andR L C ih =>
      simp only [ks_ctx_push_and, CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, ksStep,
        CoSDeriv.single, CoSDeriv.maxFormSize, CoSLocalRule.prem, CoSLocalRule.concl,
        KSCtx.size, KSCtx.size_fill, KSForm.size]; omega
  | orL C R ih =>
      simp only [ks_ctx_push_and, ksSwitchR, CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx,
        ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, CoSLocalRule.prem, CoSLocalRule.concl,
        KSCtx.size, KSCtx.size_fill, KSForm.size]; omega
  | orR L C ih =>
      simp only [ks_ctx_push_and, ksSwitchRL, ksSwitchR, CoSDeriv.maxFormSize_trans,
        CoSDeriv.maxFormSize_inCtx, ksStep, CoSDeriv.single, CoSDeriv.maxFormSize,
        CoSLocalRule.prem, CoSLocalRule.concl, KSCtx.size, KSCtx.size_fill, KSForm.size]; omega

/-- **Deep Context Extraction in Pure `KS` (`ks_ctx_extract_or`):** pull any formula `X` out of an
arbitrary deep context `C` into a top-level disjunct, leaving `ff` in the hole:
`C[X] ⊢_{KS} C[ff] ∨ X` in `O(|C|)` pure `KS` steps! This is the engine of atomic-cut deferral. -/
def ks_ctx_extract_or {frag : CoSFrag} :
    (C : KSCtx) → (X : KSForm) → CoSDeriv frag (C.fill X) (.or (C.fill .ff) X)
  | .hole, X =>
      (ksStep (.orUnitIntro X) rfl).trans (ksStep (.orComm X .ff) rfl)
  | .andL C R, X =>
      ((ks_ctx_extract_or C X).inCtx (.andL .hole R)).trans <|
      ksStep (.switch (C.fill .ff) X R) rfl
  | .andR L C, X =>
      ((ks_ctx_extract_or C X).inCtx (.andR L .hole)).trans <|
      ksSwitchR L (C.fill .ff) X
  | .orL C R, X =>
      ((ks_ctx_extract_or C X).inCtx (.orL .hole R)).trans <|
      (ksStep (.orAssocL (C.fill .ff) X R) rfl).trans <|
      ((ksStep (.orComm X R) rfl).inCtx (.orR (C.fill .ff) .hole)).trans <|
      ksStep (.orAssocR (C.fill .ff) R X) rfl
  | .orR L C, X =>
      ((ks_ctx_extract_or C X).inCtx (.orR L .hole)).trans <|
      ksStep (.orAssocR L (C.fill .ff) X) rfl

/-- Linear step-count bound for `ks_ctx_extract_or`: `≤ 3 * C.size + 2`. -/
theorem stepCount_ks_ctx_extract_or {frag : CoSFrag} (C : KSCtx) (X : KSForm) :
    (ks_ctx_extract_or (frag := frag) C X).stepCount ≤ 3 * C.size + 2 := by
  induction C with
  | hole => simp [ks_ctx_extract_or, ksStep, KSCtx.size]
  | andL C R ih =>
      simp only [ks_ctx_extract_or, CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx, ksStep,
        CoSDeriv.single, CoSDeriv.stepCount, KSCtx.size]; omega
  | andR L C ih =>
      simp only [ks_ctx_extract_or, ksSwitchR, CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx,
        ksStep, CoSDeriv.single, CoSDeriv.stepCount, KSCtx.size]; omega
  | orL C R ih =>
      simp only [ks_ctx_extract_or, CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx, ksStep,
        CoSDeriv.single, CoSDeriv.stepCount, KSCtx.size]; omega
  | orR L C ih =>
      simp only [ks_ctx_extract_or, CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx, ksStep,
        CoSDeriv.single, CoSDeriv.stepCount, KSCtx.size]; omega

/-- Linear max-formula-size bound for `ks_ctx_extract_or`: `≤ C.size + X.size + 2`. -/
theorem maxFormSize_ks_ctx_extract_or {frag : CoSFrag} (C : KSCtx) (X : KSForm) :
    (ks_ctx_extract_or (frag := frag) C X).maxFormSize ≤ C.size + X.size + 2 := by
  induction C with
  | hole =>
      simp [ks_ctx_extract_or, ksStep, CoSDeriv.single, KSCtx.size, KSForm.size]; omega
  | andL C R ih =>
      simp only [ks_ctx_extract_or, CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, ksStep,
        CoSDeriv.single, CoSDeriv.maxFormSize, CoSLocalRule.prem, CoSLocalRule.concl,
        KSCtx.size, KSCtx.size_fill, KSForm.size]; omega
  | andR L C ih =>
      simp only [ks_ctx_extract_or, ksSwitchR, CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx,
        ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, CoSLocalRule.prem, CoSLocalRule.concl,
        KSCtx.size, KSCtx.size_fill, KSForm.size]; omega
  | orL C R ih =>
      simp only [ks_ctx_extract_or, CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, ksStep,
        CoSDeriv.single, CoSDeriv.maxFormSize, CoSLocalRule.prem, CoSLocalRule.concl,
        KSCtx.size, KSCtx.size_fill, KSForm.size]; omega
  | orR L C ih =>
      simp only [ks_ctx_extract_or, CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, ksStep,
        CoSDeriv.single, CoSDeriv.maxFormSize, CoSLocalRule.prem, CoSLocalRule.concl,
        KSCtx.size, KSCtx.size_fill, KSForm.size]; omega

/-- Duplicated left identity in pure `KS`: `tt ⊢_{KS} A^m ∨ B` given `tt ⊢_{KS} A ∨ B`. -/
def ks_dup_left {frag : CoSFrag} {A B : KSForm} (d : CoSDeriv frag .tt (.or A B)) :
    (m : Nat) → CoSDeriv frag .tt (.or (A.powAnd m) B)
  | 0 => ks_weak_orR .tt B
  | m + 1 =>
      (ksStep (.andUnitIntro .tt) rfl).trans <|
      (d.andCong (ks_dup_left d m)).trans <|
      ks_pull_or_and A (A.powAnd m) B

/-- **Duplicated General Identity in Pure `KS` (`ks_dup_id`):**
`tt ⊢_{KS} A^m ∨ (A.dual)^n` for any formula `A` and any multiplicities `m, n`. -/
def ks_dup_id {frag : CoSFrag} (A : KSForm) (m n : Nat) :
    CoSDeriv frag .tt (.or (A.powAnd m) (A.dual.powAnd n)) :=
  let d1 : CoSDeriv frag .tt (.or (A.powAnd m) A.dual) := ks_dup_left (ks_general_id A) m
  let d2 : CoSDeriv frag .tt (.or A.dual (A.powAnd m)) :=
    d1.trans (ksStep (.orComm (A.powAnd m) A.dual) rfl)
  let d3 : CoSDeriv frag .tt (.or (A.dual.powAnd n) (A.powAnd m)) := ks_dup_left d2 n
  d3.trans (ksStep (.orComm (A.dual.powAnd n) (A.powAnd m)) rfl)

/-- Split `A^(m + n) ⊢_{KS} A^m ∧ A^n` in pure `KS`. -/
def ks_powAnd_split {frag : CoSFrag} (A : KSForm) :
    (m n : Nat) → CoSDeriv frag (A.powAnd (m + n)) (.and (A.powAnd m) (A.powAnd n))
  | 0, n =>
      (Nat.zero_add n).symm ▸
        ((ksStep (.andUnitIntro (A.powAnd n)) rfl).trans
          (ksStep (.andComm (A.powAnd n) .tt) rfl))
  | m + 1, n =>
      have h : m + 1 + n = (m + n) + 1 := by omega
      h ▸ (((ks_powAnd_split A m n).inCtx (.andR A .hole)).trans
        (ksStep (.andAssocR A (A.powAnd m) (A.powAnd n)) rfl))

/-! ### General Up-Rules in `KS⁺`, `CutFreeSKS`, and `SKS` -/

/-- **General Co-Contraction in `KS⁺ = KS + ac↑` (`ksPlus_general_cocontr`):**
`A ⊢_{KS⁺} A ∧ A` for every `A : KSForm`, using only medial `m` and atomic `ac↑` (zero `ai↑`,
zero `aw↑`). -/
def ksPlus_general_cocontr {frag : CoSFrag} (hfrag : CoSFrag.le .ksPlus frag) :
    (A : KSForm) → CoSDeriv frag A (.and A A)
  | .tt => ksStep (.andUnitIntro .tt) rfl
  | .ff => ksStep .ffAndIntro rfl
  | .pos v => (CoSDeriv.single (.acUpPos v) rfl).liftFrag hfrag
  | .neg v => (CoSDeriv.single (.acUpNeg v) rfl).liftFrag hfrag
  | .and A B =>
      ((ksPlus_general_cocontr hfrag A).andCong (ksPlus_general_cocontr hfrag B)).trans <|
      (ksStep (.andAssocL A A (.and B B)) rfl).trans <|
      ((ksStep (.andAssocR A B B) rfl).inCtx (.andR A .hole)).trans <|
      ((ksStep (.andComm A B) rfl).inCtx (.andR A (.andL .hole B))).trans <|
      ((ksStep (.andAssocL B A B) rfl).inCtx (.andR A .hole)).trans <|
      ksStep (.andAssocR A B (.and A B)) rfl
  | .or A B =>
      ((ksPlus_general_cocontr hfrag A).orCong (ksPlus_general_cocontr hfrag B)).trans <|
      ksStep (.medial A A B B) rfl

/-- Linear step-count bound for `ksPlus_general_cocontr`: `≤ 6 * A.size`. -/
theorem stepCount_ksPlus_general_cocontr {frag : CoSFrag} (hfrag : CoSFrag.le .ksPlus frag)
    (A : KSForm) : (ksPlus_general_cocontr hfrag A).stepCount ≤ 6 * A.size := by
  induction A with
  | tt | ff | pos _ | neg _ =>
      simp [ksPlus_general_cocontr, ksStep, CoSDeriv.stepCount, KSForm.size]
  | and A B ih1 ih2 =>
      simp only [ksPlus_general_cocontr, CoSDeriv.stepCount_trans, CoSDeriv.stepCount_andCong,
        CoSDeriv.stepCount_inCtx, ksStep, CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]; omega
  | or A B ih1 ih2 =>
      simp only [ksPlus_general_cocontr, CoSDeriv.stepCount_trans, CoSDeriv.stepCount_orCong,
        ksStep, CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]; omega

/-- Linear max-formula-size bound for `ksPlus_general_cocontr`: `≤ 2 * A.size + 1`. -/
theorem maxFormSize_ksPlus_general_cocontr {frag : CoSFrag} (hfrag : CoSFrag.le .ksPlus frag)
    (A : KSForm) : (ksPlus_general_cocontr hfrag A).maxFormSize ≤ 2 * A.size + 1 := by
  induction A with
  | tt | ff | pos _ | neg _ =>
      simp [ksPlus_general_cocontr, ksStep, CoSDeriv.single, CoSDeriv.maxFormSize,
        CoSDeriv.liftFrag, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]
  | and A B ih1 ih2 =>
      have hcong := CoSDeriv.maxFormSize_andCong
        (ksPlus_general_cocontr hfrag A) (ksPlus_general_cocontr hfrag B)
      simp only [ksPlus_general_cocontr, CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx,
        ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, CoSLocalRule.prem, CoSLocalRule.concl,
        KSForm.size, KSCtx.size] at hcong ⊢
      omega
  | or A B ih1 ih2 =>
      have hcong := CoSDeriv.maxFormSize_orCong
        (ksPlus_general_cocontr hfrag A) (ksPlus_general_cocontr hfrag B)
      simp only [ksPlus_general_cocontr, CoSDeriv.maxFormSize_trans, ksStep,
        CoSDeriv.single, CoSDeriv.maxFormSize, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size] at hcong ⊢
      omega

/-- Duplicate `A` into `A.powAnd (m + 1)` inside `KS⁺` (zero `ai↑`, zero `aw↑`). -/
def ksPlus_to_powAnd {frag : CoSFrag} (hfrag : CoSFrag.le .ksPlus frag) (A : KSForm) :
    (m : Nat) → CoSDeriv frag A (A.powAnd (m + 1))
  | 0 => ksStep (.andUnitIntro A) rfl
  | m + 1 =>
      (ksPlus_general_cocontr hfrag A).trans ((ksPlus_to_powAnd hfrag A m).inCtx (.andR A .hole))

/-- Step-count bound for `ksPlus_to_powAnd`. -/
theorem stepCount_ksPlus_to_powAnd {frag : CoSFrag} (hfrag : CoSFrag.le .ksPlus frag)
    (A : KSForm) : ∀ m : Nat, (ksPlus_to_powAnd hfrag A m).stepCount ≤ m * (6 * A.size) + 1
  | 0 => by simp [ksPlus_to_powAnd, ksStep, CoSDeriv.single]
  | m + 1 => by
      have ih := stepCount_ksPlus_to_powAnd hfrag A m
      have hc := stepCount_ksPlus_general_cocontr hfrag A
      have hmul : (m + 1) * (6 * A.size) = m * (6 * A.size) + 6 * A.size := by
        rw [Nat.add_mul, Nat.one_mul]
      have h1 : (ksPlus_to_powAnd hfrag A (m + 1)).stepCount =
          (ksPlus_general_cocontr hfrag A).stepCount +
            (CoSDeriv.inCtx (.andR A .hole) (ksPlus_to_powAnd hfrag A m)).stepCount :=
        CoSDeriv.stepCount_trans _ _
      rw [h1, CoSDeriv.stepCount_inCtx]
      omega

/-- Max-formula-size bound for `ksPlus_to_powAnd`. -/
theorem maxFormSize_ksPlus_to_powAnd {frag : CoSFrag} (hfrag : CoSFrag.le .ksPlus frag)
    (A : KSForm) :
    ∀ m : Nat, (ksPlus_to_powAnd hfrag A m).maxFormSize ≤ (m + 1) * (A.size + 1) + 1
  | 0 => by
      simp [ksPlus_to_powAnd, ksStep, CoSDeriv.single, KSForm.size]
      omega
  | m + 1 => by
      have ih := maxFormSize_ksPlus_to_powAnd hfrag A m
      have hc := maxFormSize_ksPlus_general_cocontr hfrag A
      have hmul : (m + 1 + 1) * (A.size + 1) = (m + 1) * (A.size + 1) + (A.size + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      have hpos : A.size + 1 ≤ (m + 1) * (A.size + 1) :=
        Nat.le_mul_of_pos_left (A.size + 1) (Nat.succ_pos m)
      have h1 : (ksPlus_to_powAnd hfrag A (m + 1)).maxFormSize =
          max (ksPlus_general_cocontr hfrag A).maxFormSize
            (CoSDeriv.inCtx (.andR A .hole) (ksPlus_to_powAnd hfrag A m)).maxFormSize :=
        CoSDeriv.maxFormSize_trans _ _
      rw [h1, CoSDeriv.maxFormSize_inCtx]
      simp only [KSCtx.size]
      omega

/-- **General Co-Weakening in `CutFreeSKS` (`ksUp_general_coweak`):** `A ⊢_{KS + ac↑ + aw↑} tt`
for every `A : KSForm`. -/
def ksUp_general_coweak {frag : CoSFrag} (hfrag : CoSFrag.le .ksUp frag) :
    (A : KSForm) → CoSDeriv frag A .tt
  | .tt => .refl .tt
  | .ff => ksStep .uwDown rfl
  | .pos v => (CoSDeriv.single (.awUpPos v) rfl).liftFrag hfrag
  | .neg v => (CoSDeriv.single (.awUpNeg v) rfl).liftFrag hfrag
  | .and A B =>
      ((ksUp_general_coweak hfrag A).andCong (ksUp_general_coweak hfrag B)).trans
        (ksStep (.andUnitElim .tt) rfl)
  | .or A B =>
      ((ksUp_general_coweak hfrag A).orCong (ksUp_general_coweak hfrag B)).trans
        (ksStep .ttOrElim rfl)

/-- Linear step-count bound for `ksUp_general_coweak`: `≤ 2 * A.size`. -/
theorem stepCount_ksUp_general_coweak {frag : CoSFrag} (hfrag : CoSFrag.le .ksUp frag)
    (A : KSForm) : (ksUp_general_coweak hfrag A).stepCount ≤ 2 * A.size := by
  induction A with
  | tt | ff | pos _ | neg _ =>
      simp [ksUp_general_coweak, ksStep, CoSDeriv.stepCount, KSForm.size]
  | and A B ih1 ih2 =>
      simp only [ksUp_general_coweak, CoSDeriv.stepCount_trans, CoSDeriv.stepCount_andCong,
        ksStep, CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]; omega
  | or A B ih1 ih2 =>
      simp only [ksUp_general_coweak, CoSDeriv.stepCount_trans, CoSDeriv.stepCount_orCong,
        ksStep, CoSDeriv.single, CoSDeriv.stepCount, KSForm.size]; omega

/-- Exact max-formula-size bound for `ksUp_general_coweak`: `≤ A.size`. -/
theorem maxFormSize_ksUp_general_coweak {frag : CoSFrag} (hfrag : CoSFrag.le .ksUp frag)
    (A : KSForm) : (ksUp_general_coweak hfrag A).maxFormSize ≤ A.size := by
  induction A with
  | tt | ff | pos _ | neg _ =>
      simp [ksUp_general_coweak, ksStep, CoSDeriv.single, CoSDeriv.maxFormSize,
        CoSDeriv.liftFrag, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]
  | and A B ih1 ih2 =>
      have hcong := CoSDeriv.maxFormSize_andCong
        (ksUp_general_coweak hfrag A) (ksUp_general_coweak hfrag B)
      have hA := A.size_pos
      have hB := B.size_pos
      simp only [ksUp_general_coweak, CoSDeriv.maxFormSize_trans, ksStep,
        CoSDeriv.single, CoSDeriv.maxFormSize, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size] at hcong ⊢
      omega
  | or A B ih1 ih2 =>
      have hcong := CoSDeriv.maxFormSize_orCong
        (ksUp_general_coweak hfrag A) (ksUp_general_coweak hfrag B)
      have hA := A.size_pos
      have hB := B.size_pos
      simp only [ksUp_general_coweak, CoSDeriv.maxFormSize_trans, ksStep,
        CoSDeriv.single, CoSDeriv.maxFormSize, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size] at hcong ⊢
      omega

/-- Left conjunction projection `A ∧ B ⊢_{CutFreeSKS} A`. -/
def ksUp_projL {frag : CoSFrag} (hfrag : CoSFrag.le .ksUp frag) (A B : KSForm) :
    CoSDeriv frag (.and A B) A :=
  ((ksUp_general_coweak hfrag B).inCtx (.andR A .hole)).trans (ksStep (.andUnitElim A) rfl)

/-- Right conjunction projection `A ∧ B ⊢_{CutFreeSKS} B`. -/
def ksUp_projR {frag : CoSFrag} (hfrag : CoSFrag.le .ksUp frag) (A B : KSForm) :
    CoSDeriv frag (.and A B) B :=
  (ksStep (.andComm A B) rfl).trans (ksUp_projL hfrag B A)

/-- Step-count bound for `ksUp_projL`. -/
theorem stepCount_ksUp_projL {frag : CoSFrag} (hfrag : CoSFrag.le .ksUp frag) (A B : KSForm) :
    (ksUp_projL hfrag A B).stepCount ≤ 2 * B.size + 1 := by
  have := stepCount_ksUp_general_coweak hfrag B
  simp only [ksUp_projL, CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx, ksStep,
    CoSDeriv.single, CoSDeriv.stepCount]; omega

/-- Max-formula-size bound for `ksUp_projL`. -/
theorem maxFormSize_ksUp_projL {frag : CoSFrag} (hfrag : CoSFrag.le .ksUp frag) (A B : KSForm) :
    (ksUp_projL hfrag A B).maxFormSize ≤ A.size + B.size + 1 := by
  have h1 := maxFormSize_ksUp_general_coweak hfrag B
  have hB := B.size_pos
  dsimp only [ksUp_projL]
  rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx]
  simp [ksStep, CoSDeriv.single, KSCtx.size, KSForm.size]
  omega

/-- Step-count bound for `ksUp_projR`. -/
theorem stepCount_ksUp_projR {frag : CoSFrag} (hfrag : CoSFrag.le .ksUp frag) (A B : KSForm) :
    (ksUp_projR hfrag A B).stepCount ≤ 2 * A.size + 2 := by
  have := stepCount_ksUp_projL hfrag B A
  simp only [ksUp_projR, CoSDeriv.stepCount_trans, ksStep, CoSDeriv.single, CoSDeriv.stepCount]; omega

/-- Max-formula-size bound for `ksUp_projR`. -/
theorem maxFormSize_ksUp_projR {frag : CoSFrag} (hfrag : CoSFrag.le .ksUp frag) (A B : KSForm) :
    (ksUp_projR hfrag A B).maxFormSize ≤ A.size + B.size + 1 := by
  have := maxFormSize_ksUp_projL hfrag B A
  simp only [ksUp_projR, CoSDeriv.maxFormSize_trans, ksStep, CoSDeriv.single, CoSDeriv.maxFormSize,
    CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]; omega

/-- Helper: equality cast on the start formula preserves `stepCount`. -/
private theorem stepCount_cast_start {frag : CoSFrag} {A₁ A₂ B : KSForm} (h : A₁ = A₂)
    (d : CoSDeriv frag A₁ B) : (h ▸ d).stepCount = d.stepCount := by
  cases h; rfl

/-- Helper: equality cast on the start formula preserves `maxFormSize`. -/
private theorem maxFormSize_cast_start {frag : CoSFrag} {A₁ A₂ B : KSForm} (h : A₁ = A₂)
    (d : CoSDeriv frag A₁ B) : (h ▸ d).maxFormSize = d.maxFormSize := by
  cases h; rfl

/-- **General Cut in `SKS` (`sks_general_cut`):** `A ∧ A.dual ⊢_{SKS} ff` for every `A : KSForm`,
obtained directly by dualizing `ks_general_id A.dual`. -/
def sks_general_cut (A : KSForm) : CoSDeriv .sks (.and A A.dual) .ff :=
  have h : (KSForm.or A.dual A.dual.dual).dual = .and A A.dual := by
    simp [KSForm.dual]
  h ▸ sks_dual (ks_general_id (frag := .sks) A.dual)

/-- Linear step-count bound for `sks_general_cut`: `≤ 20 * A.size`. -/
theorem stepCount_sks_general_cut (A : KSForm) :
    (sks_general_cut A).stepCount ≤ 20 * A.size := by
  have h1 := stepCount_sks_dual (ks_general_id (frag := .sks) A.dual)
  have h2 := stepCount_ks_general_id (frag := .sks) A.dual
  simp only [KSForm.dual_size] at h2
  have heq : (sks_general_cut A).stepCount =
      (sks_dual (ks_general_id (frag := .sks) A.dual)).stepCount :=
    stepCount_cast_start _ _
  omega

/-- Linear max-formula-size bound for `sks_general_cut`: `≤ 2 * A.size + 1`. -/
theorem maxFormSize_sks_general_cut (A : KSForm) :
    (sks_general_cut A).maxFormSize ≤ 2 * A.size + 1 := by
  have h1 := maxFormSize_sks_dual (ks_general_id (frag := .sks) A.dual)
  have h2 := maxFormSize_ks_general_id (frag := .sks) A.dual
  simp only [KSForm.dual_size] at h2
  have heq : (sks_general_cut A).maxFormSize =
      (sks_dual (ks_general_id (frag := .sks) A.dual)).maxFormSize :=
    maxFormSize_cast_start _ _
  omega

/-- **Cut-Based Modus Ponens in `SKS` (`sks_modus_ponens`):** from `tt ⊢_{SKS} φ.dual ∨ ψ` and
`tt ⊢_{SKS} φ`, derive `tt ⊢_{SKS} ψ` via switch + `sks_general_cut`. -/
def sks_modus_ponens {φ ψ : KSForm}
    (dImp : SKSProof (.or φ.dual ψ)) (dAnt : SKSProof φ) : SKSProof ψ :=
  (ksStep (.andUnitIntro .tt) rfl).trans <|
  (dAnt.andCong dImp).trans <|
  (ksSwitchR φ φ.dual ψ).trans <|
  ((sks_general_cut φ).inCtx (.orL .hole ψ)).trans <|
  (ksStep (.orComm .ff ψ) rfl).trans <|
  ksStep (.orUnitElim ψ) rfl

/-- Constant-size derivation of `aw↑` (`pos v ⊢ tt`) using ONLY `KS + ai↑`. -/
def sks_awUpPos_via_aiUp (v : Nat) : CoSDeriv .sks (.pos v) .tt :=
  (ksStep (.andUnitIntro (.pos v)) rfl).trans <|
  ((ksStep (.orUnitIntro .tt) rfl).inCtx (.andR (.pos v) .hole)).trans <|
  ((ksStep (.orComm .tt .ff) rfl).inCtx (.andR (.pos v) .hole)).trans <|
  ((ksStep (.awDownNeg v) rfl).inCtx (.andR (.pos v) (.orL .hole .tt))).trans <|
  (ksSwitchR (.pos v) (.neg v) .tt).trans <|
  ((CoSDeriv.single (.aiUp v) rfl).inCtx (.orL .hole .tt)).trans <|
  (ksStep (.orComm .ff .tt) rfl).trans <|
  ksStep (.orUnitElim .tt) rfl

/-- Constant-size derivation of `aw↑` (`neg v ⊢ tt`) using ONLY `KS + ai↑`. -/
def sks_awUpNeg_via_aiUp (v : Nat) : CoSDeriv .sks (.neg v) .tt :=
  (ksStep (.andUnitIntro (.neg v)) rfl).trans <|
  ((ksStep (.orUnitIntro .tt) rfl).inCtx (.andR (.neg v) .hole)).trans <|
  ((ksStep (.orComm .tt .ff) rfl).inCtx (.andR (.neg v) .hole)).trans <|
  ((ksStep (.awDownPos v) rfl).inCtx (.andR (.neg v) (.orL .hole .tt))).trans <|
  (ksSwitchR (.neg v) (.pos v) .tt).trans <|
  ((ksStep (.andComm (.neg v) (.pos v)) rfl).inCtx (.orL .hole .tt)).trans <|
  ((CoSDeriv.single (.aiUp v) rfl).inCtx (.orL .hole .tt)).trans <|
  (ksStep (.orComm .ff .tt) rfl).trans <|
  ksStep (.orUnitElim .tt) rfl

/-- Constant-size derivation of `ac↑` (`pos v ⊢ pos v ∧ pos v`) using ONLY `KS + ai↑`. -/
def sks_acUpPos_via_aiUp (v : Nat) : CoSDeriv .sks (.pos v) (.and (.pos v) (.pos v)) :=
  -- `pos v ⊢ pos v ∧ (neg v ∨ (pos v ∧ pos v)) ⊢ (pos v ∧ neg v) ∨ (pos v ∧ pos v) ⊢ pos v ∧ pos v`
  let hDup : CoSDeriv .sks .tt (.or (.neg v) (.and (.pos v) (.pos v))) :=
    (ksStep (.andUnitIntro .tt) rfl).trans <|
    ((ksStep (.aiDown v) rfl).andCong (ksStep (.aiDown v) rfl)).trans <|
    (ks_pull_or_and (.pos v) (.pos v) (.neg v)).trans <|
    ksStep (.orComm (.and (.pos v) (.pos v)) (.neg v)) rfl
  (ksStep (.andUnitIntro (.pos v)) rfl).trans <|
  (hDup.inCtx (.andR (.pos v) .hole)).trans <|
  (ksSwitchR (.pos v) (.neg v) (.and (.pos v) (.pos v))).trans <|
  ((CoSDeriv.single (.aiUp v) rfl).inCtx (.orL .hole (.and (.pos v) (.pos v)))).trans <|
  (ksStep (.orComm .ff (.and (.pos v) (.pos v))) rfl).trans <|
  ksStep (.orUnitElim (.and (.pos v) (.pos v))) rfl

/-- Constant-size derivation of `ac↑` (`neg v ⊢ neg v ∧ neg v`) using ONLY `KS + ai↑`. -/
def sks_acUpNeg_via_aiUp (v : Nat) : CoSDeriv .sks (.neg v) (.and (.neg v) (.neg v)) :=
  let hAid : CoSDeriv .sks .tt (.or (.neg v) (.pos v)) :=
    (ksStep (.aiDown v) rfl).trans (ksStep (.orComm (.pos v) (.neg v)) rfl)
  let hDup : CoSDeriv .sks .tt (.or (.pos v) (.and (.neg v) (.neg v))) :=
    (ksStep (.andUnitIntro .tt) rfl).trans <|
    (hAid.andCong hAid).trans <|
    (ks_pull_or_and (.neg v) (.neg v) (.pos v)).trans <|
    ksStep (.orComm (.and (.neg v) (.neg v)) (.pos v)) rfl
  (ksStep (.andUnitIntro (.neg v)) rfl).trans <|
  (hDup.inCtx (.andR (.neg v) .hole)).trans <|
  (ksSwitchR (.neg v) (.pos v) (.and (.neg v) (.neg v))).trans <|
  ((ksStep (.andComm (.neg v) (.pos v)) rfl).inCtx (.orL .hole (.and (.neg v) (.neg v)))).trans <|
  ((CoSDeriv.single (.aiUp v) rfl).inCtx (.orL .hole (.and (.neg v) (.neg v)))).trans <|
  (ksStep (.orComm .ff (.and (.neg v) (.neg v))) rfl).trans <|
  ksStep (.orUnitElim (.and (.neg v) (.neg v))) rfl

/-! ## Section 5: Constructive Completeness of Pure Cut-Free `KS` -/

/-- Exact positive-branch lifting in pure `KS`:
`(pos v)^(φ.occPos v) ∧ φ[v := true] ⊢_{KS} φ`. -/
def ks_lift_substBool_true {frag : CoSFrag} (v : Nat) :
    (φ : KSForm) → CoSDeriv frag (.and ((KSForm.pos v).powAnd (φ.occPos v)) (φ.substBool v true)) φ
  | .tt => ksStep (.andUnitElim .tt) rfl
  | .ff => (ksStep (.andComm .tt .ff) rfl).trans (ksStep (.andUnitElim .ff) rfl)
  | .pos u => by
      dsimp only [KSForm.occPos, KSForm.substBool, KSForm.subst]
      split
      · rename_i h; subst h
        exact (ksStep (.andUnitElim (.and (.pos u) .tt)) rfl).trans (ksStep (.andUnitElim (.pos u)) rfl)
      · exact (ksStep (.andComm .tt (.pos u)) rfl).trans (ksStep (.andUnitElim (.pos u)) rfl)
  | .neg u => by
      dsimp only [KSForm.occPos, KSForm.substBool, KSForm.subst]
      split
      · exact (ksStep (.andComm .tt .ff) rfl).trans <|
              (ksStep (.andUnitElim .ff) rfl).trans (ksStep (.awDownNeg u) rfl)
      · exact (ksStep (.andComm .tt (.neg u)) rfl).trans (ksStep (.andUnitElim (.neg u)) rfl)
  | .and φ ψ =>
      let h1 := ks_powAnd_split (frag := frag) (.pos v) (φ.occPos v) (ψ.occPos v)
      -- `(P1 ∧ P2) ∧ (A ∧ B) ⊢ (P1 ∧ A) ∧ (P2 ∧ B) ⊢ φ ∧ ψ`
      let P1 := (KSForm.pos v).powAnd (φ.occPos v)
      let P2 := (KSForm.pos v).powAnd (ψ.occPos v)
      let A := φ.substBool v true
      let B := ψ.substBool v true
      (h1.inCtx (.andL .hole (.and A B))).trans <|
      (ksStep (.andAssocL P1 P2 (.and A B)) rfl).trans <|
      ((ksStep (.andAssocR P2 A B) rfl).inCtx (.andR P1 .hole)).trans <|
      ((ksStep (.andComm P2 A) rfl).inCtx (.andR P1 (.andL .hole B))).trans <|
      ((ksStep (.andAssocL A P2 B) rfl).inCtx (.andR P1 .hole)).trans <|
      (ksStep (.andAssocR P1 A (.and P2 B)) rfl).trans <|
      (ks_lift_substBool_true v φ).andCong (ks_lift_substBool_true v ψ)
  | .or φ ψ =>
      let h1 := ks_powAnd_split (frag := frag) (.pos v) (φ.occPos v) (ψ.occPos v)
      let P1 := (KSForm.pos v).powAnd (φ.occPos v)
      let P2 := (KSForm.pos v).powAnd (ψ.occPos v)
      let A := φ.substBool v true
      let B := ψ.substBool v true
      -- `(P1 ∧ P2) ∧ (A ∨ B) ⊢ P1 ∧ (P2 ∧ (A ∨ B)) ⊢ P1 ∧ (A ∨ (P2 ∧ B)) ⊢ (P1 ∧ A) ∨ (P2 ∧ B) ⊢ φ ∨ ψ`
      (h1.inCtx (.andL .hole (.or A B))).trans <|
      (ksStep (.andAssocL P1 P2 (.or A B)) rfl).trans <|
      ((ksSwitchRL P2 A B).inCtx (.andR P1 .hole)).trans <|
      (ksSwitchR P1 A (.and P2 B)).trans <|
      (ks_lift_substBool_true v φ).orCong (ks_lift_substBool_true v ψ)

/-- Exact negative-branch lifting in pure `KS`:
`(neg v)^(φ.occNeg v) ∧ φ[v := false] ⊢_{KS} φ`. -/
def ks_lift_substBool_false {frag : CoSFrag} (v : Nat) :
    (φ : KSForm) → CoSDeriv frag (.and ((KSForm.neg v).powAnd (φ.occNeg v)) (φ.substBool v false)) φ
  | .tt => ksStep (.andUnitElim .tt) rfl
  | .ff => (ksStep (.andComm .tt .ff) rfl).trans (ksStep (.andUnitElim .ff) rfl)
  | .pos u => by
      dsimp only [KSForm.occNeg, KSForm.substBool, KSForm.subst]
      split
      · exact (ksStep (.andComm .tt .ff) rfl).trans <|
              (ksStep (.andUnitElim .ff) rfl).trans (ksStep (.awDownPos u) rfl)
      · exact (ksStep (.andComm .tt (.pos u)) rfl).trans (ksStep (.andUnitElim (.pos u)) rfl)
  | .neg u => by
      dsimp only [KSForm.occNeg, KSForm.substBool, KSForm.subst]
      split
      · rename_i h; subst h
        exact (ksStep (.andUnitElim (.and (.neg u) .tt)) rfl).trans (ksStep (.andUnitElim (.neg u)) rfl)
      · exact (ksStep (.andComm .tt (.neg u)) rfl).trans (ksStep (.andUnitElim (.neg u)) rfl)
  | .and φ ψ =>
      let h1 := ks_powAnd_split (frag := frag) (.neg v) (φ.occNeg v) (ψ.occNeg v)
      let P1 := (KSForm.neg v).powAnd (φ.occNeg v)
      let P2 := (KSForm.neg v).powAnd (ψ.occNeg v)
      let A := φ.substBool v false
      let B := ψ.substBool v false
      (h1.inCtx (.andL .hole (.and A B))).trans <|
      (ksStep (.andAssocL P1 P2 (.and A B)) rfl).trans <|
      ((ksStep (.andAssocR P2 A B) rfl).inCtx (.andR P1 .hole)).trans <|
      ((ksStep (.andComm P2 A) rfl).inCtx (.andR P1 (.andL .hole B))).trans <|
      ((ksStep (.andAssocL A P2 B) rfl).inCtx (.andR P1 .hole)).trans <|
      (ksStep (.andAssocR P1 A (.and P2 B)) rfl).trans <|
      (ks_lift_substBool_false v φ).andCong (ks_lift_substBool_false v ψ)
  | .or φ ψ =>
      let h1 := ks_powAnd_split (frag := frag) (.neg v) (φ.occNeg v) (ψ.occNeg v)
      let P1 := (KSForm.neg v).powAnd (φ.occNeg v)
      let P2 := (KSForm.neg v).powAnd (ψ.occNeg v)
      let A := φ.substBool v false
      let B := ψ.substBool v false
      (h1.inCtx (.andL .hole (.or A B))).trans <|
      (ksStep (.andAssocL P1 P2 (.or A B)) rfl).trans <|
      ((ksSwitchRL P2 A B).inCtx (.andR P1 .hole)).trans <|
      (ksSwitchR P1 A (.and P2 B)).trans <|
      (ks_lift_substBool_false v φ).orCong (ks_lift_substBool_false v ψ)

/-- Combine pure `KS` proofs of `φ[v := true]` and `φ[v := false]` into a pure `KS` proof of `φ`. -/
def ks_case_split {frag : CoSFrag} (v : Nat) (φ : KSForm)
    (dT : CoSDeriv frag .tt (φ.substBool v true))
    (dF : CoSDeriv frag .tt (φ.substBool v false)) : CoSDeriv frag .tt φ :=
  let P := (KSForm.pos v).powAnd (φ.occPos v)
  let N := (KSForm.neg v).powAnd (φ.occNeg v)
  (ks_dup_id (.pos v) (φ.occPos v) (φ.occNeg v)).trans <|
  (((ksStep (.andUnitIntro P) rfl).trans (dT.inCtx (.andR P .hole))).trans
    (ks_lift_substBool_true v φ)).orCong
  (((ksStep (.andUnitIntro N) rfl).trans (dF.inCtx (.andR N .hole))).trans
    (ks_lift_substBool_false v φ)) |>.trans (ks_general_contr φ)

/-- Helper: every closed (`maxVarSucc = 0`) true `KSForm` has a direct pure `KS` proof. -/
private def ks_eval_closed : (φ : KSForm) → φ.maxVarSucc = 0 → φ.eval (fun _ => false) = true →
    KSProof φ
  | .tt, _, _ => .refl .tt
  | .ff, _, h => by cases h
  | .pos v, hm, _ => by simp [KSForm.maxVarSucc] at hm
  | .neg v, hm, _ => by simp [KSForm.maxVarSucc] at hm
  | .and φ ψ, hm, hev => by
      simp only [KSForm.maxVarSucc, Nat.max_eq_zero_iff] at hm
      simp only [KSForm.eval, Bool.and_eq_true] at hev
      exact (ksStep (.andUnitIntro .tt) rfl).trans
        ((ks_eval_closed φ hm.1 hev.1).andCong (ks_eval_closed ψ hm.2 hev.2))
  | .or φ ψ, hm, hev => by
      simp only [KSForm.maxVarSucc, Nat.max_eq_zero_iff] at hm
      cases hφ : φ.eval (fun _ => false) with
      | true => exact (ks_eval_closed φ hm.1 hφ).trans (ks_weak_orR φ ψ)
      | false =>
          have hψ : ψ.eval (fun _ => false) = true := by
            simp only [KSForm.eval, hφ, Bool.false_or] at hev; exact hev
          exact (ks_eval_closed ψ hm.2 hψ).trans (ks_weak_orL φ ψ)

/-- Helper: constructive completeness of pure `KS` by induction on variable bound `n`. -/
private def ks_complete_aux : (n : Nat) → (φ : KSForm) → φ.maxVarSucc ≤ n →
    (∀ α, φ.eval α = true) → KSProof φ
  | 0, φ, hm, htaut => ks_eval_closed φ (Nat.le_zero.mp hm) (htaut (fun _ => false))
  | n + 1, φ, hm, htaut =>
      ks_case_split n φ
        (ks_complete_aux n (φ.substBool n true) (KSForm.maxVarSucc_substBool_le n true φ hm)
          (fun α => by rw [KSForm.eval_substBool]; exact htaut _))
        (ks_complete_aux n (φ.substBool n false) (KSForm.maxVarSucc_substBool_le n false φ hm)
          (fun α => by rw [KSForm.eval_substBool]; exact htaut _))

/-- **Constructive Completeness of Pure Cut-Free `KS` (`ks_complete`, `[propext, Quot.sound]`):**
every classically valid `KSForm` admits an explicit cut-free `KSProof φ`. -/
def ks_complete (φ : KSForm) (h : ∀ α : Nat → Bool, φ.eval α = true) : KSProof φ :=
  ks_complete_aux φ.maxVarSucc φ (Nat.le_refl _) h

/-- **Constructive Completeness of Full `SKS` (`sks_complete`):** immediate lift of `ks_complete`. -/
def sks_complete (φ : KSForm) (h : ∀ α : Nat → Bool, φ.eval α = true) : SKSProof φ :=
  CoSDeriv.liftFrag (f₁ := .ks) (f₂ := .sks) (Nat.zero_le 3) (ks_complete φ h)

/-! ## Section 6: Atomic-Cut Deferral Normal Form & Pure-Literal Pruning in Pure `KS` -/

/-- The atomic cut conjunction `pos v ∧ neg v` for variable `v`. -/
def cutAtom (v : Nat) : KSForm := .and (.pos v) (.neg v)

/-- Exact size of `cutAtom v` is `3`. -/
@[simp] theorem size_cutAtom (v : Nat) : (cutAtom v).size = 3 := rfl

/-- Decidable predicate identifying local rules in `KS ∪ {ai↑}` (no `aw↑`, no `ac↑`). -/
def isKsOrAiUp : CoSLocalRule → Bool
  | .aiUp _ => true
  | r => r.inFrag .ks

/-- Predicate stating that every local step in a `CoSDeriv` belongs to `KS ∪ {ai↑}`. -/
def AllKsOrAiUp {frag : CoSFrag} : {A B : KSForm} → CoSDeriv frag A B → Prop
  | _, _, .refl _ => True
  | _, _, .step _ r _ _ _ rest => isKsOrAiUp r = true ∧ AllKsOrAiUp rest

private theorem allKsOrAiUp_trans {frag : CoSFrag} {A B C : KSForm}
    {d₁ : CoSDeriv frag A B} {d₂ : CoSDeriv frag B C}
    (h₁ : AllKsOrAiUp d₁) (h₂ : AllKsOrAiUp d₂) : AllKsOrAiUp (d₁.trans d₂) := by
  induction d₁ with
  | refl _ => exact h₂
  | step _ _ _ _ _ _ ih => exact ⟨h₁.1, ih h₁.2 h₂⟩

private theorem allKsOrAiUp_inCtx {frag : CoSFrag} {A B : KSForm} (C : KSCtx)
    {d : CoSDeriv frag A B} (h : AllKsOrAiUp d) : AllKsOrAiUp (d.inCtx C) := by
  induction d with
  | refl _ => trivial
  | step _ _ _ _ _ _ ih => exact ⟨h.1, ih h.2⟩

private theorem allKsOrAiUp_ksStep (r : CoSLocalRule) (h : r.minFrag = .ks) :
    AllKsOrAiUp (ksStep (frag := .sks) r h) := by
  refine ⟨?_, trivial⟩
  cases r <;> simp [isKsOrAiUp, CoSLocalRule.inFrag, CoSLocalRule.minFrag, CoSFrag.rank] at h ⊢

private theorem allKsOrAiUp_single_aiUp (v : Nat) :
    AllKsOrAiUp (CoSDeriv.single (frag := .sks) (.aiUp v) rfl) :=
  ⟨rfl, trivial⟩

private theorem allKsOrAiUp_andCong {A₁ B₁ A₂ B₂ : KSForm}
    {d₁ : CoSDeriv .sks A₁ B₁} {d₂ : CoSDeriv .sks A₂ B₂}
    (h₁ : AllKsOrAiUp d₁) (h₂ : AllKsOrAiUp d₂) : AllKsOrAiUp (d₁.andCong d₂) :=
  allKsOrAiUp_trans (allKsOrAiUp_inCtx _ h₁) (allKsOrAiUp_inCtx _ h₂)

private theorem allKsOrAiUp_ksSwitchR (A B C : KSForm) :
    AllKsOrAiUp (ksSwitchR (frag := .sks) A B C) := by
  dsimp only [ksSwitchR]
  exact allKsOrAiUp_trans (allKsOrAiUp_ksStep _ rfl)
    (allKsOrAiUp_trans (allKsOrAiUp_ksStep _ rfl)
      (allKsOrAiUp_inCtx _ (allKsOrAiUp_ksStep _ rfl)))

private theorem allKsOrAiUp_ks_general_contr :
    ∀ A : KSForm, AllKsOrAiUp (ks_general_contr (frag := .sks) A)
  | .tt => allKsOrAiUp_ksStep _ rfl
  | .ff => allKsOrAiUp_ksStep _ rfl
  | .pos _ => allKsOrAiUp_ksStep _ rfl
  | .neg _ => allKsOrAiUp_ksStep _ rfl
  | .and A B =>
      allKsOrAiUp_trans (allKsOrAiUp_ksStep _ rfl)
        (allKsOrAiUp_andCong (allKsOrAiUp_ks_general_contr A) (allKsOrAiUp_ks_general_contr B))
  | .or A B =>
      allKsOrAiUp_trans (allKsOrAiUp_ksStep _ rfl) <|
      allKsOrAiUp_trans (allKsOrAiUp_inCtx _ (allKsOrAiUp_ksStep _ rfl)) <|
      allKsOrAiUp_trans (allKsOrAiUp_inCtx _ (allKsOrAiUp_ksStep _ rfl)) <|
      allKsOrAiUp_trans (allKsOrAiUp_inCtx _ (allKsOrAiUp_ksStep _ rfl)) <|
      allKsOrAiUp_trans (allKsOrAiUp_ksStep _ rfl) <|
      allKsOrAiUp_trans (allKsOrAiUp_inCtx _ (allKsOrAiUp_ks_general_contr A))
        (allKsOrAiUp_inCtx _ (allKsOrAiUp_ks_general_contr B))

private theorem allKsOrAiUp_ks_pull_or_and (A B C : KSForm) :
    AllKsOrAiUp (ks_pull_or_and (frag := .sks) A B C) := by
  dsimp only [ks_pull_or_and]
  exact allKsOrAiUp_trans (allKsOrAiUp_ksStep _ rfl) <|
    allKsOrAiUp_trans (allKsOrAiUp_inCtx _ (allKsOrAiUp_ksSwitchR _ _ _)) <|
    allKsOrAiUp_trans (allKsOrAiUp_ksStep _ rfl) <|
    allKsOrAiUp_inCtx _ (allKsOrAiUp_ks_general_contr C)

/-- **Pass 1 (`sks_to_ks_aiUp`):**
eliminates all atomic co-weakening (`aw↑`) and atomic co-contraction (`ac↑`) steps from any `SKS`
derivation using M1's `ai↑` gadgets, leaving only `KS ∪ {ai↑}` steps with linear overhead. -/
theorem sks_to_ks_aiUp {A B : KSForm} (d : CoSDeriv .sks A B) :
    ∃ d' : CoSDeriv .sks A B,
      AllKsOrAiUp d' ∧
      d'.stepCount ≤ 32 * d.stepCount ∧
      d'.maxFormSize ≤ d.maxFormSize + 16 := by
  induction d with
  | refl A =>
      exact ⟨.refl A, trivial, by simp, by simp⟩
  | step ctx r hfrag hp hm rest ih =>
      subst hp; subst hm
      obtain ⟨dRest, hRestAll, hRestSc, hRestMf⟩ := ih
      have hRule : ∃ dLoc : CoSDeriv .sks r.prem r.concl,
          AllKsOrAiUp dLoc ∧ dLoc.stepCount ≤ 32 ∧
          dLoc.maxFormSize ≤ max r.prem.size r.concl.size + 16 := by
        cases r with
        | awUpPos v =>
            refine ⟨sks_awUpPos_via_aiUp v, ?_, ?_, ?_⟩
            · dsimp only [sks_awUpPos_via_aiUp]
              exact allKsOrAiUp_trans (allKsOrAiUp_ksStep _ rfl) <|
                allKsOrAiUp_trans (allKsOrAiUp_inCtx _ (allKsOrAiUp_ksStep _ rfl)) <|
                allKsOrAiUp_trans (allKsOrAiUp_inCtx _ (allKsOrAiUp_ksStep _ rfl)) <|
                allKsOrAiUp_trans (allKsOrAiUp_inCtx _ (allKsOrAiUp_ksStep _ rfl)) <|
                allKsOrAiUp_trans (allKsOrAiUp_ksSwitchR _ _ _) <|
                allKsOrAiUp_trans (allKsOrAiUp_inCtx _ (allKsOrAiUp_single_aiUp v)) <|
                allKsOrAiUp_trans (allKsOrAiUp_ksStep _ rfl) (allKsOrAiUp_ksStep _ rfl)
            · dsimp only [sks_awUpPos_via_aiUp, ksSwitchR, ksStep, CoSDeriv.single]
              simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx, CoSDeriv.stepCount]
              omega
            · dsimp only [sks_awUpPos_via_aiUp, ksSwitchR, ksStep, CoSDeriv.single]
              simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx,
                CoSDeriv.maxFormSize, KSCtx.fill, KSCtx.size, CoSLocalRule.prem,
                CoSLocalRule.concl, KSForm.size]
              omega
        | awUpNeg v =>
            refine ⟨sks_awUpNeg_via_aiUp v, ?_, ?_, ?_⟩
            · dsimp only [sks_awUpNeg_via_aiUp]
              exact allKsOrAiUp_trans (allKsOrAiUp_ksStep _ rfl) <|
                allKsOrAiUp_trans (allKsOrAiUp_inCtx _ (allKsOrAiUp_ksStep _ rfl)) <|
                allKsOrAiUp_trans (allKsOrAiUp_inCtx _ (allKsOrAiUp_ksStep _ rfl)) <|
                allKsOrAiUp_trans (allKsOrAiUp_inCtx _ (allKsOrAiUp_ksStep _ rfl)) <|
                allKsOrAiUp_trans (allKsOrAiUp_ksSwitchR _ _ _) <|
                allKsOrAiUp_trans (allKsOrAiUp_inCtx _ (allKsOrAiUp_ksStep _ rfl)) <|
                allKsOrAiUp_trans (allKsOrAiUp_inCtx _ (allKsOrAiUp_single_aiUp v)) <|
                allKsOrAiUp_trans (allKsOrAiUp_ksStep _ rfl) (allKsOrAiUp_ksStep _ rfl)
            · dsimp only [sks_awUpNeg_via_aiUp, ksSwitchR, ksStep, CoSDeriv.single]
              simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx, CoSDeriv.stepCount]
              omega
            · dsimp only [sks_awUpNeg_via_aiUp, ksSwitchR, ksStep, CoSDeriv.single]
              simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx,
                CoSDeriv.maxFormSize, KSCtx.fill, KSCtx.size, CoSLocalRule.prem,
                CoSLocalRule.concl, KSForm.size]
              omega
        | acUpPos v =>
            refine ⟨sks_acUpPos_via_aiUp v, ?_, ?_, ?_⟩
            · dsimp only [sks_acUpPos_via_aiUp]
              exact allKsOrAiUp_trans (allKsOrAiUp_ksStep _ rfl) <|
                allKsOrAiUp_trans (allKsOrAiUp_inCtx _
                  (allKsOrAiUp_trans (allKsOrAiUp_ksStep _ rfl) <|
                    allKsOrAiUp_trans (allKsOrAiUp_andCong (allKsOrAiUp_ksStep _ rfl)
                      (allKsOrAiUp_ksStep _ rfl)) <|
                    allKsOrAiUp_trans (allKsOrAiUp_ks_pull_or_and _ _ _)
                      (allKsOrAiUp_ksStep _ rfl))) <|
                allKsOrAiUp_trans (allKsOrAiUp_ksSwitchR _ _ _) <|
                allKsOrAiUp_trans (allKsOrAiUp_inCtx _ (allKsOrAiUp_single_aiUp v)) <|
                allKsOrAiUp_trans (allKsOrAiUp_ksStep _ rfl) (allKsOrAiUp_ksStep _ rfl)
            · have hp := stepCount_ks_pull_or_and (frag := .sks) (.pos v) (.pos v) (.neg v)
              dsimp only [sks_acUpPos_via_aiUp, ksSwitchR, ksStep, CoSDeriv.single]
              simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx,
                CoSDeriv.stepCount_andCong, CoSDeriv.stepCount, KSForm.size] at hp ⊢
              omega
            · have hp := maxFormSize_ks_pull_or_and (frag := .sks) (.pos v) (.pos v) (.neg v)
              have hc := CoSDeriv.maxFormSize_andCong
                (ksStep (frag := .sks) (.aiDown v) rfl) (ksStep (frag := .sks) (.aiDown v) rfl)
              dsimp only [sks_acUpPos_via_aiUp, ksSwitchR, ksStep, CoSDeriv.single] at hc ⊢
              simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx,
                CoSDeriv.maxFormSize, KSCtx.fill, KSCtx.size, CoSLocalRule.prem,
                CoSLocalRule.concl, KSForm.size] at hp hc ⊢
              omega
        | acUpNeg v =>
            refine ⟨sks_acUpNeg_via_aiUp v, ?_, ?_, ?_⟩
            · dsimp only [sks_acUpNeg_via_aiUp]
              have hAid : AllKsOrAiUp ((ksStep (frag := .sks) (.aiDown v) rfl).trans
                  (ksStep (.orComm (.pos v) (.neg v)) rfl)) :=
                allKsOrAiUp_trans (allKsOrAiUp_ksStep _ rfl) (allKsOrAiUp_ksStep _ rfl)
              exact allKsOrAiUp_trans (allKsOrAiUp_ksStep _ rfl) <|
                allKsOrAiUp_trans (allKsOrAiUp_inCtx _
                  (allKsOrAiUp_trans (allKsOrAiUp_ksStep _ rfl) <|
                    allKsOrAiUp_trans (allKsOrAiUp_andCong hAid hAid) <|
                    allKsOrAiUp_trans (allKsOrAiUp_ks_pull_or_and _ _ _)
                      (allKsOrAiUp_ksStep _ rfl))) <|
                allKsOrAiUp_trans (allKsOrAiUp_ksSwitchR _ _ _) <|
                allKsOrAiUp_trans (allKsOrAiUp_inCtx _ (allKsOrAiUp_ksStep _ rfl)) <|
                allKsOrAiUp_trans (allKsOrAiUp_inCtx _ (allKsOrAiUp_single_aiUp v)) <|
                allKsOrAiUp_trans (allKsOrAiUp_ksStep _ rfl) (allKsOrAiUp_ksStep _ rfl)
            · have hp := stepCount_ks_pull_or_and (frag := .sks) (.neg v) (.neg v) (.pos v)
              dsimp only [sks_acUpNeg_via_aiUp, ksSwitchR, ksStep, CoSDeriv.single]
              simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx,
                CoSDeriv.stepCount_andCong, CoSDeriv.stepCount, KSForm.size] at hp ⊢
              omega
            · have hp := maxFormSize_ks_pull_or_and (frag := .sks) (.neg v) (.neg v) (.pos v)
              let hAid : CoSDeriv .sks .tt (.or (.neg v) (.pos v)) :=
                (ksStep (.aiDown v) rfl).trans (ksStep (.orComm (.pos v) (.neg v)) rfl)
              have hc := CoSDeriv.maxFormSize_andCong hAid hAid
              dsimp only [sks_acUpNeg_via_aiUp, ksSwitchR, hAid, ksStep, CoSDeriv.single] at hc ⊢
              simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx,
                CoSDeriv.maxFormSize, KSCtx.fill, KSCtx.size, CoSLocalRule.prem,
                CoSLocalRule.concl, KSForm.size] at hp hc ⊢
              omega
        | _ =>
            refine ⟨CoSDeriv.single _ hfrag, ⟨rfl, trivial⟩, by simp [CoSDeriv.single], ?_⟩
            simp only [CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill]; omega
      obtain ⟨dLoc, hLocAll, hLocSc, hLocMf⟩ := hRule
      refine ⟨(dLoc.inCtx ctx).trans dRest,
        allKsOrAiUp_trans (allKsOrAiUp_inCtx ctx hLocAll) hRestAll, ?_, ?_⟩
      · rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx]
        simp only [CoSDeriv.stepCount]; omega
      · rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx]
        have hEnd : (ctx.fill r.concl).size ≤ rest.maxFormSize := rest.start_size_le_maxFormSize
        rw [KSCtx.size_fill] at hEnd
        simp only [CoSDeriv.maxFormSize, KSCtx.size_fill]
        omega

/-- **Pass 2 (`ksAiUp_defer_cuts`):**
defers every atomic cut `ai↑` in a `KS ∪ {ai↑}` derivation to a top-level disjunction of
`cutAtom v = pos v ∧ neg v` in **pure `KS`**, with polynomial size overhead. -/
theorem ksAiUp_defer_cuts {A B : KSForm} (d : CoSDeriv .sks A B) (hall : AllKsOrAiUp d) :
    ∃ (vs : List Nat) (d' : CoSDeriv .ks A (.or B (KSForm.bigOr (vs.map cutAtom)))),
      vs.length ≤ d.stepCount ∧
      d'.stepCount ≤ d.stepCount * (4 * d.maxFormSize + 10) + 1 ∧
      d'.maxFormSize ≤ 2 * d.maxFormSize + 4 * d.stepCount + 8 := by
  induction d with
  | refl A =>
      refine ⟨[], ksStep (.orUnitIntro A) rfl, by simp, by simp [ksStep, CoSDeriv.single], ?_⟩
      simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSForm.size]; omega
  | step ctx r hfrag hp hm rest ih =>
      subst hp; subst hm
      rename_i tgt
      obtain ⟨vs, dRest, hLen, hSc, hMf⟩ := ih hall.2
      have hRestStart : (ctx.fill r.concl).size ≤ rest.maxFormSize := rest.start_size_le_maxFormSize
      have hBigSz : (KSForm.bigOr (vs.map cutAtom)).size = 4 * vs.length + 1 := by
        rw [KSForm.size_bigOr, List.length_map]
        have hl : ∀ xs : List Nat, KSForm.listSize (xs.map cutAtom) = 3 * xs.length := by
          intro xs; induction xs with
          | nil => rfl
          | cons _ rs ihr => simp [KSForm.listSize, ihr]; omega
        rw [hl vs]; omega
      cases hks : r.inFrag .ks with
      | true =>
          let d1 : CoSDeriv .ks (ctx.fill r.prem) (ctx.fill r.concl) :=
            (CoSDeriv.single r hks).inCtx ctx
          refine ⟨vs, d1.trans dRest, ?_, ?_, ?_⟩
          · simp only [CoSDeriv.stepCount]; omega
          · rw [CoSDeriv.stepCount_trans]
            have h1 : d1.stepCount = 1 := by
              dsimp only [d1]; rw [CoSDeriv.stepCount_inCtx]; rfl
            have hmono : rest.stepCount * (4 * rest.maxFormSize + 10) ≤
                rest.stepCount * (4 * max (ctx.fill r.prem).size rest.maxFormSize + 10) :=
              Nat.mul_le_mul_left _ (by omega)
            have hdist : (rest.stepCount + 1) *
                (4 * max (ctx.fill r.prem).size rest.maxFormSize + 10) =
                rest.stepCount * (4 * max (ctx.fill r.prem).size rest.maxFormSize + 10) +
                (4 * max (ctx.fill r.prem).size rest.maxFormSize + 10) := by
              rw [Nat.add_mul, Nat.one_mul]
            simp only [CoSDeriv.stepCount, CoSDeriv.maxFormSize]; omega
          · rw [CoSDeriv.maxFormSize_trans]
            have h1 : d1.maxFormSize = max (ctx.fill r.prem).size (ctx.fill r.concl).size := by
              dsimp only [d1]; rw [CoSDeriv.maxFormSize_inCtx]
              simp only [CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSCtx.size_fill]
              omega
            simp only [CoSDeriv.stepCount, CoSDeriv.maxFormSize]; omega
      | false =>
          have hr : ∃ v, r = .aiUp v := by
            have hok := hall.1
            cases r <;> simp [isKsOrAiUp, CoSLocalRule.inFrag, CoSLocalRule.minFrag,
              CoSFrag.rank] at hok hks
            exact ⟨_, rfl⟩
          obtain ⟨v, rfl⟩ := hr
          let dExt : CoSDeriv .ks (ctx.fill (cutAtom v)) (.or (ctx.fill .ff) (cutAtom v)) :=
            ks_ctx_extract_or ctx (cutAtom v)
          let dMid : CoSDeriv .ks (.or (ctx.fill .ff) (cutAtom v))
              (.or (.or tgt (KSForm.bigOr (vs.map cutAtom))) (cutAtom v)) :=
            dRest.inCtx (.orL .hole (cutAtom v))
          let dRot : CoSDeriv .ks (.or (.or tgt (KSForm.bigOr (vs.map cutAtom))) (cutAtom v))
              (.or tgt (.or (cutAtom v) (KSForm.bigOr (vs.map cutAtom)))) :=
            (ksStep (.orAssocL tgt (KSForm.bigOr (vs.map cutAtom)) (cutAtom v)) rfl).trans
              ((ksStep (.orComm (KSForm.bigOr (vs.map cutAtom)) (cutAtom v)) rfl).inCtx
                (.orR tgt .hole))
          refine ⟨v :: vs, dExt.trans (dMid.trans dRot), ?_, ?_, ?_⟩
          · simp only [List.length_cons, CoSDeriv.stepCount]; omega
          · have ht1 := CoSDeriv.stepCount_trans dExt (dMid.trans dRot)
            have ht2 := CoSDeriv.stepCount_trans dMid dRot
            have hExtSc : dExt.stepCount ≤ 3 * ctx.size + 2 :=
              stepCount_ks_ctx_extract_or (frag := .ks) ctx (cutAtom v)
            have hMidSc : dMid.stepCount = dRest.stepCount := CoSDeriv.stepCount_inCtx _ _
            have hRotSc : dRot.stepCount = 2 := rfl
            have hCtxLe : ctx.size ≤ (ctx.fill (cutAtom v)).size := by
              rw [KSCtx.size_fill]; omega
            have hPremEq : (CoSLocalRule.aiUp v).prem = cutAtom v := rfl
            have hmono : rest.stepCount * (4 * rest.maxFormSize + 10) ≤
                rest.stepCount * (4 * max (ctx.fill (cutAtom v)).size rest.maxFormSize + 10) :=
              Nat.mul_le_mul_left _ (by omega)
            have hdist : (rest.stepCount + 1) *
                (4 * max (ctx.fill (cutAtom v)).size rest.maxFormSize + 10) =
                rest.stepCount * (4 * max (ctx.fill (cutAtom v)).size rest.maxFormSize + 10) +
                (4 * max (ctx.fill (cutAtom v)).size rest.maxFormSize + 10) := by
              rw [Nat.add_mul, Nat.one_mul]
            exact Nat.le_trans (Nat.le_of_eq (ht1.trans (congrArg (dExt.stepCount + ·) ht2))) (by
              simp only [CoSDeriv.stepCount, CoSDeriv.maxFormSize, hPremEq]; omega)
          · have ht1 := CoSDeriv.maxFormSize_trans dExt (dMid.trans dRot)
            have ht2 := CoSDeriv.maxFormSize_trans dMid dRot
            have hExtMf : dExt.maxFormSize ≤ ctx.size + (cutAtom v).size + 2 :=
              maxFormSize_ks_ctx_extract_or (frag := .ks) ctx (cutAtom v)
            have hMidMf : dMid.maxFormSize = dRest.maxFormSize + 4 := by
              dsimp only [dMid]; rw [CoSDeriv.maxFormSize_inCtx]
              simp only [KSCtx.size, size_cutAtom]; omega
            have hBLe : tgt.size ≤ rest.maxFormSize := rest.end_size_le_maxFormSize
            have hRotMf : dRot.maxFormSize ≤ tgt.size + 4 * vs.length + 6 := by
              dsimp only [dRot]
              simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, ksStep,
                CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSCtx.size,
                CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size, size_cutAtom]
              omega
            have hCtxLe : ctx.size + 3 = (ctx.fill (cutAtom v)).size := by
              rw [KSCtx.size_fill, size_cutAtom]
            have hPremEq : (CoSLocalRule.aiUp v).prem = cutAtom v := rfl
            exact Nat.le_trans (Nat.le_of_eq (ht1.trans (congrArg (max dExt.maxFormSize) ht2))) (by
              simp only [CoSDeriv.stepCount, CoSDeriv.maxFormSize, hPremEq,
                size_cutAtom] at hExtMf ⊢; omega)

/-- Simultaneous partial Boolean assignment `ρ : Nat → Option Bool` applied to a `KSForm`. -/
def substPartialForm (ρ : Nat → Option Bool) : KSForm → KSForm :=
  KSForm.subst
    (fun v => match ρ v with | some true => .tt | some false => .ff | none => .pos v)
    (fun v => match ρ v with | some true => .ff | some false => .tt | none => .neg v)

/-- Simultaneous partial Boolean assignment applied to a `KSCtx`. -/
def substPartialCtx (ρ : Nat → Option Bool) : KSCtx → KSCtx :=
  KSCtx.subst
    (fun v => match ρ v with | some true => .tt | some false => .ff | none => .pos v)
    (fun v => match ρ v with | some true => .ff | some false => .tt | none => .neg v)

private theorem size_subst_unit (pS nS : Nat → KSForm)
    (hp : ∀ v, (pS v).size = 1) (hn : ∀ v, (nS v).size = 1) :
    ∀ φ : KSForm, (φ.subst pS nS).size = φ.size
  | .tt | .ff => rfl
  | .pos v => hp v
  | .neg v => hn v
  | .and φ ψ => by
      simp only [KSForm.subst, KSForm.size, size_subst_unit pS nS hp hn φ,
        size_subst_unit pS nS hp hn ψ]
  | .or φ ψ => by
      simp only [KSForm.subst, KSForm.size, size_subst_unit pS nS hp hn φ,
        size_subst_unit pS nS hp hn ψ]

private theorem size_ctx_subst_unit (pS nS : Nat → KSForm)
    (hp : ∀ v, (pS v).size = 1) (hn : ∀ v, (nS v).size = 1) :
    ∀ C : KSCtx, (C.subst pS nS).size = C.size
  | .hole => rfl
  | .andL C R => by
      simp only [KSCtx.subst, KSCtx.size, size_ctx_subst_unit pS nS hp hn C,
        size_subst_unit pS nS hp hn R]
  | .andR L C => by
      simp only [KSCtx.subst, KSCtx.size, size_subst_unit pS nS hp hn L,
        size_ctx_subst_unit pS nS hp hn C]
  | .orL C R => by
      simp only [KSCtx.subst, KSCtx.size, size_ctx_subst_unit pS nS hp hn C,
        size_subst_unit pS nS hp hn R]
  | .orR L C => by
      simp only [KSCtx.subst, KSCtx.size, size_subst_unit pS nS hp hn L,
        size_ctx_subst_unit pS nS hp hn C]

/-- `substPartialForm` preserves formula size identically. -/
theorem size_substPartialForm (ρ : Nat → Option Bool) (φ : KSForm) :
    (substPartialForm ρ φ).size = φ.size :=
  size_subst_unit _ _
    (fun v => by cases ρ v with | none => rfl | some b => cases b <;> rfl)
    (fun v => by cases ρ v with | none => rfl | some b => cases b <;> rfl) φ

/-- `substPartialCtx` preserves context size identically. -/
theorem size_substPartialCtx (ρ : Nat → Option Bool) (C : KSCtx) :
    (substPartialCtx ρ C).size = C.size :=
  size_ctx_subst_unit _ _
    (fun v => by cases ρ v with | none => rfl | some b => cases b <;> rfl)
    (fun v => by cases ρ v with | none => rfl | some b => cases b <;> rfl) C

/-- Single-pass simultaneous partial Boolean assignment on any pure `KS` derivation. -/
theorem ks_substPartial_deriv (ρ : Nat → Option Bool) {A B : KSForm} (d : CoSDeriv .ks A B) :
    ∃ d' : CoSDeriv .ks (substPartialForm ρ A) (substPartialForm ρ B),
      d'.stepCount ≤ 2 * d.stepCount ∧
      d'.maxFormSize ≤ d.maxFormSize + 2 := by
  let pS : Nat → KSForm := fun v => match ρ v with
    | some true => .tt | some false => .ff | none => .pos v
  let nS : Nat → KSForm := fun v => match ρ v with
    | some true => .ff | some false => .tt | none => .neg v
  induction d with
  | refl A =>
      refine ⟨.refl _, by simp, ?_⟩
      simp only [CoSDeriv.maxFormSize, size_substPartialForm]; exact Nat.le_add_right _ _
  | step ctx r hfrag hp hm rest ih =>
      subst hp; subst hm
      obtain ⟨dRest, hSc, hMf⟩ := ih
      have hFillP : (substPartialCtx ρ ctx).fill (substPartialForm ρ r.prem) =
          substPartialForm ρ (ctx.fill r.prem) := KSCtx.fill_subst pS nS ctx r.prem
      have hFillC : (substPartialCtx ρ ctx).fill (substPartialForm ρ r.concl) =
          substPartialForm ρ (ctx.fill r.concl) := KSCtx.fill_subst pS nS ctx r.concl
      have hLoc : ∃ dL : CoSDeriv .ks (substPartialForm ρ r.prem) (substPartialForm ρ r.concl),
          dL.stepCount ≤ 2 ∧ dL.maxFormSize ≤ max r.prem.size r.concl.size + 2 := by
        cases r with
        | orComm a b =>
            refine ⟨ksStep (.orComm (substPartialForm ρ a) (substPartialForm ρ b)) rfl,
              by simp [ksStep, CoSDeriv.single], ?_⟩
            simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size,
              size_substPartialForm]
        | andComm a b =>
            refine ⟨ksStep (.andComm (substPartialForm ρ a) (substPartialForm ρ b)) rfl,
              by simp [ksStep, CoSDeriv.single], ?_⟩
            simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size,
              size_substPartialForm]
        | orAssocL a b c =>
            refine ⟨ksStep (.orAssocL (substPartialForm ρ a) (substPartialForm ρ b)
              (substPartialForm ρ c)) rfl, by simp [ksStep, CoSDeriv.single], ?_⟩
            simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size,
              size_substPartialForm]
        | orAssocR a b c =>
            refine ⟨ksStep (.orAssocR (substPartialForm ρ a) (substPartialForm ρ b)
              (substPartialForm ρ c)) rfl, by simp [ksStep, CoSDeriv.single], ?_⟩
            simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size,
              size_substPartialForm]
        | andAssocL a b c =>
            refine ⟨ksStep (.andAssocL (substPartialForm ρ a) (substPartialForm ρ b)
              (substPartialForm ρ c)) rfl, by simp [ksStep, CoSDeriv.single], ?_⟩
            simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size,
              size_substPartialForm]
        | andAssocR a b c =>
            refine ⟨ksStep (.andAssocR (substPartialForm ρ a) (substPartialForm ρ b)
              (substPartialForm ρ c)) rfl, by simp [ksStep, CoSDeriv.single], ?_⟩
            simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size,
              size_substPartialForm]
        | orUnitIntro a =>
            refine ⟨ksStep (.orUnitIntro (substPartialForm ρ a)) rfl,
              by simp [ksStep, CoSDeriv.single], ?_⟩
            simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size,
              size_substPartialForm]
        | orUnitElim a =>
            refine ⟨ksStep (.orUnitElim (substPartialForm ρ a)) rfl,
              by simp [ksStep, CoSDeriv.single], ?_⟩
            simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size,
              size_substPartialForm]
        | andUnitIntro a =>
            refine ⟨ksStep (.andUnitIntro (substPartialForm ρ a)) rfl,
              by simp [ksStep, CoSDeriv.single], ?_⟩
            simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size,
              size_substPartialForm]
        | andUnitElim a =>
            refine ⟨ksStep (.andUnitElim (substPartialForm ρ a)) rfl,
              by simp [ksStep, CoSDeriv.single], ?_⟩
            simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size,
              size_substPartialForm]
        | ttOrIntro =>
            dsimp only [CoSLocalRule.prem, CoSLocalRule.concl, substPartialForm, KSForm.subst]
            exact ⟨ksStep .ttOrIntro rfl, by simp [ksStep, CoSDeriv.single],
              by simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size]⟩
        | ttOrElim =>
            dsimp only [CoSLocalRule.prem, CoSLocalRule.concl, substPartialForm, KSForm.subst]
            exact ⟨ksStep .ttOrElim rfl, by simp [ksStep, CoSDeriv.single],
              by simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size]⟩
        | ffAndIntro =>
            dsimp only [CoSLocalRule.prem, CoSLocalRule.concl, substPartialForm, KSForm.subst]
            exact ⟨ksStep .ffAndIntro rfl, by simp [ksStep, CoSDeriv.single],
              by simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size]⟩
        | ffAndElim =>
            dsimp only [CoSLocalRule.prem, CoSLocalRule.concl, substPartialForm, KSForm.subst]
            exact ⟨ksStep .ffAndElim rfl, by simp [ksStep, CoSDeriv.single],
              by simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size]⟩
        | switch a b c =>
            refine ⟨ksStep (.switch (substPartialForm ρ a) (substPartialForm ρ b)
              (substPartialForm ρ c)) rfl, by simp [ksStep, CoSDeriv.single], ?_⟩
            simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size,
              size_substPartialForm]
        | medial a b c d =>
            refine ⟨ksStep (.medial (substPartialForm ρ a) (substPartialForm ρ b)
              (substPartialForm ρ c) (substPartialForm ρ d)) rfl,
              by simp [ksStep, CoSDeriv.single], ?_⟩
            simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size,
              size_substPartialForm]
        | aiDown v =>
            dsimp only [CoSLocalRule.prem, CoSLocalRule.concl, substPartialForm, KSForm.subst]
            cases hρ : ρ v with
            | none => exact ⟨ksStep (.aiDown v) rfl, by simp [ksStep, CoSDeriv.single],
                by simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size]⟩
            | some b =>
                cases b with
                | true => exact ⟨ksStep (.orUnitIntro .tt) rfl, by simp [ksStep, CoSDeriv.single],
                    by simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size]⟩
                | false =>
                    exact ⟨(ksStep (.orUnitIntro .tt) rfl).trans (ksStep (.orComm .tt .ff) rfl),
                      by simp [ksStep, CoSDeriv.single],
                      by simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size]⟩
        | awDownPos v =>
            dsimp only [CoSLocalRule.prem, CoSLocalRule.concl, substPartialForm, KSForm.subst]
            cases hρ : ρ v with
            | none => exact ⟨ksStep (.awDownPos v) rfl, by simp [ksStep, CoSDeriv.single],
                by simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size]⟩
            | some b =>
                cases b with
                | true => exact ⟨ksStep .uwDown rfl, by simp [ksStep, CoSDeriv.single],
                    by simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size]⟩
                | false => exact ⟨.refl .ff, by simp, by simp [CoSDeriv.maxFormSize, KSForm.size]⟩
        | awDownNeg v =>
            dsimp only [CoSLocalRule.prem, CoSLocalRule.concl, substPartialForm, KSForm.subst]
            cases hρ : ρ v with
            | none => exact ⟨ksStep (.awDownNeg v) rfl, by simp [ksStep, CoSDeriv.single],
                by simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size]⟩
            | some b =>
                cases b with
                | true => exact ⟨.refl .ff, by simp, by simp [CoSDeriv.maxFormSize, KSForm.size]⟩
                | false => exact ⟨ksStep .uwDown rfl, by simp [ksStep, CoSDeriv.single],
                    by simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size]⟩
        | uwDown =>
            dsimp only [CoSLocalRule.prem, CoSLocalRule.concl, substPartialForm, KSForm.subst]
            exact ⟨ksStep .uwDown rfl, by simp [ksStep, CoSDeriv.single],
              by simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size]⟩
        | acDownPos v =>
            dsimp only [CoSLocalRule.prem, CoSLocalRule.concl, substPartialForm, KSForm.subst]
            cases hρ : ρ v with
            | none => exact ⟨ksStep (.acDownPos v) rfl, by simp [ksStep, CoSDeriv.single],
                by simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size]⟩
            | some b =>
                cases b with
                | true => exact ⟨ksStep .ttOrElim rfl, by simp [ksStep, CoSDeriv.single],
                    by simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size]⟩
                | false => exact ⟨ksStep (.orUnitElim .ff) rfl, by simp [ksStep, CoSDeriv.single],
                    by simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size]⟩
        | acDownNeg v =>
            dsimp only [CoSLocalRule.prem, CoSLocalRule.concl, substPartialForm, KSForm.subst]
            cases hρ : ρ v with
            | none => exact ⟨ksStep (.acDownNeg v) rfl, by simp [ksStep, CoSDeriv.single],
                by simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size]⟩
            | some b =>
                cases b with
                | true => exact ⟨ksStep (.orUnitElim .ff) rfl, by simp [ksStep, CoSDeriv.single],
                    by simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size]⟩
                | false => exact ⟨ksStep .ttOrElim rfl, by simp [ksStep, CoSDeriv.single],
                    by simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size]⟩
        | acUpPos _ | acUpNeg _ | awUpPos _ | awUpNeg _ | aiUp _ =>
            simp [CoSLocalRule.inFrag, CoSLocalRule.minFrag, CoSFrag.rank] at hfrag
      obtain ⟨dL, hLSc, hLMf⟩ := hLoc
      let dStep : CoSDeriv .ks (substPartialForm ρ (ctx.fill r.prem))
          (substPartialForm ρ (ctx.fill r.concl)) :=
        (CoSDeriv.castEq hFillP.symm).trans ((dL.inCtx (substPartialCtx ρ ctx)).trans
          (CoSDeriv.castEq hFillC))
      refine ⟨dStep.trans dRest, ?_, ?_⟩
      · rw [CoSDeriv.stepCount_trans]
        have h1 : dStep.stepCount = dL.stepCount := by
          dsimp only [dStep]
          rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx,
            CoSDeriv.stepCount_castEq, CoSDeriv.stepCount_castEq]
          omega
        simp only [CoSDeriv.stepCount]; omega
      · rw [CoSDeriv.maxFormSize_trans]
        have h1 : dStep.maxFormSize = ctx.size + dL.maxFormSize := by
          dsimp only [dStep]
          simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx,
            CoSDeriv.maxFormSize_castEq, size_substPartialCtx, size_substPartialForm, KSCtx.size_fill]
          have hs1 : (substPartialForm ρ r.prem).size ≤ dL.maxFormSize :=
            dL.start_size_le_maxFormSize
          have hs2 : (substPartialForm ρ r.concl).size ≤ dL.maxFormSize :=
            dL.end_size_le_maxFormSize
          rw [size_substPartialForm] at hs1 hs2
          omega
        have hEnd : ctx.size + r.concl.size ≤ rest.maxFormSize := by
          rw [← KSCtx.size_fill]; exact rest.start_size_le_maxFormSize
        simp only [CoSDeriv.maxFormSize, KSCtx.size_fill]; omega

/-- Pure-literal lifting in pure `KS`: whenever every `v` assigned `some true` has `φ.occPos v = 0`
and every `v` assigned `some false` has `φ.occNeg v = 0`, we derive `substPartialForm ρ φ ⊢_{KS} φ`. -/
theorem ks_lift_pure_substPartial (ρ : Nat → Option Bool) :
    ∀ (φ : KSForm),
      (∀ v, ρ v = some true → φ.occPos v = 0) →
      (∀ v, ρ v = some false → φ.occNeg v = 0) →
      ∃ d : CoSDeriv .ks (substPartialForm ρ φ) φ,
        d.stepCount ≤ φ.size ∧ d.maxFormSize ≤ φ.size
  | .tt, _, _ => ⟨.refl .tt, Nat.zero_le _, Nat.le_refl _⟩
  | .ff, _, _ => ⟨.refl .ff, Nat.zero_le _, Nat.le_refl _⟩
  | .pos v, hp, _ => by
      dsimp only [substPartialForm, KSForm.subst]
      cases hρ : ρ v with
      | none => exact ⟨.refl (.pos v), Nat.zero_le _, Nat.le_refl _⟩
      | some b =>
          cases b with
          | true =>
              have h0 := hp v hρ; simp [KSForm.occPos] at h0
          | false =>
              exact ⟨ksStep (.awDownPos v) rfl, by simp [ksStep, CoSDeriv.single, KSForm.size],
                by simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size]⟩
  | .neg v, _, hn => by
      dsimp only [substPartialForm, KSForm.subst]
      cases hρ : ρ v with
      | none => exact ⟨.refl (.neg v), Nat.zero_le _, Nat.le_refl _⟩
      | some b =>
          cases b with
          | true =>
              exact ⟨ksStep (.awDownNeg v) rfl, by simp [ksStep, CoSDeriv.single, KSForm.size],
                by simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size]⟩
          | false =>
              have h0 := hn v hρ; simp [KSForm.occNeg] at h0
  | .and φ ψ, hp, hn => by
      obtain ⟨d₁, hs₁, hm₁⟩ := ks_lift_pure_substPartial ρ φ
        (fun v hv => by have := hp v hv; simp [KSForm.occPos] at this; omega)
        (fun v hv => by have := hn v hv; simp [KSForm.occNeg] at this; omega)
      obtain ⟨d₂, hs₂, hm₂⟩ := ks_lift_pure_substPartial ρ ψ
        (fun v hv => by have := hp v hv; simp [KSForm.occPos] at this; omega)
        (fun v hv => by have := hn v hv; simp [KSForm.occNeg] at this; omega)
      refine ⟨d₁.andCong d₂, ?_, ?_⟩
      · exact Nat.le_trans (Nat.le_of_eq (CoSDeriv.stepCount_andCong d₁ d₂))
          (by simp only [KSForm.size]; omega)
      · exact Nat.le_trans (CoSDeriv.maxFormSize_andCong d₁ d₂)
          (by simp only [KSForm.size]; omega)
  | .or φ ψ, hp, hn => by
      obtain ⟨d₁, hs₁, hm₁⟩ := ks_lift_pure_substPartial ρ φ
        (fun v hv => by have := hp v hv; simp [KSForm.occPos] at this; omega)
        (fun v hv => by have := hn v hv; simp [KSForm.occNeg] at this; omega)
      obtain ⟨d₂, hs₂, hm₂⟩ := ks_lift_pure_substPartial ρ ψ
        (fun v hv => by have := hp v hv; simp [KSForm.occPos] at this; omega)
        (fun v hv => by have := hn v hv; simp [KSForm.occNeg] at this; omega)
      refine ⟨d₁.orCong d₂, ?_, ?_⟩
      · exact Nat.le_trans (Nat.le_of_eq (CoSDeriv.stepCount_orCong d₁ d₂))
          (by simp only [KSForm.size]; omega)
      · exact Nat.le_trans (CoSDeriv.maxFormSize_orCong d₁ d₂)
          (by simp only [KSForm.size]; omega)

/-- Collapse a `bigOr` of partially substituted cut atoms down to the surviving cut variables. -/
theorem ks_collapse_substPartial_cuts (ρ : Nat → Option Bool) :
    ∀ (vs : List Nat),
      ∃ d : CoSDeriv .ks (substPartialForm ρ (KSForm.bigOr (vs.map cutAtom)))
          (KSForm.bigOr ((vs.filter fun v => (ρ v).isNone).map cutAtom)),
        d.stepCount ≤ 4 * vs.length ∧
        d.maxFormSize ≤ 4 * vs.length + 4
  | [] => ⟨.refl .ff, Nat.zero_le _, by simp [CoSDeriv.maxFormSize, KSForm.size, KSForm.bigOr, size_substPartialForm]⟩
  | v :: vs => by
      obtain ⟨dRest, hSc, hMf⟩ := ks_collapse_substPartial_cuts ρ vs
      let B := KSForm.bigOr ((vs.filter fun u => (ρ u).isNone).map cutAtom)
      have hBSz : B.size ≤ 4 * vs.length + 1 := by
        dsimp only [B]; rw [KSForm.size_bigOr, List.length_map]
        have hl : ∀ xs : List Nat, KSForm.listSize (xs.map cutAtom) = 3 * xs.length := by
          intro xs; induction xs with
          | nil => rfl
          | cons _ rs ihr => simp [KSForm.listSize, ihr]; omega
        rw [hl]
        have hf := List.length_filter_le (fun u => (ρ u).isNone) vs
        omega
      cases hρ : ρ v with
      | none =>
          have hStep : substPartialForm ρ (cutAtom v) = cutAtom v := by
            simp [cutAtom, substPartialForm, KSForm.subst, hρ]
          have hFilt : ((v :: vs).filter fun u => (ρ u).isNone) =
              v :: (vs.filter fun u => (ρ u).isNone) := by
            simp [List.filter_cons, hρ]
          rw [hFilt]
          let dIn := (CoSDeriv.castEq (frag := .ks)
            (congrArg (·.or (substPartialForm ρ (KSForm.bigOr (vs.map cutAtom)))) hStep)).trans
            (dRest.inCtx (.orR (cutAtom v) .hole))
          refine ⟨dIn, ?_, ?_⟩
          · have h1 : dIn.stepCount = dRest.stepCount := by
              dsimp only [dIn]
              rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_castEq, CoSDeriv.stepCount_inCtx]
              omega
            exact Nat.le_trans (Nat.le_of_eq h1) (Nat.le_trans hSc (by simp; omega))
          · have h1 : dIn.maxFormSize = 4 + dRest.maxFormSize := by
              dsimp only [dIn]
              rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_castEq, CoSDeriv.maxFormSize_inCtx]
              have hs := dRest.start_size_le_maxFormSize
              simp only [KSCtx.size, KSForm.size, size_cutAtom, size_substPartialForm] at hs ⊢
              omega
            exact Nat.le_trans (Nat.le_of_eq h1)
              (Nat.le_trans (Nat.add_le_add_left hMf 4) (by simp; omega))
      | some b =>
          have hFilt : ((v :: vs).filter fun u => (ρ u).isNone) =
              vs.filter fun u => (ρ u).isNone := by
            simp [List.filter_cons, hρ]
          rw [hFilt]
          have hDrop : ∃ d0 : CoSDeriv .ks (substPartialForm ρ (cutAtom v)) .ff,
              d0.stepCount ≤ 2 ∧ d0.maxFormSize ≤ 3 := by
            dsimp only [cutAtom, substPartialForm, KSForm.subst]
            rw [hρ]
            cases b with
            | true =>
                exact ⟨(ksStep (.andComm .tt .ff) rfl).trans (ksStep (.andUnitElim .ff) rfl),
                  by simp [ksStep, CoSDeriv.single],
                  by simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size]⟩
            | false =>
                exact ⟨ksStep (.andUnitElim .ff) rfl,
                  by simp [ksStep, CoSDeriv.single],
                  by simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size]⟩
          obtain ⟨d0, h0Sc, h0Mf⟩ := hDrop
          let dElim : CoSDeriv .ks (.or .ff B) B :=
            (ksStep (.orComm .ff B) rfl).trans (ksStep (.orUnitElim B) rfl)
          refine ⟨(d0.orCong dRest).trans dElim, ?_, ?_⟩
          · have ht := CoSDeriv.stepCount_trans (d0.orCong dRest) dElim
            have ho := CoSDeriv.stepCount_orCong d0 dRest
            have hE : dElim.stepCount = 2 := rfl
            exact Nat.le_trans (Nat.le_of_eq (ht.trans (congrArg (· + dElim.stepCount) ho)))
              (Nat.le_trans (Nat.add_le_add (Nat.add_le_add h0Sc hSc) (Nat.le_of_eq hE))
                (by simp; omega))
          · have ht := CoSDeriv.maxFormSize_trans (d0.orCong dRest) dElim
            have hC := CoSDeriv.maxFormSize_orCong d0 dRest
            have hE : dElim.maxFormSize ≤ B.size + 2 := by
              dsimp only [dElim]
              simp only [CoSDeriv.maxFormSize_trans, ksStep, CoSDeriv.single,
                CoSDeriv.maxFormSize, KSCtx.fill, CoSLocalRule.prem, CoSLocalRule.concl,
                KSForm.size]
              omega
            exact Nat.le_trans (Nat.le_of_eq ht) (Nat.max_le.mpr
              ⟨Nat.le_trans hC (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add h0Mf hMf) 1)
                (by simp; omega)),
               Nat.le_trans hE (by simp; omega)⟩)

/-- Simple computable deduplication preserving membership. -/
def dedupNat : List Nat → List Nat
  | [] => []
  | v :: vs =>
      let rest := dedupNat vs
      if v ∈ rest then rest else v :: rest

/-- `dedupNat vs` has the exact same elements as `vs`. -/
theorem mem_dedupNat {v : Nat} : ∀ {vs : List Nat}, v ∈ dedupNat vs ↔ v ∈ vs
  | [] => Iff.rfl
  | x :: xs => by
      dsimp only [dedupNat]
      by_cases hx : x ∈ dedupNat xs
      · simp only [hx, ↓reduceIte, mem_dedupNat, List.mem_cons]
        exact ⟨fun h => Or.inr h, fun h => h.elim (fun h => h ▸ mem_dedupNat.mp hx) id⟩
      · simp only [hx, ↓reduceIte, List.mem_cons, mem_dedupNat]

/-- `dedupNat vs` is duplicate-free. -/
theorem nodup_dedupNat : ∀ vs : List Nat, (dedupNat vs).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
      dsimp only [dedupNat]
      by_cases hx : x ∈ dedupNat xs
      · simp only [hx, ↓reduceIte]; exact nodup_dedupNat xs
      · simp only [hx, ↓reduceIte]; exact List.nodup_cons.mpr ⟨hx, nodup_dedupNat xs⟩

/-- Length of `dedupNat vs` never exceeds `vs.length`. -/
theorem length_dedupNat_le : ∀ vs : List Nat, (dedupNat vs).length ≤ vs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
      dsimp only [dedupNat]
      have ih := length_dedupNat_le xs
      by_cases hx : x ∈ dedupNat xs
      · simp only [hx, ↓reduceIte, List.length_cons]; omega
      · simp only [hx, ↓reduceIte, List.length_cons]; omega

private def ks_bigOr_mem_core {frag : CoSFrag} (φ : KSForm) :
    (fs : List KSForm) → φ ∈ fs → CoSDeriv frag φ (KSForm.bigOr fs)
  | [], h => nomatch h
  | f :: rest, h =>
      if heq : φ = f then
        (CoSDeriv.castEq heq).trans (ks_weak_orR f (KSForm.bigOr rest))
      else
        have hmem : φ ∈ rest := by
          rcases List.mem_cons.mp h with rfl | hr
          · exact absurd rfl heq
          · exact hr
        (ks_bigOr_mem_core φ rest hmem).trans (ks_weak_orL f (KSForm.bigOr rest))

private theorem stepCount_ks_bigOr_mem_core {frag : CoSFrag} (φ : KSForm) :
    ∀ (fs : List KSForm) (h : φ ∈ fs),
      (ks_bigOr_mem_core (frag := frag) φ fs h).stepCount ≤ 2 * (KSForm.bigOr fs).size
  | [], h => nomatch h
  | f :: rest, h => by
      dsimp only [ks_bigOr_mem_core]; split
      · rename_i heq; subst heq
        have h1 := stepCount_ks_weak_orR (frag := frag) φ (KSForm.bigOr rest)
        have hφ := φ.size_pos
        simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_castEq, KSForm.bigOr, KSForm.size]; omega
      · rename_i hne
        have hmem : φ ∈ rest := by
          rcases List.mem_cons.mp h with rfl | hr
          · exact absurd rfl hne
          · exact hr
        have ih := stepCount_ks_bigOr_mem_core (frag := frag) φ rest hmem
        have h1 := stepCount_ks_weak_orL (frag := frag) f (KSForm.bigOr rest)
        simp only [CoSDeriv.stepCount_trans, KSForm.bigOr, KSForm.size]; omega

private theorem maxFormSize_ks_bigOr_mem_core {frag : CoSFrag} (φ : KSForm) :
    ∀ (fs : List KSForm) (h : φ ∈ fs),
      (ks_bigOr_mem_core (frag := frag) φ fs h).maxFormSize ≤ (KSForm.bigOr fs).size
  | [], h => nomatch h
  | f :: rest, h => by
      dsimp only [ks_bigOr_mem_core]; split
      · rename_i heq; subst heq
        have h1 := maxFormSize_ks_weak_orR (frag := frag) φ (KSForm.bigOr rest)
        simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_castEq, KSForm.bigOr, KSForm.size] at h1 ⊢; omega
      · rename_i hne
        have hmem : φ ∈ rest := by
          rcases List.mem_cons.mp h with rfl | hr
          · exact absurd rfl hne
          · exact hr
        have ih := maxFormSize_ks_bigOr_mem_core (frag := frag) φ rest hmem
        have h1 := maxFormSize_ks_weak_orL (frag := frag) f (KSForm.bigOr rest)
        simp only [CoSDeriv.maxFormSize_trans, KSForm.bigOr, KSForm.size]; omega

private def ks_bigOr_fold_core {frag : CoSFrag} (L₂ : List KSForm) :
    (L₁ : List KSForm) → (∀ x ∈ L₁, x ∈ L₂) →
    CoSDeriv frag (.or (KSForm.bigOr L₁) (KSForm.bigOr L₂)) (KSForm.bigOr L₂)
  | [], _ =>
      (ksStep (.orComm .ff (KSForm.bigOr L₂)) rfl).trans (ksStep (.orUnitElim (KSForm.bigOr L₂)) rfl)
  | x :: rest, hsub =>
      ((ksStep (.orComm x (KSForm.bigOr rest)) rfl).inCtx (.orL .hole (KSForm.bigOr L₂))).trans <|
      (ksStep (.orAssocL (KSForm.bigOr rest) x (KSForm.bigOr L₂)) rfl).trans <|
      ((ks_bigOr_mem_core x L₂ (hsub x List.mem_cons_self)).inCtx
        (.orR (KSForm.bigOr rest) (.orL .hole (KSForm.bigOr L₂)))).trans <|
      ((ks_general_contr (KSForm.bigOr L₂)).inCtx (.orR (KSForm.bigOr rest) .hole)).trans <|
      ks_bigOr_fold_core L₂ rest (fun y hy => hsub y (List.mem_cons_of_mem _ hy))

private def ks_bigOr_sub_core {frag : CoSFrag} (L₁ L₂ : List KSForm) (hsub : ∀ x ∈ L₁, x ∈ L₂) :
    CoSDeriv frag (KSForm.bigOr L₁) (KSForm.bigOr L₂) :=
  (ks_weak_orR (KSForm.bigOr L₁) (KSForm.bigOr L₂)).trans (ks_bigOr_fold_core L₂ L₁ hsub)

private theorem stepCount_ks_bigOr_sub_core {frag : CoSFrag} (L₁ L₂ : List KSForm) (hsub : ∀ x ∈ L₁, x ∈ L₂) :
    (ks_bigOr_sub_core (frag := frag) L₁ L₂ hsub).stepCount ≤
      (L₁.length + 1) * (8 * (KSForm.bigOr L₂).size + 5) := by
  have hfold : ∀ (xs : List KSForm) (hx : ∀ y ∈ xs, y ∈ L₂),
      (ks_bigOr_fold_core (frag := frag) L₂ xs hx).stepCount ≤
        xs.length * (8 * (KSForm.bigOr L₂).size + 5) + 2 := by
    intro xs; induction xs with
    | nil => intro _; simp [ks_bigOr_fold_core, ksStep, CoSDeriv.single]
    | cons x rest ih =>
        intro hx
        have h1 := stepCount_ks_bigOr_mem_core (frag := frag) x L₂ (hx x List.mem_cons_self)
        have h2 := stepCount_ks_general_contr (frag := frag) (KSForm.bigOr L₂)
        have h3 := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
        have hmul : (rest.length + 1) * (8 * (KSForm.bigOr L₂).size + 5) =
            rest.length * (8 * (KSForm.bigOr L₂).size + 5) + (8 * (KSForm.bigOr L₂).size + 5) := by
          rw [Nat.add_mul, Nat.one_mul]
        simp [ks_bigOr_fold_core, ksStep, CoSDeriv.single, CoSDeriv.inCtx]; omega
  have h1 := stepCount_ks_weak_orR (frag := frag) (KSForm.bigOr L₁) (KSForm.bigOr L₂)
  have h2 := hfold L₁ hsub
  have hmul : (L₁.length + 1) * (8 * (KSForm.bigOr L₂).size + 5) =
      L₁.length * (8 * (KSForm.bigOr L₂).size + 5) + (8 * (KSForm.bigOr L₂).size + 5) := by
    rw [Nat.add_mul, Nat.one_mul]
  simp only [ks_bigOr_sub_core, CoSDeriv.stepCount_trans]; omega

private theorem maxFormSize_ks_bigOr_sub_core {frag : CoSFrag} (L₁ L₂ : List KSForm) (hsub : ∀ x ∈ L₁, x ∈ L₂) :
    (ks_bigOr_sub_core (frag := frag) L₁ L₂ hsub).maxFormSize ≤
      (KSForm.bigOr L₁).size + 2 * (KSForm.bigOr L₂).size + 2 := by
  have hfold : ∀ (xs : List KSForm) (hx : ∀ y ∈ xs, y ∈ L₂),
      (ks_bigOr_fold_core (frag := frag) L₂ xs hx).maxFormSize ≤
        (KSForm.bigOr xs).size + 2 * (KSForm.bigOr L₂).size + 2 := by
    intro xs; induction xs with
    | nil => intro _; simp [ks_bigOr_fold_core, ksStep, CoSDeriv.single, KSForm.bigOr, KSForm.size]; omega
    | cons x rest ih =>
        intro hx
        have h1 := maxFormSize_ks_bigOr_mem_core (frag := frag) x L₂ (hx x List.mem_cons_self)
        have h2 := maxFormSize_ks_general_contr (frag := frag) (KSForm.bigOr L₂)
        have h3 := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
        have hxpos := x.size_pos
        simp [ks_bigOr_fold_core, ksStep, CoSDeriv.single, CoSDeriv.inCtx, KSCtx.size,
          KSForm.bigOr, KSForm.size] at h1 h2 h3 ⊢; omega
  have h1 := maxFormSize_ks_weak_orR (frag := frag) (KSForm.bigOr L₁) (KSForm.bigOr L₂)
  have h2 := hfold L₁ hsub
  simp only [ks_bigOr_sub_core, CoSDeriv.maxFormSize_trans]; omega

/-- **Atomic-Cut Normal Form with Pure-Literal Pruning (`sks_to_ks_pruned_normal_form`):**
every `SKSProof φ` compiles in polynomial size into a duplicate-free list `vs` of cut variables
such that **every** `v ∈ vs` occurs both positively and negatively in `φ` (`1 ≤ φ.occPos v` and
`1 ≤ φ.occNeg v`), together with a **pure `KS` proof** of `φ ∨ ⋁_{v ∈ vs} (pos v ∧ neg v)`. -/
theorem sks_to_ks_pruned_normal_form {φ : KSForm} (π : SKSProof φ) :
    ∃ (vs : List Nat) (d : KSProof (.or φ (KSForm.bigOr (vs.map cutAtom)))),
      vs.Nodup ∧
      (∀ v ∈ vs, 1 ≤ φ.occPos v ∧ 1 ≤ φ.occNeg v) ∧
      vs.length ≤ 32 * π.stepCount ∧
      d.stepCount ≤ 40000 * (π.symbolSize + 2) ^ 2 ∧
      d.maxFormSize ≤ 512 * (π.symbolSize + 2) := by
  obtain ⟨d1, h1All, h1Sc, h1Mf⟩ := sks_to_ks_aiUp π
  obtain ⟨vs0, d2, h2Len, h2Sc, h2Mf⟩ := ksAiUp_defer_cuts d1 h1All
  let ρ : Nat → Option Bool := fun v =>
    if φ.occPos v = 0 then some true
    else if φ.occNeg v = 0 then some false
    else none
  obtain ⟨d3, h3Sc, h3Mf⟩ := ks_substPartial_deriv ρ d2
  obtain ⟨dLift, hLiftSc, hLiftMf⟩ := ks_lift_pure_substPartial ρ φ
    (fun v hv => by
      dsimp only [ρ] at hv
      by_cases h0 : φ.occPos v = 0
      · exact h0
      · simp only [h0, ↓reduceIte] at hv
        by_cases h1 : φ.occNeg v = 0 <;> simp [h1] at hv)
    (fun v hv => by
      dsimp only [ρ] at hv
      by_cases h0 : φ.occPos v = 0
      · simp [h0] at hv
      · simp only [h0, ↓reduceIte] at hv
        by_cases h1 : φ.occNeg v = 0
        · exact h1
        · simp [h1] at hv)
  obtain ⟨dCol, hColSc, hColMf⟩ := ks_collapse_substPartial_cuts ρ vs0
  let vs1 := vs0.filter fun v => (ρ v).isNone
  let vs := dedupNat vs1
  have hSub : ∀ x ∈ vs1.map cutAtom, x ∈ vs.map cutAtom := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨v, mem_dedupNat.mpr hv, rfl⟩
  let dDedup : CoSDeriv .ks (KSForm.bigOr (vs1.map cutAtom)) (KSForm.bigOr (vs.map cutAtom)) :=
    ks_bigOr_sub_core (vs1.map cutAtom) (vs.map cutAtom) hSub
  let dFin : KSProof (.or φ (KSForm.bigOr (vs.map cutAtom))) :=
    d3.trans ((dLift.orCong (dCol.trans dDedup)))
  have hPhiLe : φ.size ≤ π.symbolSize :=
    Nat.le_trans π.end_size_le_maxFormSize π.maxFormSize_le_symbolSize
  have hScLe : π.stepCount ≤ π.symbolSize := by
    have := π.stepCount_succ_le_symbolSize; omega
  have hMfLe : π.maxFormSize ≤ π.symbolSize := π.maxFormSize_le_symbolSize
  have hVs1Len : vs1.length ≤ vs0.length := List.length_filter_le _ _
  have hVsLen : vs.length ≤ vs0.length := Nat.le_trans (length_dedupNat_le vs1) hVs1Len
  have hBigVs : (KSForm.bigOr (vs.map cutAtom)).size = 4 * vs.length + 1 := by
    rw [KSForm.size_bigOr, List.length_map]
    have hl : ∀ xs : List Nat, KSForm.listSize (xs.map cutAtom) = 3 * xs.length := by
      intro xs; induction xs with
      | nil => rfl
      | cons _ rs ihr => simp [KSForm.listSize, ihr]; omega
    rw [hl]; omega
  refine ⟨vs, dFin, nodup_dedupNat vs1, ?_, by omega, ?_, ?_⟩
  · intro v hv
    have hv1 := mem_dedupNat.mp hv
    have hNone := (List.mem_filter.mp hv1).2
    dsimp only [ρ] at hNone
    by_cases h0 : φ.occPos v = 0
    · simp [h0] at hNone
    · by_cases h1 : φ.occNeg v = 0
      · simp [h0, h1] at hNone
      · omega
  · have ht1 := CoSDeriv.stepCount_trans d3 (dLift.orCong (dCol.trans dDedup))
    have ho := CoSDeriv.stepCount_orCong dLift (dCol.trans dDedup)
    have ht2 := CoSDeriv.stepCount_trans dCol dDedup
    have hEqSc : dFin.stepCount = d3.stepCount + (dLift.stepCount + (dCol.stepCount + dDedup.stepCount)) :=
      ht1.trans (congrArg (d3.stepCount + ·) (ho.trans (congrArg (dLift.stepCount + ·) ht2)))
    have hDedSc : dDedup.stepCount ≤ (vs1.length + 1) * (8 * (KSForm.bigOr (vs.map cutAtom)).size + 5) := by
      have h := stepCount_ks_bigOr_sub_core (frag := .ks) (vs1.map cutAtom) (vs.map cutAtom) hSub
      rw [List.length_map] at h; exact h
    let S := π.symbolSize
    have h2Sc' : d2.stepCount ≤ (32 * S) * (4 * (S + 16) + 10) + 1 := by
      have hm1 : d1.stepCount * (4 * d1.maxFormSize + 10) ≤
          (32 * S) * (4 * (S + 16) + 10) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hDedSc' : dDedup.stepCount ≤ (32 * S + 1) * (8 * (128 * S + 1) + 5) := by
      have hm2 : (vs1.length + 1) * (8 * (KSForm.bigOr (vs.map cutAtom)).size + 5) ≤
          (32 * S + 1) * (8 * (128 * S + 1) + 5) := Nat.mul_le_mul (by omega) (by omega)
      exact Nat.le_trans hDedSc hm2
    have hAlg1 : (32 * S) * (4 * (S + 16) + 10) = 128 * (S * S) + 2368 * S := by
      have hA : 4 * (S + 16) + 10 = 4 * S + 74 := by omega
      rw [hA, Nat.mul_add]
      have hB : 32 * S * (4 * S) = 128 * (S * S) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm S 4 S, ← Nat.mul_assoc]
      have hC : 32 * S * 74 = 2368 * S := by rw [Nat.mul_right_comm]
      rw [hB, hC]
    have hAlg2 : (32 * S + 1) * (8 * (128 * S + 1) + 5) = 32768 * (S * S) + 1440 * S + 13 := by
      have hA : 8 * (128 * S + 1) + 5 = 1024 * S + 13 := by omega
      rw [hA, Nat.add_mul, Nat.mul_add, Nat.one_mul]
      have hB : 32 * S * (1024 * S) = 32768 * (S * S) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm S 1024 S, ← Nat.mul_assoc]
      have hC : 32 * S * 13 = 416 * S := by rw [Nat.mul_right_comm]
      rw [hB, hC]; omega
    have h40 : 40000 * (S + 2) ^ 2 = 40000 * (S * S) + 160000 * S + 160000 := by
      rw [Nat.pow_two]; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
    rw [hEqSc, h40]; omega
  · have ht1 : dFin.maxFormSize = max d3.maxFormSize (dLift.orCong (dCol.trans dDedup)).maxFormSize :=
      CoSDeriv.maxFormSize_trans d3 (dLift.orCong (dCol.trans dDedup))
    have hOr := CoSDeriv.maxFormSize_orCong dLift (dCol.trans dDedup)
    have ht2 := CoSDeriv.maxFormSize_trans dCol dDedup
    have hDedMf : dDedup.maxFormSize ≤ (KSForm.bigOr (vs1.map cutAtom)).size +
        2 * (KSForm.bigOr (vs.map cutAtom)).size + 2 :=
      maxFormSize_ks_bigOr_sub_core (frag := .ks) (vs1.map cutAtom) (vs.map cutAtom) hSub
    have hBigVs1 : (KSForm.bigOr (vs1.map cutAtom)).size = 4 * vs1.length + 1 := by
      rw [KSForm.size_bigOr, List.length_map]
      have hl : ∀ xs : List Nat, KSForm.listSize (xs.map cutAtom) = 3 * xs.length := by
        intro xs; induction xs with
        | nil => rfl
        | cons _ rs ihr => simp [KSForm.listSize, ihr]; omega
      rw [hl]; omega
    rw [ht1]
    exact Nat.max_le.mpr ⟨by omega, Nat.le_trans hOr (by rw [ht2]; omega)⟩


end PNP.DeepInference
